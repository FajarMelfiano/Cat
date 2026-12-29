#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

namespace claw::frontend {

using namespace ownership_detail;

std::optional<std::set<std::vector<std::string>>>
OwnershipChecker::knownHarmlessPlacesOf(
    const Expr* value) const {
    if (!value) {
        return std::nullopt;
    }
    std::set<std::vector<std::string>> places;
    // Collect into an explicit set: an array literal
    // judges each element by the places that element
    // itself contributes, and two harmless elements
    // contribute the same `[]` place -- reading the
    // shared set's growth mistook the second element
    // for unknown and poisoned the place, so a
    // sibling assign into a two-element literal
    // rejected where the one-element form was exact.
    const std::function<void(
        const Expr*, std::vector<std::string>,
        std::set<std::vector<std::string>>&)> collect =
        [&](const Expr* node,
            std::vector<std::string> prefix,
            std::set<std::vector<std::string>>& into) {
            if (!node) {
                return;
            }
            if (const auto* closure =
                    dynamic_cast<const ClosureExpr*>(node)) {
                // A non-capturing closure owns no
                // environment a sibling could borrow;
                // dropping it frees nothing tracked.
                if (closure->captures.empty()) {
                    into.insert(std::move(prefix));
                }
                return;
            }
            if (dynamic_cast<const BoolExpr*>(node) ||
                dynamic_cast<const IntExpr*>(node) ||
                dynamic_cast<const FloatExpr*>(node) ||
                dynamic_cast<const CharExpr*>(node) ||
                dynamic_cast<const StringExpr*>(node)) {
                into.insert(std::move(prefix));
                return;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(node)) {
                // A binding whose recorded places are
                // known carries them into the literal
                // (`vec[slot]` with `slot` a harmless
                // literal, a whole container moved into
                // a fresh binding): the places describe
                // the value being moved, wherever it
                // lands. An unknown binding contributes
                // nothing.
                const auto bindingIt =
                    varStates.find(ident->name);
                if (bindingIt != varStates.end() &&
                    bindingIt->second.knownHarmlessPlaces
                        .has_value()) {
                    for (const auto& place :
                         *bindingIt->second
                              .knownHarmlessPlaces) {
                        std::vector<std::string> landed =
                            prefix;
                        landed.insert(landed.end(),
                                      place.begin(),
                                      place.end());
                        into.insert(std::move(landed));
                    }
                }
                return;
            }
            if (const auto* shape =
                    dynamic_cast<const ShapeInitExpr*>(node)) {
                for (const ShapeInitField& field :
                     shape->fields) {
                    std::vector<std::string> next = prefix;
                    next.push_back(field.name);
                    collect(field.value.get(),
                            std::move(next), into);
                }
                return;
            }
            if (const auto* tuple =
                    dynamic_cast<const TupleExpr*>(node)) {
                for (size_t i = 0;
                     i < tuple->elements.size(); ++i) {
                    std::vector<std::string> next = prefix;
                    next.push_back(std::to_string(i));
                    collect(tuple->elements[i].get(),
                            std::move(next), into);
                }
                return;
            }
            if (const auto* array =
                    dynamic_cast<const ArrayExpr*>(node)) {
                // Every element must be harmless for the
                // element place to be: an assign may
                // replace any index, and a Map/Set
                // literal drops duplicates at
                // construction, so one unknown element
                // poisons the place. Map keys sit at
                // even indices and are not the stored
                // value an assign replaces.
                std::vector<std::string> next = prefix;
                next.push_back("[]");
                bool allHarmless = true;
                size_t judged = 0;
                for (size_t i = 0;
                     i < array->elements.size(); ++i) {
                    if (array->isMap && i % 2 == 0) {
                        continue;
                    }
                    ++judged;
                    std::set<std::vector<std::string>>
                        elementPlaces;
                    collect(array->elements[i].get(), next,
                            elementPlaces);
                    // The element is harmless only when
                    // it is wholly known for its shape:
                    // a nested container holding an
                    // unknown element still contributes
                    // places (its `#len`, a harmless
                    // sibling field), and reading mere
                    // non-emptiness as harmless would
                    // keep the every-element proof over
                    // an unknown element.
                    const std::function<bool(
                        const Expr*,
                        const std::vector<std::string>&)>
                        wholly =
                            [&](const Expr* node,
                                const std::vector<
                                    std::string>& path)
                            -> bool {
                        if (elementPlaces.count(path)) {
                            return true;
                        }
                        if (dynamic_cast<
                                const ArrayExpr*>(node)) {
                            std::vector<std::string>
                                element = path;
                            element.push_back("[]");
                            return elementPlaces.count(
                                       element) != 0;
                        }
                        if (const auto* shape =
                                dynamic_cast<
                                    const ShapeInitExpr*>(
                                    node)) {
                            for (const auto& field :
                                 shape->fields) {
                                std::vector<std::string>
                                    fieldPath = path;
                                fieldPath.push_back(
                                    field.name);
                                if (!wholly(
                                        field.value.get(),
                                        fieldPath)) {
                                    return false;
                                }
                            }
                            return !shape->fields.empty();
                        }
                        if (const auto* tuple =
                                dynamic_cast<
                                    const TupleExpr*>(node)) {
                            for (size_t j = 0;
                                 j <
                                 tuple->elements.size();
                                 ++j) {
                                std::vector<std::string>
                                    element = path;
                                element.push_back(
                                    std::to_string(j));
                                if (!wholly(
                                        tuple->elements[j]
                                            .get(),
                                        element)) {
                                    return false;
                                }
                            }
                            return !tuple->elements.empty();
                        }
                        if (const auto* call =
                                dynamic_cast<
                                    const CallExpr*>(node)) {
                            if (call->args.size() != 1) {
                                return false;
                            }
                            std::vector<std::string>
                                payload = path;
                            payload.push_back("[]");
                            return wholly(
                                call->args.front().get(),
                                payload);
                        }
                        return false;
                    };
                    if (!wholly(array->elements[i].get(),
                                next)) {
                        allHarmless = false;
                    }
                    into.insert(elementPlaces.begin(),
                                elementPlaces.end());
                    if (!array->isMap) {
                        // The literal-index place too:
                        // replacing element 0 ends the
                        // every-element `[]` proof, but
                        // element 1 still holds its known
                        // literal, and a second sibling
                        // assign there is exact. A poisoned
                        // sibling element likewise leaves
                        // this index's proof standing.
                        for (const auto& place :
                             elementPlaces) {
                            std::vector<std::string>
                                indexed = place;
                            indexed[prefix.size()] =
                                "[" + std::to_string(i) +
                                "]";
                            into.insert(std::move(indexed));
                        }
                    }
                }
                if (judged == 0) {
                    // An empty literal (`vec[]`, `map {}`):
                    // every element it holds (none) is
                    // harmless, so the element place is
                    // known until a growth store of an
                    // unknown element ends it (see
                    // recordGrowthStoreHarmless). An
                    // assign into it before any growth
                    // bounds-panics and drops nothing.
                    into.insert(next);
                } else if (!allHarmless) {
                    // Only the every-element place is
                    // poisoned; literal-index places of
                    // harmless elements survive.
                    for (auto it = into.begin();
                         it != into.end();) {
                        if (it->size() >= next.size() &&
                            std::equal(next.begin(),
                                       next.end(),
                                       it->begin())) {
                            it = into.erase(it);
                        } else {
                            ++it;
                        }
                    }
                }
                // The known length of a Vec/Array literal,
                // recorded as a `#len=N` place beside the
                // element places: a later harmless `push`
                // onto a container whose existing elements
                // are only partly known harmless lands at
                // exactly index N, so that index gains the
                // harmless proof even though the
                // every-element `[]` proof does not hold
                // (see recordGrowthStoreHarmless). Map/Set
                // literals record no length: duplicate
                // keys/elements shrink them at
                // construction. The `#len` segment never
                // matches an assign place; branch joins
                // intersect it like any other place, so a
                // length that differs per branch is lost.
                const std::string literalType =
                    typeOfExpr(node).name;
                if (literalType == "Vec" ||
                    literalType == "Array") {
                    std::vector<std::string> lengthPlace =
                        prefix;
                    lengthPlace.push_back(
                        "#len=" + std::to_string(judged));
                    into.insert(std::move(lengthPlace));
                }
                return;
            }
            if (const auto* call =
                    dynamic_cast<const CallExpr*>(node)) {
                // An empty Arena/Pool (`Arena[T].new()`):
                // the element place is known harmless
                // exactly as an empty literal's, until an
                // `alloc` of an unknown element ends it.
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                const ResolvedType resultType =
                    typeOfExpr(node);
                if (member && member->member == "new" &&
                    call->args.empty() &&
                    (resultType.name == "Arena" ||
                     resultType.name == "Pool")) {
                    std::vector<std::string> next = prefix;
                    next.push_back("[]");
                    into.insert(std::move(next));
                }
                // A one-payload wrapper literal
                // (`Some(x)` / `Ok(x)` / `Err(x)` /
                // `Anchor.new(x)`): the payload sits at
                // the element place, so a sibling assign
                // replacing the whole wrapper can prove
                // the old payload harmless exactly as a
                // container element. Any other call
                // result stays unknown.
                const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get());
                const bool wrapperCall =
                    call->args.size() == 1 &&
                    ((calleeIdent &&
                      (calleeIdent->name == "Some" ||
                       calleeIdent->name == "Ok" ||
                       calleeIdent->name == "Err")) ||
                     (member && member->member == "new" &&
                      resultType.name == "Anchor"));
                if (wrapperCall) {
                    std::vector<std::string> next = prefix;
                    next.push_back("[]");
                    collect(call->args.front().get(),
                            std::move(next), into);
                }
                return;
            }
            // Any other value (a call result, a binding,
            // a projection) contributes no known place:
            // its elements are unknown, never guessed.
        };
    collect(value, {}, places);
    return places;
}


bool OwnershipChecker::valueKnownHarmless(
    const Expr* value) const {
    if (!value) {
        return false;
    }
    if (const auto places = knownHarmlessPlacesOf(value);
        places.has_value() &&
        places->count(std::vector<std::string>{})) {
        return true;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(value)) {
        const auto it = varStates.find(ident->name);
        return it != varStates.end() &&
            it->second.knownHarmlessPlaces.has_value() &&
            it->second.knownHarmlessPlaces->count(
                std::vector<std::string>{});
    }
    return false;
}

namespace ownership_detail {

// Place descent to a root ident: root name and the
// path inside it (member names, "[]" index steps), or
// nullopt for a non-place / a place whose evaluation
// may call user code (an index call could mutate the
// very container whose proof is being kept).
std::optional<std::pair<std::string,
                        std::vector<std::string>>>
harmlessPlaceRootAndPath(const Expr* place) {
    std::vector<std::string> path;
    while (place) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(place)) {
            path.insert(path.begin(), member->member);
            place = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(
                           place)) {
            if (dynamic_cast<const CallExpr*>(
                    index->index.get())) {
                return std::nullopt;
            }
            path.insert(path.begin(), "[]");
            place = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           place)) {
            place = borrow->target.get();
        } else {
            break;
        }
    }
    const auto* ident =
        dynamic_cast<const IdentExpr*>(place);
    if (!ident) {
        return std::nullopt;
    }
    return std::pair{ident->name, std::move(path)};
}

// Parse a successor place spelling (".fs[]") back into
// path segments; nullopt on an unparseable spelling.
std::optional<std::vector<std::string>>
parseHarmlessPlacePath(const std::string& placePath) {
    std::vector<std::string> full;
    for (size_t i = 0; i < placePath.size();) {
        if (placePath.compare(i, 2, "[]") == 0) {
            full.push_back("[]");
            i += 2;
        } else if (placePath[i] == '.') {
            size_t j = i + 1;
            while (j < placePath.size() &&
                   placePath[j] != '.' &&
                   placePath[j] != '[') {
                ++j;
            }
            if (j == i + 1) {
                // A '.' with no field name after it
                // (".[]"): not a spelling
                // successorUltimatePlaces produces, and
                // an empty segment would silently never
                // match a recorded place.
                return std::nullopt;
            }
            full.push_back(
                placePath.substr(i + 1, j - i - 1));
            i = j;
        } else {
            return std::nullopt;
        }
    }
    return full;
}

bool harmlessSegmentMatches(const std::string& place,
                            const std::string& step) {
    return place == step ||
        (place == "[]" && step.size() > 2 &&
         step.front() == '[');
}

// Does `place` sit at or under `prefix` (with the
// every-element "[]" segment matching a literal
// index step)?
bool harmlessPlaceUnder(
    const std::vector<std::string>& place,
    const std::vector<std::string>& prefix) {
    if (place.size() < prefix.size()) {
        return false;
    }
    for (size_t i = 0; i < prefix.size(); ++i) {
        if (!harmlessSegmentMatches(prefix[i], place[i]) &&
            !harmlessSegmentMatches(place[i], prefix[i])) {
            return false;
        }
    }
    return true;
}

} // namespace ownership_detail

// Evaluation of this expression may call user code
// (a closure literal's body does not run). A
// one-payload wrapper constructor (`Some(x)` /
// `Ok(x)` / `Err(x)` / `Anchor.new(x)`) runs no
// user code beyond its argument, exactly as the
// harmless-place collection already treats it:
// counting it as a call erased the whole proof of
// an `alloc(Bag { fs: Some(vec[...]) })` literal,
// so a later sibling assign into that wrapper
// field through the carrier rejected where the
// direct and plain-Vec forms were exact. The
// constructor names cannot be user functions
// (a user `fn` name starts lowercase); `new` can
// be a user method, so it qualifies only when the
// result type is Anchor.
bool OwnershipChecker::harmlessExprMayCall(
    const Expr* expr) const {
    if (!expr ||
        dynamic_cast<const ClosureExpr*>(expr)) {
        return false;
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        const auto* calleeIdent =
            dynamic_cast<const IdentExpr*>(
                call->callee.get());
        const auto* member =
            dynamic_cast<const MemberExpr*>(
                call->callee.get());
        const bool wrapperCall =
            call->args.size() == 1 &&
            ((calleeIdent &&
              (calleeIdent->name == "Some" ||
               calleeIdent->name == "Ok" ||
               calleeIdent->name == "Err")) ||
             (member && member->member == "new" &&
              typeOfExpr(expr).name == "Anchor"));
        if (!wrapperCall) {
            return true;
        }
        return harmlessExprMayCall(
            call->args.front().get());
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        return harmlessExprMayCall(member->object.get());
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        return harmlessExprMayCall(index->object.get()) ||
            harmlessExprMayCall(index->index.get());
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        return harmlessExprMayCall(borrow->target.get());
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            if (harmlessExprMayCall(element.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            if (harmlessExprMayCall(element.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            if (harmlessExprMayCall(field.value.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        return harmlessExprMayCall(binary->left.get()) ||
            harmlessExprMayCall(binary->right.get());
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        return harmlessExprMayCall(unary->operand.get());
    }
    return false;
}

void OwnershipChecker::recordGrowthStoreHarmless(
    CallExpr* call) {
    if (!call) {
        return;
    }
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    if (!methodSignature.has_value() ||
        !methodSignature->isBuiltin) {
        return;
    }
    const std::string& name = methodSignature->name;
    const bool growth = name == "push" ||
        name == "try_push" || name == "alloc" ||
        name == "try_alloc";
    const bool insert = name == "insert";
    const bool replace = name == "replace";
    if (!growth && !insert && !replace) {
        return;
    }
    const auto* member =
        dynamic_cast<const MemberExpr*>(call->callee.get());
    if (!member) {
        return;
    }
    // The stored element: `insert`/`replace` take it
    // second (Map value; a Set insert takes it first
    // and may drop it on a duplicate, which is exactly
    // the unknown-element case below when it is not
    // known harmless).
    const Expr* stored = nullptr;
    if (growth || (insert &&
                   methodSignature->receiverType.name ==
                       "Set")) {
        if (!call->args.empty()) {
            stored = call->args.front().get();
        }
    } else if (call->args.size() >= 2) {
        stored = call->args[1].get();
    }
    if (!stored) {
        return;
    }
    const auto place =
        harmlessPlaceRootAndPath(member->object.get());
    if (!place.has_value()) {
        return;
    }
    const auto rootIt = varStates.find(place->first);
    if (rootIt == varStates.end()) {
        return;
    }
    // Ultimate owned roots the receiver place writes:
    // a direct owned root, or every root a `ref mut`
    // alias / carrier may point at (the alias form
    // kept the proof while the container changed
    // through the alias, so the proof now follows the
    // same ultimates the guard retargets to).
    std::vector<std::pair<std::string,
                          std::vector<std::string>>>
        targets;
    if (!rootIt->second.type->isView() &&
        !isBorrowCarrierType(rootIt->second.type)) {
        targets.emplace_back(place->first, place->second);
    } else {
        IdentExpr rootIdent;
        rootIdent.name = place->first;
        for (const auto& [key, targetName, placePath] :
             successorUltimatePlaces(&rootIdent)) {
            (void)key;
            const auto parsed =
                parseHarmlessPlacePath(placePath);
            if (!parsed.has_value()) {
                return;
            }
            std::vector<std::string> full = *parsed;
            full.insert(full.end(), place->second.begin(),
                        place->second.end());
            targets.emplace_back(targetName, full);
            // A slot carrier derivation (`get_mut` /
            // `try_get_mut` payload) may name the
            // container without the element step, so
            // a store through a field of the payload
            // (`g.fs.push(m)`) composes with the step
            // inserted between the ultimate place and
            // the receiver path, exactly as the
            // assign-sibling proof composes it. Only
            // the composition the recorded places
            // actually spell acts below; the other
            // matches no known place. Without this
            // the every-element proof under the slot
            // survived storing an unknown element
            // through the field, and a later assign
            // over the field read it stale and dropped
            // the guarded sibling.
            std::vector<std::string> slotFull = *parsed;
            slotFull.push_back("[]");
            slotFull.insert(slotFull.end(),
                            place->second.begin(),
                            place->second.end());
            if (slotFull != full) {
                targets.emplace_back(targetName,
                                     std::move(slotFull));
            }
        }
        if (targets.empty()) {
            return;
        }
    }
    // An evaluation that may call user code (the
    // stored value, an insert key, a replace index)
    // could mutate the container's existing elements
    // before the store lands: the whole proof ends,
    // exactly as for any other mutating call. A known
    // harmless stored value is a literal/binding and
    // evaluates without user code by construction.
    bool mayCall = false;
    for (const auto& arg : call->args) {
        if (arg.get() != stored) {
            mayCall = mayCall ||
                harmlessExprMayCall(arg.get());
        }
    }
    mayCall = mayCall || harmlessExprMayCall(stored);
    const bool harmless = valueKnownHarmless(stored);
    // The stored value's own known places (a literal's,
    // or a binding's recorded places): a harmless
    // element landing at a known index records them
    // under that index, so a later sibling assign into
    // exactly that element -- or replacing the whole
    // stored container/wrapper -- proves its old value
    // harmless even when sibling elements of the outer
    // container are unknown.
    std::set<std::vector<std::string>> storedPlaces;
    if (const auto* storedIdent =
            dynamic_cast<const IdentExpr*>(stored)) {
        const auto storedIt =
            varStates.find(storedIdent->name);
        if (storedIt != varStates.end() &&
            storedIt->second.knownHarmlessPlaces
                .has_value()) {
            storedPlaces =
                *storedIt->second.knownHarmlessPlaces;
        }
    } else if (const auto places =
                   knownHarmlessPlacesOf(stored);
               places.has_value()) {
        storedPlaces = *places;
    }
    const bool storedPlacesKnown =
        harmless || !storedPlaces.empty();
    // The stored value is wholly known harmless for
    // its shape (a container whose every element is
    // known, a shape whose every field is, a wrapper
    // whose payload is): storing it into a container
    // whose every slot already carries that proof
    // keeps the every-slot proof, recorded under the
    // element place (`alloc(vec[move || false])` into
    // an empty Arena, then `g = vec[m]` through
    // `try_get_mut`).
    const std::function<bool(
        const Expr*, const std::vector<std::string>&)>
        storedWholly =
            [&](const Expr* node,
                const std::vector<std::string>& path)
            -> bool {
        if (storedPlaces.count(path)) {
            return true;
        }
        if (dynamic_cast<const ArrayExpr*>(node)) {
            std::vector<std::string> element = path;
            element.push_back("[]");
            return storedPlaces.count(element) != 0;
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const auto& field : shape->fields) {
                std::vector<std::string> fieldPath = path;
                fieldPath.push_back(field.name);
                if (!storedWholly(field.value.get(),
                                  fieldPath)) {
                    return false;
                }
            }
            return !shape->fields.empty();
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(node)) {
            for (size_t i = 0; i < tuple->elements.size();
                 ++i) {
                std::vector<std::string> element = path;
                element.push_back(std::to_string(i));
                if (!storedWholly(
                        tuple->elements[i].get(),
                        element)) {
                    return false;
                }
            }
            return !tuple->elements.empty();
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (call->args.size() != 1) {
                return false;
            }
            std::vector<std::string> payload = path;
            payload.push_back("[]");
            return storedWholly(
                call->args.front().get(), payload);
        }
        return false;
    };
    const bool storedWhollyHarmless =
        storedWholly(stored, {});
    const bool pushLike =
        name == "push" || name == "try_push";
    for (const auto& [targetName, targetPath] : targets) {
        const auto it = varStates.find(targetName);
        if (it == varStates.end() ||
            !it->second.knownHarmlessPlaces.has_value()) {
            continue;
        }
        if (mayCall) {
            it->second.knownHarmlessPlaces = std::nullopt;
            continue;
        }
        // A place spelled with an every-element step
        // (`makers[0].push(...)` through an index) does
        // not name one container: its recorded length
        // places mix every inner container's length, so
        // no index proof is derived there.
        const bool exactPlace =
            std::find(targetPath.begin(), targetPath.end(),
                      "[]") == targetPath.end();
        std::optional<size_t> knownLength;
        if (pushLike && exactPlace) {
            for (const auto& place :
                 *it->second.knownHarmlessPlaces) {
                if (place.size() == targetPath.size() + 1 &&
                    std::equal(targetPath.begin(),
                               targetPath.end(),
                               place.begin()) &&
                    place.back().rfind("#len=", 0) == 0) {
                    knownLength = static_cast<size_t>(
                        std::stoul(place.back().substr(5)));
                }
            }
        }
        // The exact index a `replace` lands at, when it
        // is a literal.
        std::optional<std::string> replaceIndex;
        if (replace && exactPlace && !call->args.empty()) {
            if (const auto* literal =
                    dynamic_cast<const IntExpr*>(
                        call->args.front().get())) {
                replaceIndex = "[" + literal->value + "]";
            }
        }
        std::vector<std::string> elementPlace = targetPath;
        elementPlace.push_back("[]");
        // Every existing slot already carries the
        // aggregate proof (the element place itself for
        // a plain element, or its element place for a
        // container-valued slot) and the stored value
        // is wholly harmless: the every-slot proof
        // survives this store and gains the stored
        // value's places under the element place. A
        // container with an unknown slot has no such
        // proof to preserve, and a slot-specific proof
        // for the new slot alone is not recorded (the
        // carrier place does not name the slot).
        std::vector<std::string> slotElementPlace =
            elementPlace;
        slotElementPlace.push_back("[]");
        const bool preserveEverySlot =
            !replace && storedWhollyHarmless &&
            (it->second.knownHarmlessPlaces->count(
                 elementPlace) ||
             it->second.knownHarmlessPlaces->count(
                 slotElementPlace));
        if (harmless && !knownLength.has_value() &&
            !replaceIndex.has_value() &&
            !preserveEverySlot) {
            // Growth/insert/replace of a known harmless
            // element into a container whose every
            // element is known harmless keeps that
            // proof; existing literal-index places are
            // untouched either way. A container with
            // only some known elements gains no
            // every-element proof from one more -- the
            // known-length index proof below is the
            // exact form of that gain.
            continue;
        }
        auto& places =
            it->second.knownHarmlessPlaces.mut();
        if (preserveEverySlot) {
            for (const auto& storedPlace : storedPlaces) {
                std::vector<std::string> landed =
                    elementPlace;
                landed.insert(landed.end(),
                              storedPlace.begin(),
                              storedPlace.end());
                places.insert(std::move(landed));
            }
        }
        if (!harmless && !preserveEverySlot) {
            // Storing an unknown element ends the
            // every-element `[]` proof at this level:
            // an assign at an unnamed index may now
            // replace that unknown element. Literal-
            // index places of existing elements survive
            // growth (`push`/`alloc`/`insert` drop
            // nothing already stored), and a `replace`
            // ends only the replaced literal index (or
            // every literal index when its index is not
            // a literal). The `#len` place is updated
            // separately below.
            for (auto pit = places.begin();
                 pit != places.end();) {
                bool erase = false;
                // An ancestor place proof (`[]` for the
                // whole slot, `[] fs` for the whole
                // field container) claims everything
                // under it harmless: storing an unknown
                // element through the field ends it
                // too, or a whole-slot assign through
                // the carrier (`g = Bag { ... }` after
                // `g.fs.push(m)`) read it stale and
                // dropped the guarded sibling.
                if (pit->size() <= targetPath.size() &&
                    harmlessPlaceUnder(
                        targetPath, *pit)) {
                    erase = true;
                }
                if (pit->size() > targetPath.size() &&
                    harmlessPlaceUnder(
                        std::vector<std::string>(
                            pit->begin(),
                            pit->begin() +
                                static_cast<long>(
                                    targetPath.size())),
                        targetPath)) {
                    const std::string& step =
                        (*pit)[targetPath.size()];
                    if (step == "[]") {
                        erase = true;
                    } else if (replace && step.size() > 2 &&
                               step.front() == '[') {
                        erase =
                            !replaceIndex.has_value() ||
                            step == *replaceIndex;
                    }
                }
                if (erase) {
                    pit = places.erase(pit);
                } else {
                    ++pit;
                }
            }
        }
        if (knownLength.has_value()) {
            // The pushed element lands at exactly the
            // known length. `try_push` may instead hand
            // it back: the recorded index then names no
            // element and an assign there bounds-panics
            // dropping nothing, exactly the empty-
            // literal argument; the length still
            // advances in the proof so a second push's
            // index stays the later one.
            std::vector<std::string> oldLength = targetPath;
            oldLength.push_back(
                "#len=" + std::to_string(*knownLength));
            places.erase(oldLength);
            std::vector<std::string> newLength = targetPath;
            newLength.push_back("#len=" +
                                std::to_string(
                                    *knownLength + 1));
            places.insert(std::move(newLength));
            if (storedPlacesKnown) {
                const std::string index =
                    "[" + std::to_string(*knownLength) +
                    "]";
                for (const auto& storedPlace :
                     storedPlaces) {
                    std::vector<std::string> landed =
                        targetPath;
                    landed.push_back(index);
                    landed.insert(landed.end(),
                                  storedPlace.begin(),
                                  storedPlace.end());
                    places.insert(std::move(landed));
                }
            }
        }
        if (replaceIndex.has_value() &&
            storedPlacesKnown) {
            for (const auto& storedPlace : storedPlaces) {
                std::vector<std::string> landed =
                    targetPath;
                landed.push_back(*replaceIndex);
                landed.insert(landed.end(),
                              storedPlace.begin(),
                              storedPlace.end());
                places.insert(std::move(landed));
            }
        }
    }
}

void OwnershipChecker::eraseHarmlessCarrierAssignPlace(
    AssignStmt* assign) {
    if (!assign || assign->op != "=" || !assign->value ||
        valueKnownHarmless(assign->value.get())) {
        return;
    }
    const auto* ident =
        dynamic_cast<const IdentExpr*>(assign->target.get());
    if (!ident) {
        return;
    }
    for (const auto& [key, targetName, placePath] :
         successorUltimatePlaces(ident)) {
        (void)key;
        const auto parsed =
            parseHarmlessPlacePath(placePath);
        if (!parsed.has_value()) {
            continue;
        }
        const auto it = varStates.find(targetName);
        if (it == varStates.end() ||
            !it->second.knownHarmlessPlaces.has_value()) {
            continue;
        }
        // The carrier names the element slot itself:
        // the replaced place is the ultimate place, or
        // its element place when the carrier derivation
        // (`get_mut`/`try_get_mut` payload) does not
        // spell the element step.
        std::vector<std::string> elementPlace = *parsed;
        elementPlace.push_back("[]");
        auto& places =
            it->second.knownHarmlessPlaces.mut();
        for (auto pit = places.begin();
             pit != places.end();) {
            if (harmlessPlaceUnder(*pit, *parsed) ||
                harmlessPlaceUnder(*pit, elementPlace)) {
                pit = places.erase(pit);
            } else {
                ++pit;
            }
        }
    }
}

} // namespace claw::frontend
