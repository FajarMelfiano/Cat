#include "claw_semantic/type_checking/types.h"

#include <algorithm>
#include <iterator>

// The claim-summary algebra shared by the ownership
// fixpoint and the workspace export walk (see
// FnClaimSummary in types.h). Deterministic by
// construction: roots and dependencies live in ordered
// maps/sets, dispatch terms deduplicate and compare by
// a canonical key, so the same body always derives the
// same summary regardless of walk order.

namespace claw::frontend {

namespace {

using Summary = FnClaimSummary;
using DispatchTerm = FnClaimSummary::DispatchTerm;

// Structural comparison of summaries, dependencies,
// and dispatch terms. The previous form built a
// canonical key string for every comparison --
// ClaimDep::operator< alone built two recursive key
// strings (the dependency's argument summaries
// included) per std::set comparison, and a bound
// dispatch fixpoint inserts dependencies whose
// arguments nest dispatch summaries, so one small
// closure-bound program built 437k dependency keys
// and spent ~7x its i42 check time in key strings
// and their allocations (the integrasi43 ASan fuzz
// timeout). Comparing field by field answers the
// same equivalence -- every field the key spelled,
// in a fixed order, with the same depth cap the key
// truncated at -- without materializing anything;
// the set/map order it induces differs from key
// string order only where a number's decimal
// spelling sorted differently from its value, which
// no consumer reads (dependencies live in sets
// precisely so walk order cannot matter).
int compareSummary(const Summary& left,
                   const Summary& right, int depth);
int compareDep(const Summary::ClaimDep& left,
               const Summary::ClaimDep& right, int depth);
int compareDispatch(const DispatchTerm& left,
                    const DispatchTerm& right, int depth);

template <typename T>
int compareValue(const T& left, const T& right) {
    if (left < right) {
        return -1;
    }
    if (right < left) {
        return 1;
    }
    return 0;
}

int compareTypeKey(const ResolvedType& left,
                   const ResolvedType& right) {
    // The fields typeKey spelled: the qualified
    // spelling's inputs (nominal identity or name,
    // scope when no view kind hides it, view kind,
    // parameters), the generic flag, and the view
    // kind again as its own field.
    const std::string& leftName =
        left.nominalIdentity.empty() ? left.name
                                     : left.nominalIdentity;
    const std::string& rightName =
        right.nominalIdentity.empty()
            ? right.name
            : right.nominalIdentity;
    if (const int order = compareValue(leftName, rightName)) {
        return order;
    }
    const std::string empty;
    const std::string& leftScope =
        left.viewKind.empty() ? left.scopeName : empty;
    const std::string& rightScope =
        right.viewKind.empty() ? right.scopeName : empty;
    if (const int order = compareValue(leftScope, rightScope)) {
        return order;
    }
    if (const int order =
            compareValue(left.viewKind, right.viewKind)) {
        return order;
    }
    if (const int order =
            compareValue(left.isGeneric, right.isGeneric)) {
        return order;
    }
    if (const int order = compareValue(left.params.size(),
                                       right.params.size())) {
        return order;
    }
    for (size_t i = 0; i < left.params.size(); ++i) {
        if (const int order =
                compareTypeKey(left.params[i],
                               right.params[i])) {
            return order;
        }
    }
    return 0;
}

int compareDispatch(const DispatchTerm& left,
                    const DispatchTerm& right, int depth) {
    if (const int order = compareValue(left.path, right.path)) {
        return order;
    }
    if (const int order =
            compareValue(left.resultPath, right.resultPath)) {
        return order;
    }
    if (const int order =
            compareValue(left.depthDelta, right.depthDelta)) {
        return order;
    }
    if (const int order =
            compareValue(left.onlyDepth, right.onlyDepth)) {
        return order;
    }
    if (const int order =
            compareValue(left.effect, right.effect)) {
        return order;
    }
    if (const int order =
            compareValue(left.storeTarget, right.storeTarget)) {
        return order;
    }
    if (const int order = compareValue(left.contractIdentity,
                                       right.contractIdentity)) {
        return order;
    }
    if (const int order =
            compareValue(left.contractName, right.contractName)) {
        return order;
    }
    if (const int order =
            compareValue(left.methodName, right.methodName)) {
        return order;
    }
    if (const int order = compareTypeKey(left.receiverType,
                                         right.receiverType)) {
        return order;
    }
    if (const int order = compareValue(left.contractArgs.size(),
                                       right.contractArgs.size())) {
        return order;
    }
    for (size_t i = 0; i < left.contractArgs.size(); ++i) {
        if (const int order =
                compareTypeKey(left.contractArgs[i],
                               right.contractArgs[i])) {
            return order;
        }
    }
    if (const int order =
            compareValue(left.inputs.size(), right.inputs.size())) {
        return order;
    }
    for (size_t i = 0; i < left.inputs.size(); ++i) {
        if (const int order = compareSummary(left.inputs[i],
                                             right.inputs[i],
                                             depth + 1)) {
            return order;
        }
    }
    if (const int order = compareValue(left.callArgs.has_value(),
                                       right.callArgs.has_value())) {
        return order;
    }
    if (left.callArgs.has_value()) {
        if (const int order = compareValue(left.callArgs->size(),
                                           right.callArgs->size())) {
            return order;
        }
        for (size_t i = 0; i < left.callArgs->size(); ++i) {
            if (const int order =
                    compareSummary((*left.callArgs)[i],
                                   (*right.callArgs)[i],
                                   depth + 1)) {
                return order;
            }
        }
    }
    return 0;
}

int compareDep(const Summary::ClaimDep& left,
               const Summary::ClaimDep& right, int depth) {
    if (const int order = compareValue(left.path, right.path)) {
        return order;
    }
    if (const int order = compareValue(left.input, right.input)) {
        return order;
    }
    if (const int order = compareValue(left.delta, right.delta)) {
        return order;
    }
    if (const int order =
            compareValue(left.placeholderId, right.placeholderId)) {
        return order;
    }
    if (const int order = compareValue(left.identityPlaceholder,
                                       right.identityPlaceholder)) {
        return order;
    }
    if (const int order =
            compareValue(left.args.size(), right.args.size())) {
        return order;
    }
    if (!left.args.empty() &&
        &left.args.vec() == &right.args.vec()) {
        // Copies of one dependency share its recorded
        // arguments; walking them to confirm equality
        // at every claim depth was the quadratic term
        // under the set inserts.
        return 0;
    }
    for (size_t i = 0; i < left.args.size(); ++i) {
        if (const int order = compareSummary(left.args[i],
                                             right.args[i],
                                             depth + 1)) {
            return order;
        }
    }
    return 0;
}

// Lexicographic compare of two ordered maps whose
// values compare with `compareMapped`.
template <typename Map, typename CompareMapped>
int compareOrderedMap(const Map& left, const Map& right,
                      const CompareMapped& compareMapped) {
    auto leftIt = left.begin();
    auto rightIt = right.begin();
    while (leftIt != left.end() && rightIt != right.end()) {
        if (const int order =
                compareValue(leftIt->first, rightIt->first)) {
            return order;
        }
        if (const int order =
                compareMapped(leftIt->second, rightIt->second)) {
            return order;
        }
        ++leftIt;
        ++rightIt;
    }
    return compareValue(left.size(), right.size());
}

int compareSummary(const Summary& left, const Summary& right,
                   int depth) {
    if (&left == &right) {
        return 0;
    }
    if (depth > 512) {
        // The key truncated here ("<deep>"): summaries
        // differing only below the cap compared equal,
        // and the fixpoint's termination argument
        // rests on that, so keep it.
        return 0;
    }
    if (const int order =
            compareValue(left.unknown, right.unknown)) {
        return order;
    }
    const int claimsOrder = compareOrderedMap(
        left.claims, right.claims,
        [](const std::map<size_t, std::set<std::string>>& a,
           const std::map<size_t, std::set<std::string>>& b) {
            return compareOrderedMap(
                a, b,
                [](const std::set<std::string>& rootsA,
                   const std::set<std::string>& rootsB) {
                    auto itA = rootsA.begin();
                    auto itB = rootsB.begin();
                    while (itA != rootsA.end() &&
                           itB != rootsB.end()) {
                        if (const int order =
                                compareValue(*itA, *itB)) {
                            return order;
                        }
                        ++itA;
                        ++itB;
                    }
                    return compareValue(rootsA.size(),
                                        rootsB.size());
                });
        });
    if (claimsOrder != 0) {
        return claimsOrder;
    }
    const auto compareDeps = [depth](
                                 const std::map<
                                     std::string,
                                     std::map<
                                         size_t,
                                         std::set<
                                             Summary::ClaimDep>>>&
                                     a,
                                 const std::map<
                                     std::string,
                                     std::map<
                                         size_t,
                                         std::set<
                                             Summary::ClaimDep>>>&
                                     b) {
        return compareOrderedMap(
            a, b,
            [depth](const std::map<
                        size_t, std::set<Summary::ClaimDep>>& byA,
                    const std::map<
                        size_t, std::set<Summary::ClaimDep>>& byB) {
                return compareOrderedMap(
                    byA, byB,
                    [depth](
                        const std::set<Summary::ClaimDep>& depsA,
                        const std::set<Summary::ClaimDep>& depsB) {
                        auto itA = depsA.begin();
                        auto itB = depsB.begin();
                        while (itA != depsA.end() &&
                               itB != depsB.end()) {
                            if (const int order = compareDep(
                                    *itA, *itB, depth)) {
                                return order;
                            }
                            ++itA;
                            ++itB;
                        }
                        return compareValue(depsA.size(),
                                            depsB.size());
                    });
            });
    };
    if (const int order =
            compareDeps(left.paramDeps, right.paramDeps)) {
        return order;
    }
    if (const int order =
            compareDeps(left.callDeps, right.callDeps)) {
        return order;
    }
    // Dispatch terms are a multiset (the key sorted
    // the term keys): compare the sorted sequences.
    if (const int order = compareValue(left.dispatches.size(),
                                       right.dispatches.size())) {
        return order;
    }
    std::vector<const DispatchTerm*> leftTerms;
    std::vector<const DispatchTerm*> rightTerms;
    leftTerms.reserve(left.dispatches.size());
    rightTerms.reserve(right.dispatches.size());
    for (const DispatchTerm& term : left.dispatches) {
        leftTerms.push_back(&term);
    }
    for (const DispatchTerm& term : right.dispatches) {
        rightTerms.push_back(&term);
    }
    const auto byDispatch = [depth](const DispatchTerm* a,
                                    const DispatchTerm* b) {
        return compareDispatch(*a, *b, depth) < 0;
    };
    std::sort(leftTerms.begin(), leftTerms.end(), byDispatch);
    std::sort(rightTerms.begin(), rightTerms.end(), byDispatch);
    for (size_t i = 0; i < leftTerms.size(); ++i) {
        if (const int order = compareDispatch(*leftTerms[i],
                                              *rightTerms[i],
                                              depth)) {
            return order;
        }
    }
    if (left.closureOrigins != right.closureOrigins) {
        return left.closureOrigins <
                       right.closureOrigins
                   ? -1
                   : 1;
    }
    return 0;
}

bool pathHasPrefix(const std::string& path,
                   const std::string& prefix) {
    if (prefix.empty()) {
        return true;
    }
    if (path.size() <= prefix.size() ||
        path.rfind(prefix, 0) != 0) {
        return false;
    }
    const char next = path[prefix.size()];
    // `[]0`/`[]12` name a known literal element under the
    // element path `[]`: extracting any element may read
    // it, extracting that literal index reads exactly it
    // (plus the unknown-element path).
    return next == '.' || next == '[' ||
        (prefix.back() == ']' && next >= '0' && next <= '9');
}

// Path remainder after `prefix`, with a literal element
// index under `[]` consumed: the subvalue at `[]0.f`
// extracted at `[]` is the element's `.f`, not `0.f`.
std::string suffixAfter(const std::string& path,
                        const std::string& prefix) {
    std::string rest = path.substr(prefix.size());
    if (!prefix.empty() && prefix.back() == ']' &&
        !rest.empty() && rest.front() >= '0' &&
        rest.front() <= '9') {
        size_t digits = 0;
        while (digits < rest.size() && rest[digits] >= '0' &&
               rest[digits] <= '9') {
            ++digits;
        }
        rest = rest.substr(digits);
    }
    return rest;
}

bool addDispatch(Summary& target, DispatchTerm term) {
    for (const DispatchTerm& existing : target.dispatches) {
        if (compareDispatch(existing, term, 0) == 0) {
            return false;
        }
    }
    if (target.dispatches.size() >= 64) {
        // A summary that keeps growing dispatch terms
        // (a recursive maker through a bound) is not
        // proven: poison instead of guessing.
        target.unknown = true;
        target.dispatches.clear();
        return true;
    }
    target.dispatches.push_back(std::move(term));
    std::sort(target.dispatches.begin(), target.dispatches.end(),
              [](const DispatchTerm& left,
                 const DispatchTerm& right) {
                  return compareDispatch(left, right, 0) < 0;
              });
    return true;
}

} // namespace

bool FnClaimSummary::ClaimDep::operator<(
    const ClaimDep& other) const {
    return compareDep(*this, other, 0) < 0;
}

bool FnClaimSummary::operator==(const FnClaimSummary& other) const {
    return compareSummary(*this, other, 0) == 0;
}

bool FnClaimSummary::DispatchTerm::operator==(
    const DispatchTerm& other) const {
    return compareDispatch(*this, other, 0) == 0;
}

namespace {

// The effect key's old string form ordered Dispatch
// ("D") before Param ("P") before Root ("R") and
// spelled only the fields compared here -- the
// recorded invocation arguments and the dispatch
// live maximum were never part of it.
int compareEffectKey(const ClaimEffectSummary::Key& left,
                     const ClaimEffectSummary::Key& right) {
    const auto kindRank = [](ClaimEffectSummary::Key::Kind kind) {
        switch (kind) {
            case ClaimEffectSummary::Key::Kind::Dispatch:
                return 0;
            case ClaimEffectSummary::Key::Kind::Param:
                return 1;
            case ClaimEffectSummary::Key::Kind::Root:
                return 2;
        }
        return 3;
    };
    if (const int order =
            compareValue(kindRank(left.kind),
                         kindRank(right.kind))) {
        return order;
    }
    switch (left.kind) {
        case ClaimEffectSummary::Key::Kind::Root:
            return compareValue(left.root, right.root);
        case ClaimEffectSummary::Key::Kind::Param: {
            const auto& [leftPath, leftInput, leftDelta] =
                left.dep;
            const auto& [rightPath, rightInput, rightDelta] =
                right.dep;
            if (const int order =
                    compareValue(leftPath, rightPath)) {
                return order;
            }
            if (const int order =
                    compareValue(leftInput, rightInput)) {
                return order;
            }
            return compareValue(leftDelta, rightDelta);
        }
        case ClaimEffectSummary::Key::Kind::Dispatch:
            if (const int order = compareDispatch(
                    left.dispatch.term, right.dispatch.term, 0)) {
                return order;
            }
            return compareValue(left.dispatch.depth,
                                right.dispatch.depth);
    }
    return 0;
}

} // namespace

bool ClaimEffectSummary::Key::operator==(const Key& other) const {
    return compareEffectKey(*this, other) == 0;
}

bool ClaimEffectSummary::Key::operator<(const Key& other) const {
    return compareEffectKey(*this, other) < 0;
}

bool ClaimEffectSummary::operator==(
    const ClaimEffectSummary& other) const {
    if (unknown != other.unknown ||
        rootLiveMax != other.rootLiveMax ||
        paramLiveMax != other.paramLiveMax ||
        paramArgs.size() != other.paramArgs.size() ||
        livePairs != other.livePairs ||
        dispatches.size() != other.dispatches.size()) {
        return false;
    }
    for (const auto& [dep, argLists] : paramArgs) {
        const auto found = other.paramArgs.find(dep);
        if (found == other.paramArgs.end() ||
            found->second.size() != argLists.size()) {
            return false;
        }
        for (size_t i = 0; i < argLists.size(); ++i) {
            if (argLists[i].size() !=
                found->second[i].size()) {
                return false;
            }
            for (size_t j = 0; j < argLists[i].size(); ++j) {
                if (!(argLists[i][j] ==
                      found->second[i][j])) {
                    return false;
                }
            }
        }
    }
    // Dispatch effects as a multiset, as the sorted
    // key strings compared them.
    std::vector<const DispatchEffect*> left;
    std::vector<const DispatchEffect*> right;
    left.reserve(dispatches.size());
    right.reserve(other.dispatches.size());
    for (const DispatchEffect& effect : dispatches) {
        left.push_back(&effect);
    }
    for (const DispatchEffect& effect : other.dispatches) {
        right.push_back(&effect);
    }
    const auto compareEffect =
        [](const DispatchEffect& a, const DispatchEffect& b) {
            if (const int order =
                    compareDispatch(a.term, b.term, 0)) {
                return order;
            }
            if (const int order =
                    compareValue(a.depth, b.depth)) {
                return order;
            }
            return compareValue(a.liveMax, b.liveMax);
        };
    const auto byEffect = [&compareEffect](
                              const DispatchEffect* a,
                              const DispatchEffect* b) {
        return compareEffect(*a, *b) < 0;
    };
    std::sort(left.begin(), left.end(), byEffect);
    std::sort(right.begin(), right.end(), byEffect);
    for (size_t i = 0; i < left.size(); ++i) {
        if (compareEffect(*left[i], *right[i]) != 0) {
            return false;
        }
    }
    return true;
}

Summary unknownClaimSummary() {
    Summary summary;
    summary.unknown = true;
    return summary;
}

bool unionClaimSummary(Summary& target, const Summary& source) {
    bool changed = source.unknown && !target.unknown;
    target.unknown = target.unknown || source.unknown;
    for (const auto& [path, byDepth] : source.claims) {
        for (const auto& [depth, roots] : byDepth) {
            const auto pathIt = target.claims.find(path);
            if (pathIt == target.claims.end() ||
                !pathIt->second.contains(depth)) {
                changed = true;
            }
            std::set<std::string>& into =
                target.claims[path][depth];
            for (const std::string& root : roots) {
                changed = into.insert(root).second || changed;
            }
        }
    }
    const auto unionDeps = [&changed](
                               std::map<
                                   std::string,
                                   std::map<
                                       size_t,
                                       std::set<
                                           Summary::ClaimDep>>>&
                                   into,
                               const std::map<
                                   std::string,
                                   std::map<
                                       size_t,
                                       std::set<
                                           Summary::ClaimDep>>>&
                                   from) {
        for (const auto& [path, byDepth] : from) {
            for (const auto& [depth, deps] : byDepth) {
                const auto pathIt = into.find(path);
                if (pathIt == into.end() ||
                    !pathIt->second.contains(depth)) {
                    changed = true;
                }
                std::set<Summary::ClaimDep>& target =
                    into[path][depth];
                for (const Summary::ClaimDep& dep : deps) {
                    changed =
                        target.insert(dep).second || changed;
                }
            }
        }
    };
    unionDeps(target.paramDeps, source.paramDeps);
    unionDeps(target.callDeps, source.callDeps);
    for (const std::string& origin :
         source.closureOrigins) {
        changed =
            target.closureOrigins.insert(origin).second ||
            changed;
    }
    for (const DispatchTerm& term : source.dispatches) {
        changed = addDispatch(target, term) || changed;
    }
    return changed;
}

Summary prefixedClaimSummary(const Summary& source,
                             const std::string& prefix) {
    Summary result;
    result.unknown = source.unknown;
    result.closureOrigins = source.closureOrigins;
    for (const auto& [path, byDepth] : source.claims) {
        result.claims[prefix + path] = byDepth;
    }
    for (const auto& [path, byDepth] : source.paramDeps) {
        result.paramDeps[prefix + path] = byDepth;
    }
    for (const auto& [path, byDepth] : source.callDeps) {
        result.callDeps[prefix + path] = byDepth;
    }
    for (DispatchTerm term : source.dispatches) {
        term.path = prefix + term.path;
        addDispatch(result, std::move(term));
    }
    return result;
}

// The sub-summary at one place path, rebased to "".
Summary claimSummaryAtPath(const Summary& source,
                           const std::string& path) {
    Summary result;
    result.unknown = source.unknown;
    result.closureOrigins = source.closureOrigins;
    for (const auto& [candidate, byDepth] : source.claims) {
        if (candidate == path) {
            for (const auto& [depth, roots] : byDepth) {
                result.claims[""][depth].insert(
                    roots.begin(), roots.end());
            }
        } else if (pathHasPrefix(candidate, path)) {
            for (const auto& [depth, roots] : byDepth) {
                result.claims[suffixAfter(candidate, path)]
                             [depth]
                    .insert(roots.begin(), roots.end());
            }
        } else if (!path.empty() &&
                   (candidate.empty() ||
                    (pathHasPrefix(path, candidate) &&
                     !(path.size() > candidate.size() &&
                       path[candidate.size()] >= '0' &&
                       path[candidate.size()] <= '9')))) {
            // The literal-element refinement (`[]` read
            // at `[]0`) is excluded: claimSummaryAtElement
            // owns that matching, and propagating it here
            // made a seeded container's future element
            // claim read as already held in a body
            // recheck, rejecting the legal claim through
            // it beside a different Pool.
            // The claim sits above the place: it was
            // stored at an unknown subplace of this
            // value (a bound dispatch may store the
            // claimer anywhere inside its receiver), so
            // extracting any subvalue may read it.
            // Dropping it let a claimer stored through
            // generic dispatch be called beside a live
            // handle (integrasi42 audit).
            for (const auto& [depth, roots] : byDepth) {
                result.claims[""][depth].insert(
                    roots.begin(), roots.end());
            }
        }
    }
    for (const auto& [candidate, byDepth] : source.paramDeps) {
        if (candidate == path) {
            result.paramDeps[""] = byDepth;
        } else if (pathHasPrefix(candidate, path)) {
            result.paramDeps[suffixAfter(candidate, path)] =
                byDepth;
        } else if (candidate.empty() ||
                   pathHasPrefix(path, candidate)) {
            // The dependency sits above the place: the whole
            // input value (or the subvalue at `candidate`)
            // flows into this value, so the extracted
            // subvalue claims what the matching subvalue of
            // the input claims. Without this, extracting an
            // element/payload/field from a parameter
            // container dropped the symbolic claim entirely
            // and a second live claim through the extracted
            // closure passed `check` to panic at runtime.
            const std::string remainder =
                path.substr(candidate.size());
            for (const auto& [depth, deps] : byDepth) {
                for (auto dep : deps) {
                    dep.path += remainder;
                    result.paramDeps[""][depth].insert(
                        std::move(dep));
                }
            }
        }
    }
    for (const auto& [candidate, byDepth] : source.callDeps) {
        if (candidate == path) {
            result.callDeps[""] = byDepth;
        } else if (pathHasPrefix(candidate, path)) {
            result.callDeps[suffixAfter(candidate, path)] =
                byDepth;
        } else if (candidate.empty() ||
                   pathHasPrefix(path, candidate)) {
            // The call dependency sits above the place,
            // exactly as the parameter dependency above:
            // extracting `x.f` from a closure parameter
            // seed for the whole `x` selects the `.f`
            // subplace of the call argument. Dropping
            // it lost the claim through an accessor
            // closure (`|x| x.f()`) and through a
            // generic helper invoking its `fn`
            // parameter with it (integrasi45 audit,
            // Koda integrasi40 residual).
            const std::string remainder =
                path.substr(candidate.size());
            for (const auto& [depth, deps] : byDepth) {
                for (auto dep : deps) {
                    dep.path += remainder;
                    result.callDeps[""][depth].insert(
                        std::move(dep));
                }
            }
        }
    }
    for (DispatchTerm term : source.dispatches) {
        if (term.path == path) {
            term.path.clear();
            addDispatch(result, std::move(term));
        } else if (pathHasPrefix(term.path, path)) {
            term.path = suffixAfter(term.path, path);
            addDispatch(result, std::move(term));
        } else if (pathHasPrefix(path, term.path)) {
            // The dispatch result sits above the place:
            // the place is a subvalue of its result.
            term.resultPath += path.substr(term.path.size());
            term.path.clear();
            addDispatch(result, std::move(term));
        }
    }
    return result;
}

Summary claimSummaryAtElement(
    const Summary& source,
    const std::optional<size_t>& literalIndex) {
    if (!literalIndex.has_value()) {
        return claimSummaryAtPath(source, "[]");
    }
    Summary unknownElement = source;
    const auto isLiteralElementPath =
        [](const std::string& path) {
            return path.size() > 2 && path.rfind("[]", 0) == 0 &&
                path[2] >= '0' && path[2] <= '9';
        };
    for (auto it = unknownElement.claims.begin();
         it != unknownElement.claims.end();) {
        it = isLiteralElementPath(it->first)
            ? unknownElement.claims.erase(it)
            : std::next(it);
    }
    for (auto it = unknownElement.paramDeps.begin();
         it != unknownElement.paramDeps.end();) {
        it = isLiteralElementPath(it->first)
            ? unknownElement.paramDeps.erase(it)
            : std::next(it);
    }
    for (auto it = unknownElement.callDeps.begin();
         it != unknownElement.callDeps.end();) {
        it = isLiteralElementPath(it->first)
            ? unknownElement.callDeps.erase(it)
            : std::next(it);
    }
    std::erase_if(unknownElement.dispatches,
                  [&](const DispatchTerm& term) {
                      return isLiteralElementPath(term.path);
                  });
    Summary result = claimSummaryAtPath(
        unknownElement, "[]");
    unionClaimSummary(
        result,
        claimSummaryAtPath(
            source, "[]" + std::to_string(*literalIndex)));
    return result;
}

// Calling the value once: depth d of the result is depth
// d + 1 of the callee value. Depth-1 claims become the
// immediate claim of the call result itself, which the
// caller stamps from the callee summary before shifting.
Summary shiftedDownClaimSummary(const Summary& source) {
    Summary result;
    result.unknown = source.unknown;
    result.closureOrigins = source.closureOrigins;
    for (const auto& [path, byDepth] : source.claims) {
        for (const auto& [depth, roots] : byDepth) {
            if (depth >= 2) {
                result.claims[path][depth - 1].insert(
                    roots.begin(), roots.end());
            }
        }
    }
    for (const auto& [path, byDepth] : source.paramDeps) {
        for (const auto& [depth, deps] : byDepth) {
            for (auto dep : deps) {
                dep.delta += 1;
                if (depth == 0) {
                    result.paramDeps[path][0].insert(
                        std::move(dep));
                } else if (depth >= 2) {
                    result.paramDeps[path][depth - 1].insert(
                        std::move(dep));
                }
            }
        }
    }
    for (const auto& [path, byDepth] : source.callDeps) {
        for (const auto& [depth, deps] : byDepth) {
            if (depth >= 2) {
                result.callDeps[path][depth - 1].insert(
                    deps.begin(), deps.end());
            }
        }
    }
    for (DispatchTerm term : source.dispatches) {
        term.depthDelta -= 1;
        if (term.onlyDepth == 1) {
            continue; // became the immediate claim
        }
        if (term.onlyDepth > 1) {
            term.onlyDepth -= 1;
        }
        addDispatch(result, std::move(term));
    }
    return result;
}

// A closure whose body returns `inner`: depth d + 1 of
// the closure is depth d of the returned value.
Summary shiftedUpClaimSummary(const Summary& inner) {
    Summary result;
    result.unknown = inner.unknown;
    result.closureOrigins = inner.closureOrigins;
    // Depths saturate at kMaxClaimDepth instead of
    // dropping: a claim deeper than the cap is still a
    // claim, recorded at the cap. Dropping it made a
    // deeply nested closure/maker claim invisible, so
    // calling it beside a live handle passed check and
    // panicked `already taken` at runtime. Saturation
    // is conservative only for a partial invocation
    // beside a live handle past the cap; at or below
    // the cap the depth is exact, so a partial
    // invocation that does not claim yet stays legal.
    for (const auto& [path, byDepth] : inner.claims) {
        for (const auto& [depth, roots] : byDepth) {
            if (depth >= 1) {
                result.claims[path][std::min(
                    depth + 1, kMaxClaimDepth)]
                    .insert(roots.begin(), roots.end());
            }
        }
    }
    for (const auto& [path, byDepth] : inner.paramDeps) {
        for (const auto& [depth, deps] : byDepth) {
            for (auto dep : deps) {
                dep.delta -= 1;
                if (depth == 0) {
                    result.paramDeps[path][0].insert(
                        std::move(dep));
                } else {
                    result.paramDeps[path][std::min(
                        depth + 1, kMaxClaimDepth)]
                        .insert(std::move(dep));
                }
            }
        }
    }
    for (const auto& [path, byDepth] : inner.callDeps) {
        for (const auto& [depth, deps] : byDepth) {
            if (depth >= 1) {
                result.callDeps[path][std::min(
                    depth + 1, kMaxClaimDepth)]
                    .insert(deps.begin(), deps.end());
            }
        }
    }
    for (DispatchTerm term : inner.dispatches) {
        term.depthDelta = std::min(
            term.depthDelta + 1,
            static_cast<int>(kMaxClaimDepth));
        if (term.onlyDepth > 0) {
            term.onlyDepth = std::min(
                term.onlyDepth + 1, kMaxClaimDepth);
        }
        addDispatch(result, std::move(term));
    }
    return result;
}

Summary substituteClaimSummaryTypes(
    Summary summary,
    const std::unordered_map<std::string, ResolvedType>& bindings) {
    if (bindings.empty()) {
        return summary;
    }
    for (DispatchTerm& term : summary.dispatches) {
        term.receiverType =
            substituteType(term.receiverType, bindings);
        for (ResolvedType& arg : term.contractArgs) {
            arg = substituteType(arg, bindings);
        }
        for (Summary& input : term.inputs) {
            input = substituteClaimSummaryTypes(
                std::move(input), bindings);
        }
        if (term.callArgs.has_value()) {
            for (Summary& arg : *term.callArgs) {
                arg = substituteClaimSummaryTypes(
                    std::move(arg), bindings);
            }
        }
        for (Summary& input : term.inputs) {
            input = substituteClaimSummaryTypes(
                std::move(input), bindings);
        }
    }
    return summary;
}

Summary applyClaimSummary(
    const Summary& callee,
    const std::vector<Summary>& inputs,
    const std::unordered_map<std::string, ResolvedType>*
        typeBindings) {
    Summary result;
    result.unknown = callee.unknown;
    result.claims = callee.claims;
    // Recorded invocation arguments substituted once
    // per distinct argument list: a wildcard
    // dependency re-derives them at every claim depth
    // otherwise, and copies of the dependency share
    // the list, so its address names it.
    // The substituted list plus its shared form: a
    // wildcard dependency reuses both at every claim
    // depth instead of copying the vector (and, when
    // recording it on an inner dependency, copying
    // every argument summary into a fresh shared
    // list) 256 times.
    struct InvocationArgs {
        std::vector<Summary> args;
        Summary::SharedClaimArgs shared;
    };
    std::map<const std::vector<Summary>*, InvocationArgs>
        invocationCache;
    // Composed call dependencies, cached per
    // (input, input path, delta, wildcard, shifted
    // depth, invocation list): a wildcard dependency
    // whose actual call dependencies sit at depth 0
    // composes the identical summary at every claim
    // depth. Nullopt caches the empty composition.
    std::map<std::tuple<size_t, std::string, int, bool,
                        size_t, std::string,
                        const std::vector<Summary>*>,
             std::optional<Summary>>
        composedCache;
    // Result by-depth maps by full result path: a
    // wildcard depth reuses the map instead of
    // re-walking the ordered result map (and its
    // string comparisons) 256 times. Result map
    // nodes are stable across inserts, and the short
    // path keys stay in small-string storage.
    using ClaimsByDepth =
        std::map<size_t, std::set<std::string>>;
    using DepsByDepth =
        std::map<size_t, std::set<Summary::ClaimDep>>;
    std::unordered_map<std::string, ClaimsByDepth*>
        claimsTargetCache;
    std::unordered_map<std::string, DepsByDepth*>
        paramDepsTargetCache;
    std::unordered_map<std::string, DepsByDepth*>
        callDepsTargetCache;
    const auto claimsTarget =
        [&](const std::string& base,
            const std::string& suffix) -> ClaimsByDepth& {
        std::string full = base + suffix;
        const auto found = claimsTargetCache.find(full);
        if (found != claimsTargetCache.end()) {
            return *found->second;
        }
        ClaimsByDepth& target = result.claims[full];
        claimsTargetCache.emplace(std::move(full), &target);
        return target;
    };
    const auto depsTarget =
        [&](std::map<std::string, DepsByDepth>& into,
            std::unordered_map<std::string, DepsByDepth*>&
                cache,
            const std::string& base,
            const std::string& suffix) -> DepsByDepth& {
        std::string full = base + suffix;
        const auto found = cache.find(full);
        if (found != cache.end()) {
            return *found->second;
        }
        DepsByDepth& target = into[full];
        cache.emplace(std::move(full), &target);
        return target;
    };
    // How the returned value claims through its own
    // call arguments does not depend on the maker's
    // inputs; it rides through unchanged.
    result.callDeps = callee.callDeps;
    for (const auto& [path, byDepth] : callee.paramDeps) {
        // The wildcard dependency set is the same at
        // every depth; building its ordered map (a
        // ClaimDep copy and a tree node per dependency)
        // once per depth was quadratic allocation
        // traffic on a saturated summary. A depth with
        // its own dependencies merges into a copy,
        // exactly the old union (wildcard wins).
        std::map<Summary::ClaimDep, bool> wildcardDeps;
        if (const auto all = byDepth.find(0);
            all != byDepth.end()) {
            for (const auto& dep : all->second) {
                wildcardDeps[dep] = true;
            }
        }
        for (size_t depth = 1; depth <= kMaxClaimDepth; ++depth) {
            const auto at = byDepth.find(depth);
            if (at == byDepth.end() &&
                wildcardDeps.empty()) {
                continue;
            }
            std::map<Summary::ClaimDep, bool> mergedDeps;
            const std::map<Summary::ClaimDep, bool>* depsPtr =
                &wildcardDeps;
            if (at != byDepth.end()) {
                for (const auto& dep : at->second) {
                    mergedDeps[dep] = false;
                }
                for (const auto& [dep, wildcard] :
                     wildcardDeps) {
                    mergedDeps[dep] = wildcard;
                }
                depsPtr = &mergedDeps;
            }
            for (const auto& [dep, wildcard] : *depsPtr) {
                const std::string& inputPath = dep.path;
                const size_t input = dep.input;
                const int delta = dep.delta;
                if (input >= inputs.size()) {
                    result.unknown = true;
                    continue;
                }
                const Summary& actual = inputs[input];
                long shifted =
                    static_cast<long>(depth) + delta;
                if (shifted < 1) {
                    continue;
                }
                // Saturate, never drop (see
                // shiftedUpClaimSummary).
                shifted = std::min(
                    shifted,
                    static_cast<long>(kMaxClaimDepth));
                if (actual.unknown) {
                    // Unknown poisons the result, but the
                    // actual's proven claims and
                    // dependencies still compose: dropping
                    // them erased a known claim root
                    // whenever an unknown side merged in.
                    result.unknown = true;
                }
                // The recorded invocation arguments,
                // substituted into this namespace once:
                // composing the actual's call
                // dependencies below uses them, and a
                // symbolic actual (the input is itself a
                // parameter seed) records them on its
                // identity dependency.
                static const std::vector<Summary>
                    noInvocationArgs;
                const std::vector<Summary>* invocationArgs =
                    &noInvocationArgs;
                const Summary::SharedClaimArgs*
                    invocationShared = nullptr;
                if (!dep.args.empty()) {
                    auto cached =
                        invocationCache.find(&dep.args.vec());
                    if (cached == invocationCache.end()) {
                        InvocationArgs built;
                        for (const Summary& arg : dep.args) {
                            built.args.push_back(
                                applyClaimSummary(
                                    arg, inputs,
                                    typeBindings));
                        }
                        built.shared = built.args;
                        cached = invocationCache
                                     .emplace(&dep.args.vec(),
                                              std::move(built))
                                     .first;
                    }
                    invocationArgs = &cached->second.args;
                    invocationShared =
                        &cached->second.shared;
                }
                // Every subpath of the input value flows
                // under the result path: an identity or
                // parameter forwarder of a Holder keeps
                // the field claim at ".f", not only the
                // whole-value claim at "".
                for (const auto& [actualPath, actualByDepth] :
                     actual.claims) {
                    std::string suffix;
                    if (actualPath == inputPath) {
                        suffix.clear();
                    } else if (pathHasPrefix(actualPath,
                                             inputPath)) {
                        suffix =
                            suffixAfter(actualPath, inputPath);
                    } else {
                        continue;
                    }
                    const auto depthIt = actualByDepth.find(
                        static_cast<size_t>(shifted));
                    if (depthIt != actualByDepth.end()) {
                        claimsTarget(path, suffix)[depth]
                            .insert(depthIt->second.begin(),
                                    depthIt->second.end());
                    }
                }
                for (const auto& [actualPath, actualByDepth] :
                     actual.paramDeps) {
                    std::string suffix;
                    std::string depPathAppend;
                    if (actualPath == inputPath) {
                        suffix.clear();
                    } else if (pathHasPrefix(actualPath,
                                             inputPath)) {
                        suffix =
                            suffixAfter(actualPath, inputPath);
                    } else if (pathHasPrefix(inputPath,
                                             actualPath)) {
                        // The dependency sits above the
                        // selected place: the actual is a
                        // parameter seed for the whole
                        // input value (`outer(h)` forwarding
                        // to `inner(ref h)`, whose event
                        // selects the `.f` field of its
                        // input), so the composed
                        // dependency selects that subplace
                        // of the seed's input. Dropping it
                        // lost the claim across the second
                        // helper layer and a second live
                        // claim passed `check` to panic at
                        // runtime (integrasi45 audit, Koda
                        // integrasi40 residual).
                        depPathAppend =
                            inputPath.substr(actualPath.size());
                    } else {
                        continue;
                    }
                    // The shifted-depth and wildcard
                    // dependency sets feed the result set
                    // directly: building their union set
                    // first (a tree node and a ClaimDep
                    // copy per dependency, per depth)
                    // only deduplicated what the result
                    // set deduplicates anyway.
                    const auto atDeps = actualByDepth.find(
                        static_cast<size_t>(shifted));
                    const auto allDeps =
                        actualByDepth.find(0);
                    const std::set<Summary::ClaimDep>*
                        depSets[2] = {
                            atDeps != actualByDepth.end()
                                ? &atDeps->second
                                : nullptr,
                            allDeps != actualByDepth.end()
                                ? &allDeps->second
                                : nullptr};
                    for (const auto* depSet : depSets) {
                      if (!depSet) {
                        continue;
                      }
                      for (auto innerDep : *depSet) {
                        innerDep.delta += delta;
                        innerDep.path += depPathAppend;
                        if (!invocationArgs->empty() &&
                            innerDep.args.empty() &&
                            innerDep.identityPlaceholder) {
                            // The actual is a parameter
                            // seed itself
                            // (`call_with2(g, f)` forwarding
                            // to `call_with(g, f)`, or a
                            // method forwarding its dispatch
                            // parameter, whose seed index is
                            // shifted by `self`): invoking
                            // it with the recorded arguments
                            // is invoking the seed with them,
                            // whatever index the seed carries
                            // in this namespace. Dropping the
                            // arguments made the composed
                            // dependency name a dispatch
                            // invoked with nothing, and the
                            // claim through the claiming
                            // argument vanished inside a
                            // closure summary.
                            innerDep.args = *invocationShared;
                        }
                        depsTarget(result.paramDeps,
                                   paramDepsTargetCache, path,
                                   suffix)[depth]
                            .insert(std::move(innerDep));
                      }
                    }
                }
                // When the dependency records the
                // invocation arguments, the actual's
                // call dependencies are consumed by
                // that invocation (composed below), not
                // carried as the result's own: carrying
                // them would demand arguments the result
                // is never called with and poison its
                // summary unknown.
                static const std::map<
                    std::string,
                    std::map<size_t,
                             std::set<Summary::ClaimDep>>>
                    noCallDeps;
                for (const auto& [actualPath, actualByDepth] :
                     dep.args.empty() ? actual.callDeps
                                      : noCallDeps) {
                    std::string suffix;
                    if (actualPath == inputPath) {
                        suffix.clear();
                    } else if (pathHasPrefix(actualPath,
                                             inputPath)) {
                        suffix =
                            suffixAfter(actualPath, inputPath);
                    } else {
                        continue;
                    }
                    const auto depthIt = actualByDepth.find(
                        static_cast<size_t>(shifted));
                    if (depthIt != actualByDepth.end()) {
                        depsTarget(result.callDeps,
                                   callDepsTargetCache, path,
                                   suffix)[depth]
                            .insert(depthIt->second.begin(),
                                    depthIt->second.end());
                    }
                    if (wildcard) {
                        if (const auto all =
                                actualByDepth.find(0);
                            all != actualByDepth.end()) {
                            depsTarget(result.callDeps,
                                       callDepsTargetCache,
                                       path, suffix)[depth]
                                .insert(all->second.begin(),
                                        all->second.end());
                        }
                    }
                }
                if (!dep.args.empty()) {
                    // Call dependencies at and below the
                    // input path compose with the recorded
                    // invocation arguments, the composed
                    // claim landing under that suffix:
                    // skipping suffixed dependencies
                    // (`|x| Holder { f: x.f }` at `.f`)
                    // lost a generic accessor's Holder
                    // claim (integrasi51 residual). The
                    // shifted depth matters only when a
                    // composed map carries it.
                    std::map<std::string,
                             std::set<Summary::ClaimDep>>
                        callDepsBySuffix;
                    bool anyShifted = false;
                    for (const auto& [actualPath,
                                      actualByDepth] :
                         actual.callDeps) {
                        std::string suffix;
                        if (actualPath == inputPath) {
                            suffix.clear();
                        } else if (pathHasPrefix(actualPath,
                                                 inputPath)) {
                            suffix = suffixAfter(actualPath,
                                                 inputPath);
                        } else {
                            continue;
                        }
                        if (const auto depthIt =
                                actualByDepth.find(
                                    static_cast<size_t>(shifted));
                            depthIt != actualByDepth.end()) {
                            anyShifted = true;
                            callDepsBySuffix[suffix].insert(
                                depthIt->second.begin(),
                                depthIt->second.end());
                        }
                        if (wildcard) {
                            if (const auto all =
                                    actualByDepth.find(0);
                                all != actualByDepth.end()) {
                                callDepsBySuffix[suffix]
                                    .insert(all->second.begin(),
                                            all->second.end());
                            }
                        }
                    }
                    for (const auto& [suffix, actualCallDeps] :
                         callDepsBySuffix) {
                    const size_t effectiveShifted =
                        anyShifted
                            ? static_cast<size_t>(shifted)
                            : size_t{0};
                    const auto composedKey = std::tuple{
                        input, inputPath, delta, wildcard,
                        effectiveShifted, suffix,
                        &dep.args.vec()};
                    const auto cachedComposed =
                        composedCache.find(composedKey);
                    const Summary* composedPtr = nullptr;
                    if (cachedComposed !=
                        composedCache.end()) {
                        if (cachedComposed->second
                                .has_value()) {
                            composedPtr =
                                &*cachedComposed->second;
                        }
                    } else if (!actualCallDeps.empty()) {
                        // The recorded invocation
                        // arguments are summaries in the
                        // callee's input namespace
                        // (`call_with(g, f)` records `f`
                        // as input 1): substitute the
                        // actual inputs before composing,
                        // or the composed dependency
                        // names a callee input index in
                        // the caller's namespace and the
                        // claim vanishes inside a closure
                        // summary.
                        composedPtr =
                            &*composedCache
                                  .emplace(
                                      composedKey,
                                      applyClaimCallDeps(
                                          actualCallDeps,
                                          *invocationArgs))
                                  .first->second;
                    } else {
                        composedCache.emplace(composedKey,
                                              std::nullopt);
                    }
                    if (composedPtr) {
                        const Summary& composed =
                            *composedPtr;
                        if (composed.unknown) {
                            result.unknown = true;
                        }
                        for (const auto& [composedPath,
                                          byDepth] :
                             composed.claims) {
                            if (const auto depthIt =
                                    byDepth.find(1);
                                depthIt != byDepth.end()) {
                                claimsTarget(
                                    path,
                                    suffix + composedPath)
                                        [depth]
                                    .insert(depthIt->second.begin(),
                                            depthIt->second.end());
                            }
                        }
                        for (const auto& [composedPath,
                                          byDepth] :
                             composed.paramDeps) {
                            if (const auto depthIt =
                                    byDepth.find(1);
                                depthIt != byDepth.end()) {
                                depsTarget(
                                    result.paramDeps,
                                    paramDepsTargetCache, path,
                                    suffix + composedPath)[depth]
                                    .insert(depthIt->second.begin(),
                                            depthIt->second.end());
                            }
                        }
                        for (const auto& [composedPath,
                                          byDepth] :
                             composed.callDeps) {
                            if (const auto depthIt =
                                    byDepth.find(1);
                                depthIt != byDepth.end()) {
                                depsTarget(
                                    result.callDeps,
                                    callDepsTargetCache, path,
                                    suffix + composedPath)[depth]
                                    .insert(depthIt->second.begin(),
                                            depthIt->second.end());
                            }
                        }
                        for (DispatchTerm term :
                             composed.dispatches) {
                            term.path =
                                path + suffix + term.path;
                            if (term.onlyDepth == 1) {
                                term.onlyDepth = depth;
                            }
                            addDispatch(result, std::move(term));
                        }
                    }
                    }
                }
                for (DispatchTerm term : actual.dispatches) {
                    if (term.path == inputPath) {
                        term.path.clear();
                    } else if (pathHasPrefix(term.path,
                                             inputPath)) {
                        term.path =
                            suffixAfter(term.path, inputPath);
                    } else if (pathHasPrefix(inputPath,
                                             term.path)) {
                        term.resultPath +=
                            inputPath.substr(term.path.size());
                        term.path.clear();
                    } else {
                        continue;
                    }
                    if (wildcard) {
                        if (term.onlyDepth > 0) {
                            const long resultDepth =
                                static_cast<long>(term.onlyDepth) -
                                delta;
                            if (resultDepth < 1) {
                                continue;
                            }
                            term.onlyDepth =
                                static_cast<size_t>(resultDepth);
                        }
                    } else {
                        if (term.onlyDepth > 0 &&
                            term.onlyDepth !=
                                static_cast<size_t>(shifted)) {
                            continue;
                        }
                        term.onlyDepth = depth;
                    }
                    term.path = path + term.path;
                    term.depthDelta +=
                        static_cast<int>(depth) -
                        static_cast<int>(shifted);
                    addDispatch(result, std::move(term));
                }
            }
        }
    }
    for (DispatchTerm term : callee.dispatches) {
        for (Summary& input : term.inputs) {
            input = applyClaimSummary(input, inputs, typeBindings);
        }
        if (term.callArgs.has_value()) {
            for (Summary& arg : *term.callArgs) {
                arg = applyClaimSummary(
                    arg, inputs, typeBindings);
            }
        }
        if (typeBindings) {
            term.receiverType =
                substituteType(term.receiverType, *typeBindings);
            for (ResolvedType& arg : term.contractArgs) {
                arg = substituteType(arg, *typeBindings);
            }
        }
        addDispatch(result, std::move(term));
    }
    return result;
}


void routeClosureClaimDeps(
    Summary& summary,
    const std::set<std::string>& ownPlaceholderIds) {
    // Only a depth-0/1 dependency names this closure's
    // own call: a deeper dependency names the call of a
    // value this closure returns (a maker closure
    // returning a dispatch closure, `|| |f| apply(f)`),
    // whose argument is supplied at that later call, not
    // a parameter of the enclosing frame. Routing the
    // deeper call dependency to a parameter dependency
    // renamed the returned dispatch's argument as an
    // enclosing input, and the claim through the
    // claiming closure handed to it vanished beside a
    // live handle. Likewise a deeper parameter
    // dependency on this closure's own argument (the
    // returned value calls it) composes at this
    // closure's call site, not at the returned value's.
    for (auto& [path, byDepth] : summary.callDeps) {
        for (auto& [depDepth, deps] : byDepth) {
            std::set<Summary::ClaimDep> kept;
            for (auto dep : deps) {
                if (depDepth <= 1 &&
                    !dep.placeholderId.empty() &&
                    !ownPlaceholderIds.contains(
                        dep.placeholderId)) {
                    summary.paramDeps[path][depDepth]
                        .insert(dep);
                } else {
                    if (!dep.placeholderId.empty()) {
                        // Bound to this closure's own
                        // call arguments: a call site
                        // composes it with the actual
                        // argument instead of recording
                        // it as an unknown parameter's
                        // invocation. Without this, a
                        // stored dispatch closure
                        // (`|f| apply(f)` in a field,
                        // element, or local) called with
                        // a claiming closure beside a
                        // live handle lost the claim.
                        dep.identityPlaceholder = false;
                    }
                    kept.insert(std::move(dep));
                }
            }
            deps = std::move(kept);
        }
    }
    for (auto& [path, byDepth] : summary.paramDeps) {
        for (auto& [depDepth, deps] : byDepth) {
            std::set<Summary::ClaimDep> kept;
            for (auto dep : deps) {
                if (depDepth <= 1 &&
                    !dep.placeholderId.empty() &&
                    ownPlaceholderIds.contains(
                        dep.placeholderId)) {
                    dep.identityPlaceholder = false;
                    summary.callDeps[path][depDepth]
                        .insert(std::move(dep));
                } else {
                    kept.insert(std::move(dep));
                }
            }
            deps = std::move(kept);
        }
    }
}

namespace {

// Substitute parameter seed dependencies inside an
// invocation-argument summary with the actual call
// arguments of the closure that owns the seeds. A
// stored dispatch forwarder (`|g, f| call_with(g, f)`)
// records `f` itself as the invocation argument of
// `g`: that summary is the seed dependency on call
// argument 1, and composing it without substitution
// recorded an invocation of an unknown parameter
// instead of the claiming closure actually handed
// over, so the claim vanished.
Summary substituteSeedDeps(const Summary& arg,
                           const std::vector<Summary>& inputs,
                           int depth) {
    if (depth > 32) {
        Summary preserved = arg;
        preserved.unknown = true;
        return preserved;
    }
    Summary result;
    result.unknown = arg.unknown;
    result.claims = arg.claims;
    result.dispatches = arg.dispatches;
    const auto placeValue = [&](Summary& into,
                                const std::string& path,
                                size_t atDepth,
                                const Summary& value) {
        if (value.unknown) {
            into.unknown = true;
        }
        for (const auto& [valuePath, byDepth] :
             value.claims) {
            for (const auto& [claimDepth, roots] :
                 byDepth) {
                const size_t placed =
                    claimDepth == 0
                        ? atDepth
                        : std::min(atDepth + claimDepth - 1,
                                   kMaxClaimDepth);
                into.claims[path + valuePath][placed]
                    .insert(roots.begin(), roots.end());
            }
        }
        for (const auto& [valuePath, byDepth] :
             value.paramDeps) {
            for (const auto& [depDepth, deps] : byDepth) {
                const size_t placed =
                    depDepth == 0
                        ? size_t{0}
                        : std::min(atDepth + depDepth - 1,
                                   kMaxClaimDepth);
                into.paramDeps[path + valuePath][placed]
                    .insert(deps.begin(), deps.end());
            }
        }
        for (const auto& [valuePath, byDepth] :
             value.callDeps) {
            for (const auto& [depDepth, deps] : byDepth) {
                const size_t placed =
                    depDepth == 0
                        ? size_t{0}
                        : std::min(atDepth + depDepth - 1,
                                   kMaxClaimDepth);
                into.callDeps[path + valuePath][placed]
                    .insert(deps.begin(), deps.end());
            }
        }
        for (DispatchTerm term : value.dispatches) {
            term.path = path + term.path;
            if (term.onlyDepth > 0) {
                term.onlyDepth = std::min(
                    atDepth + term.onlyDepth - 1,
                    kMaxClaimDepth);
            }
            term.depthDelta +=
                static_cast<int>(atDepth) - 1;
            addDispatch(into, std::move(term));
        }
    };
    const auto substituteDeps =
        [&](const std::map<std::string,
                           std::map<size_t,
                                    std::set<Summary::ClaimDep>>>&
                source,
            std::map<std::string,
                     std::map<size_t,
                              std::set<Summary::ClaimDep>>>&
                target) {
            for (const auto& [path, byDepth] : source) {
                for (const auto& [depDepth, deps] :
                     byDepth) {
                    for (const auto& dep : deps) {
                        if (dep.placeholderId.empty()) {
                            Summary::ClaimDep kept = dep;
                            if (!kept.args.empty()) {
                                std::vector<Summary>
                                    substituted;
                                substituted.reserve(
                                    kept.args.size());
                                for (const Summary& nested :
                                     kept.args) {
                                    substituted.push_back(
                                        substituteSeedDeps(
                                            nested, inputs,
                                            depth + 1));
                                }
                                kept.args =
                                    std::move(substituted);
                            }
                            target[path][depDepth].insert(
                                std::move(kept));
                            continue;
                        }
                        if (dep.input >= inputs.size()) {
                            result.unknown = true;
                            continue;
                        }
                        Summary value = claimSummaryAtPath(
                            inputs[dep.input], dep.path);
                        if (!dep.args.empty()) {
                            // The seed value is invoked
                            // with recorded arguments:
                            // compose its call
                            // dependencies with them
                            // (substituted first), keeping
                            // its own depth-1 claims.
                            std::vector<Summary> nestedArgs;
                            for (const Summary& nested :
                                 dep.args) {
                                nestedArgs.push_back(
                                    substituteSeedDeps(
                                        nested, inputs,
                                        depth + 1));
                            }
                            Summary event;
                            event.unknown = value.unknown;
                            if (const auto it =
                                    value.claims.find("");
                                it != value.claims.end()) {
                                if (const auto found =
                                        it->second.find(1);
                                    found !=
                                    it->second.end()) {
                                    event.claims[""][1] =
                                        found->second;
                                }
                            }
                            if (const auto it =
                                    value.callDeps.find("");
                                it !=
                                value.callDeps.end()) {
                                std::set<Summary::ClaimDep>
                                    inner;
                                for (const size_t d :
                                     {size_t{0}, size_t{1}}) {
                                    if (const auto found =
                                            it->second.find(d);
                                        found !=
                                        it->second.end()) {
                                        inner.insert(
                                            found->second
                                                .begin(),
                                            found->second
                                                .end());
                                    }
                                }
                                if (!inner.empty()) {
                                    unionClaimSummary(
                                        event,
                                        applyClaimCallDeps(
                                            inner,
                                            nestedArgs));
                                }
                            }
                            value = std::move(event);
                        }
                        const long base =
                            static_cast<long>(
                                depDepth == 0 ? 1
                                              : depDepth) +
                            dep.delta;
                        if (base < 1) {
                            continue;
                        }
                        placeValue(
                            result, path,
                            std::min(
                                static_cast<size_t>(base),
                                kMaxClaimDepth),
                            value);
                    }
                }
            }
        };
    substituteDeps(arg.paramDeps, result.paramDeps);
    substituteDeps(arg.callDeps, result.callDeps);
    for (DispatchTerm& term : result.dispatches) {
        for (Summary& input : term.inputs) {
            input = substituteSeedDeps(input, inputs,
                                       depth + 1);
        }
        if (term.callArgs.has_value()) {
            for (Summary& nested : *term.callArgs) {
                nested = substituteSeedDeps(
                    nested, inputs, depth + 1);
            }
        }
    }
    return result;
}

} // namespace

Summary applyClaimCallDeps(
    const std::set<Summary::ClaimDep>& deps,
    const std::vector<Summary>& inputs,
    size_t baseDepth) {
    // The claim lands at `baseDepth` of the result:
    // depth 1 for a claim event (the call itself
    // claims), deeper when composing the summary of a
    // closure call whose result claims only when it is
    // itself called (`get(ref h)()` where `get` is a
    // seeded extractor closure: its call dependency
    // names the holder field, and composing it with
    // the actual holder argument at summary time is
    // what names the root; leaving it for the outer
    // call composed it with that call's arguments
    // instead and the claim vanished into unknown).
    Summary result;
    for (const Summary::ClaimDep& dep : deps) {
        if (dep.identityPlaceholder) {
            // The callee is a parameter whose actual
            // summary is not known in this namespace:
            // record the invocation arguments on the
            // dependency so the owning namespace
            // composes it with the actual closure.
            Summary::ClaimDep recorded = dep;
            recorded.identityPlaceholder = false;
            recorded.args = inputs;
            result.callDeps[""][baseDepth].insert(
                std::move(recorded));
            continue;
        }
        if (dep.input >= inputs.size()) {
            result.unknown = true;
            continue;
        }
        const Summary& actual = inputs[dep.input];
        if (actual.unknown) {
            result.unknown = true;
        }
        const Summary place =
            claimSummaryAtPath(actual, dep.path);
        long targetDepth =
            static_cast<long>(baseDepth) + dep.delta;
        if (targetDepth < 1) {
            continue;
        }
        targetDepth = std::min(
            targetDepth,
            static_cast<long>(kMaxClaimDepth));
        const size_t depth =
            static_cast<size_t>(targetDepth);
        if (const auto pathIt = place.claims.find("");
            pathIt != place.claims.end()) {
            if (const auto depthIt =
                    pathIt->second.find(depth);
                depthIt != pathIt->second.end()) {
                result.claims[""][baseDepth].insert(
                    depthIt->second.begin(),
                    depthIt->second.end());
            }
        }
        if (const auto pathIt = place.paramDeps.find("");
            pathIt != place.paramDeps.end()) {
            for (const size_t depDepth : {size_t{0}, depth}) {
                if (const auto found =
                        pathIt->second.find(depDepth);
                    found != pathIt->second.end()) {
                    for (auto innerDep : found->second) {
                        innerDep.delta += dep.delta;
                        result.paramDeps[""][baseDepth]
                            .insert(
                            std::move(innerDep));
                    }
                }
            }
        }
        if (const auto pathIt = place.callDeps.find("");
            pathIt != place.callDeps.end()) {
            std::set<Summary::ClaimDep> innerDeps;
            for (const size_t depDepth : {size_t{0}, depth}) {
                if (const auto found =
                        pathIt->second.find(depDepth);
                    found != pathIt->second.end()) {
                    innerDeps.insert(found->second.begin(),
                                     found->second.end());
                }
            }
            if (!innerDeps.empty()) {
                std::vector<Summary> invocationArgs;
                for (const Summary& arg : dep.args) {
                    invocationArgs.push_back(
                        substituteSeedDeps(arg, inputs, 0));
                }
                unionClaimSummary(
                    result,
                    applyClaimCallDeps(innerDeps,
                                       invocationArgs,
                                       baseDepth));
            }
        }
        for (DispatchTerm term : place.dispatches) {
            if (!term.path.empty()) {
                continue;
            }
            if (term.onlyDepth == 0 ||
                term.onlyDepth == depth) {
                term.onlyDepth = baseDepth;
                term.depthDelta +=
                    static_cast<int>(baseDepth) -
                    static_cast<int>(depth);
                // The place itself is being called with
                // `dep.args`: if the place is a dispatch
                // result (or its subvalue at
                // `resultPath`), that invocation is the
                // dispatch result's invocation, and its
                // arguments compose at resolution.
                if (!term.callArgs.has_value()) {
                    term.callArgs = dep.args;
                }
                addDispatch(result, std::move(term));
            }
        }
    }
    return result;
}

} // namespace claw::frontend
