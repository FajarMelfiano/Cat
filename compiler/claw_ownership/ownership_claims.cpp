#include "claw_ownership/ownership_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"
#include "claw_ir/mir/analysis/persistent_state_map.h"

#include <algorithm>
#include <cstdint>

// Nested static-claim summaries: see FnClaimSummary in
// types.h. The analysis is flow-insensitive inside a
// body (branch and loop states union, an unknown side
// poisons) and a least fixpoint over the module's
// declarations, so a maker returning a closure, a generic
// or parameter forwarder, and a field holding the closure
// all propagate the claim root to the call that finally
// claims it. Provenance that cannot be proven stays
// unknown and is never stamped by guessing.

namespace claw::frontend {

using namespace ownership_detail;

using Summary = FnClaimSummary;

// Persistent claim environment map. Branch/loop
// handling forks the env per nesting level, and an env
// holding one entry per carrier made those forks (two
// unordered_map copies, summaries and view sets
// included), the full merge, and the baseline scan
// quadratic in nesting depth; copy-on-write still
// detached a full map copy on the first write in each
// body. Entries now live in the same persistent
// hash-array mapped trie the MIR gate uses, keyed by
// an interned name slot: a fork is one root pointer,
// a write path-copies O(log entries) trie nodes, and
// writes record their slot so a merge back into the
// parent touches only keys the branch actually
// changed. That merge is exact because the parent
// only ever grows by union (or poisons to nullopt)
// through earlier branch merges while a fork is
// alive, so an unchanged fork entry is already
// contained in the parent entry it would union into.
// Name interning is process-wide and append-only
// (distinct identifiers in the program); the driver
// runs checks on one worker thread.
struct ClaimEnvNameTable {
    std::unordered_map<std::string, size_t> slots;
    std::vector<std::string> names;
};
inline ClaimEnvNameTable& claimEnvNameTable() {
    static ClaimEnvNameTable table;
    return table;
}
inline size_t claimEnvNameSlot(const std::string& name) {
    ClaimEnvNameTable& table = claimEnvNameTable();
    const auto found = table.slots.find(name);
    if (found != table.slots.end()) {
        return found->second;
    }
    const size_t slot = table.names.size();
    table.slots.emplace(name, slot);
    table.names.push_back(name);
    return slot;
}
inline const std::string& claimEnvSlotName(size_t slot) {
    return claimEnvNameTable().names[slot];
}

template <typename Value>
class PersistentEnvMap {
    using Map = mir_analysis::PersistentStateMap<
        std::shared_ptr<const Value>>;
    Map map_;
    std::unordered_set<size_t> dirty_;

public:
    PersistentEnvMap() = default;
    // A fork shares the trie and starts with no
    // changes of its own to merge back.
    PersistentEnvMap(const PersistentEnvMap& other)
        : map_(other.map_) {}
    PersistentEnvMap& operator=(
        const PersistentEnvMap& other) {
        if (this != &other) {
            map_ = other.map_;
            dirty_.clear();
        }
        return *this;
    }
    PersistentEnvMap(PersistentEnvMap&&) = default;
    PersistentEnvMap& operator=(PersistentEnvMap&&) =
        default;

    bool empty() const { return map_.empty(); }
    bool contains(const std::string& name) const {
        return find(name) != nullptr;
    }
    const Value* find(const std::string& name) const {
        const auto* stored =
            map_.find(claimEnvNameSlot(name));
        return stored ? stored->get() : nullptr;
    }
    const Value* findSlot(size_t slot) const {
        const auto* stored = map_.find(slot);
        return stored ? stored->get() : nullptr;
    }
    void set(const std::string& name, Value value) {
        setSlot(claimEnvNameSlot(name), std::move(value));
    }
    void setSlot(size_t slot, Value value) {
        // Writing the value the entry already holds
        // changes nothing: a merge that unions a fork
        // entry into a parent already containing it (the
        // carrier-per-level case, where every level's
        // merge re-writes the entries below it) must not
        // path-copy the trie or mark the slot dirty, or
        // the unchanged entry propagates up every nesting
        // level as fresh merge work. An already-dirty
        // slot stays dirty: its earlier change still has
        // to merge back.
        if (const Value* existing = findSlot(slot);
            existing && *existing == value) {
            return;
        }
        map_ = map_.set(
            slot,
            std::make_shared<const Value>(std::move(value)));
        dirty_.insert(slot);
    }
    struct AssignProxy {
        PersistentEnvMap* map;
        std::string name;
        AssignProxy& operator=(Value value) {
            map->set(name, std::move(value));
            return *this;
        }
    };
    AssignProxy operator[](const std::string& name) {
        return AssignProxy{this, name};
    }
    const std::unordered_set<size_t>& dirtySlots() const {
        return dirty_;
    }
    // Merge a fork back by trie union instead of
    // re-writing every dirty entry into the parent:
    // a body-local entry added at the deepest level
    // travelled up through every enclosing merge,
    // and each hop deep-copied its value (a whole
    // Summary), allocated a fresh shared value, and
    // path-copied the trie -- O(depth) heavy copies
    // per entry, O(depth^2) per nest, for an entry
    // the parent simply did not have yet. The union
    // prunes pointer-equal subtrees (everything the
    // fork did not change), adopts fork-only
    // subtrees as they are, and runs combine only
    // where both sides hold a differing entry, which
    // is exactly the old per-dirty-slot merge formula
    // at those slots: a slot only the fork holds is
    // adopted, a slot only the parent holds is kept,
    // and a slot the fork left unchanged compares
    // equal and keeps the parent entry. Changed
    // slots (by trie diff, identity of the shared
    // value) join the dirty set so this env's own
    // merge upward still knows what it changed; the
    // changed list is only materialized when the
    // caller reads it (the loop two-pass test).
    template <typename Combine>
    std::vector<size_t> unionFrom(
        const PersistentEnvMap& source,
        const Combine& combine, bool needChanged) {
        const Map before = map_;
        map_ = map_.unionWith(
            source.map_,
            [&](const std::shared_ptr<const Value>& left,
                const std::shared_ptr<const Value>& right) {
                if (left == right || *left == *right) {
                    return left;
                }
                Value merged = combine(*left, *right);
                if (merged == *left) {
                    return left;
                }
                if (merged == *right) {
                    return right;
                }
                return std::make_shared<const Value>(
                    std::move(merged));
            });
        std::vector<size_t> changed;
        before.diffSlots(
            map_,
            [&](size_t slot,
                const std::shared_ptr<const Value>*) {
                dirty_.insert(slot);
                if (needChanged) {
                    changed.push_back(slot);
                }
            });
        return changed;
    }
};

struct ClaimEnv {
    // Name -> summary; nullopt is unknown provenance.
    PersistentEnvMap<std::optional<Summary>> values;
    // Name -> static roots a view binding is proven to
    // claim; nullopt is unknown.
    PersistentEnvMap<std::optional<std::set<std::string>>>
        views;
    // View binding -> source places (root, path) it
    // may write through (a Span derived from a
    // parameter container, an alias of one, or a
    // dispatch return over one): an element store
    // through the view is a store into those places.
    // The path matters: `self.fs.span()` writes
    // `.fs[]` of `self`, not `[]` -- recording only
    // the root landed the claimer summary at the
    // wrong place and extraction through the field
    // never saw it (integrasi41/42 audit).
    // Persistent like values/views: aliases only ever
    // grow by union (record and merge insert places,
    // nothing erases or replaces an entry), so a fork
    // shares the trie and a merge back touches only
    // the slots the fork changed. As a plain std::map
    // every branch/loop/scan fork copied all O(depth)
    // alias entries (set nodes included) and every
    // merge re-inserted all of them, a quadratic term
    // at carrier-per-level nesting even though each
    // level adds exactly one alias entry.
    PersistentEnvMap<
        std::set<std::pair<std::string, std::string>>>
        aliases;
};

namespace {

// True when merging a loop body changed an entry that
// existed before the loop. Only those entries can make a
// second iteration read a different summary than the
// first: a body-local binding is redefined by its own
// declaration every iteration, and reading it before that
// declaration is not a legal program. The loop two-pass
// below therefore re-runs only on a baseline change --
// unconditional re-running made nested loops exponential
// (2^depth; depth 24 hung `claw check`). Only keys the
// merge actually touched can have changed, so the test
// reads those instead of scanning every baseline entry
// at every nesting level.
bool claimEnvBaselineChanged(
    const ClaimEnv& before, const ClaimEnv& after,
    const std::vector<size_t>& changedValues,
    const std::vector<size_t>& changedViews) {
    for (const size_t slot : changedValues) {
        const auto* beforeValue = before.values.findSlot(slot);
        if (!beforeValue) {
            continue;
        }
        const auto* afterValue = after.values.findSlot(slot);
        if (!afterValue || *afterValue != *beforeValue) {
            return true;
        }
    }
    for (const size_t slot : changedViews) {
        const auto* beforeValue = before.views.findSlot(slot);
        if (!beforeValue) {
            continue;
        }
        const auto* afterValue = after.views.findSlot(slot);
        if (!afterValue || *afterValue != *beforeValue) {
            return true;
        }
    }
    return false;
}

// Merge a fork into its parent by trie union (see
// PersistentEnvMap::unionFrom), returning the slots
// whose parent entry changed in values/views when
// the caller reads them (the loop two-pass test;
// other callers ignore the result, and a slot the
// merge left unchanged cannot flip that test: the
// parent entry then still equals its pre-loop value,
// as the parent is not mutated while a fork is
// alive -- every fork here is created from the
// parent, filled by one recursive block walk, and
// merged straight back).
std::pair<std::vector<size_t>, std::vector<size_t>>
mergeEnvInto(ClaimEnv& target, const ClaimEnv& source,
             bool needChanged = false) {
    std::pair<std::vector<size_t>, std::vector<size_t>>
        changed;
    // One case the union's equality guard would
    // flatten: a values slot the fork touched and
    // left unknown (nullopt) over a parent entry
    // that is also unknown. The old per-slot merge
    // still rewrote it to an empty summary flagged
    // unknown, which downstream reads differently
    // from a plain unknown entry, so collect those
    // slots before the union (a slot the parent does
    // not hold at all just adopts the unknown entry,
    // as before) and apply the rewrite after it.
    std::vector<size_t> unknownTouched;
    for (const size_t slot : source.values.dirtySlots()) {
        const auto* value = source.values.findSlot(slot);
        const auto* existing =
            target.values.findSlot(slot);
        if (value && existing && !value->has_value() &&
            !existing->has_value()) {
            unknownTouched.push_back(slot);
        }
    }
    changed.first = target.values.unionFrom(
        source.values,
        [](const std::optional<Summary>& existing,
           const std::optional<Summary>& value) {
            if (!existing.has_value() ||
                !value.has_value()) {
                // One side unknown: keep the other
                // side's proven claims under the
                // unknown flag instead of erasing them.
                Summary kept = existing.has_value()
                    ? *existing
                    : (value.has_value() ? *value
                                         : Summary{});
                kept.unknown = true;
                return std::optional<Summary>(
                    std::move(kept));
            }
            Summary merged = *existing;
            unionClaimSummary(merged, *value);
            return std::optional<Summary>(
                std::move(merged));
        },
        needChanged);
    for (const size_t slot : unknownTouched) {
        Summary kept;
        kept.unknown = true;
        target.values.setSlot(
            slot,
            std::optional<Summary>(std::move(kept)));
        if (needChanged &&
            std::find(changed.first.begin(),
                      changed.first.end(),
                      slot) == changed.first.end()) {
            changed.first.push_back(slot);
        }
    }
    changed.second = target.views.unionFrom(
        source.views,
        [](const std::optional<std::set<std::string>>&
               existing,
           const std::optional<std::set<std::string>>&
               value) {
            if (!existing.has_value() ||
                !value.has_value()) {
                return std::optional<
                    std::set<std::string>>(std::nullopt);
            }
            std::set<std::string> merged = *existing;
            merged.insert(value->begin(), value->end());
            return std::optional<std::set<std::string>>(
                std::move(merged));
        },
        needChanged);
    target.aliases.unionFrom(
        source.aliases,
        [](const std::set<
               std::pair<std::string, std::string>>&
               existing,
           const std::set<
               std::pair<std::string, std::string>>&
               places) {
            std::set<std::pair<std::string, std::string>>
                merged = existing;
            merged.insert(places.begin(), places.end());
            return merged;
        },
        false);
    return changed;
}

const Expr* branchTail(const BlockStmt* block) {
    if (!block || block->statements.empty()) {
        return nullptr;
    }
    const auto* stmt =
        dynamic_cast<const ExprStmt*>(block->statements.back().get());
    return stmt ? stmt->expr.get() : nullptr;
}

ResolvedType stripClaimView(ResolvedType type) {
    if (!(type.name == "Str" && type.viewKind == "ref")) {
        type.viewKind.clear();
        type.viewScope.clear();
    }
    if (type.category == TypeCategory::View) {
        type.category = TypeCategory::Owned;
    }
    return type;
}

// Match a declaration pattern against an actual type,
// binding generic parameters. View wrappers on the
// actual are stripped unless the pattern is itself a
// view of a generic (`ref T` binds the referent).
bool matchClaimPattern(
    const ResolvedType& pattern, const ResolvedType& actual,
    std::unordered_map<std::string, ResolvedType>& bindings) {
    if (pattern.isGeneric) {
        const ResolvedType value = stripClaimView(actual);
        const auto found = bindings.find(pattern.name);
        if (found == bindings.end()) {
            bindings[pattern.name] = value;
            return true;
        }
        return sameType(found->second, value);
    }
    const ResolvedType patternBase = stripClaimView(pattern);
    const ResolvedType actualBase = stripClaimView(actual);
    if (!patternBase.nominalIdentity.empty() &&
        !actualBase.nominalIdentity.empty()) {
        if (patternBase.nominalIdentity !=
            actualBase.nominalIdentity) {
            return false;
        }
    } else if (canonicalTypeName(patternBase.name) !=
               canonicalTypeName(actualBase.name)) {
        return false;
    }
    if (patternBase.params.size() != actualBase.params.size()) {
        return false;
    }
    bool matched = true;
    for (size_t i = 0; i < patternBase.params.size(); ++i) {
        matched = matchClaimPattern(patternBase.params[i],
                                    actualBase.params[i],
                                    bindings) &&
            matched;
    }
    return matched;
}

// Keep only the claims at one call depth (a dispatch
// term selected at a single depth), rebasing a
// wildcard parameter dependency to that depth.
Summary filterClaimDepth(const Summary& source, size_t depth) {
    Summary result;
    result.unknown = source.unknown;
    for (const auto& [path, byDepth] : source.claims) {
        if (const auto found = byDepth.find(depth);
            found != byDepth.end()) {
            result.claims[path][depth] = found->second;
        }
    }
    for (const auto& [path, byDepth] : source.paramDeps) {
        std::set<Summary::ClaimDep> deps;
        if (const auto found = byDepth.find(depth);
            found != byDepth.end()) {
            deps.insert(found->second.begin(), found->second.end());
        }
        if (const auto found = byDepth.find(0);
            found != byDepth.end()) {
            deps.insert(found->second.begin(), found->second.end());
        }
        if (!deps.empty()) {
            result.paramDeps[path][depth] = deps;
        }
    }
    for (const auto& [path, byDepth] : source.callDeps) {
        std::set<Summary::ClaimDep> deps;
        if (const auto found = byDepth.find(depth);
            found != byDepth.end()) {
            deps.insert(found->second.begin(), found->second.end());
        }
        if (const auto found = byDepth.find(0);
            found != byDepth.end()) {
            deps.insert(found->second.begin(), found->second.end());
        }
        if (!deps.empty()) {
            result.callDeps[path][depth] = deps;
        }
    }
    for (auto term : source.dispatches) {
        if (term.onlyDepth == 0 || term.onlyDepth == depth) {
            term.onlyDepth = depth;
            result.dispatches.push_back(std::move(term));
        }
    }
    return result;
}

// The claim event of calling a value with summary
// `applied` once at `depth` with `callArgs`: its
// depth-`depth` claims and parameter dependencies, plus
// its call dependencies composed with the actual
// arguments. This is what a dispatch term with
// `callArgs` contributes once resolved to the admitted
// implementation's returned-value summary.
Summary composeDispatchCallEvent(
    const Summary& applied, size_t depth,
    const std::vector<Summary>& callArgs) {
    Summary result;
    result.unknown = applied.unknown;
    if (const auto pathIt = applied.claims.find("");
        pathIt != applied.claims.end()) {
        for (const size_t claimDepth : {size_t{0}, depth}) {
            if (const auto found =
                    pathIt->second.find(claimDepth);
                found != pathIt->second.end()) {
                result.claims[""][depth].insert(
                    found->second.begin(), found->second.end());
            }
        }
    }
    if (const auto pathIt = applied.paramDeps.find("");
        pathIt != applied.paramDeps.end()) {
        for (const size_t depDepth : {size_t{0}, depth}) {
            if (const auto found =
                    pathIt->second.find(depDepth);
                found != pathIt->second.end()) {
                result.paramDeps[""][depth].insert(
                    found->second.begin(), found->second.end());
            }
        }
    }
    if (const auto pathIt = applied.callDeps.find("");
        pathIt != applied.callDeps.end()) {
        std::set<Summary::ClaimDep> deps;
        for (const size_t depDepth : {size_t{0}, depth}) {
            if (const auto found =
                    pathIt->second.find(depDepth);
                found != pathIt->second.end()) {
                deps.insert(found->second.begin(),
                            found->second.end());
            }
        }
        if (!deps.empty()) {
            const Summary composed =
                applyClaimCallDeps(deps, callArgs);
            if (composed.unknown) {
                result.unknown = true;
            }
            // applyClaimCallDeps reports the event at
            // depth 1; this call sits at `depth`.
            if (const auto composedIt =
                    composed.claims.find("");
                composedIt != composed.claims.end()) {
                if (const auto found =
                        composedIt->second.find(1);
                    found != composedIt->second.end()) {
                    result.claims[""][depth].insert(
                        found->second.begin(),
                        found->second.end());
                }
            }
            if (const auto composedIt =
                    composed.paramDeps.find("");
                composedIt != composed.paramDeps.end()) {
                if (const auto found =
                        composedIt->second.find(1);
                    found != composedIt->second.end()) {
                    result.paramDeps[""][depth].insert(
                        found->second.begin(),
                        found->second.end());
                }
            }
            if (const auto composedIt =
                    composed.callDeps.find("");
                composedIt != composed.callDeps.end()) {
                if (const auto found =
                        composedIt->second.find(1);
                    found != composedIt->second.end()) {
                    result.callDeps[""][depth].insert(
                        found->second.begin(),
                        found->second.end());
                }
            }
            for (auto term : composed.dispatches) {
                if (term.onlyDepth == 1) {
                    term.onlyDepth = depth;
                    term.depthDelta +=
                        static_cast<int>(depth) - 1;
                }
                result.dispatches.push_back(
                    std::move(term));
            }
        }
    }
    for (auto term : applied.dispatches) {
        if (!term.path.empty() ||
            !term.resultPath.empty()) {
            continue;
        }
        if (term.onlyDepth == 0 ||
            term.onlyDepth == depth) {
            term.onlyDepth = depth;
            if (!term.callArgs.has_value()) {
                term.callArgs = callArgs;
            }
            result.dispatches.push_back(std::move(term));
        }
    }
    return result;
}

std::set<std::string> rootsAtClaimDepth(const Summary& summary,
                                        size_t depth) {
    std::set<std::string> roots;
    if (const auto pathIt = summary.claims.find("");
        pathIt != summary.claims.end()) {
        if (const auto depthIt = pathIt->second.find(depth);
            depthIt != pathIt->second.end()) {
            roots = depthIt->second;
        }
    }
    return roots;
}

} // namespace

std::unordered_map<std::string, ResolvedType>
OwnershipChecker::claimCallTypeBindings(
    const CallExpr* call, const FunctionSignature* sig,
    const std::optional<MethodSignature>& methodSignature) const {
    std::unordered_map<std::string, ResolvedType> bindings;
    if (!call || !sig || sig->typeParams.empty()) {
        return bindings;
    }
    if (methodSignature.has_value() &&
        sig->receiverType.has_value()) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            matchClaimPattern(*sig->receiverType,
                              typeOfExpr(member->object.get()),
                              bindings);
        }
    }
    for (size_t i = 0; i < sig->paramTypes.size() &&
                       i < call->args.size();
         ++i) {
        matchClaimPattern(sig->paramTypes[i],
                          typeOfExpr(call->args[i].get()), bindings);
    }
    // A return-only parameter binds from the
    // instantiated return type sema proved at this
    // call (`make[Bag]()` returns `Bag`, so the
    // bound `T.default()` inside names Bag's
    // implementation; integrasi45 audit). Inside a
    // generic caller the return type is still the
    // parameter itself, so the term stays symbolic
    // rather than guessed.
    matchClaimPattern(sig->returnType, typeOfExpr(call),
                      bindings);
    return bindings;
}

// Resolve bound-dispatch terms to the one admitted
// implementation's summary. The overlap rule admits at
// most one implementation per receiver and contract;
// sema already proved the bound at the call site, so a
// unique signature whose contract and receiver pattern
// match is that implementation. Anything else with a
// concrete receiver is unproven and poisons.
Summary OwnershipChecker::resolveClaimDispatches(
    Summary summary, int depth) const {
    if (summary.dispatches.empty()) {
        return summary;
    }
    if (depth > 16 || !semantic) {
        Summary preserved = summary;
        preserved.unknown = true;
        return preserved;
    }
    Summary result;
    result.unknown = summary.unknown;
    result.claims = summary.claims;
    result.paramDeps = summary.paramDeps;
    result.callDeps = summary.callDeps;
    // Substitute first, then drop duplicate terms:
    // resolving one term and unioning its result is
    // idempotent, so a duplicate contributes nothing
    // the first copy did not. Without this a derived
    // implementation over a branching shape
    // (`Pair[T] { a: T, b: T }` deriving Show)
    // synthesizes two identical field terms per
    // nesting level and resolution expands 2^depth
    // terms -- depth 32 timed out the robustness
    // suite in both CI builds (integrasi44), while
    // the distinct terms are one per level. Summary
    // union already deduplicates dispatch terms;
    // the synthesized terms below bypassed it.
    std::vector<Summary::DispatchTerm> terms;
    for (auto term : summary.dispatches) {
        term.receiverType =
            substituteType(term.receiverType, claimTypeBindings);
        for (ResolvedType& arg : term.contractArgs) {
            arg = substituteType(arg, claimTypeBindings);
        }
        for (Summary& input : term.inputs) {
            input = substituteClaimSummaryTypes(
                std::move(input), claimTypeBindings);
        }
        if (std::find(terms.begin(), terms.end(), term) ==
            terms.end()) {
            terms.push_back(std::move(term));
        }
    }
    for (auto& termRef : terms) {
        auto term = std::move(termRef);
        if (term.receiverType.isGeneric ||
            term.receiverType.isUnknown()) {
            result.dispatches.push_back(std::move(term));
            continue;
        }
        const ResolvedType receiver =
            stripClaimView(term.receiverType);
        const std::string suffix = "." + term.methodName;
        std::map<std::string,
                 std::pair<const FunctionSignature*,
                           std::unordered_map<std::string,
                                              ResolvedType>>>
            matches;
        for (const auto& [key, signature] :
             semantic->result().functionsByName) {
            if (signature.identity.empty() ||
                key.size() <= suffix.size() ||
                key.compare(key.size() - suffix.size(),
                            suffix.size(), suffix) != 0) {
                continue;
            }
            // A `Default` implementation has no self
            // parameter, so its signature carries no
            // receiver type; the implementing type is
            // its return type (`fn default() -> Bag`).
            // Matching on the receiver alone left every
            // synthesized Default dispatch unproven
            // (integrasi45 audit).
            const ResolvedType* pattern =
                signature.receiverType.has_value()
                    ? &*signature.receiverType
                    : term.contractName == "Default"
                          ? &signature.returnType
                          : nullptr;
            if (!pattern) {
                continue;
            }
            const bool sameContract =
                !term.contractIdentity.empty() &&
                        !signature.contractIdentity.empty()
                    ? term.contractIdentity ==
                          signature.contractIdentity
                    : term.contractName == signature.contractName;
            if (!sameContract) {
                continue;
            }
            std::unordered_map<std::string, ResolvedType> bound;
            if (!matchClaimPattern(*pattern, receiver,
                                   bound)) {
                continue;
            }
            matches.emplace(signature.identity,
                            std::make_pair(&signature, bound));
        }
        if (matches.empty() && term.effect) {
            // A derived or builtin implementation has
            // no declaration whose summary could travel:
            // `@derive(Show)` on a shape runs each
            // field's Show, a container Show runs the
            // element Show, and a scalar/text Show,
            // Hash, or Equal claims nothing. Synthesize
            // the field/element dispatch terms the
            // generated implementation performs, or the
            // claim inside a field implementation is
            // lost (integrasi44 audit: derived
            // `outer.show()` beside a live handle
            // panicked `already taken`).
            Summary synth;
            bool synthesized = false;
            const auto addTerm = [&](
                const std::string& contractName,
                const std::string& contractIdentity,
                const std::string& methodName,
                const ResolvedType& receiverType,
                std::vector<Summary> inputs) {
                Summary::DispatchTerm fieldTerm;
                fieldTerm.contractName = contractName;
                fieldTerm.contractIdentity =
                    contractIdentity;
                fieldTerm.methodName = methodName;
                fieldTerm.receiverType = receiverType;
                fieldTerm.inputs = std::move(inputs);
                fieldTerm.effect = true;
                fieldTerm.onlyDepth = 1;
                synth.dispatches.push_back(
                    std::move(fieldTerm));
            };
            static const std::unordered_set<std::string>
                claimFree = {
                    "Int8", "Int16", "Int32", "Int64",
                    "Int128", "UInt8", "UInt16", "UInt32",
                    "UInt64", "UInt128", "USize", "ISize",
                    "Float32", "Float64", "Float128",
                    "Bool", "Char", "Unit", "Str",
                    "String"};
            const Summary selfInput =
                term.inputs.empty() ? Summary{}
                                    : term.inputs[0];
            if (claimFree.contains(receiver.name)) {
                synthesized = true;
            } else if (term.contractName == "Show" &&
                       (receiver.name == "Vec" ||
                        receiver.name == "Array" ||
                        receiver.name == "Span" ||
                        receiver.name == "Maybe" ||
                        receiver.name == "Anchor") &&
                       receiver.params.size() == 1) {
                synthesized = true;
                addTerm(
                    "Show", "builtin::Show", "show",
                    receiver.params[0],
                    {claimSummaryAtPath(selfInput, "[]")});
            } else if (term.contractName == "Show" &&
                       receiver.name == "Result" &&
                       receiver.params.size() == 2) {
                synthesized = true;
                for (const ResolvedType& payload :
                     receiver.params) {
                    addTerm(
                        "Show", "builtin::Show", "show",
                        payload,
                        {claimSummaryAtPath(
                            selfInput, "[]")});
                }
            } else if (term.contractName == "Show" &&
                       receiver.name == "Tuple") {
                synthesized = true;
                for (size_t i = 0;
                     i < receiver.params.size(); ++i) {
                    addTerm(
                        "Show", "builtin::Show", "show",
                        receiver.params[i],
                        {claimSummaryAtPath(
                            selfInput,
                            "." + std::to_string(i))});
                }
            } else if (term.contractName == "Default" &&
                       receiver.name == "Array" &&
                       receiver.params.size() == 2) {
                // Every element is default-constructed.
                synthesized = true;
                addTerm(
                    "Default", "builtin::Default",
                    "default", receiver.params[0], {});
            } else if (term.contractName == "Default" &&
                       receiver.name == "Tuple") {
                synthesized = true;
                for (const ResolvedType& param :
                     receiver.params) {
                    addTerm(
                        "Default", "builtin::Default",
                        "default", param, {});
                }
            } else if (term.contractName == "Default" &&
                       (receiver.name == "Vec" ||
                        receiver.name == "Set" ||
                        receiver.name == "Map" ||
                        receiver.name == "Queue" ||
                        receiver.name == "Maybe")) {
                // The empty container / `None` default
                // runs no element implementation.
                synthesized = true;
            } else if (const ShapeInfo* shape =
                           semantic->lookupShapeForType(
                               receiver);
                       shape &&
                       std::find(
                           shape->derivedContracts.begin(),
                           shape->derivedContracts.end(),
                           term.contractName) !=
                           shape->derivedContracts.end()) {
                synthesized = true;
                std::unordered_map<std::string,
                                   ResolvedType>
                    bindings;
                for (size_t i = 0;
                     i < shape->typeParams.size() &&
                     i < receiver.params.size();
                     ++i) {
                    bindings[shape->typeParams[i]] =
                        receiver.params[i];
                }
                for (const std::string& fieldName :
                     shape->fieldOrder) {
                    const auto field =
                        shape->fields.find(fieldName);
                    if (field == shape->fields.end()) {
                        continue;
                    }
                    std::vector<Summary> inputs;
                    if (term.contractName != "Default") {
                        inputs.push_back(
                            claimSummaryAtPath(
                                selfInput,
                                "." + fieldName));
                        if (term.inputs.size() > 1) {
                            inputs.push_back(
                                claimSummaryAtPath(
                                    term.inputs[1],
                                    "." + fieldName));
                        }
                    }
                    addTerm(
                        term.contractName,
                        term.contractIdentity,
                        term.methodName,
                        substituteType(field->second,
                                       bindings),
                        std::move(inputs));
                }
            } else if (const ChoiceInfo* choice =
                           semantic->lookupChoiceForType(
                               receiver);
                       choice &&
                       std::find(
                           choice->derivedContracts.begin(),
                           choice->derivedContracts.end(),
                           term.contractName) !=
                           choice->derivedContracts.end()) {
                synthesized = true;
                std::unordered_map<std::string,
                                   ResolvedType>
                    bindings;
                for (size_t i = 0;
                     i < choice->typeParams.size() &&
                     i < receiver.params.size();
                     ++i) {
                    bindings[choice->typeParams[i]] =
                        receiver.params[i];
                }
                for (const std::string& variantName :
                     choice->variantOrder) {
                    const auto variant =
                        choice->variants.find(variantName);
                    if (variant == choice->variants.end()) {
                        continue;
                    }
                    for (const ResolvedType& payload :
                         variant->second.payloadTypes) {
                        std::vector<Summary> inputs;
                        if (term.contractName !=
                            "Default") {
                            inputs.push_back(
                                claimSummaryAtPath(
                                    selfInput, "[]"));
                            if (term.inputs.size() > 1) {
                                inputs.push_back(
                                    claimSummaryAtPath(
                                        term.inputs[1],
                                        "[]"));
                            }
                        }
                        addTerm(
                            term.contractName,
                            term.contractIdentity,
                            term.methodName,
                            substituteType(payload,
                                           bindings),
                            std::move(inputs));
                    }
                }
            }
            if (synthesized) {
                Summary applied = resolveClaimDispatches(
                    std::move(synth), depth + 1);
                applied = prefixedClaimSummary(
                    applied, term.path);
                unionClaimSummary(result, applied);
                continue;
            }
        }
        if (matches.size() != 1) {
            result.unknown = true;
            continue;
        }
        const auto& [signature, bound] = matches.begin()->second;
        if (term.effect) {
            // The claim obtaining the dispatch result
            // makes, from the implementation's effects
            // (or its proven static-claim return when no
            // effect summary travels with it).
            Summary applied;
            bool proven = false;
            if (!signature->viewReturnStaticClaims.empty()) {
                applied.claims[""][1] =
                    signature->viewReturnStaticClaims;
                proven = true;
            }
            if (signature->claimEffects.has_value() &&
                !signature->claimEffects->unknown) {
                proven = true;
                for (const auto& [root, liveMax] :
                     signature->claimEffects->rootLiveMax) {
                    (void)liveMax;
                    applied.claims[""][1].insert(root);
                }
                for (const auto& [dep, liveMax] :
                     signature->claimEffects->paramLiveMax) {
                    (void)liveMax;
                    const auto& [path, input, delta] = dep;
                    if (input < term.inputs.size()) {
                        const Summary place = claimSummaryAtPath(
                            resolveClaimDispatches(
                                term.inputs[input], depth + 1),
                            path);
                        for (const std::string& root :
                             rootsAtClaimDepth(
                                 place,
                                 static_cast<size_t>(delta))) {
                            applied.claims[""][1].insert(root);
                        }
                        if (const auto pathIt =
                                place.paramDeps.find("");
                            pathIt != place.paramDeps.end()) {
                            for (const size_t depDepth :
                                 {size_t{0},
                                  static_cast<size_t>(delta)}) {
                                if (const auto found =
                                        pathIt->second.find(
                                            depDepth);
                                    found != pathIt->second.end()) {
                                    for (auto innerDep :
                                         found->second) {
                                        innerDep.delta +=
                                            delta - 1;
                                        applied.paramDeps[""][1]
                                            .insert(
                                                std::move(
                                                    innerDep));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if (const auto found =
                    fnClaimEventSummaries.find(
                        signature->identity);
                found != fnClaimEventSummaries.end()) {
                if (found->second.unknown) {
                    applied.unknown = true;
                }
                proven = true;
                unionClaimSummary(
                    applied,
                    applyClaimSummary(found->second,
                                      term.inputs, &bound));
            }
            if (const auto found =
                    fnClaimRoots.find(signature->identity);
                found != fnClaimRoots.end() &&
                !found->second.empty()) {
                proven = true;
                applied.claims[""][1].insert(
                    found->second.begin(), found->second.end());
            }
            if (!proven) {
                result.unknown = true;
                continue;
            }
            applied = resolveClaimDispatches(std::move(applied),
                                             depth + 1);
            if (term.onlyDepth > 0) {
                const long implDepth =
                    static_cast<long>(term.onlyDepth) -
                    term.depthDelta;
                if (implDepth < 1) {
                    continue;
                }
                applied = filterClaimDepth(
                    applied, static_cast<size_t>(implDepth));
            }
            if (term.depthDelta > 0) {
                for (int i = 0; i < term.depthDelta; ++i) {
                    applied = shiftedUpClaimSummary(applied);
                }
            } else {
                for (int i = 0; i < -term.depthDelta; ++i) {
                    applied = shiftedDownClaimSummary(applied);
                }
            }
            applied = claimSummaryAtPath(applied, term.resultPath);
            if (term.callArgs.has_value()) {
                applied = composeDispatchCallEvent(
                    applied,
                    term.onlyDepth > 0 ? term.onlyDepth
                                       : size_t{1},
                    *term.callArgs);
            }
            applied = prefixedClaimSummary(applied, term.path);
            unionClaimSummary(result, applied);
            continue;
        }
        std::optional<Summary> implSummary;
        if (term.storeTarget >= 0) {
            // What the implementation may have stored
            // into that input place, from its store
            // summary: an implementation creating and
            // storing a claimer itself names it there,
            // where no argument summary could
            // (integrasi43 audit). A proven store map
            // with no entry for the place stored
            // nothing claim-carrying there.
            if (const auto stores =
                    storeClaimSummariesForSignature(signature);
                stores.has_value()) {
                const auto found = stores->find(
                    static_cast<size_t>(term.storeTarget));
                implSummary =
                    found != stores->end()
                        ? found->second
                        : Summary{};
            }
        } else if (const auto found =
                       fnClaimSummaries.find(
                           signature->identity);
                   found != fnClaimSummaries.end()) {
            implSummary = found->second;
        } else if (signature->nestedClaimSummary.has_value()) {
            implSummary = signature->nestedClaimSummary;
        }
        if (!implSummary.has_value()) {
            result.unknown = true;
            continue;
        }
        Summary applied =
            applyClaimSummary(*implSummary, term.inputs, &bound);
        applied = resolveClaimDispatches(std::move(applied),
                                         depth + 1);
        if (term.onlyDepth > 0) {
            const long implDepth =
                static_cast<long>(term.onlyDepth) - term.depthDelta;
            if (implDepth < 1) {
                continue;
            }
            applied = filterClaimDepth(
                applied, static_cast<size_t>(implDepth));
        }
        if (term.depthDelta > 0) {
            for (int i = 0; i < term.depthDelta; ++i) {
                applied = shiftedUpClaimSummary(applied);
            }
        } else {
            for (int i = 0; i < -term.depthDelta; ++i) {
                applied = shiftedDownClaimSummary(applied);
            }
        }
        applied = claimSummaryAtPath(applied, term.resultPath);
        if (term.callArgs.has_value()) {
            applied = composeDispatchCallEvent(
                applied,
                term.onlyDepth > 0 ? term.onlyDepth : size_t{1},
                *term.callArgs);
        }
        applied = prefixedClaimSummary(applied, term.path);
        unionClaimSummary(result, applied);
    }
    return result;
}

std::optional<Summary> OwnershipChecker::claimSummaryForSignature(
    const FunctionSignature* sig) const {
    if (!sig) {
        return std::nullopt;
    }
    if (const auto found = fnClaimSummaries.find(sig->identity);
        found != fnClaimSummaries.end()) {
        return found->second;
    }
    return sig->nestedClaimSummary;
}

std::optional<std::map<size_t, Summary>>
OwnershipChecker::storeClaimSummariesForSignature(
    const FunctionSignature* sig) const {
    if (!sig) {
        return std::nullopt;
    }
    if (const auto found =
            fnStoreClaimSummaries.find(sig->identity);
        found != fnStoreClaimSummaries.end()) {
        return found->second;
    }
    if (sig->storeClaimSummariesProven) {
        return sig->storeClaimSummaries;
    }
    return std::nullopt;
}

std::vector<Summary> OwnershipChecker::claimCallInputs(
    const CallExpr* call,
    const std::optional<MethodSignature>& methodSignature,
    const ClaimEnv& env, size_t depth) const {
    std::vector<Summary> inputs;
    if (methodSignature.has_value()) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            inputs.push_back(
                claimSummaryIn(member->object.get(), env, depth));
        }
    }
    for (const auto& arg : call->args) {
        inputs.push_back(claimSummaryIn(arg.get(), env, depth));
    }
    return inputs;
}

namespace {

// A bound dispatch with no proven implementation
// summary yet, as a summary term the instantiation
// resolves. Nullopt when the call is not a contract
// dispatch the summary can name.
std::optional<Summary> dispatchSummaryForCall(
    const CallExpr* call,
    const FunctionSignature* sig,
    const std::optional<MethodSignature>& methodSignature,
    const std::vector<Summary>& inputs,
    const ResolvedType& receiverType) {
    const auto* member =
        dynamic_cast<const MemberExpr*>(call->callee.get());
    if (!member || !methodSignature.has_value() ||
        (sig->contractIdentity.empty() &&
         sig->contractName.empty())) {
        return std::nullopt;
    }
    Summary summary;
    Summary::DispatchTerm term;
    term.contractName = sig->contractName;
    term.contractIdentity = sig->contractIdentity;
    term.methodName = member->member;
    term.receiverType = receiverType;
    term.inputs = inputs;
    summary.dispatches.push_back(std::move(term));
    return summary;
}

} // namespace

// Integrasi44 audit: implicit invocations claim too.
//
// An operator method, an f-string Show conversion,
// the Hash/Equal calls inside a Set/Map literal or
// search/store builtin, and a derived/builtin
// show/hash/equal call all run user code exactly as
// an explicit call does, but none of them carried a
// claim event: a Hash implementation claiming a
// static Pool beside a live handle passed
// check/validate/llvm/build and panicked
// `already taken` in debug and release, while the
// direct `token.hash()` beside the same handle was
// rejected. The event below names each such site as
// the dispatch term the explicit call would carry,
// so summary collection, instantiation recheck, and
// the live-claim site check all see one fact.
namespace {

bool implicitClaimFreeType(const ResolvedType& type) {
    static const std::unordered_set<std::string> free = {
        "Int8", "Int16", "Int32", "Int64", "Int128",
        "UInt8", "UInt16", "UInt32", "UInt64", "UInt128",
        "USize", "ISize", "Float32", "Float64",
        "Float128", "Bool", "Char", "Unit", "Str",
        "String"};
    return !type.isGeneric && free.contains(type.name);
}

Summary implicitDispatchEvent(
    const std::string& contractName,
    const std::string& contractIdentity,
    const std::string& methodName,
    const ResolvedType& receiverType,
    std::vector<Summary> inputs) {
    Summary summary;
    Summary::DispatchTerm term;
    term.contractName = contractName;
    term.contractIdentity = contractIdentity;
    term.methodName = methodName;
    term.receiverType = receiverType;
    term.inputs = std::move(inputs);
    term.effect = true;
    term.onlyDepth = 1;
    summary.dispatches.push_back(std::move(term));
    return summary;
}

// The Show event of one interpolated value: builtin
// container/tuple Show recurses into the element
// Show, a scalar/text value claims nothing, and any
// other type names its Show dispatch (manual,
// derived, or bound-generic; resolution decides).
Summary implicitShowEvent(const ResolvedType& rawType,
                          const Summary& input,
                          size_t depth) {
    if (depth > 64) {
        return unknownClaimSummary();
    }
    const ResolvedType type = stripClaimView(rawType);
    if (implicitClaimFreeType(type)) {
        return Summary{};
    }
    if (!type.isGeneric && !type.isUnknown() &&
        (type.name == "Vec" || type.name == "Array" ||
         type.name == "Span" || type.name == "Maybe" ||
         type.name == "Anchor") &&
        type.params.size() == 1) {
        return implicitShowEvent(
            type.params[0],
            claimSummaryAtPath(input, "[]"), depth + 1);
    }
    if (!type.isGeneric && !type.isUnknown() &&
        type.name == "Result" && type.params.size() == 2) {
        Summary merged = implicitShowEvent(
            type.params[0],
            claimSummaryAtPath(input, "[]"), depth + 1);
        unionClaimSummary(
            merged,
            implicitShowEvent(
                type.params[1],
                claimSummaryAtPath(input, "[]"),
                depth + 1));
        return merged;
    }
    if (!type.isGeneric && !type.isUnknown() &&
        type.name == "Tuple") {
        Summary merged;
        for (size_t i = 0; i < type.params.size(); ++i) {
            unionClaimSummary(
                merged,
                implicitShowEvent(
                    type.params[i],
                    claimSummaryAtPath(
                        input, "." + std::to_string(i)),
                    depth + 1));
        }
        return merged;
    }
    if (type.name == "Fn") {
        // A closure has no Show; sema rejects the
        // interpolation, so no event is owed here.
        return Summary{};
    }
    return implicitDispatchEvent(
        "Show", "builtin::Show", "show", type, {input});
}

// The Hash+Equal event of one key value entering or
// probing a Set/Map: both implementations may run
// (hash always, equal on a hash match), so both
// terms ride.
Summary implicitKeyEvent(const ResolvedType& rawType,
                         const Summary& input,
                         const Summary& other) {
    const ResolvedType type = stripClaimView(rawType);
    if (implicitClaimFreeType(type)) {
        return Summary{};
    }
    Summary merged = implicitDispatchEvent(
        "Hash", "builtin::Hash", "hash", type, {input});
    unionClaimSummary(
        merged,
        implicitDispatchEvent(
            "Equal", "builtin::Equal", "equal", type,
            {input, other}));
    return merged;
}

} // namespace

Summary OwnershipChecker::implicitClaimEventSummaryIn(
    const Expr* expr, const ClaimEnv& env,
    size_t depth) const {
    if (!expr || depth > 512) {
        return Summary{};
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        std::string opMethod;
        if (binary->op == "+") opMethod = "add";
        else if (binary->op == "-") opMethod = "sub";
        else if (binary->op == "*") opMethod = "mul";
        else if (binary->op == "/") opMethod = "div";
        else if (binary->op == "%") opMethod = "rem";
        else if (binary->op == "==" ||
                 binary->op == "!=") opMethod = "equal";
        else if (binary->op == "<" || binary->op == ">" ||
                 binary->op == "<=" ||
                 binary->op == ">=") opMethod = "compare";
        if (opMethod.empty()) {
            return Summary{};
        }
        const ResolvedType leftType =
            stripClaimView(typeOfExpr(binary->left.get()));
        if (implicitClaimFreeType(leftType)) {
            return Summary{};
        }
        const FunctionSignature* sig =
            resolveOperatorSignature(binary);
        if (!sig && !leftType.isGeneric &&
            !leftType.isUnknown() &&
            leftType.name != "Fn") {
            // No operator method exists for this type;
            // sema rejects the expression, so the
            // implicit call never runs.
            return Summary{};
        }
        std::vector<Summary> inputs;
        inputs.push_back(claimSummaryIn(
            binary->left.get(), env, depth + 1));
        inputs.push_back(claimSummaryIn(
            binary->right.get(), env, depth + 1));
        std::string contractName =
            sig ? sig->contractName : "";
        std::string contractIdentity =
            sig ? sig->contractIdentity : "";
        if (contractName.empty() && opMethod == "equal") {
            contractName = "Equal";
            contractIdentity = "builtin::Equal";
        }
        Summary event = implicitDispatchEvent(
            contractName, contractIdentity, opMethod,
            leftType, std::move(inputs));
        return substituteClaimSummaryTypes(
            event, claimTypeBindings);
    }
    if (const auto* fstring =
            dynamic_cast<const FStringExpr*>(expr)) {
        Summary merged;
        for (const FStringPart& part : fstring->parts) {
            if (!part.expr) {
                continue;
            }
            unionClaimSummary(
                merged,
                implicitShowEvent(
                    typeOfExpr(part.expr.get()),
                    claimSummaryIn(
                        part.expr.get(), env, depth + 1),
                    0));
        }
        return substituteClaimSummaryTypes(
            merged, claimTypeBindings);
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        if (!array->isSet && !array->isMap) {
            return Summary{};
        }
        const ResolvedType type =
            stripClaimView(typeOfExpr(expr));
        if (type.params.empty()) {
            return Summary{};
        }
        Summary merged;
        for (size_t i = 0; i < array->elements.size();
             ++i) {
            if (array->isMap && i % 2 == 1) {
                continue; // values are not hashed
            }
            const Summary input = claimSummaryIn(
                array->elements[i].get(), env, depth + 1);
            unionClaimSummary(
                merged,
                implicitKeyEvent(
                    type.params[0], input, input));
        }
        return substituteClaimSummaryTypes(
            merged, claimTypeBindings);
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        const auto* member =
            dynamic_cast<const MemberExpr*>(
                call->callee.get());
        if (!member) {
            return Summary{};
        }
        const ResolvedType receiverType =
            stripClaimView(
                typeOfExpr(member->object.get()));
        // Derived/builtin show/hash/equal/default:
        // the synthesized signature carries no local
        // declaration to recheck and no claim
        // effects, so the direct call claimed beside
        // a live handle exactly as the implicit
        // sites did. A manual implementation resolves
        // through its own signature and is not named
        // here twice. `default` is the same family:
        // `@derive(Default)` runs each field's
        // Default, `Array[T, N].default()` runs the
        // element Default, and a bound `T.default()`
        // runs the instantiation's implementation,
        // while a hand-written `Bag.default()` keeps
        // the ordinary method path (integrasi45
        // audit).
        if (member->member == "show" ||
            member->member == "hash" ||
            member->member == "equal" ||
            member->member == "default") {
            const auto methodSignature =
                resolveMethodSignature(call->callee.get());
            const FunctionSignature* sig =
                methodSignature.has_value()
                    ? &methodSignature->function
                    : resolveCallSignature(
                          call->callee.get());
            const bool synthesized =
                methodSignature.has_value() &&
                methodSignature->isBuiltin &&
                (!sig || sig->identity.empty() ||
                 !fnDeclsByIdentity.contains(
                     sig->identity));
            if (!synthesized) {
                return Summary{};
            }
            if (member->member == "default") {
                // No receiver value exists yet: the
                // dispatch term names the target type
                // alone, and resolution synthesizes
                // the field/element Default terms (or
                // proves the empty-container/scalar
                // default claim-free).
                return substituteClaimSummaryTypes(
                    implicitDispatchEvent(
                        "Default", "builtin::Default",
                        "default", receiverType, {}),
                    claimTypeBindings);
            }
            const Summary input = claimSummaryIn(
                member->object.get(), env, depth + 1);
            if (member->member == "show") {
                return substituteClaimSummaryTypes(
                    implicitShowEvent(
                        receiverType, input, 0),
                    claimTypeBindings);
            }
            if (implicitClaimFreeType(receiverType)) {
                return Summary{};
            }
            std::vector<Summary> inputs{input};
            if (!call->args.empty()) {
                inputs.push_back(claimSummaryIn(
                    call->args[0].get(), env,
                    depth + 1));
            }
            const bool isHash = member->member == "hash";
            return substituteClaimSummaryTypes(
                implicitDispatchEvent(
                    isHash ? "Hash" : "Equal",
                    isHash ? "builtin::Hash"
                           : "builtin::Equal",
                    member->member, receiverType,
                    std::move(inputs)),
                claimTypeBindings);
        }
        // Set/Map search and store builtins hash and
        // compare the key type.
        if ((receiverType.name == "Set" ||
             receiverType.name == "Map") &&
            !receiverType.params.empty() &&
            (member->member == "insert" ||
             member->member == "get" ||
             member->member == "get_mut" ||
             member->member == "remove" ||
             member->member == "contains")) {
            const Summary receiver = claimSummaryIn(
                member->object.get(), env, depth + 1);
            const Summary stored =
                claimSummaryAtPath(receiver, "[]");
            Summary key = stored;
            if (!call->args.empty()) {
                key = claimSummaryIn(
                    call->args[0].get(), env,
                    depth + 1);
            }
            Summary merged = implicitKeyEvent(
                receiverType.params[0], key, stored);
            // The stored key's own implementations run
            // for `equal` as well.
            unionClaimSummary(
                merged,
                implicitKeyEvent(
                    receiverType.params[0], stored, key));
            return substituteClaimSummaryTypes(
                merged, claimTypeBindings);
        }
        return Summary{};
    }
    return Summary{};
}

// The live-claim check for one implicit invocation
// site, mirroring checkClosureClaimCall: a resolved
// claim root the caller already holds live across
// the site is the same CAT0202 a second explicit
// claim reports, and a conservative unknown beside
// a live claim conflicts rather than guessing the
// implementation claims nothing. A symbolic term
// (bound-generic receiver) keeps its known roots
// only; the instantiation recheck decides the rest.
void OwnershipChecker::checkImplicitClaimExpr(
    Expr* expr, const std::vector<const Expr*>& inputs) {
    if (!expr || !pathReachable) {
        return;
    }
    ClaimEnv env;
    const Summary event = resolveClaimDispatches(
        implicitClaimEventSummaryIn(expr, env, 0));
    if (!event.unknown && !event.hasClaims() &&
        event.dispatches.empty()) {
        return;
    }
    const bool symbolicUnknown = event.unknown &&
        (!event.paramDeps.empty() ||
         !event.callDeps.empty() ||
         !event.dispatches.empty());
    const bool conservativeUnknown =
        event.unknown && !symbolicUnknown;
    std::set<std::string> claimRoots =
        rootsAtClaimDepth(event, 1);
    if (claimRoots.empty() && !conservativeUnknown) {
        return;
    }
    std::set<std::string> liveRoots =
        liveClaimRootsForCall(nullptr, inputs);
    if (conservativeUnknown) {
        claimRoots.insert(liveRoots.begin(),
                          liveRoots.end());
    }
    for (const std::string& root : claimRoots) {
        if (!liveRoots.contains(root)) {
            continue;
        }
        BorrowToken token;
        token.rootName = root;
        token.viewKind = "ref mut";
        token.rootBindingIdentity = "static:" + root;
        reportError(expr, borrowConflictMessage(token, token));
    }
}

// The claim obtaining this value makes, at depth 1.
Summary OwnershipChecker::claimEventSummaryIn(
    const Expr* expr, const ClaimEnv& env, size_t depth) const {
    if (!expr || depth > 512) {
        return unknownClaimSummary();
    }
    if (const auto* ident = dynamic_cast<const IdentExpr*>(expr)) {
        if (const auto* found = env.views.find(ident->name);
            found) {
            if (!found->has_value()) {
                return unknownClaimSummary();
            }
            Summary summary;
            if (!(*found)->empty()) {
                summary.claims[""][1] = **found;
            }
            return summary;
        }
        return Summary{};
    }
    if (const auto* borrow = dynamic_cast<const BorrowExpr*>(expr)) {
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(borrow->target.get());
            ident && staticPoolTypes.contains(ident->name) &&
            !env.values.contains(ident->name)) {
            Summary summary;
            summary.claims[""][1].insert(
                nominalTypeIdentity(moduleName, ident->name));
            return summary;
        }
        return claimEventSummaryIn(borrow->target.get(), env,
                                   depth + 1);
    }
    if (const auto* ifExpr = dynamic_cast<const IfExpr*>(expr)) {
        Summary merged;
        for (const BlockStmt* branch :
             {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
            const Expr* tail = branchTail(branch);
            if (!tail) {
                return unknownClaimSummary();
            }
            // Branch locals (a container built then
            // extracted in the tail) are part of the env
            // the tail reads.
            ClaimEnv branchEnv = env;
            std::vector<Summary> discarded;
            claimEnvBlock(branch, branchEnv, discarded,
                          depth + 1, false);
            unionClaimSummary(
                merged,
                claimEventSummaryIn(tail, branchEnv, depth + 1));
        }
        return merged;
    }
    if (const auto* pick = dynamic_cast<const PickExpr*>(expr)) {
        if (pick->branches.empty()) {
            return unknownClaimSummary();
        }
        const Summary scrutinee = claimSummaryIn(
            pick->value.get(), env, depth + 1);
        Summary merged;
        for (const PickBranch& branch : pick->branches) {
            const Expr* tail = branchTail(branch.body.get());
            if (!tail) {
                return unknownClaimSummary();
            }
            ClaimEnv branchEnv = env;
            for (const std::string& name : branch.bindings) {
                Summary payload =
                    claimSummaryAtPath(scrutinee, "[]");
                branchEnv.values[name] = std::move(payload);
            }
            std::vector<Summary> discarded;
            claimEnvBlock(branch.body.get(), branchEnv,
                          discarded, depth + 1, false);
            unionClaimSummary(
                merged,
                claimEventSummaryIn(tail, branchEnv, depth + 1));
        }
        return merged;
    }
    if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get());
            member && member->member == "take") {
            if (const auto* ident = dynamic_cast<const IdentExpr*>(
                    member->object.get());
                ident && staticPoolTypes.contains(ident->name) &&
                !env.values.contains(ident->name)) {
                Summary summary;
                summary.claims[""][1].insert(
                    nominalTypeIdentity(moduleName, ident->name));
                return summary;
            }
        }
        // An implicit invocation at this call (the
        // Hash/Equal a Set/Map builtin runs on its key
        // type, a derived/builtin show/hash/equal)
        // claims exactly as the explicit dispatch
        // would (integrasi44 audit).
        {
            const Summary implicit =
                implicitClaimEventSummaryIn(
                    call, env, depth + 1);
            if (!implicit.dispatches.empty()) {
                return implicit;
            }
        }
        // Obtaining an extracted closure/container makes
        // no claim itself; the claim happens when the
        // extracted maker is called, which its nested
        // summary (claimSummaryIn) names.
        if (const auto* member = dynamic_cast<const MemberExpr*>(
                call->callee.get())) {
            const std::string& receiver =
                typeOfExpr(member->object.get()).name;
            const bool containerReceiver =
                receiver == "Vec" || receiver == "Array" ||
                receiver == "Span" || receiver == "Queue" ||
                receiver == "Map" || receiver == "Set" ||
                receiver == "Arena" || receiver == "Pool" ||
                receiver == "Anchor";
            const std::string& method = member->member;
            if (containerReceiver &&
                (method == "span" || method == "try_span" ||
                 method == "pop" || method == "get" ||
                 method == "get_mut" || method == "try_get" ||
                 method == "try_get_mut" ||
                 method == "replace" || method == "remove" ||
                 method == "insert" || method == "push" ||
                 method == "try_push" || method == "alloc" ||
                 method == "try_alloc" || method == "clone" ||
                 method == "default" || method == "new")) {
                return Summary{};
            }
        }
        const FunctionSignature* signature =
            resolveCallSignature(call->callee.get());
        const auto methodSignature =
            resolveMethodSignature(call->callee.get());
        const FunctionSignature* sig =
            methodSignature.has_value() ? &methodSignature->function
                                        : signature;
        if (sig) {
            Summary event;
            bool proven = false;
            if (!sig->viewReturnStaticClaims.empty()) {
                event.claims[""][1] = sig->viewReturnStaticClaims;
                proven = true;
            }
            if (sig->claimEffects.has_value() &&
                !sig->claimEffects->unknown) {
                proven = true;
                for (const auto& [root, liveMax] :
                     sig->claimEffects->rootLiveMax) {
                    (void)liveMax;
                    event.claims[""][1].insert(root);
                }
                for (const auto& [dep, liveMax] :
                     sig->claimEffects->paramLiveMax) {
                    (void)liveMax;
                    const auto& [path, input, delta] = dep;
                    const auto argsIt =
                        sig->claimEffects->paramArgs.find(dep);
                    if (argsIt ==
                            sig->claimEffects->paramArgs.end() ||
                        argsIt->second.empty()) {
                        Summary::ClaimDep claimDep;
                        claimDep.path = path;
                        claimDep.input = input;
                        claimDep.delta = delta - 1;
                        event.paramDeps[""][1].insert(
                            std::move(claimDep));
                    } else {
                        // One dependency per recorded
                        // invocation, carrying its
                        // arguments in the callee's input
                        // namespace; composing with the
                        // actual inputs below substitutes
                        // them.
                        for (const auto& argList :
                             argsIt->second) {
                            Summary::ClaimDep claimDep;
                            claimDep.path = path;
                            claimDep.input = input;
                            claimDep.delta = delta - 1;
                            claimDep.args = argList;
                            event.paramDeps[""][1].insert(
                                std::move(claimDep));
                        }
                    }
                }
                const std::vector<Summary> inputs = claimCallInputs(
                    call, methodSignature, env, depth + 1);
                const auto bindings = claimCallTypeBindings(
                    call, sig, methodSignature);
                for (const auto& effect :
                     sig->claimEffects->dispatches) {
                    auto term = effect.term;
                    for (Summary& input : term.inputs) {
                        input = applyClaimSummary(input, inputs,
                                                  &bindings);
                    }
                    term.receiverType = substituteType(
                        term.receiverType, bindings);
                    for (ResolvedType& arg : term.contractArgs) {
                        arg = substituteType(arg, bindings);
                    }
                    term.path.clear();
                    term.onlyDepth = 1;
                    term.depthDelta =
                        1 - static_cast<int>(effect.depth);
                    event.dispatches.push_back(std::move(term));
                }
            }
            if (proven) {
                // Compose the symbolic parameter
                // dependencies with the actual inputs:
                // an imported helper invoking a parameter
                // closure claims what the argument handed
                // to it claims, at this call.
                const std::vector<Summary> inputs =
                    claimCallInputs(call, methodSignature,
                                    env, depth + 1);
                const auto bindings = claimCallTypeBindings(
                    call, sig, methodSignature);
                Summary depsOnly;
                depsOnly.paramDeps = event.paramDeps;
                event.paramDeps.clear();
                const Summary composed = applyClaimSummary(
                    depsOnly, inputs, &bindings);
                if (composed.unknown) {
                    return unknownClaimSummary();
                }
                unionClaimSummary(event, composed);
                return event;
            }
            // A bound dispatch claims what the admitted
            // implementation claims: record the effect
            // term the instantiation resolves, instead
            // of proving no claim from the contract
            // signature's empty static-claim set.
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get())) {
                const std::vector<Summary> inputs =
                    claimCallInputs(call, methodSignature, env,
                                    depth + 1);
                if (const auto dispatch = dispatchSummaryForCall(
                        call, sig, methodSignature, inputs,
                        typeOfExpr(member->object.get()))) {
                    Summary event = substituteClaimSummaryTypes(
                        *dispatch, claimTypeBindings);
                    for (auto& term : event.dispatches) {
                        term.effect = true;
                        term.onlyDepth = 1;
                    }
                    return event;
                }
            }
            if (sig->viewReturnSourceProven &&
                sig->hasViewReturnSourceSummary() &&
                !fnDeclsByIdentity.contains(sig->identity)) {
                // An imported proven view return claims
                // through its stamped token, not an
                // event this module cannot name. A local
                // callee still composes its event
                // summary below: a generic helper whose
                // return is proven at the declaration
                // (`fn gapply[T](f: fn() -> T) -> T`)
                // claims through invoking its argument
                // at a scalar/carrier instantiation,
                // and returning empty here lost that
                // claim inside a closure summary.
                return Summary{};
            }
            // A local callee's claim effect names the
            // concrete roots its body may claim when
            // called (fnClaimRoots fixpoint), whatever
            // its return type: a scalar-returning
            // claimer claims exactly as a
            // handle-returning one does. Rechecking the
            // body at the call site still proves the
            // symbolic remainder (parameter/dispatch
            // dependencies this root set cannot name).
            if (fnDeclsByIdentity.contains(sig->identity)) {
                if (const auto found =
                        fnClaimEventSummaries.find(
                            sig->identity);
                    found != fnClaimEventSummaries.end()) {
                    if (found->second.unknown) {
                        return unknownClaimSummary();
                    }
                    const std::vector<Summary> inputs =
                        claimCallInputs(call, methodSignature,
                                        env, depth + 1);
                    const auto bindings =
                        claimCallTypeBindings(
                            call, sig, methodSignature);
                    Summary event = applyClaimSummary(
                        found->second, inputs, &bindings);
                    if (!sig->viewReturnStaticClaims.empty()) {
                        event.claims[""][1].insert(
                            sig->viewReturnStaticClaims.begin(),
                            sig->viewReturnStaticClaims.end());
                    }
                    return event;
                }
                Summary event;
                if (const auto found =
                        fnClaimRoots.find(sig->identity);
                    found != fnClaimRoots.end() &&
                    !found->second.empty()) {
                    event.claims[""][1] = found->second;
                } else if (fnClaimRootsUnknown.contains(
                               sig->identity)) {
                    return unknownClaimSummary();
                }
                return event;
            }
            return unknownClaimSummary();
        }
        // A closure call: the callee summary's depth-1
        // claims, dependencies, and dispatch terms are
        // exactly what this call claims.
        const Summary callee =
            claimSummaryIn(call->callee.get(), env, depth + 1);
        if (callee.unknown) {
            return unknownClaimSummary();
        }
        Summary event;
        const std::set<std::string> roots =
            rootsAtClaimDepth(callee, 1);
        if (!roots.empty()) {
            event.claims[""][1] = roots;
        }
        std::vector<Summary> argSummaries;
        for (const auto& arg : call->args) {
            argSummaries.push_back(
                claimSummaryIn(arg.get(), env, depth + 1));
        }
        if (const auto pathIt = callee.paramDeps.find("");
            pathIt != callee.paramDeps.end()) {
            for (const size_t depDepth : {size_t{0}, size_t{1}}) {
                if (const auto found = pathIt->second.find(depDepth);
                    found != pathIt->second.end()) {
                    for (auto dep : found->second) {
                        // Calling the parameter closure
                        // itself: record the invocation
                        // arguments on its identity
                        // dependency, so composing with
                        // the actual closure (which may
                        // claim through its arguments)
                        // names the claim.
                        if (depDepth == 0 &&
                            !dep.placeholderId.empty() &&
                            dep.args.empty() && dep.delta == 0) {
                            dep.identityPlaceholder = false;
                            dep.args = argSummaries;
                        }
                        event.paramDeps[""][1].insert(
                            std::move(dep));
                    }
                }
            }
        }
        if (const auto pathIt = callee.callDeps.find("");
            pathIt != callee.callDeps.end()) {
            std::set<Summary::ClaimDep> deps;
            for (const size_t depDepth : {size_t{0}, size_t{1}}) {
                if (const auto found = pathIt->second.find(depDepth);
                    found != pathIt->second.end()) {
                    deps.insert(found->second.begin(),
                                found->second.end());
                }
            }
            if (!deps.empty()) {
                unionClaimSummary(
                    event,
                    applyClaimCallDeps(deps, argSummaries));
            }
        }
        for (auto term : callee.dispatches) {
            if (term.onlyDepth == 0 || term.onlyDepth == 1) {
                term.onlyDepth = 1;
                // This call is the dispatch result's
                // invocation: record its arguments so
                // resolution composes the returned
                // value's call dependencies with them
                // (`get_dispatch(ref m)(claimer)`).
                // The callee place was already extracted,
                // so the term's value path is spent.
                term.path.clear();
                if (!term.callArgs.has_value()) {
                    term.callArgs = argSummaries;
                }
                event.dispatches.push_back(std::move(term));
            }
        }
        return event;
    }
    if (dynamic_cast<const MemberExpr*>(expr) ||
        dynamic_cast<const IndexExpr*>(expr)) {
        const Summary place = claimSummaryIn(expr, env, depth + 1);
        if (place.unknown) {
            return unknownClaimSummary();
        }
        Summary event;
        const std::set<std::string> roots =
            rootsAtClaimDepth(place, 1);
        if (!roots.empty()) {
            event.claims[""][1] = roots;
        }
        return event;
    }
    if (dynamic_cast<const StringExpr*>(expr)) {
        return Summary{};
    }
    // An implicit invocation node (operator method,
    // f-string Show, Set/Map literal Hash/Equal):
    // obtaining its value claims what its operands
    // claim plus what the implicit implementation
    // claims (integrasi44 audit).
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        Summary merged = claimEventSummaryIn(
            binary->left.get(), env, depth + 1);
        if (binary->op != "is") {
            unionClaimSummary(
                merged,
                claimEventSummaryIn(
                    binary->right.get(), env, depth + 1));
        }
        unionClaimSummary(
            merged,
            implicitClaimEventSummaryIn(
                expr, env, depth + 1));
        return merged;
    }
    if (const auto* fstring =
            dynamic_cast<const FStringExpr*>(expr)) {
        Summary merged;
        for (const FStringPart& part : fstring->parts) {
            if (part.expr) {
                unionClaimSummary(
                    merged,
                    claimEventSummaryIn(
                        part.expr.get(), env, depth + 1));
            }
        }
        unionClaimSummary(
            merged,
            implicitClaimEventSummaryIn(
                expr, env, depth + 1));
        return merged;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr);
        array && (array->isSet || array->isMap)) {
        Summary merged;
        for (const auto& element : array->elements) {
            unionClaimSummary(
                merged,
                claimEventSummaryIn(
                    element.get(), env, depth + 1));
        }
        unionClaimSummary(
            merged,
            implicitClaimEventSummaryIn(
                expr, env, depth + 1));
        return merged;
    }
    return unknownClaimSummary();
}

// Static roots a view-valued expression is proven to
// exclusively claim, or nullopt when unproven. This is
// the depth-1 claim of a closure returning the value.
std::optional<std::set<std::string>>
OwnershipChecker::viewClaimsIn(const Expr* expr,
                               const ClaimEnv& env,
                               size_t depth) const {
    const Summary event = claimEventSummaryIn(expr, env, depth);
    const Summary resolved = resolveClaimDispatches(event);
    const std::set<std::string> roots =
        rootsAtClaimDepth(resolved, 1);
    if (!roots.empty()) {
        // Proven roots name a claim even when an
        // unknown or symbolic side merged in.
        return roots;
    }
    if (resolved.unknown || !resolved.dispatches.empty() ||
        resolved.paramDeps.contains("")) {
        // A dispatch whose receiver is still generic, or
        // a parameter dependency, names no concrete root
        // yet: the claim is symbolic, not proven empty.
        return std::nullopt;
    }
    return roots;
}

std::vector<BorrowToken>
OwnershipChecker::claimEventStaticTokens(
    const Expr* expr) const {
    std::vector<BorrowToken> tokens;
    if (!expr) {
        return tokens;
    }
    ClaimEnv env;
    const Summary event = claimEventSummaryIn(expr, env, 0);
    const Summary resolved = resolveClaimDispatches(event);
    for (const std::string& root :
         rootsAtClaimDepth(resolved, 1)) {
        // Only a qualified static root stamps a claim
        // token: an unqualified root here names a local
        // owner place (a `try_get_mut` cell of a local
        // Pool), whose borrow token the candidate set
        // already carries; stamping it again as a
        // static claim made the closure capturing the
        // cell conflict with itself.
        if (root.find("::") == std::string::npos) {
            continue;
        }
        BorrowToken token;
        token.rootName = root;
        token.viewKind = "ref mut";
        token.rootBindingIdentity = "static:" + root;
        tokens.push_back(std::move(token));
    }
    return tokens;
}

// Summary of a value that may hold a closure (directly,
// in a field/element, or returned by a maker).
Summary OwnershipChecker::claimSummaryIn(const Expr* expr,
                                         const ClaimEnv& env,
                                         size_t depth) const {
    if (!expr || depth > 512) {
        return unknownClaimSummary();
    }
    const ResolvedType type = typeOfExpr(expr);
    if (const auto* ident = dynamic_cast<const IdentExpr*>(expr)) {
        if (const auto* found = env.values.find(ident->name);
            found) {
            return found->has_value() ? **found
                                             : unknownClaimSummary();
        }
        if (!ident->backendBindingKey.empty()) {
            if (const auto found = claimSummaryByKey.find(
                    ident->backendBindingKey);
                found != claimSummaryByKey.end()) {
                return found->second;
            }
            if (claimSummaryUnknownKeys.contains(
                    ident->backendBindingKey)) {
                return unknownClaimSummary();
            }
        }
        if (const auto found = claimSummaryByName.find(ident->name);
            found != claimSummaryByName.end()) {
            return found->second;
        }
        // A named function is only called, never a value;
        // a plain owned value holds no closure claim.
        return typeContainsFnDeep(type) ? unknownClaimSummary()
                                        : Summary{};
    }
    if (const auto* closure =
            dynamic_cast<const ClosureExpr*>(expr)) {
        ClaimEnv bodyEnv = env;
        std::set<std::string> ownPlaceholderIds;
        for (size_t i = 0; i < closure->params.size(); ++i) {
            const ClosureParam& param = closure->params[i];
            // A closure parameter is symbolic, not
            // unknown: calling it records a call
            // dependency on this closure's argument at
            // that index, composed at the call site
            // with the actual closure handed over.
            Summary symbolic;
            Summary::ClaimDep seed;
            seed.input = i;
            seed.identityPlaceholder = true;
            seed.placeholderId =
                "closure-param:" +
                std::to_string(reinterpret_cast<uintptr_t>(
                    closure)) +
                ":" + param.name;
            ownPlaceholderIds.insert(seed.placeholderId);
            symbolic.callDeps[""][1].insert(std::move(seed));
            bodyEnv.values[param.name] = std::move(symbolic);
            bodyEnv.views[param.name] = std::nullopt;
        }
        // Claim events the body itself makes when this
        // closure is called, whatever it returns: a
        // scalar-returning claimer (`|| claim_len()`,
        // a block that takes and returns a length)
        // claims at depth 1 exactly as a
        // handle-returning one does. Nested closure
        // bodies are not walked -- their claim happens
        // when they are called, named by their own
        // summary -- except an immediately called
        // literal, whose call event names it.
        std::function<void(const BlockStmt*, Summary&)> collectBlock;
        const std::function<void(const Expr*, Summary&)> collectExpr =
            [&](const Expr* expr, Summary& out) {
            if (!expr || out.unknown) {
                return;
            }
            if (const auto* call =
                    dynamic_cast<const CallExpr*>(expr)) {
                const Summary event = claimEventSummaryIn(
                    call, bodyEnv, depth + 1);
                // A builtin method (`len`, `push`) makes
                // no static claim of its own; its
                // unproven summary must not poison the
                // closure summary, or every scalar
                // claimer ending in `.len()` stays
                // unknown and unseeded. The claim routes
                // a builtin does have (`take`, extraction)
                // name their root in the event above.
                const auto method =
                    resolveMethodSignature(call->callee.get());
                if (!event.unknown ||
                    !(method.has_value() && method->isBuiltin)) {
                    unionClaimSummary(out, event);
                }
                if (!dynamic_cast<const ClosureExpr*>(
                        call->callee.get())) {
                    collectExpr(call->callee.get(), out);
                }
                for (const auto& arg : call->args) {
                    collectExpr(arg.get(), out);
                }
                return;
            }
            if (dynamic_cast<const ClosureExpr*>(expr)) {
                return;
            }
            if (const auto* binary =
                    dynamic_cast<const BinaryExpr*>(expr)) {
                collectExpr(binary->left.get(), out);
                collectExpr(binary->right.get(), out);
            } else if (const auto* unary =
                           dynamic_cast<const UnaryExpr*>(expr)) {
                collectExpr(unary->operand.get(), out);
            } else if (const auto* member =
                           dynamic_cast<const MemberExpr*>(expr)) {
                collectExpr(member->object.get(), out);
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(expr)) {
                collectExpr(index->object.get(), out);
                collectExpr(index->index.get(), out);
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(expr)) {
                collectExpr(borrow->target.get(), out);
            } else if (const auto* tuple =
                           dynamic_cast<const TupleExpr*>(expr)) {
                for (const auto& element : tuple->elements) {
                    collectExpr(element.get(), out);
                }
            } else if (const auto* array =
                           dynamic_cast<const ArrayExpr*>(expr)) {
                for (const auto& element : array->elements) {
                    collectExpr(element.get(), out);
                }
            } else if (const auto* shape =
                           dynamic_cast<const ShapeInitExpr*>(expr)) {
                for (const auto& field : shape->fields) {
                    collectExpr(field.value.get(), out);
                }
            } else if (const auto* fstring =
                           dynamic_cast<const FStringExpr*>(expr)) {
                for (const auto& part : fstring->parts) {
                    collectExpr(part.expr.get(), out);
                }
            } else if (const auto* ifExpr =
                           dynamic_cast<const IfExpr*>(expr)) {
                collectExpr(ifExpr->condition.get(), out);
                collectBlock(ifExpr->thenBlock.get(), out);
                collectBlock(ifExpr->elseBlock.get(), out);
            } else if (const auto* pick =
                           dynamic_cast<const PickExpr*>(expr)) {
                collectExpr(pick->value.get(), out);
                for (const PickBranch& branch : pick->branches) {
                    collectBlock(branch.body.get(), out);
                }
            }
        };
        collectBlock = [&](const BlockStmt* block, Summary& out) {
            if (!block || out.unknown) {
                return;
            }
            for (const auto& stmtPtr : block->statements) {
                const Stmt* stmt = stmtPtr.get();
                if (const auto* binding =
                        dynamic_cast<const BindingStmt*>(stmt)) {
                    collectExpr(binding->value.get(), out);
                } else if (const auto* assign =
                               dynamic_cast<const AssignStmt*>(stmt)) {
                    collectExpr(assign->target.get(), out);
                    collectExpr(assign->value.get(), out);
                } else if (const auto* ret =
                               dynamic_cast<const ReturnStmt*>(stmt)) {
                    collectExpr(ret->value.get(), out);
                } else if (const auto* exprStmt =
                               dynamic_cast<const ExprStmt*>(stmt)) {
                    collectExpr(exprStmt->expr.get(), out);
                } else if (const auto* nested =
                               dynamic_cast<const BlockStmt*>(stmt)) {
                    collectBlock(nested, out);
                } else if (const auto* scope =
                               dynamic_cast<const ScopeStmt*>(stmt)) {
                    collectBlock(scope->body.get(), out);
                } else if (const auto* ifStmt =
                               dynamic_cast<const IfStmt*>(stmt)) {
                    collectExpr(ifStmt->condition.get(), out);
                    collectBlock(ifStmt->thenBlock.get(), out);
                    collectBlock(ifStmt->elseBlock.get(), out);
                } else if (const auto* loop =
                               dynamic_cast<const LoopStmt*>(stmt)) {
                    collectExpr(loop->condition.get(), out);
                    collectBlock(loop->body.get(), out);
                } else if (const auto* scan =
                               dynamic_cast<const ScanStmt*>(stmt)) {
                    collectExpr(scan->iterable.get(), out);
                    collectBlock(scan->body.get(), out);
                } else if (const auto* tryStmt =
                               dynamic_cast<const TryStmt*>(stmt)) {
                    collectExpr(tryStmt->expr.get(), out);
                    collectBlock(tryStmt->failBlock.get(), out);
                } else if (const auto* pick =
                               dynamic_cast<const PickStmt*>(stmt)) {
                    collectExpr(pick->value.get(), out);
                    for (const PickBranch& branch : pick->branches) {
                        collectBlock(branch.body.get(), out);
                    }
                }
                if (out.unknown) {
                    return;
                }
            }
        };
        std::vector<Summary> returns;
        if (closure->bodyExpr) {
            const ResolvedType resultType =
                typeOfExpr(closure->bodyExpr.get());
            Summary summary;
            if (typeContainsFnDeep(resultType) ||
                resultType.isGeneric) {
                summary = shiftedUpClaimSummary(claimSummaryIn(
                    closure->bodyExpr.get(), bodyEnv, depth + 1));
            } else if (resultType.isView() ||
                       isBorrowCarrierType(resultType)) {
                summary = claimEventSummaryIn(
                    closure->bodyExpr.get(), bodyEnv, depth + 1);
            }
            Summary events;
            collectExpr(closure->bodyExpr.get(), events);
            unionClaimSummary(summary, events);
            returns.push_back(std::move(summary));
        } else if (closure->bodyBlock) {
            claimEnvBlock(closure->bodyBlock.get(), bodyEnv,
                          returns, depth + 1, true);
            Summary events;
            collectBlock(closure->bodyBlock.get(), events);
            returns.push_back(std::move(events));
        } else {
            return unknownClaimSummary();
        }
        if (returns.empty()) {
            return unknownClaimSummary();
        }
        Summary merged;
        for (const Summary& part : returns) {
            unionClaimSummary(merged, part);
        }
        routeClosureClaimDeps(merged, ownPlaceholderIds);
        return merged;
    }
    if (const auto* member = dynamic_cast<const MemberExpr*>(expr)) {
        // A recorded place summary (`holder.f` stored
        // through a field assignment) wins over deriving
        // from the root value.
        const Expr* root = expr;
        std::string path;
        while (const auto* inner =
                   dynamic_cast<const MemberExpr*>(root)) {
            path = "." + inner->member + path;
            root = inner->object.get();
        }
        if (const auto* rootIdent =
                dynamic_cast<const IdentExpr*>(root);
            rootIdent && !rootIdent->backendBindingKey.empty()) {
            const std::string key =
                rootIdent->backendBindingKey + "|" + path;
            if (const auto found = claimSummaryByKey.find(key);
                found != claimSummaryByKey.end()) {
                return found->second;
            }
            if (claimSummaryUnknownKeys.contains(key)) {
                return unknownClaimSummary();
            }
        }
        return claimSummaryAtPath(
            claimSummaryIn(member->object.get(), env, depth + 1),
            "." + member->member);
    }
    if (const auto* index = dynamic_cast<const IndexExpr*>(expr)) {
        std::optional<size_t> literalIndex;
        if (const auto* literal =
                dynamic_cast<const IntExpr*>(index->index.get());
            literal && !literal->value.empty() &&
            std::all_of(literal->value.begin(),
                        literal->value.end(),
                        [](char c) { return c >= '0' && c <= '9'; })) {
            literalIndex = static_cast<size_t>(
                std::stoull(literal->value));
        }
        return claimSummaryAtElement(
            claimSummaryIn(index->object.get(), env, depth + 1),
            literalIndex);
    }
    if (const auto* borrow = dynamic_cast<const BorrowExpr*>(expr)) {
        return claimSummaryIn(borrow->target.get(), env, depth + 1);
    }
    if (const auto* shape = dynamic_cast<const ShapeInitExpr*>(expr)) {
        Summary merged;
        for (const ShapeInitField& field : shape->fields) {
            if (!field.value ||
                !typeMayCarryClaim(
                    typeOfExpr(field.value.get()))) {
                continue;
            }
            unionClaimSummary(merged,
                      prefixedClaimSummary(claimSummaryIn(field.value.get(), env,
                                              depth + 1),
                               "." + field.name));
        }
        return merged;
    }
    if (const auto* tuple = dynamic_cast<const TupleExpr*>(expr)) {
        Summary merged;
        for (size_t i = 0; i < tuple->elements.size(); ++i) {
            if (!typeMayCarryClaim(
                    typeOfExpr(tuple->elements[i].get()))) {
                continue;
            }
            unionClaimSummary(merged,
                      prefixedClaimSummary(claimSummaryIn(
                                   tuple->elements[i].get(), env,
                                   depth + 1),
                               "." + std::to_string(i)));
        }
        return merged;
    }
    if (const auto* array = dynamic_cast<const ArrayExpr*>(expr)) {
        Summary merged;
        for (size_t i = 0; i < array->elements.size(); ++i) {
            const auto& element = array->elements[i];
            if (!typeMayCarryClaim(typeOfExpr(element.get()))) {
                continue;
            }
            // A vec/array literal knows each element's
            // index; a set/map literal does not name the
            // slot a later extraction reads.
            const std::string prefix =
                array->isSet || array->isMap
                    ? "[]"
                    : "[]" + std::to_string(i);
            unionClaimSummary(merged,
                      prefixedClaimSummary(claimSummaryIn(element.get(), env,
                                              depth + 1),
                               prefix));
        }
        return merged;
    }
    if (const auto* ifExpr = dynamic_cast<const IfExpr*>(expr)) {
        Summary merged;
        for (const BlockStmt* branch :
             {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
            const Expr* tail = branchTail(branch);
            if (!tail) {
                return unknownClaimSummary();
            }
            // Walk the branch so locals it builds (and
            // stores into) are in the env its tail reads:
            // `if c { var q = Queue.default(); q.push(m);
            // q }` keeps the element claim.
            ClaimEnv branchEnv = env;
            std::vector<Summary> discarded;
            claimEnvBlock(branch, branchEnv, discarded,
                          depth + 1, false);
            unionClaimSummary(
                merged,
                claimSummaryIn(tail, branchEnv, depth + 1));
        }
        return merged;
    }
    if (const auto* pick = dynamic_cast<const PickExpr*>(expr)) {
        if (pick->branches.empty()) {
            return unknownClaimSummary();
        }
        const Summary scrutinee = claimSummaryIn(
            pick->value.get(), env, depth + 1);
        Summary merged;
        for (const PickBranch& branch : pick->branches) {
            const Expr* tail = branchTail(branch.body.get());
            if (!tail) {
                return unknownClaimSummary();
            }
            ClaimEnv branchEnv = env;
            for (const std::string& name : branch.bindings) {
                Summary payload =
                    claimSummaryAtPath(scrutinee, "[]");
                branchEnv.values[name] = std::move(payload);
            }
            std::vector<Summary> discarded;
            claimEnvBlock(branch.body.get(), branchEnv,
                          discarded, depth + 1, false);
            unionClaimSummary(
                merged,
                claimSummaryIn(tail, branchEnv, depth + 1));
        }
        return merged;
    }
    if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
        // Carrier constructors pass the payload summary
        // through under the element path.
        if (semantic) {
            const auto ctor =
                semantic->result().choiceConstructors.find(expr);
            if (ctor != semantic->result().choiceConstructors.end() &&
                !call->args.empty()) {
                Summary merged;
                for (size_t i = 0; i < call->args.size(); ++i) {
                    if (!typeMayCarryClaim(
                            typeOfExpr(call->args[i].get()))) {
                        continue;
                    }
                    unionClaimSummary(
                        merged,
                        prefixedClaimSummary(
                            claimSummaryIn(call->args[i].get(),
                                           env, depth + 1),
                            call->args.size() == 1
                                ? std::string("[]")
                                : "[]." + std::to_string(i)));
                }
                return merged;
            }
        }
        // Builtin container extraction: the element/payload
        // claim summary rides the receiver summary at the
        // element path, rebased to wherever the result
        // spells it. A builtin has no signature summary, so
        // without this every extraction (`span()`, `pop()`,
        // `get`/`get_mut`/`try_get`, `replace`, `remove`,
        // an `insert` handing the old value back) read as
        // unknown/empty and a second live claim through
        // the extracted closure passed `check` to panic
        // `already taken` at runtime. Only the builtin
        // receiver types take this path; a user method
        // spelled `pop` on another type keeps its own
        // signature summary below.
        if (const auto* member = dynamic_cast<const MemberExpr*>(
                call->callee.get())) {
            const std::string& method = member->member;
            const ResolvedType receiverType =
                typeOfExpr(member->object.get());
            const std::string& receiver = receiverType.name;
            const bool containerReceiver =
                receiver == "Vec" || receiver == "Array" ||
                receiver == "Span" || receiver == "Queue" ||
                receiver == "Map" || receiver == "Set" ||
                receiver == "Arena" || receiver == "Pool" ||
                receiver == "Anchor";
            // Associated constructors of an empty container
            // hold no closure yet: proven empty, not unknown
            // (an unknown here poisoned the binding, so a
            // later `push`/`alloc` store could never stamp
            // the element claim). `Anchor.new(value)` wraps
            // its payload at the element path.
            if (const auto* objectIdent =
                    dynamic_cast<const IdentExpr*>(
                        member->object.get());
                objectIdent &&
                !env.values.contains(objectIdent->name) &&
                objectIdent->backendBindingKey.empty() &&
                (method == "default" || method == "new") &&
                (objectIdent->name == "Vec" ||
                 objectIdent->name == "Array" ||
                 objectIdent->name == "Queue" ||
                 objectIdent->name == "Map" ||
                 objectIdent->name == "Set" ||
                 objectIdent->name == "Arena" ||
                 objectIdent->name == "Pool" ||
                 objectIdent->name == "Anchor")) {
                if (objectIdent->name == "Anchor" &&
                    call->args.size() == 1) {
                    return prefixedClaimSummary(
                        claimSummaryIn(call->args.front().get(),
                                       env, depth + 1),
                        "[]");
                }
                return Summary{};
            }
            if (containerReceiver) {
                if ((method == "insert" ||
                     method == "replace") &&
                    env.values.empty()) {
                    const auto snapshot =
                        claimOldValueSummary.find(call);
                    if (snapshot !=
                        claimOldValueSummary.end()) {
                        return snapshot->second;
                    }
                }
                const Summary receiverSummary = claimSummaryIn(
                    member->object.get(), env, depth + 1);
                // Result spells the element at its own root:
                // `get`/`get_mut` on Arena/Pool/Anchor hand
                // back `ref T`, `replace` the old element.
                if ((method == "get" || method == "get_mut") &&
                    (receiver == "Arena" || receiver == "Pool" ||
                     receiver == "Anchor")) {
                    return claimSummaryAtPath(receiverSummary,
                                              "[]");
                }
                if (method == "replace" &&
                    (receiver == "Vec" || receiver == "Array")) {
                    std::optional<size_t> literalIndex;
                    if (!call->args.empty()) {
                        if (const auto* literal =
                                dynamic_cast<const IntExpr*>(
                                    call->args.front().get());
                            literal &&
                            !literal->value.empty() &&
                            std::all_of(
                                literal->value.begin(),
                                literal->value.end(),
                                [](char c) {
                                    return c >= '0' && c <= '9';
                                })) {
                            literalIndex =
                                static_cast<size_t>(std::stoull(
                                    literal->value));
                        }
                    }
                    return claimSummaryAtElement(receiverSummary,
                                                 literalIndex);
                }
                // Result spells the element under its payload
                // path, exactly where the receiver summary
                // already keeps it: `pop`/`remove`/`insert`
                // (old value) and Map `get`/`get_mut` return
                // `Maybe[...]`, Arena/Pool `try_get` returns
                // `Result[ref T, ...]`, and `span()` keeps
                // the element path for indexing.
                if (method == "span" &&
                    (receiver == "Vec" || receiver == "Array" ||
                     receiver == "Span")) {
                    return receiverSummary;
                }
                if (method == "try_span" &&
                    (receiver == "Vec" || receiver == "Array" ||
                     receiver == "Span")) {
                    return prefixedClaimSummary(receiverSummary,
                                                "[]");
                }
                if (method == "pop" &&
                    (receiver == "Vec" || receiver == "Queue")) {
                    return receiverSummary;
                }
                if ((method == "get" || method == "get_mut" ||
                     method == "remove" || method == "insert") &&
                    receiver == "Map") {
                    return receiverSummary;
                }
                if ((method == "try_get" ||
                     method == "try_get_mut") &&
                    (receiver == "Arena" || receiver == "Pool")) {
                    return receiverSummary;
                }
                // `try_push` hands the argument back under
                // the payload path when it cannot store it.
                if (method == "try_push" &&
                    (receiver == "Vec" || receiver == "Queue") &&
                    call->args.size() == 1) {
                    return prefixedClaimSummary(
                        claimSummaryIn(call->args.front().get(),
                                       env, depth + 1),
                        "[]");
                }
                if (method == "clone") {
                    return receiverSummary;
                }
                // Storing/scalar builtin results hold no
                // closure claim of their own; the store
                // itself is recorded on the receiver place
                // by the statement/call walks.
                if (method == "push" || method == "alloc" ||
                    method == "try_alloc" || method == "reset" ||
                    method == "len" || method == "is_empty" ||
                    method == "capacity" ||
                    method == "contains" ||
                    (method == "insert" && receiver == "Set") ||
                    (method == "remove" && receiver == "Set") ||
                    method == "truncate" || method == "clear" ||
                    method == "reserve" ||
                    method == "shrink_to_fit" ||
                    method == "take") {
                    return Summary{};
                }
            }
        }
        const FunctionSignature* signature =
            resolveCallSignature(call->callee.get());
        const auto methodSignature =
            resolveMethodSignature(call->callee.get());
        const FunctionSignature* sig =
            methodSignature.has_value() ? &methodSignature->function
                                        : signature;
        if (sig) {
            const std::vector<Summary> inputs = claimCallInputs(
                call, methodSignature, env, depth + 1);
            const auto bindings =
                claimCallTypeBindings(call, sig, methodSignature);
            if (const auto summary =
                    claimSummaryForSignature(sig)) {
                return applyClaimSummary(*summary, inputs,
                                         &bindings);
            }
            // A bound dispatch (`x.make()` on a generic
            // receiver) names the contract, method, and
            // receiver pattern; the instantiation
            // resolves the one admitted implementation.
            if (const auto* member = dynamic_cast<const MemberExpr*>(
                    call->callee.get())) {
                if (const auto dispatch = dispatchSummaryForCall(
                        call, sig, methodSignature, inputs,
                        typeOfExpr(member->object.get()))) {
                    return substituteClaimSummaryTypes(
                        *dispatch, claimTypeBindings);
                }
            }
            // An imported maker without a summary, or a
            // builtin: unknown provenance, never guessed.
            return typeContainsFnDeep(type) || type.isGeneric
                ? unknownClaimSummary()
                : Summary{};
        }
        // Calling a closure value that returns a closure:
        // shift its summary down one depth.
        return shiftedDownClaimSummary(
            claimSummaryIn(call->callee.get(), env, depth + 1));
    }
    if (const auto* binary = dynamic_cast<const BinaryExpr*>(expr)) {
        const FunctionSignature* signature =
            resolveOperatorSignature(binary);
        if (signature) {
            if (const auto summary =
                    claimSummaryForSignature(signature)) {
                return applyClaimSummary(
                    *summary,
                    {claimSummaryIn(binary->left.get(), env,
                                    depth + 1),
                     claimSummaryIn(binary->right.get(), env,
                                    depth + 1)});
            }
        }
        return typeContainsFnDeep(type) ? unknownClaimSummary()
                                        : Summary{};
    }
    return typeContainsFnDeep(type) ? unknownClaimSummary() : Summary{};
}

namespace {

// The stored argument of a builtin container store call,
// or nullptr when the call is not one. `insert`/`replace`
// store their second argument (the value/new element);
// the rest store the first.
const Expr* containerStoreArg(const CallExpr* call,
                              const MemberExpr*& memberOut) {
    memberOut = dynamic_cast<const MemberExpr*>(
        call->callee.get());
    if (!memberOut) {
        return nullptr;
    }
    const std::string& method = memberOut->member;
    const bool store = method == "push" ||
        method == "try_push" || method == "alloc" ||
        method == "try_alloc" || method == "insert" ||
        method == "replace";
    if (!store || call->args.empty()) {
        return nullptr;
    }
    if ((method == "insert" || method == "replace") &&
        call->args.size() > 1) {
        return call->args[1].get();
    }
    return call->args.front().get();
}

bool isContainerReceiverName(const std::string& name) {
    return name == "Vec" || name == "Array" ||
        name == "Span" || name == "Queue" || name == "Map" ||
        name == "Set" || name == "Arena" || name == "Pool";
}

// Root binding name and claim place path of a receiver
// place (`holder.fs`, `rows[0]`, `ref mut queue`).
bool receiverPlace(const Expr* expr, std::string& rootName,
                   std::string& path,
                   const IdentExpr*& rootIdent) {
    path.clear();
    const Expr* root = expr;
    while (root) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(root)) {
            path = "." + member->member + path;
            root = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(root)) {
            path = "[]" + path;
            root = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(root)) {
            root = borrow->target.get();
        } else {
            break;
        }
    }
    rootIdent = dynamic_cast<const IdentExpr*>(root);
    if (!rootIdent) {
        return false;
    }
    rootName = rootIdent->name;
    return true;
}

} // namespace

void OwnershipChecker::claimEnvStoresIn(const Expr* expr,
                                        ClaimEnv& env,
                                        size_t depth) const {
    if (!expr || depth > 512) {
        return;
    }
    if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
        claimEnvStoresIn(call->callee.get(), env, depth + 1);
        for (const auto& arg : call->args) {
            claimEnvStoresIn(arg.get(), env, depth + 1);
        }
        // A helper call storing into a container input
        // unions its proven store summary into that
        // place's env summary.
        {
            const FunctionSignature* signature =
                resolveCallSignature(call->callee.get());
            const auto methodSignature =
                resolveMethodSignature(call->callee.get());
            const FunctionSignature* sig =
                methodSignature.has_value()
                    ? &methodSignature->function
                    : signature;
            const auto stores =
                storeClaimSummariesForSignature(sig);
            if (sig && !stores.has_value() &&
                (!sig->contractIdentity.empty() ||
                 !sig->contractName.empty()) &&
                methodSignature.has_value()) {
                // Bound dispatch: the contract names no
                // implementation, so no proven store
                // summary exists, yet the admitted
                // implementation may store a fn argument
                // anywhere inside its `ref mut` receiver
                // or a `ref mut` container argument.
                // Recording nothing let a claimer stored
                // through generic dispatch be called
                // beside a live handle (integrasi42
                // audit). Union every may-carry argument
                // summary into every mutable target place
                // at the place itself; extraction reads
                // an above-place claim conservatively.
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                std::vector<std::pair<const Expr*, size_t>>
                    targets;
                std::vector<const Expr*> values;
                const auto classify =
                    [&](const Expr* input, bool isReceiver,
                        size_t inputIndex) {
                        const ResolvedType inputType =
                            typeOfExpr(input);
                        if (inputType.viewKind == "ref mut" ||
                            (isReceiver &&
                             inputType.isGeneric)) {
                            targets.emplace_back(input,
                                                 inputIndex);
                        }
                        if (typeMayCarryClaim(inputType)) {
                            values.push_back(input);
                        }
                    };
                if (member) {
                    classify(member->object.get(), true, 0);
                }
                for (size_t i = 0; i < call->args.size();
                     ++i) {
                    classify(call->args[i].get(), false,
                             i + 1);
                }
                for (const auto& [target, targetIndex] :
                     targets) {
                    std::string rootName;
                    std::string path;
                    const IdentExpr* rootIdent = nullptr;
                    if (!receiverPlace(target, rootName, path,
                                       rootIdent)) {
                        continue;
                    }
                    std::set<std::pair<std::string,
                                       std::string>>
                        places{{rootName, path}};
                    const auto* alias =
                        env.aliases.find(rootName);
                    if (alias) {
                        for (const auto& place : *alias) {
                            places.emplace(
                                place.first,
                                place.second + path);
                        }
                    }
                    // The implementation may also create
                    // a claimer itself and store it into
                    // the target (`arm` pushing
                    // `|| claim()`): no argument summary
                    // names that, so record a dispatch
                    // store term the instantiation
                    // resolves against the admitted
                    // implementation's store summary for
                    // this input place (integrasi43
                    // audit).
                    // Only a mutable target can receive
                    // a store: a read dispatch (`self:
                    // ref`) recording a store term only
                    // accumulated terms in the receiver
                    // summary until resolution exploded.
                    const bool mutableTarget =
                        targetIndex == 0
                            ? sig->receiverType.has_value() &&
                                  sig->receiverType->viewKind ==
                                      "ref mut"
                            : typeOfExpr(target).viewKind ==
                                  "ref mut";
                    if (member && mutableTarget) {
                        Summary::DispatchTerm term;
                        term.contractName = sig->contractName;
                        term.contractIdentity =
                            sig->contractIdentity;
                        term.methodName = member->member;
                        term.receiverType =
                            typeOfExpr(member->object.get());
                        term.inputs = claimCallInputs(
                            call, methodSignature, env,
                            depth + 1);
                        term.storeTarget =
                            static_cast<int>(targetIndex);
                        // The target input's own summary
                        // is already in the place summary
                        // this term joins; carrying it in
                        // the term makes resolution
                        // substitute the term into itself.
                        if (targetIndex < term.inputs.size()) {
                            term.inputs[targetIndex] = Summary{};
                        }
                        for (const auto& [placeRoot,
                                          placePath] :
                             places) {
                            Summary applied;
                            Summary::DispatchTerm placed = term;
                            placed.path = placePath;
                            applied.dispatches.push_back(
                                std::move(placed));
                            const auto* existing =
                                env.values.find(placeRoot);
                            if (existing &&
                                !existing->has_value()) {
                                continue;
                            }
                            if (existing) {
                                unionClaimSummary(
                                    applied, **existing);
                            }
                            env.values[placeRoot] =
                                std::optional<Summary>(
                                    std::move(applied));
                        }
                    }
                    for (const Expr* value : values) {
                        if (value == target) {
                            continue;
                        }
                        const Summary valueSummary =
                            claimSummaryIn(value, env,
                                           depth + 1);
                        for (const auto& [placeRoot,
                                          placePath] :
                             places) {
                            Summary applied =
                                prefixedClaimSummary(
                                    valueSummary, placePath);
                            const auto* existing =
                                env.values.find(placeRoot);
                            if (existing &&
                                !existing->has_value()) {
                                continue;
                            }
                            if (existing) {
                                unionClaimSummary(
                                    applied, **existing);
                            }
                            env.values[placeRoot] =
                                applied.unknown
                                    ? std::optional<Summary>(
                                          std::nullopt)
                                    : std::optional<Summary>(
                                          std::move(applied));
                        }
                    }
                }
            }
            if (stores.has_value() && !stores->empty()) {
                const std::vector<Summary> inputs =
                    claimCallInputs(call, methodSignature, env,
                                    depth + 1);
                const auto bindings = claimCallTypeBindings(
                    call, sig, methodSignature);
                for (const auto& [target, summary] : *stores) {
                    const Expr* place = nullptr;
                    if (methodSignature.has_value() &&
                        target == 0) {
                        if (const auto* member =
                                dynamic_cast<const MemberExpr*>(
                                    call->callee.get())) {
                            place = member->object.get();
                        }
                    } else {
                        const size_t argIndex =
                            methodSignature.has_value()
                                ? target - 1
                                : target;
                        if (argIndex < call->args.size()) {
                            place = call->args[argIndex].get();
                        }
                    }
                    if (!place) {
                        continue;
                    }
                    std::string rootName;
                    std::string path;
                    const IdentExpr* rootIdent = nullptr;
                    if (!receiverPlace(place, rootName, path,
                                       rootIdent)) {
                        continue;
                    }
                    // A store through a carrier alias
                    // (`store(ref mut v, f)` where `v`
                    // spans `bag.fs`) lands in the
                    // aliased place, not in the alias
                    // binding: union into every alias
                    // place too (integrasi43 audit).
                    std::set<std::pair<std::string,
                                       std::string>>
                        places{{rootName, path}};
                    if (const auto* alias =
                            env.aliases.find(rootName)) {
                        for (const auto& place : *alias) {
                            places.emplace(
                                place.first,
                                place.second + path);
                        }
                    }
                    for (const auto& [placeRoot, placePath] :
                         places) {
                        Summary applied =
                            prefixedClaimSummary(
                                applyClaimSummary(
                                    summary, inputs,
                                    &bindings),
                                placePath);
                        const auto* existing =
                            env.values.find(placeRoot);
                        if (existing) {
                            if (!existing->has_value()) {
                                continue;
                            }
                            unionClaimSummary(applied,
                                              **existing);
                        }
                        env.values[placeRoot] =
                            applied.unknown
                                ? std::optional<Summary>(
                                      std::nullopt)
                                : std::optional<Summary>(
                                      std::move(applied));
                    }
                }
            }
        }
        const MemberExpr* member = nullptr;
        const Expr* stored = containerStoreArg(call, member);
        if (!stored ||
            !isContainerReceiverName(
                typeOfExpr(member->object.get()).name)) {
            return;
        }
        const ResolvedType storedType = typeOfExpr(stored);
        if (!typeMayCarryClaim(storedType)) {
            return;
        }
        std::string rootName;
        std::string path;
        const IdentExpr* rootIdent = nullptr;
        if (!receiverPlace(member->object.get(), rootName,
                           path, rootIdent)) {
            return;
        }
        // A container store through a get_mut/Span
        // carrier (`row.push(f)`, `v.push(f)` over
        // `bag.fs`) lands in the aliased place.
        std::set<std::pair<std::string, std::string>>
            places{{rootName, path}};
        if (const auto* alias =
                env.aliases.find(rootName)) {
            for (const auto& place : *alias) {
                places.emplace(place.first,
                               place.second + path);
            }
        }
        for (const auto& [placeRoot, placePath] : places) {
            Summary summary = prefixedClaimSummary(
                claimSummaryIn(stored, env, depth + 1),
                placePath + "[]");
            const auto* existing =
                env.values.find(placeRoot);
            if (existing) {
                if (!existing->has_value()) {
                    continue; // unknown stays unknown
                }
                unionClaimSummary(summary, **existing);
            }
            env.values[placeRoot] = std::move(summary);
        }
        return;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        claimEnvStoresIn(member->object.get(), env, depth + 1);
    } else if (const auto* index =
                   dynamic_cast<const IndexExpr*>(expr)) {
        claimEnvStoresIn(index->object.get(), env, depth + 1);
        claimEnvStoresIn(index->index.get(), env, depth + 1);
    } else if (const auto* borrow =
                   dynamic_cast<const BorrowExpr*>(expr)) {
        claimEnvStoresIn(borrow->target.get(), env, depth + 1);
    } else if (const auto* binary =
                   dynamic_cast<const BinaryExpr*>(expr)) {
        claimEnvStoresIn(binary->left.get(), env, depth + 1);
        claimEnvStoresIn(binary->right.get(), env, depth + 1);
    } else if (const auto* unary =
                   dynamic_cast<const UnaryExpr*>(expr)) {
        claimEnvStoresIn(unary->operand.get(), env, depth + 1);
    } else if (const auto* shape =
                   dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            claimEnvStoresIn(field.value.get(), env, depth + 1);
        }
    } else if (const auto* tuple =
                   dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            claimEnvStoresIn(element.get(), env, depth + 1);
        }
    } else if (const auto* array =
                   dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            claimEnvStoresIn(element.get(), env, depth + 1);
        }
    } else if (const auto* fstring =
                   dynamic_cast<const FStringExpr*>(expr)) {
        for (const auto& part : fstring->parts) {
            claimEnvStoresIn(part.expr.get(), env, depth + 1);
        }
    } else if (const auto* ifExpr =
                   dynamic_cast<const IfExpr*>(expr)) {
        claimEnvStoresIn(ifExpr->condition.get(), env,
                         depth + 1);
        for (const BlockStmt* branch :
             {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
            ClaimEnv branchEnv = env;
            std::vector<Summary> discarded;
            claimEnvBlock(branch, branchEnv, discarded,
                          depth + 1, false);
            mergeEnvInto(env, branchEnv);
        }
    } else if (const auto* pick =
                   dynamic_cast<const PickExpr*>(expr)) {
        claimEnvStoresIn(pick->value.get(), env, depth + 1);
        for (const PickBranch& branch : pick->branches) {
            ClaimEnv branchEnv = env;
            std::vector<Summary> discarded;
            claimEnvBlock(branch.body.get(), branchEnv,
                          discarded, depth + 1, false);
            mergeEnvInto(env, branchEnv);
        }
    } else if (const auto* closure =
                   dynamic_cast<const ClosureExpr*>(expr)) {
        // A store into an outer container inside the body
        // may run when the closure is called: union it
        // into the enclosing env for names that already
        // exist there (body locals never leak out).
        ClaimEnv bodyEnv = env;
        for (const ClosureParam& param : closure->params) {
            bodyEnv.values[param.name] = std::nullopt;
        }
        if (closure->bodyExpr) {
            claimEnvStoresIn(closure->bodyExpr.get(), bodyEnv,
                             depth + 1);
        } else if (closure->bodyBlock) {
            std::vector<Summary> discarded;
            claimEnvBlock(closure->bodyBlock.get(), bodyEnv,
                          discarded, depth + 1, true);
        }
        // Union back only names the body changed that
        // already exist in the enclosing env: an
        // unchanged body entry is the env entry itself,
        // and unioning it with itself changes nothing.
        const auto unionBack =
            [&](const std::string& name,
                const std::optional<Summary>& bodyValue) {
                const auto* value = env.values.find(name);
                if (!value) {
                    return;
                }
                if (!value->has_value() ||
                    !bodyValue.has_value()) {
                    env.values.set(name, std::nullopt);
                } else {
                    Summary merged = **value;
                    unionClaimSummary(merged, *bodyValue);
                    env.values.set(
                        name,
                        std::optional<Summary>(
                            std::move(merged)));
                }
            };
        for (const size_t slot :
             bodyEnv.values.dirtySlots()) {
            if (const auto* value =
                    bodyEnv.values.findSlot(slot)) {
                unionBack(claimEnvSlotName(slot), *value);
            }
        }
    }
}

void OwnershipChecker::recordClaimContainerStore(
    const CallExpr* call) {
    if (!call) {
        return;
    }
    const MemberExpr* member = nullptr;
    const Expr* stored = containerStoreArg(call, member);
    if (!stored ||
        !isContainerReceiverName(
            typeOfExpr(member->object.get()).name)) {
        return;
    }
    const ResolvedType storedType = typeOfExpr(stored);
    if (!typeContainsFnDeep(storedType) &&
        !storedType.isGeneric) {
        return;
    }
    std::string rootName;
    std::string path;
    const IdentExpr* rootIdent = nullptr;
    if (!receiverPlace(member->object.get(), rootName, path,
                       rootIdent)) {
        return;
    }
    const auto rootIt = varStates.find(rootName);
    const std::string rootKey =
        rootIt != varStates.end()
            ? rootIt->second.backendBindingKey.str()
            : rootIdent->backendBindingKey;
    if (rootKey.empty() && rootName.empty()) {
        return;
    }
    if (member->member == "insert" ||
        member->member == "replace") {
        // The old value handed back claims the pre-store
        // contents; snapshot before the store unions the
        // new element into the receiver summary.
        Summary receiverSummary =
            claimSummaryOf(member->object.get());
        if (member->member == "replace") {
            std::optional<size_t> literalIndex;
            if (!call->args.empty()) {
                if (const auto* literal =
                        dynamic_cast<const IntExpr*>(
                            call->args.front().get());
                    literal && !literal->value.empty() &&
                    std::all_of(literal->value.begin(),
                                literal->value.end(),
                                [](char c) {
                                    return c >= '0' && c <= '9';
                                })) {
                    literalIndex = static_cast<size_t>(
                        std::stoull(literal->value));
                }
            }
            receiverSummary = claimSummaryAtElement(
                receiverSummary, literalIndex);
        }
        claimOldValueSummary[call] = receiverSummary;
    }
    recordClaimSummary(
        rootKey, rootName,
        prefixedClaimSummary(claimSummaryOf(stored),
                             path + "[]"));
}

void OwnershipChecker::recordCallStoreClaimEffects(
    const CallExpr* call) {
    if (!call) {
        return;
    }
    const FunctionSignature* signature =
        resolveCallSignature(call->callee.get());
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    const auto stores = storeClaimSummariesForSignature(sig);
    if (!stores.has_value() || stores->empty()) {
        return;
    }
    ClaimEnv env;
    const std::vector<Summary> inputs =
        claimCallInputs(call, methodSignature, env, 0);
    const auto bindings =
        claimCallTypeBindings(call, sig, methodSignature);
    for (const auto& [target, summary] : *stores) {
        const Expr* place = nullptr;
        if (methodSignature.has_value() && target == 0) {
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get())) {
                place = member->object.get();
            }
        } else {
            const size_t argIndex =
                methodSignature.has_value() ? target - 1 : target;
            if (argIndex < call->args.size()) {
                place = call->args[argIndex].get();
            }
        }
        if (!place) {
            continue;
        }
        std::string rootName;
        std::string path;
        const IdentExpr* rootIdent = nullptr;
        if (!receiverPlace(place, rootName, path, rootIdent)) {
            continue;
        }
        const auto rootIt = varStates.find(rootName);
        const std::string rootKey =
            rootIt != varStates.end()
                ? rootIt->second.backendBindingKey.str()
                : rootIdent->backendBindingKey;
        const Summary applied =
            applyClaimSummary(summary, inputs, &bindings);
        recordClaimSummary(
            rootKey, rootName,
            prefixedClaimSummary(applied, path));
        // A store through a Span/get_mut carrier
        // (`store(ref mut v, f)` where `v` spans
        // `bag.fs`) lands in the ultimate container
        // at the carrier's place: recording only on
        // the carrier binding lost the claim when
        // the container was extracted after the
        // carrier's last use (integrasi43 audit).
        for (const auto& [ultimateKey, ultimateName,
                          ultimatePath] :
             successorUltimatePlaces(rootIdent)) {
            if (ultimateKey == rootKey) {
                continue;
            }
            recordClaimSummary(
                ultimateKey, ultimateName,
                prefixedClaimSummary(
                    applied, ultimatePath + path));
        }
    }
}

Summary OwnershipChecker::claimSummaryOf(const Expr* expr) const {
    ClaimEnv env;
    return claimSummaryIn(expr, env, 0);
}

// Walk a body recording local summaries and collecting
// return summaries. Branch/loop states union into the
// enclosing environment (flow-insensitive): a binding
// that may hold either of two closures carries both
// claim roots, and an unknown side poisons it.
void OwnershipChecker::claimEnvBlock(
    const BlockStmt* block, ClaimEnv& env,
    std::vector<Summary>& returns, size_t depth,
    bool closureReturns, bool tailIsReturn) const {
    if (!block || depth > 512) {
        return;
    }
    const auto recordValue = [&](const std::string& name,
                                 const Expr* value) {
        if (!value) {
            env.values[name] = std::nullopt;
            env.views[name] = std::nullopt;
            return;
        }
        const ResolvedType valueType = typeOfExpr(value);
        if (typeMayCarryClaim(valueType)) {
            Summary summary = claimSummaryIn(value, env, depth + 1);
            const auto* existing = env.values.find(name);
            if (existing && existing->has_value()) {
                unionClaimSummary(summary, **existing);
            }
            env.values[name] = std::move(summary);
        }
        if (valueType.isView() || isBorrowCarrierType(valueType)) {
            env.views[name] = viewClaimsIn(value, env, depth + 1);
        }
        if (valueType.name == "Span" ||
            valueType.viewKind == "ref mut" ||
            isBorrowCarrierType(valueType)) {
            std::set<std::pair<std::string, std::string>>
                places;
            const std::function<void(const Expr*,
                                     const std::string&)>
                collect = [&](const Expr* expr,
                              const std::string& suffix) {
                    if (!expr) {
                        return;
                    }
                    if (const auto* ident =
                            dynamic_cast<const IdentExpr*>(
                                expr)) {
                        const auto* found =
                            env.aliases.find(ident->name);
                        if (found) {
                            for (const auto& place :
                                 *found) {
                                places.emplace(
                                    place.first,
                                    place.second + suffix);
                            }
                        } else {
                            places.emplace(ident->name,
                                           suffix);
                        }
                        return;
                    }
                    if (const auto* borrow =
                            dynamic_cast<const BorrowExpr*>(
                                expr)) {
                        collect(borrow->target.get(), suffix);
                        return;
                    }
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(
                                expr)) {
                        collect(member->object.get(),
                                "." + member->member + suffix);
                        return;
                    }
                    if (const auto* index =
                            dynamic_cast<const IndexExpr*>(
                                expr)) {
                        collect(index->object.get(),
                                "[]" + suffix);
                        return;
                    }
                    if (const auto* call =
                            dynamic_cast<const CallExpr*>(
                                expr)) {
                        if (const auto* member =
                                dynamic_cast<const MemberExpr*>(
                                    call->callee.get())) {
                            // A get_mut/try_get_mut
                            // carrier writes the element
                            // place of its receiver, not
                            // the receiver itself.
                            const bool elementCarrier =
                                member->member ==
                                    "get_mut" ||
                                member->member ==
                                    "try_get_mut" ||
                                member->member == "get" ||
                                member->member == "try_get";
                            collect(member->object.get(),
                                    elementCarrier
                                        ? "[]" + suffix
                                        : suffix);
                            if (elementCarrier) {
                                return;
                            }
                        }
                        for (const auto& arg : call->args) {
                            const ResolvedType argType =
                                typeOfExpr(arg.get());
                            if (argType.viewKind ==
                                    "ref mut" ||
                                argType.name == "Span" ||
                                isContainerReceiverName(
                                    argType.name)) {
                                collect(arg.get(), suffix);
                            }
                        }
                        return;
                    }
                    if (const auto* ifExpr =
                            dynamic_cast<const IfExpr*>(
                                expr)) {
                        collect(branchTail(
                                    ifExpr->thenBlock.get()),
                                suffix);
                        collect(branchTail(
                                    ifExpr->elseBlock.get()),
                                suffix);
                        return;
                    }
                    if (const auto* pick =
                            dynamic_cast<const PickExpr*>(
                                expr)) {
                        for (const PickBranch& branch :
                             pick->branches) {
                            collect(branchTail(
                                        branch.body.get()),
                                    suffix);
                        }
                        return;
                    }
                };
            collect(value, "");
            std::erase_if(places, [&](const auto& place) {
                return place.first == name &&
                       place.second.empty();
            });
            if (!places.empty()) {
                // Union into any entry the binding
                // already holds, exactly as the old
                // insert into the map entry did; an
                // entry is never created empty, so a
                // missing entry and an empty one stay
                // indistinguishable to readers.
                if (const auto* existing =
                        env.aliases.find(name)) {
                    places.insert(existing->begin(),
                                  existing->end());
                }
                env.aliases[name] = std::move(places);
            }
        }
    };
    const auto recordReturn = [&](const Expr* value) {
        if (!value) {
            returns.push_back(Summary{});
            return;
        }
        const ResolvedType resultType = typeOfExpr(value);
        if (typeMayCarryClaim(resultType)) {
            Summary summary =
                claimSummaryIn(value, env, depth + 1);
            returns.push_back(closureReturns
                                  ? shiftedUpClaimSummary(summary)
                                  : summary);
        } else if (resultType.isView() ||
                   isBorrowCarrierType(resultType)) {
            // A function's view return claims ride the
            // signature's return equation, not this
            // summary; a closure returning the view
            // claims at depth 1 of its own summary.
            returns.push_back(closureReturns
                                  ? claimEventSummaryIn(
                                        value, env, depth + 1)
                                  : Summary{});
        } else {
            returns.push_back(Summary{});
        }
    };
    // Places a pick/try payload binding may write
    // through: a `get_mut`/`try_get_mut` scrutinee's
    // payload is the receiver's element place, and a
    // scrutinee binding that already aliases that
    // place (`val got = m.get_mut(ref k)`) hands the
    // alias to its payload. Without this a store
    // through the payload (`slot = claimer`,
    // `row[0] = claimer`) recorded only on the
    // payload binding, which dies with the branch,
    // and extraction through the container beside a
    // live handle panicked (integrasi43 audit).
    const auto payloadPlaces =
        [&](const Expr* scrutinee) {
            std::set<std::pair<std::string, std::string>>
                places;
            if (!scrutinee) {
                return places;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(scrutinee)) {
                if (const auto* alias =
                        env.aliases.find(ident->name)) {
                    places = *alias;
                }
                return places;
            }
            const auto* call =
                dynamic_cast<const CallExpr*>(scrutinee);
            const auto* member =
                call ? dynamic_cast<const MemberExpr*>(
                           call->callee.get())
                     : nullptr;
            if (!member ||
                (member->member != "get_mut" &&
                 member->member != "try_get_mut" &&
                 member->member != "get" &&
                 member->member != "try_get")) {
                return places;
            }
            std::string rootName;
            std::string path;
            const IdentExpr* rootIdent = nullptr;
            if (!receiverPlace(member->object.get(), rootName,
                               path, rootIdent)) {
                return places;
            }
            places.emplace(rootName, path + "[]");
            if (const auto* alias =
                    env.aliases.find(rootName)) {
                for (const auto& place : *alias) {
                    places.emplace(place.first,
                                   place.second + path + "[]");
                }
            }
            return places;
        };
    const auto seedPayloadAliases =
        [&](ClaimEnv& branchEnv, const Expr* scrutinee,
            const std::vector<std::string>& names) {
            const auto places = payloadPlaces(scrutinee);
            if (places.empty()) {
                return;
            }
            for (const std::string& name : names) {
                // Union into the persistent aliases
                // entry (integrasi43 perf): seeding a
                // payload alias only ever adds places,
                // exactly the old map insert.
                std::set<std::pair<std::string,
                                   std::string>>
                    merged = places;
                if (const auto* existing =
                        branchEnv.aliases.find(name)) {
                    merged.insert(existing->begin(),
                                  existing->end());
                }
                branchEnv.aliases[name] =
                    std::move(merged);
            }
        };
    for (size_t i = 0; i < block->statements.size(); ++i) {
        const Stmt* stmt = block->statements[i].get();
        const bool last = i + 1 == block->statements.size();
        if (const auto* binding =
                dynamic_cast<const BindingStmt*>(stmt)) {
            recordValue(binding->name, binding->value.get());
            claimEnvStoresIn(binding->value.get(), env,
                             depth + 1);
        } else if (const auto* assign =
                       dynamic_cast<const AssignStmt*>(stmt)) {
            claimEnvStoresIn(assign->value.get(), env,
                             depth + 1);
            if (const auto* ident = dynamic_cast<const IdentExpr*>(
                    assign->target.get())) {
                recordValue(ident->name, assign->value.get());
                // A write through a carrier payload
                // (`slot = claimer` from `get_mut`)
                // stores into the aliased place, which
                // outlives the payload binding.
                if (assign->value &&
                    typeMayCarryClaim(
                        typeOfExpr(assign->value.get()))) {
                    if (const auto* alias =
                            env.aliases.find(ident->name)) {
                        const Summary valueSummary =
                            claimSummaryIn(
                                assign->value.get(), env,
                                depth + 1);
                        for (const auto& [placeRoot,
                                          placePath] :
                             *alias) {
                            Summary joined =
                                prefixedClaimSummary(
                                    valueSummary, placePath);
                            const auto* existing =
                                env.values.find(placeRoot);
                            if (existing &&
                                !existing->has_value()) {
                                continue;
                            }
                            if (existing) {
                                unionClaimSummary(
                                    joined, **existing);
                            }
                            env.values[placeRoot] =
                                std::move(joined);
                        }
                    }
                }
            } else if (assign->value &&
                       typeMayCarryClaim(
                           typeOfExpr(assign->value.get()))) {
                // A generic-typed stored value may be a
                // claimer at instantiation (`Bag[T].put`
                // storing `f: T`): skipping it lost the
                // claim exactly like a concrete fn store
                // (integrasi42 audit).
                // A field/element store updates the root
                // binding's place summary.
                const Expr* root = assign->target.get();
                std::string path;
                while (root) {
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(root)) {
                        path = "." + member->member + path;
                        root = member->object.get();
                    } else if (const auto* index =
                                   dynamic_cast<const IndexExpr*>(
                                       root)) {
                        path = "[]" + path;
                        root = index->object.get();
                    } else {
                        break;
                    }
                }
                if (const auto* rootIdent =
                        dynamic_cast<const IdentExpr*>(root)) {
                    const Summary valueSummary =
                        claimSummaryIn(assign->value.get(), env,
                                       depth + 1);
                    std::set<std::pair<std::string,
                                       std::string>>
                        targets{{rootIdent->name, path}};
                    const auto* alias =
                        env.aliases.find(rootIdent->name);
                    if (alias) {
                        for (const auto& place : *alias) {
                            targets.emplace(
                                place.first,
                                place.second + path);
                        }
                    }
                    for (const auto& [target, prefix] :
                         targets) {
                        Summary joined =
                            prefixedClaimSummary(
                                valueSummary, prefix);
                        const auto* existing =
                            env.values.find(target);
                        if (existing &&
                            existing->has_value()) {
                            unionClaimSummary(joined,
                                              **existing);
                        }
                        env.values[target] = std::move(joined);
                    }
                }
            }
        } else if (const auto* ret =
                       dynamic_cast<const ReturnStmt*>(stmt)) {
            recordReturn(ret->value.get());
            claimEnvStoresIn(ret->value.get(), env, depth + 1);
        } else if (const auto* exprStmt =
                       dynamic_cast<const ExprStmt*>(stmt)) {
            // A statement `if`/`pick` parses as an
            // expression statement, and an explicit
            // `return` inside one of its branches is a
            // function return: walk the branches into
            // `returns` (their tail values are
            // discarded, so they are not returns).
            // Walking them only for stores discarded
            // those returns, so a maker returning a
            // claiming closure from a branch and a
            // plain closure on the fallthrough lost
            // the claim and panicked at runtime beside
            // a live handle.
            if (const auto* ifExpr = dynamic_cast<const IfExpr*>(
                    exprStmt->expr.get())) {
                claimEnvStoresIn(ifExpr->condition.get(), env,
                                 depth + 1);
                for (const BlockStmt* branch :
                     {ifExpr->thenBlock.get(),
                      ifExpr->elseBlock.get()}) {
                    if (!branch) {
                        continue;
                    }
                    ClaimEnv branchEnv = env;
                    claimEnvBlock(branch, branchEnv, returns,
                                  depth + 1, closureReturns,
                                  false);
                    mergeEnvInto(env, branchEnv);
                }
            } else if (const auto* pick =
                           dynamic_cast<const PickExpr*>(
                               exprStmt->expr.get())) {
                claimEnvStoresIn(pick->value.get(), env,
                                 depth + 1);
                const Summary scrutinee = claimSummaryIn(
                    pick->value.get(), env, depth + 1);
                for (const PickBranch& branch : pick->branches) {
                    ClaimEnv branchEnv = env;
                    for (const std::string& name :
                         branch.bindings) {
                        branchEnv.values[name] =
                            claimSummaryAtPath(scrutinee, "[]");
                    }
                    seedPayloadAliases(branchEnv,
                                       pick->value.get(),
                                       branch.bindings);
                    claimEnvBlock(branch.body.get(), branchEnv,
                                  returns, depth + 1,
                                  closureReturns, false);
                    mergeEnvInto(env, branchEnv);
                }
            } else {
                claimEnvStoresIn(exprStmt->expr.get(), env,
                                 depth + 1);
            }
            if (last && tailIsReturn && exprStmt->expr) {
                recordReturn(exprStmt->expr.get());
            }
        } else if (const auto* nested =
                       dynamic_cast<const BlockStmt*>(stmt)) {
            claimEnvBlock(nested, env, returns, depth + 1,
                          closureReturns, false);
        } else if (const auto* scope =
                       dynamic_cast<const ScopeStmt*>(stmt)) {
            claimEnvBlock(scope->body.get(), env, returns,
                          depth + 1, closureReturns, false);
        } else if (const auto* ifStmt =
                       dynamic_cast<const IfStmt*>(stmt)) {
            claimEnvStoresIn(ifStmt->condition.get(), env,
                             depth + 1);
            ClaimEnv thenEnv = env;
            claimEnvBlock(ifStmt->thenBlock.get(), thenEnv,
                          returns, depth + 1, closureReturns,
                          false);
            mergeEnvInto(env, thenEnv);
            if (ifStmt->elseBlock) {
                ClaimEnv elseEnv = env;
                claimEnvBlock(ifStmt->elseBlock.get(), elseEnv,
                              returns, depth + 1, closureReturns,
                              false);
                mergeEnvInto(env, elseEnv);
            }
        } else if (const auto* pickStmt =
                       dynamic_cast<const PickStmt*>(stmt)) {
            claimEnvStoresIn(pickStmt->value.get(), env,
                             depth + 1);
            const Summary scrutinee = claimSummaryIn(
                pickStmt->value.get(), env, depth + 1);
            for (const PickBranch& branch : pickStmt->branches) {
                ClaimEnv branchEnv = env;
                for (const std::string& name : branch.bindings) {
                    Summary payload = claimSummaryAtPath(scrutinee, "[]");
                    branchEnv.values[name] = std::move(payload);
                }
                seedPayloadAliases(branchEnv,
                                   pickStmt->value.get(),
                                   branch.bindings);
                claimEnvBlock(branch.body.get(), branchEnv,
                              returns, depth + 1, closureReturns,
                              false);
                mergeEnvInto(env, branchEnv);
            }
        } else if (const auto* loop =
                       dynamic_cast<const LoopStmt*>(stmt)) {
            claimEnvStoresIn(loop->condition.get(), env,
                             depth + 1);
            // Two passes: a binding assigned in the body
            // and read on the next iteration unions both.
            // The second pass runs only when the first
            // changed a pre-loop entry (see
            // claimEnvBaselineChanged); otherwise it would
            // recompute the identical summaries, and nested
            // loops multiply that work exponentially.
            const ClaimEnv beforeLoop = env;
            for (int pass = 0; pass < 2; ++pass) {
                ClaimEnv bodyEnv = env;
                claimEnvBlock(loop->body.get(), bodyEnv, returns,
                              depth + 1, closureReturns, false);
                const auto changed =
                    mergeEnvInto(env, bodyEnv, true);
                if (!claimEnvBaselineChanged(
                        beforeLoop, env, changed.first,
                        changed.second)) {
                    break;
                }
            }
        } else if (const auto* scan =
                       dynamic_cast<const ScanStmt*>(stmt)) {
            claimEnvStoresIn(scan->iterable.get(), env,
                             depth + 1);
            ClaimEnv bodyEnv = env;
            Summary item = claimSummaryAtPath(
                claimSummaryIn(scan->iterable.get(), env,
                               depth + 1),
                "[]");
            if (typeOfExpr(scan->iterable.get()).name ==
                "Map") {
                // A Map scan item is the entry tuple: the
                // value claim sits at `.1`, not the root.
                item = prefixedClaimSummary(item, ".1");
            }
            bodyEnv.values[scan->itemName] = std::move(item);
            claimEnvBlock(scan->body.get(), bodyEnv, returns,
                          depth + 1, closureReturns, false);
            mergeEnvInto(env, bodyEnv);
        } else if (const auto* tryStmt =
                       dynamic_cast<const TryStmt*>(stmt)) {
            claimEnvStoresIn(tryStmt->expr.get(), env,
                             depth + 1);
            // The binding is the Ok payload, spelled at
            // the payload path of the Result summary.
            {
                Summary payload = claimSummaryAtPath(
                    claimSummaryIn(tryStmt->expr.get(), env,
                                   depth + 1),
                    "[]");
                const auto* existing =
                    env.values.find(tryStmt->name);
                if (existing && existing->has_value()) {
                    unionClaimSummary(payload,
                                      **existing);
                }
                env.values[tryStmt->name] = std::move(payload);
                seedPayloadAliases(
                    env, tryStmt->expr.get(),
                    std::vector<std::string>{tryStmt->name});
            }
            if (tryStmt->failBlock) {
                ClaimEnv failEnv = env;
                claimEnvBlock(tryStmt->failBlock.get(), failEnv,
                              returns, depth + 1, closureReturns,
                              false);
                mergeEnvInto(env, failEnv);
            }
        } else if (dynamic_cast<const RawStmt*>(stmt)) {
            returns.push_back(unknownClaimSummary());
        }
    }
}

// Least fixpoint over the module's declarations: each
// summary starts proven-empty and only grows (roots and
// dependencies union, unknown poisons), so recursion
// through a maker converges to the claims some base
// return reaches.
void OwnershipChecker::computeFnClaimSummaries(ModuleDecl* module) {
    fnClaimSummaries.clear();
    fnClaimEventSummaries.clear();
    fnStoreClaimSummaries.clear();
    fnDeclsByIdentity.clear();
    fnMayClaim.clear();
    fnClaimRoots.clear();
    fnClaimRootsUnknown.clear();
    if (!module || !semantic) {
        return;
    }
    std::vector<FnDecl*> decls;
    for (auto& decl : module->declarations) {
        if (auto* fn = dynamic_cast<FnDecl*>(decl.get())) {
            decls.push_back(fn);
        } else if (auto* impl =
                       dynamic_cast<ImplementsDecl*>(decl.get())) {
            for (auto& method : impl->methods) {
                decls.push_back(method.get());
            }
        }
    }
    for (FnDecl* fn : decls) {
        const FunctionSignature* signature =
            semantic->lookupFunctionSignature(fn);
        if (signature && !signature->identity.empty()) {
            fnDeclsByIdentity[signature->identity] = fn;
            fnClaimSummaries[signature->identity] = Summary{};
            fnClaimEventSummaries[signature->identity] =
                Summary{};
            fnStoreClaimSummaries[signature->identity] = {};
        }
    }
    // Summaries and concrete claim roots feed each
    // other: a maker returning a scalar claimer names
    // its root only once the claimer's roots are
    // known, and the roots scan reads closure-call
    // summaries. Both only grow, so two rounds of the
    // pair of fixpoints settle the mutual dependency
    // for the shapes a body can spell.
    for (int round = 0; round < 2; ++round) {
    for (int pass = 0; pass < 32; ++pass) {
        bool changed = false;
        for (FnDecl* fn : decls) {
            const FunctionSignature* signature =
                semantic->lookupFunctionSignature(fn);
            if (!signature || signature->identity.empty() ||
                !fn->body) {
                continue;
            }
            ClaimEnv env;
            size_t inputIndex = 0;
            for (const FnParam& param : fn->params) {
                Summary symbolic;
                Summary::ClaimDep seed;
                seed.input = inputIndex;
                seed.identityPlaceholder = true;
                seed.placeholderId = "fn-param:" +
                    signature->identity + ":" + param.name;
                symbolic.paramDeps[""][0].insert(
                    std::move(seed));
                env.values[param.name] = symbolic;
                env.views[param.name] = std::nullopt;
                ++inputIndex;
            }
            std::vector<Summary> returns;
            claimEnvBlock(fn->body.get(), env, returns, 0);
            Summary merged;
            for (const Summary& part : returns) {
                unionClaimSummary(merged, part);
            }
            Summary& stored = fnClaimSummaries[signature->identity];
            changed = unionClaimSummary(stored, merged) ||
                      changed;
            // Claim event summary: every call event in
            // the body, symbolic in the inputs. Nested
            // closure bodies are not walked (their claim
            // happens when they are called, named by
            // their own summary), except an immediately
            // called literal.
            {
                Summary events;
                std::function<void(const BlockStmt*)>
                    collectBlock;
                const std::function<void(const Expr*)>
                    collectExpr = [&](const Expr* expr) {
                    if (!expr || events.unknown) {
                        return;
                    }
                    if (const auto* call =
                            dynamic_cast<const CallExpr*>(
                                expr)) {
                        const Summary event =
                            claimEventSummaryIn(call, env, 1);
                        const auto method =
                            resolveMethodSignature(
                                call->callee.get());
                        if (!event.unknown ||
                            !(method.has_value() &&
                              method->isBuiltin)) {
                            unionClaimSummary(events, event);
                        }
                        if (!dynamic_cast<
                                const ClosureExpr*>(
                                call->callee.get())) {
                            collectExpr(call->callee.get());
                        }
                        for (const auto& arg : call->args) {
                            collectExpr(arg.get());
                        }
                        return;
                    }
                    if (dynamic_cast<const ClosureExpr*>(
                            expr)) {
                        return;
                    }
                    // Implicit invocations (operator
                    // method, f-string Show, Set/Map
                    // literal Hash/Equal) are claim
                    // events of this body exactly as
                    // explicit calls are (integrasi44
                    // audit); subexpressions collect
                    // separately below.
                    unionClaimSummary(
                        events,
                        implicitClaimEventSummaryIn(
                            expr, env, 1));
                    if (const auto* binary =
                            dynamic_cast<const BinaryExpr*>(
                                expr)) {
                        collectExpr(binary->left.get());
                        collectExpr(binary->right.get());
                    } else if (const auto* unary =
                                   dynamic_cast<
                                       const UnaryExpr*>(
                                       expr)) {
                        collectExpr(unary->operand.get());
                    } else if (const auto* member =
                                   dynamic_cast<
                                       const MemberExpr*>(
                                       expr)) {
                        collectExpr(member->object.get());
                    } else if (const auto* index =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       expr)) {
                        collectExpr(index->object.get());
                        collectExpr(index->index.get());
                    } else if (const auto* borrow =
                                   dynamic_cast<
                                       const BorrowExpr*>(
                                       expr)) {
                        collectExpr(borrow->target.get());
                    } else if (const auto* tuple =
                                   dynamic_cast<
                                       const TupleExpr*>(
                                       expr)) {
                        for (const auto& element :
                             tuple->elements) {
                            collectExpr(element.get());
                        }
                    } else if (const auto* array =
                                   dynamic_cast<
                                       const ArrayExpr*>(
                                       expr)) {
                        for (const auto& element :
                             array->elements) {
                            collectExpr(element.get());
                        }
                    } else if (const auto* shape =
                                   dynamic_cast<
                                       const ShapeInitExpr*>(
                                       expr)) {
                        for (const auto& field :
                             shape->fields) {
                            collectExpr(field.value.get());
                        }
                    } else if (const auto* fstring =
                                   dynamic_cast<
                                       const FStringExpr*>(
                                       expr)) {
                        for (const auto& part :
                             fstring->parts) {
                            collectExpr(part.expr.get());
                        }
                    } else if (const auto* ifExpr =
                                   dynamic_cast<
                                       const IfExpr*>(expr)) {
                        collectExpr(ifExpr->condition.get());
                        collectBlock(ifExpr->thenBlock.get());
                        collectBlock(ifExpr->elseBlock.get());
                    } else if (const auto* pick =
                                   dynamic_cast<
                                       const PickExpr*>(expr)) {
                        collectExpr(pick->value.get());
                        for (const PickBranch& branch :
                             pick->branches) {
                            collectBlock(branch.body.get());
                        }
                    }
                };
                collectBlock = [&](const BlockStmt* block) {
                    if (!block || events.unknown) {
                        return;
                    }
                    for (const auto& stmtPtr :
                         block->statements) {
                        const Stmt* stmt = stmtPtr.get();
                        if (const auto* binding =
                                dynamic_cast<
                                    const BindingStmt*>(stmt)) {
                            collectExpr(
                                binding->value.get());
                        } else if (const auto* assign =
                                       dynamic_cast<
                                           const AssignStmt*>(
                                           stmt)) {
                            collectExpr(
                                assign->target.get());
                            collectExpr(
                                assign->value.get());
                        } else if (const auto* ret =
                                       dynamic_cast<
                                           const ReturnStmt*>(
                                           stmt)) {
                            collectExpr(ret->value.get());
                        } else if (const auto* exprStmt =
                                       dynamic_cast<
                                           const ExprStmt*>(
                                           stmt)) {
                            collectExpr(exprStmt->expr.get());
                        } else if (const auto* nested =
                                       dynamic_cast<
                                           const BlockStmt*>(
                                           stmt)) {
                            collectBlock(nested);
                        } else if (const auto* scope =
                                       dynamic_cast<
                                           const ScopeStmt*>(
                                           stmt)) {
                            collectBlock(scope->body.get());
                        } else if (const auto* ifStmt =
                                       dynamic_cast<
                                           const IfStmt*>(stmt)) {
                            collectExpr(
                                ifStmt->condition.get());
                            collectBlock(
                                ifStmt->thenBlock.get());
                            collectBlock(
                                ifStmt->elseBlock.get());
                        } else if (const auto* loop =
                                       dynamic_cast<
                                           const LoopStmt*>(
                                           stmt)) {
                            collectExpr(
                                loop->condition.get());
                            collectBlock(loop->body.get());
                        } else if (const auto* scan =
                                       dynamic_cast<
                                           const ScanStmt*>(
                                           stmt)) {
                            collectExpr(
                                scan->iterable.get());
                            collectBlock(scan->body.get());
                        } else if (const auto* tryStmt =
                                       dynamic_cast<
                                           const TryStmt*>(
                                           stmt)) {
                            collectExpr(
                                tryStmt->expr.get());
                            collectBlock(
                                tryStmt->failBlock.get());
                        } else if (const auto* pick =
                                       dynamic_cast<
                                           const PickStmt*>(
                                           stmt)) {
                            collectExpr(pick->value.get());
                            for (const PickBranch& branch :
                                 pick->branches) {
                                collectBlock(
                                    branch.body.get());
                            }
                        }
                        if (events.unknown) {
                            return;
                        }
                    }
                };
                collectBlock(fn->body.get());
                Summary& eventStored =
                    fnClaimEventSummaries[signature->identity];
                changed =
                    unionClaimSummary(eventStored, events) ||
                    changed;
            }
            // What the body may have stored into each
            // input place: the parameter's final env
            // summary minus its own symbolic identity.
            auto& storeStored =
                fnStoreClaimSummaries[signature->identity];
            size_t paramIndex = 0;
            for (const FnParam& param : fn->params) {
                const auto* found = env.values.find(param.name);
                if (found) {
                    Summary effect;
                    if (!found->has_value()) {
                        effect = unknownClaimSummary();
                    } else {
                        effect = **found;
                        // Dependencies on the target input
                        // itself name what the caller's place
                        // already carries; keeping them made
                        // a recursive forwarder look like it
                        // stored into a parameter it only
                        // passed through.
                        for (auto& [path, byDepth] :
                             effect.paramDeps) {
                            (void)path;
                            for (auto& [depth, deps] :
                                 byDepth) {
                                (void)depth;
                                std::erase_if(
                                    deps,
                                    [&](const auto& dep) {
                                        return dep.input ==
                                            paramIndex;
                                    });
                            }
                        }
                    }
                    std::erase_if(
                        effect.paramDeps,
                        [](const auto& entry) {
                            return std::all_of(
                                entry.second.begin(),
                                entry.second.end(),
                                [](const auto& byDepth) {
                                    return byDepth.second
                                        .empty();
                                });
                        });
                    if (effect.unknown || effect.hasClaims() ||
                        !effect.paramDeps.empty() ||
                        !effect.dispatches.empty()) {
                        Summary& slot = storeStored[paramIndex];
                        changed =
                            unionClaimSummary(slot, effect) ||
                            changed;
                    }
                }
                ++paramIndex;
            }
        }
        if (!changed) {
            break;
        }
    }
    // Which bodies may claim at all: a call whose
    // summary/effects name a claim, a dispatch, a
    // closure call of unknown or claiming provenance,
    // a direct take, or a call to a local body that
    // may claim (a forwarder handing its handle
    // parameter to a claiming callee claims through
    // it, so the set is a fixpoint over the module).
    // A generic instantiation, a call under a live
    // caller claim, or a call handing over a held
    // claim rechecks exactly these bodies.
    for (int pass = 0; pass < 32; ++pass) {
        const size_t beforePass = fnMayClaim.size();
        size_t rootsBeforePass = 0;
        for (const auto& [identity, roots] : fnClaimRoots) {
            (void)identity;
            rootsBeforePass += roots.size();
        }
        const size_t unknownBeforePass =
            fnClaimRootsUnknown.size();
        for (FnDecl* fn : decls) {
            const FunctionSignature* signature =
                semantic->lookupFunctionSignature(fn);
            if (!signature || signature->identity.empty() ||
                !fn->body) {
                continue;
            }
            bool mayClaim = false;
            std::set<std::string> claimRoots;
            bool claimRootsUnknown = false;
            std::function<void(const BlockStmt*)> scanBlock;
            const std::function<void(const Expr*)> scanExpr =
                [&](const Expr* expr) {
                if (!expr) {
                    return;
                }
                {
                    // An implicit invocation may claim
                    // through its implementation
                    // (integrasi44 audit).
                    ClaimEnv implicitEnv;
                    const Summary implicit =
                        resolveClaimDispatches(
                            implicitClaimEventSummaryIn(
                                expr, implicitEnv, 0));
                    if (implicit.unknown ||
                        implicit.hasClaims() ||
                        !implicit.dispatches.empty() ||
                        !implicit.paramDeps.empty()) {
                        mayClaim = true;
                    }
                    if (implicit.unknown) {
                        claimRootsUnknown = true;
                    }
                    const std::set<std::string> roots =
                        rootsAtClaimDepth(implicit, 1);
                    claimRoots.insert(roots.begin(),
                                      roots.end());
                }
                if (const auto* call =
                        dynamic_cast<const CallExpr*>(expr)) {
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(
                                call->callee.get());
                        member && member->member == "take") {
                        if (const auto* ident =
                                dynamic_cast<const IdentExpr*>(
                                    member->object.get());
                            ident &&
                            staticPoolTypes.contains(ident->name)) {
                            mayClaim = true;
                            claimRoots.insert(nominalTypeIdentity(
                                moduleName, ident->name));
                            return;
                        }
                    }
                    const FunctionSignature* callSig =
                        resolveCallSignature(call->callee.get());
                    const auto methodSig =
                        resolveMethodSignature(call->callee.get());
                    const FunctionSignature* sig =
                        methodSig.has_value() ? &methodSig->function
                                              : callSig;
                    if (sig) {
                        if (!sig->viewReturnStaticClaims.empty() ||
                            fnMayClaim.contains(sig->identity) ||
                            (sig->claimEffects.has_value() &&
                             sig->claimEffects->hasEffects())) {
                            mayClaim = true;
                        }
                        claimRoots.insert(
                            sig->viewReturnStaticClaims.begin(),
                            sig->viewReturnStaticClaims.end());
                        if (sig->claimEffects.has_value()) {
                            for (const auto& [root, liveMax] :
                                 sig->claimEffects->rootLiveMax) {
                                (void)liveMax;
                                claimRoots.insert(root);
                            }
                        }
                        if (const auto found = fnClaimRoots.find(
                                sig->identity);
                            found != fnClaimRoots.end()) {
                            claimRoots.insert(found->second.begin(),
                                              found->second.end());
                        }
                        if (fnClaimRootsUnknown.contains(
                                sig->identity)) {
                            claimRootsUnknown = true;
                        }
                        if (const auto summary =
                                claimSummaryForSignature(sig);
                            summary.has_value() &&
                            summary->hasClaims()) {
                            mayClaim = true;
                        }
                        if (!sig->contractIdentity.empty() ||
                            !sig->contractName.empty()) {
                            mayClaim = true;
                            claimRootsUnknown = true;
                        }
                    } else {
                        const Summary callee =
                            claimSummaryOf(call->callee.get());
                        if (callee.unknown || callee.hasClaims() ||
                            !callee.paramDeps.empty()) {
                            mayClaim = true;
                        }
                        if (callee.unknown) {
                            claimRootsUnknown = true;
                        } else {
                            const std::set<std::string> roots =
                                rootsAtClaimDepth(callee, 1);
                            claimRoots.insert(roots.begin(),
                                              roots.end());
                        }
                    }
                    scanExpr(call->callee.get());
                    for (const auto& arg : call->args) {
                        scanExpr(arg.get());
                    }
                    return;
                }
                if (dynamic_cast<const ClosureExpr*>(expr)) {
                    return; // claims when called, via its summary
                }
                if (const auto* binary =
                        dynamic_cast<const BinaryExpr*>(expr)) {
                    scanExpr(binary->left.get());
                    scanExpr(binary->right.get());
                } else if (const auto* unary =
                               dynamic_cast<const UnaryExpr*>(expr)) {
                    scanExpr(unary->operand.get());
                } else if (const auto* member =
                               dynamic_cast<const MemberExpr*>(expr)) {
                    scanExpr(member->object.get());
                } else if (const auto* index =
                               dynamic_cast<const IndexExpr*>(expr)) {
                    scanExpr(index->object.get());
                    scanExpr(index->index.get());
                } else if (const auto* borrow =
                               dynamic_cast<const BorrowExpr*>(expr)) {
                    scanExpr(borrow->target.get());
                } else if (const auto* tuple =
                               dynamic_cast<const TupleExpr*>(expr)) {
                    for (const auto& element : tuple->elements) {
                        scanExpr(element.get());
                    }
                } else if (const auto* array =
                               dynamic_cast<const ArrayExpr*>(expr)) {
                    for (const auto& element : array->elements) {
                        scanExpr(element.get());
                    }
                } else if (const auto* shape =
                               dynamic_cast<const ShapeInitExpr*>(expr)) {
                    for (const auto& field : shape->fields) {
                        scanExpr(field.value.get());
                    }
                } else if (const auto* fstring =
                               dynamic_cast<const FStringExpr*>(expr)) {
                    for (const auto& part : fstring->parts) {
                        scanExpr(part.expr.get());
                    }
                } else if (const auto* ifExpr =
                               dynamic_cast<const IfExpr*>(expr)) {
                    scanExpr(ifExpr->condition.get());
                    scanBlock(ifExpr->thenBlock.get());
                    scanBlock(ifExpr->elseBlock.get());
                } else if (const auto* pick =
                               dynamic_cast<const PickExpr*>(expr)) {
                    scanExpr(pick->value.get());
                    for (const PickBranch& branch : pick->branches) {
                        scanBlock(branch.body.get());
                    }
                }
            };
            scanBlock = [&](const BlockStmt* block) {
                if (!block) {
                    return;
                }
                for (const auto& stmtPtr : block->statements) {
                    const Stmt* stmt = stmtPtr.get();
                    if (const auto* binding =
                            dynamic_cast<const BindingStmt*>(stmt)) {
                        scanExpr(binding->value.get());
                    } else if (const auto* assign =
                                   dynamic_cast<const AssignStmt*>(stmt)) {
                        scanExpr(assign->target.get());
                        scanExpr(assign->value.get());
                    } else if (const auto* ret =
                                   dynamic_cast<const ReturnStmt*>(stmt)) {
                        scanExpr(ret->value.get());
                    } else if (const auto* exprStmt =
                                   dynamic_cast<const ExprStmt*>(stmt)) {
                        scanExpr(exprStmt->expr.get());
                    } else if (const auto* nested =
                                   dynamic_cast<const BlockStmt*>(stmt)) {
                        scanBlock(nested);
                    } else if (const auto* scope =
                                   dynamic_cast<const ScopeStmt*>(stmt)) {
                        scanBlock(scope->body.get());
                    } else if (const auto* ifStmt =
                                   dynamic_cast<const IfStmt*>(stmt)) {
                        scanExpr(ifStmt->condition.get());
                        scanBlock(ifStmt->thenBlock.get());
                        scanBlock(ifStmt->elseBlock.get());
                    } else if (const auto* loop =
                                   dynamic_cast<const LoopStmt*>(stmt)) {
                        scanExpr(loop->condition.get());
                        scanBlock(loop->body.get());
                    } else if (const auto* scan =
                                   dynamic_cast<const ScanStmt*>(stmt)) {
                        scanExpr(scan->iterable.get());
                        scanBlock(scan->body.get());
                    } else if (const auto* tryStmt =
                                   dynamic_cast<const TryStmt*>(stmt)) {
                        scanExpr(tryStmt->expr.get());
                        scanBlock(tryStmt->failBlock.get());
                    } else if (const auto* pick =
                                   dynamic_cast<const PickStmt*>(stmt)) {
                        scanExpr(pick->value.get());
                        for (const PickBranch& branch : pick->branches) {
                            scanBlock(branch.body.get());
                        }
                    }
                }
            };
            scanBlock(fn->body.get());
            if (mayClaim) {
                fnMayClaim.insert(signature->identity);
            }
            if (!claimRoots.empty()) {
                std::set<std::string>& stored =
                    fnClaimRoots[signature->identity];
                stored.insert(claimRoots.begin(), claimRoots.end());
            }
            if (claimRootsUnknown) {
                fnClaimRootsUnknown.insert(signature->identity);
            }
        }
        size_t rootsAfterPass = 0;
        for (const auto& [identity, roots] : fnClaimRoots) {
            (void)identity;
            rootsAfterPass += roots.size();
        }
        if (fnMayClaim.size() == beforePass &&
            rootsAfterPass == rootsBeforePass &&
            fnClaimRootsUnknown.size() == unknownBeforePass) {
            break;
        }
    }
    }
}

// Record a binding/place summary from an adopted value:
// union across paths, unknown poisons and never
// downgrades, exactly as the literal-claim record did.
void OwnershipChecker::recordClaimSummary(
    const std::string& key, const std::string& name,
    const Summary& summary) {
    // An unknown summary still carries its proven
    // claims: store and union them (the unknown flag
    // rides along) instead of erasing the binding's
    // summary, or a known claim root merging with an
    // unknown side vanishes before it can stamp.
    if (!name.empty()) {
        Summary& stored = claimSummaryByName[name];
        unionClaimSummary(stored, summary);
    }
    if (key.empty()) {
        return;
    }
    if (summary.unknown) {
        claimSummaryUnknownKeys.insert(key);
    }
    {
        Summary& stored = claimSummaryByKey[key];
        unionClaimSummary(stored, summary);
    }
    // Decompose place paths so `holder.f` resolves
    // directly from its place key.
    std::set<std::string> paths;
    for (const auto& [path, byDepth] : summary.claims) {
        (void)byDepth;
        if (!path.empty()) {
            paths.insert(path);
        }
    }
    for (const auto& [path, byDepth] : summary.paramDeps) {
        (void)byDepth;
        if (!path.empty()) {
            paths.insert(path);
        }
    }
    for (const auto& [path, byDepth] : summary.callDeps) {
        (void)byDepth;
        if (!path.empty()) {
            paths.insert(path);
        }
    }
    for (const std::string& path : paths) {
        const std::string placeKey = key + "|" + path;
        if (summary.unknown) {
            claimSummaryUnknownKeys.insert(placeKey);
        }
        Summary& stored = claimSummaryByKey[placeKey];
        unionClaimSummary(stored, claimSummaryAtPath(summary, path));
    }
}

// Static roots the value of `expr` already holds
// claimed when handed over. Three proven spellings of
// the same fact are unioned: the candidate may-set's
// static tokens (a take handle, a forwarding call
// whose source is one, a carrier of one), the claim
// event obtaining the value (a `claim()` result, a
// closure call returning the handle, a branch merge),
// and the guard tokens a binding carries (a local
// handle, a container a helper stored one into, a
// parameter this recheck seeded). A claiming closure
// value itself holds nothing yet: its candidate set
// names no static root and its claim event is the
// call, not the value, so it contributes nothing --
// seeding it as held would reject the one legal
// claim through it. Unknown provenance contributes
// nothing either; it is never guessed.
std::set<std::string> OwnershipChecker::heldClaimRootsOf(
    const Expr* expr) const {
    std::set<std::string> roots;
    if (!expr) {
        return roots;
    }
    const std::string prefix = "static:";
    const auto addToken = [&](const BorrowToken& token) {
        if (token.rootBindingIdentity.rfind(prefix, 0) == 0) {
            roots.insert(
                token.rootBindingIdentity.substr(prefix.size()));
        }
    };
    // Only a value that can carry a handle holds a
    // claim: a scalar read off a handle (`claim().len()`)
    // is dead before the callee runs, however the
    // candidate set spells its provenance.
    const ResolvedType type = typeOfExpr(expr);
    // A callable value (a closure, a maker result, a
    // container/field of closures) claims when called,
    // not by being handed over: its static candidate
    // token guards the root for the call result, and
    // counting it as held would reject the one legal
    // claim through it beside a different handle. Its
    // handle-carrying parts still count through the
    // literal recursion below, and a binding whose
    // closure already captured a taken handle counts
    // through its capture guard in the ident branch:
    // that claim is already held, not a future claim.
    const bool callableOnly = typeContainsFnDeep(type);
    const bool mayHold = !callableOnly &&
        (type.isView() || type.isGeneric ||
         type.isUnknown() || isBorrowCarrierType(type) ||
         dynamic_cast<const ShapeInitExpr*>(expr) ||
         dynamic_cast<const TupleExpr*>(expr) ||
         dynamic_cast<const ArrayExpr*>(expr) ||
         (semantic && semantic->lookupShapeForType(type)));
    if (mayHold) {
        if (const auto candidates = borrowCandidateSet(
                const_cast<Expr*>(expr))) {
            for (const BorrowToken& token : *candidates) {
                addToken(token);
            }
        }
        ClaimEnv env;
        const Summary event = claimEventSummaryIn(expr, env, 0);
        if (!event.unknown) {
            const Summary resolved =
                resolveClaimDispatches(event);
            if (!resolved.unknown) {
                for (const std::string& root :
                     rootsAtClaimDepth(resolved, 1)) {
                    roots.insert(root);
                }
            }
        }
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        const auto found = varStates.find(ident->name);
        if (found != varStates.end()) {
            if (mayHold &&
                found->second.lexicalBorrow.has_value()) {
                addToken(*found->second.lexicalBorrow);
            }
            for (const std::string& key :
                 {ident->backendBindingKey,
                  found->second.backendBindingKey.str()}) {
                if (key.empty()) {
                    continue;
                }
                for (const auto& [ownerName, ownerState] :
                     varStates) {
                    (void)ownerName;
                    for (const BorrowToken& active :
                         ownerState.activeBorrows) {
                        if (active.carrierBindingKey != key) {
                            continue;
                        }
                        // A fn-deep binding (a shape or
                        // container of closures, a reader
                        // closure) may already hold a
                        // taken handle through a capture:
                        // its capture guard names the
                        // captured binding, unlike the
                        // candidate token a claiming
                        // closure carries for its future
                        // claim, and unlike a held-claim
                        // seed this recheck planted on a
                        // parameter. Only those two held
                        // spellings count for a callable
                        // value; counting every guard
                        // would seed a claiming closure
                        // as holding its own future claim
                        // and reject its one legal call.
                        if (mayHold ||
                            !active.captureSourceName.empty() ||
                            active.heldClaimGuard) {
                            addToken(active);
                        }
                    }
                }
            }
        }
        return roots;
    }
    // A value built from parts holds what its parts
    // hold: a shape/tuple/array literal carrying a
    // handle in a field/element. A closure literal is
    // not recursed into -- its body's claim is the
    // call's, and its captures are the candidate
    // tokens above.
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            for (const std::string& root :
                 heldClaimRootsOf(field.value.get())) {
                roots.insert(root);
            }
        }
    } else if (const auto* tuple =
                   dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            for (const std::string& root :
                 heldClaimRootsOf(element.get())) {
                roots.insert(root);
            }
        }
    } else if (const auto* array =
                   dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            for (const std::string& root :
                 heldClaimRootsOf(element.get())) {
                roots.insert(root);
            }
        }
    } else if (const auto* borrow =
                   dynamic_cast<const BorrowExpr*>(expr)) {
        for (const std::string& root :
             heldClaimRootsOf(borrow->target.get())) {
            roots.insert(root);
        }
    }
    return roots;
}

// Static roots the caller holds live across this call.
// A root whose only live token guards an argument
// binding at its last use in this very call is not
// held across it: the claim moves into the callee as
// that parameter's held claim, and its liveness
// inside the body (live beside the claim, or dead
// before it) decides -- seeding it live for the whole
// call would reject a sequential body whose handle
// dies before the claim, which compiles and panics
// by the take-once contract in one body.
std::set<std::string> OwnershipChecker::liveClaimRootsForCall(
    const CallExpr* call,
    const std::vector<const Expr*>& inputs) const {
    // Inside a closure literal body the call runs at
    // invocation, not at creation: a handle live in the
    // outer frame now may be dead (or the closure
    // dropped uncalled, `alloc` then `reset`) by then.
    // The closure's claim summary names the root at its
    // invocation depth, and every invocation site --
    // direct, extracted, through a helper parameter, or
    // dispatch -- checks it against the roots live
    // there, so seeding the outer frame's roots here
    // only rejected the legal create/store/drop and
    // call-after-handle forms.
    if (closureBodyDepth > 0) {
        return {};
    }
    std::set<std::string> transferredKeys;
    for (const Expr* input : inputs) {
        const auto* ident =
            dynamic_cast<const IdentExpr*>(input);
        if (!ident || escapingUseNames.contains(ident->name)) {
            continue;
        }
        const auto lastUse = lastUseByName.find(ident->name);
        if (lastUse == lastUseByName.end() ||
            lastUse->second.line != ident->span.line ||
            lastUse->second.column != ident->span.column) {
            continue;
        }
        const auto found = varStates.find(ident->name);
        if (found != varStates.end() &&
            !found->second.backendBindingKey.empty()) {
            transferredKeys.insert(
                found->second.backendBindingKey);
        }
        if (!ident->backendBindingKey.empty()) {
            transferredKeys.insert(ident->backendBindingKey);
        }
    }
    (void)call;
    std::set<std::string> liveRoots;
    const std::string prefix = "static:";
    for (const auto& [name, state] : varStates) {
        (void)name;
        for (const BorrowToken& token : state.activeBorrows) {
            if (token.rootBindingIdentity.rfind(prefix, 0) != 0 ||
                transferredKeys.contains(
                    token.carrierBindingKey)) {
                continue;
            }
            liveRoots.insert(
                token.rootBindingIdentity.substr(prefix.size()));
        }
    }
    return liveRoots;
}

// A callee handed a proven claiming closure through a
// `fn` parameter (or a receiver field) is rechecked with
// that summary seeded on the parameter: two live claims
// through the parameter then conflict at `check` exactly
// as they do in the caller, instead of passing to panic
// at runtime. One claim, and a second claim after the
// first result's last use, stay legal in the recheck
// exactly as in the definition check -- the second still
// panics by the take-once contract, unchanged. Each
// distinct instantiation is rechecked once; the caller's
// checker state is restored whole, and only diagnostics
// survive.
void OwnershipChecker::maybeRecheckClaimInstantiation(
    CallExpr* call, const FunctionSignature* signature,
    const std::optional<MethodSignature>& methodSignature) {
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    if (!sig || sig->identity.empty()) {
        return;
    }
    const auto declIt = fnDeclsByIdentity.find(sig->identity);
    if (declIt == fnDeclsByIdentity.end() || !declIt->second->body) {
        return;
    }
    FnDecl* callee = declIt->second;
    std::vector<const Expr*> inputs;
    if (methodSignature.has_value()) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            inputs.push_back(member->object.get());
        }
    }
    for (const auto& arg : call->args) {
        inputs.push_back(arg.get());
    }
    std::unordered_map<std::string, Summary> seed;
    std::unordered_map<std::string, std::set<std::string>>
        heldSeed;
    std::string key = sig->identity;
    bool anyClaims = false;
    bool anyHeld = false;
    for (size_t i = 0; i < inputs.size() && i < callee->params.size();
         ++i) {
        // A handle argument (`pool.take()`, `claim()`)
        // holds its root claimed for as long as the
        // parameter lives in the body: seed it as the
        // parameter's guard, so claiming through
        // another parameter beside it conflicts. The
        // transient argument borrow itself is already
        // released by the time this runs, which is why
        // the caller-held live roots below never saw it.
        const std::set<std::string> held =
            heldClaimRootsOf(inputs[i]);
        if (!held.empty()) {
            anyHeld = true;
            heldSeed[callee->params[i].name] = held;
            key += "|held:" + callee->params[i].name;
            for (const std::string& root : held) {
                key += ":" + root;
            }
        }
        if (!typeContainsFnDeep(typeOfExpr(inputs[i]))) {
            continue;
        }
        const Summary summary =
            resolveClaimDispatches(claimSummaryOf(inputs[i]));
        if (summary.unknown || !summary.hasClaims()) {
            continue;
        }
        anyClaims = true;
        seed[callee->params[i].name] = summary;
        key += "|" + callee->params[i].name;
        for (const auto& [path, byDepth] :
             summary.callDeps) {
            for (const auto& [depth, deps] : byDepth) {
                for (const auto& dep : deps) {
                    key += "|#" + path + ":" +
                        std::to_string(depth) + ":" +
                        dep.path + ":" +
                        std::to_string(dep.input) + "+" +
                        std::to_string(dep.delta) + ":" +
                        dep.placeholderId + ":" +
                        std::to_string(dep.args.size());
                }
            }
        }
        for (const auto& [path, byDepth] :
             summary.paramDeps) {
            for (const auto& [depth, deps] : byDepth) {
                for (const auto& dep : deps) {
                    key += "|@" + path + ":" +
                        std::to_string(depth) + ":" +
                        dep.path + ":" +
                        std::to_string(dep.input) + "+" +
                        std::to_string(dep.delta) + ":" +
                        dep.placeholderId + ":" +
                        std::to_string(dep.args.size());
                }
            }
        }
        for (const auto& [path, byDepth] : summary.claims) {
            for (const auto& [depth, roots] : byDepth) {
                for (const std::string& root : roots) {
                    key += "|" + path + ":" +
                        std::to_string(depth) + ":" + root;
                }
            }
        }
    }
    // A generic instantiation of a body that may claim
    // through a bound dispatch, and any call of a body
    // that may claim while the caller holds a claim
    // live, recheck with those facts seeded: the
    // definition check alone cannot see either.
    const auto bindings =
        claimCallTypeBindings(call, sig, methodSignature);
    bool concreteBindings = !sig->typeParams.empty();
    for (const std::string& param : sig->typeParams) {
        const auto found = bindings.find(param);
        if (found == bindings.end() || found->second.isGeneric ||
            found->second.isUnknown()) {
            concreteBindings = false;
        } else {
            key += "|T:" + param + "=" +
                found->second.describeQualified();
        }
    }
    std::set<std::string> liveRoots =
        liveClaimRootsForCall(call, inputs);
    // A root an argument already holds claimed is
    // guarded by that parameter's seed token, whose
    // liveness inside the body decides: seeding it
    // live for the whole call as well would conflict
    // with the body's own uses of the handle, and
    // would reject a sequential claim after the
    // handle's last use even though the claim result
    // dies before the caller reads its handle again.
    // A claim result escaping to the caller still
    // conflicts with the caller's handle at the
    // binding that receives it.
    for (const auto& [name, held] : heldSeed) {
        (void)name;
        for (const std::string& root : held) {
            liveRoots.erase(root);
        }
    }
    for (const std::string& root : liveRoots) {
        key += "|live:" + root;
    }
    const bool mayClaim = fnMayClaim.contains(sig->identity);
    const bool worthRecheck = anyClaims ||
        (mayClaim && concreteBindings) ||
        (mayClaim && !liveRoots.empty()) ||
        (mayClaim && anyHeld);
    if (!worthRecheck || claimRecheckVisited.contains(key) ||
        claimRecheckVisited.size() >= 256) {
        return;
    }
    claimRecheckVisited.insert(key);

    const auto savedVarStates = varStates;
    const bool savedReachable = pathReachable;
    const auto savedScopes = scopeStack;
    const auto savedResult = ownershipResult;
    const auto savedProvenance = borrowProvenance;
    const auto savedTransient = transientCarrierTokens;
    const auto savedLastUse = lastUseByName;
    const auto savedMentioned = closureMentionedNames;
    const auto savedEscaping = escapingUseNames;
    const auto savedLoopCondition = loopConditionUseNames;
    const auto savedEvents = carrierEventsByName;
    const auto savedNameInfo = carrierNameInfo;
    const auto savedExits = carrierExits;
    const auto savedContexts = carrierContexts;
    const auto savedAltGroups = carrierAltGroups;
    const auto savedStmtSequence = stmtSequence;
    const auto savedStmtContext = stmtContext;
    const auto savedFlowSegmentCache = flowSegmentCache;
    const auto savedFlowChainFailsClosed =
        flowChainFailsClosed;
    const auto savedFlowSharedSegmentCache =
        flowSharedSegmentCache;
    const auto savedReleasedGuards = releasedLexicalGuards;
    const auto savedPending = pendingClosureCaptureFrames;
    const auto savedEnded = endedCaptureSourceIds;
    const auto savedOrphaned = orphanedCaptureTokens;
    const auto savedByName = claimSummaryByName;
    const auto savedByKey = claimSummaryByKey;
    const auto savedUnknownKeys = claimSummaryUnknownKeys;
    const auto savedReturnClaims = closureReturnClaimsByKey;
    const auto savedReturnUnknown = closureReturnClaimUnknownKeys;
    const auto savedEnvKnowledge = closureEnvKnowledgeByKey;
    const auto savedLoopEdges = loopEdgeStack;
    const size_t savedLoopDepth = loopDepth;
    const size_t savedClosureBodyDepth = closureBodyDepth;
    const size_t savedDeadDepth = deadBranchDepth;
    const auto savedTypeBindings = claimTypeBindings;

    pendingParamClaimSeed = seed;
    pendingParamHeldClaimSeed = heldSeed;
    pendingTypeBindingSeed = bindings;
    pendingLiveClaimRoots = liveRoots;
    checkFnDecl(callee);

    varStates = savedVarStates;
    pathReachable = savedReachable;
    scopeStack = savedScopes;
    ownershipResult = savedResult;
    borrowProvenance = savedProvenance;
    transientCarrierTokens = savedTransient;
    lastUseByName = savedLastUse;
    closureMentionedNames = savedMentioned;
    escapingUseNames = savedEscaping;
    loopConditionUseNames = savedLoopCondition;
    carrierEventsByName = savedEvents;
    carrierNameInfo = savedNameInfo;
    carrierExits = savedExits;
    carrierContexts = savedContexts;
    carrierAltGroups = savedAltGroups;
    stmtSequence = savedStmtSequence;
    stmtContext = savedStmtContext;
    flowSegmentCache = savedFlowSegmentCache;
    flowChainFailsClosed = savedFlowChainFailsClosed;
    flowSharedSegmentCache =
        savedFlowSharedSegmentCache;
    releasedLexicalGuards = savedReleasedGuards;
    pendingClosureCaptureFrames = savedPending;
    endedCaptureSourceIds = savedEnded;
    orphanedCaptureTokens = savedOrphaned;
    claimSummaryByName = savedByName;
    claimSummaryByKey = savedByKey;
    claimSummaryUnknownKeys = savedUnknownKeys;
    closureReturnClaimsByKey = savedReturnClaims;
    closureReturnClaimUnknownKeys = savedReturnUnknown;
    closureEnvKnowledgeByKey = savedEnvKnowledge;
    loopEdgeStack = savedLoopEdges;
    loopDepth = savedLoopDepth;
    closureBodyDepth = savedClosureBodyDepth;
    deadBranchDepth = savedDeadDepth;
    claimTypeBindings = savedTypeBindings;
}

// Calling a closure value whose summary names a
// depth-1 claim root while another binding still
// holds that root claimed: the claim happens at this
// call whatever the closure returns, so a
// scalar-returning claimer beside a live handle
// conflicts exactly as a second direct take does.
// Roots the callee value itself already holds (a
// reader closure returning a view of its captured
// handle) are not a new claim. A sequential claim
// after the handle's last use sees no live root and
// stays legal to compile, panicking by the take-once
// contract exactly as a sequential named claim does.
void OwnershipChecker::checkClosureClaimCall(CallExpr* call) {
    if (!call) {
        return;
    }
    // A bound dispatch has no local declaration under
    // the contract identity to recheck, and its scalar
    // claim event is not stamped as a view token: the
    // resolved event is checked against live roots
    // here, exactly as a closure call is. Local named
    // callees are rechecked and imported callees are
    // decided by their effect summary, so neither is
    // reported twice.
    const FunctionSignature* signature =
        resolveCallSignature(call->callee.get());
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    if (sig) {
        const bool boundDispatch =
            (!sig->contractName.empty() ||
             !sig->contractIdentity.empty()) &&
            !fnDeclsByIdentity.contains(sig->identity);
        if (!boundDispatch) {
            return;
        }
    }
    ClaimEnv env;
    const Summary event =
        resolveClaimDispatches(claimEventSummaryIn(call, env, 0));
    // An unknown claim event that is not symbolic (no
    // parameter dependency or dispatch term for an
    // instantiation recheck to resolve) cannot prove
    // this call does not claim a static Pool: past the
    // summary recursion guard a 70-deep nested claiming
    // closure's summary is unknown, and treating
    // unknown as proven-empty let its full invocation
    // beside a live handle pass check and panic
    // `already taken` at runtime. Unknown is therefore
    // conservative beside a live claim -- every live
    // root conflicts -- and stays legal with no live
    // handle, exactly as a proven claim does. Symbolic
    // unknowns keep their known roots only; the
    // instantiation recheck decides the rest.
    const bool symbolicUnknown = event.unknown &&
        (!event.paramDeps.empty() ||
         !event.callDeps.empty() ||
         !event.dispatches.empty());
    const bool conservativeUnknown =
        event.unknown && !symbolicUnknown;
    std::set<std::string> claimRoots =
        rootsAtClaimDepth(event, 1);
    if (claimRoots.empty() && !conservativeUnknown) {
        return;
    }
    std::vector<const Expr*> inputs;
    inputs.push_back(call->callee.get());
    for (const auto& arg : call->args) {
        inputs.push_back(arg.get());
    }
    std::set<std::string> liveRoots =
        liveClaimRootsForCall(call, inputs);
    for (const std::string& root :
         heldClaimRootsOf(call->callee.get())) {
        liveRoots.erase(root);
    }
    if (conservativeUnknown) {
        claimRoots.insert(liveRoots.begin(),
                          liveRoots.end());
    }
    for (const std::string& root : claimRoots) {
        if (!liveRoots.contains(root)) {
            continue;
        }
        BorrowToken token;
        token.rootName = root;
        token.viewKind = "ref mut";
        token.rootBindingIdentity = "static:" + root;
        reportError(call, borrowConflictMessage(token, token));
    }
}

// An imported callee's claim effects: its body cannot
// be rechecked here, so the export summary's maximum
// simultaneously live claims and simultaneity pairs
// decide. Two live claims of one root inside the
// callee, one claim while the caller holds that root
// live, or a claim through a plain `fn` parameter
// beside a handle argument claiming the same root is
// the same CAT0202 a second live claim in this module
// reports. A sequential body records no pair, so the
// same arguments stay legal to compile there.
void OwnershipChecker::checkClaimEffects(
    CallExpr* call, const FunctionSignature* signature,
    const std::optional<MethodSignature>& methodSignature) {
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    if (!sig || !sig->claimEffects.has_value() ||
        sig->claimEffects->unknown ||
        fnDeclsByIdentity.contains(sig->identity)) {
        return;
    }
    const ClaimEffectSummary& effects = *sig->claimEffects;
    if (!effects.hasEffects()) {
        return;
    }
    ClaimEnv env;
    const std::vector<Summary> inputs =
        claimCallInputs(call, methodSignature, env, 0);
    std::vector<const Expr*> inputExprs;
    if (methodSignature.has_value()) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            inputExprs.push_back(member->object.get());
        }
    }
    for (const auto& arg : call->args) {
        inputExprs.push_back(arg.get());
    }
    const auto bindings =
        claimCallTypeBindings(call, sig, methodSignature);
    // The concrete roots one effect key names at this
    // call: a root key itself, an input claim at its
    // depth (depth 0 is the claim the argument value
    // already holds), or a resolved bound dispatch.
    const auto rootsOfKey =
        [&](const ClaimEffectSummary::Key& key) {
            std::set<std::string> roots;
            if (key.kind ==
                ClaimEffectSummary::Key::Kind::Root) {
                roots.insert(key.root);
                return roots;
            }
            if (key.kind ==
                ClaimEffectSummary::Key::Kind::Param) {
                const auto& [path, input, delta] = key.dep;
                if (input >= inputs.size()) {
                    return roots;
                }
                if (delta == 0) {
                    if (input < inputExprs.size()) {
                        roots = heldClaimRootsOf(
                            inputExprs[input]);
                    }
                    return roots;
                }
                if (delta < 0) {
                    return roots;
                }
                const Summary actual =
                    resolveClaimDispatches(inputs[input]);
                const Summary place =
                    claimSummaryAtPath(actual, path);
                std::set<std::string> roots =
                    rootsAtClaimDepth(
                        place, static_cast<size_t>(delta));
                if (key.argsRecorded) {
                    if (const auto pathIt =
                            place.callDeps.find("");
                        pathIt != place.callDeps.end()) {
                        std::set<Summary::ClaimDep> deps;
                        for (const size_t depDepth :
                             {size_t{0},
                              static_cast<size_t>(delta)}) {
                            if (const auto found =
                                    pathIt->second.find(
                                        depDepth);
                                found !=
                                pathIt->second.end()) {
                                deps.insert(
                                    found->second.begin(),
                                    found->second.end());
                            }
                        }
                        if (!deps.empty()) {
                            std::vector<Summary>
                                invocationArgs;
                            for (const Summary& arg :
                                 key.args) {
                                invocationArgs.push_back(
                                    applyClaimSummary(
                                        arg, inputs,
                                        &bindings));
                            }
                            const Summary composed =
                                resolveClaimDispatches(
                                    applyClaimCallDeps(
                                        deps,
                                        invocationArgs));
                            const std::set<std::string>
                                composedRoots =
                                    rootsAtClaimDepth(
                                        composed, 1);
                            roots.insert(
                                composedRoots.begin(),
                                composedRoots.end());
                        }
                    }
                }
                return roots;
            }
            const auto& effect = key.dispatch;
            Summary summary;
            auto term = effect.term;
            for (Summary& input : term.inputs) {
                input =
                    applyClaimSummary(input, inputs, &bindings);
            }
            term.receiverType =
                substituteType(term.receiverType, bindings);
            for (ResolvedType& arg : term.contractArgs) {
                arg = substituteType(arg, bindings);
            }
            summary.dispatches.push_back(std::move(term));
            const Summary resolved =
                resolveClaimDispatches(summary);
            const Summary place = claimSummaryAtPath(
                resolved, effect.term.path);
            return rootsAtClaimDepth(place, effect.depth);
        };
    std::map<std::string, size_t> liveMax = effects.rootLiveMax;
    const auto addRoot = [&](const std::string& root,
                             size_t count) {
        size_t& stored = liveMax[root];
        stored = std::max(stored, count);
    };
    for (const auto& [dep, count] : effects.paramLiveMax) {
        const auto argsIt = effects.paramArgs.find(dep);
        if (argsIt == effects.paramArgs.end() ||
            argsIt->second.empty()) {
            ClaimEffectSummary::Key key;
            key.kind = ClaimEffectSummary::Key::Kind::Param;
            key.dep = dep;
            for (const std::string& root : rootsOfKey(key)) {
                addRoot(root, count);
            }
        } else {
            for (const auto& argList : argsIt->second) {
                ClaimEffectSummary::Key key;
                key.kind =
                    ClaimEffectSummary::Key::Kind::Param;
                key.dep = dep;
                key.args = argList;
                key.argsRecorded = true;
                for (const std::string& root :
                     rootsOfKey(key)) {
                    addRoot(root, count);
                }
            }
        }
    }
    for (const auto& effect : effects.dispatches) {
        ClaimEffectSummary::Key key;
        key.kind = ClaimEffectSummary::Key::Kind::Dispatch;
        key.dispatch = effect;
        for (const std::string& root : rootsOfKey(key)) {
            addRoot(root, effect.liveMax);
        }
    }
    std::set<std::string> liveRoots =
        liveClaimRootsForCall(call, inputExprs);
    // As in the local recheck, a root an argument
    // already holds claimed is decided by the body's
    // simultaneity pair, not by seeding it live for
    // the whole call: a sequential body records no
    // pair and compiles, an escaping claim result
    // still conflicts at its receiving binding.
    for (const Expr* input : inputExprs) {
        for (const std::string& root :
             heldClaimRootsOf(input)) {
            liveRoots.erase(root);
        }
    }
    std::set<std::string> reported;
    const auto reportRoot = [&](const std::string& root) {
        if (!reported.insert(root).second) {
            return;
        }
        BorrowToken token;
        token.rootName = root;
        token.viewKind = "ref mut";
        token.rootBindingIdentity = "static:" + root;
        reportError(call, borrowConflictMessage(token, token));
    };
    for (const auto& [root, count] : liveMax) {
        if (count >= 2 ||
            (count >= 1 && liveRoots.contains(root))) {
            reportRoot(root);
        }
    }
    for (const auto& [left, right] : effects.livePairs) {
        const std::set<std::string> leftRoots = rootsOfKey(left);
        if (leftRoots.empty()) {
            continue;
        }
        for (const std::string& root : rootsOfKey(right)) {
            if (leftRoots.contains(root)) {
                reportRoot(root);
            }
        }
    }
}

} // namespace claw::frontend
