#pragma once

// Lingkungan dan helper internal claim checker, dipakai
// bersama file ownership_claim_*.cpp (pecahan
// ownership_claims.cpp).
#include "claw_ownership/ownership_internal.h"

#include "claw_ir/mir/analysis/persistent_state_map.h"

#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>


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


struct BlockStmt;
struct CallExpr;
struct IdentExpr;
struct MemberExpr;

namespace ownership_detail {

// Claim-environment merge/baseline and summary algebra
// (definitions in ownership_claims.cpp).
bool claimEnvBaselineChanged(
    const ClaimEnv& before, const ClaimEnv& after,
    const std::vector<size_t>& changedValues,
    const std::vector<size_t>& changedViews);
std::pair<std::vector<size_t>, std::vector<size_t>>
mergeEnvInto(ClaimEnv& target, const ClaimEnv& source,
             bool needChanged = false);
const Expr* claimBranchTail(const BlockStmt* block);
ResolvedType stripClaimView(ResolvedType type);
bool matchClaimPattern(
    const ResolvedType& pattern, const ResolvedType& actual,
    std::unordered_map<std::string, ResolvedType>& bindings);
Summary filterClaimDepth(const Summary& source, size_t depth);
Summary composeDispatchCallEvent(
    const Summary& applied, size_t depth,
    const std::vector<Summary>& callArgs);
std::set<std::string> rootsAtClaimDepth(const Summary& summary,
                                        size_t depth);
std::optional<Summary> dispatchSummaryForCall(
    const CallExpr* call, const FunctionSignature* sig,
    const std::optional<MethodSignature>& methodSignature,
    const std::vector<Summary>& inputs,
    const ResolvedType& receiverType);

// Container-store place helpers (ownership_claim_summary.cpp),
// read by the claim-environment store walk.
const Expr* containerStoreArg(const CallExpr* call,
                              const MemberExpr*& memberOut);
bool isContainerReceiverName(const std::string& name);
bool receiverPlace(const Expr* expr, std::string& rootName,
                   std::string& path, const IdentExpr*& rootIdent);

} // namespace ownership_detail

} // namespace claw::frontend
