#pragma once

// Internal state and helpers for the MIR borrow check,
// shared by mir_borrow_check.cpp (provenance collection),
// mir_borrow_liveness.cpp (backward may-liveness),
// mir_borrow_flow.cpp (forward provenance transfer),
// mir_borrow_flow_join.cpp (slot liveness and joins), and
// mir_borrow_conflicts.cpp (conflict scan), split out of
// mir_borrow_check.cpp in the i49 modular lane. The state
// fields are the original locals of checkMirBorrows, in
// declaration order; phase methods run in the original
// order over the same state.
#include "claw_ir/mir/analysis/borrow_check/mir_borrow_check.h"
#include "claw_ir/mir/analysis/persistent_state_map.h"
#include "claw_ir/mir/analysis/rpo_worklist.h"

#include <array>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace claw::frontend::mir_analysis {

namespace borrow_check_detail {


// One root owner a borrow may point into, at a field/index path
// from that root (empty path = the whole root). A borrow can
// have several roots: a borrow-capture closure holds every
// capture, and a branch-merged carrier may borrow either
// branch's owner. Conflict checking is a may-analysis over the
// root set, mirroring the AST token set for the same shapes.
struct Root {
    std::string key;
    std::string name;
    std::string path;
    // The place itself owns the storage a view may point
    // into (a closure environment slot): dropping, moving,
    // mutating, or redefining that place destroys the view
    // even when the place is itself a borrow carrier, whose
    // drop ordinarily destroys no root storage.
    bool placeRoot = false;
};

// Whether a value may hold an owned closure environment a
// returned view could point into. ProvenNoEnv is a closure
// literal with borrow/static/plain/carrier captures only;
// EnvOwned is a move capture of owned storage (or a builtin
// element move-out); anything else (parameter, field,
// container element, call result) is Unknown and a closure
// call through it roots at the receiver place.
enum class EnvKind {
    Unknown,
    ProvenNoEnv,
    EnvOwned,
};

EnvKind combineEnvKind(EnvKind left, EnvKind right);

struct ParentLink {
    std::string key;
    // Path segment from the parent borrow to this borrow.
    std::string path;
};

struct Provenance {
    std::vector<Root> roots;
    std::vector<ParentLink> parents;
    bool mut = false;
    std::string name;
    // Some source could not be followed (a call returning a
    // borrow without a source stamp): counted untracked, while
    // the roots that are known still conflict-check. A borrow
    // of an anonymous temporary is not unresolved: it roots at
    // the temporary slot itself (see anonRootKey), so scan
    // items over a literal/temporary iterable and pick/try
    // payloads over a temporary scrutinee are tracked, while
    // storing such a borrow past its construct stays a
    // definite temporary-borrow-escape.
    bool unresolved = false;
};

struct Source {
    std::string key;
    std::string name;
    MirPlaceKind kind = MirPlaceKind::Unknown;
    std::string path;
    bool placeRoot = false;
    // Anonymous owned-environment source not yet transferred
    // to an adopting Fn carrier place.
    bool envOwned = false;
};

struct Creation {
    std::vector<Source> sources;
    bool mut = false;
    std::string name;
    EnvKind envKind = EnvKind::Unknown;
};

// Flow-sensitive provenance of one borrow binding (or temp
// slot) at one program point: the may-set of roots the value
// currently held may borrow, the borrow bindings it was
// derived from (transitively, for the reborrow exemption),
// and whether the held borrow is exclusive. A payload-less
// rebind (`c = None`, `r = Fail(...)`, `s = "static"`) is a
// known value borrowing no owner, represented by the static
// root; an unknown rebind keeps the previous roots and marks
// the state unresolved, so precision never drops a root a
// path may still hold. Joins union, loops iterate to a
// fixpoint over the CFG (see the dataflow below).
struct ProvState {
    std::vector<Root> roots;
    std::vector<std::string> parents;
    bool mut = false;
    bool unresolved = false;
    bool present = false;
    std::string name;
    EnvKind envKind = EnvKind::Unknown;
};

// One slot per tracked key (the key universe is fixed
// per function; see provKeyIndex in the analysis), with
// shared immutable values in a persistent trie: a
// transfer or join path-copies O(depth) nodes and
// shares every unchanged subtree with its predecessor,
// where a slot vector copy was O(slots) refcount bumps
// plus a present-list rebuild per changed instruction
// -- blocks and slots both grow with nesting depth, so
// carrier-per-level nesting stayed quadratic in this
// gate. A join that actually grows an entry replaces it
// with a fresh merged value.
using ProvStateMap =
    PersistentStateMap<std::shared_ptr<const ProvState>>;

std::string tempStateKey(const std::string& temp);

void addParent(ProvState& state, const std::string& key);

// Union `source` into `target` (join of two paths, or several
// provenance sources for one aggregate/temp). Returns whether
// anything grew, for the dataflow fixpoint.
bool unionProvState(ProvState& target, const ProvState& source);

bool provStateEqual(const ProvState& a, const ProvState& b);

// Whether unioning `source` into `current` would leave
// `current` unchanged (the unionSlot identity case),
// checked without copying either state: every root and
// parent of the source is already present, its
// mut/unresolved bits are already set, and the env-kind
// combination is the current kind. Name and root
// placeRoot are ignored, exactly as provStateEqual
// ignores them in the unionSlot comparison.
bool provStateSubset(const ProvState& source,
                     const ProvState& current);


// One place a borrow value is stored where it can outlive the
// statement that created it: a fresh binding, a rebind/store
// into a binding or aggregate declared earlier, or a return.
// A source with an empty key is an anonymous temporary (a
// method receiver or projection with no named root): storing
// its borrow in any of these places is an escape, because the
// temporary owner is destroyed at the end of the statement.
// A fresh binding copying a scoped carrier (pick/try payload
// over a temporary scrutinee) stays inside the construct that
// keeps the temporary alive, so only a rebind/store/return of
// a carrier whose own provenance is unresolved escapes.
enum class EscapeKind {
    Binding,
    RedefineOrStore,
    Return,
};

struct EscapeCheck {
    std::string key;
    std::string name;
    IrSpan span;
    size_t block = 0;
    std::vector<Source> sources;
    EscapeKind kind = EscapeKind::Binding;
};

std::string joinPath(const std::string& parent, const std::string& child);

// Two paths into one root overlap when one is a prefix of the
// other (segment-wise, "*" matches any segment): borrowing
// holder.values conflicts with mutating holder or holder.values,
// never with mutating holder.other.
bool pathsOverlap(const std::string& a, const std::string& b);

using EventList = std::vector<MirOperandEvent>;

std::string display(const std::string& name);

bool isIdentifier(const std::string& name);

// Scan over Array[T, N] with N > 0, or over a provably
// non-empty range/vec/string literal (stamped at lowering), always enters
// the body at least once (the AST must-enter rule); the CFG
// header exit edge is only taken after an iteration has run.
bool scanMustEnter(const MirScanInst& scan);

bool isStaticLiteral(const std::string& text);

inline const char* staticRootKey = "$static";

// Anonymous temporary owner identity: a borrow whose source is
// a temp slot (`%tN`) with no named root -- a scan item over
// `make()`/a vec literal, a pick payload over
// `make().view().get(..)`, a projection `make().values` --
// roots at that slot. The slot is unique within the function,
// so conflicts against other borrows of the same temporary
// (and a drop/move/mutation of the slot while the borrow is
// live) check exactly like a named root, and the binding is
// tracked instead of counted untracked. It is not a named
// owner a program can keep alive: the escape check still
// rejects storing the borrow past the statement/construct
// that owns the temporary.
bool isTempSlot(const std::string& name);

std::string anonRootKey(const std::string& temp);

bool isAnonRootKey(const std::string& key);

void addSource(Creation& creation, Source source);

void addRoot(Provenance& prov, Root root);

using LiveSet = std::vector<uint64_t>;
using SlotSet = std::vector<uint64_t>;

struct MustEnterScan {
    size_t body = 0;
    size_t exit = 0;
    std::vector<char> region;
};

struct TransferAction {
    std::string target;
    ProvState snap;
    bool unionInto = false;
    bool erase = false;
    bool keepSelf = false;
    std::string keepSelfName;
};

struct BlockTransfer {
    ProvStateMap out;
    std::vector<ProvStateMap> afterInst;
};

struct TransferCache {
    ProvStateMap in;
    ProvStateMap out;
    std::vector<std::pair<
        size_t, std::shared_ptr<const ProvState>>>
        delta;
    bool valid = false;
};

struct PruneCache {
    ProvStateMap unpruned;
    ProvStateMap pruned;
    bool valid = false;
};

struct JoinCache {
    std::vector<ProvStateMap> candidates;
    ProvStateMap joined;
    size_t largestIdx = 0;
    bool valid = false;
};

struct BorrowCheckState {
    const std::string& moduleName;
    const MirFunction& fn;
    const MirCfg& cfg;
    const MirSignatures& signatures;
    MirBorrowCheckResult result;
    std::vector<std::vector<EventList>> blockEvents;
    std::unordered_map<std::string, Creation> byKey;
    std::unordered_map<std::string, Creation> byTemp;
    std::unordered_map<std::string, std::string> bindingNames;
    std::unordered_set<std::string> borrowBindingKeys;
    std::unordered_set<std::string> definedInFunction;
    std::vector<EscapeCheck> escapeChecks;
    std::unordered_map<std::string, Provenance> provenance;
    std::unordered_map<std::string, size_t> provKeyIndex;
    std::vector<std::string> borrowKeys;
    std::unordered_map<std::string, size_t> borrowIndex;
    size_t liveWords = 0;
    std::vector<LiveSet> ancestorSets;
    size_t count = 0;
    std::vector<LiveSet> blockGen;
    std::vector<LiveSet> blockKill;
    std::unordered_map<std::string, size_t> blockByLabel;
    std::vector<std::optional<MustEnterScan>> mustEnterScans;
    std::vector<LiveSet> liveIn;
    std::vector<LiveSet> liveOut;
    std::vector<LiveSet> liveInFirstArrival;
    std::vector<size_t> rpoPosition;
    std::vector<std::vector<size_t>> firstArrivalDependents;
    ProvStateMap initialProv;
    ProvStateMap emptyFlow;
    ProvStateMap initialFlow;
    std::unordered_map<std::string, std::vector<std::string>>
        envRootBorrowers;
    std::vector<TransferAction> transferActions;
    std::vector<std::string> transferCreated;
    std::vector<std::pair<size_t, std::shared_ptr<const ProvState>>>
        transferTouched;
    std::vector<char> blockHasTryFail;
    std::vector<std::vector<size_t>> blockRelevantSlots;
    size_t slotCount = 0;
    size_t slotWords = 0;
    std::vector<SlotSet> slotGen;
    std::vector<SlotSet> slotKill;
    std::unordered_set<size_t> tempWrittenSlots;
    std::vector<SlotSet> slotLiveIn;
    std::vector<SlotSet> slotLiveOut;
    std::vector<size_t> slotLiveCount;
    std::vector<TransferCache> transferCaches;
    size_t entryBlock = 0;
    std::vector<ProvStateMap> edgeProv;
    std::vector<char> edgeProvSet;
    std::vector<PruneCache> pruneCaches;
    std::vector<ProvStateMap> blockProvIn;
    std::vector<JoinCache> joinCaches;
    std::vector<JoinCache> backJoinCaches;
    std::vector<std::vector<ProvStateMap>> instProv;
    std::unordered_map<std::string, std::unordered_set<std::string>>
        aggregateMembers;
    std::unordered_set<std::string> reported;
    std::unordered_set<std::string> reportedDestroys;

    // Phase entry points, in call order. collectProvenance
    // returns false when no borrow is tracked and the entry
    // point returns the (empty) result as-is.
    bool collectProvenance();
    void computeLiveness();
    void prepareForwardFlow();
    void computeForwardFlow();
    void scanConflicts();
    ProvStateMap emptyProvMap() const { return ProvStateMap{}; }
    std::optional<size_t> provSlot(const std::string& key);
    std::shared_ptr<const ProvState> provAt(const ProvStateMap& map, const std::string& key);
    std::vector<Root> rootsOf(const MirOperandEvent& event, const ProvStateMap& state);
    void liveBit(LiveSet& set, size_t index);
    bool liveTest(const LiveSet& set, size_t index);
    bool isAncestor(size_t maybeAncestor, const std::string& key);
    void applyBackward(LiveSet& live, const EventList& events);
    ProvState resolveSource(const MirOperandEvent& event, const ProvStateMap& pre);
    std::shared_ptr<const ProvState> unionSlot(const std::shared_ptr<const ProvState>& current, const ProvState& snap);
    std::shared_ptr<const ProvState> applySnapshot(std::shared_ptr<const ProvState> current, const std::string& target, const ProvState& snap, bool unionInto);
    ProvState staticSnapshot(const std::string& name);
    ProvState unknownSnapshot(const std::string& name, bool mut);
    ProvStateMap transferInst(const EventList& events, const ProvStateMap& in);
    bool creationResolved(const MirOperandEvent& event);
    ProvStateMap pruneToLiveIn(const ProvStateMap& state, size_t block);
    bool provStateExactEqual(const ProvState& a, const ProvState& b);
    BlockTransfer transferBlock(size_t b, const ProvStateMap& in);
    bool slotSubset(const ProvStateMap& smaller, const ProvStateMap& larger);
    ProvStateMap unionInto(const ProvStateMap& into, const ProvStateMap& candidate);
    ProvStateMap joinPredecessors(size_t b, const MustEnterScan* onlyRegion, bool seedInitial);
    bool provFlowEqual(const ProvStateMap& a, const ProvStateMap& b);
    void report(const std::string& code, size_t blockIndex, const MirOperandEvent& event, const std::string& message);
};

} // namespace borrow_check_detail

} // namespace claw::frontend::mir_analysis
