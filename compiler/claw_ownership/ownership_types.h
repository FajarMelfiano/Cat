#pragma once

#include "claw_semantic/type_checking/types.h"

#include <functional>
#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace claw::frontend {
// Supporting ownership/borrow value types for OwnershipChecker
// (ownership.h), split out in the i49 modular lane.

class SemanticAnalyzer;
struct AstNode;
struct ModuleDecl;
struct Decl;
struct FnDecl;
struct Stmt;
struct Expr;
struct CallExpr;
struct BinaryExpr;
struct IfExpr;
struct PickExpr;
struct ClosureExpr;
struct IdentExpr;
struct BlockStmt;
struct AssignStmt;
struct BindingStmt;
struct PickPattern;
struct PickBranch;

struct BorrowToken {
    std::string rootName;
    std::vector<std::string> accessPath;
    std::string viewKind;
    std::string rootBindingIdentity;

    // Unique identity of a lexical borrow (0 for transient call borrows).
    // A reborrow derived from a lexical carrier (Span from `ref mut`, or
    // `ref mut Span` from such a Span) records the exact ancestor borrow
    // ids it is nested under; only those ancestors are exempt from the
    // conflict check, never another borrow that merely shares the path.
    // Excluded from operator== like originSpan: branch joins must still
    // recognize the same borrow acquired in each branch as one token.
    size_t borrowId = 0;
    std::vector<size_t> reborrowAncestorIds;

    // Backend binding key of the carrier binding that acquired
    // this borrow, when a named carrier did. Branch/loop joins
    // can carry an active token past the point where the
    // carrier's own lexical token was merged away or replaced
    // by another path's token; this key lets last-use release
    // still find exactly that carrier's tokens (never an
    // alias carrier's equal token). Excluded from operator==
    // for the same join reason as borrowId.
    std::string carrierBindingKey;

    // Closure-capture source: when this token guards a closure
    // capture, the binding the capture was taken from. The
    // token root is the ultimate owner (a Map/Pool/Arena whose
    // stored value a pick pattern bound), but the capture
    // itself dies with the pattern/carrier binding, which can
    // be nested deeper than the owner: storing the closure
    // into a container declared at the owner's depth still
    // escapes the capture (the owner may be mutated or the
    // entry removed once the pick branch ends). The escape
    // scope check therefore measures this binding's depth
    // when it is deeper. Excluded from operator== like
    // carrierBindingKey.
    std::string captureSourceName;
    std::string captureSourceBindingIdentity;

    // Diagnostic wording only: this guard came from a
    // `move` capture of a carrier/view (`move || s[0]`), so
    // an escape diagnostic must not call the closure a
    // borrow-capture closure or tutor writing `move` -- it
    // already is; the view bits were copied, the owner was
    // not. Excluded from operator== like the fields above.
    bool moveCarrierCapture = false;
    // This static token guards a claim already held (a
    // held-claim seed on a recheck parameter, a claim a
    // store effect parked in a target), not the future
    // claim a claiming closure's candidate token guards
    // for its call result. Held-claim accounting counts
    // the first and never the second. Excluded from
    // operator== like the fields above.
    bool heldClaimGuard = false;
    // A reserved destination-place borrow: held only while
    // an assignment's right-hand side evaluates, because
    // the store address (`bags[0].value = ...`) is
    // materialized before the value exists. It conflicts
    // with a `ref mut` borrow or mutation of the same place
    // in any branch of the value (a `push` that reallocates
    // under the address, a `reset` that drops the payload
    // the store then drops again), but not with a shared
    // transient read that ends before the store, and not
    // with another reservation. Excluded from operator==
    // like borrowId.
    bool reservedPlace = false;
    // A sibling/capture guard whose root element was
    // stored into a local container (`makers.push(m)`
    // while `f` may borrow `m`'s environment): the root
    // retargeted to the container binding, so mutating,
    // consuming, or dropping the container before the
    // carrier's last use conflicts exactly as changing
    // the element did. The element type is heap-stable
    // (a closure environment, an Anchor cell, a String/
    // Vec buffer), so container growth (`push`/`alloc`,
    // which only copies the element header and drops
    // nothing) does not invalidate the carrier and is
    // exempt from this guard; every other mutation is
    // not. Excluded from operator== like the fields
    // above.
    bool storedElementGuard = false;
    // A self-store guard (`h.arm()` installs a closure
    // borrowing `h.xs` into `h.fs`): the token guards the
    // borrowed sibling path (accessPath) and its carrier
    // is the root binding itself. When the store summary
    // named the exact slot the closure landed in,
    // carrierAccessPath is that place inside the root
    // (`fs[]`); the guard may then release once no later
    // use touches that place or the whole root, even
    // while a disjoint sibling is still used
    // (call-then-push). Nullopt is an unnamed slot: the
    // guard stays lexical on the whole root. Only a
    // token whose carrier is the root binding itself may
    // release this way; a clone on an alias/extraction
    // carrier keeps its own liveness. Excluded from
    // operator== like the fields above.
    bool selfGuard = false;
    std::optional<std::vector<std::string>>
        carrierAccessPath;

    // Diagnostic metadata travels with the active token through branch snapshots.
    // It is deliberately excluded from semantic borrow identity.
    SourceSpan originSpan;

    bool operator==(const BorrowToken& other) const {
        return rootName == other.rootName && accessPath == other.accessPath &&
            viewKind == other.viewKind && rootBindingIdentity == other.rootBindingIdentity;
    }
};


// Shared immutable box with a plain (non-atomic)
// intrusive refcount. Snapshot copies of every binding
// per nesting level bumped five shared_ptr atomic
// counters per TrackedVar copy (type, token list root,
// lexical token, two binding strings), plus the treap
// node/token pointers on every path copy; at
// carrier-per-level nesting that atomic traffic is a
// measurable slice of check. The compiler checks run
// on one worker thread (the same assumption the claim
// environment's persistent map already makes), so a
// plain counter is exact here. One allocation holds
// the counter and the value, like make_shared did.
template <typename T>
class SharedBox {
    struct Box {
        mutable uint32_t refs = 1;
        T value;
        explicit Box(T initial) : value(std::move(initial)) {}
    };
    Box* box_ = nullptr;
    struct Adopt {};
    SharedBox(Box* box, Adopt) : box_(box) {}
    void release() {
        if (box_ && --box_->refs == 0) {
            delete box_;
        }
        box_ = nullptr;
    }

public:
    SharedBox() = default;
    SharedBox(std::nullptr_t) {}
    static SharedBox make(T value) {
        return SharedBox(new Box(std::move(value)), Adopt{});
    }
    SharedBox(const SharedBox& other) : box_(other.box_) {
        if (box_) {
            ++box_->refs;
        }
    }
    SharedBox(SharedBox&& other) noexcept : box_(other.box_) {
        other.box_ = nullptr;
    }
    SharedBox& operator=(const SharedBox& other) {
        if (box_ != other.box_) {
            if (other.box_) {
                ++other.box_->refs;
            }
            release();
            box_ = other.box_;
        }
        return *this;
    }
    SharedBox& operator=(SharedBox&& other) noexcept {
        if (this != &other) {
            release();
            box_ = other.box_;
            other.box_ = nullptr;
        }
        return *this;
    }
    ~SharedBox() { release(); }

    void reset() { release(); }
    T* get() const { return box_ ? &box_->value : nullptr; }
    T& operator*() const { return box_->value; }
    T* operator->() const { return &box_->value; }
    explicit operator bool() const { return box_ != nullptr; }
    bool operator==(const SharedBox& other) const {
        return box_ == other.box_;
    }
    bool operator!=(const SharedBox& other) const {
        return box_ != other.box_;
    }
    uint32_t useCount() const { return box_ ? box_->refs : 0; }
    const void* identity() const { return box_; }
};

using SharedBorrowToken = SharedBox<BorrowToken>;


// Owning handle to a node carrying its own plain
// refcount (mutable uint32_t refs): copying retains,
// moving steals, the last release deletes. Nodes are
// immutable once published, so the handle only ever
// exposes them as const. Same single-thread assumption
// as SharedBox.
template <typename T>
class IntrusivePtr {
    const T* node_ = nullptr;
    void release() {
        if (node_ && --node_->refs == 0) {
            delete node_;
        }
        node_ = nullptr;
    }

public:
    IntrusivePtr() = default;
    IntrusivePtr(std::nullptr_t) {}
    // Adopts a fresh node's initial reference.
    explicit IntrusivePtr(const T* node) : node_(node) {}
    IntrusivePtr(const IntrusivePtr& other)
        : node_(other.node_) {
        if (node_) {
            ++node_->refs;
        }
    }
    IntrusivePtr(IntrusivePtr&& other) noexcept
        : node_(other.node_) {
        other.node_ = nullptr;
    }
    IntrusivePtr& operator=(const IntrusivePtr& other) {
        if (node_ != other.node_) {
            if (other.node_) {
                ++other.node_->refs;
            }
            release();
            node_ = other.node_;
        }
        return *this;
    }
    IntrusivePtr& operator=(IntrusivePtr&& other) noexcept {
        if (this != &other) {
            release();
            node_ = other.node_;
            other.node_ = nullptr;
        }
        return *this;
    }
    ~IntrusivePtr() { release(); }

    void reset() { release(); }
    const T* get() const { return node_; }
    const T* operator->() const { return node_; }
    explicit operator bool() const { return node_; }
    bool operator==(const IntrusivePtr& other) const {
        return node_ == other.node_;
    }
    bool operator!=(const IntrusivePtr& other) const {
        return node_ != other.node_;
    }
};

// Persistent list of an owner's active borrow tokens, in
// acquisition order. Branch/loop joins snapshot the
// whole varStates map per nesting level, and an owner
// borrowed by one carrier per level holds O(depth)
// tokens: deep-copying the list at every level was
// quadratic in depth, and even copy-on-write detaches
// (one O(depth) token copy) on the first push or erase
// through a snapshot-shared list at every level. This
// treap keyed by acquisition sequence shares structure
// instead: copying the list is one root pointer, push
// and single erase path-copy O(log n) nodes, iteration
// is acquisition order exactly as the vector's was, and
// identity (sharesWith) lets joins skip a token union /
// guard-coverage test whose two sides are literally the
// same list. Priorities are a hash of the sequence key,
// so the shape is a function of the key set alone.
class BorrowTokenList {
    struct Node {
        mutable uint32_t refs = 1;
        size_t key = 0;
        // Shared so path-copying a node (insert/erase/
        // rotate) copies one pointer instead of the
        // token's strings: an owner borrowed by one
        // carrier per nesting level pushes/erases through
        // O(log depth) copied nodes per level.
        SharedBorrowToken token;
        uint64_t priority = 0;
        // Intrusive non-atomic refcount (see SharedBox):
        // path copies bump these per copied node.
        IntrusivePtr<Node> left;
        IntrusivePtr<Node> right;
        size_t size = 1;
    };
    using NodePtr = IntrusivePtr<Node>;

    NodePtr root_;
    size_t nextKey_ = 0;

    static uint64_t priorityOf(size_t key) {
        uint64_t x = key + 0x9e3779b97f4a7c15ULL;
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
    static size_t sizeOf(const NodePtr& node) {
        return node ? node->size : 0;
    }
    static NodePtr makeNode(
        size_t key, SharedBorrowToken token, NodePtr left,
        NodePtr right) {
        Node* node = new Node();
        node->key = key;
        node->token = std::move(token);
        node->priority = priorityOf(key);
        node->size = 1 + sizeOf(left) + sizeOf(right);
        node->left = std::move(left);
        node->right = std::move(right);
        return NodePtr(node);
    }
    static NodePtr rotateRight(const NodePtr& node) {
        const NodePtr& left = node->left;
        return makeNode(
            left->key, left->token, left->left,
            makeNode(node->key, node->token, left->right,
                     node->right));
    }
    static NodePtr rotateLeft(const NodePtr& node) {
        const NodePtr& right = node->right;
        return makeNode(
            right->key, right->token,
            makeNode(node->key, node->token, node->left,
                     right->left),
            right->right);
    }
    static NodePtr insertRec(
        const NodePtr& node, size_t key,
        const SharedBorrowToken& token) {
        if (!node) {
            return makeNode(key, token, nullptr, nullptr);
        }
        if (key < node->key) {
            NodePtr left = insertRec(node->left, key, token);
            NodePtr joined = makeNode(node->key, node->token,
                                      left, node->right);
            return left->priority > node->priority
                       ? rotateRight(joined)
                       : joined;
        }
        NodePtr right = insertRec(node->right, key, token);
        NodePtr joined = makeNode(node->key, node->token,
                                  node->left, right);
        return right->priority > node->priority
                   ? rotateLeft(joined)
                   : joined;
    }
    static NodePtr mergeRec(const NodePtr& a,
                            const NodePtr& b) {
        if (!a) {
            return b;
        }
        if (!b) {
            return a;
        }
        if (a->priority > b->priority) {
            return makeNode(a->key, a->token, a->left,
                            mergeRec(a->right, b));
        }
        return makeNode(b->key, b->token,
                        mergeRec(a, b->left), b->right);
    }
    static NodePtr eraseRec(const NodePtr& node, size_t key) {
        if (!node) {
            return nullptr;
        }
        if (node->key == key) {
            return mergeRec(node->left, node->right);
        }
        if (key < node->key) {
            NodePtr left = eraseRec(node->left, key);
            if (left == node->left) {
                return node;
            }
            return makeNode(node->key, node->token, left,
                            node->right);
        }
        NodePtr right = eraseRec(node->right, key);
        if (right == node->right) {
            return node;
        }
        return makeNode(node->key, node->token, node->left,
                        right);
    }
    template <typename Pred, typename Update>
    static NodePtr updateRec(const NodePtr& node,
                             const Pred& pred,
                             const Update& update) {
        if (!node) {
            return nullptr;
        }
        NodePtr left = updateRec(node->left, pred, update);
        NodePtr right = updateRec(node->right, pred, update);
        if (!pred(*node->token)) {
            if (left == node->left && right == node->right) {
                return node;
            }
            return makeNode(node->key, node->token, left,
                            right);
        }
        BorrowToken token = *node->token;
        update(token);
        return makeNode(
            node->key,
            SharedBorrowToken::make(std::move(token)),
            left, right);
    }
    template <typename Fn>
    static void forEachRec(const NodePtr& node, const Fn& fn) {
        if (!node) {
            return;
        }
        forEachRec(node->left, fn);
        fn(node->key, *node->token);
        forEachRec(node->right, fn);
    }

public:
    BorrowTokenList() = default;

    bool empty() const { return !root_; }
    size_t size() const { return sizeOf(root_); }
    bool sharesWith(const BorrowTokenList& other) const {
        return root_ == other.root_;
    }

    const BorrowToken& front() const {
        const Node* node = root_.get();
        while (node->left) {
            node = node->left.get();
        }
        return *node->token;
    }
    const BorrowToken& back() const {
        const Node* node = root_.get();
        while (node->right) {
            node = node->right.get();
        }
        return *node->token;
    }

    // In-order (acquisition order) forward iterator. The
    // stack holds shared nodes, so an iterator stays
    // valid across a mutation of the list it came from
    // (it keeps walking the old list).
    class const_iterator {
    public:
        using iterator_category =
            std::forward_iterator_tag;
        using value_type = BorrowToken;
        using difference_type = std::ptrdiff_t;
        using pointer = const BorrowToken*;
        using reference = const BorrowToken&;

    private:
        std::vector<NodePtr> stack_;
        void descendLeft(NodePtr node) {
            while (node) {
                stack_.push_back(node);
                node = node->left;
            }
        }

    public:
        const_iterator() = default;
        explicit const_iterator(NodePtr root) {
            descendLeft(std::move(root));
        }
        const BorrowToken& operator*() const {
            return *stack_.back()->token;
        }
        const BorrowToken* operator->() const {
            return stack_.back()->token.get();
        }
        const_iterator& operator++() {
            NodePtr node = stack_.back();
            stack_.pop_back();
            descendLeft(node->right);
            return *this;
        }
        bool operator==(const const_iterator& other) const {
            if (stack_.empty() || other.stack_.empty()) {
                return stack_.empty() == other.stack_.empty();
            }
            return stack_.back() == other.stack_.back();
        }
        bool operator!=(const const_iterator& other) const {
            return !(*this == other);
        }
    };
    const_iterator begin() const {
        return const_iterator(root_);
    }
    const_iterator end() const { return const_iterator{}; }

    void push_back(const BorrowToken& token) {
        root_ = insertRec(
            root_, nextKey_++,
            SharedBorrowToken::make(token));
    }
    void push_back(BorrowToken&& token) {
        root_ = insertRec(
            root_, nextKey_++,
            SharedBorrowToken::make(std::move(token)));
    }
    void clear() {
        root_.reset();
        nextKey_ = 0;
    }
    // No capacity to reserve in a persistent list; kept
    // so join code can state its intent uniformly.
    void reserve(size_t) {}

    template <typename Pred>
    void eraseIf(const Pred& pred) {
        std::vector<size_t> doomed;
        forEachRec(root_, [&](size_t key,
                              const BorrowToken& token) {
            if (pred(token)) {
                doomed.push_back(key);
            }
        });
        for (const size_t key : doomed) {
            root_ = eraseRec(root_, key);
        }
    }

    // Erase the last token equal to `token` (token
    // equality ignores borrowId; a release ends exactly
    // the most recent matching guard).
    void eraseLastEqual(const BorrowToken& token) {
        eraseLastIf([&](const BorrowToken& active) {
            return active == token;
        });
    }

    // Rewrite every token matching pred in place
    // (tagging a capture clone with its carrier key,
    // retargeting an aggregate guard): matching nodes
    // are path-copied with the update applied, shared
    // subtrees without a match are kept as-is.
    template <typename Pred, typename Update>
    void updateIf(const Pred& pred, const Update& update) {
        root_ = updateRec(root_, pred, update);
    }

    template <typename Pred>
    void eraseLastIf(const Pred& pred) {
        std::optional<size_t> doomed;
        forEachRec(root_, [&](size_t key,
                              const BorrowToken& token) {
            if (pred(token)) {
                doomed = key;
            }
        });
        if (doomed.has_value()) {
            root_ = eraseRec(root_, *doomed);
        }
    }

    // In-order visit without the iterator's shared-node
    // stack (each iterator step bumps refcounts along
    // the descent): hot scans over an owner's O(depth)
    // tokens use this instead of range-for.
    template <typename Fn>
    void forEachToken(const Fn& fn) const {
        forEachRec(root_,
                   [&](size_t, const BorrowToken& token) {
                       fn(token);
                   });
    }

    template <typename Pred>
    bool anyToken(const Pred& pred) const {
        const std::function<bool(const Node*)> walk =
            [&](const Node* node) {
                return node &&
                       (walk(node->left.get()) ||
                        pred(*node->token) ||
                        walk(node->right.get()));
            };
        return walk(root_.get());
    }

    // Tokens of this list whose treap node is not shared
    // with `other`, in acquisition order: the candidate
    // set a join/coverage test must presence-check
    // against `other`. A token in a shared subtree is
    // literally in both lists, so it needs no test; at
    // carrier-per-level nesting the candidate set is the
    // one rebind token, where indexing every token of
    // `other` into a hash set per nesting level was
    // quadratic allocation traffic. The node-pointer
    // table is one open-addressing allocation; the walk
    // prunes at shared subtrees. Pointers stay valid
    // while this list is alive.
    void tokensNotSharedWith(
        const BorrowTokenList& other,
        std::vector<const BorrowToken*>& out) const {
        if (!root_ || root_ == other.root_) {
            return;
        }
        if (!other.root_) {
            forEachToken(
                [&](const BorrowToken& token) {
                    out.push_back(&token);
                });
            return;
        }
        size_t capacity = 16;
        while (capacity < other.size() * 2) {
            capacity *= 2;
        }
        std::vector<const Node*> table(capacity, nullptr);
        const size_t mask = capacity - 1;
        const auto slotOf = [&](const Node* node) {
            size_t hash = static_cast<size_t>(
                reinterpret_cast<uintptr_t>(node) >> 4);
            hash *= 0x9e3779b97f4a7c15ULL;
            size_t slot = hash & mask;
            while (table[slot] && table[slot] != node) {
                slot = (slot + 1) & mask;
            }
            return slot;
        };
        const std::function<void(const Node*)> insertAll =
            [&](const Node* node) {
                if (!node) {
                    return;
                }
                table[slotOf(node)] = node;
                insertAll(node->left.get());
                insertAll(node->right.get());
            };
        insertAll(other.root_.get());
        const std::function<void(const Node*)> walk =
            [&](const Node* node) {
                if (!node || table[slotOf(node)] == node) {
                    return;
                }
                walk(node->left.get());
                out.push_back(node->token.get());
                walk(node->right.get());
            };
        walk(root_.get());
    }
};

// A carrier binding's lexical borrow token, shared for
// the same reason as BorrowTokenList: snapshots copy
// every binding per nesting level, and the token's
// strings were part of that quadratic copy traffic. The
// token itself is never mutated in place (rebind/release
// replace or reset it), so sharing is exact; equality
// is by token value, identity by sharesWith.
class SharedLexicalBorrow {
    SharedBorrowToken token_;

public:
    SharedLexicalBorrow() = default;
    SharedLexicalBorrow(std::nullopt_t) {}
    SharedLexicalBorrow(const BorrowToken& token)
        : token_(SharedBorrowToken::make(token)) {}
    SharedLexicalBorrow(BorrowToken&& token)
        : token_(SharedBorrowToken::make(
              std::move(token))) {}
    SharedLexicalBorrow(
        const std::optional<BorrowToken>& token)
        : token_(token.has_value()
                     ? SharedBorrowToken::make(*token)
                     : nullptr) {}

    bool has_value() const { return token_ != nullptr; }
    const BorrowToken& operator*() const { return *token_; }
    const BorrowToken* operator->() const {
        return token_.get();
    }
    void reset() { token_.reset(); }
    // Owning handle for guard lists that must outlive
    // the binding entry the token was read from.
    SharedBorrowToken shared() const {
        return token_;
    }

    bool sharesWith(const SharedLexicalBorrow& other) const {
        return token_ == other.token_;
    }
    bool operator==(const SharedLexicalBorrow& other) const {
        if (token_ == other.token_) {
            return true;
        }
        return token_ && other.token_ &&
               *token_ == *other.token_;
    }
    bool operator!=(const SharedLexicalBorrow& other) const {
        return !(*this == other);
    }
};

// The varStates entry a token's active borrows live on.
// A static Pool root is seeded under both its local name
// (`pool`, how a direct `pool.take()` spells it) and its
// module identity (`src.lib::pool`, how a claim summary
// spells it); keying the entry by the identity for every
// static token puts a direct take handle and a claim
// through a closure/maker/import on one active-borrow
// list, so the two spellings of one root conflict
// exactly as two of either spelling do. The token's
// rootName keeps the spelling its diagnostic uses.
inline std::string borrowTokenRootEntryKey(
    const BorrowToken& token) {
    const std::string prefix = "static:";
    if (token.rootBindingIdentity.rfind(prefix, 0) == 0) {
        return token.rootBindingIdentity.substr(prefix.size());
    }
    return token.rootName;
}

// Definite-assignment lattice (ratified design decision, 2026-12-22): an uninitialized
// `var` may be declared, but every read needs the value assigned on
// every path reaching it. Branch/loop joins keep *why* a value may
// be unavailable distinct, so the diagnostic can tutor the actual
// cause instead of calling a maybe-uninitialized value "moved".
enum class StorageState {
    Initialized,
    Uninitialized,
    Moved,
    // Assigned on some paths, still uninitialized on others.
    MaybeUninitialized,
    // Live on some paths, moved away on others.
    MaybeMoved,
    // Unavailable on every path, but for different reasons
    // (uninitialized here, moved there).
    MaybeUnavailable,
};

struct DropAction {
    std::string name;
    ResolvedType type;
    std::string bindingKey;
    // The binding may or may not hold a value here (assigned on
    // some paths, moved on others): the drop runs only when the
    // hidden drop flag says a value is present (ratified design decision,
    // 2026-12-22). Definite drops stay unconditional and pay
    // nothing.
    bool conditional = false;
};

// One hidden drop-flag clear, recorded at the exact expression
// that moves an owned binding out. MIR lowering emits the flag
// store there; bindings that never reach a conditional drop
// have their flag stores removed again, so definite code pays
// nothing.
struct DropFlagClear {
    std::string name;
    std::string bindingKey;
};

// One helper call argument the ownership proof proved
// is stored into a `ref mut` parameter place on every
// path (integrasi60 residual): the MIR gate stamps the
// argument move as a stored-element move into that
// target place, exactly as a builtin storing method's
// argument, instead of re-deriving the helper proof
// from the may-store summary (which cannot tell a
// conditional store from an unconditional one). Input
// indices count a method receiver as input 0, then the
// arguments, matching the MIR call input space. A
// bound-result helper store also names whether the
// result may hand the incoming element or the replaced
// old element back; an extraction helper names the
// target place its result was extracted from.
struct ProvenHelperStore {
    size_t sourceInput = 0;
    size_t targetInput = 0;
    bool handBackIncoming = false;
    bool handBackOld = false;
    bool extraction = false;
};

struct OwnershipResult {
    std::unordered_map<const Stmt*, std::vector<DropAction>> dropsBeforeStmt;
    std::unordered_map<const BlockStmt*, std::vector<DropAction>> dropsAtBlockEnd;
    std::unordered_map<const Expr*, std::vector<DropFlagClear>> dropFlagClears;
    std::unordered_map<const Expr*,
                       std::vector<ProvenHelperStore>>
        provenHelperStores;
    // Direct extraction calls (`bags.pop()`,
    // `table.remove(ref key)`) and bound-result
    // stores whose result a keeping context holds
    // intact (integrasi60 residual): the
    // MIR gate exempts that receiver mutation from the
    // stored-element guard the frontend cloned onto
    // the keeping place, exactly as a bound-result
    // store's receiver.
    std::unordered_set<const Expr*> keepingExtractionCalls;
    // Helper inputs whose body provably drops no
    // element derived from that `ref mut` place (a
    // disjoint shadow/rebind assign, a header read;
    // integrasi62 residual): the MIR gate treats
    // that argument borrow as destroying nothing,
    // exactly as a growth store's receiver.
    std::unordered_map<const Expr*,
                       std::vector<size_t>>
        provenHelperNoDropInputs;
};


// A tracked binding's type, shared copy-on-write:
// snapshots copy every binding per nesting level, and
// a ResolvedType copy allocates its parameter vector,
// so per-level map copies were quadratic allocation
// traffic in depth. Copying this shares the type;
// mut() detaches only when a caller actually rewrites
// it (the Fn-category join, a static root seed).
class SharedResolvedType {
    SharedBox<ResolvedType> type_;
    // Memoized nominal Fn-deep walk (typeContainsFnDeep
    // expands user shapes through a hash map per call,
    // and release asks it per non-carrier binding per
    // statement), the syntactic Fn walk joins ask per
    // binding per level, and the borrow-carrier test
    // release asks per binding per statement. Carried
    // by copies of this wrapper; mut() resets them, and
    // replacing the wrapper replaces the caches with it.
    mutable std::optional<bool> fnDeepCache_;
    mutable std::optional<bool> containsFnCache_;
    mutable std::optional<bool> carrierCache_;

    static SharedBox<ResolvedType> defaultType() {
        static const auto shared =
            SharedBox<ResolvedType>::make(ResolvedType());
        return shared;
    }

public:
    SharedResolvedType() : type_(defaultType()) {}
    SharedResolvedType(const ResolvedType& type)
        : type_(SharedBox<ResolvedType>::make(type)) {}
    SharedResolvedType(ResolvedType&& type)
        : type_(SharedBox<ResolvedType>::make(
              std::move(type))) {}

    operator const ResolvedType&() const { return *type_; }
    const ResolvedType* operator->() const {
        return type_.get();
    }
    ResolvedType& mut() {
        if (type_.useCount() > 1) {
            type_ = SharedBox<ResolvedType>::make(*type_);
        }
        fnDeepCache_.reset();
        containsFnCache_.reset();
        carrierCache_.reset();
        return *type_;
    }
    std::optional<bool> cachedFnDeep() const {
        return fnDeepCache_;
    }
    void setCachedFnDeep(bool value) const {
        fnDeepCache_ = value;
    }
    std::optional<bool> cachedContainsFn() const {
        return containsFnCache_;
    }
    void setCachedContainsFn(bool value) const {
        containsFnCache_ = value;
    }
    std::optional<bool> cachedCarrier() const {
        return carrierCache_;
    }
    void setCachedCarrier(bool value) const {
        carrierCache_ = value;
    }
    bool sharesWith(const SharedResolvedType& other) const {
        return type_ == other.type_;
    }
};

// Per-name walker facts releaseDeadLexicalBorrows
// consults for every carrier at every statement: the
// separate last-use / events / mentioned / escaping /
// loop-condition hash lookups per carrier per statement
// were a quadratic term of their own at
// carrier-per-level nesting. Built in collectLastUses
// from the walker records; each TrackedVar caches its
// name's facts by value (below) so the per-statement
// scan needs no hash lookup at all.
struct CarrierNameInfo {
    bool hasLastUse = false;
    SourceSpan lastUse;
    bool closureMentioned = false;
    bool escaping = false;
    bool loopCondition = false;
    bool hasEvents = false;
    // Greatest sequence of a Use event for the name:
    // a use sits after a statement exactly when this
    // exceeds the statement's sequence.
    bool hasUseEvent = false;
    size_t lastUseSequence = 0;
};

// A tracked binding's backend key / identity string,
// shared copy-on-write in effect: branch/loop joins
// snapshot every binding per nesting level, and these
// two strings (both past SSO length) allocated on
// every TrackedVar copy. The strings are never mutated
// in place, only replaced, so sharing is exact.
class SharedBindingString {
    SharedBox<std::string> value_;

    static SharedBox<std::string> emptyValue() {
        static const auto shared =
            SharedBox<std::string>::make(std::string());
        return shared;
    }

public:
    SharedBindingString() : value_(emptyValue()) {}
    SharedBindingString(const std::string& value)
        : value_(value.empty()
                     ? emptyValue()
                     : SharedBox<std::string>::make(value)) {}
    SharedBindingString(std::string&& value)
        : value_(value.empty()
                     ? emptyValue()
                     : SharedBox<std::string>::make(
                           std::move(value))) {}
    SharedBindingString& operator=(
        const std::string& value) {
        *this = SharedBindingString(value);
        return *this;
    }
    SharedBindingString& operator=(std::string&& value) {
        *this = SharedBindingString(std::move(value));
        return *this;
    }

    const void* identity() const { return value_.identity(); }
    operator const std::string&() const { return *value_; }
    operator std::string_view() const { return *value_; }
    const std::string& str() const { return *value_; }
    bool empty() const { return value_->empty(); }
    size_t size() const { return value_->size(); }
    size_t rfind(const char* needle, size_t pos) const {
        return value_->rfind(needle, pos);
    }
    std::string substr(size_t pos) const {
        return value_->substr(pos);
    }
    bool operator==(
        const SharedBindingString& other) const {
        return value_ == other.value_ ||
               *value_ == *other.value_;
    }
    bool operator!=(
        const SharedBindingString& other) const {
        return !(*this == other);
    }
    bool operator==(const std::string& other) const {
        return *value_ == other;
    }
    bool operator!=(const std::string& other) const {
        return *value_ != other;
    }
    bool operator==(std::string_view other) const {
        return std::string_view(*value_) == other;
    }
    bool operator!=(std::string_view other) const {
        return std::string_view(*value_) != other;
    }
};
inline bool operator==(const std::string& left,
                       const SharedBindingString& right) {
    return right == left;
}
inline bool operator!=(const std::string& left,
                       const SharedBindingString& right) {
    return right != left;
}
inline std::string operator+(
    const char* left, const SharedBindingString& right) {
    return left + right.str();
}
inline std::string operator+(
    const std::string& left,
    const SharedBindingString& right) {
    return left + right.str();
}
inline std::string operator+(
    const SharedBindingString& left,
    const std::string& right) {
    return left.str() + right;
}

// Known-harmless places, shared copy-on-write: a
// baseline snapshot copies every binding per nesting
// level, and the place set (a tree node and a path
// vector per place) deep-copied with it. Copies share
// the set; the one mutating site (an assign erasing
// the places it overlaps) detaches first. Nullopt
// (unknown) stays distinct from a known empty set.
class SharedHarmlessPlaces {
    std::shared_ptr<
        const std::set<std::vector<std::string>>>
        places_;

public:
    SharedHarmlessPlaces() = default;
    SharedHarmlessPlaces(std::nullopt_t) {}
    SharedHarmlessPlaces(
        std::set<std::vector<std::string>> places)
        : places_(std::make_shared<
                  const std::set<
                      std::vector<std::string>>>(
              std::move(places))) {}
    SharedHarmlessPlaces(
        const std::optional<
            std::set<std::vector<std::string>>>& places) {
        if (places.has_value()) {
            *this = SharedHarmlessPlaces(*places);
        }
    }
    SharedHarmlessPlaces& operator=(std::nullopt_t) {
        places_.reset();
        return *this;
    }
    SharedHarmlessPlaces& operator=(
        std::set<std::vector<std::string>> places) {
        *this = SharedHarmlessPlaces(std::move(places));
        return *this;
    }
    SharedHarmlessPlaces& operator=(
        const std::optional<
            std::set<std::vector<std::string>>>& places) {
        if (!places.has_value()) {
            places_.reset();
        } else {
            *this = SharedHarmlessPlaces(*places);
        }
        return *this;
    }
    bool has_value() const { return places_ != nullptr; }
    const std::set<std::vector<std::string>>& operator*()
        const {
        return *places_;
    }
    const std::set<std::vector<std::string>>* operator->()
        const {
        return places_.get();
    }
    // Mutable access, detaching from any snapshot
    // sharing the set.
    std::set<std::vector<std::string>>& mut() {
        if (!places_ || places_.use_count() > 1) {
            places_ = std::make_shared<
                const std::set<std::vector<std::string>>>(
                places_
                    ? *places_
                    : std::set<std::vector<std::string>>{});
        }
        return const_cast<
            std::set<std::vector<std::string>>&>(*places_);
    }
    bool operator==(
        const SharedHarmlessPlaces& other) const {
        if (places_ == other.places_) {
            return true;
        }
        if (!places_ || !other.places_) {
            return false;
        }
        return *places_ == *other.places_;
    }
    bool operator!=(
        const SharedHarmlessPlaces& other) const {
        return !(*this == other);
    }
};

// Exact element counts by place inside a binding,
// shared copy-on-write like SharedHarmlessPlaces:
// a path of field names and element steps (`bags`,
// `shelf.bags`, `[]` every element, `[0]` that
// element) maps to its proven count; absence is
// unknown for that place, so an empty map is the
// unknown proof and branch joins intersect equal
// entries (integrasi62 residual: a field container's
// count is tracked exactly as a root binding's).
class SharedExactCounts {
    std::shared_ptr<const std::map<
        std::vector<std::string>, size_t>>
        counts_;

public:
    SharedExactCounts() = default;
    SharedExactCounts(
        std::map<std::vector<std::string>, size_t>
            counts)
        : counts_(std::make_shared<const std::map<
                      std::vector<std::string>,
                      size_t>>(std::move(counts))) {}
    SharedExactCounts& operator=(
        std::map<std::vector<std::string>, size_t>
            counts) {
        *this = SharedExactCounts(std::move(counts));
        return *this;
    }
    bool empty() const {
        return !counts_ || counts_->empty();
    }
    const std::map<std::vector<std::string>, size_t>&
    operator*() const {
        static const std::map<
            std::vector<std::string>, size_t>
            emptyMap;
        return counts_ ? *counts_ : emptyMap;
    }
    const std::map<std::vector<std::string>, size_t>*
    operator->() const {
        return &**this;
    }
    std::map<std::vector<std::string>, size_t>& mut() {
        if (!counts_ || counts_.use_count() > 1) {
            counts_ = std::make_shared<const std::map<
                std::vector<std::string>, size_t>>(
                counts_ ? *counts_
                        : std::map<std::vector<
                              std::string>,
                              size_t>{});
        }
        return const_cast<std::map<
            std::vector<std::string>, size_t>&>(
            *counts_);
    }
    bool operator==(
        const SharedExactCounts& other) const {
        return **this == *other;
    }
    bool operator!=(
        const SharedExactCounts& other) const {
        return !(*this == other);
    }
};

struct TrackedVar {
    SharedResolvedType type;
    bool isMutableStorage = false;
    StorageState storageState = StorageState::Initialized;
    BorrowTokenList activeBorrows;
    SharedLexicalBorrow lexicalBorrow;
    SharedBindingString backendBindingKey;
    SharedBindingString bindingIdentity;
    bool isStaticBorrow = false;
    // Inside a closure body, a capture binding is the closure's own
    // storage, reused on every call. Moving an owned capture (into a
    // local, a call, or the tail/return value) would leave it empty
    // for the next call, so capture moves are rejected; parameters
    // and fresh locals are per-call and may move freely.
    bool isClosureCapture = false;
    // A function parameter (receiver included): storage the
    // caller owns, so storing a closure that views another
    // owner into a parameter-rooted place escapes this frame
    // even when the viewed owner is a local of this frame.
    bool isParameter = false;
    // Declared without an initializer (`val x: T` / `var x: T`).
    // For an immutable binding this is the deferred `val`: one
    // assignment on every path initializes it, any other
    // assignment is an error (ratified design decision, 2026-12-22).
    bool declaredUninitialized = false;
    // Loop/scan nesting depth where this binding was defined.
    // A carrier defined outside a repeating body only releases
    // inside it through the structured flow proof (no path,
    // including the next iteration, reads it before a rebind
    // kill), never through the textual last-use shortcut: the
    // next iteration would use the carrier again after a
    // release point the shortcut cannot see (dataflow borrow,
    // PRD section 22 point 5).
    size_t definedLoopDepth = 0;
    // Release-scan caches, filled lazily by
    // releaseDeadLexicalBorrows and carried by snapshot
    // copies: the name's walker facts (name-based, so a
    // shadowed same-name binding shares them exactly as
    // the map lookup did) and the memoized flow-proof
    // result for this binding. The proof is re-asked at
    // every statement for every live carrier; an entry
    // is only reused at the exact structured context it
    // was proved in (innermost node + depth: the chain
    // is the unique structured path to that node),
    // within its validity window (a true result until
    // the carrier's next kill event, a false one until
    // its next event of any kind, either way stopping
    // at the next exit), and under the same walker
    // generation. Keying this cache by binding key in a
    // hash map cost a string hash per carrier per
    // statement on top of the scan itself.
    bool carrierInfoResolved = false;
    bool hasCarrierInfo = false;
    CarrierNameInfo carrierInfo;
    bool proofValid = false;
    bool proofResult = false;
    const void* proofInnermost = nullptr;
    size_t proofContextSize = 0;
    size_t proofValidUntil = 0;
    size_t proofGeneration = 0;
    // This tuple binding's closure elements are proven
    // independent (no element borrows or shares another
    // element's environment), so destructuring it apart
    // needs no sibling guard. Proven at the binding from
    // a literal, a call whose body returns independent
    // elements (local, or an imported maker's exported
    // summary), or a copy/merge of proven tuples; an
    // unproven tuple destructures under the sibling
    // guard instead. Branch joins AND the proof.
    bool provenIndependentTuple = false;
    // This plain-Span binding is proven writable: its
    // value derives from a unique mutable source (a
    // `ref mut` derivation, a call whose body proof
    // carries across the boundary, a copy of a proven
    // binding, a pick/try payload of a proven
    // Maybe[Span]). The lexical token alone does not
    // always carry the kind (a multi-candidate call
    // result tags one token per candidate owner), so
    // the proof rides the binding. Branch joins AND it.
    bool provenWritableSpan = false;
    // Places inside this binding whose current element
    // is a known harmless value (a non-capturing closure
    // literal, recursively through shape/Vec/Array/Map
    // literals): replacing that element drops nothing a
    // sibling closure could borrow, so a guarded sibling
    // may store there by assign exactly as by a keeping
    // growth store. Nullopt is unknown (a parameter, a
    // call result, any intervening mutation or
    // ref-mut/owned hand-off of the root); branch joins
    // intersect. A place is a path of field names and
    // "[]" element steps from this binding.
    SharedHarmlessPlaces knownHarmlessPlaces;
    // This collection binding is proven to hold at most
    // one element (a literal of length 0/1, an
    // `Array[T, 0|1]`, a copy/span/clone of a proven
    // binding), so a scan over it enters its body at
    // most once and a static claim in that body claims
    // exactly once. Any length-changing mutation or
    // unproven assignment clears it; branch joins AND
    // it, exactly as the other proofs above.
    bool provenAtMostOneElement = false;
    // Places inside this binding proven to hold at most
    // one element, as paths of field names and element
    // steps (`[]` every element, `[0]` that element):
    // the empty path is this binding itself (kept in
    // sync with provenAtMostOneElement), `.xs` a field,
    // `[]` an element collection. A scan over a place
    // in this set enters at most once. Positive proof
    // only: absence proves nothing. Branch joins
    // intersect, exactly as knownHarmlessPlaces.
    SharedHarmlessPlaces provenAtMostOnePlaces;
    // Exact element counts of collection places
    // inside this binding are proven (a literal/default of known length,
    // then only counted stores/extractions and
    // length-preserving operations): a keeping
    // extraction that brings it to zero empties the
    // container, so its stored-element guard
    // transfers to the keeping place alone and the
    // empty container may drop or reassign while the
    // carrier lives (integrasi61 residual); a bound
    // insert into a proven-empty container hands
    // back `None`, so no guard clones onto its
    // result. Any uncounted mutation, hand-off, or
    // branch join with a different count clears it.
    // Counts are tracked per place inside the
    // binding (the empty path is the binding itself,
    // `bags` a field container, `shelf.bags` a nested
    // one), so an emptying extraction from a field
    // container transfers its guard exactly as a
    // root container's does (integrasi62 residual).
    SharedExactCounts provenExactElementCounts;
};

struct ScopeBinding {
    std::string name;
    std::string bindingIdentity;
    std::optional<TrackedVar> previousState;
};

enum class ScopeKind {
    Normal,
    LoopBoundary,
    FunctionBoundary,
};

struct ScopeFrame {
    const BlockStmt* block = nullptr;
    ScopeKind kind = ScopeKind::Normal;
    std::vector<ScopeBinding> bindings;
};

// States captured at `skip` (back edge) and `stop` (loop exit) so loop
// checking can merge every edge, not only fallthrough.
struct LoopEdgeCollector {
    std::vector<std::unordered_map<std::string, TrackedVar>> skipStates;
    std::vector<std::unordered_map<std::string, TrackedVar>> stopStates;
};

struct BorrowProvenance {
    std::optional<BorrowToken> token;
    bool isStaticBorrow = false;
    // The proven may-set of owners this carrier value may
    // borrow, when it is known completely: empty for a
    // payload-less/static carrier, one token for an exact
    // view or an unproven call whose borrow-typed inputs all
    // name the same owner, several for a multi-candidate
    // carrier. `candidatesKnown` false means the may-set is
    // not proven (a foreign/closure result, a call with no
    // borrow-typed input, an unknown input provenance), so
    // merges stay conservative. `token` is a representative
    // token: the sole candidate when there is one, otherwise
    // the legacy resolved token; a receiving binding acquires
    // one token per candidate in the proven may-set.
    std::vector<BorrowToken> candidates;
    bool candidatesKnown = false;
};

// One use or carrier-rebind/define kill in a function body,
// recorded by the last-use walker in ownership_liveness.cpp.
// Context is the stack of enclosing structured bodies,
// shared as one immutable chain per structured body:
// copying the chain vector into every event, exit, and
// statement record cost O(depth) allocation and copying
// per record at carrier-per-level nesting (records and
// depth both grow with nesting), where a shared chain
// is one pointer copy and the chain itself is built
// once per body entered.
using CarrierContextChain =
    std::shared_ptr<const std::vector<const void*>>;
enum class CarrierEventKind { Use, Kill };

struct CarrierLivenessEvent {
    size_t sequence = 0;
    CarrierEventKind kind = CarrierEventKind::Use;
    std::string bindingKey;
    CarrierContextChain context;
    // Projection path of a use inside its root binding
    // (`h.fs[0]` records `fs[]`, `h.xs` records `xs`);
    // an empty path is a whole-root use. Only the
    // self-guard release reads it: a use disjoint from
    // the stored closure's slot does not keep that
    // guard alive. A kill event carries the place it
    // kills: empty for a whole-binding rebind, or a
    // field path (`self.fs = vec[]`) for a whole-field
    // replacement, which kills every closure stored
    // under that field and nothing outside it.
    std::vector<std::string> usePath;
    // A builtin `len`/`is_empty`/`capacity` receiver
    // read: it reads the container header only, never
    // an element, so it does not keep a self-store
    // guard on a slot inside that container alive.
    // The carrier flow proof still counts it as a use.
    bool metadataOnly = false;
};

// One return/stop/skip exit in a function body, with the same
// structured context. The flow proof tracks an exit until it
// crosses the repeat it targets.
enum class CarrierExitKind { Return, Stop, Skip };

struct CarrierExitEvent {
    size_t sequence = 0;
    CarrierExitKind kind = CarrierExitKind::Return;
    CarrierContextChain context;
};

// One structured body the walker entered: a branch of an
// `if`/`pick` group, a loop/scan body, a `try` fail block, a
// short-circuit right operand, or a closure body. The
// sequence interval is the contiguous textual region of the
// body. For a repeat, maySkip means zero iterations are
// possible (conditional loop, scan that may be empty) and
// fallthroughExits means falling off the body can leave the
// repeat (conditional loop, scan); an unconditional loop
// leaves only through stop/return and `loop false` never
// enters. For an optional right operand, maySkip means it
// may never evaluate and neverEnters means a literal left
// operand proves it never does.
enum class CarrierContextKind { AltBranch, Repeat, TryFail, Optional, Closure };

struct CarrierContextInfo {
    CarrierContextKind kind = CarrierContextKind::AltBranch;
    const void* group = nullptr;
    size_t startSequence = 0;
    size_t endSequence = 0;
    bool maySkip = false;
    bool fallthroughExits = false;
    bool neverEnters = false;
};

// One `if`/`pick` branch group. Branches are context ids in
// source order; a null branch is a missing `else`, which
// keeps the borrow live at the join. A literal `if`
// condition selects the one branch that can run.
struct CarrierAltGroup {
    std::vector<const void*> branches;
    std::optional<bool> literal;
    size_t startSequence = 0;
    size_t endSequence = 0;
};

// Flat open-addressing memo table for the last-use
// release records: the flow proof's segment/crossing
// caches, the walker's context tables, and the
// statement position records. An unordered_map entry
// is a heap node, and at carrier-per-level nesting
// these tables take one entry per carrier per nesting
// level (crossings) or per statement, so node
// allocation and pointer-chasing finds were a
// measurable share of every shape. Slots live in one
// vector, a find probes it directly, and a copy (the
// synthetic-check save/restore) is one vector copy.
// No erase and no iteration: entries only accumulate
// until the per-function clear, which is exactly how
// every table below is used. The hash is mixed before
// masking because pointer keys arrive with their low
// bits already zero.
template <typename Key, typename Value,
          typename Hash = std::hash<Key>>
class FlatMemoMap {
    struct Slot {
        Key key{};
        Value value{};
        bool occupied = false;
    };
    std::vector<Slot> slots_;
    size_t size_ = 0;

    static size_t mixedHash(const Key& key) {
        size_t hash = Hash{}(key);
        hash ^= hash >> 33;
        hash *= 0xff51afd7ed558ccdULL;
        hash ^= hash >> 33;
        return hash;
    }
    size_t probe(const Key& key) const {
        const size_t mask = slots_.size() - 1;
        size_t index = mixedHash(key) & mask;
        while (slots_[index].occupied &&
               !(slots_[index].key == key)) {
            index = (index + 1) & mask;
        }
        return index;
    }
    void grow() {
        std::vector<Slot> old = std::move(slots_);
        slots_.assign(old.empty() ? 16 : old.size() * 2,
                      Slot{});
        for (Slot& slot : old) {
            if (slot.occupied) {
                slots_[probe(slot.key)] = std::move(slot);
            }
        }
    }

public:
    bool empty() const { return size_ == 0; }
    size_t size() const { return size_; }
    void clear() {
        slots_.clear();
        size_ = 0;
    }
    const Value* find(const Key& key) const {
        if (slots_.empty()) {
            return nullptr;
        }
        const Slot& slot = slots_[probe(key)];
        return slot.occupied ? &slot.value : nullptr;
    }
    Value* find(const Key& key) {
        if (slots_.empty()) {
            return nullptr;
        }
        Slot& slot = slots_[probe(key)];
        return slot.occupied ? &slot.value : nullptr;
    }
    // Insert when absent; an existing entry keeps its
    // value, as unordered_map::emplace did at the call
    // sites this replaces.
    void emplace(const Key& key, const Value& value) {
        if (slots_.empty() ||
            (size_ + 1) * 10 >= slots_.size() * 7) {
            grow();
        }
        Slot& slot = slots_[probe(key)];
        if (!slot.occupied) {
            slot.key = key;
            slot.value = value;
            slot.occupied = true;
            ++size_;
        }
    }
    Value& operator[](const Key& key) {
        if (slots_.empty() ||
            (size_ + 1) * 10 >= slots_.size() * 7) {
            grow();
        }
        Slot& slot = slots_[probe(key)];
        if (!slot.occupied) {
            slot.key = key;
            slot.value = Value{};
            slot.occupied = true;
            ++size_;
        }
        return slot.value;
    }
};

// FnClaimSummary lives in types.h: the summary travels
// in an exported signature across the module boundary.
struct ClaimEnv;

// One structured-segment transform of the last-use flow
// proof (ownership_borrow_flow.cpp).
struct FlowSegmentCacheEntry {
    bool mayUse = false;
    bool outgoingLive = false;
    bool stopLive = false;
    bool skipLive = false;
};

// Key of one segment transform within a carrier's cache:
// the entry-index range the sequence range selects (the
// transform reads only those entries, so ranges selecting
// the same entries share one result), prefix length, and
// innermost context.
struct FlowSegmentKey {
    size_t lo = 0;
    size_t hi = 0;
    size_t prefixLen = 0;
    const void* innermost = nullptr;
    // A self-store guard on a `ref mut` parameter root
    // escapes to the caller at every return/fallthrough,
    // so the proof counts function exit as a use of the
    // slot; segments evaluated under that rule differ
    // from ordinary last-use segments and never share a
    // cache entry with them.
    bool exitIsUse = false;
    bool operator==(const FlowSegmentKey&) const = default;
};

struct FlowSegmentKeyHash {
    size_t operator()(const FlowSegmentKey& key) const {
        size_t hash = key.lo * 1000003u ^ key.hi;
        hash = hash * 1000003u ^ key.prefixLen;
        hash = hash * 1000003u ^
            std::hash<const void*>{}(key.innermost);
        hash = hash * 1000003u ^ (key.exitIsUse ? 1u : 0u);
        return hash;
    }
};

// Key of one crossing state of the flow proof within a
// carrier's cache: the innermost structured context the
// proof is about to cross out of (its chain is the unique
// structured path to that node, so the id names the whole
// context stack; null is the function top level), the
// first proof entry at or after the current position,
// and the live/stop-live/skip-live bits. The crossing
// result depends only on those, so asking the proof from
// every statement inside nested scans/loops reuses the
// outer crossings instead of re-walking every level per
// statement per carrier.
struct FlowCrossingKey {
    const void* innermost = nullptr;
    size_t entryIndex = 0;
    uint8_t bits = 0;
    bool operator==(const FlowCrossingKey&) const = default;
};

struct FlowCrossingKeyHash {
    size_t operator()(const FlowCrossingKey& key) const {
        size_t hash = key.entryIndex * 1000003u ^ key.bits;
        hash = hash * 1000003u ^
            std::hash<const void*>{}(key.innermost);
        return hash;
    }
};

// One carrier's flow-proof memo tables: segment
// transforms and crossing states, both keyed as above.
// One map entry per carrier binding key, so a proof
// query hashes the (long) binding key once, not once
// per table.
struct FlowCarrierCache {
    FlatMemoMap<FlowSegmentKey, FlowSegmentCacheEntry,
                FlowSegmentKeyHash>
        segments;
    FlatMemoMap<FlowCrossingKey, bool,
                FlowCrossingKeyHash>
        crossings;
};

} // namespace claw::frontend
