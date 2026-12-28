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

struct OwnershipResult {
    std::unordered_map<const Stmt*, std::vector<DropAction>> dropsBeforeStmt;
    std::unordered_map<const BlockStmt*, std::vector<DropAction>> dropsAtBlockEnd;
    std::unordered_map<const Expr*, std::vector<DropFlagClear>> dropFlagClears;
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

class OwnershipChecker {
public:
    void check(ModuleDecl* module, const SemanticAnalyzer& semantic);
    const OwnershipResult& result() const;

private:
    const SemanticAnalyzer* semantic = nullptr;
    std::unordered_map<std::string, TrackedVar> varStates;
    bool pathReachable = true;
    std::vector<ScopeFrame> scopeStack;
    OwnershipResult ownershipResult;
    std::vector<Diagnostic> diagnostics;
    // Capture branch provenance before branch-local bindings are destroyed.
    std::unordered_map<const Expr*, BorrowProvenance> borrowProvenance;
    // Transient multi-candidate guards acquired by
    // acquireView/acquireReceiverView for one call argument or
    // receiver, released by the matching release call. Keyed
    // by the argument expression; an entry exists only while
    // the guard is held across the remaining arguments.
    std::unordered_map<const Expr*, std::vector<BorrowToken>>
        transientCarrierTokens;
    size_t nextBindingIdentity = 0;
    size_t nextBorrowId = 1;
    std::vector<LoopEdgeCollector> loopEdgeStack;
    // Last-use (dataflow) borrow release, per function: the
    // textually last identifier use of each name, and the names
    // a closure body borrow-captures or otherwise mentions (a
    // borrow-captured carrier can be used whenever the closure
    // is called and its own token is the only guard, so it is
    // never released early; a move capture transfers the guard
    // to a clone token, so its original token may release).
    // Name-based on purpose: a shadowed same-name binding only
    // ever keeps a borrow alive longer.
    std::unordered_map<std::string, SourceSpan> lastUseByName;
    std::unordered_set<std::string> closureMentionedNames;
    // Flow-aware extension of the same analysis: every use of
    // a name, every plain rebind (`view = data.span()`) and
    // carrier define, and every return/stop/skip exit, in
    // walker sequence order, each with its structured context
    // (branch/loop/scan/pick/try/short-circuit/closure bodies;
    // plain blocks and `scope` are transparent). A rebind
    // kills the carrier's previous borrow, so uses after it
    // belong to the new borrow and must not keep the old one
    // alive across an owner mutation before the rebind. The
    // release proof follows the structured flow from the
    // conflicting statement: it releases only when no path
    // reads the carrier again without passing a kill of the
    // exact binding (backendBindingKey, so a shadowed
    // same-name rebind never kills the outer carrier). A
    // conditional rebind read after the join therefore never
    // releases, while rebinds in both branches, every pick
    // branch, or one branch while the other returns do. Uses
    // recorded for a name are name-based, so a shadowed use
    // after the statement only ever blocks the release.
    std::unordered_map<std::string, std::vector<CarrierLivenessEvent>> carrierEventsByName;
    std::unordered_map<std::string, CarrierNameInfo>
        carrierNameInfo;
    // Bumped by every collectLastUses: TrackedVar-cached
    // flow-proof results (below) are only reused under
    // the walker data they were proved with.
    size_t walkerGeneration = 0;
    // Set when a self-store guard token is acquired in
    // this body, so releaseDeadLexicalBorrows only scans
    // active tokens for the self-guard release in bodies
    // that have one. Cleared per body in collectLastUses.
    bool hasSelfGuardTokens = false;
    // Synthetic binding keys for this body's `ref mut`
    // parameters (`self` included), by parameter name.
    // Sema gives
    // parameters no backendBindingKey, so a store into a
    // parameter place (`self.fs.push(make(ref self.xs))`)
    // adopted no guard at all and the sibling could grow
    // under the stored closure (integrasi47 audit). The
    // parameter state and the liveness walker's events
    // for keyless parameter idents share this key, so
    // the guard, its slot uses, and its kills all name
    // the same binding. Rebuilt per body in checkFnDecl.
    std::unordered_map<std::string, std::string>
        paramBindingKeys;
    std::vector<CarrierExitEvent> carrierExits;
    FlatMemoMap<const void*, CarrierContextInfo> carrierContexts;
    FlatMemoMap<const void*, CarrierAltGroup> carrierAltGroups;
    FlatMemoMap<const Stmt*, size_t> stmtSequence;
    FlatMemoMap<const Stmt*, CarrierContextChain> stmtContext;
    // Memoized structured-segment transforms of the flow
    // proof, keyed by carrier binding key, sequence range,
    // and innermost context. A segment transform depends
    // only on those, so the body segment of each nesting
    // level is evaluated once per carrier however many
    // statements ask the proof from inside it; without
    // this, crossing every repeat level re-evaluated its
    // body segment per statement per carrier (quartic in
    // nesting depth). Same clearing/save-restore as
    // the walker data.
    std::unordered_map<std::string, FlowCarrierCache>
        flowSegmentCache;
    // Segment transforms for ranges holding none of the
    // queried carrier's events: those depend only on the
    // exit stream and the structured contexts, not on
    // the carrier, so every carrier shares one cache
    // (keyed by raw sequence range).
    // Without sharing, each of depth carriers evaluated
    // the body segment of each of depth nesting levels
    // that contain no event of its own. Same
    // clearing/save-restore as flowSegmentCache.
    FlatMemoMap<FlowSegmentKey, FlowSegmentCacheEntry,
                FlowSegmentKeyHash>
        flowSharedSegmentCache;
    // Scratch context-prefix stack reused by every flow
    // proof query (the proof never re-enters release, so
    // one buffer serves all queries) and the memoized
    // chain-fails-closed answer per innermost context:
    // copying the O(depth) context chain into a fresh
    // vector and re-hashing every context on it per
    // proof query was a quadratic term of its own at
    // carrier-per-level nesting. The memo is cleared
    // with the walker data in collectLastUses; a chain
    // is the unique structured path to its innermost
    // context, so that id keys the whole chain.
    std::vector<const void*> flowPrefixScratch;
    FlatMemoMap<const void*, bool> flowChainFailsClosed;
    // Lexical guards last-use release has already ended,
    // by carrier binding key. Release resets the carrier's
    // lexical borrow, so without this record a loop/scan
    // body that rebinds the carrier to the same guard
    // looks like it creates a brand-new guard on every
    // pass and the second-pass check re-runs nested bodies
    // exponentially. The record only ever names a guard
    // the release proof proved dead on every path from
    // the release point (no read before a kill), so an
    // entry guard matching it is the same profile the
    // carrier held before release. Cleared per function
    // in collectLastUses. Values are shared so a
    // loop/scan entry can snapshot the record as a
    // vector of pointers: copying the whole map (a node
    // and a token's strings per guard) at every nesting
    // level was quadratic allocation traffic, and a
    // guard overwritten inside the body must not cover
    // an entry guard, which the shared snapshot keeps
    // exact where a pointer into the map would not.
    std::unordered_map<
        std::string,
        SharedBorrowToken>
        releasedLexicalGuards;
    // Names with a use that may let the value escape the
    // binding's own last use (stored, returned, captured, or
    // handed to a call that may keep it). Only consulted for
    // borrow-capture closure carriers: their capture borrows
    // release at the closure binding's last use exactly like a
    // `ref` carrier, but only while every use is a direct call
    // or a call argument that cannot keep the closure (or a
    // copy/call result whose new binding adopts the capture
    // tokens). An escaping use keeps the capture borrow lexical.
    std::unordered_set<std::string> escapingUseNames;
    // Names used in a loop condition. The condition re-evaluates
    // before every iteration, but its use event sits textually
    // before the body, so the flow proof starting inside the
    // body cannot see it: a carrier defined outside the loop
    // whose name appears in any loop condition never releases
    // inside a loop body. Name-based, like the other guards.
    std::unordered_set<std::string> loopConditionUseNames;
    // Borrow ids of the capture tokens each closure expression
    // currently being checked acquired, one frame per closure.
    // A binding/assignment whose value creates the closure tags
    // those tokens with its own binding key, which is what
    // makes the closure binding the borrow carrier. The frame
    // records borrow vs `move` captures: a borrow-capture
    // literal consumed transiently by a call (immediate call,
    // argument to a call whose result carries no borrow and
    // no closure) ends its capture borrow at that call, while
    // a `move` closure may be stored by the callee, so its
    // guard travels with the stored value instead.
    struct PendingClosureCaptureFrame {
        std::vector<size_t> borrowIds;
        bool isMove = false;
    };
    std::vector<PendingClosureCaptureFrame>
        pendingClosureCaptureFrames;
    // Maker/result aggregate transfer: moving a maker
    // binding into the same tuple/shape literal as a
    // derived closure that borrows its environment
    // (`val p = (m, f)`, `return Pair { m: m, f: f }`) is
    // a transfer of the environment alongside its
    // borrower, not a change or drop, so the move does
    // not conflict with the derived guard. The guard
    // tokens are saved here and adoptClosureValue
    // retargets their root to the adopting aggregate
    // (`aggregate:<carrier key>`), so separating the
    // pair afterwards (destructure, field extraction)
    // stays rejected by name and the source freezes
    // until the aggregate's last use.
    std::unordered_set<const Expr*> aggregateTransferIdents;
    std::vector<BorrowToken> pendingAggregateTransferTokens;
    // Self-referential guard paths adopted for a binding
    // whose tracked state does not exist yet (a maker
    // result binding): carrier key -> paths inside the
    // binding its stored closure may borrow. Applied by
    // defineTrackedVar once the binding identity exists.
    std::unordered_map<std::string,
                       std::set<std::vector<std::string>>>
        pendingSelfGuardPaths;
    // Self-store guard tokens retargeted by a whole-root
    // move into a binding whose tracked state does not
    // exist yet (`var h2 = h`): carrier key -> tokens
    // with root/slot/access paths already spelled for
    // the new root, identity filled by defineTrackedVar.
    std::unordered_map<std::string,
                       std::vector<BorrowToken>>
        pendingSelfGuardTokens;
    void markAggregateTransfers(
        const std::vector<Expr*>& elements);
    // Plain maker move (`val m2 = m` / `m2 = m`) or wrap
    // of a guarded heap-stable element into an aggregate
    // literal binding (`val holder = Some(m)`,
    // `Holder { m: m }`, `Anchor.new(m)`, `(m, 1)`,
    // `[m]`) while a derived result closure still
    // borrows the element: the move transfers the
    // element to the new binding exactly as the
    // aggregate transfer does, and the derived guard
    // retargets to that binding, so
    // consuming/assigning/returning it while the result
    // lives still conflicts and the source releases at
    // the result's last use. A target in a narrower
    // scope than the carrier qualifies only outside a
    // loop, with exitScope rejecting a carrier used
    // after the target drops. Marked before the value
    // is checked (the consume conflict is exempted
    // through aggregateTransferIdents), applied once
    // the target binding state exists.
    struct PlainMakerTransfer {
        BorrowToken token;
        std::string targetName;
    };
    std::vector<PlainMakerTransfer>
        pendingPlainMakerTransfers;
    void markPlainMakerTransfer(Expr* value,
                                const std::string& targetName,
                                size_t targetDepth,
                                bool targetIsParameter);
    void applyPlainMakerTransfers(
        const std::string& targetName);
    // Sequential container store of a guarded element
    // (`makers.push(m)` before `f`'s last call, then
    // `results.push(f)`): the element is not dropped or
    // changed, it moves into a container, so each shared
    // guard token on the element retargets its root to
    // the container binding (see
    // BorrowToken::storedElementGuard) and the move
    // itself is exempted through
    // aggregateTransferIdents. Only a heap-stable element
    // type (Fn/Anchor/String/Vec/Queue/Map/Set/Arena)
    // whose move cannot stale a captured view and a
    // keeping store qualify: growth `push`/`alloc` keep
    // the element in the container outright, `try_push`
    // keeps it there or hands it back in the bound
    // result binding, and `Map.insert`/`replace` keep
    // it there and hand the replaced old element out
    // in the bound result, so the guard retargets to
    // both places (pendingBoundStoreTransfers, applied
    // when the result binding is defined). The
    // container is a proven local
    // place (an inner-scope container only outside a
    // loop, with exitScope rejecting a carrier used
    // after the container drops) or a direct parameter
    // container whose carrier provably does not escape
    // this frame; anything else keeps the conflict.
    void markStoredSiblingTransfer(CallExpr* call,
                                   Expr* arg);
    // Shared core of every keeping sibling store: the
    // guarded element `arg` moves into the place rooted
    // at `targetRoot` and stays there (or lands in the
    // bound result of `boundCall` when `boundResult`),
    // so its guards retarget to that root. Returns
    // false, changing nothing, when any guard or the
    // container shape does not qualify.
    bool retargetSiblingGuards(Expr* arg,
                               const IdentExpr* targetRoot,
                               bool boundResult,
                               const Expr* storeCall,
                               const void* exemptNode = nullptr);
    // Assign store of a guarded sibling into a place
    // whose old element is known harmless
    // (`makers[0] = m`, `bag.f = m`, `v[0] = m` through
    // a writable Span over a known local): the old
    // element drops nothing the carrier could borrow,
    // and the sibling stays in the container, so the
    // guard retargets exactly as a growth store's.
    // An unknown old element (a parameter container, a
    // replaced element) keeps the move conflict.
    bool markAssignSiblingTransfer(AssignStmt* assign);
    // The value itself is a known harmless element: a
    // non-capturing closure / scalar literal, or a
    // binding whose known-harmless places name the
    // whole value. Anything else is unknown.
    bool valueKnownHarmless(const Expr* value) const;
    // A growth store (`push`/`try_push`/`alloc`/
    // `try_alloc`, Map/Set `insert`, `replace`) into a
    // known place: existing element places survive
    // (growth drops nothing), the every-element `[]`
    // proof survives only when the stored element is
    // known harmless, and an argument/receiver
    // evaluation that may call user code ends the
    // whole proof exactly as any other mutating call.
    void recordGrowthStoreHarmless(CallExpr* call);
    // A write-through assign through a carrier binding
    // (`g = value` from `try_get_mut`/`get_mut`) ends
    // the ultimate place's known-harmless proof for
    // the replaced element, unless the new value is
    // itself known harmless.
    void eraseHarmlessCarrierAssignPlace(
        AssignStmt* assign);
    // Helper store of a guarded sibling: a local
    // callee whose body provably stores the argument
    // into a `ref mut` parameter place (or its own
    // field) by a keeping growth store and never
    // drops, extracts, or escapes it (`stash(m, ref
    // mut makers)`), so the guard retargets to the
    // caller's container place. A helper that may
    // pop/drop/return the element, a conditional
    // store, and an imported/dispatch callee with no
    // body proof keep the move conflict.
    void markHelperSiblingTransfer(CallExpr* call,
                                   Expr* arg);
    // Known-harmless places of a literal value (see
    // TrackedVar::knownHarmlessPlaces), or nullopt
    // when the value's elements are not all known.
    std::optional<std::set<std::vector<std::string>>>
    knownHarmlessPlacesOf(const Expr* value) const;
    struct BoundStoreTransfer {
        const Expr* call = nullptr;
        std::vector<BorrowToken> guards;
    };
    std::vector<BoundStoreTransfer> pendingBoundStoreTransfers;
    void applyBoundStoreTransfers(const Expr* value,
                               const std::string& targetName);
    // The bound-result store call (`try_push`,
    // `Map.insert`, `replace`) whose result the
    // enclosing bind/assign directly binds, set only
    // while that value is checked: a sibling store of
    // that family qualifies only there, where the
    // handed-back element lands in a named binding the
    // guard can retarget to. A pick scrutinee, return,
    // or nested temporary keeps the ordinary move
    // conflict.
    const Expr* expectedBoundStoreCall = nullptr;
    // >0 while acquiring the deferred receiver borrow of
    // a growth store (`push`/`alloc`): that borrow is
    // exempt from stored-element guards on the receiver
    // (growth copies element headers, drops nothing),
    // never from a real view/Span borrow.
    int growthStoreDepth = 0;
    // Borrow ids of stored-element guards retargeted
    // to a container by a bound-result store
    // (`Map.insert`/`replace`) whose deferred receiver
    // borrow has not been acquired yet: that receiver
    // borrow is exempt from exactly those guards (the
    // store keeps the element and hands the old one
    // to the bound result the guard also retargets
    // to), never from a guard an earlier store left
    // on the container. Cleared when the enclosing
    // call finishes acquiring its receiver.
    std::unordered_set<size_t> boundStoreGuardExemptIds;
    // Keeping stores whose element guard retargeted to
    // the container, keyed by (call, element identity,
    // container identity): the plain-`fn` provenance
    // pair check for that call must not re-report the
    // alias the retarget already decided exactly (the
    // element is stored, not changed or dropped).
    std::set<std::tuple<const Expr*, std::string,
                        std::string>>
        storedSiblingExemptions;
    // Stored-element guards retargeted by an assign or
    // helper store, keyed by (store node, borrow id):
    // that very store (the assign's place mutation, the
    // `ref mut` container argument) must not conflict
    // with the guard it just retargeted to the
    // container, exactly as a growth store's receiver
    // borrow does not. Keyed to the one AST node, so a
    // later change or drop of the container still
    // conflicts with the guard.
    std::set<std::pair<const void*, size_t>>
        siblingStoreGuardExemptions;
    // A known-harmless assign store (`bag.g = n` after
    // `bag.f = m`) and the stored-element guard ids
    // already on its root when the store was marked:
    // adopting the stored value clones its guard onto
    // the root after marking, and that clone (a guard
    // id absent from this set, for this assign node
    // only) must not conflict with the very store that
    // created it -- the replaced element is the known
    // harmless literal, exactly the disjoint-place
    // argument the pre-existing guards are exempt by.
    // Re-marking the same assign (a loop second pass
    // where the place is no longer harmless) erases
    // the entry, so a stale proof never exempts.
    std::unordered_map<const void*,
                       std::unordered_set<size_t>>
        harmlessAssignPreexistingGuards;
    // Proven-independent tuple elements (see
    // TrackedVar::provenIndependentTuple): a literal
    // whose elements do not derive from or share a
    // sibling, a call to a local declaration (or a
    // recorded closure literal) whose every return path
    // yields such a tuple, a proven tuple binding, or a
    // branch merge of those.
    bool tupleValueProvenIndependent(const Expr* value) const;
    bool tupleElementsProvenIndependent(
        const std::vector<Expr*>& elements) const;
    bool callReturnsProvenIndependentTuple(
        const CallExpr* call) const;
    // Every return path of this body yields a tuple
    // whose closure elements are proven independent
    // (relations tracked through local bindings; a
    // forwarding call recurses into its local body,
    // `visited` breaks recursion conservatively).
    bool tupleReturnBodyProvenIndependent(
        const std::vector<std::string>& params,
        const Expr* bodyExpr, const BlockStmt* bodyBlock,
        std::set<std::string>& visited) const;
    // Closure literals bound in this body whose result
    // tuple is proven independent, by name; any other
    // definition of the name poisons the entry.
    std::unordered_map<std::string, bool>
        closurePairIndependentByName;
    void recordClosurePairIndependent(
        const std::string& name, const Expr* value);
    // Proven writable plain-`Span` returns (see
    // FunctionSignature::viewReturnProvenWritableSpan):
    // a call to a local declaration whose every return
    // path derives the Span from a unique mutable
    // source, an imported declaration whose exported
    // signature carries the proof, or a recorded closure
    // literal with the same body proof, or a contract
    // dispatch spelled `-> ref mut Span[T]`
    // (2026-12-27, option A), whose implementations
    // owe exactly that body proof. A shared-source
    // Span, a plain contract dispatch, and a foreign
    // call stay unproven and read-only.
    bool callReturnsProvenWritableSpan(
        const CallExpr* call) const;
    bool spanReturnBodyProvenWritable(
        const std::vector<
            std::pair<std::string, std::string>>& params,
        const Expr* bodyExpr, const BlockStmt* bodyBlock,
        std::set<std::string>& visited) const;
    // Identities of local declarations proven above,
    // computed once per module so the last-use walker
    // tracks a writable-Span successor alias exactly as
    // the checker tags its guard.
    std::unordered_set<std::string>
        writableSpanIdentities;
    void computeWritableSpanIdentities();
    std::unordered_map<std::string, bool>
        closureWritableSpanByName;
    void recordClosureWritableSpan(
        const std::string& name, const Expr* value);
    // Whether this expression's plain-Span value is
    // proven writable at this point (see
    // TrackedVar::provenWritableSpan).
    bool exprProvenWritableSpan(const Expr* expr) const;
    // Recursion guard for the writable-Span body proof
    // (a forwarding declaration that calls itself is
    // unproven on the recursive path).
    mutable std::set<std::string>
        writableSpanAnalysisStack;
    void markSelfGuardedTransfer(
        Expr* value,
        const std::string& adoptedCarrierKey = {});
    bool consumeAggregateTransfer(const Expr* ident);
    // Stamp a fn-deep aggregate binding with a self guard
    // (`envguard:<key>`, plus `aggregate:<key>` for a
    // tuple with two closure elements): extracting a
    // closure element copies its handle while the
    // environment stays owned by the aggregate, so
    // transferring the copy out (consume/return/store)
    // would drop the environment under the aggregate.
    void stampAggregateEnvGuard(const std::string& name,
                                const std::string& key,
                                const ResolvedType& type);
    // >0 while checking a value transferred directly to a
    // call argument / return / assignment target, where a
    // closure field/index extraction copy must not escape
    // its aggregate.
    int fnExtractionTransferDepth = 0;
    void rejectFnExtractionTransfer(const Expr* expr,
                                    const Expr* object);
    // Source borrow ids whose closure-capture clone guard has
    // ended (transient call consumption, carrier rebind kill,
    // scope-exit release). A carrier captured by a closure
    // keeps its own token for direct uses; once every clone
    // guarding the closure's life has ended -- or a clone is
    // still active and guards the owner itself -- the
    // carrier's token may release at its direct last use
    // instead of staying lexical for the whole scope.
    std::unordered_set<size_t> endedCaptureSourceIds;
    // What is proven about the owned environment a closure
    // carrier binding may hold, by backend binding key. A
    // borrow/static/plain/carrier-only literal proves no
    // owned environment, so a call result does not root at
    // the closure slot and rebinding it stays legal; a move
    // capture of owned storage may return a view into the
    // environment, so the result also borrows the slot
    // itself. Parameters, payloads, and fields are Unknown:
    // the slot root is added conservatively in acquire, but
    // the candidate set stays unproven for merges. Updates
    // are monotonic (a rebind never proves a slot that may
    // have held an owned environment on another path).
    enum class ClosureEnvKnowledge {
        Unknown,
        ProvenNoEnv,
        ProvenEnvMay,
    };
    std::unordered_map<std::string, ClosureEnvKnowledge>
        closureEnvKnowledgeByKey;
    ClosureEnvKnowledge closureEnvKnowledgeOf(
        const Expr* expr) const;
    // Static Pool claims a closure binding's call result is
    // proven to carry, by binding key: the literal's every
    // return path forwards a claim of a named static root
    // (`|| claim()`), so a call result guards that root
    // exactly as a direct `claim()` result does. Provenance
    // that cannot be proven this way is never guessed: the
    // binding key lands in the unknown set instead and its
    // call results keep unknown provenance (a `fn`
    // parameter, a literal returning a capture/parameter
    // view, a rebind from an unproven source).
    std::unordered_map<std::string, std::vector<BorrowToken>>
        closureReturnClaimsByKey;
    std::unordered_set<std::string> closureReturnClaimUnknownKeys;
    std::optional<std::vector<BorrowToken>>
    closureReturnStaticClaims(const Expr* source) const;
    // Per-declaration summaries of this module, computed
    // by a fixpoint over the bodies before checking, and
    // the declarations themselves for instantiation
    // rechecks (a callee whose `fn` parameter is handed a
    // proven claiming closure is rechecked with that
    // summary seeded, so two live claims through the
    // parameter conflict at `check`).
    std::unordered_map<std::string, FnClaimSummary>
        fnClaimSummaries;
    // Per-declaration claim event summary: what calling
    // the declaration claims at depth 1, symbolic in
    // its inputs (concrete roots, parameter
    // dependencies with recorded invocation arguments,
    // bound-dispatch terms). Composing it at a call
    // site is what makes a closure whose body calls a
    // helper that invokes a parameter closure
    // (`|| apply(|| claim_len())`) name the root in
    // its own summary instead of proving no claim.
    std::unordered_map<std::string, FnClaimSummary>
        fnClaimEventSummaries;
    std::unordered_map<
        std::string, std::map<size_t, FnClaimSummary>>
        fnStoreClaimSummaries;
    std::unordered_map<std::string, FnDecl*>
        fnDeclsByIdentity;
    // Binding summaries by backend binding key (a place
    // summary keys on root key + "|" + path), by name for
    // the function being checked (parameters have no
    // binding key), and the seed a recheck hands the next
    // checkFnDecl.
    std::unordered_map<std::string, FnClaimSummary>
        claimSummaryByKey;
    std::unordered_set<std::string> claimSummaryUnknownKeys;
    std::unordered_map<std::string, FnClaimSummary>
        claimSummaryByName;
    // Pre-store receiver summary of an `insert`/`replace`
    // call in the borrow-check walk: the old value it
    // hands back claims what the container held before
    // the store, not the union with the new element.
    std::unordered_map<const CallExpr*, FnClaimSummary>
        claimOldValueSummary;
    std::unordered_map<std::string, FnClaimSummary>
        pendingParamClaimSeed;
    // Static roots each parameter's actual argument
    // already holds claimed (a `pool.take()` handle, a
    // `claim()` result, a carrier of one), seeded by a
    // recheck as a guard token on that parameter: a
    // claim through another parameter (or a direct
    // take) while the handle parameter is still live
    // then conflicts at `check`, and a claim after the
    // handle's last use releases exactly as a local
    // handle's does.
    std::unordered_map<std::string, std::set<std::string>>
        pendingParamHeldClaimSeed;
    std::unordered_set<std::string> claimRecheckVisited;
    // Declarations whose body may claim a static root
    // (directly, through a parameter closure, or through
    // a bound dispatch): a generic instantiation or a
    // call while the caller holds a claim live rechecks
    // exactly those bodies, never every generic call.
    std::unordered_set<std::string> fnMayClaim;
    // Concrete static roots each local declaration may
    // claim when called, whatever its return type: a
    // scalar-returning claimer (`claim_len()`) claims
    // exactly as a handle-returning one does, and a
    // closure whose body calls it inherits the root at
    // depth 1 in its summary. Fixpoint beside fnMayClaim.
    std::unordered_map<std::string, std::set<std::string>>
        fnClaimRoots;
    std::unordered_set<std::string> fnClaimRootsUnknown;
    // Seeds a recheck hands the next checkFnDecl: the
    // concrete type bindings of a generic instantiation
    // (so a bound dispatch in the body resolves to the
    // one admitted implementation) and the static roots
    // the caller already holds live (so a claim inside
    // the callee conflicts with them at `check`).
    std::unordered_map<std::string, ResolvedType>
        pendingTypeBindingSeed;
    std::unordered_map<std::string, ResolvedType>
        claimTypeBindings;
    std::set<std::string> pendingLiveClaimRoots;
    // Implicit fn provenance through a plain `fn`
    // parameter (integration batch 34): when one call
    // input carries a closure borrowing an owner another
    // input may change, the alias is recorded before the
    // arguments evaluate. Borrow conflicts that only
    // restate that alias (the `ref mut` place against the
    // closure's guard token, the shared source place
    // against the `ref mut` place) are deferred to the
    // pair check after the call, which rechecks a local
    // callee body with the alias seeded as a guard token
    // (exact last-use/branch/field behavior), applies an
    // imported callee's proven conflict pairs, and
    // rejects conservatively when neither is available.
    // A mutation during argument evaluation is never
    // deferred: only the two borrow acquisitions above.
    struct ProvParamAlias {
        // Candidate owner token of the source input.
        BorrowToken candidate;
        // Place token of the changeable input.
        BorrowToken mutatedPlace;
        size_t sourceInput = 0;
        size_t mutatedInput = 0;
    };
    std::vector<std::vector<ProvParamAlias>> provParamDeferStack;
    // Seed a pair recheck hands the next checkFnDecl: the
    // source parameter guards the mutated parameter's
    // owner at the relative path, exactly as if the
    // closure had captured that place in this frame.
    struct ProvParamSeed {
        std::string sourceParam;
        std::string mutatedParam;
        std::vector<std::string> relativePath;
        ResolvedType sourceType;
        ResolvedType mutatedType;
        bool mutatedOwned = false;
        // The caller uses the source value after the
        // call: any change of the owner inside the body
        // conflicts, even after the body's last use.
        bool mutationAny = false;
    };
    std::optional<ProvParamSeed> pendingProvParamSeed;
    // The seed active in the body being checked, for the
    // owned-parameter drop-escape check at frame exit.
    std::optional<ProvParamSeed> activeProvParamSeed;
    std::string activeProvParamCarrierKey;
    size_t activeProvParamSeedBorrowId = 0;
    std::unordered_set<std::string> provParamRecheckVisited;
    size_t provParamRecheckCount = 0;
    FnClaimSummary claimSummaryOf(const Expr* expr) const;
    FnClaimSummary claimSummaryIn(const Expr* expr,
                                  const ClaimEnv& env,
                                  size_t depth) const;
    std::optional<std::set<std::string>> viewClaimsIn(
        const Expr* expr, const ClaimEnv& env,
        size_t depth) const;
    void claimEnvBlock(const BlockStmt* block, ClaimEnv& env,
                       std::vector<FnClaimSummary>& returns,
                       size_t depth,
                       bool closureReturns = false,
                       bool tailIsReturn = true) const;
    // Record builtin container stores (`push`/`insert`/
    // `alloc`/`replace` and their `try_` forms) anywhere
    // inside an expression into the receiver place's env
    // summary, under the element path: a maker that
    // builds a Queue/Vec/Map/Pool by storing a claiming
    // closure and returns the container exports the
    // element claim, exactly as a literal does.
    void claimEnvStoresIn(const Expr* expr, ClaimEnv& env,
                          size_t depth) const;
    // The same store recording for the borrow-check walk:
    // union the stored summary into the receiver root
    // binding's recorded summary at its place path, so a
    // later extraction from that binding stamps the root.
    void recordClaimContainerStore(const CallExpr* call);
    // A helper storing a maker into a `ref mut` container
    // input: union its proven store claim summary into
    // the caller's container place, so extraction from
    // that container stamps the root exactly as a direct
    // push does.
    void recordCallStoreClaimEffects(const CallExpr* call);
    std::optional<std::map<size_t, FnClaimSummary>>
    storeClaimSummariesForSignature(
        const FunctionSignature* sig) const;
    // Summary of the claim obtaining `expr`'s value
    // makes, spelled at depth 1: the summary a closure
    // returning this value carries. Concrete roots, a
    // parameter dependency when the claim flows through
    // an input closure, and dispatch terms all travel;
    // unknown provenance poisons.
    FnClaimSummary claimEventSummaryIn(
        const Expr* expr, const ClaimEnv& env,
        size_t depth) const;
    // Claim event of the implicit invocation this
    // expression itself performs, if any: a custom
    // operator method (`a + b`, `a == b`, `a < b`),
    // the Show conversion of an f-string part, the
    // Hash/Equal calls a Set/Map literal or a
    // Set/Map search/store builtin makes on its key
    // type, and a derived/builtin `show`/`hash`/
    // `equal` call. Subexpression events are not
    // included; walkers union those separately.
    // Integrasi44 audit: these sites claimed a static
    // Pool beside a live handle and panicked
    // `already taken`, because only explicit calls
    // carried a claim event.
    FnClaimSummary implicitClaimEventSummaryIn(
        const Expr* expr, const ClaimEnv& env,
        size_t depth) const;
    // Reject an implicit invocation (above) whose
    // resolved claim roots collide with a claim the
    // caller already holds live across it, exactly
    // as a closure/bound-dispatch call is rejected.
    void checkImplicitClaimExpr(
        Expr* expr,
        const std::vector<const Expr*>& inputs);
    // Exclusive root tokens for the claim obtaining
    // `expr`'s value makes, resolved at this
    // instantiation: a bound dispatch whose admitted
    // implementation claims a static Pool stamps that
    // root on the result exactly as a direct claim
    // does, instead of proving no owner from the
    // contract signature alone.
    std::vector<BorrowToken> claimEventStaticTokens(
        const Expr* expr) const;
    // The summary a call to this signature returns:
    // the local fixpoint's, or the nested summary an
    // imported signature carries from its export walk.
    std::optional<FnClaimSummary> claimSummaryForSignature(
        const FunctionSignature* sig) const;
    std::vector<FnClaimSummary> claimCallInputs(
        const CallExpr* call,
        const std::optional<MethodSignature>& methodSignature,
        const ClaimEnv& env, size_t depth) const;
    // Resolve bound-dispatch terms in a summary to the
    // one admitted implementation's summary at this
    // instantiation. A term whose receiver is still
    // generic stays symbolic; a concrete receiver with
    // no unique proven implementation poisons the
    // summary instead of guessing a root.
    FnClaimSummary resolveClaimDispatches(
        FnClaimSummary summary, int depth = 0) const;
    // Type bindings of one call, from the signature's
    // parameter/receiver patterns against the actual
    // argument types (explicit type arguments first).
    std::unordered_map<std::string, ResolvedType>
    claimCallTypeBindings(
        const CallExpr* call, const FunctionSignature* sig,
        const std::optional<MethodSignature>& methodSignature)
        const;
    void recordClaimSummary(const std::string& key,
                            const std::string& name,
                            const FnClaimSummary& summary);
    void computeFnClaimSummaries(ModuleDecl* module);
    // Static roots the value of `expr` already holds
    // claimed when it is handed over: a take handle, a
    // claim-function result, a carrier/container of
    // one, a binding guarding one. A claiming closure
    // value holds nothing yet (its claim happens when
    // called), so it contributes no root here.
    std::set<std::string> heldClaimRootsOf(
        const Expr* expr) const;
    // Static roots the caller holds live across this
    // call, excluding a root whose only live token is
    // the carrier of an argument binding at its last
    // use in this call: that claim moves into the
    // callee as the parameter's held claim, whose
    // liveness inside the body decides, instead of
    // staying live for the whole call by fiat.
    std::set<std::string> liveClaimRootsForCall(
        const CallExpr* call,
        const std::vector<const Expr*>& inputs) const;
    void maybeRecheckClaimInstantiation(
        CallExpr* call, const FunctionSignature* signature,
        const std::optional<MethodSignature>& methodSignature);
    // An imported callee's claim effects (its body is in
    // another module, so no recheck is possible): two
    // simultaneously live claims of one root inside it,
    // or one claim while the caller holds that root
    // live, reject CAT0202 at the call.
    void checkClosureClaimCall(CallExpr* call);
    void checkClaimEffects(
        CallExpr* call, const FunctionSignature* signature,
        const std::optional<MethodSignature>& methodSignature);
    // Plain-`fn` parameter provenance pairs
    // (ownership_provparam.cpp): record the alias inputs
    // of one call before its arguments evaluate (the
    // returned frame is pushed for deferral and handed
    // back to the pair check), decide every alias after
    // the call, and answer whether one borrow conflict
    // is exactly a deferred alias restated.
    struct ProvParamCallFrame {
        std::vector<ProvParamAlias> aliases;
        std::vector<Expr*> inputs;
        std::vector<ResolvedType> inputTypes;
        std::vector<ResolvedType> paramTypes;
        bool isMethod = false;
    };
    ProvParamCallFrame provParamScanCall(
        CallExpr* call, const FunctionSignature* signature,
        const std::optional<MethodSignature>& methodSignature);
    ProvParamCallFrame provParamScanClosureCall(CallExpr* call);
    ProvParamCallFrame provParamScanBinary(BinaryExpr* binary);
    void provParamCheckCall(
        CallExpr* call, const FunctionSignature* signature,
        const std::optional<MethodSignature>& methodSignature,
        const ProvParamCallFrame& frame);
    void provParamCheckClosureCall(
        CallExpr* call, const ProvParamCallFrame& frame);
    void provParamCheckBinary(
        BinaryExpr* binary, const ProvParamCallFrame& frame);
    bool provParamDeferConflict(const BorrowToken& requested,
                                const BorrowToken& active) const;
    bool provParamDeferMove(
        const std::string& rootName,
        const std::string& rootIdentity,
        const BorrowTokenList& activeBorrows) const;
    // Candidate owners of a closure literal: its carrier
    // captures plus the owners its returned value may
    // borrow (a maker literal `move || make_len(ref
    // text)` carries `text` provenance at depth two).
    std::optional<std::vector<BorrowToken>>
    closureLiteralCandidates(ClosureExpr* closure, int depth) const;
    // Seed the active pair alias into the parameters of
    // the body checkFnDecl just entered, and check the
    // owned-parameter drop against an escaping source
    // before the frame exits.
    void provParamSeedParameters(FnDecl* fn);
    void provParamCheckFrameExit(FnDecl* fn);
    bool provParamRecheck(
        FnDecl* callee, const FunctionSignature* sig,
        const ProvParamAlias& alias,
        const ProvParamCallFrame& frame,
        const std::unordered_map<std::string, ResolvedType>&
            bindings,
        bool mutationAny = false);
    bool provParamSummaryConflict(
        const FunctionSignature* sig,
        const ProvParamAlias& alias,
        bool sourceUsedAfter = false) const;
    bool provParamSourceUsedAfter(
        const AstNode* call,
        const ProvParamCallFrame& frame,
        const ProvParamAlias& alias) const;
    // Capture tokens whose owner binding left its scope before
    // any carrier adopted the closure (a branch-local owner
    // whose container value flows out of an `if`/`pick`
    // expression): the token would vanish with the owner's
    // state, laundering the escape. Kept with the owner's
    // scope depth so the adopting binding's scope check and
    // the return check still see it.
    std::vector<std::pair<BorrowToken, size_t>> orphanedCaptureTokens;
    // Static Pool declarations of the module being checked, by
    // name. A static has no local binding, so each function
    // seeds a root state for it (outside every scope frame, so
    // no drop is ever scheduled for it): `pool.take()` then
    // mints a real `ref mut` borrow token rooted at the static,
    // and a second live handle conflicts at `check` exactly as
    // the MIR gate rejects it at build. Shadowing the name with
    // a parameter or local restores the seeded state on scope
    // exit through the usual previous-state record.
    std::unordered_map<std::string, ResolvedType> staticPoolTypes;
    // Module being checked, for static Pool root identities
    // (`static:<module>::<name>`): the same identity the
    // return-equation claim names, so a direct `take()` and
    // a forwarded claim of one root conflict, while two
    // modules' same-named statics stay distinct roots.
    std::string moduleName;
    size_t loopDepth = 0;
    // Depth inside a closure literal body being checked.
    // A static claim in the body happens at invocation,
    // not at creation, so a handle live in the outer
    // frame at creation does not seed the body's claim
    // rechecks: storing the claimer and dropping it
    // uncalled (`alloc` then `reset`), or calling it
    // after the handle's last use, is exact, and every
    // invocation site still checks the claim against
    // the roots live there.
    size_t closureBodyDepth = 0;
    // Depth inside a branch a literal condition proves
    // dead (`if false { ... }`, `loop false { ... }`).
    // Only a reserved destination-place conflict is
    // suppressed there: the reservation exists for the
    // store after the value, and a mutation on a path that
    // never runs cannot invalidate its address, so the
    // dead-branch form stays legal exactly as the last-use
    // release proof already treats it. Every other borrow
    // conflict in a dead branch still reports, as before.
    size_t deadBranchDepth = 0;
    // The synthetic capture-use expression has no AST node MIR
    // lowering could key a flag clear on; the closure expression
    // itself carries that record instead.
    bool inSyntheticCaptureCheck = false;

    void reportError(const std::string& msg);
    void reportError(const SourceSpan& span, const std::string& msg);
    // Explicit-code form for the contract obligations
    // ownership proves (the `ref mut Span[T]` contract
    // derivation is a contract mismatch, CAT0109, not a
    // borrow conflict guessed from the message text).
    void reportError(const SourceSpan& span, const std::string& msg,
                     const std::string& code);
    void reportError(const AstNode* node, const std::string& msg);
    void reportError(const SourceSpan& span, const std::string& msg, const std::string& primaryLabel, const std::vector<DiagnosticLabel>& secondaryLabels);
    std::optional<SourceSpan> borrowOrigin(const BorrowToken& token) const;
    void checkDecl(Decl* decl);
    void checkFnDecl(FnDecl* fn);
    void checkStmt(Stmt* stmt);
    // Collect lastUseByName / closureMentionedNames for one
    // function body (ownership_liveness.cpp).
    void collectLastUses(const BlockStmt* body);
    // Release lexical borrows whose carrier binding has no use
    // at or after `stmt`, or that no structured path from
    // `stmt` reads again before a rebind/define kill of the
    // exact binding (borrow spec is dataflow; the lexical
    // scope end is only the fallback). Conservative guards:
    // closure-mentioned names whose capture clone neither
    // guards the owner nor has ended, carriers defined outside the
    // current repeating body, and tokens shared with another
    // live binding (pick/try carrier inheritance) never release
    // early. Branch joins union active borrows, so a release on
    // one path cannot hide a borrow still live on another.
    void releaseDeadLexicalBorrows(const Stmt* stmt);
    // Borrow-capture closure carriers (ownership_borrows.cpp):
    // tag the capture tokens created since `frameDepth` with
    // `carrierKey`; duplicate the capture tokens of every
    // closure binding mentioned in `source` onto `carrierKey`
    // (a copy or a call result that may return the closure);
    // drop every capture token tagged `carrierKey` (a rebind
    // kills the previous closure's captures).
    void tagPendingClosureCaptures(const std::string& carrierKey,
                                   size_t frameDepth);
    void duplicateClosureCaptureTokens(
        const Expr* source, const std::string& carrierKey,
        const std::string& carrierName = {});
    // Name the exact slot a just-stored closure landed
    // in on the guard tokens this store adopted
    // (`h.fs[0] = make(ref h.xs)`, `v[0] = ...` through
    // a Span over `h.fs`, `h.fs.push(...)`): tokens
    // newly tagged with the root carrier, guarding a
    // disjoint sibling path of the same root, become
    // self-guards with that slot, so the liveness
    // phase releases them after the slot's last use
    // (call-then-push in the same frame, exactly as a
    // summary `arm` store releases in the caller).
    // `beforeIds` are the borrow ids already tagged
    // with the carrier before this store: an older
    // guard may name a different slot and is never
    // retagged.
    void tagSelfGuardSlot(
        const std::string& rootName,
        const std::string& rootKey,
        const std::vector<std::string>& slot,
        const std::unordered_set<size_t>& beforeIds);
    std::unordered_set<size_t> carrierTokenIds(
        const std::string& carrierKey) const;
    // The tracked local owned roots a store successor place
    // ultimately writes into, as (binding key, name) pairs:
    // the root itself for an owned place, or every owned
    // root a `ref mut` alias binding may point at (a direct
    // borrow, an alias of an alias, a branch alias naming
    // two containers), resolved through the alias's active
    // `ref mut` tokens. Empty when any possible target is a
    // parameter/static/unknown place this frame cannot
    // release a guard on, so the store stays escaping.
    std::vector<std::pair<std::string, std::string>>
    successorUltimateRoots(const IdentExpr* rootIdent) const;
    // The same ultimate roots with the claim place path
    // of the successor inside each root (`.fs`, `[]`):
    // a store through a Span/get_mut carrier lands at
    // that place of the ultimate container, and
    // recording its claim summary at the carrier (or
    // at the root with no path) lost/misplaced it so
    // extraction through the container never saw it
    // (integrasi43 audit).
    std::vector<std::tuple<std::string, std::string,
                           std::string>>
    successorUltimatePlaces(const IdentExpr* rootIdent) const;
    void releaseClosureCaptureTokens(const std::string& carrierKey);
    // Record the source ids a set of ending capture tokens
    // was cloned from, so last-use release can tell the
    // captured carrier's own token is no longer the only
    // guard on its owner.
    void noteCaptureTokensEnded(
        const std::vector<BorrowToken>& tokens);
    // End the capture borrows of borrow-capture closure
    // literals created since `frameDepth`: the call that
    // consumed them transiently has finished and its result
    // carries no borrow and no closure, so no later call can
    // read through their captures. `move` frames stay: the
    // callee may have stored that closure.
    void releaseTransientBorrowCaptures(size_t frameDepth);
    // One binding/assignment receiving a closure value: clone
    // the source closure bindings' capture tokens, kill the
    // carrier's previous captures (a rebind), then tag the
    // captures a closure literal in the value created. Cloning
    // before the kill keeps `f = stash(f)` guarded.
    // True when a capture token's root is a parameter or a
    // static claim: implicit fn provenance from that source
    // may cross the frame (ratified design decision, 2026-12-26), and the
    // caller guards the owner while the closure lives.
    bool tokenRootIsParameterOrStatic(
        const BorrowToken& token) const;
    // Conflict wording: when the live borrow guards a
    // closure (implicit fn provenance), the diagnostic is
    // the CAT0202 borrow-conflict family with the
    // owning-capture tutor, whatever the action was.
    std::string ownerConflictMessage(
        std::string_view ownerName, const BorrowToken& token,
        std::string_view action) const;
    std::string pathConflictMessage(
        std::string_view target,
        const BorrowToken& token) const;
    void adoptClosureValue(const Expr* source,
                           const std::string& carrierKey,
                           size_t frameDepth,
                           const std::string& carrierName = {});
    // True when a value of this type may hold a closure anywhere
    // inside it, following shape fields and choice payloads as
    // well as type parameters (`Holder`, `Maybe[fn(..)]`,
    // `Array[fn(..), 1]`, a user choice with an `fn` payload).
    bool typeContainsFnDeep(const ResolvedType& type) const;
    // Fn-deep, or a generic parameter anywhere in the
    // type arguments: `Bag[T]`/`Vec[T]`/`Maybe[T]` may
    // hold a claimer at instantiation even though no
    // concrete `fn` is spelled (integrasi42 audit).
    bool typeMayCarryClaim(const ResolvedType& type) const;
    bool typeContainsFnDeep(
        const SharedResolvedType& type) const;
    // Check/build parity for closure escape (audit 2026-12-23):
    // a borrow-capture closure adopted by a binding declared in
    // an outer scope than a captured owner may be called after
    // that owner drops, which the MIR gate rejects at build as
    // drop-while-borrowed. The same proof at `check`: every
    // capture token tagged `carrierKey` whose owner binding
    // sits deeper than `targetDepth` is an escape. A container
    // binding (`Maybe[fn(..)]`, `Array[fn(..), 1]`, a choice or
    // shape holding the closure) is a carrier exactly like a
    // plain `fn` binding, so the wrapper cannot launder it.
    // `targetEscapesFrame`: the receiving place is rooted at
    // a parameter, so the closure leaves this frame with the
    // caller: any capture token viewing an owner (a local
    // carrier's owner, or a parameter carrier itself) is an
    // escape, whatever the scope depths say. A static Pool
    // claim token is exempt: the static outlives every frame.
    void checkClosureCarrierScope(const AstNode* node,
                                  const std::string& carrierKey,
                                  size_t targetDepth,
                                  const std::string& targetName,
                                  bool targetEscapesFrame = false);
    // Returning a value that holds a borrow-capture closure
    // (directly, in a container, or through a call that hands
    // it back, generic identity included) escapes every
    // capture: the closure environment lives in this frame.
    // `frameDepth` is the pending-capture depth recorded
    // before the returned value was checked, so captures a
    // closure literal inside it created are seen even though
    // no binding adopted them; captures of a carrier the value
    // mentions are seen through its tagged tokens. A `move`
    // or non-capturing closure holds no capture token and
    // returns freely.
    void checkReturnClosureEscape(const AstNode* node, const Expr* value,
                                  size_t frameDepth);
    // A carrier value whose proven may-set names several
    // owners (a branch merge of views from different owners,
    // an unproven call whose borrow-typed inputs name
    // several owners, a copy of such a carrier) borrows every
    // candidate: acquire one token per candidate root, tagged
    // with the carrier key so last-use release and scope exit
    // drop them together; the first acquired token is the
    // carrier's lexical borrow. Mutating or moving any
    // candidate owner while the carrier is live then conflicts
    // at `check`, as the MIR gate rejects at build. When the
    // may-set is not proven (a closure call through a fn
    // parameter), the legacy collection of every borrow-typed
    // input and capture root is the conservative fallback.
    // `checkScope` reports a candidate owner that dies before
    // `targetDepth` (a binding/assignment/try target); a
    // transient guard (call argument, pick scrutinee) passes
    // false because the value is consumed in this scope.
    std::vector<BorrowToken> acquireCarrierCandidateTokens(
        Expr* source, const ResolvedType& carrierType,
        const std::string& carrierKey, const AstNode* node,
        size_t targetDepth, bool checkScope);
    // True when receiving `source` as a carrier must acquire
    // the whole candidate may-set instead of the single
    // resolved token: an unproven call (its resolved token
    // may name the wrong input) or a proven may-set wider
    // than one owner.
    bool carrierNeedsCandidateTokens(Expr* source) const;
    // Release exactly the token with this borrow id on its
    // root (transient/scrutinee guards), never an equal token
    // another carrier holds.
    void releaseBorrowTokenById(const BorrowToken& token);
    // True when a call handing back a borrowed view has no
    // body-proven single source in this module: an external
    // (cross-module or contract) callee, whose signature source
    // is only the export summary's conservative derivation, or
    // a closure. Such a result may borrow the receiver and/or
    // any borrow-typed argument, so carrier bindings must take
    // the multi-candidate path above instead of the single
    // resolved token.
    bool callResultSourceUnproven(Expr* source) const;
    // How control can leave a loop/scan, for definite assignment:
    // MaySkipBody merges the zero-iteration path into the exit
    // state; StopOnlyExit (unconditional `loop`, `loop true`)
    // exits only through `stop`; BodyEdgesExit (scan over an
    // Array, which always has at least one element) exits
    // through the body's fallthrough/`skip`/`stop` edges, never
    // zero iterations; NeverEnter (`loop false`) keeps the
    // entry state.
    enum class LoopEntry { MaySkipBody, StopOnlyExit, BodyEdgesExit, NeverEnter };
    // Runs one loop/scan iteration, then re-validates it from the merged
    // back-edge state so a move in one iteration is caught when the next
    // iteration would reuse the value.
    void checkRepeatedBody(const std::function<void()>& runIteration,
                           LoopEntry entry = LoopEntry::MaySkipBody);
    void checkExpr(Expr* expr, bool isConsume);
    // Per-node-kind helpers split out of checkExpr (frame
    // size on deep chains; see ownership_expressions.cpp).
    void checkIfExpr(IfExpr* ifExpr, Expr* expr, bool isConsume);
    void checkPickExpr(PickExpr* pickExpr, Expr* expr, bool isConsume);
    void checkClosureExpr(ClosureExpr* closure, Expr* expr,
                          bool isConsume);
    void checkBinaryExpr(BinaryExpr* binary, Expr* expr,
                         bool isConsume);
    void checkCallExpr(CallExpr* call);
    void consumePatternSource(const Expr* expr);
    // Stored-element guards rooted at a pick/destructure
    // scrutinee (`pick holder { Some(m2) ... }` where
    // `holder` adopted a guarded sibling): consuming
    // the scrutinee transfers the element to the
    // payload binding, so the guard is saved here at
    // the consume and adopted (root retargeted) by
    // every payload binding the pattern registers;
    // consuming a payload before the carrier's last
    // use then conflicts exactly as consuming the
    // scrutinee would. Cleared when the pick/bind
    // statement finishes registering its branches.
    std::vector<BorrowToken> pendingPickStoredGuards;
    void adoptPendingPickStoredGuards(
        const std::string& targetName);
    // True when this pick branch actually moves/drops an
    // owned payload out of the scrutinee: a variant whose
    // payload contains owned storage, or a catch-all
    // wildcard whose remaining variants (those no earlier
    // branch covers) may carry owned storage. A
    // payload-less or plain-payload variant -- and a
    // wildcard left with only such variants, like `_`
    // after `Some(s)` on `Maybe[String]` -- leaves the
    // scrutinee value in place, so that branch starts from
    // the pre-pick state and a write-back in every
    // consuming branch makes the holder readable again
    // after the pick (integration batch 30 pick reinitialization,
    // wildcard form integration batch 32).
    bool pickBranchConsumesScrutinee(
        const std::vector<PickBranch>& branches, size_t branchIndex,
        const ResolvedType& pickedType);
    void registerTuplePatternBindings(const PickPattern* pattern, const ResolvedType& type);
    // Registers every binding in a pick pattern tree with its payload
    // type, recursing through nested variant and tuple patterns.
    // carrierBorrow, when set, is the borrow the picked value carries
    // (try_get's Result[ref T, ArenaError]); a branch binding of
    // borrow-carrier type inherits it as its lexical borrow. When
    // `borrowed` (the scrutinee is a `ref`/`ref mut` choice, or a
    // nested column under one), an owned-containing payload binds
    // as `ref payload` and a wildcard drops nothing: the owner
    // still holds the payload.
    void registerPickPatternBindings(
        const PickPattern* pattern, const ResolvedType& type, int depth = 0,
        bool dropFlatWildcards = true,
        const BorrowToken* carrierBorrow = nullptr,
        const std::string& scrutineeCarrierKey = {},
        bool borrowed = false,
        const FnClaimSummary* scrutineeSummary = nullptr,
        const std::string& summaryPath = {},
        bool scrutineeProvenWritableSpan = false);
    // True when any branch pattern binds a payload that borrows
    // the scrutinee's storage (an owned-containing payload bound
    // under a borrowed scrutinee, or a borrow-carrying payload):
    // the pick then needs a guard borrow on the owner for the
    // whole branch, so mutating the owner -- including through
    // the `ref mut` scrutinee itself -- conflicts while the
    // binding is live. Wildcard/plain-copy-only patterns need
    // no guard.
    bool pickBindsBorrowedPayload(
        const std::vector<PickBranch>& branches,
        const ResolvedType& pickedType);
    // Acquires the guard borrows for a borrowed-scrutinee pick
    // whose scrutinee is a named carrier (parameter, local view):
    // one read-only token per candidate owner the carrier may
    // borrow, nested under the carrier's own borrow, released by
    // the caller after the pick. Returns the acquired tokens;
    // `carrierBorrow` is updated to the guard when the named
    // carrier had no lexical token of its own (a parameter).
    std::vector<BorrowToken> acquirePickGuardBorrows(
        Expr* scrutinee, const std::string& scrutineeCarrierKey,
        std::optional<BorrowToken>& carrierBorrow);
    // True when a value of this type owns data anywhere inside it
    // (including a nested choice payload such as Maybe[String]).
    // Delegates to the one sema predicate.
    bool pickTypeContainsOwned(const ResolvedType& type, std::unordered_set<std::string>& visiting, int depth = 0);

    void enterScope(const BlockStmt* block = nullptr, ScopeKind kind = ScopeKind::Normal);
    void exitScope();
    void defineTrackedVar(const std::string& name, const TrackedVar& state);
    std::optional<std::pair<size_t, size_t>> findBindingPosition(std::string_view identity) const;
    bool borrowFitsBindingScope(const BorrowToken& token, const std::pair<size_t, size_t>& target) const;
    void recordDropBeforeStmt(
        const Stmt* stmt,
        const std::string& name,
        const ResolvedType& type,
        const std::string& bindingKey = {},
        bool conditional = false);
    void recordDropFlagClear(const Expr* expr, const std::string& name, const TrackedVar& state);
    std::vector<DropAction> collectUnwindDrops(std::optional<ScopeKind> stopAfterKind) const;
    // spanReceiver marks the transient receiver borrow of a builtin
    // `span()` call, the one receiver borrow that may reborrow from a
    // `ref mut` carrier instead of conflicting with it.
    void acquireView(Expr* expr, const ResolvedType& viewType, bool spanReceiver = false);
    void releaseView(Expr* expr, const ResolvedType& viewType, bool spanReceiver = false);
    // Method receiver reborrow: a receiver that is itself a borrow
    // carrier (`ref mut` binding, nested arena payload borrow) lends
    // its borrow to the call instead of conflicting with itself.
    void acquireReceiverView(Expr* expr, const ResolvedType& viewType);
    void releaseReceiverView(Expr* expr, const ResolvedType& viewType);
    bool branchLocalViewEscapes(Expr* expr, const ResolvedType& viewType, size_t branchScopeDepth) const;
    const FunctionSignature* resolveCallSignature(const Expr* callee) const;
    std::optional<MethodSignature> resolveMethodSignature(const Expr* callee) const;
    // The operator implementation a binary expression lowers
    // to (`a + b` is `Holder.add(ref a, ref b)`), or nullptr
    // for a plain arithmetic/comparison operator. A
    // borrow-carrying operator result has the same provenance
    // contract as the explicit method call.
    const FunctionSignature* resolveOperatorSignature(
        const BinaryExpr* binary) const;
    bool operatorResultSourceUnproven(Expr* source) const;
    std::optional<BorrowToken> resolveBorrowPath(Expr* expr) const;
    // True when the expression provably borrows no owner: a
    // string literal or static binding, a payload-less carrier
    // (`None`, `Fail(...)`), a carrier wrapping a static payload
    // (`Some("static")`), or an `if`/`pick` whose every branch
    // tail is one of those. Such a branch merges with a
    // view-carrying branch: the merged carrier may borrow the
    // view's owner, and only that owner.
    bool isStaticBorrowExpr(Expr* expr) const;
    // The variant name when `expr` constructs a tracked borrow
    // carrier (`Maybe[Span]`/`Maybe[Str]`/`Result[ref T,
    // ArenaError]`), else nullopt.
    std::optional<std::string> borrowCarrierVariant(const Expr* expr) const;
    // The proven may-set of owners `expr`'s carrier value may
    // borrow, or nullopt when it is not proven completely.
    // A payload-less/static carrier proves the empty set; a
    // binding/place, a carrier wrapping a proven payload, a
    // builtin or body-proven call proves its one owner; an
    // unproven call (contract/generic-bound method, export
    // summary the body walk could not prove, a local fn whose
    // returns merge parameter sources) proves the set of its
    // borrow-typed inputs -- the receiver only when it is
    // borrow-typed, each borrow/Fn-typed argument -- because
    // a safe body may only return a borrow of a borrow-typed
    // parameter/receiver or a static (the same candidate
    // argument the MIR gate stamps). Foreign and closure
    // results, and an unproven call with no borrow-typed
    // input at all, stay unknown and conservative.
    std::optional<std::vector<BorrowToken>> borrowCandidateSet(
        Expr* expr) const;
    // Place token for a storage-owner place (a Vec/Array/Map/
    // Set/Queue/Arena/Pool or shape value) whose fn payload
    // proved the empty capture set: a view derived from that
    // place borrows the place itself, so the empty closure
    // provenance must not leave the view guarding no owner.
    std::optional<BorrowToken> ownerPlaceToken(Expr* expr) const;
    // Provenance record for `expr`: the candidate may-set
    // above plus a representative token (the sole candidate,
    // or the legacy resolved token when the may-set is
    // wider/unknown; a receiving binding acquires every
    // candidate, not only this token).
    BorrowProvenance borrowProvenanceOf(Expr* expr) const;
    // Legacy exactness for merges that were already legal: a
    // binding/place, a carrier wrapping an exact payload, a
    // builtin or body-proven call, or a branch merge of
    // exact tails. An unproven call is not exact here even
    // when its candidate set names one owner; that merge is
    // admitted by the single-candidate union in the merge
    // checks; a wider proven may-set merges through the
    // candidate union and binds every candidate, while an
    // unknown may-set must not collapse to the one resolved
    // token and skip the multi-candidate guard.
    bool borrowProvenanceIsExact(Expr* expr) const;
    std::optional<std::string> resolveBorrowRootName(Expr* expr) const;
    // preserveSpanBorrowKind is set only for a binding initializer,
    // which moves the source Span binding: copying a Span that is
    // proven to be the unique mutable view keeps that proof on the
    // copy. Assignment does not move the source, so it must not
    // preserve the proof and alias two mutable views.
    std::optional<BorrowToken> resolveBorrowToken(
        Expr* expr, const ResolvedType& viewType, bool spanReceiver = false,
        bool preserveSpanBorrowKind = false) const;
    // Reports the repeatable-closure capture move error when `state`
    // is an owned closure capture; returns true when it fired.
    bool rejectCaptureMove(const AstNode* node, const std::string& name, const TrackedVar& state);
    // For a Span reborrow source: the source carrier's view kind and the
    // ancestor borrow ids a derived Span/`ref mut Span` is nested under.
    // `hasLexicalChain` is false for parameter carriers, which keep the
    // legacy untracked behavior.
    struct ReborrowSource {
        std::string viewKind;
        std::vector<size_t> ancestorIds;
        bool hasLexicalChain = false;
    };
    std::optional<ReborrowSource> resolveSpanReborrowSource(Expr* expr) const;
    bool acquireBorrowToken(const BorrowToken& token, const AstNode* node);
    void releaseBorrowToken(const BorrowToken& token);
    void releaseLexicalBorrow(TrackedVar& state);
    // A write through a borrow carrier (`cell = 5`, `cell += 1`)
    // keeps the carrier's lexical borrow live and conflicts with
    // every other active borrow of its root except the carrier's
    // own token and the ancestors it is nested under: while a
    // reborrow of the carrier is live, the parent is suspended.
    void checkWriteThroughCarrier(const AstNode* node, const TrackedVar& state);
    ResolvedType typeOfExpr(const Expr* expr) const;
    // Flow-current Fn category for a tracked slot: rebinding a
    // closure slot to a different literal replaces the category
    // tree (borrow View vs move Owned vs non-capturing Plain),
    // mirroring the sema category state, so a later consume
    // decision judges the literal the slot actually holds.
    void copyFnCategories(ResolvedType& target,
                          const ResolvedType& source) const;
    bool isTrackedOwned(const ResolvedType& type) const;
    bool shouldScheduleDrop(const TrackedVar& state) const;
    bool shouldScheduleConditionalDrop(const TrackedVar& state) const;
    void mergeTrackedState(TrackedVar& target, const TrackedVar& source) const;
    std::unordered_map<std::string, TrackedVar> retainExistingStates(
        const std::unordered_map<std::string, TrackedVar>& baseline,
        const std::unordered_map<std::string, TrackedVar>& current) const;
};

} // namespace claw::frontend
