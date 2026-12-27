#pragma once

#include <cstddef>
#include <cstdint>
#include <new>
#include <utility>

namespace claw::frontend::mir_analysis {

// Persistent (immutable, structurally shared) map from a
// dense slot id to a dataflow state value, as a hash-array
// mapped trie over the slot id's own bits (5 bits per
// level, so a few hundred slots are two levels deep).
//
// The MIR analyses keep one state per block and per edge
// and copy it on every transfer and join. With a slot
// vector that copy is O(slots) refcount bumps plus a
// present-list rebuild, and blocks and slots both grow
// with nesting depth, so carrier-per-level nesting was
// quadratic in depth in this gate alone. Here an update
// path-copies O(depth) trie nodes and shares every other
// subtree with the predecessor state; a union, subset
// test, or equality test between two states that share
// most subtrees prunes at pointer-equal subtrees and
// costs O(changed slots), not O(slots). The trie shape
// is a function of the key set alone (chunk = key bits
// at that level), so two states holding the same slots
// align chunk by chunk however they were built.
//
// Nodes are intrusively reference counted (plain, not
// atomic: the compiler checks run on one worker thread,
// as the claim environment that also uses this map
// already assumes) and a branch stores its children in
// the same allocation as the node header. The previous
// shared_ptr node plus a heap vector of shared_ptr
// children cost two allocations and up to 32 atomic
// refcount bumps for every path-copied branch, which at
// carrier-per-level nesting (one set per transfer, one
// transfer per worklist pop, pops growing with depth)
// was the HAMT floor under both the MIR gate and the
// claim environment.
//
// Values must be equality-comparable: a union whose
// combined value equals the left value keeps the left
// subtree (and, when nothing at all changed, the left
// map itself, so callers can detect a no-op join by
// identity). Iteration order is chunk order, not sorted
// by key; callers must not depend on it.
template <typename Value>
class PersistentStateMap {
    struct Node {
        mutable uint32_t refs = 1;
        bool leaf = false;
        uint32_t bitmap = 0;
        size_t key = 0;
        size_t size = 0;
        Value value{};
        // Branch children, popcount(bitmap) of them,
        // allocated in the same block as the header.
        Node* children[1];
    };

    static size_t childCount(const Node* node) {
        return static_cast<size_t>(
            __builtin_popcount(node->bitmap));
    }

    static void retain(const Node* node) {
        if (node) {
            ++node->refs;
        }
    }
    static void release(const Node* node) {
        if (!node || --node->refs != 0) {
            return;
        }
        Node* owned = const_cast<Node*>(node);
        if (!owned->leaf) {
            const size_t count = childCount(owned);
            for (size_t i = 0; i < count; ++i) {
                release(owned->children[i]);
            }
        }
        owned->value.~Value();
        ::operator delete(owned);
    }

    // Owning handle to a node; copying retains, moving
    // steals. Nodes are immutable once published, so
    // the handle only ever exposes them as const.
    class NodePtr {
        const Node* node_ = nullptr;

    public:
        NodePtr() = default;
        // Adopts a reference the caller already owns
        // (a fresh node's initial count, or one retained
        // for this handle).
        explicit NodePtr(const Node* node) : node_(node) {}
        static NodePtr retained(const Node* node) {
            retain(node);
            return NodePtr(node);
        }
        NodePtr(const NodePtr& other) : node_(other.node_) {
            retain(node_);
        }
        NodePtr(NodePtr&& other) noexcept
            : node_(other.node_) {
            other.node_ = nullptr;
        }
        NodePtr& operator=(const NodePtr& other) {
            if (node_ != other.node_) {
                retain(other.node_);
                release(node_);
                node_ = other.node_;
            }
            return *this;
        }
        NodePtr& operator=(NodePtr&& other) noexcept {
            if (this != &other) {
                release(node_);
                node_ = other.node_;
                other.node_ = nullptr;
            }
            return *this;
        }
        ~NodePtr() { release(node_); }

        const Node* get() const { return node_; }
        const Node* operator->() const { return node_; }
        explicit operator bool() const { return node_; }
        bool operator==(const NodePtr& other) const {
            return node_ == other.node_;
        }
        bool operator!=(const NodePtr& other) const {
            return node_ != other.node_;
        }
    };

    NodePtr root_;

    explicit PersistentStateMap(NodePtr root)
        : root_(std::move(root)) {}

    static size_t chunkOf(size_t key, unsigned shift) {
        return (key >> shift) & 31u;
    }

    static Node* allocateNode(size_t children) {
        const size_t extra =
            children > 1 ? (children - 1) * sizeof(Node*) : 0;
        void* memory = ::operator new(sizeof(Node) + extra);
        Node* node = new (memory) Node();
        return node;
    }

    static NodePtr makeLeaf(size_t key, Value value) {
        Node* node = allocateNode(0);
        node->leaf = true;
        node->key = key;
        node->size = 1;
        try {
            node->value = std::move(value);
        } catch (...) {
            release(node);
            throw;
        }
        return NodePtr(node);
    }

    // Branch over `count` already-retained children in
    // `children` (ownership of those references moves
    // into the node).
    static NodePtr makeBranch(uint32_t bitmap,
                              const Node* const* children,
                              size_t count) {
        Node* node = allocateNode(count);
        node->bitmap = bitmap;
        size_t total = 0;
        for (size_t i = 0; i < count; ++i) {
            node->children[i] = const_cast<Node*>(children[i]);
            total += children[i]->size;
        }
        node->size = total;
        return NodePtr(node);
    }

    // Branch holding two leaves whose keys first differ
    // at or below `shift`. Keys are distinct slot ids, so
    // some 5-bit chunk below the key width separates
    // them; the recursion is bounded by the key width.
    static NodePtr branchify(const NodePtr& a, const NodePtr& b,
                             unsigned shift) {
        const size_t chunkA = chunkOf(a->key, shift);
        const size_t chunkB = chunkOf(b->key, shift);
        if (chunkA == chunkB) {
            NodePtr child = branchify(a, b, shift + 5);
            const Node* children[1] = {child.get()};
            retain(child.get());
            return makeBranch(uint32_t{1} << chunkA, children,
                              1);
        }
        const uint32_t bitmap = (uint32_t{1} << chunkA) |
                                (uint32_t{1} << chunkB);
        const Node* children[2];
        if (chunkA < chunkB) {
            children[0] = a.get();
            children[1] = b.get();
        } else {
            children[0] = b.get();
            children[1] = a.get();
        }
        retain(children[0]);
        retain(children[1]);
        return makeBranch(bitmap, children, 2);
    }

    static NodePtr setRec(const NodePtr& node, size_t key,
                          const Value& value, unsigned shift) {
        if (!node) {
            return makeLeaf(key, value);
        }
        if (node->leaf) {
            if (node->key == key) {
                if (node->value == value) {
                    return node;
                }
                return makeLeaf(key, value);
            }
            return branchify(node, makeLeaf(key, value), shift);
        }
        const size_t chunk = chunkOf(key, shift);
        const uint32_t bit = uint32_t{1} << chunk;
        const size_t index = static_cast<size_t>(
            __builtin_popcount(node->bitmap & (bit - 1)));
        const size_t count = childCount(node.get());
        if (!(node->bitmap & bit)) {
            NodePtr leaf = makeLeaf(key, value);
            const Node* children[32];
            for (size_t i = 0; i < index; ++i) {
                children[i] = node->children[i];
                retain(children[i]);
            }
            children[index] = leaf.get();
            retain(leaf.get());
            for (size_t i = index; i < count; ++i) {
                children[i + 1] = node->children[i];
                retain(children[i + 1]);
            }
            return makeBranch(node->bitmap | bit, children,
                              count + 1);
        }
        NodePtr child =
            setRec(NodePtr::retained(node->children[index]), key,
                   value,
                   shift + 5);
        if (child.get() == node->children[index]) {
            return node;
        }
        const Node* children[32];
        for (size_t i = 0; i < count; ++i) {
            children[i] = i == index ? child.get()
                                     : node->children[i];
            retain(children[i]);
        }
        return makeBranch(node->bitmap, children, count);
    }

    static NodePtr eraseRec(const NodePtr& node, size_t key,
                            unsigned shift) {
        if (!node) {
            return NodePtr();
        }
        if (node->leaf) {
            return node->key == key ? NodePtr() : node;
        }
        const size_t chunk = chunkOf(key, shift);
        const uint32_t bit = uint32_t{1} << chunk;
        if (!(node->bitmap & bit)) {
            return node;
        }
        const size_t index = static_cast<size_t>(
            __builtin_popcount(node->bitmap & (bit - 1)));
        NodePtr child = eraseRec(
            NodePtr::retained(node->children[index]), key,
            shift + 5);
        if (child.get() == node->children[index]) {
            return node;
        }
        const size_t count = childCount(node.get());
        const Node* children[32];
        size_t kept = 0;
        uint32_t bitmap = node->bitmap;
        for (size_t i = 0; i < count; ++i) {
            if (i == index) {
                if (!child) {
                    bitmap &= ~bit;
                    continue;
                }
                children[kept++] = child.get();
            } else {
                children[kept++] = node->children[i];
            }
            retain(children[kept - 1]);
        }
        if (kept == 0) {
            return NodePtr();
        }
        // Collapse a branch left holding one leaf so the
        // shape stays a function of the key set.
        if (kept == 1 && children[0]->leaf) {
            NodePtr only(children[0]);
            return only;
        }
        return makeBranch(bitmap, children, kept);
    }

    template <typename Combine>
    static NodePtr unionRec(const NodePtr& a, const NodePtr& b,
                            unsigned shift,
                            const Combine& combine) {
        if (a == b || !b) {
            return a;
        }
        if (!a) {
            return b;
        }
        if (a->leaf && b->leaf) {
            if (a->key == b->key) {
                Value combined = combine(a->value, b->value);
                if (combined == a->value) {
                    return a;
                }
                return makeLeaf(a->key, std::move(combined));
            }
            return branchify(a, b, shift);
        }
        if (a->leaf) {
            // Insert the leaf into b's shape, combining
            // with any value already at its key. The
            // result differs from a, so identity-based
            // no-op detection rests on the branch/branch
            // and leaf/leaf paths and on callers joining
            // into the larger state first.
            const Value* existing = findRec(b.get(), a->key, shift);
            Value combined = existing
                                 ? combine(a->value, *existing)
                                 : a->value;
            return setRec(b, a->key, combined, shift);
        }
        if (b->leaf) {
            const Value* existing = findRec(a.get(), b->key, shift);
            Value combined = existing
                                 ? combine(*existing, b->value)
                                 : b->value;
            return setRec(a, b->key, combined, shift);
        }
        const uint32_t bitmap = a->bitmap | b->bitmap;
        const Node* children[32];
        size_t kept = 0;
        bool unchanged = bitmap == a->bitmap;
        size_t indexA = 0;
        size_t indexB = 0;
        // Visit only occupied chunks: a join/subset walk
        // runs per worklist pop, and scanning all 32
        // chunk slots at every trie node dominated the
        // walk when most chunks are empty.
        for (uint32_t bits = bitmap; bits != 0;
             bits &= bits - 1) {
            const uint32_t bit = bits & (~bits + 1u);
            const bool inA = (a->bitmap & bit) != 0;
            const bool inB = (b->bitmap & bit) != 0;
            if (inA && inB) {
                NodePtr child = unionRec(
                    NodePtr::retained(a->children[indexA]),
                    NodePtr::retained(b->children[indexB]),
                    shift + 5, combine);
                unchanged = unchanged &&
                            child.get() == a->children[indexA];
                children[kept++] = child.get();
                retain(child.get());
                ++indexA;
                ++indexB;
            } else if (inA) {
                children[kept++] = a->children[indexA];
                retain(children[kept - 1]);
                ++indexA;
            } else {
                unchanged = false;
                children[kept++] = b->children[indexB];
                retain(children[kept - 1]);
                ++indexB;
            }
        }
        if (unchanged) {
            for (size_t i = 0; i < kept; ++i) {
                release(children[i]);
            }
            return a;
        }
        return makeBranch(bitmap, children, kept);
    }

    static const Value* findRec(const Node* node, size_t key,
                                unsigned shift) {
        if (!node) {
            return nullptr;
        }
        if (node->leaf) {
            return node->key == key ? &node->value : nullptr;
        }
        const size_t chunk = chunkOf(key, shift);
        const uint32_t bit = uint32_t{1} << chunk;
        if (!(node->bitmap & bit)) {
            return nullptr;
        }
        const size_t index = static_cast<size_t>(
            __builtin_popcount(node->bitmap & (bit - 1)));
        return findRec(node->children[index], key, shift + 5);
    }

    // Every entry of `a` satisfies pred(value, other),
    // where other is b's value at the same key or
    // nullptr when b has none. Pointer-equal subtrees
    // prune: pred must hold for (value, &value), which
    // the dataflow subset relations here satisfy (a
    // state is a subset of itself).
    template <typename Pred>
    static bool subsetRec(const Node* a, const Node* b,
                          unsigned shift, const Pred& pred) {
        if (!a || a == b) {
            return true;
        }
        if (a->leaf) {
            return pred(a->value, findRec(b, a->key, shift));
        }
        if (!b) {
            return forEachRec(
                a, [&](size_t, const Value& value) {
                    return pred(value, nullptr);
                });
        }
        if (b->leaf) {
            return forEachRec(
                a, [&](size_t key, const Value& value) {
                    return pred(value,
                                key == b->key ? &b->value
                                              : nullptr);
                });
        }
        size_t indexA = 0;
        size_t indexB = 0;
        for (uint32_t bits = a->bitmap | b->bitmap;
             bits != 0; bits &= bits - 1) {
            const uint32_t bit = bits & (~bits + 1u);
            const bool inA = (a->bitmap & bit) != 0;
            const bool inB = (b->bitmap & bit) != 0;
            if (inA && inB) {
                if (!subsetRec(a->children[indexA],
                               b->children[indexB], shift + 5,
                               pred)) {
                    return false;
                }
                ++indexA;
                ++indexB;
            } else if (inA) {
                if (!forEachRec(
                        a->children[indexA],
                        [&](size_t, const Value& value) {
                            return pred(value, nullptr);
                        })) {
                    return false;
                }
                ++indexA;
            } else if (inB) {
                ++indexB;
            }
        }
        return true;
    }

    template <typename Eq>
    static bool equalRec(const Node* a, const Node* b,
                         unsigned shift, const Eq& eq) {
        if (a == b) {
            return true;
        }
        if (!a || !b || a->size != b->size) {
            return false;
        }
        if (a->leaf && b->leaf) {
            return a->key == b->key && eq(a->value, b->value);
        }
        if (a->leaf) {
            const Value* other = findRec(b, a->key, shift);
            return other && eq(a->value, *other);
        }
        if (b->leaf) {
            const Value* other = findRec(a, b->key, shift);
            return other && eq(*other, b->value);
        }
        if (a->bitmap != b->bitmap) {
            return false;
        }
        const size_t count = childCount(a);
        for (size_t i = 0; i < count; ++i) {
            if (!equalRec(a->children[i], b->children[i],
                          shift + 5, eq)) {
                return false;
            }
        }
        return true;
    }

    // Visits entries until fn returns false.
    template <typename Fn>
    static bool forEachRec(const Node* node, const Fn& fn) {
        if (!node) {
            return true;
        }
        if (node->leaf) {
            return fn(node->key, node->value);
        }
        const size_t count = childCount(node);
        for (size_t i = 0; i < count; ++i) {
            if (!forEachRec(node->children[i], fn)) {
                return false;
            }
        }
        return true;
    }

public:
    PersistentStateMap() = default;

    size_t size() const { return root_ ? root_->size : 0; }
    bool empty() const { return !root_; }

    // The stored value, or nullptr. The pointer stays
    // valid while this map (or any map sharing the
    // subtree) is alive.
    const Value* find(size_t key) const {
        return findRec(root_.get(), key, 0);
    }

    PersistentStateMap set(size_t key, Value value) const {
        return PersistentStateMap(
            setRec(root_, key, value, 0));
    }

    PersistentStateMap erase(size_t key) const {
        return PersistentStateMap(eraseRec(root_, key, 0));
    }

    // Join: combine(left, right) at shared keys, entries
    // present on one side carried over shared. Returns
    // *this itself when the join changes nothing.
    template <typename Combine>
    PersistentStateMap unionWith(
        const PersistentStateMap& other,
        const Combine& combine) const {
        return PersistentStateMap(
            unionRec(root_, other.root_, 0, combine));
    }

    template <typename Pred>
    bool isSubsetOf(const PersistentStateMap& other,
                    const Pred& pred) const {
        return subsetRec(root_.get(), other.root_.get(), 0, pred);
    }

    template <typename Eq>
    bool equals(const PersistentStateMap& other,
                const Eq& eq) const {
        return equalRec(root_.get(), other.root_.get(), 0, eq);
    }

    template <typename Fn>
    void forEach(const Fn& fn) const {
        (void)forEachRec(root_.get(),
                         [&](size_t key, const Value& value) {
                             fn(key, value);
                             return true;
                         });
    }

    bool sharesRootWith(const PersistentStateMap& other) const {
        return root_ == other.root_;
    }
};

} // namespace claw::frontend::mir_analysis
