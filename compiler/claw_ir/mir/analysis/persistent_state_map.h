#pragma once

#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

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
// Values must be equality-comparable: a union whose
// combined value equals the left value keeps the left
// subtree (and, when nothing at all changed, the left
// map itself, so callers can detect a no-op join by
// identity). Iteration order is chunk order, not sorted
// by key; callers must not depend on it.
template <typename Value>
class PersistentStateMap {
    struct Node {
        bool leaf = false;
        size_t key = 0;
        Value value{};
        uint32_t bitmap = 0;
        std::vector<std::shared_ptr<const Node>> children;
        size_t size = 0;
    };
    using NodePtr = std::shared_ptr<const Node>;

    NodePtr root_;

    explicit PersistentStateMap(NodePtr root)
        : root_(std::move(root)) {}

    static size_t chunkOf(size_t key, unsigned shift) {
        return (key >> shift) & 31u;
    }

    static NodePtr makeLeaf(size_t key, Value value) {
        auto node = std::make_shared<Node>();
        node->leaf = true;
        node->key = key;
        node->value = std::move(value);
        node->size = 1;
        return node;
    }

    static NodePtr makeBranch(
        uint32_t bitmap,
        std::vector<NodePtr> children) {
        auto node = std::make_shared<Node>();
        node->bitmap = bitmap;
        node->children = std::move(children);
        size_t total = 0;
        for (const NodePtr& child : node->children) {
            total += child->size;
        }
        node->size = total;
        return node;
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
            return makeBranch(
                uint32_t{1} << chunkA,
                {branchify(a, b, shift + 5)});
        }
        const uint32_t bitmap = (uint32_t{1} << chunkA) |
                                (uint32_t{1} << chunkB);
        if (chunkA < chunkB) {
            return makeBranch(bitmap, {a, b});
        }
        return makeBranch(bitmap, {b, a});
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
        if (!(node->bitmap & bit)) {
            std::vector<NodePtr> children = node->children;
            children.insert(
                children.begin() +
                    static_cast<std::ptrdiff_t>(index),
                makeLeaf(key, value));
            return makeBranch(node->bitmap | bit,
                              std::move(children));
        }
        NodePtr child = setRec(node->children[index], key,
                               value, shift + 5);
        if (child == node->children[index]) {
            return node;
        }
        std::vector<NodePtr> children = node->children;
        children[index] = std::move(child);
        return makeBranch(node->bitmap, std::move(children));
    }

    static NodePtr eraseRec(const NodePtr& node, size_t key,
                            unsigned shift) {
        if (!node) {
            return nullptr;
        }
        if (node->leaf) {
            return node->key == key ? nullptr : node;
        }
        const size_t chunk = chunkOf(key, shift);
        const uint32_t bit = uint32_t{1} << chunk;
        if (!(node->bitmap & bit)) {
            return node;
        }
        const size_t index = static_cast<size_t>(
            __builtin_popcount(node->bitmap & (bit - 1)));
        NodePtr child = eraseRec(node->children[index], key,
                                 shift + 5);
        if (child == node->children[index]) {
            return node;
        }
        std::vector<NodePtr> children = node->children;
        uint32_t bitmap = node->bitmap;
        if (!child) {
            children.erase(children.begin() +
                           static_cast<std::ptrdiff_t>(index));
            bitmap &= ~bit;
            if (children.empty()) {
                return nullptr;
            }
        } else {
            children[index] = std::move(child);
        }
        // Collapse a branch left holding one leaf so the
        // shape stays a function of the key set.
        if (children.size() == 1 && children.front()->leaf) {
            return children.front();
        }
        return makeBranch(bitmap, std::move(children));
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
            const Value* existing = findRec(b, a->key, shift);
            Value combined = existing
                                 ? combine(a->value, *existing)
                                 : a->value;
            return setRec(b, a->key, combined, shift);
        }
        if (b->leaf) {
            const Value* existing = findRec(a, b->key, shift);
            Value combined = existing
                                 ? combine(*existing, b->value)
                                 : b->value;
            return setRec(a, b->key, combined, shift);
        }
        const uint32_t bitmap = a->bitmap | b->bitmap;
        std::vector<NodePtr> children;
        children.reserve(
            static_cast<size_t>(__builtin_popcount(bitmap)));
        bool unchanged = bitmap == a->bitmap;
        size_t indexA = 0;
        size_t indexB = 0;
        // Visit only occupied chunks: a join/subset walk
        // runs per worklist pop, and scanning all 32
        // chunk slots at every trie node dominated the
        // walk when most chunks are empty.
        for (uint32_t bits = bitmap; bits != 0;
             bits &= bits - 1) {
            const uint32_t bit =
                bits & (~bits + 1u);
            const bool inA = (a->bitmap & bit) != 0;
            const bool inB = (b->bitmap & bit) != 0;
            if (inA && inB) {
                NodePtr child = unionRec(
                    a->children[indexA], b->children[indexB],
                    shift + 5, combine);
                unchanged = unchanged &&
                            child == a->children[indexA];
                children.push_back(std::move(child));
                ++indexA;
                ++indexB;
            } else if (inA) {
                children.push_back(a->children[indexA]);
                ++indexA;
            } else {
                unchanged = false;
                children.push_back(b->children[indexB]);
                ++indexB;
            }
        }
        if (unchanged) {
            return a;
        }
        return makeBranch(bitmap, std::move(children));
    }

    static const Value* findRec(const NodePtr& node, size_t key,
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
    static bool subsetRec(const NodePtr& a, const NodePtr& b,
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
    static bool equalRec(const NodePtr& a, const NodePtr& b,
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
        for (size_t i = 0; i < a->children.size(); ++i) {
            if (!equalRec(a->children[i], b->children[i],
                          shift + 5, eq)) {
                return false;
            }
        }
        return true;
    }

    // Visits entries until fn returns false.
    template <typename Fn>
    static bool forEachRec(const NodePtr& node, const Fn& fn) {
        if (!node) {
            return true;
        }
        if (node->leaf) {
            return fn(node->key, node->value);
        }
        for (const NodePtr& child : node->children) {
            if (!forEachRec(child, fn)) {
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
        return findRec(root_, key, 0);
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
        return subsetRec(root_, other.root_, 0, pred);
    }

    template <typename Eq>
    bool equals(const PersistentStateMap& other,
                const Eq& eq) const {
        return equalRec(root_, other.root_, 0, eq);
    }

    template <typename Fn>
    void forEach(const Fn& fn) const {
        (void)forEachRec(root_, [&](size_t key,
                                     const Value& value) {
            fn(key, value);
            return true;
        });
    }

    bool sharesRootWith(const PersistentStateMap& other) const {
        return root_ == other.root_;
    }
};

} // namespace claw::frontend::mir_analysis
