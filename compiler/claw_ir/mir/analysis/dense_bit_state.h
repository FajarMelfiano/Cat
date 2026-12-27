#pragma once

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <utility>
#include <vector>

namespace claw::frontend::mir_analysis {

// Dense may-state for the drop/move analyses: one bit
// plane per state bit (uninitialized/live/dropped/...),
// so a join is a word-parallel OR over Planes *
// ceil(keys/64) words instead of a byte loop over every
// key, and a transfer/edge copy is a small memcpy. The
// first 16 words live inline (256 keys at four planes,
// 341 at three), which covers carrier-per-level nesting
// up to the source depth guard without a heap allocation
// per block state; larger functions spill to a vector
// with the same layout.
//
// Semantics are exactly the old byte-per-key state:
// get(id) returns the bitmask for a key, set(id, bits)
// replaces it, and joinFrom ORs another state's masks
// key by key (bit-plane OR is that operation word-wise).
template <size_t Planes>
class DenseBitState {
    static constexpr size_t kInlineWords = 16;

    size_t keyCount_ = 0;
    size_t wordCount_ = 0; // words per plane
    std::array<uint64_t, kInlineWords> inline_{};
    std::vector<uint64_t> heap_;

    uint64_t* words() {
        return heap_.empty() ? inline_.data() : heap_.data();
    }
    const uint64_t* words() const {
        return heap_.empty() ? inline_.data() : heap_.data();
    }
    size_t totalWords() const { return Planes * wordCount_; }

public:
    DenseBitState() = default;

    explicit DenseBitState(size_t keyCount) { resize(keyCount); }

    void resize(size_t keyCount) {
        keyCount_ = keyCount;
        wordCount_ = (keyCount + 63) / 64;
        inline_.fill(0);
        heap_.clear();
        if (totalWords() > kInlineWords) {
            heap_.assign(totalWords(), 0);
        }
    }

    size_t size() const { return keyCount_; }
    bool empty() const { return keyCount_ == 0; }

    uint8_t get(size_t id) const {
        if (id >= keyCount_) {
            return 0;
        }
        const uint64_t mask = uint64_t{1} << (id % 64);
        const size_t word = id / 64;
        const uint64_t* data = words();
        uint8_t bits = 0;
        for (size_t plane = 0; plane < Planes; ++plane) {
            if (data[plane * wordCount_ + word] & mask) {
                bits |= static_cast<uint8_t>(1u << plane);
            }
        }
        return bits;
    }

    void set(size_t id, uint8_t bits) {
        if (id >= keyCount_) {
            return;
        }
        const uint64_t mask = uint64_t{1} << (id % 64);
        const size_t word = id / 64;
        uint64_t* data = words();
        for (size_t plane = 0; plane < Planes; ++plane) {
            uint64_t& cell = data[plane * wordCount_ + word];
            if (bits & (1u << plane)) {
                cell |= mask;
            } else {
                cell &= ~mask;
            }
        }
    }

    // OR `other` into this state; returns whether any
    // key's mask changed. Both states cover the same key
    // set in the analyses (one entry state per function).
    bool joinFrom(const DenseBitState& other) {
        bool changed = false;
        uint64_t* data = words();
        const uint64_t* source = other.words();
        const size_t total = std::min(totalWords(),
                                      other.totalWords());
        for (size_t i = 0; i < total; ++i) {
            const uint64_t joined = data[i] | source[i];
            if (joined != data[i]) {
                data[i] = joined;
                changed = true;
            }
        }
        return changed;
    }

    bool operator==(const DenseBitState& other) const {
        if (keyCount_ != other.keyCount_) {
            return false;
        }
        const uint64_t* data = words();
        const uint64_t* source = other.words();
        for (size_t i = 0; i < totalWords(); ++i) {
            if (data[i] != source[i]) {
                return false;
            }
        }
        return true;
    }
    bool operator!=(const DenseBitState& other) const {
        return !(*this == other);
    }
};

} // namespace claw::frontend::mir_analysis
