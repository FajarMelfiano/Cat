#pragma once

#include <cstddef>
#include <cstdint>
#include <vector>

namespace claw::frontend::mir_analysis {

// Worklist ordered by reverse-postorder position, as a
// bitset over positions instead of a binary heap of
// (position, block) pairs. Positions are unique per
// block, so the heap's pop order is exactly the extreme
// queued position -- smallest for a forward analysis,
// largest for a backward one -- and a bitset reproduces
// that order with an O(1) enqueue (one bit set, no
// sift-up through O(log blocks) pair moves) and a pop
// that scans words from a hint the enqueue side keeps
// at the extreme queued word. At carrier-per-level
// nesting the MIR analyses pop O(depth^2) times, and
// heap sifting was a measurable share of every shape;
// the queued-bit test also replaces the separate
// queued-flag array each worklist kept beside its heap.
//
// The caller still decides which blocks may be queued
// (reachable, in range); positions of unreachable
// blocks (the count sentinel) must never be enqueued.
class RpoWorklist {
public:
    RpoWorklist(const std::vector<size_t>& rpoPosition,
                const std::vector<size_t>& reversePostOrder,
                bool maxFirst)
        : positionOf_(rpoPosition),
          blockAt_(rpoPosition.size(), 0),
          bits_((rpoPosition.size() + 64) / 64, 0),
          maxFirst_(maxFirst) {
        for (size_t i = 0; i < reversePostOrder.size(); ++i) {
            blockAt_[i] = reversePostOrder[i];
        }
    }

    // Queue a block unless it is already queued.
    void enqueue(size_t block) {
        const size_t position = positionOf_[block];
        uint64_t& word = bits_[position / 64];
        const uint64_t bit = uint64_t{1} << (position % 64);
        if (word & bit) {
            return;
        }
        word |= bit;
        ++queued_;
        if (maxFirst_) {
            if (position / 64 > hint_) {
                hint_ = position / 64;
            }
        } else if (position / 64 < hint_) {
            hint_ = position / 64;
        }
    }

    bool empty() const { return queued_ == 0; }

    // Remove and return the extreme-position block: the
    // same block the (position, block) heap popped.
    size_t pop() {
        size_t wordIndex = hint_;
        if (maxFirst_) {
            while (bits_[wordIndex] == 0) {
                --wordIndex;
            }
            const unsigned bit = 63u - static_cast<unsigned>(
                                           __builtin_clzll(
                                               bits_[wordIndex]));
            bits_[wordIndex] &= ~(uint64_t{1} << bit);
            hint_ = wordIndex;
            --queued_;
            return blockAt_[wordIndex * 64 + bit];
        }
        while (bits_[wordIndex] == 0) {
            ++wordIndex;
        }
        const unsigned bit = static_cast<unsigned>(
            __builtin_ctzll(bits_[wordIndex]));
        bits_[wordIndex] &= ~(uint64_t{1} << bit);
        hint_ = wordIndex;
        --queued_;
        return blockAt_[wordIndex * 64 + bit];
    }

private:
    const std::vector<size_t>& positionOf_;
    std::vector<size_t> blockAt_;
    std::vector<uint64_t> bits_;
    size_t queued_ = 0;
    size_t hint_ = 0;
    bool maxFirst_ = false;
};

} // namespace claw::frontend::mir_analysis
