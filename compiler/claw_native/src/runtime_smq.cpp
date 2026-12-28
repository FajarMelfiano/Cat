#include "claw_native/src/runtime_ir_internal.h"

#include <llvm/IR/Constants.h>
#include <llvm/IR/Function.h>

#include <cstdint>

namespace claw::native::runtime::detail {
namespace {

llvm::Constant* i64(RuntimeIr& rt, std::int64_t value) {
    return llvm::ConstantInt::get(rt.i64Ty, static_cast<std::uint64_t>(value));
}

llvm::Value* nullPtr(RuntimeIr& rt) {
    return llvm::ConstantPointerNull::get(rt.ptrTy);
}

llvm::Value* fieldPtr(RuntimeIr& rt, llvm::Value* buffer, unsigned index) {
    return rt.builder.CreateStructGEP(rt.bufferTy, buffer, index);
}

llvm::Value* loadField(RuntimeIr& rt, llvm::Value* buffer, unsigned index) {
    return rt.builder.CreateLoad(rt.i64Ty, fieldPtr(rt, buffer, index));
}

void storeField(RuntimeIr& rt, llvm::Value* buffer, unsigned index,
                llvm::Value* value) {
    rt.builder.CreateStore(value, fieldPtr(rt, buffer, index));
}

llvm::Value* loadData(RuntimeIr& rt, llvm::Value* buffer) {
    return rt.builder.CreateLoad(rt.ptrTy, fieldPtr(rt, buffer, 0));
}

// Index table base: immediately behind the dense slots, inside
// the same allocation. The dense stride is a multiple of the
// slot alignment (at least eight), so the table stays
// eight-aligned.
llvm::Value* indexBase(RuntimeIr& rt, llvm::Value* data, llvm::Value* cap,
                       llvm::Value* stride) {
    return rt.builder.CreateInBoundsGEP(
        rt.i8Ty, data, {rt.builder.CreateMul(cap, stride)});
}

} // namespace

// Set/Map hybrid hash index (i46). The dense buffer keeps the
// ratified semantics exactly: slots in first-insertion order
// (scan, iteration, and reverse-order drop never look at the
// index), each slot trailing its stored key hash. Behind the
// dense slots, in the same single allocation, sits an
// open-addressing index of 2*cap i64 entries (cap is a power
// of two, so the load factor never exceeds 1/2 and a probe
// always reaches an empty entry). An entry is 0 when empty,
// else (tag << 32) | (dense_index + 1) with tag the stored
// hash's high 32 bits: a probe compares the tag first, then
// the full stored hash, and codegen's Equal decides, so
// collisions (including a constant hand-written Hash, one
// long cluster) can never produce a false hit, and candidates
// with the probe's exact hash keep first-insertion probe
// order because every rebuild inserts in dense order and
// removal's backward-shift deletion preserves cluster order.
// The header stays {ptr, len, cap} and drop frees the one
// allocation, so no other lowering changes. Removal deletes
// its index entry in place (backward shift, no tombstones),
// memmoves the dense slots down, and decrements the index
// entries of the shifted slots (smq.remove_at, i47); growth
// reallocs dense+index
// together and rebuilds from the stored hashes, never
// recomputing a stored key's Hash (a hand-written Hash still
// runs once per operation, on the probe/incoming key only).
// Dense indices fit the entry's low 32 bits because growth
// refuses a cap above INT32_MAX -- the dense allocation alone
// would be tens of gigabytes by then -- with the same
// collection OOM abort as every infallible growth.
void addSmqDefinitions(RuntimeIr& rt) {
    // internal index_insert(data, cap, stride, dense_index,
    // hash): linear-probe from hash & (2*cap - 1) to the first
    // empty entry and store the tagged entry. The caller
    // proves the key is absent and the load factor bound.
    auto* insertFn = rt.defineInternal(
        "claw.runtime.internal.smq_index_insert", rt.voidTy,
        {rt.ptrTy, rt.i64Ty, rt.i64Ty, rt.i64Ty, rt.i64Ty});
    {
        auto* data = insertFn->getArg(0);
        auto* cap = insertFn->getArg(1);
        auto* stride = insertFn->getArg(2);
        auto* denseIndex = insertFn->getArg(3);
        auto* hash = insertFn->getArg(4);
        auto* entry = llvm::BasicBlock::Create(rt.context, "entry", insertFn);
        auto* cond = llvm::BasicBlock::Create(rt.context, "cond", insertFn);
        auto* body = llvm::BasicBlock::Create(rt.context, "body", insertFn);
        auto* store = llvm::BasicBlock::Create(rt.context, "store", insertFn);
        rt.builder.SetInsertPoint(entry);
        auto* base = indexBase(rt, data, cap, stride);
        auto* mask = rt.builder.CreateSub(
            rt.builder.CreateMul(cap, i64(rt, 2)), i64(rt, 1));
        auto* bucketSlot = rt.builder.CreateAlloca(rt.i64Ty);
        rt.builder.CreateStore(rt.builder.CreateAnd(hash, mask), bucketSlot);
        rt.builder.CreateBr(cond);
        rt.builder.SetInsertPoint(cond);
        auto* bucket = rt.builder.CreateLoad(rt.i64Ty, bucketSlot);
        auto* entryPtr = rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {bucket});
        auto* current = rt.builder.CreateLoad(rt.i64Ty, entryPtr);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpEQ(current, i64(rt, 0)), store, body);
        rt.builder.SetInsertPoint(body);
        rt.builder.CreateStore(
            rt.builder.CreateAnd(
                rt.builder.CreateAdd(bucket, i64(rt, 1)), mask),
            bucketSlot);
        rt.builder.CreateBr(cond);
        rt.builder.SetInsertPoint(store);
        auto* tag = rt.builder.CreateAnd(
            hash,
            i64(rt, static_cast<std::int64_t>(0xffffffff00000000ULL)));
        rt.builder.CreateStore(
            rt.builder.CreateOr(
                tag, rt.builder.CreateAdd(denseIndex, i64(rt, 1))),
            entryPtr);
        rt.builder.CreateRetVoid();
    }

    // claw.runtime.smq.reindex(buffer, stride, hash_offset):
    // zero the index and reinsert every live dense slot by its
    // stored hash, in dense (insertion) order. A cap-0 empty
    // container has no index yet and is a no-op.
    auto* reindexFn = rt.defineRuntime(
        "claw.runtime.smq.reindex", rt.voidTy,
        {rt.ptrTy, rt.i64Ty, rt.i64Ty});
    {
        auto* buffer = reindexFn->getArg(0);
        auto* stride = reindexFn->getArg(1);
        auto* hashOffset = reindexFn->getArg(2);
        auto* entry = llvm::BasicBlock::Create(rt.context, "entry", reindexFn);
        auto* zeroCond =
            llvm::BasicBlock::Create(rt.context, "zero.cond", reindexFn);
        auto* zeroBody =
            llvm::BasicBlock::Create(rt.context, "zero.body", reindexFn);
        auto* fillCond =
            llvm::BasicBlock::Create(rt.context, "fill.cond", reindexFn);
        auto* fillBody =
            llvm::BasicBlock::Create(rt.context, "fill.body", reindexFn);
        auto* done = llvm::BasicBlock::Create(rt.context, "done", reindexFn);
        rt.builder.SetInsertPoint(entry);
        auto* cap = loadField(rt, buffer, 2);
        auto* len = loadField(rt, buffer, 1);
        auto* data = loadData(rt, buffer);
        auto* base = indexBase(rt, data, cap, stride);
        auto* indexCap = rt.builder.CreateMul(cap, i64(rt, 2));
        auto* zeroSlot = rt.builder.CreateAlloca(rt.i64Ty);
        auto* fillSlot = rt.builder.CreateAlloca(rt.i64Ty);
        rt.builder.CreateStore(i64(rt, 0), zeroSlot);
        rt.builder.CreateStore(i64(rt, 0), fillSlot);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSGT(cap, i64(rt, 0)), zeroCond, done);
        rt.builder.SetInsertPoint(zeroCond);
        auto* zeroCursor = rt.builder.CreateLoad(rt.i64Ty, zeroSlot);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSLT(zeroCursor, indexCap), zeroBody,
            fillCond);
        rt.builder.SetInsertPoint(zeroBody);
        rt.builder.CreateStore(
            i64(rt, 0),
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {zeroCursor}));
        rt.builder.CreateStore(
            rt.builder.CreateAdd(zeroCursor, i64(rt, 1)), zeroSlot);
        rt.builder.CreateBr(zeroCond);
        rt.builder.SetInsertPoint(fillCond);
        auto* fillCursor = rt.builder.CreateLoad(rt.i64Ty, fillSlot);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSLT(fillCursor, len), fillBody, done);
        rt.builder.SetInsertPoint(fillBody);
        auto* slot = rt.builder.CreateInBoundsGEP(
            rt.i8Ty, data,
            {rt.builder.CreateMul(fillCursor, stride)});
        auto* hashPtr = rt.builder.CreateInBoundsGEP(
            rt.i8Ty, slot, {hashOffset});
        auto* hash = rt.builder.CreateLoad(rt.i64Ty, hashPtr);
        rt.builder.CreateCall(
            insertFn, {data, cap, stride, fillCursor, hash});
        rt.builder.CreateStore(
            rt.builder.CreateAdd(fillCursor, i64(rt, 1)), fillSlot);
        rt.builder.CreateBr(fillCond);
        rt.builder.SetInsertPoint(done);
        rt.builder.CreateRetVoid();
    }

    // claw.runtime.smq.index_insert(buffer, stride,
    // dense_index, hash): publish one freshly appended dense
    // slot in the index. Codegen calls it after commit, with
    // the slot and its stored hash already written.
    {
        auto* fn = rt.defineRuntime(
            "claw.runtime.smq.index_insert", rt.voidTy,
            {rt.ptrTy, rt.i64Ty, rt.i64Ty, rt.i64Ty});
        rt.builder.SetInsertPoint(
            llvm::BasicBlock::Create(rt.context, "entry", fn));
        auto* buffer = fn->getArg(0);
        rt.builder.CreateCall(
            insertFn,
            {loadData(rt, buffer), loadField(rt, buffer, 2), fn->getArg(1),
             fn->getArg(2), fn->getArg(3)});
        rt.builder.CreateRetVoid();
    }

    // claw.runtime.smq.remove_at(buffer, stride, hash_offset,
    // dense_index, hash): remove one live Set/Map slot in
    // place (i47). The caller has already moved out or dropped
    // the removed slot's owned parts exactly once and proves
    // dense_index < len; the stored hash is passed in because
    // the slot is about to be overwritten. Steps, in order:
    // (1) delete the slot's index entry by backward-shift
    // (Knuth 6.4R) while the dense slots are still intact, so
    // each following cluster entry's home bucket comes from
    // its stored hash; relative cluster order is preserved,
    // so exact-hash candidates keep first-insertion probe
    // order and no tombstone ever exists. Removing the last
    // dense slot ends here: O(cluster tail), not the former
    // O(cap + len) rebuild per removal. (2) memmove the later
    // dense slots down one stride and len -= 1; insertion
    // order is untouched. (3) decrement the index entries
    // naming the shifted slots: by probing each shifted slot's
    // stored hash when few shifted (shifted * 16 <= cap), else
    // by one scan of the 2*cap entries decrementing every
    // entry past dense_index -- the scan is cluster-proof
    // (a constant hand-written Hash makes per-slot probing
    // quadratic in the cluster), the probe path keeps
    // near-end removals off the O(cap) scan. Every probe is
    // bounded by the table size, so a broken invariant
    // degrades to a stale entry, never an endless loop.
    {
        auto* fn = rt.defineRuntime(
            "claw.runtime.smq.remove_at", rt.voidTy,
            {rt.ptrTy, rt.i64Ty, rt.i64Ty, rt.i64Ty, rt.i64Ty});
        auto* buffer = fn->getArg(0);
        auto* stride = fn->getArg(1);
        auto* hashOffset = fn->getArg(2);
        auto* index = fn->getArg(3);
        auto* hash = fn->getArg(4);
        auto* entry = llvm::BasicBlock::Create(rt.context, "entry", fn);
        auto* findCond =
            llvm::BasicBlock::Create(rt.context, "find.cond", fn);
        auto* findBody =
            llvm::BasicBlock::Create(rt.context, "find.body", fn);
        auto* findNext =
            llvm::BasicBlock::Create(rt.context, "find.next", fn);
        auto* findAdvance =
            llvm::BasicBlock::Create(rt.context, "find.advance", fn);
        auto* found = llvm::BasicBlock::Create(rt.context, "found", fn);
        auto* shiftNext =
            llvm::BasicBlock::Create(rt.context, "shift.next", fn);
        auto* shiftCond =
            llvm::BasicBlock::Create(rt.context, "shift.cond", fn);
        auto* shiftBody =
            llvm::BasicBlock::Create(rt.context, "shift.body", fn);
        auto* shiftMove =
            llvm::BasicBlock::Create(rt.context, "shift.move", fn);
        auto* moveDense =
            llvm::BasicBlock::Create(rt.context, "move.dense", fn);
        auto* probeInit =
            llvm::BasicBlock::Create(rt.context, "probe.init", fn);
        auto* probeCond =
            llvm::BasicBlock::Create(rt.context, "probe.cond", fn);
        auto* probeBody =
            llvm::BasicBlock::Create(rt.context, "probe.body", fn);
        auto* probeFindCond =
            llvm::BasicBlock::Create(rt.context, "probe.find.cond", fn);
        auto* probeFindBody =
            llvm::BasicBlock::Create(rt.context, "probe.find.body", fn);
        auto* probeFindNext =
            llvm::BasicBlock::Create(rt.context, "probe.find.next", fn);
        auto* probeAdvance =
            llvm::BasicBlock::Create(rt.context, "probe.advance", fn);
        auto* probeFix =
            llvm::BasicBlock::Create(rt.context, "probe.fix", fn);
        auto* probeNext =
            llvm::BasicBlock::Create(rt.context, "probe.next", fn);
        auto* scanInit =
            llvm::BasicBlock::Create(rt.context, "scan.init", fn);
        auto* scanCond =
            llvm::BasicBlock::Create(rt.context, "scan.cond", fn);
        auto* scanBody =
            llvm::BasicBlock::Create(rt.context, "scan.body", fn);
        auto* scanNext =
            llvm::BasicBlock::Create(rt.context, "scan.next", fn);
        auto* done = llvm::BasicBlock::Create(rt.context, "done", fn);
        rt.builder.SetInsertPoint(entry);
        auto* cap = loadField(rt, buffer, 2);
        auto* len = loadField(rt, buffer, 1);
        auto* data = loadData(rt, buffer);
        auto* base = indexBase(rt, data, cap, stride);
        auto* indexCap = rt.builder.CreateMul(cap, i64(rt, 2));
        auto* mask = rt.builder.CreateSub(indexCap, i64(rt, 1));
        auto* bucketSlot = rt.builder.CreateAlloca(rt.i64Ty);
        auto* holeSlot = rt.builder.CreateAlloca(rt.i64Ty);
        auto* cursorSlot = rt.builder.CreateAlloca(rt.i64Ty);
        auto* probesSlot = rt.builder.CreateAlloca(rt.i64Ty);
        auto* jSlot = rt.builder.CreateAlloca(rt.i64Ty);
        auto* scanSlot = rt.builder.CreateAlloca(rt.i64Ty);
        rt.builder.CreateStore(rt.builder.CreateAnd(hash, mask), bucketSlot);
        rt.builder.CreateStore(i64(rt, 0), probesSlot);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSGT(cap, i64(rt, 0)), findCond, done);
        // (1) Find and backward-shift-delete the index entry.
        rt.builder.SetInsertPoint(findCond);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSLT(
                rt.builder.CreateLoad(rt.i64Ty, probesSlot), indexCap),
            findBody, moveDense);
        rt.builder.SetInsertPoint(findBody);
        auto* findBucket = rt.builder.CreateLoad(rt.i64Ty, bucketSlot);
        auto* findEntry = rt.builder.CreateLoad(
            rt.i64Ty,
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {findBucket}));
        auto* findLow = rt.builder.CreateAnd(
            findEntry, i64(rt, 0xffffffffLL));
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpEQ(
                findLow, rt.builder.CreateAdd(index, i64(rt, 1))),
            found, findNext);
        rt.builder.SetInsertPoint(findNext);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpEQ(findEntry, i64(rt, 0)), moveDense,
            findAdvance);
        rt.builder.SetInsertPoint(findAdvance);
        rt.builder.CreateStore(
            rt.builder.CreateAnd(
                rt.builder.CreateAdd(findBucket, i64(rt, 1)), mask),
            bucketSlot);
        rt.builder.CreateStore(
            rt.builder.CreateAdd(
                rt.builder.CreateLoad(rt.i64Ty, probesSlot), i64(rt, 1)),
            probesSlot);
        rt.builder.CreateBr(findCond);
        rt.builder.SetInsertPoint(shiftNext);
        auto* shiftCursor = rt.builder.CreateLoad(rt.i64Ty, cursorSlot);
        rt.builder.CreateStore(
            rt.builder.CreateAnd(
                rt.builder.CreateAdd(shiftCursor, i64(rt, 1)), mask),
            cursorSlot);
        rt.builder.CreateBr(shiftCond);
        rt.builder.SetInsertPoint(found);
        rt.builder.CreateStore(findBucket, holeSlot);
        rt.builder.CreateStore(findBucket, cursorSlot);
        rt.builder.CreateStore(
            i64(rt, 0),
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {findBucket}));
        rt.builder.CreateBr(shiftNext);
        rt.builder.SetInsertPoint(shiftCond);
        auto* cursor = rt.builder.CreateLoad(rt.i64Ty, cursorSlot);
        auto* cursorEntry = rt.builder.CreateLoad(
            rt.i64Ty,
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {cursor}));
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpEQ(cursorEntry, i64(rt, 0)), moveDense,
            shiftBody);
        rt.builder.SetInsertPoint(shiftBody);
        auto* hole = rt.builder.CreateLoad(rt.i64Ty, holeSlot);
        auto* cursorLow = rt.builder.CreateAnd(
            cursorEntry, i64(rt, 0xffffffffLL));
        auto* cursorSlotPtr = rt.builder.CreateInBoundsGEP(
            rt.i8Ty, data,
            {rt.builder.CreateMul(
                rt.builder.CreateSub(cursorLow, i64(rt, 1)), stride)});
        auto* cursorHash = rt.builder.CreateLoad(
            rt.i64Ty,
            rt.builder.CreateInBoundsGEP(
                rt.i8Ty, cursorSlotPtr, {hashOffset}));
        auto* home = rt.builder.CreateAnd(cursorHash, mask);
        auto* distHome = rt.builder.CreateAnd(
            rt.builder.CreateSub(home, hole), mask);
        auto* distCursor = rt.builder.CreateAnd(
            rt.builder.CreateSub(cursor, hole), mask);
        rt.builder.CreateCondBr(
            rt.builder.CreateOr(
                rt.builder.CreateICmpEQ(distHome, i64(rt, 0)),
                rt.builder.CreateICmpUGT(distHome, distCursor)),
            shiftMove, shiftNext);
        rt.builder.SetInsertPoint(shiftMove);
        rt.builder.CreateStore(
            cursorEntry,
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {hole}));
        rt.builder.CreateStore(
            i64(rt, 0),
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {cursor}));
        rt.builder.CreateStore(cursor, holeSlot);
        rt.builder.CreateBr(shiftNext);
        // (2) Memmove the dense slots down and publish len - 1.
        rt.builder.SetInsertPoint(moveDense);
        auto* shifted = rt.builder.CreateSub(
            rt.builder.CreateSub(len, index), i64(rt, 1));
        auto* dst = rt.builder.CreateInBoundsGEP(
            rt.i8Ty, data, {rt.builder.CreateMul(index, stride)});
        auto* src = rt.builder.CreateInBoundsGEP(
            rt.i8Ty, data,
            {rt.builder.CreateMul(
                rt.builder.CreateAdd(index, i64(rt, 1)), stride)});
        rt.builder.CreateMemMove(
            dst, llvm::Align(8), src, llvm::Align(8),
            rt.builder.CreateMul(shifted, stride));
        storeField(
            rt, buffer, 1, rt.builder.CreateSub(len, i64(rt, 1)));
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSGT(shifted, i64(rt, 0)), probeInit, done);
        // (3a) Few shifted: probe each shifted slot's entry.
        rt.builder.SetInsertPoint(probeInit);
        rt.builder.CreateStore(index, jSlot);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSLE(
                rt.builder.CreateMul(shifted, i64(rt, 16)), cap),
            probeCond, scanInit);
        rt.builder.SetInsertPoint(probeCond);
        auto* probeJ = rt.builder.CreateLoad(rt.i64Ty, jSlot);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSLT(
                probeJ, rt.builder.CreateAdd(index, shifted)),
            probeBody, done);
        rt.builder.SetInsertPoint(probeBody);
        auto* j = rt.builder.CreateLoad(rt.i64Ty, jSlot);
        auto* jSlotPtr = rt.builder.CreateInBoundsGEP(
            rt.i8Ty, data, {rt.builder.CreateMul(j, stride)});
        auto* jHash = rt.builder.CreateLoad(
            rt.i64Ty,
            rt.builder.CreateInBoundsGEP(rt.i8Ty, jSlotPtr, {hashOffset}));
        rt.builder.CreateStore(rt.builder.CreateAnd(jHash, mask), bucketSlot);
        rt.builder.CreateStore(i64(rt, 0), probesSlot);
        rt.builder.CreateBr(probeFindCond);
        rt.builder.SetInsertPoint(probeFindCond);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSLT(
                rt.builder.CreateLoad(rt.i64Ty, probesSlot), indexCap),
            probeFindBody, probeNext);
        rt.builder.SetInsertPoint(probeFindBody);
        auto* probeBucket = rt.builder.CreateLoad(rt.i64Ty, bucketSlot);
        auto* probeEntry = rt.builder.CreateLoad(
            rt.i64Ty,
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {probeBucket}));
        auto* probeLow = rt.builder.CreateAnd(
            probeEntry, i64(rt, 0xffffffffLL));
        auto* probeTarget = rt.builder.CreateAdd(
            rt.builder.CreateLoad(rt.i64Ty, jSlot), i64(rt, 2));
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpEQ(probeLow, probeTarget), probeFix,
            probeFindNext);
        rt.builder.SetInsertPoint(probeFindNext);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpEQ(probeEntry, i64(rt, 0)), probeNext,
            probeAdvance);
        rt.builder.SetInsertPoint(probeAdvance);
        rt.builder.CreateStore(
            rt.builder.CreateAnd(
                rt.builder.CreateAdd(probeBucket, i64(rt, 1)), mask),
            bucketSlot);
        rt.builder.CreateStore(
            rt.builder.CreateAdd(
                rt.builder.CreateLoad(rt.i64Ty, probesSlot), i64(rt, 1)),
            probesSlot);
        rt.builder.CreateBr(probeFindCond);
        rt.builder.SetInsertPoint(probeFix);
        rt.builder.CreateStore(
            rt.builder.CreateSub(probeEntry, i64(rt, 1)),
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {probeBucket}));
        rt.builder.CreateBr(probeNext);
        rt.builder.SetInsertPoint(probeNext);
        rt.builder.CreateStore(
            rt.builder.CreateAdd(
                rt.builder.CreateLoad(rt.i64Ty, jSlot), i64(rt, 1)),
            jSlot);
        rt.builder.CreateBr(probeCond);
        // (3b) Many shifted: one scan of the index entries.
        rt.builder.SetInsertPoint(scanInit);
        rt.builder.CreateStore(i64(rt, 0), scanSlot);
        rt.builder.CreateBr(scanCond);
        rt.builder.SetInsertPoint(scanCond);
        auto* scanCursor = rt.builder.CreateLoad(rt.i64Ty, scanSlot);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSLT(scanCursor, indexCap), scanBody, done);
        rt.builder.SetInsertPoint(scanBody);
        auto* scanEntry = rt.builder.CreateLoad(
            rt.i64Ty,
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {scanCursor}));
        auto* scanLow = rt.builder.CreateAnd(
            scanEntry, i64(rt, 0xffffffffLL));
        // Branchless decrement (empty entries have low 0 and
        // never decrement): one unconditional store per entry
        // keeps the scan a simple sequential loop the release
        // optimizer can vectorize, instead of a data-dependent
        // branch per entry.
        auto* decrement = rt.builder.CreateSelect(
            rt.builder.CreateICmpUGT(
                scanLow, rt.builder.CreateAdd(index, i64(rt, 1))),
            i64(rt, 1), i64(rt, 0));
        rt.builder.CreateStore(
            rt.builder.CreateSub(scanEntry, decrement),
            rt.builder.CreateInBoundsGEP(rt.i64Ty, base, {scanCursor}));
        rt.builder.CreateBr(scanNext);
        rt.builder.SetInsertPoint(scanNext);
        rt.builder.CreateStore(
            rt.builder.CreateAdd(
                rt.builder.CreateLoad(rt.i64Ty, scanSlot), i64(rt, 1)),
            scanSlot);
        rt.builder.CreateBr(scanCond);
        rt.builder.SetInsertPoint(done);
        rt.builder.CreateRetVoid();
    }

    // claw.runtime.smq.reserve(buffer, stride, align,
    // hash_offset) -> slot: the Set/Map append reserve. Like
    // vec.reserve it grows geometrically (cap 0 -> 4, else
    // cap * 2) and aborts on allocation failure, but the
    // allocation is cap*stride dense bytes plus 2*cap i64
    // index entries, and growth rebuilds the index from the
    // stored hashes before returning the append slot. The
    // caller stores the element/pair and its hash, commits
    // (vec.commit, len += 1), then index_inserts the slot.
    {
        auto* fn = rt.defineRuntime(
            "claw.runtime.smq.reserve", rt.ptrTy,
            {rt.ptrTy, rt.i64Ty, rt.i64Ty, rt.i64Ty});
        auto* buffer = fn->getArg(0);
        auto* stride = fn->getArg(1);
        auto* align = fn->getArg(2);
        auto* hashOffset = fn->getArg(3);
        auto* entry = llvm::BasicBlock::Create(rt.context, "entry", fn);
        auto* grow = llvm::BasicBlock::Create(rt.context, "grow", fn);
        auto* sized = llvm::BasicBlock::Create(rt.context, "sized", fn);
        auto* checked = llvm::BasicBlock::Create(rt.context, "checked", fn);
        auto* grown = llvm::BasicBlock::Create(rt.context, "grown", fn);
        auto* slot = llvm::BasicBlock::Create(rt.context, "slot", fn);
        auto* failed = llvm::BasicBlock::Create(rt.context, "failed", fn);
        rt.builder.SetInsertPoint(entry);
        auto* len = loadField(rt, buffer, 1);
        auto* cap = loadField(rt, buffer, 2);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSLT(len, cap), slot, grow);
        rt.builder.SetInsertPoint(grow);
        auto* badShape = rt.builder.CreateOr(
            rt.builder.CreateICmpSLT(stride, i64(rt, 1)),
            rt.builder.CreateOr(
                rt.builder.CreateICmpSLT(align, i64(rt, 1)),
                rt.builder.CreateICmpSGT(align, i64(rt, 16))));
        auto* badCap = rt.builder.CreateOr(
            rt.builder.CreateICmpSLT(cap, i64(rt, 0)),
            rt.builder.CreateICmpSGT(cap, i64(rt, INT32_MAX / 2)));
        rt.builder.CreateCondBr(
            rt.builder.CreateOr(badShape, badCap), failed, sized);
        rt.builder.SetInsertPoint(sized);
        auto* nextCap = rt.builder.CreateSelect(
            rt.builder.CreateICmpEQ(cap, i64(rt, 0)), i64(rt, 4),
            rt.builder.CreateMul(cap, i64(rt, 2)));
        // Bytes per unit of cap: one dense slot plus two index
        // entries. Refuse a byte count that would overflow.
        auto* unit = rt.builder.CreateAdd(stride, i64(rt, 16));
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpSGT(
                nextCap,
                rt.builder.CreateSDiv(i64(rt, INT64_MAX), unit)),
            failed, checked);
        rt.builder.SetInsertPoint(checked);
        auto* bytes = rt.builder.CreateMul(nextCap, unit);
        auto* moved = rt.builder.CreateCall(
            rt.reallocFn, {loadData(rt, buffer), bytes});
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpEQ(moved, nullPtr(rt)), failed, grown);
        rt.builder.SetInsertPoint(grown);
        rt.builder.CreateStore(moved, fieldPtr(rt, buffer, 0));
        storeField(rt, buffer, 2, nextCap);
        rt.builder.CreateCall(reindexFn, {buffer, stride, hashOffset});
        rt.builder.CreateBr(slot);
        rt.builder.SetInsertPoint(slot);
        auto* data = loadData(rt, buffer);
        auto* nowLen = loadField(rt, buffer, 1);
        rt.builder.CreateRet(rt.builder.CreateInBoundsGEP(
            rt.i8Ty, data, {rt.builder.CreateMul(nowLen, stride)}));
        rt.builder.SetInsertPoint(failed);
        rt.emitFatal("fatal: collection allocation failed.\n");
    }
}

} // namespace claw::native::runtime::detail
