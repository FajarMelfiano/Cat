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
// order because every rebuild inserts in dense order. The
// header stays {ptr, len, cap} and drop frees the one
// allocation, so no other lowering changes. Removal shifts
// the dense slots down and rebuilds the index (reindex), so
// no tombstones ever exist; growth reallocs dense+index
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
