#include "claw_native/src/runtime_ir_internal.h"

#include <llvm/IR/Constants.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/GlobalVariable.h>

namespace claw::native::runtime::detail {
namespace {

llvm::Constant* i64(RuntimeIr& rt, std::int64_t value) {
    return llvm::ConstantInt::get(rt.i64Ty, static_cast<std::uint64_t>(value));
}

llvm::Value* nullPtr(RuntimeIr& rt) {
    return llvm::ConstantPointerNull::get(rt.ptrTy);
}

} // namespace

// Process boundary (i67): the native entry wrapper hands the C
// argc/argv pair to claw_process_capture before any user code,
// and std.process reads arguments and environment values back
// through copy-out helpers only. No pointer ever crosses into
// Cat: arg/env bytes are copied into a Cat-owned buffer whose
// real length travels with it (raw MutBytes), and the return is
// a scalar byte count. A foreign `raw CStr` return stays
// rejected, so getenv/argv cannot be laundered into Cat; these
// plain-named symbols are what the stdlib declares foreign,
// inside `raw { }`, exactly like libc `open`/`read` in std.fs.
//
// Copy contract for arg_copy/env_copy: returns the full byte
// length of the value (excluding the C terminator), copying
// min(capacity, length) bytes when the buffer is non-null and
// capacity > 0, or -1 when there is no such value (index out
// of range, environment name absent, or nothing captured).
// The caller sizes its buffer from a first call and retries
// if a later call reports a larger length, so a value that
// grows between calls (setenv through foreign code) is never
// silently truncated.
void addProcessDefinitions(RuntimeIr& rt) {
    auto* argcVar = new llvm::GlobalVariable(
        rt.module, rt.i64Ty, false, llvm::GlobalValue::PrivateLinkage,
        i64(rt, -1), "claw.process.argc");
    auto* argvVar = new llvm::GlobalVariable(
        rt.module, rt.ptrTy, false, llvm::GlobalValue::PrivateLinkage,
        llvm::ConstantPointerNull::get(rt.ptrTy), "claw.process.argv");

    auto* strlenFn = rt.declareLibc("strlen", rt.i64Ty, {rt.ptrTy});
    auto* getenvFn = rt.declareLibc("getenv", rt.ptrTy, {rt.ptrTy});

    // copy_out(src, buf, cap) -> i64: the shared copy contract.
    auto* copyOut = rt.defineInternal(
        "claw.runtime.internal.process_copy_out", rt.i64Ty,
        {rt.ptrTy, rt.ptrTy, rt.i64Ty});
    {
        auto* entry = llvm::BasicBlock::Create(rt.context, "entry", copyOut);
        auto* measure = llvm::BasicBlock::Create(rt.context, "measure", copyOut);
        auto* copy = llvm::BasicBlock::Create(rt.context, "copy", copyOut);
        auto* done = llvm::BasicBlock::Create(rt.context, "done", copyOut);
        auto* absent = llvm::BasicBlock::Create(rt.context, "absent", copyOut);
        rt.builder.SetInsertPoint(entry);
        auto* src = copyOut->getArg(0);
        auto* buf = copyOut->getArg(1);
        auto* cap = copyOut->getArg(2);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpEQ(src, nullPtr(rt)), absent, measure);
        rt.builder.SetInsertPoint(measure);
        auto* len = rt.builder.CreateCall(strlenFn, {src}, "len");
        auto* usable = rt.builder.CreateAnd(
            rt.builder.CreateICmpNE(buf, nullPtr(rt)),
            rt.builder.CreateAnd(
                rt.builder.CreateICmpSGT(cap, i64(rt, 0)),
                rt.builder.CreateICmpSGT(len, i64(rt, 0))));
        rt.builder.CreateCondBr(usable, copy, done);
        rt.builder.SetInsertPoint(copy);
        auto* fits = rt.builder.CreateICmpSLE(len, cap);
        auto* count = rt.builder.CreateSelect(fits, len, cap, "count");
        rt.builder.CreateCall(rt.memcpyFn, {buf, src, count});
        rt.builder.CreateBr(done);
        rt.builder.SetInsertPoint(done);
        rt.builder.CreateRet(len);
        rt.builder.SetInsertPoint(absent);
        rt.builder.CreateRet(i64(rt, -1));
    }

    // claw_process_capture(argc, argv): called once by the
    // native entry wrapper before the stack guard's user code.
    // A negative argc or null argv records "unavailable" (-1).
    auto* capture = rt.defineRuntime(
        "claw_process_capture", rt.voidTy, {rt.i32Ty, rt.ptrTy});
    {
        auto* entry = llvm::BasicBlock::Create(rt.context, "entry", capture);
        auto* store = llvm::BasicBlock::Create(rt.context, "store", capture);
        auto* unavailable =
            llvm::BasicBlock::Create(rt.context, "unavailable", capture);
        rt.builder.SetInsertPoint(entry);
        auto* argc = capture->getArg(0);
        auto* argv = capture->getArg(1);
        auto* usable = rt.builder.CreateAnd(
            rt.builder.CreateICmpSGE(argc, llvm::ConstantInt::get(rt.i32Ty, 0)),
            rt.builder.CreateICmpNE(argv, nullPtr(rt)));
        rt.builder.CreateCondBr(usable, store, unavailable);
        rt.builder.SetInsertPoint(store);
        rt.builder.CreateStore(rt.builder.CreateSExt(argc, rt.i64Ty), argcVar);
        rt.builder.CreateStore(argv, argvVar);
        rt.builder.CreateRetVoid();
        rt.builder.SetInsertPoint(unavailable);
        rt.builder.CreateStore(i64(rt, -1), argcVar);
        rt.builder.CreateStore(nullPtr(rt), argvVar);
        rt.builder.CreateRetVoid();
    }

    // cat_process_arg_count() -> i64: argc, or -1 when the
    // entry wrapper never captured (library inspection has no
    // process arguments).
    auto* argCount = rt.defineRuntime("cat_process_arg_count", rt.i64Ty, {});
    {
        auto* entry = llvm::BasicBlock::Create(rt.context, "entry", argCount);
        rt.builder.SetInsertPoint(entry);
        rt.builder.CreateRet(rt.builder.CreateLoad(rt.i64Ty, argcVar, "argc"));
    }

    // cat_process_arg_copy(index, buf, cap) -> i64.
    auto* argCopy = rt.defineRuntime(
        "cat_process_arg_copy", rt.i64Ty, {rt.i64Ty, rt.ptrTy, rt.i64Ty});
    {
        auto* entry = llvm::BasicBlock::Create(rt.context, "entry", argCopy);
        auto* load = llvm::BasicBlock::Create(rt.context, "load", argCopy);
        auto* absent = llvm::BasicBlock::Create(rt.context, "absent", argCopy);
        rt.builder.SetInsertPoint(entry);
        auto* index = argCopy->getArg(0);
        auto* argc = rt.builder.CreateLoad(rt.i64Ty, argcVar, "argc");
        auto* argv = rt.builder.CreateLoad(rt.ptrTy, argvVar, "argv");
        auto* inRange = rt.builder.CreateAnd(
            rt.builder.CreateICmpSGE(index, i64(rt, 0)),
            rt.builder.CreateAnd(
                rt.builder.CreateICmpSLT(index, argc),
                rt.builder.CreateICmpNE(argv, nullPtr(rt))));
        rt.builder.CreateCondBr(inRange, load, absent);
        rt.builder.SetInsertPoint(load);
        auto* slot = rt.builder.CreateInBoundsGEP(rt.ptrTy, argv, index, "slot");
        auto* value = rt.builder.CreateLoad(rt.ptrTy, slot, "arg");
        auto* copied = rt.builder.CreateCall(
            copyOut, {value, argCopy->getArg(1), argCopy->getArg(2)}, "copied");
        rt.builder.CreateRet(copied);
        rt.builder.SetInsertPoint(absent);
        rt.builder.CreateRet(i64(rt, -1));
    }

    // cat_process_env_copy(name, buf, cap) -> i64: getenv
    // stays inside the runtime; only copied bytes and the
    // scalar length cross. -1 when the name is absent (or the
    // name pointer is null, which as_c_str never produces).
    auto* envCopy = rt.defineRuntime(
        "cat_process_env_copy", rt.i64Ty, {rt.ptrTy, rt.ptrTy, rt.i64Ty});
    {
        auto* entry = llvm::BasicBlock::Create(rt.context, "entry", envCopy);
        auto* lookup = llvm::BasicBlock::Create(rt.context, "lookup", envCopy);
        auto* absent = llvm::BasicBlock::Create(rt.context, "absent", envCopy);
        rt.builder.SetInsertPoint(entry);
        auto* name = envCopy->getArg(0);
        rt.builder.CreateCondBr(
            rt.builder.CreateICmpEQ(name, nullPtr(rt)), absent, lookup);
        rt.builder.SetInsertPoint(lookup);
        auto* value = rt.builder.CreateCall(getenvFn, {name}, "value");
        auto* copied = rt.builder.CreateCall(
            copyOut, {value, envCopy->getArg(1), envCopy->getArg(2)}, "copied");
        rt.builder.CreateRet(copied);
        rt.builder.SetInsertPoint(absent);
        rt.builder.CreateRet(i64(rt, -1));
    }
}

} // namespace claw::native::runtime::detail
