# Platform expansion readiness (toward 0.4)

Status as of 2026-12-30, audited on `a7882804` from a GNU/Linux
x86_64 host. **Only GNU/Linux x86_64 is proven.** Nothing below
claims support for Windows, macOS, or Linux AArch64; each platform
is claimed only after build + run + CI on a real runner of that OS,
with the Linux gate unchanged.

## What already exists in code

- Target triple selection is host-driven, not hard-coded Linux:
  `nativeTargetTriple()` (`compiler/claw_backend/codegen/llvm.cpp`)
  returns `aarch64/x86_64-apple-darwin`, `x86_64-w64-windows-gnu`,
  or `aarch64/x86_64-unknown-linux-gnu` by host macros.
- The default executable suffix is target-OS driven:
  `nativeExecutableSuffix()` returns `.exe` only on Windows;
  explicit output paths are used exactly as given.
- Terminal detection has a Windows form (`_isatty`); Windows output
  is always plain (no color claimed). `claw run` has a Windows form
  (`CreateProcessW`, quoted command line, no shell). MSYS path
  conversion (`/c/...` to `C:/...`) exists in the driver.
- Non-POSIX filesystem fallbacks exist (path-based staging,
  `MoveFileExW` publish) and are explicitly marked not live-proven.
  The project build lock is POSIX `flock` on the package root;
  on Windows it is a named mutex derived from the canonical
  package-root path (`project_lock_name.h`, naming unit-tested
  on Linux), but the `CreateMutexW` call site is not
  live-proven, so concurrent-build exclusion is not yet a
  Windows guarantee.
- CI already contains parked Windows jobs, all `if: false`:
  `windows-ucrt64` in `ci.yml` (MSYS2 UCRT64, frontend-only
  `CLAW_WITHOUT_LLVM=ON`, full `run_all_tests.sh`),
  `windows-pty-exact-head`, and `backend-stack-diagnostic`.
  Re-enabling any of them is a per-stage decision, never a side
  effect of another change.

## Hard gates that block a native backend off Linux x86_64

1. `compiler/claw_backend/codegen/native_object.cpp` refuses to
   compile unless `__linux__ && __x86_64__` (and LLVM is exactly
   23.1.3). This is the first gate any new platform must lift,
   with its object-emission tests re-proven per target.
2. The runtime IR manifest is pinned to
   `x86_64-unknown-linux-gnu` / ABI `gnu`
   (`compiler/claw_native/src/runtime_object.cpp`);
   `validateRuntimeTarget` rejects every other triple. A new
   platform needs its own runtime manifest entry, not a loosened
   check.
3. Linking is ELF-only: `elf_linker.cpp` registers only the LLD
   `elf` driver, and `crt_discovery.cpp` searches only glibc/GCC
   x86_64 locations (`Scrt1.o`, `crti.o`, `crtn.o`, `crtbeginS.o`,
   `crtendS.o`, `ld-linux-x86-64.so.2`). COFF (Windows) needs the
   LLD `coff`/`mingw` driver plus UCRT/MSVC CRT discovery; Mach-O
   needs the LLD `macho` driver, SDK sysroot, libSystem, and
   ad-hoc codesigning. Release strip rewrites ELF `.comment` via
   the ObjCopy ELF API and has no COFF/Mach-O counterpart yet.
4. The stack guard (`runtime_stack_guard.cpp`) encodes glibc
   x86_64 struct layouts (`siginfo_t`, `ucontext_t` REG_RSP
   offset, `sigaction`, `stack_t`, `rlimit`, `__libc_stack_end`,
   SIGSEGV=11). Darwin needs its own layouts and signal numbers;
   Windows needs a vectored-exception/`__try` design instead of
   signals. The runtime's libc surface is small (malloc/free/
   realloc, fwrite/fputs/fputc/fprintf/fflush/snprintf, memcmp/
   memcpy, write, _exit, abort, raise) plus the guard's
   sigaction/sigaltstack/getrlimit, which bounds the port.
5. The POSIX fd-hardened filesystem layer (`driver_fs.h`,
   `CLAW_DRIVER_FS_POSIX`) covers Linux and macOS hosts; Windows
   uses the weaker path-based forms. Fingerprint/object-cache
   semantics therefore need a Windows-specific proof pass
   (locking, rename-over-open-file, case-insensitive paths).
   The named-mutex project lock (above) is the first piece of
   that pass; it still needs a real Windows runner to prove
   exclusion, abandoned-mutex takeover, and wait reporting.

## Cross-probe measured from Linux (2026-12-30)

With the bundled LLVM 23.1.3 SDK on this Linux host, freestanding
object emission and bare LLD linking succeed for every target;
what is missing everywhere is the target CRT/sysroot, not the
code generator or linker drivers:

| Target | Object | Bare link | Full link blocker |
| --- | --- | --- | --- |
| `aarch64-unknown-linux-gnu` | ELF64 AArch64 | `ld.lld -m aarch64linux` OK | no aarch64 glibc CRT (`crt1.o`) on host, no qemu |
| `x86_64-w64-windows-gnu` | COFF x86-64 | `lld-link` OK (PE) | no mingw/UCRT CRT (`crt2.o`, `-lmingw32`) on host |
| `x86_64-pc-windows-msvc` | COFF x86-64 | not probed | no MSVC/UCRT import libs on host |
| `aarch64-apple-darwin` | Mach-O arm64 | `ld64.lld` OK | no macOS SDK/libSystem, no codesign on host |

These probes prove toolchain reach only. They are not support.

## Staged order

1. **macOS (Apple Silicon first).** Stage-1 probe (frontend-only
   build on a real `macos-15` runner, `workflow_dispatch`) is
   prepared and awaits push + manual run. After it: lift gate 1
   for Darwin, Mach-O link + SDK sysroot + libSystem, Darwin
   stack guard, ad-hoc codesign, tarball packaging, CI job.
2. **Windows.** (a) frontend-only CI (`windows-ucrt64`, already
   written; re-enable only on explicit decision), (b) COFF object
   emission, (c) LLD link + UCRT CRT discovery, (d) full suite
   incl. PTY job, (e) `.zip` packaging. Each stage green before
   the next; the parked stack-diagnostic job informs (c)/(d).
3. **Linux AArch64.** Triple already selected on an AArch64 host;
   needs aarch64 glibc CRT discovery paths, runtime manifest
   entry, AArch64 stack-guard layouts, and native-runner CI
   (qemu is smoke only, never the proof).

## Per-platform claim checklist

Target triple in code; CRT/startup + linker proven; stack guard
per OS; path/locking/fingerprint semantics per OS; CI on a real
runner with Linux 4/4 unchanged; packaging with checksum and
clean-extract smoke; supported-platform docs updated honestly.
Benchmarks (runtime, compile time, binary size) are reported per
OS against the Linux baseline with the machine named; no
cross-OS claim without same-workload numbers.
