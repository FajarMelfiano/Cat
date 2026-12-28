# Cat native LLVM migration

> Dated migration note. The current backend contract is in the [CLI reference](../getting_started/CLI.md) and status is in [STATUS.md](STATUS.md); where they differ, those two documents govern.
>
> **Phase 3 closure (2026-12-20):** the C runtime and the legacy clang path are retired; there is no backend-selection flag (unknown options are generic errors) (the only backend is `llvm-direct-lld`). The no-LLVM variant is now frontend-only (check/fmt/doc/mir-check plus hir/mir/lir inspection work; native build/run and `claw llvm` are rejected honestly, rebuild with the exact LLVM SDK 23.1.3). Phase 4 slices 2–4 completed 2026-12-20: the `llvm-direct`/`llvm-object` tokens retired with no deprecation pause (generic unknown build options since 2026-12-23), the external `clang` link tail and the text emitter were removed, `claw llvm` prints the direct builder's verified IR (same admission as build), the old IR-command alias retired (a generic unknown command since 2026-12-23), and the frontend-only variant rejects `claw llvm` honestly. The only backend is `llvm-direct-lld` (no external `clang`). Windows has no native backend until a product Windows backend exists, and Windows CI is parked disabled; the only proven target is GNU/Linux x86_64. No G2 label rises from this closure (ledger counts 101/284/124, 509 IDs at the 2026-12-26 reconciliation). The content below is a dated record; sentences describing the legacy path as alive read as history before this closure.

The migration was done on `work/v0.1-v0.3-llvm-migration-20261020`, from baseline `74fab2e39e301a25b4a6ff97fa7d84f898e6fce1`. `main` is not a place for experiments. This work contains no merge, version, tag, or release decision.

## Default switch (ratified design decision, 2026-12-13)

`claw build` with no flag is now **`llvm-direct-lld`**: LIR is constructed directly into the LLVM Module API, the runtime is emitted by Claw itself as LLVM IR (48 symbols, calling only libc), and LLD links in-process — no external clang. This is Cat's product identity. The legacy clang path at that time stayed explicit with exactly its old behavior (retired in Phase 3, 2026-12-20 — see the closure above); other transition tokens stayed explicit until Phase 4. Since 2026-12-25 there is no backend-selection flag at all: one backend, no choice.

There is no silent fallback: a program outside default admission is rejected (the default-vs-`llvm-object` sweep currently has no rejections; since Phase 4 slice 1 the sweep candidates and the old `llvm-direct` tests build with no flag; the experimental plain heap Arena was admitted by the ratified design decision of 2026-12-14) before any artifact is overwritten, with a diagnostic naming the admission boundary (the legacy rerun it once named retired in Phase 3); old artifacts (exe/`.ll`/`.cat.o`) stay byte-identical.

The default CMake product is LLVM: a plain configure requires the exact SDK 23.1.3 via `-DCLAW_LLVM_CONFIG=...` and fails clearly without it. The no-LLVM variant is the explicit, clearly named opt-in `-DCLAW_WITHOUT_LLVM=ON` (frontend-only since Phase 3); that variant's binary rejects the default and every `llvm-*` backend with a diagnostic, never a silent fallback. The old alias `CLAW_ENABLE_LLVM_OBJECT=ON` is still honored when given explicitly; `=OFF` fails configure with a pointer to `-DCLAW_WITHOUT_LLVM=ON` and no longer silently selects the no-LLVM variant. The current LLVM product is GNU/Linux x86_64 only; Windows/macOS/AArch64/cross are not product yet. CI builds the frontend-only no-LLVM variant explicitly and the product backend with the exact SDK 23.1.3 from the official LLVM release (SHA-256 pinned), including the full product ctest (direct sweep) and the product sanitizer job. No G2 label rises because of this switch.

## First slice: Cat controls object emission

This opt-in path is a **transition bridge**, not a finished direct-LIR backend:

```text
Cat source → parser → sema → ownership → MIR → LIR
  → Cat's existing LLVM text emitter
  → LLVM 23.1.3 in-process: parse → verify → DataLayout
  → O0 or the LLVM O2 pipeline → native ELF object
  → external clang: compile the C runtime + link the executable
```

Cat chooses the target, PIC, optimization, object location, verification, and object publication through the LLVM API. Clang no longer receives `.ll` on this path. But LLVM IR creation still used Cat's text emitter, the runtime was still C, and linking still used the Clang driver. Calling this a full migration or a removal of Clang would be wrong.

In that first slice the default backend was still `clang`; since the default switch of 2026-12-13 (above) the default is `llvm-direct-lld`. There is no silent fallback when the user selects an unavailable LLVM backend or when parsing/verification/emission fails. Cat semantics, syntax, and safety boundaries do not change. The `debug` profile here selects O0; it is **not** a complete implementation of the PRD debug overflow defect.

## Build and use

The default product build needs the **exact LLVM SDK 23.1.3**, static components with matching headers, and a Linux x86_64 GNU host; the explicit no-LLVM variant is `-DCLAW_WITHOUT_LLVM=ON`. Windows, macOS, AArch64, and cross-compilation are not yet accepted for the LLVM path. There is no fallback to another LLVM from PATH.

```bash
cmake -S . -B <build-product> -DCMAKE_BUILD_TYPE=Release \
  -DCLAW_LLVM_CONFIG=/absolute/path/to/llvm23-sdk/bin/llvm-config
cmake --build <build-product> -j2
<build-product>/claw build app.cat out.exe
<build-product>/claw build --release app.cat out.exe
# legacy clang backend retired in Phase 3 (2026-12-20); no backend-selection flag
```

Retained artifacts (historical; since 2026-12-25 build writes no sibling `.ll` — IR comes from `claw llvm [--release]`): `out.ll` held the verified IR before optimization with its DataLayout; `out.exe.cat.o` held the object; `out.exe` held the linked executable. SDK metadata is stored as `native-object-sdk.txt` in the build directory. If emission fails, the initial IR can still be inspected. The old object is not overwritten before the new object has been generated and written to a staging file on the same filesystem; a failed staging file is cleaned up. This is not an atomic transaction over all three artifacts, nor a fix for the old linker path's output transaction.

Staging uses a unique name created exclusively in the output directory and is published by rename: a user file with an old staging name is not deleted, concurrent builds do not overwrite each other's staging, a symlink destination is replaced rather than followed (historical; the 2026-12-25 artifact guard rejects a symlink/non-regular-file destination), the old executable mode is preserved, and a link failure preserves the old executable byte-identical on every backend. An admission rejection creates no output directory.

Module split: `codegen/native_object.*` handles only LLVM and the object; the driver arranges the native stages and linking; `cmake/NativeObject.cmake` guards the SDK contract. LLVM types/headers do not become a public Cat frontend API.

## Evidence that must be checked

```bash
ctest --test-dir <build-product> --output-on-failure
ctest --test-dir <build-without-llvm> --output-on-failure
CLAW_EXE=<build-product>/claw bash compiler/claw_tests/run_all_tests.sh
```

Admission verifies shape/choice layout against natural layout, CFG initialization/ownership state (double drop, use-after-drop, use before initialization), mutability/address rules for stores, and finite type size/depth caps; malformed LIR is rejected with a named diagnostic. The direct sweep is committed as `compiler/claw_tests/codegen/native/run_direct_sweep.py` (no-flag default, build-fail set pinned since Phase 4 slices 2–4) and registered in product ctest; the no-LLVM variant's rejections are executed by that variant's own ctest. CRT discovery covers the Debian/Ubuntu layout (proven) plus Fedora/RHEL and Arch (implemented from documented install paths, not yet proven on those distros). Span now has an `Array.span()` construction path (then `Span[Int32]`/`Span[UInt8]`; now natively resolved elements including owned, from a borrowed fixed array) and executes through `main` on the default backend (historical evidence since the 2026-12-15 maturity pass); returning a Span of a local array stays rejected.

API tests check the runtime IR object, target mismatch, non-X86 link rejection, and CRT discovery. Native tests check exact output on Cat fixtures, both profiles, the product default without clang (empty spy PATH, including the heap Arena fixture), retired-flag rejection as a generic unknown build option, the frontend-only no-LLVM compiler rejecting native build and `claw llvm`, semantic rejections, and paths with spaces/metacharacters. Those tests are not proof of the whole PRD subset or of a cross-platform ABI.

## Follow-up order and merge safeguards

1. Complete the object-bridge and default-path evidence on the same snapshot; widen the Cat feature matrix, runtime ABI, sanitizer targets, and emission/link failures. Make sure Safe fixtures stay rejected before any native artifact.
2. Replace the text emitter with direct LLVM API construction from Cat LIR, modularly. Admission per slice must be explicit; it must not change binding identity, cleanup, control flow, or semantics to suit backend convenience. Output and diagnostic comparison against the baseline stays mandatory.
3. Take over runtime compilation and linker/platform planning. The LLD/linker-driver choice needs startup, CRT, symbol, dependency, diagnostics, and failure-behavior evidence; object-only does not settle it. (The C runtime and legacy clang retired in Phase 3 on 2026-12-20; the text emitter plus `llvm-object`/`llvm-direct`, which still linked external `clang`, were a separate Phase 4; its package was design-ratified 2026-12-20, slice 1 migrating test expectations to the default completed as this slice, slices 2–4 retiring the tokens/emitter not yet done at that time.)
4. Close the v0.1–v0.3 gaps per the [acceptance matrix](v0.1-v0.3-acceptance-matrix.md) and the three `design` authorities, not from a count of green tests. Incomplete collections/patterns/slicing stay incomplete.
5. Before considering a merge: independent review; full Release suite and compiler/target sanitizers; Linux on the same SHA (Windows parked, no native backend yet); Fast/Safe/Simple evidence; no native/CLI regression; every open blocker classified honestly. A merge still waits for maturity, not automatic after the first slice.

PR #36 is only an experiment reference. The Windows stack failure `0xC0000005` versus `0xC00000FD` has no proven cause and is not resolved by this Linux path. PR #37 is not a code base or a merged authority. Arena self-reference and borrowed ordinary shape fields stay deferred; untouched. The PRD ledger's labels do not rise from this backend option being available.
