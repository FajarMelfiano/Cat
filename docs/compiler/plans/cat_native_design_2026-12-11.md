# Frozen Cat native identity design — 2026-12-11

> **Banner (updated 2026-12-24):** this dated plan document is historical. The C runtime and the legacy `--native-backend=clang` path are retired (the flag is rejected as a generic unknown build option; the only backend is `llvm-direct-lld`); the no-LLVM variant is frontend-only; Phase 4 finished on 2026-12-20: the `llvm-object`/`llvm-direct` tokens, the text emitter, and the old IR command aliases are retired (since 2026-12-23, generic unknown options/commands), with no external `clang` link. Mentions of legacy/the C runtime below read as the state when the plan was written, not the current contract — see `docs/compiler/STATUS.md` and `docs/getting_started/CLI.md`.


Status: FROZEN for the first slice. References: the author's ideas + PRD
(`docs/design/prd/PRD.md`, `PRD-CHANGES-v0.1-to-v1.0.md`, `ROADMAP-v1-plus.md`),
then `SPEC.md`, `docs/compiler/native-llvm-migration.md`, the v0.1–v0.3 matrix.
Phase A baseline (HEAD 830f4b3) recorded in `~/workspace/cat-e2e-20261211/`:
default/object/baseline builds exit 0; `run_all_tests.sh` 16 suites exit 0
(989 s); object ctest 2/2; llvm-object tests exit 0 (30 invocations recorded).
No syntax conflict requires a language change. Two things are
escalated and NOT done silently: PRD debug overflow defect
(v0.8, the current emitter always wraps, "debug" is only O0) and `noalias`
for `ref mut` (v0.8, needs v0.7 borrow dataflow evidence). This slice
replicates current behaviour exactly.

## 1. Direct LIR -> LLVM Module API

LIR (`compiler/claw_ir/lir/lir.h`, 334 lines) does not know LLVM; that boundary is kept.
LIR is still stringly-typed: `LirValue{text,type,isUnit,bindingKey}`, ops and types
are strings, terminators are not explicit, phi is only a synthetic Control marker,
cleanup is reconstructed by the emitter from type strings, bindingKey is optional with
a name fallback, parameters have no bindingKey. Explicit admission is therefore
the core of the design, not an add-on.

New structure (real folders per responsibility, ratified structure standard):

- `compiler/claw_backend/codegen/llvm_direct.h` — public API with no LLVM types:
  `emitDirectNativeObject(const LirProgram&, output, optimize) -> std::string`
  (the verified printer IR; the direct path's .ll artifact contract
  is indeed the printer output, unlike the text path which preserves the original
  spelling — stated explicitly here, not a side effect).
- `compiler/claw_backend/codegen/direct/admission.h/.cpp` — a pure validator over
  LirProgram, with no LLVM headers; rejects outside admission with a diagnostic
  naming the function/block/construct, before any artifact is written.
- `compiler/claw_backend/codegen/direct/types.h/.cpp` — admitted type string -> llvm::Type*.
- `compiler/claw_backend/codegen/direct/builder.h/.cpp` — Module/Function/
  BasicBlock/instruction construction; per-function binding state keyed by bindingKey.
- `compiler/claw_backend/codegen/native_object_internal.h` — the shared point
  `finishNativeModule(llvm::Module&&, output, optimize)`: triple/DataLayout/
  verify pre+post O2 pipeline (when optimize)/emit object/staging publication.
  The text-parse path and the direct path both go through here; no duplicated
  target contract.
- CMake: direct sources enter the `claw_native_object` library via
  `compiler/claw_cmake/NativeObject.cmake`, not the `claw_frontend` list.
  One source of truth for the source list is kept.

### First-slice admission (complete inside, hard reject outside)

- Declarations: `LirFunction` (Internal/Shared linkage, globally unique symbol),
  `LirStatic` only Int32/Char/Bool/Float32/Float64/Str. Shape/choice rejected.
- Types: Unit, Bool, Char, Int8/16/32/64/128, UInt8/16/32/64/128, USize,
  Float32, Float64, Str. Param/return only direct passKinds
  (Scalar/Direct/Void per the current ABI); Indirect/Borrow/Unknown rejected.
  `ref`/`ref mut` (scoped or not), legacy `look`/`edit` prefixes, Float128,
  unknown types rejected.
- Instructions: Object+Store (scalar/Str locals), Unary (`-`, `not`),
  arithmetic/comparison Binary including the emitter's exact div/rem guards
  (zero divisor -> `claw.runtime.defect.division_by_zero` noreturn +
  unreachable; MIN/-1 never reaches sdiv/srem), Str eq/neq, Branch, Goto,
  Break, Continue, Return, Discard, Defect, Phi only synthetic Control,
  Call only uniquely resolved Direct/ModuleDirect and Runtime print/println
  with one argument in the current domain (signext/zeroext, slice by-pointer),
  Drop only types without owned-drop.
- Rejected: Field/StoreField/Index/StoreIndex/StrRangeView/ChoiceMake/
  Switch/Try/IterNext/RangeScanInit/BoundsCheck, Call Builtin/External/
  Foreign, safety UnsafeBoundary, rawRegion, externalInfo, owned drop,
  duplicate name/symbol/label/bindingKey/result, ambiguous callee,
  placeholder label `<unresolved-*>`, missing/double/mid-block terminator,
  non-Control phi, statics outside the list (including the emitter's `0` fallback).
- Bindings: bindingKey present+unique for object/store/drop/local value;
  params unique and non-colliding; SSA results unique; uses resolve to
  exactly one definition. Alloca in the entry block, store at the original control location.
- Control: labels unique, targets exist, exactly one terminator at the block end or
  a legal fallthrough per predecessor (the emitter's rule replicated),
  Control phi inputs = the predecessor set.
- Target: Linux x86_64 ELF + exactly LLVM 23.1.3 only, the same as
  native_object. Windows/macOS/AArch64/cross not claimed.
- Opt-in backend `--native-backend=llvm-direct`; default stays clang;
  no direct -> text/clang fallback. Admission rejection happens
  before any .ll/object/executable is written or overwritten.

Next expansion order: (a) aggregates+choice+try+drop as one
ownership slice, (b) iteration/index/Str-range/bounds, (c) builtins,
(d) external/foreign once the author's raw contract is clear.

### Equivalence gate per admitted fixture (O0 and O2)
1. Canonical IR: parse the text .ll and the direct IR, equalise triple/DataLayout,
   structural diff; permitted differences only the registered ones (datalayout,
   global string order, printer constant spelling, lost comments,
   entry alloca order).
2. Object: symbols+relocations+sections, ELF64 x86_64 relocatable.
3. Execution: stdout/stderr/exit exactly the same as the text path, including
   div-by-zero, MIN/-1 per width, shadowing with different bindingKeys,
   fallthrough join, static Str, print at every width, defect.
4. Admission negatives: one fixture per rejection category; non-zero exit,
   diagnostic naming the construct, old artifacts intact, a spy proving
   there is no clang fallback.
G2 labels do not rise because of a new backend.

## 2. Runtime without external clang

Facts: `compiler/claw_runtime/legacy/native_runtime.c` 460 lines, 46 symbols
`claw.runtime.*`, libc only (no pthread/libm/dl), float via
`fprintf("%.9g"/"%.17g")` (locale-dependent), fflush per print,
implicit i128 helpers, GNU asm-label + __int128 (not MSVC-portable).
Cat provides no _start/CRT; the `@main` wrapper comes from codegen, _start
from the platform CRT the clang driver currently selects.

Order decision (not the easiest option):
- (a) Embed a per-target runtime object built when Claw is built,
  with an ABI manifest (triple, PIC/PIE, glibc/musl, UCRT/MSVCRT, hash,
  runtime version) and hard rejection on mismatch. A measured bridge,
  honestly called a transition, not self-hosting.
- (c) Port the runtime to Cat/IR directly, gradually function by function,
  replacing the C object until it can be deleted. The author's final identity.
  Honest cost: libc FFI stays in use (reasonable), round-trip float formatting
  is serious work, the language bootstrap subset must mature.
- (b) In-process compilation via the clang library REJECTED as the end
  state: it loads the clang frontend (228 MB libclang archive in the SDK),
  sacrifices Cat's identity, still needs a sysroot/headers.
Structure: `compiler/claw_native/src/` for manifest/embed/ABI parity.
Runtime quality notes not silently closed: arena_alloc
overflow check, str_contains O(n*m), the vacuous SIZE_MAX check on 64-bit.

## 3. In-process LLD linker

SDK 23.1.3 facts: only `lld/Common/Driver.h` is public;
`lld::lldMain(args, stdoutOS, stderrOS, drivers) -> {retCode, canRunAgain}`,
flavours Gnu/MinGW/WinLink/Darwin/Wasm, elf/coff/macho::link symbols exist.
Archives: liblldELF 6.3 MB, Common 405 KB, COFF/MachO 2.4 MB each.
llvm-config does not know lld components: LLD archives are added manually with
explicit validation in the NativeObject.cmake style, plus extra LLVM components
that must be proven by a link experiment, not claimed from a list.
Structure: `compiler/claw_backend/linker/` (per OS: elf first; coff/macho designed,
not claimed tested).
LLD is not a driver: Cat must replicate the CRT/sysroot discovery the
clang driver has done so far (crt1/crti/crtn, crtbegin/crtend, dynamic
linker, PIC-consistent -pie, --eh-frame-hdr, -z relro/now, build-id,
libgcc/compiler-rt for i128 helpers). Dependence on a glibc-dev/gcc
installation on the user's machine, if any, is stated honestly to the user.
Diagnostics: capture LLD retCode+stderr, show with Cat context,
keep .ll/.cat.o, link to staging then rename, old executable
intact on failure, honour canRunAgain=false, no clang fallback.
Licence Apache-2.0 WITH LLVM-exception, attribution from the headers.
The "without clang" claim gate: build+link with a PATH without clang and a spy
proving no external clang/gcc/ld process; fixture matrix
byte-identical output vs baseline; readelf NEEDED/interpreter checked;
deliberate link failure clean; the claim bounded to exactly what was tested
(e.g. "Linux x86_64 glibc"), not general.

## 4. Structure/name tidiness (ratified design decision, ratified structure standard)

Re-verified facts: compiler 46 files, 24,145 lines, folders
analysis/ast/codegen/diagnostics/driver/ir/lexer/parser/workspace.
Largest files: analysis/sema.cpp 5,077, ownership.cpp 1,792,
ir/mir.cpp 1,783, parser.cpp 1,282, types.cpp 1,253, driver/main.cpp
1,107, ir/lir.cpp 1,090, workspace.cpp 928, codegen/llvm_emit.cpp 914,
llvm_values.cpp 862, llvm_types.cpp 753, llvm_control.cpp 706,
llvm_internal.h 607. CMake: CMakeLists.txt 54 lines (the claw_frontend
source list there), cmake/NativeObject.cmake 87 lines.
New native code is born tidy (direct/, native/link/, native/runtime/).
Old renames/splits: worktree only, git mv, every reference updated,
split by real responsibility, no semantic/syntax change, default+object
build + relevant suite vs baseline, tidiness diff separate from the
feature diff. Splitting sema.cpp (5,077 lines) is NOT merged into the first
native slice: its own tidiness slice with its own plan/gate
(see the final report), because mixing it makes the diff unreviewable
by the maintainer. Internal naming debt LirRealm/look/edit: renaming is a
separate tidiness diff; direct diagnostics do not expose "realm".
Test artifacts in the tree (backend .ll, native .ll/.exe) are intentional
behaviour per AGENTS.md for inspection/debugging, not a bug:
this baseline changed 55 tracked artifact files + 195 untracked, and
was cleaned back to the initial state after the baseline was recorded.
Consequence for the maintainer: a dirty git status after the suite is
normal in this repo and must be distinguished from feature/tidiness diffs.

## 5. What remains a gap after the first slice
Aggregates/choice/try/drop/iteration/builtins/foreign in direct; runtime embed
+ LLD not yet implemented (design above, next slice);
Windows/macOS/AArch64/cross zero evidence; compiler/target sanitizers not yet
run on this SHA; collections/Arena/f-string/closure/bitwise/as-is/
annotations/rewrite still incomplete; the v0.1-v0.3 gate incomplete,
v0.4 NOT PASSED; merge still waits for independent review + Release/sanitizer
suite + Linux+Windows on the same SHA + maintainer approval.

## 6. Addendum Phase 2 direct ownership — 2026-12-11 evening

On the author's order "tidiness to completion, then ownership", direct admission
is expanded as one unit: shape/tuple aggregates + choice
(including generic Result/Maybe) + try + owned drop, with indirect ABI
(return slot/param ptr) and borrow (ptr only for shape/choice,
value otherwise) exactly as the text emitter. The builtins the ownership
unit demands come in and are recorded exactly: `String.from`,
`String.as_str`, `String.clone`, `Anchor.new`, `Anchor.get`; other builtins
stay rejected. The `revise_string_owner` fixture also demands
`Range[Int32]` + Str range view defect-on-invalid; that is implemented
and recorded here, while safe Str range view, iteration, index,
bounds check, Array, Arena, view shape, and external/foreign stay
rejected before any artifact is written. Try auto-propagate is rejected: the frontend
lowers it to an explicit fail block so ownership cleanup runs,
so the emitter's synthetic path is not replicated. Recursive by-value types
(including via Anchor/choice) are rejected because the emitter's drop expansion
is unbounded there. Default stays clang, no fallback, no
push/PR/merge before maintainer approval.

## 7. Addendum direct iteration/index/bounds — 2026-12-11 evening

On the ratified design decision at 23:45 WIB, direct admission is expanded as one
iteration/index/bounds unit: `Range[T]` scan for every integer T
Int8..Int128/UInt8..UInt128/USize/Char (plain + indexed USize,
inclusive-max without overflow, Char surrogate skipping, nested/shadowing,
skip/stop, owned drop in the body) and binary `in`; types
`Array[Int32,N]`/`Array[UInt8,N]` (numeric field literal, Direct/Indirect
param/return exactly as the emitter, plain+indexed scan including temporaries,
index read, plain store-index, bounds trap defect); Str byte index
read-only, plain Str scan byte UInt8, safe `Str.get(range)` ->
`Maybe[ref Str]` Some/None; `Span[Int32]`/`Span[UInt8]` scalar elements
(plain scan, index read, store-index, compound index+binary+store
with bounds checked twice exactly as LIR), `ref`/`ref mut Span`
stripped-by-value exactly as the emitter while `ref Array` is gated explicitly
because no fixture proves it yet; `BoundsCheck` +
builtins `Str.byte_at`/`first_byte`/`last_byte` exactly as the emitter (ult/non-empty/slice
checks, fail to a defect trap block without a message). New validator
`admission_iteration.cpp` and new builder
`builder_iteration.cpp`, modular under 900 lines per file.

The Array/Span/Str scan re-entry bug is fixed jointly in MIR/LIR +
text emitter + direct, not replicated: `RangeScanInit` is generalised
into `ScanInit` (`scan_init` in the MIR/LIR format, goldens updated)
emitted for every iterable, resetting index/visible-index on each
scan entry; Range still resets start/end/inclusive/index/finished.
New fixture `revise_scan_reentry` proves Str/Array/indexed scan
inside loops and repeated nested scans in full, and `revise_span_update`
proves Span admission+codegen (index/store/compound/scan
re-entry) — Span execution via main cannot be claimed yet because
Span construction does not exist in the native language (`Array.span()` rejected by
sema, `Vec` not native yet). Indexed Str/Span scan stays rejected by the
frontend (the PRD section 7 vs SPEC gap recorded, not silently changed
in this direct slice). Still rejected before any artifact is written:
Vec/Set/Map/Queue, Arena, view shape/`ref[s]`, other builtins including
`Str.len`/`is_empty`/`slice` and `Span.slice` (the text emitter throws
after the bounds check for Span.slice, the PRD/SPEC gap stated),
foreign/external/unsafe/raw, Array elements other than Int32/UInt8, try
auto-propagate, borrowed fields, non-scalar statics. Default stays
clang, no fallback, no push/PR/merge before maintainer approval.

## 8. Addendum direct builtins — 2026-12-12

On the ratified design decision at 08:00 WIB, direct admission is expanded only to the
builtin families proven native on the text path: `Str.len/is_empty`,
`String.len/is_empty/capacity`, `Span.len/is_empty` (Span execution
via main still not claimed), and `Str.starts_with/ends_with/
contains` via runtime `claw.runtime.str.*` (ptr slice, ptr slice)
-> i1 byte-exact UTF-8. The builtin validator/builder move to modular files
`admission_builtin.cpp`/`builder_builtin.cpp`. Still rejected as intact
sentinels: `find_byte/count_byte/contains_byte`, `Span.slice`,
`Str.slice`, `has_capacity/reserve/shrink_to_fit/clear`, the Vec/Map/Set/Queue
collection builtins (types/construction not native yet), Arena,
view, foreign. There are no numeric/Char/Range/Array builtins in sema.

The shared Int128/UInt128 print bug is fixed, not replicated:
the text emitter and direct previously declared
`claw.runtime.print.i128(ptr)` and sent an address, while the
runtime defines `print_i128(__int128 value)` — an ABI mismatch
printing pointer garbage; UInt128 was also mapped to the signed
symbol. Now i128 is by-value on both paths and new symbols
`claw.runtime.print.u128/println.u128` serve UInt128, with regression
fixture `revise_print_wide_integers` (exact decimal including max
UInt128 > 2^127) wired into the native runner and direct tests.
G2 audit: most builtin methods have no G2 atom of their own
in FEATURE-STATUS and the canonical PRD carries no method inventory;
G2 labels do not rise because of this direct slice.

## 9. Addendum direct foreign — 2026-12-12

On the ratified design decision at 10:09 WIB, audit first, do not invent syntax.
Audit result for the maintainer: the official PRD syntax `foreign c { fn strlen(s:
raw CStr) -> USize }` with calls only inside `raw { }` wrapped by a
safe function is [diputuskan] K v0.6 (G2-PRD-15-FFI/-CONTRACT/
-RAW/-SAFE-WRAPPER, G2-PRD-15-CONFIG-LINK/-DUPLICATE,
G2-PLAN-M06/-FFI-NEGATIVE), not yet accepted by the compiler: the parser rejects
`foreign c` at top level (proven by probe), `raw CStr` and
`Str.as_c_str()` have no ownership/NUL/lifetime contract yet.

The surface truly proven native today is narrow and
legacy: the `claw.toml` dependency contract
`libc = { abi = "c", abs = "safe fn abs(value: Int32) -> Int32" }`
+ `import libc.{ abs }` passes check, the text emitter declares
`declare i32 @"abs"(i32)`, the clang link finds the libc symbol, and
execution is exact (abs/labs/isalpha/toupper probes). The `raw fn` contract
passes check inside `raw { }` but text lowering rejects
raw-only/opaque; an opaque call without a declaration is rejected by sema;
`fabs` fails to link because the driver has no `-lm` link option
(the PRD link configuration does not exist yet). This conflicts with the final PRD
forbidding signatures in claw.toml — [conflict] legacy vs PRD,
the migration decision belongs to the author.

This slice's direct admission is only that proven family: safe external
call (not rawOnly/opaque, safety proven-safe), linkage name a
clean identifier with no Cat/runtime/main symbol collision, signature
consistent per symbol, FFI-stable scalar parameter+return
(Bool/Char/Int8..128/UInt8..128/USize/Float32/Float64) or Unit,
by-value exactly as the emitter with no extension attributes. Modular files
`admission_foreign.cpp`/`builder_foreign.cpp`. Still rejected as intact
sentinels: raw-only/opaque, aggregates/String/Str/Span/shape/
tuple/choice/Range/Array/Anchor/ref/view, Float128, CStr/pointer.
The foreign G2 label does not rise: this is direct parity for the legacy safe
contract, not acceptance of `foreign c`.

Escalation for the maintainer before full foreign: (1) how small the first
K v0.6 slice is; (2) the CStr/as_c_str contract (borrowed/owned,
embedded NUL, freeing); (3) which operations are legal in raw {};
(4) compiler enforcement of the safe wrapper; (5) first types/ABI/target
(Bool/Char/128-bit/struct/callback/variadic, SysV vs
Win64); (6) claw.toml link option syntax (library/path/static/
dynamic/rename, link failure); (7) Cat export to C in v1
or postponed; (8) the fate of the legacy TOML contract (delete/migrate/
transition); (9) thread/effect/callback/unwind contract. Implementation
order after the decisions: foreign c parser/AST -> the same external-contract
sema -> ownership/raw boundary -> MIR/LIR
-> text emitter + direct parity -> driver link options ->
positive fixture linking a small C library + FFI negative suite.

## 10. Addendum runtime embed + LLD ELF — 2026-12-12

On the ratified design decision at 19:54 WIB, step (a) of Section 2 and Section 3 are
implemented as the opt-in backend `--native-backend=llvm-direct-lld`
(default stays clang, no fallback): LIR -> direct LLVM API (admission
exactly as llvm-direct) -> object -> embedded runtime object -> in-process
LLD ELF via `lld::lldMain` (Gnu flavour, SDK 23.1.3 liblldELF/liblldCommon
archives validated explicitly in NativeObject.cmake). No external
clang/gcc/ld process; its gate is a PATH containing only spy wrappers.

Runtime: `compiler/claw_runtime/legacy/native_runtime.c` is compiled when Claw is built
(-O2 -fPIC -std=c11) into an x86_64-unknown-linux-gnu object, embedded as a
byte array + manifest (target, gnu ABI, native-runtime-1 version, SHA-256
of object and source, size) by `compiler/claw_cmake/EmbedRuntimeObject.cmake`;
`compiler/claw_native/src/embedded_runtime.*` validates the manifest and
ELF header (ELF64 LE, ET_REL, EM_X86_64) before writing staging, mismatch
hard-rejected. The runtime is still embedded C = an honest transition; the Cat/IR port
is the next stage (c), not a claim here.

Link: `compiler/claw_backend/linker/crt_discovery.*` finds on its own
Scrt1/crti/crtn (glibc dirs), crtbeginS/crtendS/libgcc (highest GCC version
dir), the dynamic linker; `elf_linker.*` replicates the audited clang
link line (-z relro, --hash-style=gnu, --build-id, --eh-frame-hdr,
-m elf_x86_64, -pie, -lgcc/--as-needed -lgcc_s/-lc order). The glibc-dev +
GCC CRT dependence on the user's machine is stated honestly in the discovery
diagnostic. Link to staging + rename only on success; link failure and
admission rejection leave the old executable byte-identical, LLD diagnostics
forwarded with Cat context. Proven scope is only ELF Linux x86_64
glibc; COFF/MachO/Windows/macOS/AArch64 designed, not claimed. The default
switch, sanitizers, and runtime port are the next ratified design decisions.

## 11. Addendum slim X86-only + runtime IR — 2026-12-13

On the ratified design decision of 2026-12-13 14:10 WIB (continue the stub recommendation, do not
postpone Cat's capability to compile its code on a machine with LLVM, the C runtime
is no longer useful, Cat identity, in order without rushing):

Phase 1: all-targets components dropped from NativeObject.cmake; the 92 non-X86
LLVMInitialize* symbols the SDK 23.1.3 LLD driver demands are met by empty
stubs in compiler/claw_backend/linker/target_stubs.cpp entering the final link
unconditionally, plus --gc-sections for claw. Non-X86 stays unregistered;
other-architecture objects are rejected cleanly by LLD (AArch64 API test).

Phase 2: stage (c) of Section 2 is carried out for the LLVM path. The 48
claw.runtime.* symbols (print/println 34, string 3, anchor 2, arena 4, str
search/eq 4, defect division_by_zero 1) are defined as LLVM IR
by compiler/claw_native/src/runtime_*.cpp and call libc only
(malloc/free/memcpy/memcmp/fwrite/fputc/fputs/fprintf/fflush/abort,
stdout/stderr). Libc is a platform library, not Cat's C runtime.
Manifest version native-runtime-ir-1, target mismatch hard-rejected.
llvm-direct-lld emits the runtime object from IR then in-process LLD;
llvm-direct/llvm-object use the same IR object as legacy clang
link input. No C compilation when Claw is built, no embedded
C-compiled object, no locating native_runtime.c on the LLVM
path. The default clang path (claw without LLVM) stays legacy using
native_runtime.c until the author's default/merge decision; the C-runtime
retirement claim is bounded to the LLVM path and stated so. Deliberate hardening
vs the old C only on invalid input: a negative/null slice
in str.eq never reaches memcmp, arena_alloc overflow is a clean fatal.
No default switch in this slice; the recommendation is reported
with the remaining REJECTED numbers for a ratified design decision.

## 12. Addendum closing cheap REJECTED — 2026-12-13

On the ratified design decision of 2026-12-13 15:35 WIB, five cheap REJECTED fixtures are
closed; Arena/view shape/ref[s] stay rejected awaiting the author's design.

Duplicate binding: the root is in sema, not admission. backendBindingKey
was only given when a binding shadowed a currently visible name,
so the same name in disjoint branches both carried name identity and
collided in MIR/LIR consumers. Now every local binding reaching
the backend receives a unique $local.binding.N identity.

Exponent float literal: 0e9999_Float64 was misclassified by direct
as integer text (alphanumeric) so it never reached the
float parser. PRD semantics: zero with any exponent is accepted,
nonzero overflow and nonzero rounding to zero are rejected by sema.
Direct classification now relies on isValidFloatLiteralText, which
indeed demands a fraction or an exponent.

Scalar ref: object ref Int32 and the scalar family (Bool/Char/integer/
float) admitted exactly as the text emitter, the scalar value stored by-value
in an alloca of the inner type with no drop. Borrowed aggregates stay rejected:
their identity and mutation are not a by-value copy.

## 13. Addendum view shape + ref[s] — 2026-12-13

On the ratified design decision of 2026-12-13 16:18 WIB, view shape and ref[s] are admitted
as a unit; Arena stays rejected (self-reference postponed by the author).

The ABI is proven by the text emitter/LIR, not guessed: ref[s] Str is a slice
{ptr, i64} by value identical to Str; ref[s] scalar is the scalar value
by value; ref[s] shape is a struct copy by value for a local
object, ptr for a borrow parameter, struct by value for return.
A view shape is a named struct holding its fields' inner types (slice,
scalar, or the borrowed shape); parameter/return indirect for a
large view and direct for a small view, exactly LIR passKind. The LIR layout
records an 8-byte slot for a non-Str ref[s] field, but the emitter's LLVM
struct is the ABI truth, so admission uses the resolved field layout
for view shapes. Scope names (s/actual/borrow)
are canonicalised in admission because scope is a checker fact
(PRD Section 9), not an ABI fact; ref mut[s] stays parser-rejected and
borrowed fields in a normal shape stay sema-rejected.

A shared emitter bug found by an edge fixture: typeHasOwnedDrop and
emitOwnedDropAtAddress treated a view shape's scope argument as a
type argument, so a view with an owned field (String) never entered
uninitialized-aggregate tracking (construction dropped uninitialized
memory, text-path segfault) and its drop leaked. Fixed at the shared
source with regression fixture revise_view_refs_edge. View drop only
drops owned fields; borrows are never dropped.

## 14. Addendum plain heap Arena — 2026-12-14

On the ratified design decision of 2026-12-14 05:40 WIB (the best recommendation of the 2026-12-13 Arena
audit): the historical growable-heap Arena profile is ratified as the first
admission slice, declared experimental. Fixed-pool v1.6
(user buffer, `ref[a]`, full pool `Maybe`) and self-reference
(`Maybe[ref Node]`) stay separate author decisions, not done;
negative fixtures prove both stay rejected.

Locked contract: `Arena.new()` with no arguments; `alloc(ref Arena,
plain payload) -> ref T` directly read-only; `reset(ref mut Arena)`
lexical as today's checker; alloc failure aborts. Plain payload =
scalar/Char/Bool/float and shape/tuple/choice/array recursively containing plain;
String/Str/Anchor/Arena/Vec/Set/Map/Queue/ref/view/Span/
Range/Unit/unresolved generic rejected by sema because reset/free never
drops contents. The alloc/reset receiver must be a place (binding/field),
a temporary is rejected; discarding an Arena as a statement is rejected.

Two emitter audit holes decided from probes: a scalar literal alloc
is a legal surface, fixed in sema (integer literal -> Int32
with range check, float -> Float64, exactly Anchor.new). Reset as a
value is not a legal surface: a Unit binding is supported by no
backend (text emitter alloca void, admission rejects a Unit object), so
`Arena.reset(...)` as a value is rejected by a sema diagnostic; the general
user-function Unit binding gap is recorded, not silently fixed in this
slice.

Direct admission: Arena type a handle ptr 8 bytes owned-drop, builtins
Arena.new/alloc/reset exactly the text emitter ABI and runtime IR
(`claw.runtime.arena.new/alloc(ptr,i64,i64)/reset/free`, payload size/align,
stable addresses while growing). Admission re-verifies the
plain payload from LIR. Arena drop recurses through shape/tuple/choice
in both emitters; previously an Arena field leaked on the text path because
typeHasOwnedDrop did not know Arena. Pick/try over a ref choice and
object/scan ref Array are admitted because the alloc fixture proves them;
ref Array parameter/return stay rejected. The G2 label rises only for
this proven plain-heap slice (G2-ARENA-HEAP-PLAIN).
