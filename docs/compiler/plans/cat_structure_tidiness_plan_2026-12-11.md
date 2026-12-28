# Cat structure/name tidiness plan — 2026-12-11

> **Banner (updated 2026-12-24):** this dated plan document is historical. The C runtime and the legacy `--native-backend=clang` path are retired (the flag is rejected as a generic unknown build option; the only backend is `llvm-direct-lld`); the no-LLVM variant is frontend-only; Phase 4 finished on 2026-12-20: the `llvm-object`/`llvm-direct` tokens, the text emitter, and the old IR command aliases are retired (since 2026-12-23, generic unknown options/commands), with no external `clang` link. Mentions of legacy/the C runtime below read as the state when the plan was written, not the current contract — see `docs/compiler/STATUS.md` and `docs/getting_started/CLI.md`.


The author's libwk standard: real folders per responsibility, build logic
delegated to CMake fragments, one source of truth for the source list,
descriptive snake_case, no slang abbreviations, short technical comments,
an unused-code + includes check after every slice, a tidy tree rather than
merely passing tests. Audit recorded after the Phase A baseline
(`~/workspace/cat-e2e-20261211/09-baseline-numbers.log`,
`10-structure-audit.log`).

## Verified facts
- `compiler`: 46 files, 24,145 lines, folders
  analysis/ast/codegen/diagnostics/driver/ir/lexer/parser/workspace.
  File names are already descriptive snake_case almost everywhere.
- Largest files: analysis/sema.cpp 5,077, ownership.cpp 1,792,
  ir/oir.cpp 1,783, parser.cpp 1,282, types.cpp 1,253,
  driver/main.cpp 1,107, ir/lir.cpp 1,090, workspace.cpp 928,
  codegen/llvm_emit.cpp 914, llvm_values.cpp 862, llvm_types.cpp 753,
  llvm_control.cpp 706, llvm_internal.h 607, workspace/config.cpp 574,
  lexer.cpp 531, ir/air.cpp 492, driver/native_build.cpp 464.
- CMake: `CMakeLists.txt` (54 lines) holds the `claw_frontend` source list
  directly; `compiler/claw_cmake/NativeObject.cmake` (87 lines)
  is the only fragment. There are no per-module fragments yet.
- Internal naming debt: `LirRealm`/`entryRealm`/`RealmDecl` (legacy
  "realm"), the `look`/`edit` prefixes in the emitter, `sema` as an
  abbreviation, `oir`/`air`/`lir` as IR abbreviations (accepted as domain
  terms, but spelled out in documentation), `makeTempLlPath` dead code in
  the driver.
- Test artifacts in the tree are intentional behaviour (AGENTS.md).

## Tidiness map (separate slices, not mixed into the native diff)
In order, each a git mv + updating every reference
(#include, CMake/source list, tests, docs, changelog paths) +
default + object build + the relevant suite against the baseline:

1. Per-module CMake fragments: `compiler/claw_cmake/FrontendSources.cmake`
   (the one source of truth for the frontend source list),
   `compiler/claw_cmake/NativeObject.cmake` stays for SDK/object/direct.
   CMakeLists.txt only orchestrates. No file renames.
2. Split `analysis/sema.cpp` (5,077) by real responsibility
   (from the existing function structure): `sema_types.cpp` (type/
   scope/must-use helpers), `sema_declarations.cpp` (registering prelude/
   imports/casing/signatures), `sema_expressions.cpp`,
   `sema_statements.cpp`, `sema_calls.cpp`, `sema_shapes.cpp`
   — final names follow the actual function boundaries when the slice
   is done, with a shared `sema_internal.h` header if needed.
   This is the largest and riskiest slice: its own gate, not
   merged with a native slice, not cut arbitrarily by line count.
3. Next splits by size+risk: ownership.cpp, oir.cpp,
   parser.cpp, types.cpp, main.cpp (CLI parsing vs commands),
   lir.cpp, workspace.cpp, llvm_emit/values/types/control
   (the text emitter shrinks naturally as direct takes over;
   do not do a large refactor of an emitter that will be replaced).
4. Rename the naming debt: realm -> module (LirModule/entryModule,
   RealmDecl -> ModuleDecl) and remove the look/edit prefixes, as a
   separate pure-rename diff after the splits are stable; user-facing
   diagnostics must not expose legacy names.
5. Delete proven dead code (makeTempLlPath) + check unused
   code/includes in every slice, with grep evidence of 0 callers.

## What is done in this first native slice
New code is born tidy: `codegen/llvm_direct.h`,
`codegen/direct/admission.*`, `codegen/direct/types.*`,
`codegen/direct/builder.*`, `codegen/native_object_internal.h`;
next `native/link/`, `native/runtime/`. No renames/
splits of old files in this feature diff, so the diff stays reviewable by
the maintainer.
Tidiness diff stats are reported separately from the feature diff.
The remaining large files above are not tidied in this slice, for this
reason: the author's order — baseline, design, measured native slice
first; the large tidiness work is its own next slice, not silently
postponed and not simplified.
