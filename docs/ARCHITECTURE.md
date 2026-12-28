# C@ Compiler Architecture

**Last updated:** 2026-12-26. Implementation status lives in [`docs/compiler/STATUS.md`](compiler/STATUS.md); this document describes how the compiler is put together, not the complete language design or a production-readiness claim.

## Status and sources of truth

C@ is an in-progress systems language and compiler. The approved language direction is documented in [`docs/design/prd/PRD.md`](./design/prd/PRD.md), with version sequencing and acceptance boundaries in [`docs/design/prd/PRD-CHANGES-v0.1-to-v1.0.md`](./design/prd/PRD-CHANGES-v0.1-to-v1.0.md) and post-v1 staging in [`docs/design/roadmap/ROADMAP-v1-plus.md`](./design/roadmap/ROADMAP-v1-plus.md). Those documents describe decisions and targets; implementation status is established here from compiler code, tests, and [`docs/changelog/`](./changelog/).

The currently verified implementation includes a revised syntax subset, workspace entry validation, semantic analysis, path-oriented ownership checks, HIR/MIR/LIR lowering, LLVM IR emission, and native executable generation for tested cases. It does **not** implement every ratified or proposed language feature. In particular, the full collection/builtin surface, broad lifetime inference, and broader raw/FFI lowering remain bounded or incomplete (the final typed `Arena[T]`/`Pool[T, N]` surface is implemented natively; see STATUS). See [`docs/compiler/STATUS.md`](compiler/STATUS.md).

## System shape

```mermaid
flowchart TD
    A["C@ source (.cat) / workspace (claw.toml)"]
    B["input resolution and package/module loading"]
    C["lexer -> parser -> AST"]
    D["semantic analysis (types, names, imports, visibility, constructs)"]
    HIR["HIR (claw hir)"]
    E["ownership / borrow checking (supported checked paths)"]
    F["MIR (typed/lowered control flow, bindings, drops, choices, try)"]
    G["LIR (backend-facing blocks, layouts, ABI and safety metadata)"]
    H["LLVM IR"]
    LLVM["claw llvm output"]
    I["llvm-direct-lld only backend (direct LLVM + IR runtime + in-process LLD)"]
    J["native executable (.exe only on Windows; no extension on Linux/macOS)"]

    A --> B
    B --> C
    C --> D
    D --> E
    D --> HIR
    E --> F
    F --> G
    G --> H
    H --> I
    H --> LLVM
    I --> J
```

The stages are implemented in [`compiler/`](../compiler). The command driver is [`compiler/claw_driver/main.cpp`](../compiler/claw_driver/main.cpp) with helpers in `compiler/claw_driver/driver_output.cpp`, `driver_paths.cpp`, `driver_entry.cpp`, `driver_cli.cpp`, `driver_run.cpp`, `driver_fmt*.cpp`, and `driver_dead_code*.cpp` (shared declarations in `driver_internal.h`); it owns command dispatch, project validation, diagnostics, and orchestration. The native link boundary is [`compiler/claw_driver/native_build.cpp`](../compiler/claw_driver/native_build.cpp).

## Frontend and workspace ownership

### Input and workspace loading

[`compiler/claw_driver/workspace/`](../compiler/claw_driver/workspace) (loader sources in `workspace/config.cpp`, `workspace/workspace_helpers.cpp`, `workspace_paths.cpp`, `workspace_module.cpp`, `workspace_exports.cpp`, `workspace_imports.cpp`, and `workspace_load.cpp`; shared declarations in `workspace/workspace_internal.h`) resolves a file or workspace path, parses `claw.toml` when present, discovers the root `main.cat`, and constructs the loaded project and module graph. The current workspace contract is deliberately explicit:

- the root `main.cat` is the entry module;
- exactly one valid `fn main` is required in the entry unit;
- `main.cat` is not a normal importable module surface;
- each `.cat` file is one module, with parent directories forming its namespace;
- `share` controls importable declarations; imports are path-based and may require aliases;
- module cycles, invalid `super` paths, and private type/item leakage are rejected by the frontend tests.

This is a file/module graph, not a separate `modules.cat` manifest model. The loader and config parser are separate from parsing a source file so `validate` can run exactly the `check` stages (MIR gate included) plus entry validation without native code generation.

### Lexer, parser, AST

[`compiler/claw_frontend/lexer/`](../compiler/claw_frontend/lexer) tokenizes source and handles literal escape support. [`compiler/claw_frontend/parser/`](../compiler/claw_frontend/parser) parses one file into the AST declared in [`compiler/claw_frontend/ast/ast.h`](../compiler/claw_frontend/ast/ast.h). The parser owns grammar recovery and constructs declarations, types, statements, expressions, `if`/`pick`, `try`, scopes, imports, shapes, choices, contracts, and implementations. Parser diagnostics retain source spans for later formatting.

### Semantic analysis

[`compiler/claw_semantic/type_checking/sema/`](../compiler/claw_semantic/type_checking/sema), together with [`compiler/claw_semantic/type_checking/types/`](../compiler/claw_semantic/type_checking/types), [`choice_utils.cpp`](../compiler/claw_semantic/type_checking/choice_utils.cpp), [`builtin_methods.cpp`](../compiler/claw_semantic/type_checking/builtin_methods.cpp), and [`numeric_literals.cpp`](../compiler/claw_semantic/type_checking/numeric_literals.cpp), resolves names and types and validates language rules. This includes nominal identity across modules, visibility, generic arguments, choice/pattern rules, `Result`/`Maybe` handling, `try` constraints, must-use checks, shape restrictions, and the currently supported builtin methods. Diagnostics are structured in [`compiler/claw_frontend/diagnostics/`](../compiler/claw_frontend/diagnostics).

Semantic analysis is instantiated per loaded unit, with imported bindings and target information supplied by the driver. It is therefore not a single global AST pass: workspace loading establishes the graph and each unit's analyzer validates its local source against that graph.

## Ownership and borrowing analysis

Ownership analysis is implemented by [`compiler/claw_ownership/`](../compiler/claw_ownership). The checker tracks binding identity and ownership-sensitive uses, including moves, drops, returned values, `Result`/`try` consumption, path-based field overlap, mutable borrowing, and escape diagnostics for the supported subset. [`scope.h`](../compiler/claw_semantic/name_resolution/scope.h) and [`scope.cpp`](../compiler/claw_semantic/name_resolution/scope.cpp) carry scope/view-shape information used by scoped references.

The user-facing model aims for explicit ownership with implicit lifetimes, no GC, and explicit unsafe boundaries. The implementation should be read as a bounded checker, not as proof that every ownership scenario is covered. Current validated paths include `ref`, `ref mut`, scoped references, local borrowed aggregates (`view shape[s]`), tested direct scoped types and nested forms such as `Box[Name[s]]`, `Anchor.new(value)`, and relevant negative tests. Generic shape literals in nested scoped forms require an expected concrete type; general lifetime inference is not implemented. The final Arena surface is implemented and admitted by the only backend: typed `Arena[T]` with `alloc` returning `Id[T]`, owned payloads (including `Unit`/zero-size and owned closures) dropped in reverse order at `reset`/scope exit, self-referential payloads through `Id[T]`, and inline `Pool[T, N]` with the identical API plus static `take()`; threading runtime remains staged (Send/Sync facts are auto-derived).

The code and test layout intentionally distinguish semantic analysis from ownership analysis. For example, the current `hir` path can emit after semantic analysis without running the ownership pass, while the checked frontend/MIR/native paths exercise ownership-sensitive behavior. Do not infer ownership coverage from a HIR dump alone.

## Intermediate representations and backend

The IR layers are explicit and inspectable:

- **HIR (high-level IR):** [`compiler/claw_ir/hir/hir.h`](../compiler/claw_ir/hir/hir.h) and `hir.cpp` print a representation close to the analyzed AST. It is useful for frontend/semantic inspection.
- **MIR (mid-level IR):** [`compiler/claw_ir/mir/mir.h`](../compiler/claw_ir/mir/mir.h) and [`compiler/claw_ir/mir/`](../compiler/claw_ir/mir) represent typed operations such as bindings, stores, returns, drops, branches, scans, picks, `try`, choice construction, and calls. MIR carries binding keys and ownership-relevant operations used by later stages.
- **LIR (lowered/backend IR):** [`compiler/claw_ir/lir/lir.h`](../compiler/claw_ir/lir/lir.h) and the `compiler/claw_ir/lir/` sources (`lir_helpers.cpp`, `lir_calls.cpp`, `lir_lower.cpp`, `lir_format.cpp`, `lir_program.cpp`; shared declarations in `lir_internal.h`) provide backend-facing basic blocks, calls, control flow, layouts, linkage, safety tags, and ABI metadata. The MIR formatter and golden tests make this lowering inspectable.

[`compiler/claw_backend/codegen/`](../compiler/claw_backend/codegen) lowers the backend representation to LLVM IR. Lowering is the direct builder under `compiler/claw_backend/codegen/direct/` (admission + LLVM Module API construction); `claw llvm` prints that builder's verified IR, exactly what a debug build lowers (`--release` prints the exact merged whole-program module a release build links). The text emitter was removed in Phase 4 (2026-12-20). A build writes the executable and its implicit `.cat.o` object only -- no `.ll` file and no materialized IR text; `claw llvm [--release] <input>` prints IR on demand (the exact whole-program module with `--release`).

## Runtime and ABI boundary

There is no C runtime: it was retired on 2026-12-20 (Phase 3) together with the legacy clang backend path, and there is no backend-selection flag (unknown options are generic errors) (the only backend is the default `llvm-direct-lld`). The product runtime is emitted by Claw itself as LLVM IR (a separate runtime object in debug builds; merged into the one whole-program module, internalized outside the audited preserve list, in release builds) (byte/integer output, heap allocation/free for `Anchor`, buffer/slice representations, Arena support, and defect traps; only libc is called), so no runtime source is bundled or copied beside the compiler. The `compiler/claw_runtime/` tree holds staged future runtime areas only. Phase 4 slices 2-4 completed 2026-12-20: `llvm-direct`/`llvm-object` tokens retired (no deprecation pause; generic unknown build options since 2026-12-23), external-`clang` link tail and text emitter removed, `claw llvm` prints the direct builder's verified IR (same admission as build), the old IR-command alias retired (a generic unknown command since 2026-12-23), frontend-only variant rejects `claw llvm` honestly. The only backend is `llvm-direct-lld` (no external `clang`).

The type system records layout and ABI metadata in [`compiler/claw_semantic/type_checking/types.h`](../compiler/claw_semantic/type_checking/types.h). Current pass categories are `Void`, `Scalar`, `Direct`, `Indirect`, and `Borrow` (with `Unknown` for unresolved cases). LIR carries pass kinds for parameters and return values. LLVM type lowering uses that metadata to choose direct values, indirect storage/pointers, or borrow-pointer forms; aggregate and choice layouts are represented explicitly rather than treated as an undocumented C ABI.

This is an internal compiler ABI for the generated code, not a promise of a stable external C ABI. `foreign c` and `raw` are explicit language boundaries, and the documented native support is limited to the currently typed/tested subset. Do not treat the IR-runtime functions, generated symbol names, or LIR pass categories as a versioned public ABI.

## Native toolchain

The project is built as a C++20 CMake target. [`CMakeLists.txt`](../CMakeLists.txt) builds the `claw_frontend` library from frontend, analysis, IR, codegen, workspace, and diagnostics sources, then links the `claw` executable with `Threads::Threads`. The current [CI matrix](../.github/workflows/ci.yml) uses Clang, CMake, and Ninja on Linux; Windows jobs are parked disabled and Windows has no native backend until a product Windows backend exists. See [Building](getting_started/BUILDING.md).

For `claw build`, the driver performs input resolution, project loading, entry validation, semantic checks, ownership checks, and LIR lowering, then builds with the only backend, `llvm-direct-lld` (direct LLVM module construction, IR runtime, in-process LLD, no external `clang`; GNU/Linux x86_64). The legacy clang backend was retired on 2026-12-20 (Phase 3), the transitional backend tokens in Phase 4 (2026-12-20), and the last single-value selection flag on 2026-12-25: there is no backend-selection flag, and an unknown option is a generic error tutoring `claw build [--release] <input> [output]`. Plain `claw build` selects the debug/unoptimized native profile and `--release` the optimized profile; neither is complete PRD debug/release language semantics. The default output name carries the target OS executable suffix (`.exe` on Windows, no extension on Linux/macOS; `nativeExecutableSuffix` in `claw_driver/native_build.h` is the one place that decides it), and an explicit output path is used exactly as given.

The product build links the exact LLVM 23.1.3 SDK into the compiler (CMake default; `-DCLAW_WITHOUT_LLVM=ON` is the explicit frontend-only variant: check/fmt/doc/mir-check and IR inspection work, native build/run and every `llvm-*` backend are rejected honestly with a diagnostic naming the rebuild with the exact LLVM SDK 23.1.3, never a silent fallback). Admission boundaries are rejected before artifacts are overwritten; the final Arena surface is inside the admission. Windows has no native backend until a product Windows backend exists, and Windows CI stays parked disabled; GNU/Linux x86_64 is the only proven target.

## Tests and evidence

The active runners are intentionally layered:

- [`compiler/claw_tests/docs/`](../compiler/claw_tests/docs) checks tagged executable/documentation examples and the `doc` command;
- [`compiler/claw_tests/semantic/`](../compiler/claw_tests/semantic) covers parsing, semantic rules, module/workspace behavior, diagnostics, and negative cases;
- [`compiler/claw_tests/ir/`](../compiler/claw_tests/ir) checks MIR formatter/golden behavior;
- [`compiler/claw_tests/codegen/backend/`](../compiler/claw_tests/codegen/backend) checks LLVM IR markers and backend regressions;
- [`compiler/claw_tests/codegen/native/`](../compiler/claw_tests/codegen/native) builds and executes supported native fixtures, including tested workspace and scoped-type paths;
- [`compiler/claw_tests/cli/`](../compiler/claw_tests/cli) checks build-status CLI behavior;
- [`compiler/claw_tests/run_all_tests.sh`](../compiler/claw_tests/run_all_tests.sh) runs the documented suites in order.

Backend tests intentionally retain `.ll` artifacts, and native tests retain generated `.ll` and executable artifacts for inspection. Test success demonstrates the covered fixtures and assertions; it is not evidence that the language is complete or that untested programs have production guarantees.

## Known boundaries

The following boundaries are intentional and should remain visible in architecture discussions:

1. The approved PRD contains staged items and proposals that are not all implemented. Doc-test labels distinguish executable examples from proposals; they do not turn a proposal into compiler support.
2. Native coverage is a supported subset: single-file programs, simple root-entry workspaces, tested `Maybe`/`Result` paths, runtime printing, direct arithmetic/calls, and validated scoped-type fixtures. Full imported-workspace native coverage, broad aggregate construction, the complete collection/builtin surface, and broad raw/FFI lowering are not claimed.
3. General lifetime inference and every aggregate/escape pattern are not implemented; scoped support is validated only in documented cases.
4. The final `Arena[T]`/`Pool[T, N]` surface is implemented natively (owned/`Unit`/zero-size/`fn` payloads, `Id[T]` self-reference, static `take()`); no stable public ABI or API-stability guarantee is promised for it yet.
5. The only backend (`llvm-direct-lld`, GNU/Linux x86_64, the only proven target) needs no external `clang` or linker; there is no backend-selection flag (an unknown option is a generic error). No stable public ABI is promised.
6. Architecture descriptions must be checked against code, tests, and changelog entries as the compiler evolves.

## Useful entry points

- [`README.md`](../README.md) — user-facing status and language overview.
- [`CONTRIBUTING.md`](../CONTRIBUTING.md) — how to build, test, and propose a change.
- [`compiler/README.md`](../compiler/README.md) — compiler directory map.
- [`docs/compiler/STATUS.md`](compiler/STATUS.md) — implementation status and boundaries.
- [`docs/compiler/frontend-safety-status.md`](compiler/frontend-safety-status.md) — safety verification notes.
- [`docs/changelog/`](./changelog/) — dated implementation evidence and regressions.

## Ownership-checking split contract (ratified design decision, 2026-12-18)

- Simple checks and early ownership/borrow diagnostics in semantic and HIR (`compiler/claw_semantic/`, `compiler/claw_ir/hir/`).
- The main checking that needs a CFG, dataflow, and variable-use analysis in MIR (`compiler/claw_ir/mir/analysis/{move_analysis,borrow_check,lifetime_analysis,drop_analysis}`).
- Honest state today: HIR is the analyzed-AST stage, MIR the typed/lowered stage, LIR backend-facing. The main ownership checker is still in `compiler/claw_ownership/` over AST/sema (path-oriented), not yet full MIR analysis; the `compiler/claw_ir/mir/{builder,representation,transform}` and `compiler/claw_ir/hir/{lowering,representation}` folders are staged markers for that plan, not a claim that they already exist.
- First real MIR slice (2026-12-18): the MIR CFG (`compiler/claw_ir/mir/analysis/mir_cfg.{h,cpp}`), structural validation (`compiler/claw_ir/mir/validation/`), and per-binding drop-state dataflow (`compiler/claw_ir/mir/analysis/drop_analysis/`) run as a pipeline gate at the MIR -> LIR boundary and in the internal `claw mir-check` mode. Definite findings (double-drop, use-after-drop, missing jump targets, etc.) stop lowering as an internal error; "maybe" findings are only notes. The main move/borrow/lifetime checking had not yet moved to MIR at that point because MIR operands carried no pass-kind/move markers.
- Second MIR slice (2026-12-19): MIR operands now carry place-category markers (`MirPlaceKind`: plain/owned/ref/ref mut/carrier) and explicit use markers (`MirUseKind` for `ref`/`ref mut`), stamped at lowering. Move-state dataflow (`analysis/move_analysis/`: use-after-move, drop-after-move) and liveness-based borrow checking (`analysis/borrow_check/`: owner mutation/move/drop while a borrow is live, two `ref mut`s, a shared borrow while a `ref mut` is live; reborrows under a live borrow are excepted, owner reads are not a conflict) run at the same gate. This is not full MIR ownership: the main lexical checker with tutor diagnostics remains in `compiler/claw_ownership/`. Later slices closed builtin/foreign/closure/print call arguments, pick/try scrutinee consumption, scan borrows, and field-path precision (2026-12-23), then carrier provenance/inherited pick-try/closure-capture/branch-merge/parameter/static tokens and scan/reborrow parameter roots (2026-12-23, two parallel slices merged; a corpus sweep of the merged tree: untracked-borrow-bindings 0, 837 tracked borrows over 468 files reaching MIR out of 1,224 corpus files, definite 1 = a known closure-escape true positive); closure-call-result borrows are tracked as a capture+argument may-set, and anonymous-temporary projections plus literal/temporary scans without a named root are tracked rooted at their own temporary slot (`$anon:%tN`, 2026-12-25; storing their borrow beyond the creating construct remains a definite escape), so the untracked residual counted in the `claw mir-check` report is only sources without followable provenance stamps. Lifetime analysis remains staged/internal.
- Surface philosophy: lifetimes are removed from the user surface; the compiler handles them. Error messages never discuss lifetimes; an error points at the problem with a tutor/correct way. The internal name `lifetime_analysis` is allowed; it is not a user message.
