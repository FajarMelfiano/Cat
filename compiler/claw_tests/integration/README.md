# v0.1–v0.3 composition integration gate

`run_composition_tests.py` is always called by `compiler/claw_tests/run_all_tests.sh`. Testing of later versions must keep running this gate: old evidence is preserved as an automatic regression, not treated as no longer needing testing.

## What actually runs

Every positive fixture must pass `check`, LLVM emission, native build, and execution with exact stdout. The default-build LLVM (llvm-direct-lld, no flag) must have an `@main` wrapper; that LLVM is then relinked with a Clang that can parse LLVM 23 IR at **O0 and O2** against `runtime-ir.ll` (the runtime IR text from the `claw-runtime-ir` helper beside `claw`; `CLAW_RUNTIME_IR` override) as a non-sanitizer optimizer check, plus **one whole-program combined-module sanitizer relink** per fixture (program+runtime combined and marked `sanitize_address` by the helper, relinked `-O0`; `-fsanitize` over separate IR instruments no memory access at all, and `-fsanitize=undefined` over IR creates no UBSan checks in LLVM 23). Every fixture produces four target executions when the sanitizer runtime is available: the default executable, the O0/O2 relinks, and one combined sanitizer relink. Two minimal cleanup fixtures are also relinked with a real `free` oracle at O0/O2 (four extra executions). LLVM module, LLVM executable, and executable artifacts are stored in `artifacts/` (not committed).

- `composition_core.cat`: functions and `if`/`pick` value choice, `Result`/`Maybe`/`try`, arrays across calls with indexed scan and assignment, nested tuple destructuring, and string views.
- `composition_workspace/`: manifest, import alias, a shared function through a sibling module, choice, `if`/`pick`, and range scan. Arrays across calls are in `composition_core.cat`, not the workspace fixture.
- `composition_ownership_ranges.cat`: owned `String` through choice, functions, and choice; a `Result` failure path with cleanup; a view from an owner that stays alive; valid/invalid UTF-8 `get`; Char scan across the surrogate gap; an inclusive UInt8 range up to 255; `loop`/`skip`/`stop`.
- `composition_implicit_result.cat`: `try` and implicit `Ok(...)` return in a `Result`-typed function, then a `pick` consumer; a regression for a type-context defect found while drafting the matrix.
- `try_cleanup_minimal.cat`: a 10-byte leak reproducer on main `f8816eb`; shorthand `try` fails after an owned local is created. `try_cleanup_manual_else.cat` is the equivalent control with `else error { return Fail(error) }`. Both must print `failure` then `after`, without forwarding guard use. The test-only oracle (`observe_cleanup.c`) must see guard cleanup **before** caller output, then error cleanup after its use: the runner renames `@free` calls in a copy of `runtime-ir.ll` to `@claw.observe.free`. The oracle still calls the real `free` and does not replace sanitizers on the production runtime.
- `composition_owned_result_loops.cat`: a former test-only workstream fixture that is now an active regression; owned choice through a local Result, `scan`/`loop`, `pick`, `skip`, `stop`, early return, and shorthand and explicit `else` success/failure paths.
- `try_cleanup_paths.cat`: owned parameters, an already-moved owner, a consumed local Result, a different caller success type, nested scope/shadowing, a branch with a local owner, chained `try`, an owned shape/choice containing `Anchor[String]`, borrowed views, and explicit `else` controls with `skip`/`stop`. Ten positive fixtures produce **44 target executions** when sanitizers are available (40 default/O0/O2/combined-sanitizer and four cleanup-oracle; the old count of 54 came from separate O0/O2 sanitizer relinks that instrumented nothing, migrated 2026-12-26).

Two companions are **mandatory**, not optional skips:

1. `run_negative_composition_tests.py`: 13 fixtures × `check`/MIR/LLVM/build = **52 checks**. Each rejection requires a matching complete diagnostic message, file/line/column location, nonzero exit, empty stdout, and no LLVM/executable. This includes borrowed-field shapes and not-yet-supported owned tuple projection/partial move. `try_shorthand_unit_function.cat` rejects `val value = try ...` in a Unit function; that fixture is not a test of `return try` syntax.
2. `run_pattern_oracle.py`: **100 deterministic cases**, seed `0xC0FFEE`, with an independent structure matcher over a bounded choice and nested-tuple domain (44 accepted, 56 rejected, 13 native build/run). It covers accepted, missing coverage, duplicate/unreachable, wildcard ordering and double catch-all, and native build/run of the accepted subset with exact stdout. This is not a mathematical proof of exhaustiveness for the whole language.

## Running

```bash
CLAW_EXE=/path/to/claw python3 compiler/claw_tests/integration/run_composition_tests.py
```

The sanitized host compiler is tested **separately** by the Linux CI `linux-sanitizers` job, which runs the whole suite with `ASAN_OPTIONS=detect_leaks=1:halt_on_error=1` and `UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1`. Target instrumentation does not replace compiler instrumentation, and vice versa.

The target sanitizer runtime is mandatory on Linux. On other platforms, the runner tries to compile/run a probe; only if the runtime is unavailable does the runner write an explicit **SKIP** with its reason. Plain O0/O2 remains mandatory. A Windows skip must not be reported as a sanitizer PASS.

## Acceptance boundaries

Only supported syntax enters positive fixtures. `String` uses `as_str()` for slicing/get; a temporary owned choice result is bound to a local before `pick`; views from different owners are not combined; a borrowed `Str` in a tuple and arbitrary owned aggregates are not a support promise. See the [acceptance matrix](../../../docs/compiler/v0.1-v0.3-acceptance-matrix.md) for the split between implementation, proposal, and remaining implementation boundaries after main integration.

Passing this gate means the named cases show no regression or sanitizer report on that run. It is **not** a statement that the whole PRD is finished or that the compiler is free of all code/memory bugs.
