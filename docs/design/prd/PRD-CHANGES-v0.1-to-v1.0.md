# C@ PRD changes — v0.1 to v1.0

This document is the work list: which PRD sections change, what they contain, when, and how completion is proven. Decision basis: *Paket Solusi C@ (final)*. Post-v1 items live in a separate document: *Roadmap C@ setelah v1*.

---

## 1. Doc-tests: real evidence that the PRD matches the compiler

**Current main PRD coverage** (`docs/design/prd/PRD.md`):

| Fence category | Count | Behavior |
| --- | ---: | --- |
| `cat` | 3 | Must pass `claw check` |
| `cat error: <message fragment>` | 1 | Must be rejected and the compiler output must contain the diagnostic fragment |
| `cat proposal` | 13 | Syntax not yet supported by the current compiler; skipped and reported with its line number |
| `text` | 2 | Target diagnostics and illustrative grammar, not a C@ program; skipped and reported |
| Unlabeled / unknown label | 0 | Fails the runner until its classification is fixed |

A fence tag states **test coverage against the compiler**, not whether a design decision has been ratified. So `cat proposal` does not lower a design decision's status, but it is also not implementation evidence.

The runner is `compiler/claw_tests/docs/run_doc_tests.py`, invoked through `compiler/claw_tests/docs/run_doc_tests.sh` and the full suite. It extracts Markdown fences, runs `cat`/`cat error:` blocks with `claw check`, checks the exit code and diagnostic fragment, and prints the count and lines of every skipped block. An unlabeled fence or an unknown label is a failure, not a silent exception.

**Validation of this slice:** four executable blocks are checked (three pass and one is rejected with the expected diagnostic); 13 proposal-syntax examples and two non-program blocks are recorded as skipped. This is not proof that every v0.1 or PRD feature is implemented.

---

## 2. Global changes (apply across the whole PRD)

**G2:** [FEATURE-STATUS.md](../FEATURE-STATUS.md) is the canonical home of status per independently testable slice. Semantic decision, implementation scope, acceptance evidence, remainder, and non-compiler dimensions have separate columns. One canonical label does not replace those columns. G2 is not closed merely because the ledger/validator exists; it needs a coverage audit, independent review, and Linux plus Windows UCRT64 CI on the same PR head.

| # | Change | Version |
| --- | --- | --- |
| G1 | Tag every code block (`cat`, `cat error:`, `cat proposal`, `text`) | v0.1 |
| G2 | Give every feature one status label: `[diterima compiler]`, `[diusulkan]`, `[diputuskan]` | v0.1 |
| G3 | Rewrite every `Tipe(field: ...)` to `Tipe.new(...)` (inside the defining module a `Tipe { ... }` literal is allowed) | v0.1 |
| G4 | Apply the casing rule: capitals only for type names + `Ok/Fail/Some/None`; user-made variants lowercase | v0.1 |
| G5 | `Maybe[T]` with `Some`/`None` variants is already used by the PRD (e.g. `Maybe[ref Node]`); make sure no `Option` name remains | v0.1 |
| G6 | One canonical `main` example: `fn main() -> Int32` with `return 0`; `fn main() {}` marked as a valid variant | v0.1 |
| G7 | Normalize the summary document's encoding to UTF-8; the summary document is generated automatically from `Ringkas:` lines | v0.1 |
| G8 | No `modules.cat`, `pub`, or `realm` in any example | v0.1 |

---

## 3. Changes per PRD section

The **Version** column splits in two: *D* = target for the PRD text change, *K* = target for compiler implementation, not proof that the work is done. The section numbers in this table come from the earlier PRD structure; the mapping to active PRD headings and their atomic evidence is in the [G2 ledger](../FEATURE-STATUS.md). Historical decision symbols and partial metadata do not become a second G2 label.

| § | Topic | Change | Version | Acceptance test |
| --- | --- | --- | --- | --- |
| 3 | Built-in types | `Char` = Unicode scalar; `Float128` literal; the name `Maybe` | D v0.1, K v0.4 | `cat` block passes |
| 4 | Literals and types | New literals `[]`, `vec[]`, `set()`, `map{}`; remove old `Vec[1,2,3]`, `Set[...]`, `Map{...}`; `Array[T, N]`; complete tuples; casing rule | D v0.1, K v0.3 | untyped empty literal → error |
| 5 | `try` | Only as a `val` initializer; identical error type; `else` block typed `Never` | D v0.1, K v0.2 | `var x = try` → error; `return try f()` → error |
| 6 | Modules and imports | Remove `modules.cat`/`pub`; one file = one module; import namespace; `super` for the same folder; cycle = error; private types do not leak through `share` | D v0.1, K v0.1 | module tests: cycle, leak, duplicate name |
| 7 | Conditionals | `if`/`pick` as values; direct `else if` | D v0.1, K v0.2 | `val x = if c { 1 } else { 2 }` passes; without `else` → error |
| 8 | Shape/choice | `Config` example rewritten; lowercase variants; `new` in `implements` | D v0.1 | example passes |
| 9 | Lifetime/borrow | Dataflow formulation; elision; `ref[s]` when ambiguous; `ref mut[s]` rejected | D v0.1, K v0.7 | Safe negative test suite |
| 10 | `foreign c` / `raw` | `foreign c` becomes the official form; `claw.toml` holds link options only; calls only inside `raw` | D v0.1, K v0.6 | call outside `raw` → error |
| 11 | `Anchor`, `scope`, Arena | `Node(...)` and `Cache(stored: ...)` examples rewritten to `.new(...)`; Arena labeled `[eksperimental]` and removed from the v1 gate; cycle examples (doubly linked, graph) replaced with `vec` + index | D v0.1, K v0.9 (audit) | examples pass; written audit |
| 12 | `Str` | Add escapes `\\n \\t \\\\ \\\" \\u{..}` | D v0.1, K v0.4 | string containing `\"` passes |
| 13 | Entry point | One canonical example (G6) | D v0.1 | example passes |
| 14 | Contract / implements | `T with Contract`; orphan rule; `Buffer`, `Circle` examples rewritten | D v0.1, K v0.5 | `implements` in a third module → error |
| 15 | Operator overloading | Operator and precedence table; `Vector2` example rewritten | D v0.1, K v0.2 and v0.5 | precedence table tests |
| 16 | Interpolation | f-string grammar, `{{ }}`, multiline | D v0.1, K v0.4 | `f"{{x}}"` → literal text |
| 18 | Cast `as` | Add narrowing rules | D v0.1, K v0.5 | conversion table tests |
| 19 | Defect | Distinguish debug and release for overflow | D v0.1, K v0.8 | debug test catches, release test wraps |
| 20 | Comments | `///` becomes documentation data; warning on non-`share` items | D v0.1, K v0.4 | `claw doc` produces output |
| 21 | Numeric literals | `_` separator, radix, suffix (the "exact type name" rule) | D v0.1, K v0.4 | `0xAB_CD`, `0xFF_UInt8`, `1_000` |
| 22 | `is` / identity | Only for `ref`; `Config` example rewritten | D v0.1, K v0.5 | `1 is 1` → error |
| 23 | `UInt` overflow | Add `checked_*`, `wrapping_*`, `saturating_*` | D v0.1, K v0.8 | table tests |
| 24 | Initialization | Remove the automatic-zero claim; `var x: Int32 = 0` example | D v0.1 | read before write → error |
| 25 | Destructuring | Full pattern grammar; `_` | D v0.1, K v0.3 | nested tuple tests |
| 26 | Range | `Range[T]`; `..` exclusive, `..=` inclusive; `in` | D v0.1, K v0.3 | `0..=255_UInt8` completes |
| 27 | `scan item, i` | `i: USize` from 0 | D v0.1, K v0.3 | range and array iteration |
| 28 | Chaining | One `try` = one `Result` | D v0.1 | example passes |
| 31 | Built-ins | Range indexing + `get` as one public sub-view form; collection literals as one construction form | D v0.1, K v0.3 | `text[2..5]`, `get` pass |
| 33 | Implicit return | Only the block's last expression | D v0.1, K v0.2 | mid-block expression → warning |
| 34 | `if`/`pick` expressions | Branch type rules, `Never` | D v0.1, K v0.2 | branches of different types → error |
| 35 | Bitwise | Precedence above comparison; integers only | D v0.1, K v0.5 | `a & b == c` reads as `(a & b) == c` |
| 36 | Compound assign | Left side evaluated once | D v0.1, K v0.2 | `a[f()] += 1` calls `f` once |
| 37 | `rewrite` | Label `[diusulkan]`, moved to the v1+ roadmap document | D v0.1 | no `cat` example in this section |
| 38 | Annotations | Built-ins only: `@constructor`, `@test`, `@deprecated`; the rest is roadmap | D v0.1, K v0.5 | `@constructor` creates `new` |
| new | Closure | New PRD section: short form and block form; capture borrows by default, `move` takes ownership; parameter type `fn(A) -> R` | D v0.1, K v0.5 | a closure mutating a borrowed variable → error |

Sections not in the table (§1, §2, §17, §29, §30, §32) are not part of the proposal audit. v0.1 task: check the casing rule and old examples there.

---

### Additional decision: integer division by zero (2026-10-18)

PRD §6 sets a runtime defect for built-in integer `/`, `%`, `/=`, and `%=` with a zero divisor, including constants in valid contexts, uniformly in debug/release. Floats stay IEEE-754; the signed-overflow rules and version boundaries do not change. Acceptance requires a constant/dynamic, signed/unsigned, short-circuit, compound/evaluate-once matrix, diagnostics and nonzero exit across platforms, and IR that does not execute an invalid operation. PR #23 is still open and is not credited to the main baseline. This decision does not complete the v0.8 milestone or provide a debug target profile.

## 4. Final milestones v0.1 to v1.0

| Version | Content | Completion evidence |
| --- | --- | --- |
| v0.1 | All PRD text changes (column D), doc-tests installed, modularity (K), the `new` rule | Every `cat` block passes; `error:` blocks are rejected |
| v0.2 | Group A–B operators, `if`/`pick` expressions, `Never`, the `try` rules, implicit return | Precedence table tests, branch tests |
| v0.3 | Tuples, ranges, `scan item, i`, collection literals, `Array[T, N]`, full patterns, slicing | Exhaustiveness property tests |
| v0.4 | Radix, `_`, suffixes, `Char`, escapes, f-strings, `///` | Lexer table tests |
| v0.5 | Group C–D operators, generic `with`, orphan rule, operator contracts, `@constructor`, closures | `new` boilerplate gone; `map`/`filter` with closures run |
| v0.6 | `foreign c`, built-in annotations | FFI negative tests |
| v0.7 | **Dataflow borrow checker** (CFG, liveness) replacing the per-block version | Safe negative suite still rejected; valid programs once rejected now pass |
| v0.8 | **Release optimization**: overflow wraps unchecked, `noalias` for `ref mut`, bounds checks dropped where proven safe | Core benchmarks; IR compared with equivalent C |
| v0.9 | Hardening: parser fuzzing, Arena audit, robustness testing | No crash from random input |
| **v1.0** | Release gate | Checklist below |

---

## 5. The v1.0 gate

- **Safe:** the whole negative test suite is rejected (use-after-move, dangling ref, mutable aliasing, read before init, out-of-bounds index, private-type leakage). No use-after-free or data race without `raw`/`foreign`.
- **Simple:** no two ways to do one thing; no boilerplate the compiler can generate; every PRD example passes the doc-tests.
- **Fast:** within ≤ 10% of equivalent C (clang -O3) on core benchmarks; release without overflow checks; `noalias` active; no hidden runtime cost.
- **Stability:** after v1, changes that break old code only through an *edition* (see the roadmap document).
- **Self-hosting prerequisite:** a sufficient standard library (file I/O, string builder, `vec`, `map`).

**Superseded 2026-12-23:** the self-hosting prerequisite item above is no longer a gate after v1.0. The staging in force under the ratified design decision: 0.1–0.3 language and lowering maturity, 0.4 Cat stdlib/IO/Set-Map/foreign prerequisites, 0.5 self-hosting begins (lexer/parser in Cat), then sema/ownership/backend, fully self-hosted toward 1.0 — complete when the bootstrap-built stage1 compiles itself into stage2, stage2 builds an equivalent stage3, and the full gate is green; LLVM/LLD remain foreign libraries and the C++ Claw remains the bootstrap until stage2 is proven. The §4 milestone table is kept as-is as an archive of the initial ordering; the governing reference is the [self-hosting decision of 2026-12-23](PRD.md#self-hosting-decision-23-dec-2026-starting-at-05-fully-toward-10). This is a staging decision only, not implementation evidence, and has no target date.
