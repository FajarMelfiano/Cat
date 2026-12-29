# C@ roadmap after v1

**Superseded banner (2026-12-19–21):** the Arena/Pool lines in this document (v1.6 "Arena officially first here" and the deferred-decisions table) have been replaced by the ratified final design decisions: `Arena[T]`/`Id[T]` final contract PRD section 21 and inline `Pool[T, N]` alongside it in PRD section 22 item 14, both accepted and implemented on the default backend (including a no-drop-payload `static` Pool through `take()`); the roadmap text below is kept as-is as a proposal archive, the governing reference is [PRD sections 21–22](../prd/PRD.md#21-final-arena-arenat-and-idt). Everything in this document has **design-proposal** status. Nothing is decided except: `rewrite` (macro) exists in v1.x. **Superseded 2026-12-23:** this document's post-v1 self-hosting placement (v1.1 standard library/tooling as prerequisite, v1.2 bootstrap, sections 2–3) is replaced by the ratified design decision — self-hosting starts at 0.5 (lexer/parser in Cat after the Cat stdlib/IO/Set-Map/foreign prerequisites at 0.4), then sema/ownership/backend, fully self-hosted toward 1.0; the governing reference is the [self-hosting decision of 2026-12-23](../prd/PRD.md#self-hosting-decision-23-dec-2026-starting-at-05-fully-toward-10). The section 1–3 text is kept as-is as a proposal archive, including the stage0–stage3 stages whose completion definition is now pinned in the PRD (stage1 compiles itself into stage2, stage2 builds an equivalent stage3, full gate green; LLVM/LLD remain foreign libraries; the C++ Claw is the bootstrap until stage2 is proven). This document is separate from *PRD changes v0.1 to v1.0* so v1 stays small and testable.

---

## 0. Ground rules for every post-v1 feature

A new feature only enters if it passes five requirements. This is also what keeps the risk small.

1. **Written design first**, including a list of what is deliberately not done.
2. **Negative tests**: programs that must be rejected (especially for Safe).
3. **Measurable Fast/Safe/Simple criteria** for that feature.
4. **Passes bootstrap**: the C@ compiler building itself still produces an identical binary.
5. **Edition:** after v1, changes that break old code only through an *edition* (a per-project language-version marker, e.g. `edition = "2027"` in the configuration). Old code still compiles under its old rules.

---

## 1. Version map

| Version | Feature | Why in this order |
| --- | --- | --- |
| v1.1 | Standard library and tooling (`fmt`, `doc`, `test`, language server) | Self-hosting prerequisite; tests "Simple" |
| v1.2 | **Self-hosting** (bootstrap) | The final test of the v1 slogan |
| v1.3 | **`rewrite` (macro)** | The expander is written in C@ itself |
| v1.4 | **Threading** (structured threads, mutex, atomics) | A safe concurrency foundation |
| v1.5 | **Channels** (message passing) | Moves ownership between threads |
| v1.6 | **Embedded profile** (`core`, no OS) | Microcontroller targets |
| v1.7 | **Async decision** | Only done if proven necessary |
| v2.0 | Formal verification, `ref mut[s]`, SIMD, additional backends | Long-term strengthening |

---

## 2. v1.1 Standard library and tooling

- **Library:** file I/O, string builder, `vec`, `map`, `set`, time, process arguments, `Maybe`/`Result` helpers.
- **Tooling:** `claw fmt` (one style, no options, for Simple), `claw doc` (from `///` on `share` items), `claw test` (from `@test`), language server (parameter-name inlay hints, which close the "no named arguments" risk).
- **Gate:** the C@ compiler can be written using only this library.

---

## 3. v1.2 Self-hosting

**Bootstrap stages** (staged compilation until the result is stable):

| Stage | Built by | Result |
| --- | --- | --- |
| stage0 | the current C++ compiler | initial binary |
| stage1 | stage0 compiles the C@ source | first C@ compiler |
| stage2 | stage1 compiles the same source | second C@ compiler |
| stage3 | stage2 compiles the same source | must be **byte-identical** to stage2 |

If stage2 and stage3 are identical (*fixed point*), the compiler is proven consistent with itself.

**Risk → mitigation**

| Risk | Mitigation |
| --- | --- |
| A stage0 bug descends into stage1 | The same test suite runs on stage0, stage1, and stage2; results must match |
| A language feature felt missing while writing the compiler | Record it as a finding; it enters the deferred list or the next edition, not a sudden patch |
| The old C++ compiler discarded too quickly | Kept until stage3 is identical across several releases |

---

## 4. v1.3 `rewrite` (macro)

**Goal:** generate code at compile time without sacrificing readability.

```cat proposal
rewrite repeat!(n: Int32, body: Block) {
    scan _i over 0..n { body }
}

fn main() -> Int32 {
    repeat!(3, { println("hi") })
    return 0
}
```

**Proposed rules**

- Expansion happens **before** type checking; the result is an ordinary AST then checked like hand-written code. So macro output has no Safe shortcut.
- **Hygiene** (name cleanliness): names created inside a macro cannot collide with names at the call site.
- A macro **cannot** do I/O or call outside code during expansion.
- **Expansion limits** (depth and node count) so a recursive macro does not spin forever.
- Error messages point at the **call site** and name the expansion, not into the middle of macro-generated code.
- User-made annotations (`@derive` etc.) are built on the same engine.

**Risk → mitigation**

| Risk | Mitigation |
| --- | --- |
| Macros hide bugs | `claw expand` shows the expansion result; a lint for macros generating more than N nodes |
| Confusing error messages | Every macro-generated node carries its origin location (*source span*) |
| The expansion engine becomes a complicated second language | The expander only manipulates the AST; no arbitrary logic |

---

## 5. v1.4 Threading

**Goal:** threads that are **data-race-free** by the type system, with no extra runtime cost.

**Existing foundation:** `ref mut` is exclusive, and the PRD already forbids a mutable global without a safe wrapper (e.g. `Mutex`).

**Two marker contracts** (derived automatically from type structure; final names decided later so they do not collide with the word `share`):

| Contract | Meaning |
| --- | --- |
| `Send` | a value may be **moved** to another thread |
| `Sync` | a `ref` to a value may be **used concurrently** from several threads |

**Structured threads**, using the existing `scope` so stack borrows are safe:

```cat proposal
fn sum_parts(data: ref Span[Int32]) -> Int32 {
    val (left, right) = data.split_at(data.len() / 2)
    scope s {
        val h = spawn[s](|| sum(left))   // closure borrows 'left'; scope waits for the thread
        val b = sum(right)
        val a = h.join()
        return a + b
    }
}

static counter: Mutex[Int32] = Mutex.new(0)     // mutable global only through a Sync type
```

**Compiler checks**

- `spawn` only accepts `Send`-typed arguments; borrows must be bound to a `scope` that will wait.
- Two threads must not hold `ref mut` to the same data; the dataflow borrow checker (v0.7) is extended across `spawn`.
- A mutable `static` without a `Sync` type = error.
- A defect in a child thread stops the whole program (the simplest and safest rule; the alternative of `join` returning a `Result` can be considered later).

**LLVM:** threads through the runtime (pthread or equivalent). Atomics use `atomicrmw`, `cmpxchg`, and `fence`. The default memory ordering is **seq_cst** (easiest and safest); explicit `acquire`/`release` for code that needs speed.

**Closures:** `spawn` accepts a closure (decided: C@ has closures). A closure capturing an owned value must be `move`, and is `Send` only if all its captures are `Send`.

**Risk → mitigation**

| Risk | Mitigation |
| --- | --- |
| A data race slips through | Negative tests (two `ref mut`, a non-`Sync` `ref` across threads, a bare `static mut`) + ThreadSanitizer on the runtime |
| Execution-order bugs hard to reproduce | Tests exploring thread execution orders (*schedule exploration*) for the core primitives |
| `seq_cst` slower than necessary | Used as the default; weaker ordering only explicit and documented |

---

## 6. v1.5 Channels (message passing)

Moving a value between threads **moves its ownership**, so no data is shared.

```cat proposal
val (tx, rx) = channel[Int32]()
spawn[s](producer, tx)               // tx is moved to producer
scan msg over rx { println(msg) }    // stops when every sender is done
```

- `channel[T]` only for `T: Send`.
- A value already sent cannot be used again by the sender (the existing *move* rule).
- **Risk:** deadlock cannot be prevented by types. **Mitigation:** bounded channels with `try_send`/`try_recv`, plus safe-pattern documentation.

---

## 7. v1.6 Embedded profile

**Goal:** C@ used without an OS and without heap allocation (microcontrollers).

- **Two library layers:** `core` (no allocation, no OS) and `std` (needs an OS and heap). An embedded program uses only `core`.
- Targets through an LLVM triple (for example ARM Cortex-M or RISC-V).
- `claw build --profile bare`: no thread runtime; register access through `raw`; interrupt handlers as special functions.
- **Arena officially first here**, as a fixed memory pool over a user-provided buffer (no heap). In v1 Arena is labeled experimental. Its model: data is filled once then only read (`ref[a]`), plain types only, and `alloc` uses `ref Arena` so `reset()` is rejected while references are active. A full pool returns `Maybe`, not a crash. A writable Arena waits for `ref mut[s]` (v2.0).
- **Risk:** the library splits in two. **Mitigation:** `std` only wraps `core`, so there is one source of truth for basic types; `core` tests run in an emulator.

---

## 8. v1.7 Async decision

`async/await` adds "function coloring" (an async function can only be called from async), which conflicts with Simple. Three options:

| Option | Strength | Weakness |
| --- | --- | --- |
| A. Threads + channels + polling I/O | Simplest; no new feature | Less efficient for tens of thousands of connections |
| B. `async/await` (state machines) | Very efficient for I/O | Function coloring; a more complicated compiler |
| C. Lightweight tasks (*green threads*) in the runtime | No coloring; user-friendly | A heavier runtime; a stack per task |

**Recommendation:** start from A. Move to B or C **only if** server benchmarks show a thread per connection is not enough. This decision is deferred until there is data.

---

## 9. v2.0 Long-term strengthening

| Item | Content | Gate |
| --- | --- | --- |
| Borrow-checker verification | A small formally checked model + differential testing against a reference | No unsafe program passes on a random test corpus |
| `ref mut[s]` | Scoped mutable borrows | Exclusivity proof, complete negative tests |
| SIMD | Vector types (`Vec4[Float32]` etc.) mapping to LLVM vectors | Numeric benchmarks |
| Additional backends | WASM, other backends through LLVM | The same test suite on every target |
| GPU / accelerators | Exploration only | Only if there is a real need from an AI project |

---

## 10. Deferred-decisions list

| Item | Interim decision | Target | Requirement |
| --- | --- | --- | --- |
| `Convert` contract (error conversion in `try`) | No silent conversion | v1.x | written design + negative tests |
| `Default` contract | No automatic zero | v1.x | type list + generic behavior |
| `open shape` (outside literal for pure data) | None | v1.x | only if lint + inlay hints prove insufficient |
| `fn f[N]` (const generic on a function) | Use `Span[T]` | v1.x | a real need from the library |
| Closures (anonymous functions) | Decided to exist, Rust-like syntax, short and block forms | v0.5 | the `spawn` note in the v1.4 section |
| User-made annotations | Built-ins only | v1.3 | macro engine complete |
| Thread contract names | Decided: `Send` and `Sync` | v1.4 | no collision with `share` |
| Other collection literals (`Queue`) | `Queue.new()` | v1.x | consistency with `vec`/`set`/`map` |
| Narrowing `as` | Decided: defect in debug, truncated in release; safe conversion through `to` returning `Maybe` | v0.5 | conversion table tests |
| Arena | Experimental in v1; official in v1.6 as a fixed memory pool (fill once, read only) | v1.6 | `alloc` uses `ref Arena`; plain types only |
| Arena for the compiler AST | Use `Anchor` or `vec` + index | v1.2 | a decision based on compile-time data |
