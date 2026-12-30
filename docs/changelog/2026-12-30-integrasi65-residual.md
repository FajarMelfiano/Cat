# Integrasi65 residual: call-result return counts, returned views, target side scans, order-free dedup, nested tuple assignment — 2026-12-30

Lane residual on integrasi64 (`6527721c`). The
integrasi64 residual list named the conservative
families this lane closes: a scan over a local
whose count comes from a call result, the
body-diagnostic dedup needing the helper checked
before the call site, a side scan over the proven
target itself, and nested tuple projection
assignment rejected by name. Probing the basis
binary also confirmed the neighbouring forms:
a store inside a scan over a helper-returned or
closure-returned view, a shared borrow of the
target handed to a side call, and
`kept.span().len()` beside the store each stayed
conservative, and a store inside a scan over the
target reported both the body borrow conflict and
the guarded call-site conflict. Every dangerous
neighbour probed (maybe-empty and popped/drained
returns, empty forwarded views, a pop or second
store inside the target scan, a `val` tuple root)
stayed rejected.

## Return-count summary

A local callee whose every return path proves the
result's element count now proves a scan over the
call result exactly as a scan over a literal does:
an exact count (a nonempty literal, a local bound
from one, counted push/pop on the way out), a
nonempty lower bound (branch returns that disagree
but are each at least one), or a forward of one
parameter place (`return xs`, `return xs.span()`),
which records the same nonempty precondition a
scan over that place records, discharged from the
caller's exact-count proof. The summary is a
bounded walk over the callee body alone
(`ownership_borrow_helper_return_count.cpp`):
bindings, assigns, counted mutations, branches,
loop/scan merges, nested helper summaries to the
same depth cap as the store proof; anything
unlisted — a drained local, a recursive return, a
maybe-empty branch — is unproven, never guessed.
It lands at a binding, an assign, and a direct
scan iterable, so `val ys = make_xs()`,
`ys = make_xs()`, and `scan n over make_xs()` are
all exact, and a forwarded view bound to a local
aliases its parameter place exactly as a direct
`span()` binding does.

A side closure whose body hands back one place
(`val get = || xs.span()`) is the same forward
without a callee body: scanning `get()`, a local
bound from it, or an alias copy of the closure is
a scan over the place, conditional on the same
precondition, and calling it mutates neither the
place nor its captures in the proof state.

A shared borrow argument is a side form beside
the store (`view_of(ref xs)`, `poke(ref kept)`):
it only reads through the view, exactly as passing
a `ref` parameter place already did; a `ref mut`
borrow keeps the conflict, and a borrow of the
proven target is decided by the target scan, which
now admits it as a header-like read. A header read
through a full span (`kept.span().len()`) and of a
side call result (`view_of(ref xs).len()`) is exact
the same way.

## Target side scan

A scan over the proven target itself, or its full
`span()`, beside or after the unconditional store
is a read-only place iterable: it drops, extracts,
and stores nothing, and the body statements are
judged on their own by the walk, so a pop, a
second store, or a store of another element inside
that scan still keeps the conflict through its own
arm. Scan iterables are scanned separately from
side expressions for exactly this distinction; a
call that could drain the target or a `clone()`
copying its elements out keeps the ordinary
side-expression rule.

## Order-free dedup

The body-diagnostic dedup records its candidate at
the guarded call — the value parameter and every
`ref mut` parameter the store could target — and
decides after every declaration is checked, so a
helper defined after its caller dedups exactly as
one defined before it: the capture-beside-store
form reports the body `CAT0202` alone, the
skip-after-store form the body `CAT0201` alone,
and a store inside a scan over the target reports
the body borrow conflict alone instead of
restating it at the guarded argument. The body
error still rejects the program; nothing is
admitted by the dedup.

## Nested tuple assignment

Nested tuple projection assignment
(`pair.1.0 = ...`, compound included, deep, through
a shape field, and replacing a closure element) is
admitted end to end: sema judges mutability from
the root place exactly as for nested field
assignment, and MIR already lowers the nested
object as its place address, so the store drops
the old element exactly once. A `val` or shared
root stays `CAT0112`/`CAT0202`, and an owned
non-plain tuple field stays `CAT0111` at the type.
The syntax appendix entry widens with no new entry
(198 entries, 128N/6C/62R/2?); the G2 ledger is
unchanged.

## Fixtures

One legal native fixture
(`revise_i65_residual_native.cat`, 48 stdout
lines, exact debug and `--release`) covering the
target side scans, the call-result forms, the
forwarded/helper/closure-returned views, the
shared-borrow side call, and nested tuple
assignment, registered in the frontend, native
direct, and mir-check harnesses. The old
nested-tuple rejection fixture changed from fail
to pass and was renamed accordingly. Eight bad
fixtures: a maybe-empty call result, empty
helper/closure views, a popped return, and a store
inside a scan over the target, each exactly one
`CAT0202`; capture-beside-store and skip-after-
store with the helper defined after the caller,
exactly one body `CAT0202`/`CAT0201`; a nested
tuple store on a `val` root, `CAT0112`.

## Gate

- Product build rc=0 with clang++ 23 + LLVM
  SDK 23.1.3 (clang 18.1.3 and ninja were lost
  in a VM reset and the apt mirror was
  unreachable from this lane; the gate binary
  is the SDK compiler, not the CI compiler).
- Frontend suite full: `[frontend/pass] 2093
  counted cases` rc=0 (2084 basis + 1 legal +
  8 bad i65; the nested-tuple fixture changed
  fail to pass in place).
- Native direct suite full rc=0, including the
  i65 fixture exact debug and `--release`
  (48 stdout lines).
- Mir-check suite rc=0, including the i65
  fixture.
- Ctest relevant subset 7/7 rc=0
  (mir-analysis, driver-fs, syntax-form
  inventory, frontend-inventory audit,
  diagnostic quality, property-fuzz gate,
  native-object API); syntax inventory guard
  and robustness (52 cases) rc=0.
- Doc tests rc=0; `check_syntax_appendix.py` ok,
  198 entries 128N/6C/62R/2?, basis bumped to
  `6527721c`.

## Honest residual

- A `Span` alias of a container whose element may
  carry closure provenance (`val v = kept.span()`
  over `Vec[Bag]`, then `kept.push(bag)` after
  `v`'s last use) still keeps the borrow to the
  end of its scope in the main ownership checker,
  so the alias form of the target side scan
  reports that one body conflict; the direct and
  `span()` scan forms are exact. The same
  conservatism covers `kept.span()` bound beside
  the store.
- Calling a stored element closure inside a side
  scan over the target (`other.fs[0]()()`) stays
  conservative in the proof grammar.
- A return-count summary does not track a
  collection nested inside a returned shape/tuple,
  a closure-local return inside the callee, or a
  `try`/`scope` statement in the callee body.
- The dedup still keys on the call line and the
  parameter name in the body diagnostic; two
  guarded calls on one line share the line.
