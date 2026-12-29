# Integrasi59 audit: helper derived views drop exact — 2026-12-29

Lane audit/perf on integrasi58 (`328289ea`).
Adversarial neighbours of the integrasi58
discard, generic-helper, return-`Maybe`, and
helper-return forms (discard wraps and
projections, generic drains of every container
spelling, helper-returned extractions discarded
or kept, `Maybe`/`Result` returns, closure
helpers, `share` forms) found one false-accept
family, fixed with fixtures. No syntax,
appendix, or ledger change.

## False accept: helper derived view

Against the integrasi58 binary, each of these
passed `check` (and `mir-check`) while the
carrier reads after the drop: a helper
overwriting the intermediate container's
element through a view derived from its
parameter place — a Map `get_mut` slot
(`pick kept.get_mut(ref key) { Some(slot) {
slot = value } }`), a Vec `span` view
(`var view = kept.span(); view[0] = value`),
an Arena `get_mut` cell over a slot a nested
bound-result store allocated into, and the
alias-copy, forward-to-dropping-helper,
slot-field-pop, generic-holder-field,
pick-expression, and branch forms of both.
Plain and generic spellings alike; the direct
forms already conflicted, as did the generic
pop/remove/replace/reset drains of Vec, Map,
Array, Queue, `Maybe`, nested Vec, generic
holder, and Arena places.

Root: the helper-drop walk tracked only the
parameter place and direct `ref mut` aliases
of it. A slot or span view derived from the
place is a new binding the walk never aliased,
so assigning through it never counted as a
drop, and the intermediate container's
stored-element guard relies on that walk
(the argument borrow itself is exempt).

Fix: the walk aliases a binding whose value
is a view derived from an alias place —
`get_mut`/`try_get_mut`/`span` on the place,
a copy of such a view binding, a pick payload
of a `get_mut` scrutinee, a `try` binding of
one, and a rebind to one — so assigns,
extracting calls, and forwards through the
view count exactly as through the place.
Rebinding a Span or shared-view binding
itself drops nothing and stays exact, as do
derived-view reads, scalar-element assigns,
and assigns after the carrier's last call.

Neighbours re-probed and already exact on the
basis: discard through `var _`, annotated
`Maybe` discard, Vec/Array wraps, projections
and method calls on the handed-back element,
loop/scan/branch discards, plain and generic
by-value helper drops, identity/`Some`/Vec
helper returns discarded, helper extractions
(`take_pop`/`take_replace`, plain and generic)
discarded or pick-discarded, generic drains
and forwards, `share` generic drains, return
`Maybe`/`Result` with a discard before the
carrier call, and keeping-place overwrite,
field pop, place-assign-then-pop, and
loop/scan keeping scopes. Tuple discard of an
owned aggregate is not a form (CAT0111), and
`val _ = Some(...)` without an expected type
is CAT0116; the annotated form conflicts.

## Fixtures

One native legal fixture (derived-view reads
and Span rebind with the carrier live, scalar
span assign, `get_mut` and span assigns after
the carrier's last call; exact debug and
release, 17 stdout lines) and twelve
check-fail fixtures, each exactly one
`error[CAT0202]` under both `check` and
`mir-check` (Map `get_mut` plain/generic,
span assign plain/generic, slot alias copy,
slot forward, span alias copy, slot field
pop, generic holder span, pick-expression
slot, Arena intermediate cell, branch span).
All twelve passed `check` on the basis binary.

## Perf controls (measured, no codegen change)

Bench workloads (`docs/bench/workloads/`),
basis integrasi58 binary vs this lane's, both
clang-18-built, min/median of 6 interleaved
builds in each order and 9 runs (parallel-lane
load, so this is a control, not a speedup
claim): hello `build --release` 30.4/31.2 ms
basis -> 30.5/31.3 ms after; depth200 `check`
199.6/202.8 -> 197.1/206.9 ms, `build
--release` 2108.4/2176.3 -> 2156.0/2196.6 ms,
Map `build --release` 70.4/71.6 -> 70.7/75.5
ms, Queue `build --release` 43.4/44.4 ->
43.8/44.2 ms — minima match within variance,
no compile regression separable from load.
Release binaries identical in size basis and
after: hello 6,104 B, depth200 17,744 B, Map
8,440 B, Queue 7,416 B, with identical stdout
(`42`, `9999900000`, `19999900000` + `0`).
Runtime release: hello 1.06/1.11 -> 1.05/1.10
ms, depth200 151.34/154.16 -> 151.41/153.90
ms, Map 100k insert+get 7.84/8.29 ->
8.17/8.56 ms, Queue 200k push+drain
2.02/2.26 -> 2.00/2.07 ms. Runtime codegen is
untouched; the change is a frontend proof
correction only.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 1972
  counted cases` rc=0 (1959 basis + 1 legal +
  12 bad i59); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native direct suite full rc=0, including the
  i59 fixture exact debug and `--release`
  (17 stdout lines).
- `mir-check` parity: all twelve bad fixtures
  fail with the same single CAT0202, the legal
  fixture passes.

## Honest residual

- A helper return kept intact (`val kept =
  id_g(bags2.replace(...))`, `some_g(...)`,
  `wrap_vec_g(...)`, and helper extractions
  kept, `take_replace_g`/`take_pop_g`) stays
  conservative CAT0202, unchanged from
  integrasi58; discarding those returns
  already conflicts exactly.
- A closure-variable helper that only grows a
  frozen container stays conservative CAT0202
  where the fn-helper growth form is exact;
  the closure drain form already conflicts.
- Assigning over a whole frozen container
  through a helper (plain or generic), the
  direct Map `get_mut` overwrite, and an
  imported generic `get_mut` overwrite each
  report two CAT0202 (argument conflict plus
  helper-drop), pre-existing and unchanged;
  the intermediate forms above report exactly
  one.
- Moving a keeping container or handed-back
  element to a new binding while the carrier
  is alive, and the pick-scrutinee,
  helper-target-is-container, closure-literal,
  imported `share` keeping-store, and `Maybe`
  return forms stay conservative, unchanged.
