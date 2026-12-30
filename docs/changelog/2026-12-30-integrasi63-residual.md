# Integrasi63 residual: scan over parameter place proven nonempty, forwarded try_span exactly one, helper-store proof split — 2026-12-30

Lane residual on integrasi62 (`98ab4416`). The
integrasi62 residual list named two conservative
families: a helper store inside a scan over a
`ref Vec` parameter place stayed conservative
even at a nonempty call site, and a forwarded
`try_span` wrapper, a bound wrapper from an
if-tail, and a closure-block forwarded view
assigned through in a helper reported two
`CAT0202`. The helper-store proof also lived in
one 2,453-line file. Probing the basis binary
confirmed every false-reject and double
diagnostic; the dangerous neighbours stayed
rejected. No syntax, appendix, or ledger change.

## Conditional nonempty proof

A helper-store or extraction proof whose store
sits in a scan over a parameter place of unknown
count is now conditional: the proof records a
nonempty precondition (parameter plus place
path), and the caller discharges it from its
exact-count proof at that place. The body walk is
the nonempty-unknown-count walk, so a skip that
may skip every element, a fallthrough before the
store, or a re-entry double store still fails.
Every entry state must still hold the entry value
at the scanned place (or a locally proven
nonempty count): a path that emptied, drained,
popped, or otherwise mutated an overlapping
place before the scan is not rescued by the
caller's proof, while a disjoint field assign
beside the scanned field stays exact. Another
argument mentioning the place's root that may run
code (a drain in a sibling argument) keeps the
conflict; a plain place or borrow argument runs
nothing and stays exact, including the
disjoint-field target form. Forwarding composes:
a parameter place propagates as the outer
precondition, a local place with a walk-proven
nonempty count discharges it, anything else
fails the proof. The discharge verdict is decided
at call entry and reused for the same call,
because the exact-count update at the start of
the call check clears a `ref mut` precondition
place's count. Every caller site (sibling
transfer, keeping extraction, exact-count update,
helper-drop proven bound, MIR stamp through the
sibling transfer) gates on the discharge, so an
undischarged precondition keeps the ordinary
conflict exactly as the unconditional proof's
absence did. The i61 parameter-scan fixture,
whose call site passes a nonempty literal, is
exact now and registered as passing; the empty
and unproven forms stay exactly one `CAT0202`.

## Forwarded try_span exactly one

A bound `try_span` wrapper from an if/pick tail,
a local closure returning the wrapper, or a
forwarding call now carries the proven writable
kind on its bound token, exactly as the direct
bound form does: the plain forms assign through
legally, and the guarded forms report only the
helper-drop `CAT0202` at the call. A wrapper
with any shared-source path stays shared, and a
closure called twice while both wrappers live
still conflicts. The closure form needed the
capture guard family named as the wrapper's
ancestors: the bound clone nests under the
capture guard, the pick payload under the
wrapper, and the Span copy under the payload, so
assigning through the copy conflicts with none
of its own derivation family while every other
borrow of the owner still conflicts.

A wrapper forwarded to a dropping helper
(`drop_span(kept.try_span(0, 1), value)`, bound
or direct) still rejects in that helper's body,
because a plain `Maybe[Span[T]]` parameter may
come from a shared borrow; that body diagnostic
is now the only one. The helper-drop check
tracks unproven span aliases (a plain `Span[T]`
or `Maybe`/`Result[Span[T]]` parameter and
everything derived from it through binds, pick
payloads, scan items, and try names) and does
not restate a drop that is only the
already-diagnosed assign-through; any other
dropping operation beside it (a pop of the same
place) still reports the helper-drop diagnostic
beside the body one.

## Helper-store proof split

`ownership_borrow_helper_store_proof.cpp`
(2,453 lines) is split modularly with no
semantic change beyond the fixes above: the
walker state and context types live in
`ownership_borrow_helper_store_walker.h` (213
lines), the entry points, precondition discharge,
forwarding, and body setup/finalize in
`ownership_borrow_helper_store_proof.cpp` (578
lines), the expression classifier in
`ownership_borrow_helper_store_expr.cpp` (1,062
lines), and the block walk in
`ownership_borrow_helper_store_block.cpp` (1,059
lines).

## Fixtures

One legal native fixture
(`revise_i63_residual_native.cat`, 33 stdout
lines, exact debug and `--release`) covering the
scan-over-parameter forms (literal, counted push,
`ref mut` parameter, forwarded parameter,
discharged local, field place with a disjoint
assign, branch store, nested scans, generic
helper, bound replace kept intact) and the
if-tail bound wrapper, registered in the
frontend, native direct, and mir-check
harnesses. The local-closure wrapper forms are
check-exact in
`revise_i63_try_span_closure_legal.cat` (the
native backend does not lower a closure capturing
a `ref mut` carrier yet). Fifteen bad fixtures,
each exactly one `CAT0202`: an empty, unproven,
skipping, emptied, drained, popped,
sibling-drained, forwarded-empty, or
cleared-at-the-call-site scan place, an
other-element push in the scan breaking the exact
count, and the forwarded, bound-forwarded,
if-tail, closure-block, and closure-expression
`try_span` forms at a guarded call. No fixture
was deleted; the i61 parameter-scan fixture
changed from fail-once to pass as noted above.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 2074
  counted cases` rc=0 (2057 basis + 2 legal +
  15 bad i63).
- Native direct suite full rc=0, including the
  i63 fixture exact debug and `--release`
  (33 stdout lines).
- Mir-check suite rc=0, including the i63
  fixture.

## Honest residual

- A side scan before an unconditional store still
  records the nonempty precondition, so an empty
  call site false-rejects there; a branch where
  only one side scans likewise requires the
  precondition unconditionally.
- Pushing another element before the scan does
  not prove the scanned place nonempty, a scan
  over a `span()` call form is not a parameter
  place, and a scan over a local place of unknown
  count stays conservative.
- The helper-drop dedup does not track unproven
  span provenance through closure-returned views,
  so those rarer forwarded forms may still report
  two `CAT0202`.
- A closure capturing the stored value beside the
  store still reports two `CAT0202`, and a
  loop/scan skip after the store reports the
  body's `CAT0201` beside the call-site
  `CAT0202`, both untouched by this lane.
- Nested field assignment remains the staged
  `CAT0112` syntax rejection, untouched.
