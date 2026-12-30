# Integrasi64 residual: side scans unconditional, span()/alias scan places, nested field assignment, rare double diagnostics — 2026-12-30

Lane residual on integrasi63 (`bf3aa400`). The
integrasi63 residual list named the conservative
families this lane closes: a side scan before an
unconditional helper store (and a branch where
only one side scans) still recorded the nonempty
precondition, pushing another element before the
scan did not prove the scanned place nonempty, a
scan over a `span()` call form was not a parameter
place, a scan over a local place of unknown count
stayed conservative, the helper-drop dedup did not
track unproven span provenance through
closure-returned views, a closure capturing the
stored value beside the store and a loop/scan
skip after the store each reported two
diagnostics, and nested field assignment remained
the staged `CAT0112` rejection. Probing the basis
binary confirmed every false-reject and double
diagnostic; the dangerous neighbours stayed
rejected.

## Zero-scan pass

The helper-store/extraction body walk now runs
twice. The first, zero-scan pass lets an
unknown-count scan run zero times: its exits
include the entry states beside the body exits
and no nonempty precondition is recorded, and a
forwarded precondition the body cannot discharge
locally fails the pass instead of propagating. A
side scan beside an unconditional store — empty
parameter place, one branch scanning, a local of
unknown count, a `span()` form — therefore proves
unconditional, and only a proof that truly needs
the scan to run falls through to the second,
conditional walk, which records the preconditions
exactly as integrasi63 did. A provably empty scan
never runs its body, so its entry states are the
exits whatever the body spells. The unknown-count
loop/scan fixpoints are round-capped, so a body
growing a counted place on every pass fails the
proof instead of walking forever.

## Nonempty lower bound and alias places

Proof states carry places proven to hold at least
one element without an exact count: a counted
grow or insert into a place of unknown count
(`xs.push(1)` before scanning `xs`), a binding or
assign from a proven-nonempty place, and branch
counts that disagree but are each at least one
all prove a scan runs with no caller
precondition. A shrink retains the bound only
from a proven count of two or more; a clear, an
uncounted mutation, or a side expression that may
mutate the place (including a mutating builtin
receiver in a side position, `pick xs.pop()` as a
scrutinee) ends it. The other-element extraction
arm now records a shrink, not an insert, so a pop
beside the store never proves the place nonempty.

A scan over `xs.span()` is a
scan over `xs`: the iterable place unwraps the
full-span call for the precondition, the
lower bound, and forwarding. A local bound
directly from a parameter place — a move or a
`span()` view, including through
another alias — records that parameter place as
its alias origin while the origin still holds its
entry value; scanning the local, or forwarding it
to a helper whose proof is conditional on it,
propagates the same nonempty precondition a scan
over the parameter place itself records. A copy
alias keeps the entry count whatever the origin
does later; a view alias ends when the origin is
mutated, and any mutation of the local itself
ends the alias. A local of truly unknown count (a
call result) stays conservative for a store
inside its scan, while a side scan over it is
exact through the zero-scan pass.

## Nested field assignment

Nested shape field assignment
(`outer.inner.x = ...`, compound included, deep
and through a `ref mut` parameter or an element
place) is admitted end to end: sema judges
mutability from the root place exactly as for an
element field store, and MIR already lowers the
nested object as its place address, so the store
drops the old owned field exactly once and writes
the new one in the owner's storage. A `val` or
shared root stays `CAT0112`/`CAT0202`, and a
nested tuple projection (`pair.0.1 = ...`) stays
rejected by name. The syntax appendix entry rises
R→N (198 entries, 128N/6C/62R/2?); the G2 ledger
is unchanged.

## Rare double diagnostics

The helper-drop dedup tracks unproven span
provenance through closure-returned views: a
closure handing back the unproven parameter view
(captured, or an alias copy of such a closure)
sits in the unproven set under its own name, so
its call result is unproven exactly as the
parameter it captured, and assigning through it
is not restated as a second dropping operation
at the guarded call.

A helper body that already reported an ownership
error on the value parameter — a closure
capturing the stored value beside the store, a
`skip` after the store re-entering it — decides
the call: the guarded call-site conflict on that
line is the same danger restated, so the final
diagnostic list keeps the body diagnostic alone
(exactly one `CAT0202`, respectively the body
`CAT0201`). The body error still rejects the
program; nothing is admitted by the dedup.

## Fixtures

One legal native fixture
(`revise_i64_residual_native.cat`, 38 stdout
lines, exact debug and `--release`) covering the
side-scan forms (empty, branch-side, local
unknown, `span()`), push-before-scan, disagreeing
branch counts, the `span()` scan, the move/chain/
span/forwarded alias scans, and nested field
assignment (plain, compound, owned `String`,
element field, deep), registered in the frontend,
native direct, and mir-check harnesses. The
nested-field fixture changed from fail to pass
and was renamed accordingly. Nine bad fixtures:
empty `span()`/alias-move/alias-chain/alias-span
scans, a cleared alias, a push-then-pop before
the scan, a closure capturing the stored value
beside the store, and a store only inside a side
scan, each exactly one `CAT0202`; a skip after
the store reports exactly one `CAT0201`.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 2084
  counted cases` rc=0 (2074 basis + 1 legal +
  9 bad i64).
- Native direct suite full rc=0, including the
  i64 fixture exact debug and `--release`
  (38 stdout lines).
- Mir-check suite rc=0, including the i64
  fixture.
- Union gate (integrasi64 target + residual on
  `bf3aa400`): the appendix Basis line is bumped
  to `bf3aa400` in this commit (the R→N raise
  above changed an entry after the i52 basis);
  `check_syntax_appendix.py` ok, 198 entries
  128N/6C/62R/2?.

## Honest residual

- A scan over a local place whose count comes
  from a call result still stays conservative
  for a store inside the scan; no return-count
  summary is proven.
- The body-diagnostic dedup needs the helper
  checked before the call site (the usual
  declaration order); a helper defined after its
  guarded caller may still report both.
- Nested tuple projection assignment remains
  rejected by name.
- A side scan over the proven target itself
  (`scan other over kept { ... }` before
  `kept.push(bag)`) stays conservative: the
  target-mention scan cannot yet tell a
  read-only scan iterable from a store inside
  that scan.
