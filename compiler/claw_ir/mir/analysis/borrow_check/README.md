# compiler/claw_ir/mir/analysis/borrow_check

Liveness-based borrow checking over the MIR CFG (`mir_borrow_check.{h,cpp}`,
2026-12-19): a borrow binding (`ref`/`ref mut`, reborrow, `ref mut`
field/index projection, Span/Maybe[ref Str]/Arena Result carrier,
pick/try payload inheriting the scrutinee token, borrow-capture closure)
records its set of root owners (may-set: a closure holds all its
captures, a branch-merge carrier result may borrow any branch's
owner) and its parent borrow;
backward liveness determines where the borrow will still be used.
Definite conflicts: the owner is mutated/moved/dropped/redefined
while the borrow is live, a second `ref mut` borrow or a shared borrow
while a `ref mut` is live, and both of those in one call. Mutation
through the borrow itself or a reborrow under it is exempt;
an ordinary read of the owner while the borrow is live is not a conflict (the language
allows it). It runs as a pipeline gate at the MIR -> LIR boundary
and in the internal `claw mir-check` mode. User errors carry no lifetime
terminology and tutor the right way.

Honest limits of this slice: the AST checker in `compiler/claw_ownership`
releases a lexical borrow at its carrier's last use
(last-use release, 2026-12-22, `ownership_liveness.cpp`) and
on a carrier rebind in the same context (`view =
data.span()` kills the old borrow, so a `push` before the rebind
passes; a conditional rebind, a carrier named by a closure, a
carrier outside a loop, and inherited pick/try tokens never
release early). MIR liveness likewise treats a rebind store
as a kill, while a write-through is a mutation that
keeps the carrier live. The AST checker is still stricter
than the full liveness property: swapped branch forms, a rebind
in both branches, a shadowing same-named carrier, and
tokens already discarded by a branch merge stay lexically rejected.
This MIR check
proves the liveness-level property and does not replace the
AST checker's tutor diagnostics. Carrier provenance, inherited
pick/try tokens, closure captures, branch merges, derived
parameter/static borrows, view-shape literals, scan/reborrow
parameter roots (`$place.<name>`), and user-method result borrows
from an explicit receiver/argument have been tracked since 2026-12-23 (combined-tree corpus sweep, integration batch 10 + provenance:
`untracked-borrow-bindings` 0, 837 tracked borrows over 468 files
reaching MIR of 1,224 corpus files, definite 1 = the known
closure escape true positive); closure-call result borrows have been
tracked since 2026-12-23 as a may-set of receiver captures +
borrow-typed arguments (the fn type does not name its source, so
a closure returning static text stays conservative), a static
fn/method return is stamped static rather than a receiver borrow, and
a definite borrow conflict at this gate is a tutored user
diagnostic `CAT0202`, not an internal error (a user-method result view
is also rejected by the AST checker first). Anonymous temporary
projections and literal/temporary scans with no named root have been
tracked since 2026-12-25: their borrow is rooted at the temporary
slot itself (`$anon:%tN`, unique per function), a scan
over a literal/temporary iterable always creates an item borrow
(counted as `scan-borrows`, including temporary projections and
ref-call-result projections whose named root + path are
stamped on the iterable value), and a drop/move/mutation of the slot or
a second `ref mut` borrow of the same slot while the borrow is
live is a definite conflict like a named root. A slot root is not a named owner a program can retain:
storing its borrow beyond its creating statement/construct
stays a definite `temporary-borrow-escape` (a scan item
assigned to an outer binding is now caught at this gate
too; before, the item was rooted at itself and slipped
through silently). Provenance sources stamped since 2026-12-25
(provenance-stamp slice): borrow-operator results
(`a + b -> Str/Span/Maybe[Span]/Result[ref T, ArenaError]`
is an implicit method call — the exact proven operand source,
proven static, or a may-set of both borrow-typed operand
candidates; before there was no stamp at all, mutating the
source owner under an operator result passed `check` and
rebinding from an operator result kept the old owner),
field/index projections whose result carries a borrow (view-shape
`ref[s] Str` fields, carrier fields, carrier elements —
before only the `ref `/`ref mut ` spellings were recognized),
payload-less scoped carrier variants (`None` from
`Maybe[Name[s]]`, static through the lowering stamp, not
spelling), `move` closure carrier captures (an owned
capture is the closure's own environment, with no outer root;
a capture-less closure is recorded with static provenance), and
recursive carrier place kinds (`Maybe[ref T]` for every T,
`Box[Name[s]]`, `Maybe[Name[s]]`; owned containers/cells
stay owned). The same recursive `typeCarriesBorrow` predicate
decides call/operator candidate stamps. Its frontend
mirror: `borrowCandidateSet` recognizes BinaryExpr
operators, so a merge/binding/by-value argument/scrutinee
from an operator result binds the same candidate tokens at
`check`. What still counts as untracked is only a source that
truly cannot be followed (a borrow call result with no
source stamp; foreign is scalar-only so a borrow carrier
cannot be born from it, borrow-returning built-ins are stamped with the
exact receiver/static/`Default`), and a root known
from partial provenance is still conflict-checked; rebinding a carrier
from an unknown value rooted at a temporary slot does not
clear the previous root (conservative union).
Closure environments have been tracked since 2026-12-25 (closure/foreign
provenance slice): a `move` capture of owned
storage (String/Vec/shape/nested closure) is an anonymous environment
root that moves to the adopting place
(Fn/Maybe[Fn]/Vec[Fn] binding/field/payload), a closure-call result
is rooted at the receiver place alongside capture roots and
borrow arguments, and that place root is suppressed only when the
receiver's creation is proven to have no owned environment (borrow/
static/plain/carrier captures only — rebinding its slot stays legal
under a live result). An unknown receiver (parameter,
parameter copy, field/index, choice payload, Arena/Pool `get`
result) is conservatively rooted at its slot with
field-path precision. Moving an Fn value/Fn container into a
new binding (`var owned = fs` from a `Vec[fn(..)]` parameter,
`var g = f`, assignment to an old binding, a branch-result slot)
is an ownership transfer, not a borrow of the source slot:
the source provenance root is inherited by the target, the environment
root in the source slot moves to the target slot (an unknown parameter
is rooted at the target slot), a carrier capture root stays
bound to its owner until the target is rebound, and an anonymous
temporary borrow root stays behind the source parent link
so a scoped carrier escape is not lost. A `Move` event
conflicts only with a borrow rooted at the moved place
itself, not an owner merely
captured/borrowed by that place; rebinding/dropping/mutating the
target slot while a carrier result is live stays a conflict,
while popping then pushing a container stays legal because the
element environment moves out with the pop result.
An immediate `move` literal whose result is bound is a
`temporary-borrow-escape`; transient use
delays the temporary environment's drop until the
result's consumer finishes. Mixed owned+carrier captures
record both roots. Built-in element move-out (`Vec.pop`/
`try_push`/`replace`, `Array.replace`, `Queue.pop`/
`try_push`, `Map.insert`/`remove`) stamps the result
environment moving out of the container — not a container
root, so a push after a pop stays legal — and
an Fn-carrying `Default` (`Maybe[fn(..)].default()` is
`None`, an empty Fn container) is recorded static, so rebinding
from either releases the previous owner. Its frontend mirror:
per-binding environment knowledge (proven no
environment / possibly owned / unknown) adds a receiver
slot token to a closure-call result, and a `move` capture
of a carrier/view/Fn moves its borrow token to the
closure carrier (a rebind releases the capture owner; a
closure returned with a carrier capture is rejected as an escape).
Foreign stays an explicit boundary: declarations accept only
scalars/Unit (`Maybe`/`fn`/`Str`/`String`/`raw CStr`/
callbacks rejected `CAT0115`), so a foreign result cannot
give birth to a borrow carrier and is not stamped with carrier
provenance; a scalar foreign call under a live borrow is legal.
Honest residual: a built-in element capture root is not named by the
MIR layer (the frontend token guards the pop/remove/replace element
capture owner), a static closure in a
field/parameter/container stays conservatively slot-rooted
because the call site does not know its environment, and a `move`
capture of borrowed storage is still staged in the native
backend (check/MIR soundness is not finished lowering). Re-sweep of the
closure-call slice: 1,223 corpus files, 465 reaching MIR,
untracked 0, tracked 830, definite only the deliberate conflict
fixtures + the known closure escape.
A scan over `Array[T, N]` with N > 0 is must-enter: a carrier rebind in the body
kills the old borrow before a read after the scan, including a rebind
nested in both `if` branches, every `pick` branch, an inner loop/scan,
and a stop/skip/return branch after the rebind. Header liveness
is split per arrival: the entry predecessor sees only the body's
needs (the exit edge is never taken on first arrival),
while the back-edge from inside the body sees ordinary header liveness
including the read after the scan, so a skip/stop path reaching
that read without a rebind stays a definite conflict. Field-path precision has been tracked
since 2026-12-23: a borrow records the path from its root
(`holder.values`, index `*`), conflicts only on overlapping
paths, so mutating a disjoint field while another field's borrow/scan
is live stays legal; projection provenance
(`ref holder.values`, `ref mut local.db.port`) is followed through
its temporary, and a scan over an inline view records the iterable's root + path.
An anonymous temporary borrow stored beyond its creating
statement is a definite user error
`temporary-borrow-escape` (tutored `CAT0202` at the gate,
since 2026-12-23): a binding/rebind adopting it
(`val part = make().view()` — a user method on a temporary
receiver, including a temporary literal/projection/element, a branch
merge, a `get`/`Some` carrier chain), a store into an aggregate
declared earlier, a pick/try payload over a temporary
scrutinee assigned to an outer binding, and returning a temporary
borrow (closure literal `|| make().view()`). Before,
this form only counted as untracked and passed build with a
view over an already-destroyed temporary (its temporary owner
was never dropped). Transient use inside its creating
statement/pick/scan stays legal; a closure
capturing a temporary pick payload whose result is then assigned to an
outer binding is also caught as an untracked carrier rebind. `claw check` has run the same MIR gate
since 2026-12-24, so these definite conflicts/escapes are
user errors `CAT0202` at `check`; per-literal closure provenance
precision for an unknown receiver stays a
conservative may-set (slot root).

Provenance is now flow-sensitive per program point (2026-12-24,
closing the `Some(view)`/`None` carrier-merge residual): forward
may-analysis dataflow over the CFG records the roots the current
carrier value may hold — a known rebind
replaces the state (payload-less `c = None`/`r = Fail(...)`/
`s = "static"` is a static root, so mutating the owner after a
rebind on every path, mutating in the branch where the carrier is
`None`, and mutating after a join whose every branch is
payload-less are no longer conflicts even though the carrier is still used
afterward), a join unions (assigning `Some(view)` on one side
still binds the owner after the join and in the other branch that
keeps `Some(view)`), loops iterate to a fixpoint (a `Some(view)` back
edge reaches a mutation at the start of the next iteration;
rebinding `None` before the mutation in each iteration releases it),
a carrier copy snapshots provenance at the copy (rebinding the
original to `None` does not release the copy), and an unknown
rebind keeps the old root as unresolved, never
clearing it. A rebind from a call whose borrow
source is not proven from its body (contract/generic-bound
method, unproven export summary, a derived source the
body does not prove) is not unknown: lowering stamps a
candidate may-set (borrow-typed inputs: a borrow-typed receiver + ref/carrier/Fn
arguments, mirroring the frontend multi-candidate
guard), so the rebind holds exactly those candidate
roots and releases owners outside the set, while
a candidate owner itself stays bound; a result without that stamp
(scalar foreign, or no candidate input at all — the
latter recorded static) stays unknown and
conservative. A static call stamp is only for a body-proven static
return; a derived static without proof falls back to the
candidate may-set, so an `Fn` input whose capture the derivation cannot
see stays bound. Fixture
`revise_borrow_carrier_rebind_call_candidates` (frontend +
native exact debug/release) and four
`revise_bad_borrow_carrier_rebind_call_*`; MIR unit
`testCarrierRebindCandidateCallFlow` pins the legal/
dangerous pairs at MIR level (candidate is not the owner, candidate
is the owner, conditional, copy snapshot, unknown stays
conservative, unproven derived source, carrier and Fn
arguments). A must-enter scan exit takes only the
back-edge state (mirroring the first-arrival liveness split), so
rebinding `None` in a non-empty literal scan body releases the owner
for a mutation after the scan; a maybe-empty scan keeps the
pre-scan state at exit. A `try` edge carries a state snapshot
from just after the try instruction to the fail block. Fixture
`revise_borrow_carrier_rebind_payloadless` (frontend + native
exact debug/release) and six
`revise_bad_borrow_carrier_rebind_*`; MIR unit
`testCarrierRebindPayloadlessFlow` pins the legal/
dangerous pairs at MIR level (join, other branch, loop
back-edge, copy snapshot, Result `Fail`).
