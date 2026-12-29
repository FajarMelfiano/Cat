# Integrasi50 audit: carrier field places exact, field/whole assign over a guarded sibling CAT0202 — 2026-12-28

Lane audit/residual on integrasi49 (`2935c68e`,
frontend 1824): adversarial carrier/claim/
self-store/dispatch neighbours of the i47–i49
forms plus false-reject hunting, 88 probe files
checked against the basis binary and the fixed
one. Two proven defects in one family were closed
exact; no syntax, appendix entry, or status
change. The only probe verdicts that changed are
the 13 legal field forms below (reject to exact)
and the 2 assign forms below (accept to CAT0202).

## RED proven and root cause

False-reject: every receiver/alias reborrow of a
place rooted at an Arena/Pool slot carrier whose
payload is a shape with an fn field rejected
`CAT0202` at the basis — `g.fs.push(closure)`,
`g.fs.push(sibling)`, `g.fs.pop()`,
`g.fs.replace(...)`, `g.fs.try_push(...)`,
`g.fs.span()`, `g.fs.len()`, nested
`g.inner.fs.push(sibling)`, Queue/Map field
stores, Pool form, and the bound alias
`val fs = ref mut g.fs` — while the Map `get_mut`
field form, the direct field form, and the
plain-`Int32` field form were exact. Root: the
carrier's guard clone is `ref mut`-kind (a Map
carrier's is shared) and tagged with the pick
pattern binding's key; the ancestor-guard nesting
in candidate acquisition gated on shared kind, so
the guard candidate conflicted with its own clone
instead of nesting under the place borrow, and
the family scans named neither the pattern key
(only the ident/state keys) nor, in the
single-token path, the root ident behind a field
place.

False-accept beside it: assigning over the field
or the whole slot of a Map carrier after pushing
a guarded sibling through the field
(`g.fs.push(m); g.fs = vec[...]` and
`g = Bag { ... }`) passed `check` at the basis
and dropped the sibling under the carrier's last
call, while the direct field assign stayed
`CAT0202`. Root: the growth-store harmless
invalidation composed the receiver place without
the slot element step the carrier derivation does
not spell (`fs` instead of `[] fs`), so the
every-element and ancestor every-slot harmless
proofs under the slot survived storing the
unknown sibling through the field, and the later
assign read them stale. The Arena forms were
masked by the false-reject above and exposed by
fixing it; both are closed by the same
invalidation.

## Fix

Candidate acquisition nests an ancestor guard the
family scan proved the source carrier's own
whatever its kind, suspending the whole family
exactly as the place clone does; both family
scans also name the lexical token's carrier key
(the pick pattern binding's key), and the
single-token reborrow path names the root ident
behind a member/index/borrow place when that
root is a carrier binding (an owned root keeps
conflicting with its guard). A stored-element
guard is never in the family scan, so extracting
or assigning over the guarded sibling still
conflicts. Growth-store harmless invalidation
composes the slot-step variant of the receiver
place beside the spelled one (only the
composition the recorded places spell acts), and
storing an unknown element ends ancestor
whole-place harmless proofs above the receiver
place as well as the every-element proof below
it.

## Fixtures

Native exact debug and `--release`:
`revise_i50_carrier_field_native` (Arena/Pool
field sibling push, field push/len/span/replace/
pop harmless, bound field alias, nested field,
Queue field, Map field insert of a guarded
sibling; 23 lines identical both modes). Bad
`CAT0202`: field pop of the guarded sibling,
field assign over it (Arena and Map forms),
whole-slot assign after a field sibling push,
arena reset under a live field Span, and arena
reset after a field sibling push before the
carrier's last call.

## Negative probes (no hole)

Claim: carrier element call, Hash dispatch on
insert through a carrier, Show of a carrier
element beside a live handle — all `CAT0202`.
Self-store/dispatch: method arm and contract arm
through an Arena carrier, field store then grow
through Arena and Map carriers — all `CAT0202`.
Extracting neighbours: Map insert duplicate,
index/whole/field assign, Queue pop, Map remove,
nested-carrier pop, helper-parameter pop, shape
field pop, outer remove/insert-duplicate after a
carrier push, Pool reset, Set remove of a
sibling container, alias pop, second-carrier
field pop, push under a live field Span — all
`CAT0202` at the basis and after the fix.
Legal neighbours already exact at the basis and
unchanged: nested-carrier push, Queue push of a
sibling through a carrier, Span-then-push,
try_push/insert of a sibling with the bound
result kept past the carrier's last call.
Conservative parity unchanged: pop/replace/
insert-duplicate with the old sibling bound and
kept past the last call stays `CAT0202` in
direct and carrier forms alike; `try_alloc` of a
guarded sibling stays `CAT0202`; Vec has no
`insert` (`CAT0103`).

## Gate

- Product build rc=0 (clang 18.1.3 driver, LLVM
  SDK 23.1.3).
- Frontend suite full: `[frontend/pass] 1831
  counted cases` rc=0 (1824 basis + 1 legal +
  6 bad i50).
- Native fixture exact debug and `--release`,
  identical 23-line output.

## Honest residual

- Assign sibling into a new-key insert slot or a
  harmless alloc slot beside an unknown slot
  stays a conservative false-reject (recorded
  i48/i49, unchanged).
- Annotated tuple-closure payloads outside
  Anchor/Array/Pool stay `CAT0113` staged;
  generic methods stay `CAT0002`. Both are
  surface decisions for the author.
- Closure-parameter stash of a guarded sibling
  stays conservatively `CAT0202` in its legal
  form.
