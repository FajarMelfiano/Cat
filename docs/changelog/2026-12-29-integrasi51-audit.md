# Integrasi51 audit: Array-field assign over a guarded sibling CAT0202, carrier scan and wrapper-field sibling assign exact — 2026-12-29

Lane perf/audit on integrasi50 (`42d6dd40`,
frontend 1831): adversarial carrier/claim
neighbours of the i47–i50 forms plus false-reject
hunting (about 60 probe files checked against the
basis binary), and measured depth/compile/runtime/
binary controls. Four proven defects in the
carrier-place family were closed exact; no syntax,
appendix entry, or status change.

## RED proven and root cause

False-accept: storing a guarded sibling in an
Array field of a slot carrier and then assigning
over it (`g.fs[1] = m; g.fs[1] = move || || true`
where `g` is an Arena/Pool `try_get_mut` payload,
and the Map `get_mut` form) passed `check` and
dropped the sibling under its carrier's last call
(`f()` printed `false` instead of `true`).
Replacing the whole Array field, replacing the
whole slot, and a helper overwriting the element
through the carrier were the same hole, while the
direct form and the Vec index form stayed
`CAT0202`. Root: the place-assign harmless-proof
invalidation composed the receiver place without
the slot element step the carrier derivation does
not spell (`fs [1]` instead of `[] fs [1]`), so the
every-element proof under the slot survived the
sibling store and the later assign read it stale —
the same composition the i50 growth-store
invalidation and the assign-sibling proof already
spell, missing in this one invalidation.

A fourth false-accept beside it: a helper
overwriting the element through the whole carrier
(`overwrite(ref mut g)` assigning `b.fs[1]`, and
the direct-container form) passed `check` and
dropped the sibling (`f()` printed `false`),
while the direct assign and the field-argument
form stayed `CAT0202`: the whole-carrier argument
reborrows the carrier family exactly and no
summary judged what the helper body does to the
parameter place.

False-reject beside it, two forms. Scanning a
place rooted at a slot carrier (`scan h over
g.fs`, a Queue/Set field, a Vec payload) rejected
`CAT0202` even for a harmless scan, while the
direct, Map-carrier, and span forms were exact:
the scan token nested only under the lexical
borrow id, not under the carrier's guard family
whose clone is `ref mut`-kind. And a sibling
assign into a wrapper field (`g.fs =
Some(vec[..., m])`, Result and Anchor forms)
rejected where the plain Vec field form was
exact: evaluating the `alloc(Bag { fs:
Some(vec[...]) })` literal counted the wrapper
constructor as a user call, erasing the whole
harmless proof of the slot.

## Fix

Place-assign invalidation also ends the proof at
the slot-step composition for a carrier/view root
(only the composition the recorded places spell
acts; a disjoint literal index keeps its proof).
A helper that may drop an element of a `ref mut`
parameter place (assign over it, extracting
builtin, mutable forwarding to a dropping or
unknown callee, user method on an fn-holding
place) no longer receives a place holding a
stored-element guard; growth stores, header
reads, and assigns of fn-free places in the
helper stay exact. The scan borrow nests under the carrier family
exactly as a receiver/Span reborrow does; a
stored-element guard is never a family key, so it
is not suspended, and the distinct scan token
still stops mutation of the iterable inside the
body. A one-payload wrapper constructor
(`Some`/`Ok`/`Err`/`Anchor.new`) runs no user
code beyond its argument in the harmless
evaluation check — the constructor names cannot
be user functions, and `new` qualifies only when
the result type is Anchor, so a user `new` method
still counts as a call.

## Fixtures

Native exact debug and `--release`:
`revise_i51_carrier_scan_wrapper_native` (scan of
a carrier field before/after a sibling push,
Queue/Set field scan, Array field disjoint-index
assigns, Maybe/Result wrapper-field sibling
assign, Anchor field assign). Bad `CAT0202`:
Array field assign over the sibling (Arena, Pool,
Map carriers), whole-field and whole-slot assign
after an Array sibling store, helper overwrite,
pop/push of the iterable inside the scan body,
and assign over a wrapper-field sibling.

## Negative probes (no hole)

Claim: claimer extraction through scan item, Map
value, and Queue pop called twice — all `CAT0202`.
Extracting neighbours: index assign/replace over
a Vec-field sibling, helper pop, alias assign,
nested whole assign, Queue field pop, Map field
remove/insert-duplicate, reset after an
intervening carrier call, two-carrier pop,
pick-scrutinee pop, return-pop helper — all
`CAT0202` at the basis and after the fix. Legal
neighbours already exact: Set field insert (after
fixing the probe's return type), Array field
harmless index assign, Maybe field pick, helper
`ref mut` push, `get_mut` carrier field push, Map
carrier field push, span-then-push, calling the
stored sibling through the field/Span.
Conservative parity unchanged: compound field
assign and field `try_push` of a sibling reject
in direct and carrier forms alike; a second
slot's `try_get_mut` after a sibling store stays
`CAT0202` (slot identity is not statically
distinguishable, the shared read is exact);
nested field assign, Vec-element field push, and
closure capture of a `val` field alias stay
rejected by name (`CAT0112`); static Vec/shape
holders stay `CAT0111`.

## Perf controls (measured, no change)

Basis binary (integrasi50) under parallel-lane
contention (load about 10 at the start), min of
3 compile / 5 runtime runs, stdout verified:
depth50/100/200 `check` 0.195/0.374/0.905 s,
`build` 0.384/1.004/4.176 s, `build --release`
1.037/5.482/17.771 s — the contended absolutes
are far above the i50 quiet figures (depth200
check 0.192, build 0.830, release 2.195 s min),
so only the shape reads: check scales about
linearly in depth, release remains the LLVM opt
pipeline. Runtime min: Vec 10M 121.7 ms, f-string
1M 125.9 ms, Map 100k 13.5 ms, Set 100k 93.3 ms,
Queue drain/churn 200k 3.3/4.6 ms, Map remove
front 100k 36.1 ms, closure/generic 100M
2.51/2.60 s. Binary: hello and repr200 release
6,104 B, depth200 17,744 B. No perf change in
this lane; the audit fix is frontend-only and the
after binary is re-measured on the same controls
in the lane report.

## Gate

- Product build rc=0 (clang++-23 driver, LLVM SDK
  23.1.3; clang 18.1.3 gate pending toolchain
  restore — apt mirror was unreachable in this
  run, `libzstd.a` restored from the extracted
  package in `tools/zstd-dev`).
- Frontend suite full: `[frontend/pass] 1841
  counted cases` rc=0 (1831 basis + 1 legal +
  9 bad i51).
- Native fixture exact debug and `--release`,
  identical 19-line output.
- ctest subset rc=0: mir-analysis,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate (5/5);
  native-direct-integration passed (203 s).
- After controls interleaved with the basis
  binary (5 runs, contended): depth200 `check`
  min 0.804 -> 0.509 s, repr200 0.206 -> 0.181 s,
  hello 0.011 -> 0.007 s, hello release exe
  6,104 B both — no compile/binary regression
  visible under contention; runtime codegen is
  untouched.

## Honest residual

- Second-slot `try_get_mut` after a sibling store
  stays a conservative `CAT0202` (above).
- Assign sibling into a new-key insert slot or a
  harmless alloc slot beside an unknown slot stays
  a conservative false-reject (recorded i48/i49,
  unchanged).
- Annotated tuple-closure payloads outside
  Anchor/Array/Pool stay `CAT0113` staged;
  generic methods stay `CAT0002`.
