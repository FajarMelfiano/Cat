# Integrasi51 residual: generic accessor claim and repeated loop/scan claim CAT0202 — 2026-12-29

Lane residual on top of local integrasi50 (`42d6dd40`).
Independent validation of the Koda residual claims
(g1/g7/g11): a generic accessor returning the
claiming closure its extractor parameter extracts
(`get_any[T, U](h: ref T, get: fn(ref T) -> U) -> U
{ return get(ref h) }` with `U` a claiming `fn`, g1)
or a `Holder` carrying it (g7), called twice while
both claims live, passed `check`/`build` and aborted
`already taken` (exit 134); the plain accessor form
did the same. A static claim inside a scan/loop body
(g11) likewise passed and aborted on the second
iteration. Calling the accessor once, scanning a
proven one-element `Vec`, and claiming in a loop
body that stops right after the claim stayed exact,
and the direct extractor call was already CAT0202.

## Roots

Accessor: the return summary of a closure call
(`get(ref h)`) shifted the callee summary down one
depth but dropped the invocation arguments, unlike
the claim event of the same call, which records
them. The accessor's summary therefore named a
dependency on its extractor parameter without
recording which holder it was invoked on, so the
returned claimer carried no claim root and the
first result held no static guard. Recording the
arguments on the callee identity dependency (the
event path's exact mechanism) names the root; the
Holder form additionally needed the composed call
dependencies below the input path (`.f`) to compose
with those arguments instead of being skipped, with
the composed claim landing under that suffix.

Loop/scan: the body was checked once (plus the
back-edge revalidation), and a claim whose result
dies inside the body left no guard on the back
edge, so the second iteration's claim saw no live
root. A claim event inside a repeated body is now
recorded on every enclosing repeated-body frame;
a frame whose body can reach its back edge reports
it CAT0202, the same diagnostic a second live
claim reports. A scan over a proven
at-most-one-element iterable (a literal of length
0/1, an `Array[T, 0|1]`, a range literal of length
at most 1, or a binding proven so and not since
grown) and a claim after which every path stops or
returns stay exact. A sequential second claim
after the first result's last use outside a
repeated body still compiles and panics by the
take-once contract, unchanged.

## Fixtures

Five check-fail fixtures (generic accessor `fn`,
generic accessor `Holder`, plain accessor, scan
repeat, loop repeat) and one native legal fixture
(accessor `fn`/`Holder` once, one-element scan,
claim-then-stop loop; exact debug and release).
No syntax, appendix, or ledger change.

Gate (local, on `42d6dd40`): SDK LLVM 23.1.3 build
(clang 23) and clang 18.1.3 + SDK build both green;
frontend suite 1837 counted cases on both
compilers; native direct suite pass; ctest
mir-analysis, syntax-form-inventory,
frontend-inventory-audit, diagnostic-quality, and
property-fuzz-gate pass.
