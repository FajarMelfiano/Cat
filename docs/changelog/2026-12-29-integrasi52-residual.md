# Integrasi52 residual: extractor claim composition, once-guards, and one-element scan proof places — 2026-12-29

Lane residual on top of i51 (`24dacd51`, frontend
1847). Probes before the fix, against the i51
binary: an extractor parameter returning the
claiming closure (`run(h: ref Holder, get:
fn(ref Holder) -> fn() -> USize)` with `|x| x.f`),
repeated in a loop or scan, passed `check` and
aborted `already taken` (exit 134), as did a
proven one-element scan whose owner was grown
through a `ref mut` alias, a branch alias, or a
helper taking the alias. In the other direction, a
claim guarded once by a Bool flag, a claim whose
branch stops or returns, and scans over a proven
one-element field, index place, or popped Vec were
false-rejected CAT0202.

## Roots

Extractor: a concrete closure call (`get(ref h)`
with the seeded extractor `|x| x.f`) shifted the
callee summary down but left its call dependency
for the outer call to compose with that call's
arguments; the dependency input fell out of range
and the claim vanished into an unknown event with
no root. Closure summaries now carry the literal
origins they may be, so a dependency naming the
callee's own parameter composes with this call's
arguments (the argument subvalue's whole summary
rides the result, including a viewed `ref Holder`'s
claiming field), while a dependency naming a
nested literal (`|| |f| apply(f)`) stays for the
next call. The same composition closes the
extractor stored in a field or a Vec element.

Once-guards: repeated-body frames now track which
claims executed on a path reaching the back edge
(fallthrough or `skip`), with branch fork/merge, so
a claim whose every continuation stops or returns
stays exact. A whole-function proof additionally
admits a Bool once-guard (`var done = false; if not
done { claim; done = true }`), a guard-stop span
(`if done { stop } claim; done = true`), and a flag
loop condition (`var go = true; loop go { claim;
go = false }`) only when the flag has one
declaration outside every loop/scan/closure,
exactly one assignment, no other binding, no
mutable borrow, and no skip that could reach a
back edge before the assignment lands. Reset,
nested-loop, conditional-assign, and
skip-before-assign forms stay CAT0202.

Scan proof: the at-most-one proof is now per place
(field, element, literal index), computed from
literals (element proof is the intersection over
elements), shape/tuple/wrapper payloads, and
branch merges, and maintained through assignment
and calls: growth through an alias, field, index,
helper, or method invalidates exactly the grown
place, shrink (`pop`, `remove`) and unrelated
mutation keep the proof, and a field/index assign
records the assigned value's proof.

## Fixtures

Twelve check-fail fixtures, each exactly one
`error[CAT0202]` (extractor loop/scan/field/Vec,
ref extractor, alias/helper/field-alias scan,
guard reset, guard nested loop, loop-flag skip,
nested literal scan) and one native legal fixture
(Bool guard, guard-stop, flag loop, claim-branch
stop, field/index/pop one-element scans, extractor
harmless loop and claiming once; exact debug and
release, `0 0 0 0 0 0 14 0`). No syntax, appendix,
or ledger change.

Gate (local, on `24dacd51`): clang++-18 (18.1.3) +
SDK LLVM 23.1.3 build green; frontend suite 1860
counted cases (1847 + 13); native direct suite
pass; ctest mir-analysis, syntax-form-inventory,
frontend-inventory-audit, diagnostic-quality, and
property-fuzz-gate pass.

Residual, honest: a claim in a recursive function
still compiles and panics by the take-once
contract on re-entry; counter guards (`if i == 0`)
and a one-iteration loop condition (`loop i < 1`)
stay conservative CAT0202; a sequential second
claim after the first result's last use still
compiles and panics, unchanged.
