# generics

Generic functions `fn f[T](...) with T: Contract` (PRD section 22 points 1-2):
the body is checked against the bound at definition time, then
monomorphization makes one copy per concrete type argument.
Native slices 1-2 run concrete type-argument instantiations —
scalar, owned, aggregate, text — and generic methods
(`implements Box[T]` called on a concrete receiver) on the default
backend; a closure mentioning a type parameter is still staged and
rejected by name at admission, not silently run.
`@derive(Show)` is also still staged; builtin/container `Default` and
shape `@derive(Default)` already run natively, including a generic
shape at a concrete argument such as `Box[String].default()`.

Compile+run from the repository root:
`claw build src/examples/generics/main.cat /tmp/generics && /tmp/generics`

Expected output (kept exact by the `public-examples-default` ctest):

```text
41
true
0
41
true
cat
dog
```

See the Functions section of SPEC.md and
`docs/changelog/2026-12-22-monomorph-scalar-native.md` and
`docs/changelog/2026-12-23-monomorph-method-owned-native.md`; its frontend
fixtures are in `compiler/claw_tests/semantic/fixtures/generic_contracts/`,
its native fixtures are `revise_monomorph_scalar.cat` and
`revise_monomorph_method_owned.cat`.
