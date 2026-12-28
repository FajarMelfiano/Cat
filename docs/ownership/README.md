# Ownership in C@: no lifetimes on the surface

C@ was created in answer to Rust lifetimes: **lifetimes are removed from the user surface; the compiler handles them** (ratified design decision, 2026-12-18). Users write explicit ownership and borrowing — `val`/`var`, `ref`, `ref mut`, move, `scope`, `Anchor`, `Arena[T]`, `Pool[T, N]` — and never write, name, or fiddle with lifetime parameters. There is no lifetime syntax to learn, and no annotation that must be added for a correct program to be accepted.

## Error messages are a tutor, not a lifetime lecture

The direct consequence is in diagnostics: **error messages must never discuss lifetimes**. An error must point at the problem in terms of the user's own program, then show the correct way. The pattern:

- Say **what is wrong** on that line: a value already moved, a borrow still in use while its owner is changed, a reference pointing at a local value that will disappear, and so on.
- Show **how to fix it**: use the value before moving it, end the borrow before mutating, return an owned value (`String`, `Anchor`) instead of a reference to a local, narrow the `scope`, and the like.
- Never tell the user to "add a lifetime", "extend the lifetime", or read the elision rules — that concept does not exist on the language surface, so naming it in an error is an implementation leak.

Examples of the intended shape (illustrative wording, not exact output quotes):

```text
error: `name` was already moved into `register(name)`, so it cannot be used again here
  the correct way: use `name` before that line, or borrow with `ref name`
  if `register` only needs to read
```

```text
error: `items` is changed while `first` still borrows its contents
  the correct way: finish using `first` before changing `items`,
  or copy the value you need into its own variable
```

## What stays explicit

Removing lifetimes does not mean hiding cost or ownership. What stays visible on the surface: who owns a value, when a value moves, read borrows vs exclusive mutable borrows, `scope` boundaries, and the auditable `raw` points. What the compiler handles: proving a borrow does not live longer than its owner, drop order, and escape rejection — without asking the user to prove it through annotations.

Current implementation boundaries (the main path-based/lexical checker plus the partial MIR move-state/liveness gate, not yet the full CFG dataflow checker of PRD section 22 point 5, `ref mut[s]` staged and rejected by name) are in the [implementation status](../compiler/STATUS.md). The normative contract: [`spec/ownership/`](../../spec/ownership/README.md); the language rules in force today: [`SPEC.md`](../../spec/SPEC.md); the ratified design: [`docs/design/prd/PRD.md`](../design/prd/PRD.md).
