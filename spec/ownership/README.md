# spec/ownership — contract

The C@ ownership contract (ratified design decision, 2026-12-18). This document is the contract marker in the `spec/` tree; design authority remains [`docs/design/prd/PRD.md`](../../docs/design/prd/PRD.md) and the implemented surface remains [`SPEC.md`](../../spec/SPEC.md). Where the three differ, the PRD wins for design and SPEC/status win for today's state.

1. **Lifetimes do not appear on the surface.** There are no lifetime parameters, annotations, or syntax written by the user. The compiler proves that a borrow does not outlive its owner.
2. **Lifetimes do not appear in error messages.** Ownership/borrow diagnostics must name the concrete problem in terms of the user's own program (a value already moved, a borrow still active during mutation, a reference to a value that will disappear) and show the correct way to fix it. Suggesting that the user change a lifetime violates the contract, because that concept is not available to change.
3. **Ownership stays explicit.** The owner, moves, exclusive `ref` vs `ref mut`, `scope` boundaries, and auditable `raw` are the language surface; only lifetimes are removed, not ownership or cost.
4. **Rejections must be actionable.** Every ownership rejection on a supported path carries a source span and, where a clear local fix exists, a hint for that fix. A rejection with no way out that the user can understand is a diagnostic bug, not a style.

User-facing explanation: [`docs/ownership/`](../../docs/ownership/README.md). Current checker boundaries: [`docs/compiler/STATUS.md`](../../docs/compiler/STATUS.md).
