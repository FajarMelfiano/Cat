# compiler/claw_ir/mir/analysis/closure_escape

Param-escape summary for borrow closures over the whole MIR program
(`mir_closure_escape.{h,cpp}`, 2026-12-24): the type `fn(A) -> R`
does not distinguish borrow captures from owned captures, so whether a
borrow-capture closure passed to a parameter escapes its owner depends
on how that parameter is used in the callee. This analysis computes a
per-parameter summary **per instantiation** as a fixpoint over the
reachable instantiations — free functions, methods (the receiver is
parameter 0), generic templates at the type arguments given by
reachable call sites (a type parameter can be instantiated with a
closure type, so every parameter is summarized), generic-impl methods
under the substitution unified from their receiver, outlined closure
bodies under their creator's substitution, and cross-module `share`
functions resolved through the module-qualified callee symbol — then
reports every capturing `Closure.create` whose derived value escapes
in any instantiation of its creator (one finding per creation site).

Instantiation sensitivity is what closes bound-contract dispatch:
`run_bound[T](v: ref mut T, f) with T: Runner { return v.run(f) }`
names no implementation in the template body, but the instantiation
`run_bound[Stash]` selects the storing implementation and
`run_bound[Caller]` the call-only one, in the same program. An
unresolved bound dispatch (`Generic.method` with no callee) is
resolved per instantiation with monomorphization's own receiver
resolution — method candidates from the receiver base tail + member +
contract identity + arity, an exact module-qualified symbol first,
otherwise a single candidate, the generic-impl substitution unified
from the `self` pattern — so the summary judges the same
implementation monomorphization will instantiate, including
cross-module/`share`, nested generics, generic contracts, and
creations inside templates. Contract identity is its defining module
(`src.lib::Runner`) carried through MIR/LIR from sema, not the
spelling in the using module: an import alias (`Runner as Handler`)
on the bound side or the implementation side is the same contract,
and a same-spelled contract from another module is a different
contract.

Use classification mirrors the native admission escape proof
(`admission_closure.cpp`) instruction by instruction: a derived value
may be called, dropped/discarded, stored into a local slot, or
forwarded to a parameter of an instantiation proven not to let it
escape; any other use is an escape. Derived-value tracking is
flow-sensitive per literal (2026-12-25): a may-set over the CFG,
generated at the creation instruction (or at entry for a parameter
summary), propagated through binding initializers and local slot
stores, and killed when the slot is rebound to a non-derived value.
Two literals sharing one slot in sequence — a borrow literal that is
only called and a `move` literal that is stored, in either order — do
not poison or release each other; a branch merge unions the may-set
(one branch keeping the borrow literal proves an escape at the merge
store, two branches rebinding to `move` are clean), a loop back-edge
carries it to the next iteration, an alias taken before the rebind
keeps its own identity, and blocks unreachable on CFG paths are not
judged. Sema stamps the same per-literal provenance as the slot's Fn
category (View/Owned/Plain, joined at merges), so a direct
push/index-assign/return of a rebound value is CAT0114 exactly when
the slot may hold a borrow literal, and the LIR admission proof tracks
the same flow (phi inputs judged per predecessor edge). Running at the
same MIR gate for `claw check` and build, its definite findings become
the same `CAT0202` diagnostic as admission, so escape through a
parameter/method/generic/`share`/bound dispatch is now rejected at
`check`, not only at build. Admission remains the backstop, including
the proof that a closure is not called after a capture owner drops —
reachability this summary does not restate.

Honest limits: instantiations are found only from reachable code
(ordinary functions are roots, called or not, as admission validates
every accepted function; templates/generic-impl methods/bound
implementations/outlined bodies only through a reachable call that
instantiates them, mirroring monomorphization discarding the
uninstantiated before admission). A bound dispatch that names no
single implementation (receiver still abstract in the identity-
substitution fallback, ambiguous across modules, no candidate, or a
receiver that is not an instantiation of the single candidate's `self`
pattern) is judged against every implementation that could be
selected: an escape is proven only if all of them store, and one
call-only candidate makes the summary optimistic because an
instantiation could select that one. Creations inside a summary-only
candidate are not reported unless a reachable call actually selects
it. Generic instantiation discovery is capped in width far above
programs that can be elaborated (8192; a proven escape must not slip
through merely because hundreds of instantiations precede the
dangerous one — probed at the old cap of 256) and in substitution
depth at 64, so polymorphic recursion `poly[T]` -> `poly[Vec[T]]` does
not expand without bound; forwarding past either cap is optimistic
and monomorphization rejects that program by name at build (its own
cap is 128 distinct instantiations). The parameter fixpoint is a
worklist, so a forwarding chain of any length costs one re-evaluation
per flip, not a rescan per hop.
A call whose callee does not resolve inside the program
(builtin/foreign/print) is an escape for a derived argument, exactly
as in admission.
