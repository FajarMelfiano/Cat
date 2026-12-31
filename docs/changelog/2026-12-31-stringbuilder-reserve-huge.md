# StringBuilder reserve huge: deterministic panic — 2026-12-31

Author decision (relayed by Yujin): an unreasonable
`StringBuilder.reserve` / `with_capacity` capacity panics
deterministically. No silent clamp, no new `Result`/API
channel now.

## Change

`stdlib/std/string.cat` only, plus native fixtures:

- `reserve` computes the chunk-slot estimate with checked
  arithmetic (`checked_add` for the wanted total) before
  any growth starts.
- The estimate is capped at 2^24 chunk slots, about
  1 GiB of appended bytes at one slot per 64-byte
  coalesce threshold. The cap bounds the reservation
  estimate, not the accumulated text; appends past it
  still grow the chunk list ordinarily.
- Above the cap, `reserve` and `with_capacity` fail-stop
  in every mode with the named diagnostic
  `panic: StringBuilder.reserve capacity is too large; reserve at most about 1 GiB of appended bytes at a time.`
  and SIGABRT, spelled with the confined foreign
  `write`/`abort` boundary the other std modules use
  (Cat has no panic surface yet).

Before this change, `reserve(USize.MAX)` started pushing
about 2^58 placeholder chunks: measured on this machine
it did not finish within 3 s in debug or release and
child max RSS passed 800 MiB (debug) / 1.2 GiB (release)
inside that window. After: SIGABRT in about 0.002 s in
both modes with the exact diagnostic above.

## Evidence

- Fixtures `revise_std_string_builder_reserve_huge_panic.cat`
  and `revise_std_string_builder_with_capacity_huge_panic.cat`
  registered in `run_llvm_direct_tests.py` PANICS for
  debug and release (SIGABRT, empty stdout, pinned
  stderr needle).
- Normal reserve behaviour is unchanged and covered by
  `revise_std_string_builder_native.cat`.

Merge remains the author's decision after independent
validation.
