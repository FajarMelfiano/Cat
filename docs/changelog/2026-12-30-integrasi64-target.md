# Integrasi64 target stage 4: bounded multi-version object index, eviction — 2026-12-30

Lane target on integrasi63 (`bf3aa400`), stage 4 of the
staged `target/` plan. No syntax, appendix, ledger, or CLI
wording change: a revert build prints the same `Completed`
summary as a full build, and no per-module incremental
compilation is claimed.

## Why not per-module incremental yet

The backend emits one whole-program LLVM module:
monomorphization, dead-code elimination, and the release
whole-program transforms (internalize, globaldce,
MergeFunctions, gc-sections) all judge the program as a
whole, and the frontend still runs in full on every build.
Splitting emission per module would change those
semantics and needs its own design decision and proof, so
stage 4 instead generalizes the proven whole-program
object cache, which is safe and measurable today: on the
stage-3 basis, reverting A -> B -> A redid codegen in
full (the per-profile record names only B), and 22
distinct source variants left 22 cache entries with no
bound (measured probe).

## Bounded multi-version index

`target/build/objects/index.json` proves up to 16 object
versions by exact SHA-256, most recent first:
`{"generator":"claw-object-cache-index-v1","entries":
[{"object_fingerprint":...,"object_sha256":...},...]}`.
A build whose object fingerprint is proven by the record
(stage 3) or by the index, with the cached bytes still
hashing to the claimed SHA-256, reuses the object and
runs only the link -- so A -> B -> A is link-only, as is
any revert to a version still in the index. Recency is
index order, refreshed on populate and on a proven hit;
mtimes are never read, and invalidation stays exact
content hashing. The index is maintained inside the
project flock (concurrent builds stay serialized) with
the same staging + validate-and-exchange publish inside
the pinned `objects/` folder as every other implicit
artifact; `objects/` and the index are created only by a
build that fills them, and no display folders return.

## Eviction

Entries past the 16-version cap fall out of the index,
and a proven prior-artifact entry file that neither the
index nor any fingerprint record under
`target/build/fingerprints/` references is evicted
identity-checked inside the pinned folder -- it could
never be reused again, since nothing proves its hash. An
entry a record still references survives past the cap
(its record proof stays link-only reusable), and a user
file, symlink, or non-entry file planted in `objects/`
is never deleted or replaced. The cache is advisory as
before: a corrupt index is repaired, a user-file or
symlinked index is bypassed byte-identical (record proof
still works; the index is simply not maintained or
trusted until removed), a corrupt/tampered/symlinked
entry is repaired or bypassed, and populate/index
failure never fails a build. An index and entry forged
consistently together are trusted, the same
accidental-clobber boundary as the fingerprint record,
not a signature. `claw clean` keeps cache, index, and
records; `clean --cache` removes `objects/` (index
included) and `fingerprints/` as before.

## Measured

Full codegen (`target/` removed) versus indexed revert
(A -> B -> A, link-only) versus no-op hit, same machine,
interleaved rounds, median of 15. The VM was shared with
another lane's full compiler build throughout, so
absolute times are inflated roughly 5x over the stage-3
run and ratios are the evidence; debug ratios are
honestly small because the frontend plus runtime-object
re-emission plus LLD floor is not cached.

| case | full median | revert-index median | no-op median |
| --- | ---: | ---: | ---: |
| hello debug | 315.1 ms | 296.2 ms (1.06x) | 87.9 ms |
| hello release | 313.7 ms | 198.6 ms (1.58x) | 86.6 ms |
| collections debug | 583.8 ms | 414.7 ms (1.41x) | 182.9 ms |
| collections release | 728.8 ms | 231.8 ms (3.14x) | 125.9 ms |

Executable and object hashes are byte-identical to the
full build in every case, run output exact debug and
release, 20 further variants leave exactly 16 proven
entries (22 before this stage), and no empty directory
remains under `target/`.

## Tests and gate

TDD probe first: on the stage-3 basis the extended
`fingerprint-cache` suite failed exactly at the missing
`objects/index.json`; after this slice it passes whole,
including the forged-consistent index+entry marker proof
that an A -> B -> A revert copies the indexed bytes
verbatim, corrupt-indexed-entry repair, user-file and
symlink index bypass intact, eviction past the cap with
planted user-file/symlink/non-entry survivors and a
proven orphan evicted, record-referenced release entry
surviving debug eviction pressure and staying link-only
reusable, and a concurrent pair under the index (both
succeed, index valid, no staging litter). Gate: product
build with clang 18.1.3 and LLVM SDK 23.1.3 (changed
driver translation units rebuilt and relinked against
the basis objects on this shared VM; a from-scratch
build was started and stopped for CPU contention, so CI
remains the from-scratch proof); frontend 2074 counted cases and
mir-check suites; ctest subset fingerprint-cache,
driver-fs, native-object-api, mir-analysis,
public-examples-default 5/5; CLI-status suite. No syntax, appendix, or ledger change.

Residuals: per-module incremental is still not claimed
and `incremental/` is not created; the cap is a count
(16 versions), not a byte budget, so 16 large objects
can still be large (each entry is bounded only by the
512 MiB read bound, past which it is unproven and
redoes codegen); a user-file index disables index
maintenance and eviction until removed; `[link]` library
file contents and the system CRT/libc are still named
only by library name in the full fingerprint; the
non-POSIX index form maintains the index but performs no
eviction deletion and is not live-proven (Windows has
no native backend today).
