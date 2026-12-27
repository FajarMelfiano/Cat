# Batch integrasi 36: tiga lane + keputusan Set[fn] opsi B — 27 Des 2026

Union tiga lane lokal di atas basis integrasi35
`4870b063`: perf persistent carrier/HAMT/bit-plane
(`2026-12-27-integrasi36-perf.md`), false-reject
successor call/Span alias + plain maker move +
destructure independen
(`2026-12-27-integrasi36-false-reject.md`), dan audit
komposisi summary dispatch closure + claim scalar
bound
(`2026-12-27-integrasi36-audit-dispatch-claim.md`).
Cherry-pick perf bersih; cherry-pick false-reject
konflik konten di `mir_borrow_check.cpp` dan
`ownership.h`, diselesaikan mempertahankan semua
perbaikan kedua lane: representasi flow MIR adalah
persistent HAMT perf (daftar present copy-on-write
lane false-reject tersisih oleh representasi itu),
blok `envRootBorrowers` + retarget root borrower
maker-move dipertahankan di atasnya, dan `TrackedVar`
memuat cache release-scan perf sekaligus
`provenIndependentTuple` false-reject. Cherry-pick
audit sesudahnya bersih.

Dua celah union ditemukan dan ditutup di akarnya,
bukan disederhanakan: identity-join
`mergeTrackedState` perf melewati AND
`provenIndependentTuple` (branch proven vs
maker/result bisa lolos destructure) dan
`entryDiffers` `checkRepeatedBody` tidak melihat
downgrade bukti tuple di back edge; keduanya kini
memasukkan field itu, dipin fixture
`revise_bad_tuple_destructure_branch_mixed.cat`
(`CAT0202`). Coverage fuzz menemukan
stack-use-after-scope di analisis destructure lane
false-reject: `signature` menunjuk `MethodSignature`
by-value yang lokal di blok `if` (dua tempat);
optional-nya diangkat ke scope pemakai, input crash
yang sama kini bersih.

## Keputusan Set[fn] opsi B (teratifikasi 27 Des 2026)

Closure tidak pernah kunci langsung, seperti float:
`Set[fn(...)]`/`Map[fn(...), V]` ditolak bernama
final `CAT0109` di semua posisi kunci (literal,
insert/contains/remove/get, bound generik
terinstansiasi `fn`, field `fn` di
`@derive(Hash, Equal)`), bertutor identitas
eksplisit — wrapper shape berfield `id` + closure
dengan `Hash`/`Equal` tulisan tangan atas `id` saja,
atau `Map[Int32, fn(...)]`. Identitas code dan
identitas environment tidak pernah identitas kunci.
Closure tetap nilai biasa di `Vec[fn]`, value `Map`,
dan field shape. PRD, SPEC, spec/semantics butir 15,
lampiran sintaks, STATUS, dan ledger
`G2-PRD-2-HASH-EQUALITY`/`EQUALITY` konsisten;
tidak ada label G2 baru, tidak ada entri/status
sintaks baru (lampiran tetap 197 entri
126N/6C/63R/2?, ledger tetap 101/509). Bukti:
`revise_bad_set_fn_key.cat`,
`revise_bad_map_fn_key.cat`,
`revise_bad_generic_fn_key_bound.cat`,
`revise_bad_shape_derive_fn_field_key.cat`, dan
wrapper exact `revise_closure_identity_wrapper_native.cat`
debug+release (duplikat id mempertahankan closure
pertama, `Map[id, fn]` get/contains/remove,
`Vec[fn]`).

Residual jujur tiap lane tidak berubah dari
changelog lane-nya: perf belum linear (rasio
100→200 ±2,9–3,8×), pasangan tuple parameter dan
maker impor/contract/foreign belum terbukti
independen, Span polos hasil call belum terbukti
writable, dan bukti audit adalah probe + fixture +
gate, bukan bukti formal.

## Gate union

Toolchain SDK LLVM 23.1.3
(`~/workspace/tools/LLVM-23.1.3-Linux-X64/bin/clang`
dan `clang++`, bukan clang sistem), ninja 1.12.1,
CMake 3.28.3, Release. Build produk, no-LLVM, dan
harness fuzz masing-masing 0 warning;
`run_all_tests.sh` penuh lolos — frontend 1632
counted cases (1608 basis + 11 false-reject + 8
audit + 1 branch-mixed union + 4 keputusan Set[fn]),
property fuzz 922/922, coverage fuzz 6000 input
tanpa temuan, robustness 48; ctest produk 17/17 dan
no-LLVM 7/7; checker lampiran sintaks dan validator
ledger FEATURE-STATUS lolos.
