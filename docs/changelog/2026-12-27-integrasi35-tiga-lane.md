# Batch integrasi 35: tiga lane di atas batch integrasi 34 — 27 Des 2026

Union tiga lane lokal di atas basis integrasi34
`cde3b8b9` (tree sama dengan main `b028386d`):
perf carrier-per-level depth 200
(`2026-12-27-integrasi35-perf.md`), false-reject/staged
successor alias + Anchor fn payload + `Set[fn]` staged +
maker/result aggregate
(`2026-12-27-integrasi35-false-reject-staged.md`), dan
audit shape impor + scalar claimer + provenance holder
(`2026-12-27-integrasi35-audit-claim-reader-shape.md`).
Ketiganya ter-cherry-pick tanpa konflik tekstual;
tumpang tindih file di ownership/liveness/statements/
provparam/calls/core dan MIR borrow-check ter-auto-merge
dengan semua perbaikan dipertahankan, dibuktikan gate
penuh di bawah — bukan hanya merge bersih.

Isi ringkas: indeks hash guard/token, memo bukti flow
last-use, dan worklist MIR memangkas carrier-per-level
depth 200 ±2–2,7× (residual kuadratik jujur, tidak
diklaim linear); store sah lewat successor alias,
`Anchor[fn() -> ref Pool]`, dan maker+hasil dalam satu
tuple/shape kini exact dengan pasangan berbahaya tetap
`CAT0202`/`CAT0201`; tiga celah claim/provenance shape
impor dan closure claimer return scalar yang lolos
check/build lalu panic/stale di basis kini `CAT0202`
dengan pasangan legal tetap exact. `Set[fn]`/
`Map[fn, V]` staged bernama `CAT0109` bertutor wrapper
identitas eksplisit — identitas closure sebagai kunci
belum teratifikasi, keputusan maintainer (opsi dan
rekomendasi Fast/Safe/Simple di changelog lane
false-reject). Tidak ada entri/status sintaks baru,
tidak ada label G2 baru; lampiran tetap 197 entri
126N/6C/63R/2? basis `cde3b8b9`, ledger G2 tetap
101/509.

Gate union (Release, LLVM 23.1.3): build produk,
no-LLVM, dan harness fuzz masing-masing 0 warning;
`run_all_tests.sh` penuh lolos — frontend 1608 counted
cases (1591 basis + 10 lane false-reject + 7 lane
audit), property fuzz 922/922, coverage fuzz 6000
input tanpa temuan, robustness 48; ctest produk 17/17
dan no-LLVM 7/7; checker lampiran sintaks dan
validator ledger FEATURE-STATUS lolos.
