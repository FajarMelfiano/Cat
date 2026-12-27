# Integrasi36 audit: summary closure dispatch tak ter-resolusi — 27 Des 2026

Lane audit di atas basis integrasi35 `4870b063`
(tree `ca42c8e3`). Probe RED dulu: residual summary
closure yang memanggil closure parameter atau
dispatch tak ter-resolusi ternyata bukan sekadar
unknown/simbolik yang aman — tiga keluarga bentuk
gaya pemakai nyata lolos `check`/`build`/`validate`/
`llvm` lalu panic runtime `static value was already
taken` (exit 134). Semuanya ditutup di akarnya;
pasangan legal tetap exact. Tidak ada keputusan
desain baru (`Set[fn]` tidak disentuh), tidak ada
entri/status sintaks baru, tidak ada label G2 baru.

## Celah terbukti

- Closure yang menyerahkan claimer ke helper yang
  memanggil parameternya:
  `val outer = || apply(|| claim_len())` dipanggil di
  samping handle hidup Pool yang sama. Varian ident
  claimer, dua tingkat `apply2`, maker yang
  mengembalikan closure itu, dan `apply_out` dengan
  `ref mut` out semuanya lolos di basis.
- Closure yang memanggil parameternya sendiri
  (`|f| f()`) diserahkan claimer, termasuk bentuk
  higher-order `outer(apply)` dan tangkapan parameter
  maker/closure luar (`make(apply)` yang
  mengembalikan `move || f(|| claim_len())`).
- Dispatch bound generik scalar:
  `run_it(ref c)` dengan `T: Measure` yang
  implementasinya claim Pool dan return scalar,
  lokal maupun impor; juga closure di atasnya dan
  maker generik yang menyimpan dispatch ke closure.
- Varian impor ketiganya: helper `apply` impor di
  dalam closure, maker impor yang mengembalikan
  closure `apply`, dan `run_it` impor.

Akar bersama: komposisi summary berhenti di
dispatch. Event summary lokal tidak ada (hanya root
konkret `fnClaimRoots`), dependency parameter pada
event callee tidak dikomposisikan dengan argumen
aktual, parameter closure di-seed unknown sehingga
summary-nya racun, dispatch scalar tidak dicatat
sebagai effect di walk ekspor workspace, dan term
effect dispatch yang tercatat tidak ditandai
`effect` sehingga resolusi membaca summary maker
implementasi (kosong untuk scalar), bukan effect-nya.

## Perbaikan

- Dependency summary menjadi `ClaimDep` berstruktur:
  path/input/delta plus argumen invocation yang
  tercatat (`f(claimer)` di badan) dan identitas
  placeholder parameter. `callDeps` adalah namespace
  terpisah untuk argumen call nilai itu sendiri,
  sejajar `paramDeps` untuk input deklarasi
  melingkupi; keduanya tidak pernah meng-alias indeks
  satu sama lain. Placeholder yang menyeberangi
  batas closure dirutekan ke namespace pemilik
  parameternya.
- Parameter closure di-seed simbolik (bukan unknown)
  di checker lokal dan walk ekspor workspace:
  `|f| f()` summary-nya dependency call, dikomposisikan
  di situs call dengan closure aktual — termasuk
  aktual yang claim lewat argumennya sendiri
  (higher-order), dan dependency yang argumen
  invocation-nya sudah tercatat tidak lagi dibawa
  sebagai callDeps hasil (yang meracuni summary
  hasil menjadi unknown).
- Event summary per deklarasi lokal
  (`fnClaimEventSummaries`, fixpoint yang sama):
  apa yang di-claim panggilan deklarasi itu pada
  depth 1, simbolik di inputnya. Event call bernama
  mengomposisikannya dengan argumen aktual; effect
  impor mengomposisikan dependency parameternya
  dengan cara yang sama; resolusi dispatch effect
  membaca event summary implementasi lokal.
- Call dispatch bound dicek terhadap root hidup
  persis seperti call closure (tidak ada deklarasi
  lokal di bawah identitas kontrak untuk di-recheck,
  dan claim scalar-nya tidak distempel token view).
- Walk ekspor workspace mencatat effect dispatch
  tanpa syarat return membawa borrow (claimer scalar
  claim persis seperti claimer view), dan term
  effect-nya ditandai `effect` pada depth 1.

## Bukti fixture

Semua fixture bad di bawah lolos `check` di basis
(RED terverifikasi, tiga bentuk pertama juga
build+run panic 134) dan sekarang `CAT0202`;
pasangan legalnya tetap lolos check dan run exact
debug+release (output `0`/`7`):

- `revise_bad_static_claim_apply_claimer_closure`,
  `revise_bad_static_claim_closure_param_dispatch`,
  `revise_bad_static_claim_bound_dispatch_scalar`,
  `revise_bad_static_claim_higher_order_apply`,
  `revise_static_claim_apply_legal`.
- `revise_bad_static_claim_imported_apply`,
  `revise_bad_static_claim_imported_make_apply`,
  `revise_bad_static_claim_imported_bound_dispatch`.

Probe langsung 18 bentuk bad (lokal + impor)
semuanya `CAT0202` sesudah perbaikan; parity
check/build/validate/llvm atas bentuk pertama
semuanya menolak.

## Audit lain: tertutup di basis / residual jujur

- Ekstraksi scalar claimer dari Map/Queue (pick
  payload), Anchor shape, `Vec[Anchor[fn]]`, scan,
  Arena, Pool: semuanya `CAT0202` di basis.
  Provenance lewat `apply` dan holder bound:
  `CAT0202` di basis.
- CLI trust boundary: entry `../` ditolak bertutor,
  `[link] libraries` injeksi flag/path ditolak,
  import traversal ditolak parser, `target/` symlink
  diganti direktori nyata saat build dan `clean`
  tidak menghapus isi target symlink. Output
  eksplisit lewat symlink menimpa targetnya — itu
  path pilihan pemakai sendiri, sesuai keputusan
  output eksplisit yang sudah teratifikasi.
- Residual false-reject successor alias lewat Span
  writable tetap konservatif `CAT0202` (sound, belum
  exact), sama seperti catatan integrasi35; alias
  hasil call `ref mut` ditolak bernama di sema.
- Bukti irisan ini probe + fixture + gate di bawah,
  bukan bukti formal.

## Gate

- Build produk Release LLVM SDK 23.1.3
  (`~/workspace/tools/LLVM-23.1.3-Linux-X64/bin/clang++`,
  bukan clang sistem): 0 warning.
- Frontend penuh: 1616 counted cases lolos
  (1608 basis + 8 fixture lane ini).
- CTest relevan 7/7 lolos: mir-analysis, driver-fs,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate,
  native-direct-integration.
Indeks `docs/changelog/README.md` tidak diedit tangan
(digenerate ulang oleh proses integrasi), dan
lampiran sintaks tidak disentuh.
