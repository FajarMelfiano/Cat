# Integrasi41 audit: bukti Span cabang statement, store lewat Span binding — 27 Des 2026

Lane audit di atas basis integrasi40 `f9e9cb42`
(tree `6a20f824`). Probe RED dulu, gaya pemakai
nyata: dispatch/claim/provenance residual, bentuk
baru Span contract `ref mut Span[T]`, parity
check/build/validate/llvm, dan progress CLI.
Dua keluarga celah terbukti eksekusi di basis;
keduanya ditutup di akarnya, pasangan legal tetap
exact debug+release. Tidak ada keputusan desain
baru, tidak ada entri/status sintaks baru, tidak
ada label G2 baru, progress CLI tidak regresi
(build-ux lolos).

## Celah terbukti

- Implementasi contract `-> ref mut Span[T]` yang
  mengembalikan derivasi shared dari cabang
  statement-`if`/`pick` (atau assign shared di
  cabang, return shared bersarang di cabang
  ekspresi, binding terbukti yang men-shadow
  binding shared di dalam `scope`) lolos bukti
  derivasi: dispatch generik lalu menulis lewat
  Span shared itu di bawah borrow shared yang
  hidup (shared berubah 7 menjadi 99, check/build/
  validate/llvm lolos). Akarnya: walk bukti
  `spanReturnBodyProvenWritable` hanya merekursi
  IfStmt/PickStmt, padahal statement `if`/`pick`
  terparse sebagai expression statement; classify
  cabang ekspresi hanya melihat tail, dan binding
  scope tidak dipulihkan sesudah scope.
- Helper yang menyimpan closure provenance atau
  claimer lewat binding Span lokal
  (`var view = fs.span()` lalu `view[0] = f`),
  termasuk alias, view hasil cabang, helper-of-
  helper, metode, dan dispatch contract
  konkret/generik `h.view(fs)`, kehilangan guard
  sumber: mutasi owner tertangkap sesudah helper
  kembali lalu panggilan lewat kontainer membaca
  memori bebas (output sampah), dan claimer
  tersimpan panic `already taken` di samping
  handle hidup. Store langsung `fs[0] = f` dan
  `fs.push(f)` sudah tertolak di basis. Akarnya
  tiga lapis summary yang sama-sama mencatat store
  ke binding lokal, bukan ke tempat sumbernya:
  equation store-effect sema (carrier hanya
  `ref mut`, bukan Span; equation panggilan
  dispatch tidak menamai tempat parameter), alias
  claim env ownership, dan walk ekspor workspace.

## Perbaikan

- Walk bukti Span, classifier nilai, dan scan
  ekspresi saling rekursif: cabang expression
  statement, return/assign di dalam cabang
  ekspresi di mana pun (argumen, kondisi, nilai
  binding/return), merge alternatif exhaustif
  (assignment terbukti di kedua cabang tetap
  terbukti), dan pemulihan binding shadow
  scope/blok/cabang. Derivasi shared di jalur
  mana pun sekarang `CAT0109` di implementasi.
- Store lewat carrier Span dicatat sebagai store
  effect tempat sumbernya di sema (termasuk
  konservatif ke setiap input `ref mut`
  fn-container bila sumbernya equation panggilan
  dispatch), alias view di claim env ownership
  meng-union summary claimer ke kontainer sumber,
  dan walk ekspor mencatat store lewat view lokal
  sebagai effect parameter sumbernya. Pasangan
  berbahaya tetap `CAT0202` di
  check/build/validate/llvm.

## Bukti fixture

Semua fixture bad di bawah RED terverifikasi di
basis dan sekarang tertolak di keempat mode;
pasangan legalnya lolos check dan run exact
debug+release (output `7 99 7 99 1 4 0`):

- `revise_bad_span_contract_stmt_branch_impl`,
  `revise_bad_span_contract_pick_branch_impl`,
  `revise_bad_span_contract_scope_shadow_impl`
  (`CAT0109`).
- `revise_bad_span_fn_helper_span_store`,
  `revise_bad_static_claim_helper_span_store`
  (`CAT0202`).
- `revise_span_branch_proof_legal_native`:
  assignment terbukti kedua cabang + shadow scope
  di bawah dispatch generik, store helper Span
  binding dengan mutasi sesudah panggilan terakhir
  kontainer, claimer tersimpan mengklaim sekali.

Probe lain tertutup di basis: maker branch/pick
dispatch, maker metode/contract, helper-of-helper
metode dua tingkat, dispatch contract claim
konkret/generik, dispatch tersimpan shape/loop,
provenance maker dispatch. Parity dead-code
release (`CAT0301` error) vs check/validate/llvm
tetap seperti kontraknya.

## Residual jujur

- Saturasi kedalaman claim dan kebijakan summary
  `unknown` tanpa root terbukti tidak berubah
  (residual integrasi39/40).
- Metode yang mengembalikan `Span[fn]` dari field
  miliknya sendiri tetap false-reject lama
  `CAT0202` (residual integrasi40), tidak
  diputuskan di lane ini.
- Bukti irisan ini probe + fixture + gate di
  bawah, bukan bukti formal.

## Gate

- Build produk Release LLVM SDK 23.1.3
  (`~/workspace/tools/LLVM-23.1.3-Linux-X64/bin/clang++`):
  0 warning.
- Frontend penuh: 1702 counted cases lolos.
- CTest relevan 5/5 lolos: mir-analysis,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, native-direct-integration.
- CLI build-ux lolos (progress tidak regresi).
