# Integrasi38 perf: carrier-per-level — 27 Des 2026

Slice perf di atas basis `ffca3e17` (tree `53753457`).
Residual integrasi37 adalah copy map baseline/after
ownership per level, scan release atas semua binding
per statement, dan pop worklist borrow MIR yang
O(depth²) pada scan/loop bersarang dengan satu carrier
per level. Semantik, sintaks, dan diagnostik tidak
berubah; tidak ada keputusan desain baru dan tidak ada
label G2 baru.

## Akar dan perbaikan

Ownership:

- Konstruksi after-state loop/scan dan tes
  entry-differs untuk second pass sekarang satu fused
  pass atas baseline: edge state tiap binding dicari
  sekali (array stack, spill ke vector hanya untuk
  body dengan banyak exit), lalu after value dan tes
  beda dibaca dari edge yang sama. Sebelumnya pass
  retain/merge/entry terpisah meng-hash ulang tiap
  nama binding ke tiap edge map dan menyalin map
  baseline lagi, per level nesting. Peran edge persis
  konstruksi lama (may-skip seed baseline + merge
  semua exit edge; must-enter/stop-only retain exit
  pertama + merge sisanya; `loop false` entry state;
  tanpa exit edge tidak ada after state), dan tes
  entry-differs dilewati bila second pass memang tidak
  bisa jalan.
- Map baseline ditulis ulang in-place menjadi
  after-state lalu di-move, bukan membangun map kedua
  dengan alokasi node + copy key per binding per
  level. Nilai entry asli yang tertimpa disimpan
  hanya bila second pass masih mungkin jalan dan
  after value-nya benar-benar beda field-per-field;
  entry state second pass memulihkan simpanan itu di
  atas after-state. Daftar lexical guard baseline
  memakai handle owning (`shared_ptr`) agar tidak
  dangling sesudah entry ditulis ulang, dan dibangun
  lazy hanya saat kandidat tidak ter-cover daftar
  aktif baseline.
- Snapshot `releasedLexicalGuards` per level sekarang
  vector pointer shared, bukan copy map beserta string
  tiap guard; guard yang tertimpa di dalam body tetap
  tidak men-cover entry guard, persis seperti copy map
  lama.
- Tes borrow-carrier (release, per binding per
  statement) dan tes syntactic Fn (join ownership, per
  binding per level) di-cache di `SharedResolvedType`,
  terbawa copy wrapper dan di-reset oleh `mut()` —
  mutasi type hanya lewat `mut()` atau ganti wrapper
  utuh, jadi cache tidak bisa basi.

Gate MIR:

- Transfer per blok sekarang delta atas slot relevan:
  slot yang bisa dibaca/ditulis transfer blok (sumber
  dan target borrow creation dan define, plus slot
  borrower yang di-retarget transfer ownership Fn)
  dicatat sekali per blok. Revisit worklist yang slot
  relevannya berisi persis sama (termasuk nama dan
  urutan root, bukan hanya may-set) dengan entry
  ter-cache menerapkan delta ter-cache ke entry baru,
  bukan me-resolve ulang snapshot tiap event. Eksak
  per induksi instruksi: tiap read melihat isi yang
  sama seperti transfer ter-cache (slot entry oleh tes
  relevansi, slot yang ditulis sebelumnya oleh langkah
  sebelumnya), slot tak relevan pass-through dari
  entry baru. Blok yang transfer-nya gagal tetap
  dikecualikan dari cache seperti sebelumnya.

Sema:

- `snapshotFnCategories` menguji keberadaan Fn sebelum
  memasukkan symbol ke set dedup: binding polos di
  rantai scope dalam tidak lagi mengalokasi node hash
  per symbol per snapshot. Dedup tetap menjaga symbol
  Fn yang terjangkau dari lebih dari satu scope.

Diukur lalu ditolak: memo pasangan node HAMT di
`PersistentStateMap` (subset/equals/union) membuat
semua bentuk 5–15% lebih lambat pada bench interleaved
dua sesi, jadi di-revert total. Snapshot baseline
sebagai vector + reuse map `varStates` sebagai
after-state juga ditolak sebelum implementasi: second
pass membutuhkan body-end state utuh untuk merge back
edge, dan after value yang sudah ter-merge exit edge
lain tidak bisa menggantikannya tanpa mengubah
semantik entry state.

## Angka

CPU median anak proses, Release, 11 run per titik,
basis/slice interleaved dalam sesi yang sama (detik
CPU). Toolchain SDK LLVM 23.1.3. Mesin dipakai lane
lain bersamaan, jadi hanya perbandingan interleaved
dalam sesi ini yang sah; angka absolut antar sesi
bergeser.

| bentuk | basis 100/200 | slice 100/200 | rasio 100→200 basis→slice |
| --- | --- | --- | --- |
| scan-rebind | 0,112 / 0,410 | 0,099 / 0,346 | 3,65× → 3,50× |
| loop-carrier | 0,205 / 0,429 | 0,191 / 0,374 | 2,09× → 1,95× |
| carrier-live | 0,079 / 0,290 | 0,077 / 0,276 | 3,65× → 3,59× |
| scan polos | 0,033 / 0,108 | 0,034 / 0,109 | 3,24× → 3,22× |

Depth 200 membaik 1,00–1,18× tergantung bentuk
(scan-rebind −16%, loop-carrier −13%, carrier-live
−5%, scan polos dalam noise). Jujur residual: rasio
penggandaan masih 1,95–3,59×, belum linear dan tidak
diklaim linear. Lantai tersisa: satu copy map baseline
ownership per level atas O(depth) binding (copy kedua
untuk after-state sudah hilang, copy pertama belum;
representasi flat/COW untuk `varStates` tetap dinilai
terlalu berisiko tanpa audit referensi menyeluruh),
scan release yang masih mengiterasi semua binding per
statement, dan subset/union HAMT + hash string yang
tersebar di gate MIR dan flow proof. Profil
carrier-live depth200 sesudah slice: leaf hashtable
string ±12%, subsetRec MIR ±6,5%, sisanya difus —
tidak ada satu fungsi dominan berikutnya yang murah.

## Exactness dan gate

16 probe legal/berbahaya identik basis pada rc + set
kode CAT (`DIFF []`): scan/loop/carrier-live legal dan
mutasi owner saat carrier hidup `CAT0202`, mutasi
sesudah last use dan sesudah rebind-kill legal, mutasi
sebelum last use `CAT0202`, alias dan closure disimpan
`CAT0202`, branch merge legal dan mutasi `CAT0202`,
mutasi carrier luar dari kedalaman `CAT0202`, move
owner saat carrier hidup `CAT0201`. Gate: build produk
Release 0 warning; frontend 1646 counted cases;
robustness 48 cases; ctest `mir-analysis`,
`syntax-form-inventory`, `frontend-inventory-audit`,
`diagnostic-quality`, dan `property-fuzz-gate` lolos
(5/5). Tidak ada entri/status sintaks baru. Indeks
`docs/changelog/README.md` tidak diedit tangan
(digenerate ulang oleh proses integrasi).
