# Integrasi44 perf: carrier-per-level dan regresi closure-bound — 28 Des 2026

Slice perf di atas basis `2ffbc40f` (integrasi43).
Dua pekerjaan: residual carrier-per-level
integrasi43 (rasio penggandaan 2,15–3,22×) dan
regresi summary integrasi43 yang membuat fuzz
`closure-bound-reject` timeout 5 detik di CI ASan
(check user program kecil itu 0,015 detik di
integrasi42, 0,109 detik di basis integrasi43, dan
1,35 detik di ASan — angka koordinator). Semantik,
sintaks, dan diagnostik tidak berubah; tidak ada
keputusan desain baru dan tidak ada label G2 baru.

## Regresi closure-bound: akar dan perbaikan

Profil sampling leaf basis pada program fuzz
tersebut: alokasi libc ±55% leaf, `summaryKey`
9,4%, `depKey` 6,8%, salinan `ClaimDep` 2,2%,
operasi pohon `std::set` ±7%, mutasi string ±6%.
Instrumentasi sementara menghitung 437.414
panggilan `depKey` dalam satu check: perbandingan
`ClaimDep::operator<` membangun dua string kunci
rekursif (termasuk argumen summary bersarang) untuk
setiap perbandingan `std::set`, `FnClaimSummary::
operator==` membangun string kunci utuh, dan
dedup dispatch serta kunci effect melakukan hal
yang sama. Di belakang itu, dep wildcard (depth 0)
dimaterialisasi `applyClaimSummary` ke semua depth
1..256 (saturasi `kMaxClaimDepth`), dan tiap depth
membangun ulang peta dep, argumen invocation, dan
set dep aktual — salinan dalam argumen summary per
salinan dep.

Perbaikan (`claim_summary.cpp`, `types.h`,
`ownership_claims.cpp`):

- Perbandingan struktural field demi field
  (`compareDep`/`compareSummary`/`compareDispatch`/
  `compareTypeKey`/`compareEffectKey`) menggantikan
  pembangunan string kunci di semua operator
  urutan/kesetaraan summary. Cap kedalaman sama
  (`depth > 512` dianggap setara, meniru truncasi
  kunci lama yang menjadi tumpuan terminasi
  fixpoint), dispatch dibandingkan sebagai multiset
  seperti kunci lama yang mengurutkan term, dan
  kunci effect hanya membandingkan field yang dulu
  dieja string kuncinya (argumen dispatch tidak
  ikut, persis perilaku lama). Urutan set/peta bisa
  berbeda dari urutan string kunci hanya di tempat
  ejaan desimal angka mengurut berbeda dari
  nilainya; kesetaraannya sama kecuali tabrakan
  separator string lama yang kini dibedakan (lebih
  ketat). Konsumen tidak membaca urutan dep.
- Argumen dep menjadi shared copy-on-write
  (`SharedClaimArgs`): salinan dep berbagi vektor
  argumen, mutasi elemen memisahkan dulu. Dep yang
  berbagi argumen yang sama dibandingkan setara
  tanpa berjalan menelusuri argumen.
- Argumen invocation di-cache per alamat argumen
  shared dalam satu `applyClaimSummary`, jadi 256
  depth tidak menghitung ulang komposisi yang sama.
- `unionClaimSummary` mengembalikan apakah target
  berubah, jadi tiga situs fixpoint tidak lagi
  menyalin summary utuh (256 set dep pada summary
  jenuh) hanya untuk membandingkan sebelum/sesudah.

Angka mentah, `claw check` Release SDK, interleaved
21 run, median CPU detik, mesin berbagi:

| program fuzz | basis | slice |
| --- | ---: | ---: |
| closure-bound-reject-1-1 | 0,108 | 0,044 |
| closure-bound-reject-1-7 | 0,109 | 0,044 |
| closure-bound-reject-3-3 | 0,110 | 0,046 |
| closure-bound-reject-3-9 | 0,111 | 0,045 |

Sekitar 2,5× lebih cepat dari basis, tetapi masih
±3× dari 0,015 detik integrasi42 — belum pulih
penuh, dan tidak diklaim pulih. Skala ASan basis
(1,35 detik pada 0,109 user, ±12×) menempatkan
slice di kisaran 0,55 detik, jauh di bawah timeout
5 detik; itu perkiraan dari rasio koordinator,
bukan pengukuran ASan slice. Lantai tersisa adalah
materialisasi wildcard ke 256 depth itu sendiri:
menghindari ekspansinya berarti mengubah
representasi summary (konsumen membaca depth
spesifik dan wildcard secara terpisah), yang tidak
dilakukan di slice ini. rc/stdout/stderr keempat
program identik basis.

## Carrier-per-level: akar dan perbaikan

Profil sampling leaf basis depth200 (10 run per
bentuk): alokasi libc ±30–40% leaf di semua bentuk,
`_Hash_bytes` 2–5%, `__dynamic_cast` ±4–6%;
loop-carrier didominasi `BorrowFlowProof::solve`
8,3% + segment 4,2%; carrier-live tersebar di
`checkMirBorrows`, transfer block, analisis move
dan drop MIR. Cache memo flow carrier masih
`unordered_map` node-per-entri, dan cache crossing
menyimpan satu entri per carrier per level —
alokasi plus hash kuadratik terhadap depth.

Perbaikan:

- `FlatMemoMap` open-addressing (satu vektor slot,
  hash dicampur splitmix, tumbuh pada load 0,7,
  tanpa erase/iterasi) di `ownership.h`, dipakai
  cache segment/crossing flow, segment cache
  bersama, konteks carrier, grup alt, urutan dan
  konteks statement, dan set fail-closed chain.
  Pointer hasil `find` tidak dipegang melewati
  insert ke tabel yang sama (diaudit per situs).
- Delta join MIR (`mir_borrow_check.cpp`): slot
  berubah dari vektor per pop worklist menjadi
  array stack 16 + spill vektor, isi dan urutan
  sama.

Angka mentah sesi bersih terakhir, `claw check`
Release SDK, interleaved 11 run, median CPU detik:

| bentuk | basis 100 | slice 100 | basis 200 | slice 200 | rasio slice 100→200 |
| --- | ---: | ---: | ---: | ---: | ---: |
| scan-rebind | 0,051 | 0,050 | 0,125 | 0,125 | 2,50× |
| loop-carrier | 0,052 | 0,048 | 0,148 | 0,126 | 2,63× |
| carrier-live | 0,072 | 0,070 | 0,219 | 0,211 | 3,01× |
| scan polos | 0,033 | 0,033 | 0,083 | 0,082 | 2,48× |

Sesi kedua khusus depth200 (25 run, rasio
berpasangan median slice/basis, binary sebelum
perbaikan summary): scan-rebind 0,942,
loop-carrier 0,777, carrier-live 0,929, scan polos
1,017 (dalam derau). Loop-carrier membaik paling
banyak, carrier-live sedikit, scan-rebind dan scan
polos praktis datar di sesi bersih. Rasio
penggandaan slice masih 2,48–3,01×: **belum
linear, dan tidak diklaim linear.** Lantai
tersisa persis yang dicatat integrasi43: copy map
baseline ownership per level, scan release semua
binding per statement, pop worklist MIR, ditambah
alokasi umum dan `dynamic_cast`.

## Exactness dan gate

- 26 probe pasangan (legal scan/loop/carrier-live/
  rebind/alias/branch/stop/claimer sekali dan
  penolakan CAT0202/CAT0201 di scan/loop/branch/
  join/ekstraksi claimer): rc/stdout/stderr identik
  basis, `DIFF []`. Probe legal dijalankan debug
  dan `--release`: rc/stdout identik, stderr identik
  setelah waktu build dinormalisasi.
- Empat program fuzz closure-bound: identik basis.
- Build produk SDK LLVM 23.1.3 Release: rc 0,
  0 warning. Build produk clang 18.1.3: rc 0,
  0 warning.
- Frontend suite: `[frontend/pass] 1745 counted
  cases`, rc 0.
- ctest `mir-analysis`, `syntax-form-inventory`,
  `frontend-inventory-audit`, `diagnostic-quality`:
  4/4 lolos.
