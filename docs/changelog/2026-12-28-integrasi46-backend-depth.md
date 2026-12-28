# Integrasi46 backend: ledakan compile depth di admission — 28 Des 2026

Slice backend di atas basis `714d8888` (integrasi45).
Targetnya temuan bench `docs/bench/RESULTS.md`: workload
depth (scan+span bersarang) `llvm` 0,633/5,069/41,108 detik
di depth50/100/200 dan `build` depth200 82,873 detik,
super-kuadratik terhadap kedalaman sarang, padahal
frontend/MIR/LIR nyaris linear dan IR yang dihasilkan
linear (depth200: 12.445 baris LLVM IR). Semantik,
sintaks, diagnostik, dan safety tidak berubah; tidak ada
keputusan desain baru dan tidak ada label G2 baru.

## Profil fase dan akar

CPU detik (rusage anak, tahan kontensi mesin berbagi),
binary basis, depth40/80: `check`/`mir`/`lir` ±0,03/0,07,
`llvm` 0,48/3,28 (rasio penggandaan 10→20→40→80:
2,7×/5,7×/6,8×, mendekati kubik), `llvm --release`
depth40 0,55 (merge runtime + O2 + print hanya +0,08),
`build` depth40 0,97 ≈ 2× `llvm`. Build ke output yang
ditolak guard artefak — berhenti sesudah admission,
sebelum builder/object/LLD — memakan CPU yang sama dengan
`llvm` penuh (depth80: 3,16 vs 3,28), jadi admission
adalah ±96% CPU `llvm`; builder, verifier, dan print IR
kecil. `build` ≈ 2× `llvm` karena admission jalan dua
kali (preflight sebelum artefak disentuh, lalu lagi di
emit object); release sama karena pre-gate release hanya
jalan bila ada warning.

Di dalam admission, akarnya verifikasi ownership-flow
(`admission_ownership.cpp`): state per blok adalah dua
`unordered_map<string, …>` yang mengakumulasi setiap
identitas yang pernah didefinisikan di sepanjang jalur,
dan fixpoint-nya full-pass atas semua blok. Scan
bersarang membutuhkan depth+1 pass (tiap pass
menggelembungkan identitas terakumulasi satu level sarang
ke luar lewat back-edge), tiap pass menyalin,
membandingkan, dan men-join hash map string tiap blok:
passes × blok × ukuran state, kubik dengan konstanta
hash+alokasi. Simulasi abstrak fixpoint yang sama
menghitung 81 pass dan 6,57 juta operasi entri di
depth80. Dominator admission (`std::set` per blok,
disalin/diiris per pass) kuadratik alokasi di belakangnya.

## Perbaikan

- State ownership dense ter-intern: identitas diintern
  sekali per fungsi ke id integer (definisi + binding +
  setiap identitas yang disentuh instruksi), state jadi
  dua vektor byte per blok; salin/banding/join adalah
  scan byte linear tanpa hash/alokasi. `Absent` vs
  `False` provenance closure tetap dibedakan persis
  seperti entri map yang hilang vs tersimpan. Fakta
  tracked/owned per identitas dan fakta tipe per ejaan
  tipe dihitung sekali, bukan per use per pass; binding
  yang termaterialisasi di awal blok diindeks per blok.
- Dirty-skip dengan jadwal pass yang sama: blok dikunjungi
  dalam urutan indeks, pass demi pass, join ke blok
  sesudahnya terlihat di pass yang sama dan join ke blok
  sebelumnya menunggu pass berikut — persis bentuk
  full-pass. Blok yang inputnya tidak berubah sejak
  terakhir diproses dilewati: transfer-nya akan
  menghasilkan out-state yang sama dan join-nya men-join
  ulang out-state yang sama ke in-state yang hanya tumbuh
  (join monoton dan idempoten per identitas), jadi
  melewatinya tidak mengubah state mana pun. Input blok
  adalah in-state-nya plus, untuk header scan, out-state
  predecessor back-edge yang dibaca join exit-nya;
  keduanya menandai blok dirty saat berubah. Trajektori
  state dan in-state final yang dinilai verify pass
  identik dengan bentuk full-pass. Blok unreachable tidak
  pernah dirty (bentuk pertama perbaikan ini menggantung
  di fixture dengan blok unreachable; tertangkap sweep
  native dan diperbaiki sebelum commit).
- Dominator admission jadi bitset per blok dengan
  persamaan dan urutan pass yang sama; query dominasi
  adalah bit-test.
- Indeks sekali pakai: scan-init per item binding key,
  successor hidup per blok, dan predecessor back-edge per
  header dihitung sekali, bukan diturunkan ulang per pass
  per header.

## Angka

Interleaved old/new, workload bench persis
(`docs/bench/workloads/depth{50,100,200}.cat`), median
CPU detik (depth50/100: 3 run, depth200: 2 run; wall
tidak dilaporkan karena lane lain berjalan paralel):

| workload | llvm basis | llvm slice | build basis | build slice |
| --- | ---: | ---: | ---: | ---: |
| depth50 | 0,866 | 0,075 | 1,546 | 0,102 |
| depth100 | 6,155 | 0,147 | 11,716 | 0,270 |
| depth200 | 49,583 | 0,697 | 87,733 | 0,838 |

Depth200 `llvm` 71× dan `build` 105× lebih cepat dalam
CPU; terhadap angka bench dinding basis (41,1/82,9 detik
di mesin yang lebih sepi) slice berada di bawah 1 detik
CPU. Rasio penggandaan slice depth100→200: `llvm` 4,7×,
`build` 3,1× — masih di atas linear karena state dense
tetap mengakumulasi identitas dan blok luar tetap
diproses ulang saat in-state-nya tumbuh, tetapi
konstantanya runtuh; tidak diklaim linear.

Fase slice depth200 (median CPU 3 run, sesi lebih sepi):
`check` 0,188, `mir` 0,131, `lir` 0,194, `llvm` 0,489,
`llvm --release` 1,536, `build` 0,803,
`build --release` 2,187. Sisa release didominasi O2 LLVM
sendiri: `opt -O2` SDK atas IR program depth200 0,917
detik CPU dan `llc -O2` 0,315 — pipeline opt tidak
diubah. `hello`/`repr200` tidak regresi (CPU median
`llvm` 0,011/0,085 vs basis 0,012/0,091;
`build --release` 0,037/0,132 vs 0,036/0,137).

## Exactness dan gate parsial

- 12 probe pasangan legal/berbahaya (closure copy
  borrow, closure di loop + move, owned scan bersarang,
  conditional drop, definite assignment, payload pick,
  blok unreachable; use-after-move, closure escape,
  copy closure move, mutasi owner saat scan, move di
  cabang hidup): `check`/`llvm`/`llvm --release`/
  `build`/`build --release` rc/stdout/stderr identik
  basis, termasuk stdout run dan ukuran exe.
- Sampel fixture semantik (183 dari 1279, tiap ke-7):
  `llvm` identik basis 183/183 (157 penolakan).
- Sampel fixture native (99 dari 295, tiap ke-3):
  `build --release` + run identik 98/99; satu timeout
  slice di bawah kontensi adalah bug dirty unreachable
  di atas, sesudah perbaikan fixture itu
  (`revise_foreign_c_scalar`) identik basis termasuk
  ukuran exe 7208 byte.
- `run_backend_tests.sh` (CLAW_EXE slice, clang SDK):
  rc 0. Direct sweep native: PASS=273 BUILD-FAIL=22
  (set terpaku) TIMEOUT=0 dari 295.
- Semua `admission_*.cpp` terkompilasi bersih
  `-Wall -Wextra` clang 18.1.3 (satu warning lama di
  `admission_types.cpp`, bukan slice ini).
- Binary slice dibangun inkremental dari objek basis
  (tiga file admission dikompilasi ulang dengan flag
  produk persis, lalu relink) karena build penuh di
  mesin berbagi tidak selesai dalam sesi; gate penuh
  (build bersih produk + ctest + ASan) belum jalan dan
  menjadi pekerjaan integrasi, bukan diklaim lolos di
  sini.
