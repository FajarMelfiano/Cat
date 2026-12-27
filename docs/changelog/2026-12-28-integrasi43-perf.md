# Integrasi43 perf: carrier-per-level — 28 Des 2026

Slice perf di atas basis `771e1f78` (tree `aaa881d7`,
integrasi42). Residual integrasi42 adalah rasio
penggandaan 2,57–3,36× dengan lantai copy map
baseline ownership per level dan scan release semua
binding per statement. Profil sampling leaf basis
depth200 (SIGPROF, RIP saja) menunjukkan akar lain
yang lebih spesifik di claim env ownership: fork
branch/loop/scan menyalin `ClaimEnv.aliases` yang
masih `std::map` biasa (semua entri alias O(depth)
beserta node set-nya, ±4,5% leaf carrier-live),
dan merge fork kembali ke parent menulis ulang
setiap entri dirty satu per satu — entri body-local
yang lahir di level terdalam naik melalui merge
setiap level di atasnya, dan tiap hop menyalin
dalam nilainya (Summary utuh), mengalokasi nilai
bersama baru, dan mem-path-copy trie HAMT
(values/views release+setRec ±11% leaf
carrier-live, ±20% leaf scan polos). Semantik,
sintaks, dan diagnostik tidak berubah; tidak ada
keputusan desain baru dan tidak ada label G2 baru.

## Akar dan perbaikan

Claim env (`ownership_claims.cpp` saja):

- `aliases` menjadi `PersistentEnvMap` yang sama
  dengan values/views: alias hanya tumbuh dengan
  union (record dan merge menyisipkan place, tidak
  ada yang menghapus atau mengganti entri), jadi
  fork berbagi trie dan merge hanya menyentuh slot
  yang berubah. Entri tidak pernah dibuat kosong,
  jadi pembaca yang membedakan entri hilang dari
  entri kosong tetap melihat hal yang sama; record
  tetap meng-union ke entri yang sudah ada persis
  seperti insert ke map lama.
- Merge fork (`mergeEnvInto`) menjadi union trie
  (`PersistentEnvMap::unionFrom` di atas
  `PersistentStateMap::unionWith`): subtree yang
  pointer-nya identik di-prune (semua yang tidak
  diubah fork), subtree khusus-fork diadopsi apa
  adanya, dan rumus merge lama hanya berjalan di
  slot yang kedua sisinya memegang entri berbeda —
  values meng-union summary atau mempertahankan
  klaim terbukti di bawah flag unknown bila satu
  sisi unknown, views menjadi unknown bila satu
  sisi unknown selain itu union set, aliases union
  set. Slot yang hanya dipegang fork diadopsi,
  slot yang hanya dipegang parent dipertahankan,
  slot yang tidak diubah fork sama nilainya dan
  mempertahankan entri parent. Slot yang berubah
  (diff trie) masuk dirty set agar merge env ini
  ke atasnya tetap tahu apa yang berubah; daftar
  changed hanya dimaterialisasi untuk tes
  two-pass loop, dan slot yang merge-nya tidak
  mengubah parent tidak bisa membalik tes itu
  karena parent tidak dimutasi selama fork hidup
  (setiap fork dibuat dari parent, diisi satu
  walk blok rekursif, lalu langsung di-merge
  kembali — diaudit di semua situs fork/merge).
- Satu kasus yang akan diratakan guard kesamaan
  union dipertahankan eksak: slot values yang
  disentuh fork dan ditinggalkan unknown
  (`nullopt`) di atas entri parent yang juga
  unknown dulu ditulis ulang merge per-slot menjadi
  summary kosong berflag unknown, yang dibaca
  downstream berbeda dari entri unknown polos.
  Slot itu dikumpulkan sebelum union dan ditulis
  ulang sesudahnya; slot yang tidak dipegang
  parent sama sekali tetap mengadopsi entri
  unknown seperti sebelumnya.

## Angka

CPU median anak proses, Release, `claw check`,
11 run per titik, basis/slice interleaved bergantian
urutan dalam sesi yang sama (detik CPU). Toolchain
SDK LLVM 23.1.3. Bentuk: scan-rebind (satu carrier
di-rebind per level scan atas Array, dibaca sesudah
tiap scan), loop-carrier (carrier Span per level
loop, semua dibaca di terdalam), carrier-live
(carrier Span per level scan, semua dibaca di
terdalam), scan polos (scan bersarang tanpa
carrier, semua item dibaca di terdalam). Mesin
dipakai lane lain bersamaan, jadi hanya
perbandingan interleaved dalam sesi ini yang sah;
angka absolut antar sesi bergeser.

| bentuk | basis 50/100/200 | slice 50/100/200 | rasio 100→200 basis→slice |
| --- | --- | --- | --- |
| scan-rebind | 0,026 / 0,041 / 0,101 | 0,025 / 0,046 / 0,099 | 2,46× → 2,15× |
| loop-carrier | 0,031 / 0,074 / 0,237 | 0,028 / 0,067 / 0,211 | 3,20× → 3,15× |
| carrier-live | 0,040 / 0,098 / 0,317 | 0,038 / 0,091 / 0,293 | 3,23× → 3,22× |
| scan polos | 0,018 / 0,036 / 0,105 | 0,019 / 0,038 / 0,100 | 2,92× → 2,63× |

Depth200 membaik di keempat bentuk (scan-rebind
−2%, loop-carrier −11%, carrier-live −8%, scan
polos −5%); depth50/100 dalam derau sesi kecuali
loop/carrier yang membaik 5–10%. Sesi interleaved
kedua khusus depth200 (25 run, rasio berpasangan
median) searah: loop-carrier −17% rasio
berpasangan (median 0,244 → 0,219), carrier-live
−7% (0,338 → 0,307), scan-rebind +2% dan scan
polos +2% dalam derau. Jujur residual: rasio
penggandaan slice masih 2,15–3,22×, belum linear
dan tidak diklaim linear. Lantai tersisa persis
yang dicatat integrasi42 — satu copy map baseline
ownership per level atas O(depth) binding beserta
fused pass-nya, scan release yang mengiterasi
semua binding per statement — ditambah lalu lintas
node HAMT claim env yang tersisa (union/diff/release
node per merge) dan gate MIR (borrow check +
provenance HAMT ±20% leaf carrier-live slice),
tanpa satu fungsi dominan berikutnya yang murah.

## Exactness dan gate

24 probe legal/berbahaya identik basis pada rc,
stdout, dan stderr penuh (`DIFF []`): scan/loop/
carrier-live legal, mutasi owner saat carrier hidup
di scan/loop/deep `CAT0202`, mutasi sesudah last
use dan sesudah rebind-kill legal, mutasi sebelum
last use `CAT0202`, alias hidup `CAT0202` dan alias
sesudah last use legal, branch merge legal dan satu
sisi `CAT0202`, move owner saat carrier hidup
`CAT0201`, skip sebelum rebind `CAT0202`, rebind
bersarang legal, rebind `None` lalu mutasi legal,
join `Some`/`None` lalu mutasi `CAT0202`, ekstraksi
claimer lewat Span dan Span parameter `CAT0202`,
ekstraksi claimer legal, dan alias claimer yang
direcord di dalam scan/loop/branch bersarang lalu
diekstraksi dua kali sesudah merge `CAT0202`.
Gate: build produk Release 0 warning compiler
(SDK LLVM 23.1.3); build no-LLVM Release 0 warning;
build produk dengan clang 18.1.3 (`/usr/bin/clang++`,
dipulihkan sesudah VM reset menghapusnya) 0
warning; frontend 1728 counted cases; ctest
`mir-analysis`, `syntax-form-inventory`,
`frontend-inventory-audit`, `diagnostic-quality`,
dan `property-fuzz-gate` lolos (5/5). Tidak ada
entri/status sintaks baru.
