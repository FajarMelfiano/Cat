# Integrasi42 perf: carrier-per-level — 27 Des 2026

Slice perf di atas basis `1003401d` (tree `8caa2552`,
integrasi41). Residual integrasi41 adalah jumlah pop
worklist MIR, satu copy map baseline ownership per
level, dan scan release atas semua binding per
statement, dengan rasio penggandaan 2,84–3,60×.
Counter di basis depth200 menunjukkan pop forward
provenance MIR 80.601 kali untuk 601 blok pada
carrier-live/loop-carrier, sedangkan scan-rebind dan
scan polos sudah 801 pop. Akar pop itu bukan
worklist-nya, melainkan gen slot-liveness MIR:
define carrier dari temp (`%t = data.span()` lalu
`val v = %t`) dihitung membaca slot targetnya
sendiri, karena snapshot temp tidak terbukti
resolved oleh tes lama yang hanya melihat event
init dalam instruksi yang sama. Slot carrier
body-local itu jadi live-in di setiap header luar,
merambat keluar satu header per sweep worklist, dan
tiap pop membayar delta join/prune/transfer serta
set/release node HAMT untuk slot yang tidak dibaca
blok luar mana pun. Semantik, sintaks, dan
diagnostik tidak berubah; tidak ada keputusan desain
baru dan tidak ada label G2 baru.

## Akar dan perbaikan

Gate MIR, slot-liveness forward provenance:

- Tracking resolved-written per blok: slot yang
  tulisan terakhirnya di blok itu adalah
  creation/define yang snapshot-nya tidak mungkin
  bentuk unresolved kosong/anonim yang di-union
  `applySnapshot` ke nilai sebelumnya. Klasifikasi
  snapshot mencerminkan `resolveSource`: root
  environment/place/static tidak pernah unresolved,
  owner place menambahkan root bernama-nya sendiri
  di samping root sumber, dan slot sumber yang
  resolved di instruksi lebih awal dalam blok yang
  sama menyumbang root bernama-nya. Tracking
  menyimpan indeks instruksi karena define membaca
  temp nilainya dari state pra-instruksi; temp yang
  resolved instruksi yang sama tidak membuktikan
  snapshot define.
- Define dari temp resolved (`val v = %t` sesudah
  `%t = data.span()`), define static, define dari
  init borrow yang snapshot-nya resolved ketat, dan
  define literal polos non-borrow (jalur erase)
  tidak lagi gen slot target: snapshot resolved
  menggantikan root sebelumnya, bukan meng-union-nya,
  jadi nilai target sebelumnya tidak dibaca transfer
  maupun conflict scan. Bentuk yang mungkin unknown
  tetap gen persis seperti sebelumnya: rebind dari
  call/branch result tak terbukti, self-copy, dan
  creation union-into tetap membaca target, dan
  penandaan resolved-written hanya memakai bentuk
  ketat, tidak pernah tes `creationResolved` longgar
  sendirian, agar bukti tidak merambat ke define
  berikutnya dari asumsi yang lebih lemah.
- Creation yang snapshot-nya resolved ketat juga
  tidak gen targetnya walau `createsName` kosong
  (payload pick/try), dengan syarat union-into yang
  sama seperti sebelumnya.

Hasil counter depth200: pop forward provenance
carrier-live/loop-carrier 80.601 → 801 untuk 601
blok yang sama; scan-rebind/scan polos tetap 801.
Profil sampling basis carrier-live/loop-carrier
didominasi release/set/diff node HAMT gate MIR;
sesudah slice sebarannya datar (hash table,
PersistentStateMap sisa, flow proof, baseline/release
ownership, lowering/sema, masing-masing di bawah
±15% sampel claw).

Catatan toolchain: file yang berubah tidak memakai
sized delete. Compile TU yang berubah dengan
clang 18.1.3 (`/usr/bin/clang++`) gagal hanya di
sized delete basis `persistent_state_map.h` dari
integrasi41 (koreksi unsized delete di lane i41,
union integrasi42 di atas head terkoreksi); dengan
`-fsized-deallocation` TU yang berubah lolos
clang 18.1.3 tanpa warning.

## Angka

CPU median anak proses, Release, 11 run per titik,
basis/slice interleaved bergantian urutan dalam sesi
yang sama (detik CPU). Toolchain SDK LLVM 23.1.3.
Bentuk: scan-rebind (satu carrier di-rebind per
level scan, dibaca sesudah tiap scan), loop-carrier
(carrier per level loop, semua dibaca di terdalam),
carrier-live (carrier per level scan, semua dibaca
di terdalam), scan polos (scan bersarang tanpa
carrier, item dibaca di terdalam). Mesin dipakai
lane lain bersamaan, jadi hanya perbandingan
interleaved dalam sesi ini yang sah; angka absolut
antar sesi bergeser.

| bentuk | basis 50/100/200 | slice 50/100/200 | rasio 100→200 basis→slice |
| --- | --- | --- | --- |
| scan-rebind | 0,028 / 0,063 / 0,207 | 0,028 / 0,062 / 0,205 | 3,29× → 3,31× |
| loop-carrier | 0,047 / 0,137 / 0,600 | 0,039 / 0,106 / 0,356 | 4,38× → 3,36× |
| carrier-live | 0,050 / 0,160 / 0,531 | 0,040 / 0,104 / 0,342 | 3,32× → 3,29× |
| scan polos | 0,019 / 0,035 / 0,091 | 0,020 / 0,035 / 0,090 | 2,60× → 2,57× |

Depth200 loop-carrier membaik 41% dan carrier-live
36%; depth50 membaik 17–20% di kedua bentuk itu.
Scan-rebind dan scan polos tidak berubah (±1%),
konsisten dengan counter pop-nya yang sudah 801 di
basis. Jujur residual: rasio penggandaan slice
masih 2,57–3,36×, belum linear dan tidak diklaim
linear. Lantai tersisa persis yang dicatat
integrasi41 selain pop: satu copy map baseline
ownership per level atas O(depth) binding beserta
fused pass-nya, scan release yang mengiterasi semua
binding per statement, dan kerja per level yang
tersebar di borrow liveness/flow proof/claim env/
lowering tanpa satu fungsi dominan berikutnya yang
murah di profil slice.

## Exactness dan gate

18 probe legal/berbahaya identik basis pada rc,
stdout, dan stderr penuh (`DIFF []`): scan/loop/
carrier-live legal, mutasi owner saat carrier hidup
di scan/loop/deep `CAT0202`, mutasi sesudah last
use dan sesudah rebind-kill legal, mutasi sebelum
last use `CAT0202`, alias hidup `CAT0202` dan alias
sesudah last use legal, branch merge legal dan satu
sisi `CAT0202`, move owner saat carrier hidup
`CAT0201`, skip sebelum rebind `CAT0202`, rebind
bersarang legal, rebind `None` lalu mutasi legal,
join `Some`/`None` lalu mutasi `CAT0202`. Gate:
build produk Release 0 warning compiler; build
no-LLVM Release 0 warning; frontend 1708 counted
cases; ctest `mir-analysis`,
`syntax-form-inventory`, `frontend-inventory-audit`,
`diagnostic-quality`, dan `property-fuzz-gate`
lolos (5/5). Tidak ada entri/status sintaks baru.
