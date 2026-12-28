# Integrasi44 robustness: dedup term dispatch derived — 28 Des 2026

Koreksi di atas basis `23892fa9` (integrasi44,
tree `aaa0652e`, PR #150 head `c5db5003`): suite
robustness full-suite gagal di kedua build CI
(Release dan ASan) pada kasus `deep nested Pair
copy Show Send check`, timeout 10 detik per kasus.
Semantik, sintaks, dan diagnostik tidak berubah;
timeout tidak dinaikkan.

## Akar

Invokasi implisit claim integrasi44 menamai
`w.show()` pada `@derive(Show) shape Pair[T]
{ a: T, b: T }` sebagai term dispatch, dan
`resolveClaimDispatches` mensintesis term field
implementasi derived: dua term field identik per
level nesting (receiver `Pair[T]` bersarang satu
level lebih dangkal, input summary sama-sama
kosong). Term sintesis itu dimasukkan langsung
ke daftar dispatch, melewati dedup yang sudah
dilakukan union summary (`addDispatch`), jadi
resolusi mengembang 2^depth term — padahal term
berbeda hanya satu per level, dan me-resolve term
yang sama lalu meng-union hasilnya idempoten.
Copy dan Send pada kasus yang sama bukan
penyebab: terisolasi, hanya `show()` yang
meledak (Wrap satu field depth 32 tetap 0,01
detik CPU; Triple tiga field 3^depth).

Angka lokal (clang 18.1.3, Release, CPU check
kasus Pair persis): basis depth 16 = 0,45 detik,
depth 20 = 2,92 detik, depth 24 dan 32 melewati
cap probe 15 detik. Sesudah koreksi depth 32 =
0,04 detik CPU.

## Perbaikan

- `resolveClaimDispatches`
  (`ownership_claims.cpp`): substitusi binding
  tipe dulu, lalu buang term dispatch duplikat
  sebelum diproses, urutan kemunculan pertama
  dipertahankan. Dedup sesudah substitusi juga
  menangkap term yang baru identik sesudah
  binding generik diterapkan.
- `FnClaimSummary::DispatchTerm::operator==`
  (`types.h`, `claim_summary.cpp`): kesetaraan
  struktural yang sama dengan dedup dispatch
  summary (`compareDispatch`), diekspos untuk
  pemakai di luar algebra summary.
- Empat kasus robustness baru mengunci jalur
  yang sama: Triple Show depth 24, Pair f-string
  Show depth 32, Pair generic-bound Show
  depth 32, dan Pair derived Hash depth 32
  (suite 48 → 52 kasus).

Deteksi claim tidak melemah: probe derived Show
atas `Pair` bersarang dengan leaf `Bag` yang
Show-nya mengklaim static Pool tetap CAT0202 di
samping handle hidup (depth 2/4/6/8) dan tetap
lolos tanpa handle; fixture integrasi44
`revise_bad_static_claim_*` tetap tertolak di
suite frontend.

## Gate lokal (mirror CI)

Kedua build clang 18.1.3 (`/usr/bin/clang++`),
Release, LLVM SDK 23.1.3; build ASan/UBSan/LSan
dengan flag dan env persis job CI
`linux-sanitizers`.

- Robustness product: 52/52 lolos.
- Frontend product dan ASan: 1767 kasus
  terhitung lolos di kedua build.
- Property fuzz product: 922/922 lolos
  (seed 20261223, scale 1).
- Syntax inventory guard + audit inventory:
  lolos.
- Robustness ASan: 52/52 lolos pada run penuh
  kedua. Run pertama berhenti di `deep
  must-enter scan checks` (scan bersarang 200,
  kasus sejak integrasi34) yang timeout wall
  10 detik di VM yang sedang jenuh lane paralel
  — CPU kasus itu 6,9–7,2 detik di ASan (basis
  dan koreksi sama, product 1,0 detik), jadi
  marginnya tipis di VM ini dan bukan regresi
  slice ini.
