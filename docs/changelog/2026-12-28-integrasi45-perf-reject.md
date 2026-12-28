# Integrasi45 lane perf/false-reject — 28 Des 2026

Basis: integrasi44 union `23892fa9` (tree `aaa0652e`). Lane ini
menutup satu residual false-reject i44 secara exact, menemukan
dan memperbaiki bug harmless dua elemen di sebelahnya, dan
memangkas kerja berulang di `applyClaimSummary`. Perf depth
**belum linear** dan tidak diklaim linear.

## False-reject exact: assign sibling kedua

`bag.f = m; bag.g = n` (field disjoint, elemen lama harmless)
ditolak basis dengan `CAT0202` pada assign kedua; sekarang
exact. Akar: guard lama pada `bag` sudah exempt per borrow-id
oleh `markAssignSiblingTransfer`, tetapi adopsi store kedua
menduplikasi guard menjadi clone `storedElementGuard` baru
yang belum ada saat mark, jadi clone itu tidak masuk
`siblingStoreGuardExemptions` dan `checkPathMutation`
menolaknya. Clone tersebut menjaga elemen yang baru saja
ditaruh store ini sendiri; store ini tidak bisa men-stale
elemen itu, dan elemen lama di tempat disjoint terbukti
harmless. Perbaikan: catat borrow-id stored guard yang sudah
ada saat harmless place dibuktikan
(`harmlessAssignPreexistingGuards`, dihapus dan dibuktikan
ulang tiap pass loop), dan exempt hanya clone yang lahir
dari store ini.

Di sebelahnya ditemukan bug lama: literal dua elemen
(`vec[move || || false, move || || false]`) membuat bahkan
assign pertama `makers[0] = m` ditolak, karena
`knownHarmlessPlacesOf` menilai elemen dari pertumbuhan set
bersama — elemen harmless kedua menambahkan place `[]` yang
sama, tidak ada pertumbuhan, disalahartikan unknown dan
seluruh place `[]` di-poison. Sekarang tiap elemen dinilai ke
set sendiri; elemen unknown hanya mem-poison place
every-element `[]`, dan place indeks literal (`[0]`, `[1]`)
bertahan, jadi assign sibling kedua ke `makers[1]` / `v[1]`
(Span writable) juga exact, sedangkan assign ulang indeks
yang sama dan assign indeks tak dikenal tetap `CAT0202`.

Fixture: `revise_i45_false_reject_native.cat` (field disjoint,
elemen Vec dua elemen, elemen Span dua elemen; output
`true/true/true/true/0` tiga kali, debug dan release),
`revise_bad_i45_assign_same_place.cat` dan
`revise_bad_i45_assign_loop.cat` tetap `CAT0202` (bentuk loop
juga `CAT0201` possibly-moved pada pass berikutnya — iterasi
pertama kini exact, penolakannya tetap).

Residual false-reject yang **tetap** ditolak, dicatat jujur:
self-store lewat helper generik
(`stash_generic(make(ref self.xs), ref mut self.fs)`,
`CAT0202` saat pembuatan `ref mut self`; bentuk polos exact,
signature generik terbukti sama-sama `storeEffectsProven`
dengan satu store effect — akar pastinya belum terbukti,
tidak ditebak), dan assign sibling lewat slot Arena
`try_get_mut` / Map `get_mut` / elemen hasil `push`, yang
guard-nya masih retarget ke binding payload yang mati di
akhir pick dan harmless dari growth store belum terlacak.

## Perf: `applyClaimSummary` tanpa materialisasi ulang

Profil fuzz closure-bound lambat didominasi alokasi,
`compareDep`, copy `ClaimDep`, dan node tree summary.
Perubahan exact-preserving, tanpa mengubah representasi
summary dan tanpa menghapus materialisasi wildcard 256
depth (lantai yang dicatat i44 tetap ada):

- Map dependency wildcard per path dibangun sekali, bukan
  dibangun ulang untuk tiap depth 1..256.
- Cache invocation args menyimpan bentuk shared; depth
  berikutnya memakai pointer ke vector cache, bukan
  menyalin vector dan membuat shared list baru tiap depth.
- Target result per path di-cache (`unordered_map` ke node
  `std::map` yang stabil), menghindari walk ordered map dan
  perbandingan string berulang di 256 depth.
- `actual.paramDeps` tidak lagi membangun union
  `std::set<ClaimDep>` perantara; kedua set langsung masuk
  result set, isi akhir sama.
- Komposisi call deps di-cache dengan kunci
  `(input, inputPath, delta, wildcard, effectiveShifted,
  args)`; hanya `actual.callDeps[inputPath]` yang bisa
  compose, jadi shifted depth hanya penting bila map itu
  punya entry shifted.
- `knownHarmlessPlaces` menjadi shared copy-on-write
  (`SharedHarmlessPlaces`): snapshot baseline menyalin semua
  binding per level nesting dan set place ikut deep-copy;
  sekarang copy berbagi set dan satu-satunya situs mutasi
  (assign menghapus place yang overlap) detach dulu.
  Nullopt (unknown) tetap beda dari set kosong yang known.

## Angka (interleaved, median 21 run, CPU detik, mesin berbagi)

Basis vs slice, paired median slice/basis:

| program | basis | slice | paired |
|---|---:|---:|---:|
| fuzz-cb-reject-1 | 0,051 | 0,048 | 0,971 |
| fuzz-cb-reject-3 | 0,049 | 0,048 | 0,981 |
| fuzz-cb-valid-2 | 0,049 | 0,050 | 0,997 |
| scan-rebind-100 | 0,059 | 0,058 | 0,996 |
| scan-rebind-200 | 0,151 | 0,153 | 1,021 |
| loop-carrier-100 | 0,056 | 0,056 | 1,003 |
| loop-carrier-200 | 0,151 | 0,152 | 0,985 |
| carrier-live-100 | 0,082 | 0,081 | 1,014 |
| carrier-live-200 | 0,242 | 0,245 | 1,000 |
| scan-plain-100 | 0,038 | 0,038 | 1,032 |
| scan-plain-200 | 0,089 | 0,102 | 1,076 |

Run konfirmasi depth200 sesudah COW harmless (21 run):
scan-plain-200 paired 1,012, scan-rebind-200 0,987,
loop-carrier-200 1,014, carrier-live-200 1,024,
fuzz-cb-reject-1 0,966. Bacaan jujur: fuzz closure-bound
reject membaik sekitar 2–3%, depth datar dalam noise
±2%. Rasio penggandaan slice depth100→200 masih
2,6–3,0× — **belum linear**; lantai tersisa materialisasi
wildcard 256 depth untuk summary dan copy baseline/scan
release/alloc untuk carrier. Menghapus lantai itu berarti
mengubah representasi summary / snapshot, pekerjaan
terpisah berisiko yang tidak dilakukan lane ini.

## Exactness dan gate

- Probe pasangan basis vs slice, 134 berkas (fixture i44
  native + implicit-dispatch legal, bad i44, bad
  static-claim, bad i45, fuzz closure-bound valid/reject
  family 0..5, depth100/200 empat bentuk, residual generik
  dan Arena): 131 identik rc/stdout/stderr persis; 3 beda
  hanya bentuk bad yang assign pertamanya kini exact dan
  tetap ditolak `CAT0202` (loop juga `CAT0201`).
- Frontend suite penuh: 1770 counted cases, rc 0 (basis
  1767 + 3 registrasi i45).
- ctest relevan: `mir-analysis`, `driver-fs`,
  `syntax-form-inventory`, `frontend-inventory-audit`,
  `diagnostic-quality` — 5/5 lolos.
- Fixture native i45 debug dan `--release`: stdout persis
  `true/true/true/true/0` tiga kali, rc 0; basis menolaknya
  `CAT0202`.
- Build produk Release SDK LLVM/clang 23.1.3: rc 0,
  0 warning. Build clang 18.1.3 (`/usr/bin/clang`, LLVM SDK
  23.1.3, direktori terpisah): rc 0, 0 warning, fixture
  i45 check lolos, bad same-place tetap rc 1.
- Tidak ada sintaks/status baru; lampiran sintaks tidak
  berubah. Indeks changelog tidak diedit manual (digenerate
  ulang saat union).
