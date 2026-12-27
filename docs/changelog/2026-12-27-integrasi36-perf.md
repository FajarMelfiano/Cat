# Integrasi36 perf: carrier-per-level — 27 Des 2026

Slice perf di atas basis lokal integrasi35 `4870b063`.
Residual integrasi35 adalah copy state per level di
ownership dan state per block×binding di gate MIR pada
scan/loop bersarang dengan satu carrier per level.
Semantik dan sintaks tidak berubah; tidak ada keputusan
desain baru, dan `Set[fn]` tidak diputuskan di slice ini.

Depth 400 bukan kasus legal: depth guard sumber menolak
nesting di atas 256 dengan `CAT0002`, terukur ±0,01 dtk
CPU di basis dan slice. Angka legal memakai depth
50/100/200/240.

## Akar dan perbaikan

Ownership:

- Daftar `activeBorrows` owner adalah persistent treap
  berdasarkan urutan akuisisi: snapshot/join berbagi
  struktur, push/erase path-copy O(log n) node, dan
  urutan iterasi sama persis dengan vektor lama. Copy
  daftar O(depth) token per level hilang.
- `lexicalBorrow` dan tipe ter-resolve per binding
  menjadi shared value dengan copy-on-write hanya saat
  dimutasi, jadi copy `TrackedVar` tidak lagi menyalin
  token dan vektor parameter tipe.
- `mergeTrackedState` melewati join identitas (binding
  yang tidak disentuh body, kasus dominan per level)
  dengan aturan reset lexical yang sama; daftar guard
  lexical untuk `guardsCovered` dibangun lazy hanya
  untuk guard pertama yang tidak ter-cover daftar
  baseline, dan kategori Fn di-join di pohon parameter
  sintaktis tanpa ekspansi nominal.
- `checkRepeatedBody` tidak lagi mematerialisasi
  entry-state untuk menjawab apakah iterasi berikutnya
  berbeda: storage/static/lexical/kategori Fn/coverage
  guard dibaca langsung dari back edge dengan aturan
  join yang sama, dan entry-state hanya dibangun bila
  second pass benar-benar jalan.
- Scan release last-use tidak lagi lookup hash per
  carrier per statement: fakta walker per nama dan
  hasil bukti flow ter-cache di `TrackedVar` (bukti
  tetap hanya dipakai pada konteks terstruktur persis,
  jendela validitas yang sama, dan generasi walker yang
  sama), dan walk nominal `typeContainsFnDeep`
  ter-cache pada tipe shared.

Gate MIR:

- Provenance borrow-check adalah persistent hash-array
  mapped trie per slot: update path-copy O(log slot)
  node, union/subset/equality memangkas subtree yang
  pointer-equal, dan join yang tidak mengubah apa pun
  terdeteksi dari identitas root. Transfer block yang
  entry-state-nya identik dengan transfer sebelumnya
  memakai ulang hasil sebelumnya.
- State drop/move adalah bit-plane padat
  (`DenseBitState`): join adalah OR word-parallel per
  plane, copy transfer/edge adalah memcpy kecil, dan
  16 word pertama inline sehingga state pada depth
  yang diizinkan guard tidak mengalokasi heap. Isi
  state per key sama persis dengan byte-per-key lama.

Pendekatan yang diukur lalu ditolak dan tidak masuk:
persistent map untuk state byte drop/move (union
mengunjungi terlalu banyak node/alokasi), delta
transfer/join borrow MIR per pop (alokasi per pop lebih
mahal dari subset yang dihemat), dan worklist MIR
descending RPO (pop naik besar).

## Angka

CPU median anak proses, Release, 3 run per titik, dua
putaran basis/slice berurutan dalam sesi yang sama;
tabel adalah rata-rata dua putaran (detik CPU).
Toolchain: SDK LLVM 23.1.3,
`~/workspace/tools/LLVM-23.1.3-Linux-X64/bin/clang++`.

| bentuk | basis 50/100/200/240 | slice 50/100/200/240 | rasio 100→200 basis→slice |
| --- | --- | --- | --- |
| scan-rebind | 0,053 / 0,168 / 0,719 / 1,039 | 0,043 / 0,120 / 0,446 / 0,659 | 4,28× → 3,70× |
| loop-carrier | 0,047 / 0,208 / 0,653 / 0,918 | 0,041 / 0,176 / 0,518 / 0,726 | 3,14× → 2,94× |
| carrier-live | 0,046 / 0,148 / 0,663 / 0,948 | 0,033 / 0,090 / 0,339 / 0,487 | 4,48× → 3,76× |
| scan polos | 0,017 / 0,043 / 0,174 / 0,226 | 0,016 / 0,036 / 0,126 / 0,183 | 4,05× → 3,55× |

Depth 200 membaik 1,26–1,96× tergantung bentuk.
Jujur residual: rasio penggandaan 100→200 masih
±2,9–3,8×, jadi belum mendekati linear dan tidak
diklaim linear. Lantai yang tersisa terukur: copy map
baseline/after ownership per level atas O(depth)
binding, scan release O(carrier) per statement, dan
pop worklist borrow MIR O(depth²) karena state header
tumbuh bertahap oleh slot carrier dalam dan tiap
pertumbuhan merambat ke block dalam/luar.

## Exactness dan gate

Pasangan legal/berbahaya identik basis pada rc + kode
diagnostik: mutasi owner saat carrier hidup di
scan/nested/deep `CAT0202`, closure disimpan ke
kontainer di loop `CAT0114` seperti basis, loop/scan
rebind legal, mutasi sesudah last use legal. Gate:
build produk Release penuh 0 warning; frontend 1608
counted cases; robustness 48 cases; mir-check lolos;
ctest `mir-analysis`, `syntax-form-inventory`,
`frontend-inventory-audit`, `diagnostic-quality`, dan
`property-fuzz-gate` lolos. Tidak ada entri/status
sintaks baru dan tidak ada label G2 baru. Indeks
`docs/changelog/README.md` tidak diedit tangan
(digenerate ulang oleh proses integrasi).
