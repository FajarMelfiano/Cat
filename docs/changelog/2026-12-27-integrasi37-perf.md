# Integrasi37 perf: carrier-per-level — 27 Des 2026

Slice perf di atas basis integrasi36 `b0dbd425`.
Residual integrasi36 adalah lantai copy map ownership
per level, scan release O(carrier) per statement, dan
pop worklist borrow MIR pada scan/loop bersarang dengan
satu carrier per level. Semantik, sintaks, dan
diagnostik tidak berubah; tidak ada keputusan desain
baru dan tidak ada label G2 baru.

## Akar dan perbaikan

Ownership:

- Node treap `BorrowTokenList` menyimpan token sebagai
  `shared_ptr<const BorrowToken>`: path-copy
  insert/erase/rotate tidak lagi menyalin string token.
  Iterasi mentah (`forEachToken`/`anyToken`) menghindari
  stack `shared_ptr` iterator, dan
  `tokensNotSharedWith` hanya mengembalikan kandidat
  token yang subtree treap-nya tidak shared dengan list
  lain. `mergeTrackedState` dan `guardsCovered` hanya
  menguji kandidat diff itu, dengan indeks hash hanya
  bila hasil kali ukuran melewati ambang.
- `backendBindingKey` dan `bindingIdentity` menjadi
  string shared (`SharedBindingString`), jadi copy
  snapshot `TrackedVar` per level tidak lagi mengalokasi
  heap per binding.
- `releaseDeadLexicalBorrows` ditulis ulang tiga fase:
  putuskan carrier yang dead dulu (textual, proof cache,
  atau proof baru), bangun indeks token hanya atas
  kandidat yang bisa release dalam satu scan binding,
  lalu erase semua token dead dalam satu pass.
  Tabel kandidat/id memakai open addressing satu
  alokasi, bukan `unordered_map` per statement.
  Proof `true` yang ter-cache juga menjawab statement
  di konteks turunan dalam jendela validitasnya (sampai
  kill binding yang sama atau exit berikutnya): setiap
  path dari statement yang lebih dalam, didahului path
  yang mencapainya, adalah path dari statement yang
  dibuktikan, dan jendela itu menjamin prefix tidak
  memuat kill yang membuat borrow-nya berbeda. Proof
  `false` tidak transfer. Token yang dipegang beberapa
  binding (mis. binding `try` yang mewarisi token
  carrier) memveto semua pemegangnya, bukan hanya yang
  pertama terindeks.
- `ClaimEnv` (summary claim dan view per nama) pindah
  dari `unordered_map` copy-on-write ke persistent
  hash-array mapped trie yang sama dengan gate MIR,
  dikunci slot nama ter-intern: fork branch/loop adalah
  satu root pointer, write path-copy O(log entri) node,
  dan write mencatat slot dirty sehingga merge kembali
  ke parent dan union-back closure hanya menyentuh key
  yang benar-benar berubah. Merge dirty eksak karena
  parent hanya tumbuh lewat union atau poison
  `nullopt` selama fork hidup.

Gate MIR:

- Union/subset `PersistentStateMap` hanya berjalan di
  chunk bit yang terisi, bukan 32 slot per node.
- `joinPredecessors` mengumpulkan kandidat di array
  stack kecil, mengembalikan satu kandidat langsung,
  dan subset test berhenti begitu perubahan ditemukan.
- `transferInst` memakai ulang scratch vector
  actions/created/touched dan daftar created linear,
  bukan `unordered_set` per instruksi.

## Angka

CPU median anak proses, Release, 7 run per titik,
basis/slice interleaved dalam sesi yang sama, direktori
temp segar per titik (detik CPU). Toolchain SDK LLVM
23.1.3.

| bentuk | basis 50/100/200/240 | slice 50/100/200/240 | rasio 100→200 basis→slice |
| --- | --- | --- | --- |
| scan-rebind | 0,045 / 0,120 / 0,462 / 0,633 | 0,046 / 0,117 / 0,396 / 0,568 | 3,84× → 3,38× |
| loop-carrier | 0,041 / 0,209 / 0,567 / 0,782 | 0,039 / 0,199 / 0,438 / 0,562 | 2,72× → 2,20× |
| carrier-live | 0,033 / 0,094 / 0,340 / 0,487 | 0,031 / 0,081 / 0,308 / 0,404 | 3,62× → 3,81× |
| scan polos | 0,016 / 0,037 / 0,126 / 0,184 | 0,016 / 0,033 / 0,107 / 0,156 | 3,40× → 3,27× |

Depth 200 membaik 1,10–1,29× tergantung bentuk;
carrier-live paling kecil dan rasio 100→200-nya tidak
membaik dalam run ini karena titik depth 100 ikut
turun. Jujur residual: rasio penggandaan masih
2,20–3,81×, belum linear dan tidak diklaim linear.
Lantai tersisa: copy map baseline/after ownership per
level atas O(depth) binding (referensi `TrackedVar`
dipegang melintasi mutasi, jadi COW map dinilai terlalu
berisiko tanpa audit referensi menyeluruh), scan
release yang masih mengiterasi semua binding per
statement untuk memutuskan kandidat, dan pop worklist
borrow MIR yang masih O(depth²) karena state header
tumbuh bertahap oleh slot carrier dalam.

## Exactness dan gate

15 probe pasangan legal/berbahaya identik basis pada
rc + kode diagnostik (`DIFF []`): mutasi owner saat
carrier hidup di scan/nested/loop/deep `CAT0202`,
closure disimpan lalu mutasi `CAT0202`, rebind
loop/scan legal, mutasi sesudah last use dan sesudah
rebind-kill legal. Frontend gate menangkap satu
regresi selama slice ini — token warisan `try` yang
dipegang beberapa binding sempat ter-release lewat
pemegang yang tidak terindeks pertama — dan perbaikan
veto semua pemegang di atas menutupnya; kasus itu
tetap `CAT0202` seperti basis. Gate: build produk
Release 0 warning di file yang diubah; frontend 1632
counted cases; robustness 48 cases; ctest
`mir-analysis`, `syntax-form-inventory`,
`frontend-inventory-audit`, `diagnostic-quality`, dan
`property-fuzz-gate` lolos. Tidak ada entri/status
sintaks baru. Indeks `docs/changelog/README.md` tidak
diedit tangan (digenerate ulang oleh proses
integrasi).
