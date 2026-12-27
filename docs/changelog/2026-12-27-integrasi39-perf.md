# Integrasi39 perf: carrier-per-level — 27 Des 2026

Slice perf di atas basis `1af9e2aa` (tree `ef752eb2`).
Residual integrasi38 adalah copy map baseline ownership
per level, scan release atas semua binding per
statement, dan subset/union HAMT + hash string yang
tersebar di gate MIR dan flow proof. Profil + counter
di basis depth200 menunjukkan akar yang lebih spesifik:
state provenance MIR di header tumbuh satu slot per
level (slot temp/item/carrier dalam yang sudah mati
naik back edge ke semua header luar), sehingga
worklist MIR membayar 41.200 pop untuk 601 blok,
tiap pop join/subset/transfer atas state O(depth);
flow proof mengevaluasi segment body tiap level untuk
tiap carrier; dan HAMT path-copy membayar dua alokasi
plus bump refcount atomik per node. Semantik, sintaks,
dan diagnostik tidak berubah; tidak ada keputusan
desain baru dan tidak ada label G2 baru.

## Akar dan perbaikan

Gate MIR:

- Liveness slot atas universe slot provenance: gen =
  read upward-exposed transfer + conflict scan per
  blok, kill = slot yang ditulis blok. State edge
  di-prune ke slot live-in successor sebelum masuk
  worklist, jadi slot yang tidak dibaca successor
  sebelum ditulis ulang tidak lagi naik back edge dan
  header state berhenti tumbuh per level. Satu-satunya
  read halus adalah union nilai-unknown
  `applySnapshot` dengan root lama target: write yang
  snapshot-nya mungkin unresolved membaca target-nya,
  kecuali snapshot terbukti resolved (nilai static,
  root environment/place, atau borrow owner polos
  tanpa provenance terlacak, yang snapshot-nya
  berakar di place itu dan tidak pernah unresolved)
  dan nama snapshot terbukti terisi. Prune set tetap
  per edge dan join/transfer monoton, jadi fixpoint
  slot hidup sama; slot borrow yang hidup dibaca use
  event yang membuatnya hidup.
- Worklist borrow-liveness memakai scratch bitset
  yang dipakai ulang antar pop, bukan tiga alokasi
  vektor per pop (pop carrier-live depth200 terhitung
  99.703 di basis).
- `PersistentStateMap` (HAMT) ditulis ulang dengan
  node refcount intrusif non-atomik dan children
  inline dalam alokasi node yang sama: dulu satu
  path-copy branch membayar alokasi node + alokasi
  vektor children + sampai 32 bump atomik `shared_ptr`.
  Asumsi satu worker thread sama seperti ClaimEnv.
  API dan semantik identik; diuji standalone lawan
  implementasi lama dan `std::map` (200 trial × 500
  operasi acak, union/subset/equals/snapshot,
  ASan/UBSan lolos).

Ownership:

- Flow proof tidak lagi mematerialisasi merged entries
  vector per query: event carrier sedikit tetapi exit
  O(depth) di loop nest, dan merge+alokasi itu dibayar
  per carrier per statement sebelum cache solve
  menjawab. Sekarang two-pointer merge atas dua stream
  yang sudah terurut sequence unik, kunci memo sama,
  skip range item child dengan binary search.
- Segment flow proof yang range-nya tidak memuat event
  carrier yang ditanya hanya bergantung pada stream
  exit dan konteks terstruktur, identik untuk semua
  carrier: segment itu sekarang berbagi satu cache
  antar carrier (kunci range sequence mentah), bukan
  dievaluasi sekali per carrier per level. Crossing
  dengan tiga bit may-live nol langsung true (crossing
  konteks hanya mentransformasi bit itu; konteks
  closure/tak tercatat tetap fail closed), dan kunci
  memo crossing memakai posisi mentah karena crossing
  konvergen tepat di end sequence konteks.
- Chain konteks terstruktur pada event/exit/statement
  record sekarang shared immutable (`shared_ptr` ke
  vektor), dibangun sekali per body: copy vektor chain
  O(depth) per record adalah term kuadratik sendiri di
  walker last-use.
- `checkRepeatedBody`: edge yang memegang binding
  baseline itu sendiri (storage/static/tuple sama,
  lexical/activeBorrows/type `sharesWith`) dilewati
  tes entry-differs tanpa guard-coverage + walk pohon
  Fn. Eksak: join field-field itu mempertahankan
  baseline, daftar guard sama dengan baseline, dan
  join kategori Fn ke dirinya tidak menaikkan rank.
- ClaimEnv: menulis nilai yang sudah dipegang entry
  adalah no-op (tidak path-copy trie, tidak menandai
  dirty; slot yang sudah dirty tetap dirty — parent
  hanya tumbuh via union/poison selama fork hidup,
  jadi entry tak berubah sudah terkandung di parent).
  `mergeEnvInto` dan tes baseline-changed sekarang
  slot-based penuh, tidak meng-hash nama lewat intern
  table per entry per merge.

## Angka

CPU median anak proses, Release, 11 run per titik,
basis/slice interleaved dalam sesi yang sama (detik
CPU). Toolchain SDK LLVM 23.1.3. Mesin dipakai lane
lain bersamaan, jadi hanya perbandingan interleaved
dalam sesi ini yang sah; angka absolut antar sesi
bergeser.

| bentuk | basis 100/200 | slice 100/200 | rasio 100→200 basis→slice |
| --- | --- | --- | --- |
| scan-rebind | 0,097 / 0,336 | 0,079 / 0,261 | 3,46× → 3,30× |
| loop-carrier | 0,174 / 0,362 | 0,081 / 0,230 | 2,08× → 2,84× |
| carrier-live | 0,074 / 0,246 | 0,063 / 0,194 | 3,32× → 3,08× |
| scan polos | 0,033 / 0,111 | 0,020 / 0,043 | 3,36× → 2,15× |

Depth 50 membaik 8–24% di semua bentuk; depth 200
membaik 1,27–2,58× (scan-rebind −22%, loop-carrier
−36%, carrier-live −21%, scan polos −61%). Depth 400
ditolak `CAT0002` (batas nesting 256) di basis dan
slice, ±0,01 detik CPU, rc=1. Jujur residual: rasio
penggandaan slice masih 2,15–3,30×, belum linear dan
tidak diklaim linear; rasio loop-carrier bahkan naik
karena titik depth100-nya turun lebih dulu (0,174 →
0,081). Lantai tersisa: satu copy map baseline
ownership per level atas O(depth) binding
(representasi flat/COW untuk `varStates` tetap
dinilai terlalu berisiko tanpa audit referensi
menyeluruh), scan release yang masih mengiterasi
semua binding per statement, crossing flow proof
per carrier per level di loop nest, dan hash string
yang tersebar di walker last-use, ClaimEnv, dan gate
MIR. Profil slice depth200: tidak ada satu fungsi
dominan berikutnya yang murah; leaf terbesar
tersebar di segment/solve proof, copy pair
`TrackedVar`, dan hashtable string, masing-masing
di bawah ±15%.

## Exactness dan gate

16 probe legal/berbahaya identik basis pada rc + set
kode CAT (`DIFF []`): scan/loop/carrier-live legal dan
mutasi owner saat carrier hidup `CAT0202`, mutasi
sesudah last use dan sesudah rebind-kill legal, mutasi
sebelum last use `CAT0202`, alias dan closure disimpan
`CAT0202`, branch merge legal dan mutasi `CAT0202`,
mutasi carrier luar dari kedalaman `CAT0202`, move
owner saat carrier hidup `CAT0201`, skip sebelum
rebind `CAT0202`. Gate: build produk Release 0
warning; frontend 1658 counted cases (basis pada
file tes yang sama juga 1658); robustness 48 cases;
ctest `mir-analysis`, `syntax-form-inventory`,
`frontend-inventory-audit`, `diagnostic-quality`, dan
`property-fuzz-gate` lolos (5/5). Tidak ada
entri/status sintaks baru. Indeks
`docs/changelog/README.md` tidak diedit tangan
(digenerate ulang oleh proses integrasi).
