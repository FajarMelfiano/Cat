# Integrasi41 perf: carrier-per-level — 27 Des 2026

Slice perf di atas basis `f9e9cb42` (tree `6a20f824`,
integrasi40). Residual integrasi40 adalah copy map
baseline ownership per level, scan release atas semua
binding per statement, pop worklist MIR yang tumbuh
kuadratik-ish di nest carrier-per-level, dan
subset/union HAMT per join. Counter di basis
depth200 menunjukkan akar yang lebih spesifik di gate
MIR: forward provenance mem-pop 80.601 kali untuk 601
blok pada carrier-live/loop-carrier (state header
tumbuh satu slot sekali jalan saat live set merambat
keluar; rata-rata di bawah satu slot berubah per pop,
19.900 pop in-state-nya identik), dan tiap pop
membayar join subset/union atas O(depth) slot present,
prune edge atas O(depth) slot present, serta sift heap
worklist. Profil sampling basis (LD_PRELOAD, SIGPROF):
prune `forEach` ±22–35% di carrier-live/loop-carrier,
subset HAMT ±5%, release node ±9%, heap ±3%.
Semantik, sintaks, dan diagnostik tidak berubah;
tidak ada keputusan desain baru dan tidak ada label
G2 baru.

## Akar dan perbaikan

Gate MIR:

- Delta join per blok: kandidat join dan hasilnya
  di-cache per blok (terpisah untuk join biasa dan
  join back-edge must-enter). Versi berurutan dari
  satu kandidat berhubungan path-copy, jadi diff-nya
  (`PersistentStateMap::diffSlots`, prune di subtree
  identik) adalah slot yang berubah saja; hanya slot
  itu yang di-fold ulang atas kandidat kini, dalam
  urutan fold join penuh (terbesar dulu, lalu sisanya
  berurutan), sehingga set slot dan nilai hasil sama
  persis. Slot tak berubah mempertahankan nilai join
  sebelumnya, yang direproduksi join penuh sampai
  field nama/urutan root yang diabaikan
  `provStateEqual` (kandidat terbesar berbalik antara
  edge entry dan back saat ukurannya bergantian
  tumbuh; mensyaratkan basis fold sama membuat delta
  miss di 39.601 dari 39.800 join, terukur). Jumlah
  kandidat berubah jatuh ke join penuh lama.
- Delta prune per edge: state tak-terprune terakhir
  yang dikirim lewat edge dan bentuk terprune-nya
  di-cache; prune berikutnya menerapkan bagian live
  dari diff state ke hasil prune sebelumnya, bukan
  memindai semua slot present per pop. Set slot yang
  dipertahankan dan bentuk trie kanoniknya sama
  dengan prune segar. Prune pertama per edge tetap
  jalur lama, sisi present-scan-nya kini satu
  traversal bulk `retainKeys` (subtree tak berubah
  dikembalikan sebagai dirinya, aturan collapse sama
  dengan `eraseRec`) menggantikan kumpul-lalu-erase
  per slot mati.
- Worklist RPO sebagai bitset atas posisi
  (`rpo_worklist.h`): posisi reverse-postorder unik
  per blok, jadi urutan pop heap `(posisi, blok)`
  persis posisi ekstrem yang terantre; enqueue O(1)
  satu bit, pop memindai kata dari hint ekstrem.
  Dipakai kelima worklist MIR (borrow/slot liveness
  terbesar dulu, provenance/drop/move terkecil dulu),
  menggantikan heap biner plus array flag antre.
  Diuji standalone lawan heap: urutan pop identik
  pada operasi acak.
- Pool free-list node HAMT per kelas ukuran (jumlah
  anak): pop mem-path-copy segelintir node dan
  melepas root sebelumnya, puluhan ribu pop di
  depth200, jadi alokasi/bebas node lewat allocator
  umum terukur di profil (release ±12–16% sesudah
  delta join/prune). Satu worker thread (asumsi yang
  sama dengan refcount polos), daftar terbatas 4096
  per kelas, destruktor nilai tetap jalan saat
  release, hanya storage mentah yang didaur ulang;
  build ASan tetap allocator umum agar pointer node
  basi tetap trap.

Diukur lalu ditolak: traversal bulk `retainKeys`
sendirian sebagai pengganti prune (tanpa delta)
membuat carrier-live/loop-carrier ±9–14% lebih lambat
dari basis — kunjungan semua node per pop tetap
kuadratik, yang menang adalah delta-nya; dan urutan
pop provenance terbesar-dulu (max-first) membuat
keempat bentuk 8–122% lebih lambat, jadi urutan
reverse-postorder lama dipertahankan.

## Angka

CPU median anak proses, Release, 11 run per titik,
basis/slice interleaved bergantian urutan dalam sesi
yang sama (detik CPU). Toolchain SDK LLVM 23.1.3.
Mesin dipakai lane lain bersamaan, jadi hanya
perbandingan interleaved dalam sesi ini yang sah;
angka absolut antar sesi bergeser.

| bentuk | basis 100/200 | slice 100/200 | rasio 100→200 basis→slice |
| --- | --- | --- | --- |
| scan-rebind | 0,066 / 0,215 | 0,064 / 0,209 | 3,26× → 3,27× |
| loop-carrier | 0,052 / 0,193 | 0,054 / 0,182 | 3,71× → 3,37× |
| carrier-live | 0,069 / 0,275 | 0,067 / 0,241 | 3,99× → 3,60× |
| scan polos | 0,020 / 0,060 | 0,019 / 0,054 | 3,00× → 2,84× |

Depth 200 membaik 3–13% (scan-rebind −3%,
loop-carrier −6%, carrier-live −13%, scan polos
−11%); depth 50/100 dalam ±8% derau sesi. Jujur
residual: rasio penggandaan slice masih 2,84–3,60×,
belum linear dan tidak diklaim linear. Lantai
tersisa: jumlah pop itu sendiri (80.601 pop
carrier-live depth200; tiap pop kini kerja delta
tetapi konstanta per pop — set/release node HAMT,
diff, transfer cache — tetap dibayar), satu copy map
baseline ownership per level atas O(depth) binding,
dan scan release yang masih mengiterasi semua
binding per statement. Profil slice carrier-live:
release node HAMT ±16%, diff ±8%, set ±7%, sisanya
tersebar di bawah ±7%.

## Exactness dan gate

16 probe legal/berbahaya identik basis pada rc,
stdout, dan stderr penuh (`DIFF []`): scan/loop
legal, mutasi owner saat carrier hidup di
scan/loop/deep `CAT0202`, mutasi sesudah last use
dan sesudah rebind-kill legal, mutasi sebelum last
use `CAT0202`, alias hidup `CAT0202` dan alias
sesudah last use legal, branch merge legal dan satu
sisi `CAT0202`, move owner saat carrier hidup
`CAT0201`, skip sebelum rebind `CAT0202`, rebind
bersarang legal, rebind `None` lalu mutasi legal.
HAMT `retainKeys`/`diffSlots` diuji standalone lawan
`std::map` dan urutan erase (300 trial operasi acak,
ASan/UBSan lolos); worklist RPO diuji lawan heap.
Gate: build produk Release 0 warning compiler;
frontend 1696 counted cases; ctest `mir-analysis`,
`syntax-form-inventory`, `frontend-inventory-audit`,
`diagnostic-quality`, dan `property-fuzz-gate`
lolos (5/5). Tidak ada entri/status sintaks baru.
