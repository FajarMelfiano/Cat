# Integrasi48: Set/Map dense berlubang + kompaksi ambang — 28 Des 2026

Slice representasi di atas basis `1b03283e` (integrasi48
awal), keputusan Setya 28 Des 2026: dense berlubang +
kompaksi ambang proporsional, urutan insertion
dipertahankan. Menutup sisa kuadratik i47 (remove
depan/tengah memmove dense + menurunkan entri indeks
O(n) per remove). Semantik, sintaks, dan label G2 tidak
berubah; header hashed internal bukan permukaan program
(`capacity`/`reserve`/`clear` tetap belum diputuskan).
Catatan keputusan di PRD (bagian Set/Map/Queue) dan
`spec/SPEC.md`; angka di `docs/bench/RESULTS.md` bagian
i48.

## Perbaikan

- Header Set/Map `{ptr, live, cap, used, first_live}`
  (40 byte; layout frontend, admission backend, dan
  placeholder rekursif termasuk `Array[Map[K, Node], N]`
  sama; Vec/Queue/String tetap `{ptr, len, cap}` 24 byte).
  `live` adalah `len()`, `used` slot dense yang pernah
  di-append sejak kompaksi terakhir (lubang termasuk),
  `first_live` slot hidup pertama.
- Penanda lubang tanpa byte tambahan: slot hidup
  menyimpan hash tersimpan dengan bit tanda dipaksa,
  lubang menyimpan 0; bucket/tag/probe memakai hash
  terpaksa yang sama, slot dummy zero-size tidak dipakai.
- `smq.remove_at` ditulis ulang: hapus entri indeks
  backward-shift (tanpa tombstone, urutan cluster tetap),
  tandai lubang, `live -= 1`, majukan `first_live`
  melewati awalan lubang, kompaksi hanya saat
  lubang > hidup (dicek saat remove). Key/value yang
  dihapus di-drop/dipindah keluar langsung tepat sekali
  oleh pemanggil sebelum lubang ditandai; jalur memmove
  dense + penurunan entri i47 dihapus.
- Kompaksi internal baru: slot hidup pindah turun urutan
  insertion bitwise tanpa clone/drop, `used = live`,
  `first_live = 0`, `cap > 4*live` menyusut ke pangkat dua
  terkecil `>= max(4, 2*live)` (gagal shrink
  mempertahankan alokasi/cap lama, tetap benar), indeks
  dibangun ulang dari hash tersimpan melewati lubang.
- `smq.reserve` append selalu di `used` (lubang tidak
  dipakai ulang, insert ulang selalu di akhir); saat
  `used == cap` dan lubang > hidup kompaksi in-place
  menggantikan growth, selain itu growth geometrik lama.
  `smq.commit` menerbitkan `live`/`used`/`first_live`
  sebelum entri indeks.
- Scan mulai dari `first_live` sampai `used` melewati
  lubang; drop berjalan mundur melewati lubang urutan
  hidup terbalik; invariant batas operasi lubang <= hidup
  membatasi scan/drop ±2×live slot. Mutasi selama iterasi
  tetap ditolak borrow checker, jadi kompaksi tidak
  teramati pinjaman scan/get/get_mut yang hidup dan tidak
  ada `ref` hidup melewati kompaksi.
- Klaim jujur: `remove` amortized O(1) hash sehat,
  `remove` pemicu kompaksi O(n), hash konstan tulisan
  tangan tetap benar lewat `Equal` dengan probe bisa
  O(n) per operasi.

## Angka

Detail dan metode di `docs/bench/RESULTS.md` bagian i48
(binary sebelum basis `1b03283e`, sesudah lane ini,
stdout identik semua pola/skala, mesin kontensi lane
paralel; sesudah median/min 15 run, sebelum kuadratik
1 run).

| workload 100 rb | sebelum | sesudah median | orde |
| --- | ---: | ---: | ---: |
| insert+get (kontrol) | 0,0100 dtk | 0,0096 dtk | 1,0× |
| remove depan | 61,53 dtk | 0,0140 dtk | ±4.400× |
| remove tengah | 51,88 dtk | 0,0160 dtk | ±3.200× |
| remove genap + scan | 14,96 dtk | 0,0116 dtk | ±1.300× |
| remove belakang | 0,0120 dtk | 0,0141 dtk | ±1,0× |
| ambil-pertama | 48,30 dtk | 0,0164 dtk | ±2.900× |
| campuran churn | 154,93 dtk | 0,0784 dtk | ±2.000× |

Scaling sesudah 25/50/100 rb (min 15 run) rasio per
penggandaan 1,6–2,2× semua pola depan/tengah/belakang/
campuran/genap/ambil-pertama (linear); sebelum rasio
jauh di atas 2× (kuadratik). Exe workload remove
menyusut 40–808 byte, `rt_map100000` +352 byte
(8.088 → 8.440), hello tetap 6.104 byte, RSS puncak
100 rb sama pada granularitas halaman. Workload permanen
baru di `docs/bench/bench.py`: `rt_map_rm_front100000`,
`rt_map_rm_mid100000`, `rt_map_rm_first100000`,
`rt_map_rm_mixed100000`.

## Exactness dan gate

- Fixture baru `revise_smq_dense_holes_native.cat` exact
  debug+release: remove depan 9 rb/12 rb melewati
  kompaksi/shrink berulang, checksum urutan + get sweep,
  `get_mut` generik pada slot yang pindah, insert ulang
  di akhir, ambil-pertama 1 rb, genap sampai
  lubang == hidup lalu satu remove melewati ambang,
  duplikat sesudah kompaksi, kluster hash konstan owned
  `String`, `Map[String, Vec[String]]`, closure value
  move-capture, `Set[String]` churn sesudah peak/shrink,
  zero-size key/value/elemen, churn kosong berulang,
  `Array[Map]` dan shape rekursif
  `Array[Map[Int32, Graph], 1]`.
- Workspace `revise_smq_dense_holes_workspace/` exact
  debug+release: shared manual Hash/Equal owned, shared
  build/drain melewati kompaksi, insert ulang di akhir,
  `Set` checksum urutan.
- Fuzz model naif baru `run_smq_dense_fuzz_tests.py`
  (ctest `native-smq-dense-fuzz`): 3 seed tetap × 20 rb
  operasi campuran insert/remove/get/get_mut/contains
  Map+Set ruang 700 kunci, checksum urutan scan + len
  tiap 2 rb operasi exact terhadap model `OrderedDict`
  Python, debug+release.
- Fixture dense masuk subset sanitizer default-matrix:
  ASan/UBSan/LSan exact, stderr kosong.
- Gate lane: build product (ninja portable, clang++-23,
  LLVM 23.1.3) selesai; frontend 1.813 counted cases
  pass; native `run_llvm_direct_tests.py` pass
  debug+release; default-matrix 29 baris/120 run
  exact/21 defect/38 rejection/34 sanitizer pass;
  alloc-fault 23 eksekusi exact pass.
