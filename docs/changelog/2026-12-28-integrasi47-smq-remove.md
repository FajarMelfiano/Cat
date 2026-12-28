# Integrasi47 perf: remove Set/Map incremental — 28 Des 2026

Slice perf di atas basis `765f5bcf` (integrasi46). Targetnya
sisa utang runtime sesudah indeks hash hybrid i46: remove
membangun ulang seluruh indeks (`reindex` O(cap + len))
pada setiap remove dan menggeser slot dense satu-satu,
jadi remove slot terakhir pun O(n) — terukur 40,01 detik
median kontensi untuk 100 ribu remove belakang. Semantik,
sintaks, dan urutan insertion tidak berubah; tidak ada
keputusan desain baru dan tidak ada label G2 baru.

## Perbaikan

- Runtime IR baru `claw.runtime.smq.remove_at`: entri
  indeks slot yang dihapus dihapus in-place dengan
  backward-shift (Knuth 6.4R, tanpa tombstone; urutan
  cluster tetap, kandidat hash-sama tetap terprobe dalam
  urutan insertion), slot dense sesudahnya digeser dengan
  satu `memmove` (hash tersimpan ikut bergerak), `len`
  turun satu, lalu entri indeks slot yang bergeser
  diturunkan satu: probe per slot bergeser bila
  `shifted * 16 <= cap` (remove dekat ekor tidak membayar
  scan O(cap)), selain itu satu scan branchless atas
  2*cap entri yang tervektorisasi di release (probe
  per-slot pada kluster hash konstan bisa kuadratik;
  scan kebal kluster). Semua probe terikat ukuran tabel.
- Queue `pop` menggeser dengan `memmove` yang sama,
  tanpa indeks.
- `reindex` tetap ada untuk growth `reserve`; yang hilang
  hanya rebuild per remove.

## Angka

Interleaved sebelum/sesudah, median 5 run, stdout identik,
mesin kontensi berat (load ±5; absolut mengembang ±2–3×,
rasio yang dibaca). Detail di `docs/bench/RESULTS.md`
bagian i47.

| workload | sebelum | sesudah | rasio |
| --- | ---: | ---: | ---: |
| Map insert+get 100 rb | 0,0084 dtk | 0,0084 dtk | 1,0× |
| Map remove belakang 100 rb | 40,01 dtk | 0,0175 dtk | ±2.300× |
| Map remove depan 30 rb | 3,01 dtk | 2,39 dtk | 1,3× |
| Map remove genap 50 rb/100 rb + scan | 45,04 dtk | 14,11 dtk | 3,2× |

Remove depan/tengah tetap kuadratik total: buffer dense
padat urutan insertion memaksa memmove + penurunan entri
O(n) per remove. Representasi dense berlubang + kompaksi
adalah perubahan material yang belum diputuskan dan tidak
dilakukan di lane ini. Exe workload remove +632 byte
(8.600 → 9.232); hello tetap 6.104 byte dan
`rt_map100000` tetap 8.088 byte. Compile depth200 tidak
regresi (`build` 0,87–0,94 dtk wall kontensi).

## Exactness dan gate

- Fixture baru `revise_smq_remove_native.cat` exact
  debug+release: remove slot terakhir berulang (insert
  terpermutasi), depan, dekat ekor, tengah berlangkah,
  kluster hash konstan tulisan tangan, Set String owned,
  Queue FIFO owned; checksum urutan scan dan get sweep
  sesudah tiap fase, reinsert menempel di akhir.
- `run_llvm_direct_tests.py` (default backend, termasuk
  fixture baru): pass. `run_alloc_fault_tests.py`: 23
  eksekusi exact pass.
