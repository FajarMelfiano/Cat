# Benchmark compile + runtime Claw — basis i44/i45-perf

Tujuan efisiensi (28 Des 2026): compile time + kecepatan runtime diuji
keras saat bahasa siap, termasuk pengujian independen. Ini baseline
terukur pertama; tidak ada safety/semantik yang dikorbankan untuk angka.

- Basis ukur: `2a5bc9af` (lane i45-perf di atas integrasi44 `23892fa9`), binary
  `cat-i45-perf-wt/build-i45/claw`. Union integrasi45 dibangun di atas
  `49beb57e` (tree `3be9b4fa`, identik main resmi sesudah PR #150); angka di
  bawah belum diukur ulang pada binary union, jadi baseline lane, bukan
  gate union.
- Mesin: VM 4 CPU, RAM 8 GB, lane lain berjalan paralel (kontensi ada; angka
  depth200 `llvm` pernah >180 dtk saat kontensi berat vs 41 dtk normal).
- Metode: `CLAW=<claw> python3 docs/bench/bench.py --reps 5`. Cold = run pertama,
  warm = median 5 (depth: 1 warm karena mahal). Cold di sini bukan page-cache
  cold (tidak drop_caches). Fase didekati selisih subcommand:
  `check`≈parse+sema+ownership, `llvm−mir`≈LIR+LLVM IR, `build−llvm`≈opt+objek+LLD.
- Baseline C++: `g++ -O2` program setara (vector/unordered_map/lambda/abs),
  satu run, mesin sama.

## Compile (detik, warm median; cold dalam kurung)

| workload | check | hir | mir | llvm | build | build --release |
|---|---|---|---|---|---|---|
| hello | 0,007 (0,008) | 0,007 | 0,007 | 0,008 | 0,031 | 0,031 (0,030) |
| repr200 (200 fn generik+shape berantai) | 0,048 (0,051) | 0,025 | 0,046 | 0,091 | 0,142 | 0,139 (0,155) |
| depth50 (scan+span bersarang) | 0,031 | 0,012 | 0,025 | 0,633 | 1,208 | 1,298 |
| depth100 | 0,070 | 0,019 | 0,051 | 5,069 | 9,781 | 10,087 |
| depth200 | 0,190 | 0,034 | 0,140 | 41,108 | 82,873 | 83,470 |

Temuan compile:
1. Frontend sehat & nyaris linear: depth200 `check` 0,19 dtk, repr200 0,05 dtk.
   Kerja perf i43–i45 terbukti di sini.
2. Ledakan ada di fase LLVM/backend, super-kuadratik terhadap kedalaman
   sarang: depth 50→100→200, `llvm` 0,63→5,07→41,1 dtk (≈8× per
   penggandaan, ~kubik), `build` ≈2× `llvm` (opt+objek+LLD ikut meledak,
   bukan hanya IR emission). Ini target regresi nomor satu compile time.
3. Program representatif kecil sangat cepat: build release repr200 0,14 dtk,
   hello 0,03 dtk. Link LLD in-process bukan bottleneck di skala ini
   (`build−llvm` hello ≈0,023 dtk).
4. Cold≈warm (selisih <10%): tidak ada cache antar-run yang berarti;
   incremental compile belum ada/belum terasa — catat sebagai ruang masa depan,
   bukan regresi.

## Runtime (release, median; stdout terverifikasi)

| workload | C@ | C++ -O2 setara | catatan |
|---|---|---|---|
| startup hello | 0,0013 dtk, exe 7.904 B | — | exe C++ baseline 18.184 B |
| Vec push+sum 10 jt | 0,058 | 0,177 (wall, sys tinggi) | C@ kompetitif |
| Map insert+get 10 rb | 0,039 | — | |
| Map insert+get 30 rb | 0,333 | — | 8,5× untuk 3× data |
| Map insert+get 100 rb | 3,860 | 0,013 (unordered_map) | ~290× lebih lambat, kuadratik |
| closure 100 jt (rekurensi anti-closed-form) | 0,457 | 0,579 | C@ lebih cepat |
| generik `ident[T]` 100 jt | 0,468 | — | setara closure |
| foreign `abs` via raw wrapper 100 jt | 0,486 | 0,551 | overhead FFI tak terasa |
| f-string 1 jt | 0,039 | — | |

Temuan runtime:
1. Map/Set pencarian linear terfilter hash (PRD sendiri mencatat "belum
   dibenchmark") kini terukur kuadratik: 10rb→30rb→100rb =
   0,039→0,333→3,86 dtk. Ini utang runtime terbesar; tabel hash hybrid yang
   sudah tercatat terbuka adalah jalur perbaikannya, tanpa mengubah semantik
   urutan iterasi penyisipan.
2. Di luar Map, runtime sehat: Vec/closure/generik/foreign/string semua
   setara atau lebih cepat dari C++ -O2 pada beban ini; startup 1,3 ms;
   exe 7,9–9,6 KB.
3. Overflow panic & ownership tidak menunjukkan biaya terukur pada beban
   skalar ini (closure/generik/foreign dalam ±5% satu sama lain).

## Target regresi terukur (usulan gate, bukan keputusan)

- `check` repr200 ≤0,10 dtk, depth200 ≤0,40 dtk (2× baseline).
- `build --release` repr200 ≤0,30 dtk; depth100 ≤20 dtk sampai backend
  diperbaiki, lalu turunkan target mengikuti perbaikan (depth200 build
  ≤10 dtk sebagai target perbaikan backend, dari 83 dtk).
- Runtime Map 100 rb insert+get ≤0,10 dtk sesudah tabel hash (dari 3,86);
  sebelum itu, larang regresi >10% per skala.
- Startup ≤5 ms, exe hello ≤16 KB.

## Pengujian independen lanjutan (sesudah basis siap, materi publik saja)

Pengujian independen berikutnya: (1) reproduksi harness ini di mesin
bersih dan laporkan deviasi; (2) workload adversarial compile sendiri
(kedalaman, lebar generik, rantai contract) mencari bentuk superlinear lain
di backend; (3) runtime koleksi skala 1 jt (Map/Set/Queue/Arena/Pool) +
string/closure campuran; (4) bandingkan Rust/C++ setara dengan metodologi
yang sama. Setiap klaim eksternal divalidasi mandiri sebelum dipakai.

## i46: indeks hash hybrid Map/Set (28 Des 2026)

Pencarian linear diganti indeks open-addressing di belakang buffer
padat urutan insertion (alokasi yang sama, header `{ptr,len,cap}`
tetap; 2*cap entri bertag hash, load factor ≤1/2, remove rebuild
tanpa tombstone). Semantik tak berubah: scan urutan insertion,
duplikat kunci+posisi pertama, Equal memutuskan collision.

Metode exact: binary sebelum = build release `714d8888`, binary
sesudah = lane i46 di atasnya, workload `rt_map{10000,30000,100000}`
`build --release`, 5 run per skala diselang-seling sebelum/sesudah
pada mesin yang sama, median, stdout terverifikasi
(`n*(n-1)`). Mesin sedang kontensi lane paralel: angka sebelum
100 rb (15,80 dtk) jauh di atas baseline i45 (3,86 dtk) dan run
sesudah bimodal (min 0,010 dtk), jadi rasio selang-seling yang
dibaca, bukan angka absolutnya.

| workload | sebelum (median) | sesudah (median) | rasio |
|---|---|---|---|
| Map insert+get 10 rb | 0,2016 dtk | 0,0074 dtk | 27× |
| Map insert+get 30 rb | 1,8666 dtk | 0,0090 dtk | 207× |
| Map insert+get 100 rb | 15,7990 dtk | 0,0702 dtk | 225× |

Biaya jujur: alokasi Set/Map menjadi `cap*(stride+16)` byte
(indeks 16 byte per satuan cap; Map[Int32,Int32] stride 16 →
32 byte/entri cap, 2× sebelumnya) dan exe rt_map 7.568 → 8.088
byte. Target "Map 100 rb ≤0,10 dtk sesudah tabel hash" tercapai
pada median kontensi ini (0,070 dtk) dan jauh di bawahnya pada
run tanpa kontensi (min 0,010 dtk); ukur ulang di mesin bersih
sebelum menjadikannya gate keras.

## i47: remove Set/Map incremental (28 Des 2026)

Remove lama menggeser slot dense satu-satu lalu membangun
ulang seluruh indeks hash (`reindex` O(cap + len)) pada
setiap remove — remove slot terakhir pun O(n). i47
menggantinya dengan `smq.remove_at`: entri indeks dihapus
in-place dengan backward-shift (tanpa tombstone, urutan
cluster dan probe kandidat hash-sama = urutan insertion
tetap), slot dense digeser dengan satu `memmove`, lalu
entri indeks slot yang bergeser diturunkan satu — per-slot
probe bila sedikit yang bergeser (`shifted * 16 <= cap`),
satu scan branchless tervektorisasi atas 2*cap entri bila
banyak. Queue `pop` ikut memmove. Semantik tidak berubah:
scan urutan insertion, remove mempertahankan urutan
sisanya, reinsert menempel di akhir, drop tepat sekali.
Fixture exact debug+release `revise_smq_remove_native.cat`
(last-slot/front/near-end/strided/kluster hash-konstan/
String Set/Queue, checksum urutan + get sweep tiap fase).

Metode exact: binary sebelum = build release `765f5bcf`
(integrasi46), sesudah = lane i47 di atasnya, workload
`rt_map_rm_*` baru di `bench.py`, `build --release`, 5 run
diselang-seling sebelum/sesudah, median, stdout identik
terverifikasi. Mesin kontensi berat (load ±5, lane paralel):
angka absolut mengembang ±2–3× dari run i47 yang lebih sepi
(front 0,94 dtk, even min 4,97 dtk), jadi rasio
selang-seling yang dibaca.

| workload | sebelum (median) | sesudah (median) | rasio |
|---|---|---|---|
| Map insert+get 100 rb | 0,0084 dtk | 0,0084 dtk | 1,0× (tanpa regresi) |
| Map remove belakang 100 rb (slot terakhir terus) | 40,01 dtk | 0,0175 dtk | ±2.300× |
| Map remove depan 30 rb (slot pertama terus) | 3,01 dtk | 2,39 dtk | 1,3× |
| Map remove genap 50 rb dari 100 rb + scan sisa | 45,04 dtk | 14,11 dtk | 3,2× |

Jujur sisanya: remove depan/tengah tetap kuadratik total.
Buffer dense padat urutan insertion memaksa memmove
O(n) per remove dan penurunan entri indeks O(n) per
remove (scan 2*cap atau probe per slot bergeser); yang
hilang adalah rebuild indeks penuh dan loop geser
per-slot, bukan orde asimtotiknya. Menghapusnya butuh
representasi dense berlubang + kompaksi (seperti dict
Python; indexmap Rust pun `shift_remove` O(n)) — perubahan
representasi material yang belum diputuskan, bukan
dilakukan diam-diam di lane perf ini.

Biaya binary: exe workload remove 8.600 → 9.232 byte
(+632, `remove_at` tertahan); `rt_map100000` tetap 8.088
byte dan hello tetap 6.104 byte (remove tidak dipakai,
ter-DCE). Compile depth200 pada binary i47 (wall, kontensi
sama): `check` 0,20–0,25 dtk, `llvm` 0,55–0,65 dtk,
`build` 0,87–0,94 dtk, `build --release` 2,3–3,3 dtk —
tidak regresi dari i46 (±0,79 dtk build di mesin lebih
sepi); sisa release adalah pipeline opt LLVM.
