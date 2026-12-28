# i46: indeks hash hybrid Map/Set — 28 Des 2026

Lane di atas `714d8888`. Utang runtime terbesar dari bench i45
(Map insert+get 100 rb 3,860 dtk vs `unordered_map` C++ 0,013,
kuadratik) ditutup tanpa mengubah semantik apa pun dan tanpa
keputusan permukaan baru: tabel hash hybrid yang selama ini
tercatat terbuka kini dibangun sebagai representasi internal.

## Desain

- Buffer padat tetap persis seperti sebelumnya: slot
  elemen/pair urutan insertion pertama, hash kunci tersimpan di
  ekor slot (dihitung sekali saat insert, tidak pernah
  dihitung ulang dari kunci tersimpan), header `{ptr, len,
  cap}` bersama Vec, scan/drop terbalik/iterasi hanya membaca
  slot padat.
- Di belakang slot padat, dalam alokasi yang sama, runtime
  (`compiler/claw_native/src/runtime_smq.cpp`) menyimpan indeks
  open-addressing linear-probing `2*cap` entri `i64`
  (load factor ≤ 1/2, probe selalu mencapai entri kosong).
  Entri kosong = 0; selain itu `(tag << 32) | (indeks_padat+1)`
  dengan tag = 32 bit atas hash tersimpan. Probe membandingkan
  tag, lalu hash tersimpan penuh, lalu `Equal` memutuskan —
  collision (termasuk Hash manual konstan, satu klaster
  panjang) tidak pernah menghasilkan hit palsu, dan kandidat
  berhash persis sama dengan probe tetap terprobe urutan
  insertion pertama karena setiap rebuild menyisipkan urutan
  padat. Jumlah probe dibatasi ukuran tabel: invariant rusak
  merosot jadi "tidak ada", bukan loop tak berujung.
- `claw.runtime.smq.reserve` menggantikan `vec.reserve` untuk
  Set/Map: pertumbuhan geometris sama (cap 0→4, lalu ×2), OOM
  abort yang sama (`fatal: collection allocation failed.`),
  alokasi `cap*(stride+16)` byte, indeks dibangun ulang dari
  hash tersimpan sesudah realloc. Append menyimpan
  elemen+hash, commit, lalu `smq.index_insert` menerbitkan
  entri — indeks tidak pernah menunjuk slot yang belum
  tersimpan. `remove` menggeser slot padat turun seperti
  sebelumnya lalu `smq.reindex`; tidak ada tombstone.
  Pertumbuhan menolak cap di atas `INT32_MAX` (indeks padat
  harus muat 32 bit bawah entri) dengan abort OOM yang sama.
- Queue tidak berubah (tanpa kunci, tanpa indeks). Drop tetap
  membebaskan satu alokasi; indeks tidak memegang nilai owned.

## Semantik yang dipertahankan (teruji)

Urutan iterasi insertion; duplikat mempertahankan kunci+posisi
pertama (Map mengganti value, mengembalikan yang lama; Set
menolak dan men-drop argumen tepat sekali); Hash+Equal manual
collision; drop tepat sekali terbalik; `get`/`get_mut`/
`remove`/`insert`/`contains` Set+Map; zero-size/Unit; value
owned/closure; generik bound `Hash`+`Equal`; workspace lintas
modul.

- Fixture baru `revise_smq_hybrid_native.cat` (Map 5000 permutasi
  + hapus genap + sisip ulang checksum urutan, Set 3000, kunci
  String 1000, klaster Hash konstan 300, closure value 100,
  churn Unit, bump generik) dan
  `revise_smq_hybrid_workspace/` (kunci manual lintas modul,
  Map 2000, Set 500): exact debug+release, dan output identik
  dengan binary sebelum perubahan.
- Probe diferensial churn LCG (Map[Int32,String] 30 rb operasi,
  Map kunci Hash `code%7` 5 rb, Set[String] 10 rb; checksum
  urutan berkala): 34.739 baris output identik binary
  sebelum/sesudah. Probe tepi (kosong, hapus-semua lalu sisip
  ulang, literal duplikat, Map nested, zero-size): identik
  debug+release.
- Subset native terkait exact debug+release: set-map-queue,
  smq-audit, map-get-mut (+workspace), smq-hash-slot,
  smq-unit-elements, smq-unit-hash-equal,
  smq-cross-module-manual-key, smq-hybrid (+workspace).
- Alloc-fault suite penuh lolos (23 eksekusi exact); ukuran
  realloc Set/Map pada runner diperbarui mengikuti alokasi
  baru (cap 8 stride 16: 128→256 byte; zero-size cap 4:
  64→128 byte).

## Bench (exact, release)

Binary sebelum `714d8888` vs sesudah lane ini, `rt_map`
10/30/100 rb `build --release`, 5 run diselang-seling,
median, stdout terverifikasi. Mesin kontensi lane paralel
(angka sebelum 100 rb 15,80 dtk vs baseline i45 3,86 dtk;
run sesudah bimodal, min 0,010 dtk), jadi rasio yang dibaca:

| workload | sebelum | sesudah | rasio |
|---|---|---|---|
| 10 rb | 0,2016 dtk | 0,0074 dtk | 27× |
| 30 rb | 1,8666 dtk | 0,0090 dtk | 207× |
| 100 rb | 15,7990 dtk | 0,0702 dtk | 225× |

Biaya: memori Set/Map `cap*(stride+16)` byte (Map[Int32,Int32]
32 byte/entri cap, 2× sebelumnya); exe rt_map 7.568→8.088 byte.
Detail di `docs/bench/RESULTS.md`.

## Batas jujur

- `remove` tetap O(n): geser padat + rebuild indeks, sama orde
  dengan sebelumnya (geser saja), konstanta lebih besar.
- Hash manual konstan tetap O(n) per operasi (satu klaster);
  itu kontrak Hash pemakai, bukan regresi.
- Belum diukur: skala 1 jt, Set/String-key bench khusus,
  mesin bersih tanpa kontensi. Robin-hood/Swiss tidak dipakai;
  linear probing + tag cukup pada angka ini.
