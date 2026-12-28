# Integrasi50 perf: Queue head offset + kompaksi ambang — 28 Des 2026

Lane perf di atas basis `2935c68e` (integrasi49). Diukur
dulu: compile depth, Map/Set insert+get+remove, Queue
drain/churn, binary hello/collections. Map/Set sudah
linear, depth sesuai angka i47, hello 6.104 byte. Utang
terukur terbesar adalah Queue: `pop` memmove semua slot
tersisa turun, jadi drain/churn kuadratik — bentuk yang
sama yang i48 tutup di remove Map/Set, tersisa di
kontainer yang operasi khasnya memang ambil-depan.
Semantik, sintaks, dan label G2 tidak berubah; header
internal bukan permukaan program
(`capacity`/`reserve`/`clear` tetap belum diputuskan).
Catatan representasi di PRD (bagian Set/Map/Queue) dan
`spec/SPEC.md`; angka di `docs/bench/RESULTS.md` bagian
i50.

## Perbaikan

- Header Queue `{ptr, len, cap, head}` (32 byte; layout
  frontend, admission backend, placeholder rekursif, dan
  elemen `Array[Queue[T], N]` sama; Vec/String tetap
  `{ptr, len, cap}` 24 byte, Set/Map tetap 40 byte).
  Elemen hidup `[head, head + len)`, `head + len <= cap`.
- `pop` memajukan `head` tanpa memindahkan slot pada
  jalur umum; nilai depan pindah ke pemanggil, bit basi
  di depan `head` tidak pernah di-drop. Antrean kosong
  mereset `head` ke 0.
- Kompaksi ambang proporsional, memindahkan rentang hidup
  ke depan bitwise tanpa clone/drop: saat `pop` hanya
  bila `head > len` dan `head >= 64`; saat `push`/
  `try_push` menemukan ekor penuh hanya bila
  `head >= len` (tanpa alokasi, jadi `try_push` tidak
  gagal di jalur itu), selain itu tumbuh geometris
  seperti sebelumnya (head kecil tidak memmove `len`
  elemen demi satu slot). Kapasitas dipertahankan
  seperti `pop` Vec, tanpa shrink.
- Klaim jujur: `push`/`pop` amortized O(1) (setiap
  kompaksi memindahkan paling banyak sebanyak pop sejak
  kompaksi/tumbuh terakhir), operasi pemicu kompaksi
  O(n), `cap` O(len puncak), `head` O(len) di antara
  kompaksi. `scan` berjalan `[head, head + len)` depan
  ke belakang, drop urutan terbalik tepat sekali lewat
  glue Queue tersendiri; mutasi selama iterasi tetap
  dilarang borrow checker, jadi kompaksi tidak teramati
  pinjaman `scan` yang hidup.
- Runtime baru `claw.runtime.queue.reserve`/
  `try_reserve`/`compact` di `runtime_vec.cpp` (tumbuh
  berbagi helper Vec, bentuk alokasi pertumbuhan sama,
  fixture fault-injection OOM Queue lama lolos apa
  adanya); jalur memmove shift-down lama di
  `builder_smq.cpp` dihapus.

## Bukti

- Fixture `revise_queue_head_native.cat` exact
  debug+release dan di subset sanitizer default-matrix:
  drain 12rb melewati beberapa kompaksi pop, scan dengan
  head nonzero, refill, churn tetap 5rb x20rb, antrean
  kecil di bawah lantai kompaksi, try_push sesudah pop,
  elemen owned String/Vec, field shape, Array of queues,
  queue kembalian fungsi, elemen Unit/zero-size, rotate
  generik atas queue polos dan owned. Output harapan
  diverifikasi model deque Python dan identik di binary
  sebelum.
- Benchmark interleaved before/after 15 run per skala
  (median): drain 25rb/50rb/100rb/200rb
  0,0228/0,1167/0,4917/1,6142 dtk ->
  0,0014/0,0018/0,0019/0,0024 dtk (16x/66x/262x/677x);
  churn 0,0696/0,2304/0,8499/3,6909 ->
  0,0014/0,0019/0,0024/0,0031 dtk
  (48x/119x/354x/1.188x). Scaling sesudah linear
  (min 1,2/1,3/1,5/1,9 ms drain). Kontrol Set/Map
  insert+get+remove, Map insert+get dan remove-depan
  100rb, depth50/100/200 check/build/release, dan
  binary hello/collections (6.104/9.016 byte) tanpa
  regresi di luar derau kontensi; exe drain +48 byte,
  churn +304 byte.
- Gate: frontend 1824 kasus terhitung, ctest 18/18
  (native-direct-integration, default-matrix,
  direct-sweep, alloc-fault, property-fuzz, sanitizer,
  smq-dense-fuzz, inventaris).
