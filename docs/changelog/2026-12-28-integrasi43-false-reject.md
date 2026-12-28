# Integrasi43 lane false-reject — 28 Des 2026

Basis commit lokal `771e1f78` (integrasi42, PR #148).
Lane ini menutup false-reject residual tercatat yang
terbukti probe RED di basis, tanpa sintaks baru dan
tanpa memutuskan keputusan yang belum ratifikasi:
tuple closure `CAT0113` dan generic method `CAT0002`
tetap staged bernama.

## Probe RED di basis → exact

Semua probe legal di bawah ditolak `CAT0202` oleh claw
basis `771e1f78` dan exact sesudah lane ini, debug dan
release (`revise_i43_false_reject_native.cat`):

1. **Reset field closure sendiri.** Metode yang
   me-`reset()` field `Arena[fn]`/`Pool[fn]`-nya sendiri
   (langsung, lewat alias `ref mut`, dan lewat parameter
   holder) ditolak "Cannot change `self` while a closure
   that borrows it is still alive". Drop closure tidak
   pernah memanggilnya dan drop glue Cat tidak
   menjalankan kode pengguna — hanya membebaskan
   environment dan tangkapan owned — jadi reset tidak
   membaca view sibling yang dipinjam elemen tersimpan.
   `reset` masuk pengecualian pasangan
   receiver-dengan-dirinya sejajar builtin field sendiri
   integrasi41. View `try_get_mut` yang hidup lalu reset
   dan metode pop+drop maker lalu sibling dipanggil
   sesudahnya tetap `CAT0202` (guard caller).
2. **Store bound dispatch berantai.** Dispatch generik
   satu lapis yang implementasinya tidak menyimpan sudah
   exact di basis, tetapi forwarding lewat lapis generik
   kedua (`go2[T]` → `go[T]` → `t.put(f)`) kehilangan
   spesialisasi instansiasi dan menolak mutasi owner
   sesudahnya. Summary store-effect kini dievaluasi ulang
   per instansiasi konkret menembus rantai forwarding
   generik (kedalaman dan siklus dibatasi, komposisi
   binding tipe disubstitusi), jadi implementasi
   tidak-menyimpan yang terbukti di ujung rantai exact.
   Rantai yang implementasinya menyimpan tetap `CAT0202`
   (`revise_bad_i43_dispatch_chain_store.cat`).
3. **Call-then-push sibling sesudah arm.** `h.arm()`
   menyimpan closure peminjam `h.xs` ke `h.fs[]`; sesudah
   call terakhirnya, menumbuhkan `h.xs` tetap ditolak
   karena guard self-store hidup selama root `h` dipakai
   di mana pun. Summary store-effect kini mencatat slot
   tempat closure mendarat (`placePaths`, mis. `fs[]`),
   token guard membawa slot itu, dan guard release
   begitu tidak ada penggunaan berikutnya yang menyentuh
   slot atau root utuh — penggunaan sibling disjoint dan
   baca header builtin (`fs.len()`) sesudahnya tidak lagi
   menahan guard. Clone guard di alias/ekstraksi tidak
   release cara ini dan root yang disebut closure tidak
   pernah release awal. Memanggil closure lagi sesudah
   sibling tumbuh tetap `CAT0202`
   (`revise_bad_i43_call_then_push_call.cat`).
4. **Saturasi claim >64.** Invokasi parsial closure
   claimer bersarang kedalaman 65/70/100 di samping
   handle hidup ditolak karena kedalaman claim saturasi
   di cap 64. Cap kini 256, sama dengan batas nesting
   sumber parser: kedalaman claim yang bisa dieja
   program dibatasi literal closure bersarang atau tipe
   `fn` bersarang pembawanya, keduanya sudah dibatasi
   parser di 256, jadi setiap invokasi parsial yang bisa
   dieja exact dan saturasi hanya menyerap kedalaman
   semu dari komposisi summary rekursif. Invokasi penuh
   kedalaman 70 di samping handle tetap `CAT0202`
   (`revise_bad_i43_claim_depth_full.cat`).
5. **Consume sibling wrap literal Map.** Sibling
   pasangan tak terbukti yang di-wrap ke
   `map { 1: m }` ditolak karena literal koleksi
   dianggap men-drop elemen lama tak terikat. Literal
   Map/Set kini proven bila satu entri/elemen atau semua
   kunci/elemen literal terbukti beda (int desimal
   kanonis termasuk negasi, string, char, bool), sehingga
   tidak ada duplikat yang men-drop entri pemilik
   environment sibling. Kunci duplikat tetap `CAT0202`
   (`revise_bad_i43_map_wrap_dup.cat`); kunci
   non-literal multi-entri tetap konservatif.

## Residual jujur

- Assign elemen/field/Span sibling dengan elemen lama
  yang dikenal (`makers[0] = m`, `bag.f = m`,
  `v[0] = m`) tetap `CAT0202`: elemen lama bisa memiliki
  environment yang dipinjam sibling dan tidak ada hasil
  terikat yang mengadopsi guard-nya. Butuh summary
  remain-stored/old-element, belum dikerjakan.
- Store sibling lewat helper (`stash(m, ref mut makers)`)
  tetap konservatif dengan alasan sama (helper bisa
  push lalu pop/drop).
- `try_push` sibling dengan hasil terikat yang
  payload-nya di-drop di dalam `pick` sebelum sibling
  terakhir dipakai tetap `CAT0202` — itu benar, bukan
  false-reject: payload hand-back memiliki environment
  yang dipinjam sibling. Scrutinee `pick` langsung atas
  `try_push` tetap `CAT0201` (payload owned dari
  temporary), konsisten aturan temporary.
- Alloc claimer ke arena sesudah handle Pool yang sama
  hidup, lalu `reset()` sebelum call apa pun, tetap
  `CAT0202`: store claimer di samping handle belum
  dibuktikan drop-sebelum-call oleh liveness carrier.
- Tuple closure `CAT0113` dan generic method `CAT0002`
  tetap staged bernama; tidak ada bukti presisi tanpa
  sintaks baru yang cukup kuat di lane ini.

## Gate

- Build produk Release SDK LLVM 23.1.3: rc=0, 0 warning.
- Build no-LLVM (`CLAW_WITHOUT_LLVM=ON`) SDK LLVM
  23.1.3: rc=0, 0 warning, 103/103.
- Build clang sistem Ubuntu 18.1.3.1 (produk, LLVM SDK
  23.1.3): rc=0, 0 warning, 149/149.
- Frontend penuh: 1733 counted cases, rc=0. Regresi
  yang ditemukan gate ini dan ditutup di lane yang
  sama: rantai generik hanya dievaluasi per instansiasi
  saat spesialisasi per-call, bukan di fixpoint generik
  (instansiasi storing terakhir yang tercatat mencemari
  efek generik; fixture legal-pairs param-escape).
- ctest produk 17/17 (15 lulus di run penuh;
  `native-object-api` Not Run dan
  `native-direct-integration` Timeout 240 dtk di run
  itu karena beban build paralel lane lain, keduanya
  lulus di rerun: 2/2, integration 59,32 dtk).
- ctest no-LLVM 7/7.
- Fixture `revise_i43_false_reject_native.cat` exact
  debug dan release, output sama dengan registrasi;
  empat fixture bad `CAT0202`.
- Lampiran sintaks tetap 198 entri 127N/6C/63R/2?,
  tanpa entri/status baru.
