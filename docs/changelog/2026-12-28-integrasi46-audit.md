# Integrasi46 audit: self-store helper generik exact — 28 Des 2026

Lane audit adversarial di atas integrasi45
(`714d8888`). Residual tercatat diperiksa ulang
sebagai keluarga: self-store lewat helper generik,
assign sibling lewat slot Arena `try_get_mut`/Map
`get_mut`/elemen hasil `push`, tuple closure
`CAT0113`, generic method `CAT0002`, saturasi claim
kedalaman >64, perf depth belum linear. Audit
claim/provenance/dispatch/Default/Show implisit
diperluas ke bentuk yang belum terdaftar (di bawah);
tidak ditemukan keluarga invokasi implisit baru yang
lolos. Satu residual false-reject ditutup exact:
self-store lewat helper generik. Tidak ada keputusan
belum ratifikasi yang diputuskan sepihak; tidak ada
sintaks/entri/status baru. Brief uji keras Koda
compile/runtime/binary materi publik disiapkan
terpisah untuk koordinator (tidak dikirim lane ini,
tidak masuk repo).

## RED terbukti dan akar

`stash_generic(make(ref self.xs), ref mut self.fs)`
di `arm` ditolak `CAT0202` di basis (dua error:
borrow conflict di pembuatan `ref mut self.fs` dan
pair-check provenance), padahal bentuk polosnya
exact sejak integrasi44, dan signature generiknya
sama-sama `storeEffectsProven` dengan satu store
effect. Bentuk `alloc` Arena generik sama-sama
ditolak; helper generik noop pun ditolak borrow
conflict-nya saja. Bentuk forwarding self-store
(`stash_forward(make(ref self.xs), ref mut self.fs)`)
ditolak pair-check di basis untuk helper polos
maupun generik — residual terpisah, tidak ditutup
lane ini. Akarnya dua lapis,
keduanya ejaan generik yang tidak menamai `fn`:

1. Guard argumen kontainer dijaga dengan ejaan
   parameter `ref mut Vec[T]`. Kandidat guard yang
   diakuisisi untuk argumen itu hanya dipisah
   tempat/guard bila tipe carrier-nya mengandung
   `fn` (`viewPlaceToken`); ejaan `Vec[T]` tidak
   menamainya, jadi semua kandidat naik menjadi
   `ref mut` owner utuh dan store yang exact
   konflik dengan dirinya sendiri. Perbaikan:
   guard memakai tipe aktual argumen bila ejaan
   parameter tidak menamai elemen `fn` yang dibawa
   argumen (`ref mut Vec[fn]`), dan pemisahan
   tempat/guard membaca tipe aktual sumber juga,
   bukan hanya ejaan carrier.
2. Recheck instansiasi pair-check memeriksa badan
   helper generik dengan `T`/`Vec[T]` masih generik,
   jadi `makers.push(m)` tidak pernah mengambil
   jalur stored-sibling yang diambil push helper
   polos. Perbaikan: recheck instansiasi (claim dan
   provenance) membaca ejaan generik sebagai tipe
   terinstansiasi konkret — `typeOfExpr`, tipe
   parameter/receiver di `checkFnDecl`, dan tipe
   parameter/receiver di situs panggilan
   disubstitusi bindings recheck. Cek definisi tidak
   membawa bindings dan tetap generik untuk semua
   instansiasi.

Pasangan berbahaya tetap `CAT0202`: helper generik
yang menumbuhkan sibling sebelum call terakhir
closure tersimpan, dan sibling tumbuh di caller
sebelum call terakhir. Helper generik yang pop
elemen tersimpan lalu men-drop-nya tanpa dipanggil
exact (closure mati tanpa call, sibling tidak
berubah selagi hidup). Bentuk exact debug dan
release: push generik dan `alloc` Arena generik di
`arm`, call closure tersimpan lalu sibling tumbuh
(`revise_i46_generic_self_store_native`, output
`7/65/65`).

## Tertutup / bukan RED (terprobe di basis)

- Invokasi implisit claim: `println`/`print` nilai
  Show manual/derive ditolak `CAT0101` bertutor
  `value.show()`; compound `+=` bentuk shape
  ditolak numerik; unary `-bag`/index custom/
  bitwise/shift custom ditolak bernama; `%` custom
  ditolak integer (operator rem tidak ada di
  permukaan, walau peta event claim menamainya).
- Show/Hash/Equal/Default tersintesis bersarang:
  choice derive Show (termasuk generik), shape
  generik derive Show/Default/Hash, derive Default
  field `Array`/generik bersarang, f-string
  `ref`/`ref mut`, elemen index, scan Set, pick
  payload, multi-part f-string — semua `CAT0202`
  di samping handle hidup. Kontainer sebagai kunci
  (`Maybe`/`Vec`/`Array`/`Result`/tuple) dan
  perbandingan kontainer ditolak `CAT0109`/`CAT0101`
  bernama; Show `Set`/`Map`/`Queue` tidak ada
  `CAT0109`; derive Show/Default/Hash field `fn`
  ditolak `CAT0109`; `@derive(Clone)` ditolak
  bernama, `clone()` manual tertolak `CAT0202` di
  samping handle seperti dispatch biasa.
- Operator sub/mul/div/compare/neq dan inherent
  `add`, equal generik bound, insert generik bound
  Hash+Equal, Show generik bound, Default bound
  `Array`: `CAT0202`. Hasil operator/Default yang
  berupa claimer lalu dipanggil di samping handle:
  `CAT0202`.
- Workspace impor `share`: derive Show impor,
  derive Hash/Equal impor di insert, dan operator
  equal impor di samping handle modul asal:
  `CAT0202` di situs importer. Parity
  `check`/`validate`/`llvm`/`build` untuk bentuk
  derive Show choice: keempatnya menolak `CAT0202`
  yang sama.
- Saturasi claim: rantai helper 10/60/70/100/200
  lapis, rekursi, dan mutual recursion yang
  meng-claim di samping handle hidup semua
  `CAT0202` di basis (konservatif, bukan lolos).
- Residual yang tetap: assign sibling lewat slot
  Arena `try_get_mut`/Pool `try_get_mut`/Map
  `get_mut` (`Cannot drop slot…`, guard retarget ke
  binding payload yang mati di akhir pick) dan
  assign sibling ke elemen hasil `push`/`try_push`
  (harmless growth store belum terlacak) tetap
  `CAT0202` false-reject konservatif; tuple closure
  tersemat `CAT0113` dan generic method `CAT0002`
  tetap staged bernama; perf depth belum linear
  (lane perf terpisah).

## Fixture

Native exact debug+release:
`revise_i46_generic_self_store_native` (push dan
Arena alloc generik). Bad `CAT0202`:
`revise_bad_i46_generic_self_store_grow_call`,
`revise_bad_i46_generic_self_store_grow_first`.

## Gate

- Frontend suite penuh: `[frontend/pass] 1786
  counted cases` rc 0 (1783 basis + 3 lane ini).
- Fixture native exact debug dan `--release`:
  stdout `7/65/65` persis, rc 0; kedua fixture bad
  `CAT0202` di frontend suite.
- Probe pembanding basis vs lane ini atas seluruh
  berkas probe audit (claim/provenance/dispatch/
  Default/Show implisit, residual, saturasi): hanya
  bentuk self-store generik exact di atas yang
  berubah rc 1 → 0; tidak ada bentuk berbahaya yang
  membuka.
- Empat TU ownership yang berubah dikompilasi
  `-O3` clang 18.1.3: rc 0, 0 warning. Binary uji
  lane ini dilink dari object basis integrasi45
  plus empat TU itu (build produk penuh dari nol
  tidak selesai di mesin berbagi lane ini; union
  wajib rebuild penuh sebelum merge, seperti biasa).

## Residual jujur

- Assign sibling Arena/Map/push di atas tetap
  false-reject; akar guard payload pick belum
  ditutup lane ini. Forwarding self-store polos/
  generik juga tetap false-reject pair-check.
- Perf belum linear; saturasi claim >64 tetap
  konservatif.
