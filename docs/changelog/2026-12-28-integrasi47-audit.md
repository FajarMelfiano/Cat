# Integrasi47 audit: guard self-store lolos lewat frame, return, dan move — 28 Des 2026

Lane audit adversarial di atas integrasi46
(`765f5bcf`, frontend 1786): claim/dispatch/Default
tersintesis/Map hybrid baru (collision,
remove+reinsert, get_mut alias, zero-size, closure
nilai, Hash konstan)/strip release, eksplorasi bebas.
144 probe nyata check+build+run. Tiga lubang
memory-safety satu keluarga terbukti dan ditutup:
guard self-store (closure tersimpan meminjam sibling
di root yang sama) hilang di tiga transfer. Map
hybrid, Default tersintesis, dispatch implisit
claim, dan strip release tidak ditemukan lubang
(daftar negatif di bawah). Tidak ada keputusan belum
ratifikasi yang diputuskan sepihak; tidak ada
sintaks/status baru.

## RED terbukti dan akar

Bentuk dasarnya exact sejak integrasi42:
`h.arm()` memasang closure yang meminjam `h.xs` ke
`h.fs`, dan mutasi `h.xs` sebelum panggilan terakhir
closure itu `CAT0202` di caller. Tiga transfer
kehilangan guard-nya, semuanya membaca buffer basi
(garbage, bukan 7) di basis:

1. Mutasi di frame penyimpan sendiri. `arm` memasang
   closure lalu `grow(ref mut self.xs)` di badan yang
   sama lolos check; caller memanggil `h.fs[0]()`
   sesudah realloc. Bentuk Map-value, field langsung,
   parameter bebas `h: ref mut Holder`, replace
   sibling, mutasi elemen, dan branch-return sesudah
   grow sama-sama lolos. Akarnya dua lapis: parameter
   (termasuk `self`) tidak punya `backendBindingKey`,
   jadi adopsi guard store ke tempat parameter
   dilewati diam-diam dan token tidak pernah ada di
   frame penyimpan; dan proof rilis guard membuktikan
   "tidak ada pemakaian slot sesudah pernyataan ini"
   hanya di frame ini, memperlakukan
   return/fallthrough sebagai kill. Untuk root
   parameter `ref mut` exit bukan kill: caller pemilik
   root dan boleh memanggil closure tersimpan sesudah
   frame kembali. Mutasi elemen/replace sibling di
   frame yang sama lolos lewat pengecualian
   carrier-authorizing di cek mutasi path: guard
   bertanda root parameter itu sendiri dianggap
   carrier yang mengizinkan store.
2. Builder return lewat method. `build()` yang
   meng-arm lokal lewat `h.arm()` lalu `return h`
   tidak membawa guard ke caller; `grow` sebelum
   panggilan lolos. Builder direct-push, helper
   `stash(ref mut h.fs, ...)`, generik, dan dispatch
   `go(ref mut h, ...)` semuanya sudah exact. Akarnya:
   forwarding store-effect di sema melewatkan receiver
   method implisit: ekspresi receiver `h` bertipe
   owned tanpa view kind, padahal parameter 0-nya
   `ref mut`, jadi equation lokal `h` tidak pernah
   menerima self-path `xs` dan ringkasan return
   `build` kosong.
3. Move whole-root ke binding baru. `var h2 = h`
   sesudah `h.arm()`, lalu `grow(ref mut h2.xs)` dan
   panggilan, lolos. Assign ke var lama, `Some(h)`,
   Map value, Arena, Vec pop, branch, dan pass-by-value
   semuanya sudah `CAT0202`. Akarnya: binding
   statement mengadopsi guard sesudah initializer
   dicek, dan mengonsumsi sumber membersihkan
   borrow aktifnya, jadi adopsi meng-clone kosong;
   clone yang ada pun tetap berakar di binding lama
   yang sudah moved-from. Mutasi root baru tidak
   konflik dengan apa pun.

## Perbaikan

1. Parameter `ref mut` mendapat kunci binding sintetis
   (`$param.binding.<nama>`) yang dibagi state
   parameter dan event liveness ident parameter
   tanpa kunci, jadi adopsi guard store ke tempat
   parameter berjalan seperti ke lokal. Proof flow
   (`carrierNoUseBeforeKill`) menerima `exitIsUse`:
   return/fallthrough dengan borrow hidup adalah
   pemakaian, bukan kill; phase-0/phase-1 memakainya
   hanya untuk root parameter `ref mut`. Kill slot
   yang sah tetap exact: penggantian whole-field
   (`self.fs = vec[|| 3]`) tercatat sebagai kill
   berpath di walker liveness dan guard lama di
   bawah path itu berakhir di store-nya (termasuk
   hanya di cabang yang mengganti; join meng-union
   guard cabang lain kembali); assign elemen
   (`fs[0] = ...`) dan `pop` tidak membunuh apa pun
   (elemen sibling bisa masih memegang closure
   ter-guard — varian pop-satu-dari-dua terbukti
   garbage di basis), jadi pop-lalu-grow di `arm`
   kini konservatif `CAT0202`. Cek mutasi path tidak
   lagi mengecualikan guard self-store bertanda root
   untuk mutasi sibling disjoint; store ke slot
   guard sendiri tetap sah. Parameter owned yang
   dikonsumsi di frame tetap exact (exit-nya drop,
   bukan escape).
2. Forwarding store-effect sema memperlakukan
   receiver method `ref mut` sebagai input `ref mut`
   implisit, sama seperti argumen eksplisit.
3. Binding statement dengan sumber ident mengadopsi
   guard sebelum initializer dikonsumsi, dan clone
   guard self-store whole-root (`var h2 = h`) berakar
   ulang ke binding baru — slot dan path ter-guard
   ejaannya sama — lewat pending token yang
   distempel identitasnya di `defineTrackedVar`.
   Sumber ekstraksi (`h.fs[0]`, hasil panggilan)
   tetap berakar lama.

Test pengunci: delapan fixture semantik
`revise_bad_i47_self_store_*` (arm Vec/Map,
branch-return, parameter bebas, return-builder,
move, mutasi elemen dan replace sibling di arm)
`CAT0202`, dan fixture native
`revise_i47_self_store_legal_native` exact
debug+release (call-then-grow caller, kill
whole-field di arm, move call-then-grow, builder
call-then-len, Map, parameter owned).

## Negatif terprobe (tanpa lubang)

- Claim/dispatch implisit: Hash/Equal claiming di
  semua operasi Map/Set (insert/get/contains/remove/
  get_mut/literal), derive Hash/Equal generik,
  Show container (Vec/Array/Maybe/Span/Result/
  derived choice/f-string/generic bound), operator
  Mul, closure claimer di nilai Map diekstrak lewat
  get/scan/get_mut/remove/duplikat-insert/maker —
  semua `CAT0202` di samping handle hidup; insert
  claimer tanpa panggilan exact.
- Default tersintesis: field Vec/Maybe/Map,
  `make[Vec[Bag]]`/`make[Maybe[Bag]]`,
  `Array[Maybe[Bag], 2]`, `Box[Vec[Bag]]`,
  `Wrap[Vec[Bag]]` di samping handle exact tanpa
  dispatch; `Box[Bag]`, `Wrap[Array[Bag, 1]]`
  `CAT0202`; Array nol dan field `fn` ditolak
  bernama. Multiplisitas dispatch (dua field Bag,
  `Array[Bag, 2]`, loop) panic `already taken`
  runtime — perilaku teratifikasi, bukan lubang:
  handle pertama sudah mati, sama seperti dua
  `Bag.default()` berurutan.
- Map hybrid: hash craft (0, max, beda tag saja,
  beda low saja, sama persis), remove tengah +
  reinsert + duplikat, remove-semua lalu insert di
  cap>0, churn diferensial LCG 3000 operasi Hash
  konstan melawan model Python (3362 baris identik
  debug+release), churn literal 3000 operasi debug
  exact (3458 baris), zero-size `Map[Unit, Unit]`/
  `Map[Int32, Empty]`/`Set[Empty]`, get_mut alias
  (insert/get_mut kedua/get/scan/helper alias di
  bawah get_mut hidup) semua `CAT0202`. Equal
  asimetris lewat closure memberi hasil sesuai
  implementasinya; invarian Hash/Equal adalah
  kontrak pemakai, bukan lubang memori.
- Strip release: binary release stripped (tanpa
  symtab/.comment), build-id dan eh_frame utuh,
  overflow/bounds panic release utuh, foreign `abs`
  exact release, churn Map release identik debug.

## Gate

Build produk clang 18.1.3 + LLVM SDK 23.1.3 rc=0.
Gate frontend penuh hijau: 1795 counted cases
(1786 basis + 8 fixture bad + 1 legal i47).
Fixture native legal exact debug dan release
(output 7/65/3/65/7/65/7/1/7/65/7/65 dua mode).
Churn literal Map release tidak selesai di lane ini
(compile sangat lambat, proses dihentikan manual);
churn loop Hash konstan release identik debug.
