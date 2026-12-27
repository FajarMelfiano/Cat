# Integrasi42 audit: store dispatch generik, Span field, nilai generik — 27 Des 2026

Lane audit di atas basis integrasi41 `1003401d`
(tree `8caa2552`). Probe RED dulu, gaya pemakai
nyata: bukti Span contract `ref mut Span[T]`
(loop/scan/scope/pick/closure/tuple/reassign),
store lewat Span/dispatch/claim/provenance `fn`
implisit, `Set[fn]` opsi B (generik/alias/Maybe/
tuple/derive/manual wrapper), koleksi, Arena/Pool,
foreign `as_c_str`, CLI trust boundary dan progress
6/6 sebelum Completed, numerik. Tiga keluarga
celah terbukti eksekusi di basis; semuanya ditutup
di akarnya, pasangan legal tetap exact
debug+release. Tidak ada keputusan desain baru,
tidak ada entri/status sintaks baru, tidak ada
label G2 baru.

## Celah terbukti

- Store claimer lewat Span binding dari field
  (`var v = self.fs.span()` lalu `v[0] = f`,
  termasuk field bersarang dan helper atas
  `bag.fs`) lolos check/build/validate/llvm lalu
  panic `already taken` di samping handle hidup.
  Provenance bentuk yang sama sudah tertolak.
  Akarnya: alias view di claim env hanya mencatat
  root tempat sumbernya, jadi summary mendarat di
  `[]` milik `self`, bukan `.fs[]` yang dibaca
  ekstraksi lewat field.
- Store lewat bound dispatch generik
  (`fn go[T](t: ref mut T, f) with T: Sink { t.put(f) }`,
  konkret/generik, direct/push/Span, argumen
  kontainer, bentuk impor `share`) kehilangan
  guard claim dan provenance: claimer panic
  `already taken` di samping handle hidup, closure
  provenance membaca owner sesudah mutasi. Akarnya
  dua lapis yang sama-sama tidak menamai receiver
  generik sebagai tempat store: claim env tidak
  punya summary terbukti untuk contract dispatch,
  dan equation store-effect sema hanya menerima
  target `ref mut` yang nominal mengandung `fn`,
  padahal `ref mut T` bisa shape berfield closure
  saat instansiasi.
- Nilai bertipe generik yang disimpan/dikembalikan
  di dalam kontainer (`bag.f = f` dan `fs[0] = f`
  dengan `f: T`, maker `Bag[T]`/`Vec[T]`/`Maybe[T]`
  dari parameternya, shape-init/array/choice
  payload generik) kehilangan summary claim:
  ekstraksi lalu panggilan di samping handle hidup
  panic `already taken`. Store `push` bentuk yang
  sama sudah tertolak. Akarnya: gerbang summary
  hanya melihat `fn` konkret di tipe, bukan
  parameter generik di argumen tipe.
- Parity cetak float: NaN yang sama tercetak
  `-nan` debug dan `nan` release (bit tanda NaN
  hardware sesudah cast vs hasil fold). Print/Show
  sekarang menormalkan setiap NaN ke satu quiet
  NaN positif sebelum format.

## Perbaikan

- Alias view claim env mencatat tempat
  `(root, path)` penuh; store lewat view
  mendaratkan summary di path sumbernya ditambah
  path store.
- Bound dispatch tanpa summary store terbukti
  meng-union summary setiap argumen may-carry ke
  setiap tempat target mutable (receiver dan
  argumen `ref mut`) di tempat itu sendiri;
  ekstraksi subnilai membaca claim di atas tempat
  secara konservatif, kecuali refinement elemen
  literal `[]` ke `[]0` yang tetap milik
  `claimSummaryAtElement` (propagasi itu membuat
  claim elemen masa depan terbaca sudah dipegang
  di recheck badan dan menolak bentuk legal di
  samping Pool berbeda). Equation sema menerima
  target generik `ref mut` sebagai tempat store
  forwarding.
- Predikat `typeMayCarryClaim` (fn-deep atau
  parameter generik di argumen tipe) menggantikan
  gerbang fn-konkret di binding/return/store/
  konstruktor summary claim.

## Bukti fixture

Semua fixture bad di bawah RED terverifikasi di
basis dan sekarang tertolak `CAT0202` di
check/validate/llvm; pasangan legalnya lolos
check dan run exact debug+release (output
`1 4 0 0 nan nan`):

- `revise_bad_static_claim_method_span_field_store`,
  `revise_bad_static_claim_generic_dispatch_store`,
  `revise_bad_span_fn_generic_dispatch_store`,
  `revise_bad_static_claim_generic_assign_store`,
  `revise_bad_static_claim_generic_maker_container`.
- `revise_dispatch_store_legal_native`: store
  dispatch generik + Span field menjaga sumber
  sampai panggilan terakhir kontainer lalu lepas,
  maker generik claim sekali, NaN kanonis.

Probe lain tertutup di basis: bukti Span contract
semua bentuk cabang/loop/scan/scope/shadow,
`Set[fn]`/`Map[fn,V]` langsung/generik/Maybe/
tuple/Array/derive (wrapper manual Hash/Equal
adalah identitas eksplisit pemakai, sesuai opsi
B), aliasing dua `ref mut`, move/drop, reset
Arena/Pool di bawah view hidup, mutasi koleksi
saat scan/get_mut, `as_c_str` escape/mutasi owner,
output build menimpa source/symlink/hardlink,
entry `claw.toml` escape, clean/fmt symlink,
progress project 6/6 dan jalur gagal tanpa klaim
penuh, overflow/shift/diversi panic sama di kedua
mode. Panic `take()` kedua langsung dan Id basi
sesudah reset adalah semantik runtime teratifikasi,
bukan celah.

## Residual jujur

- Store bound dispatch konservatif: implementasi
  yang tidak menyimpan tetap menjaga receiver
  sampai penggunaan terakhirnya; spesialisasi
  eksak per instansiasi tidak ditambahkan di lane
  ini.
- Saturasi kedalaman claim dan kebijakan summary
  `unknown` tanpa root terbukti tidak berubah
  (residual integrasi39/40).
- Bukti irisan ini probe + fixture + gate di
  bawah, bukan bukti formal.

## Gate

- Build produk Release LLVM SDK 23.1.3 dan build
  no-LLVM frontend-only: 0 warning.
- Frontend penuh: 1714 counted cases lolos.
- CTest relevan: mir-analysis, syntax-form-
  inventory, frontend-inventory-audit,
  diagnostic-quality lolos; native-direct runner
  lolos dijalankan langsung (timeout ctest 240
  detik terlampaui di mesin berbagi, bukan
  kegagalan assert).
- File C++ berubah dicek `/usr/bin/clang++`
  18.1.3: bersih, kecuali
  `ownership_claims.cpp` yang menginstansiasi
  sized delete lama di `persistent_state_map.h`
  (kegagalan CI integrasi41 yang sama, koreksi
  unsized delete di PR #147 untuk union di atas
  head terkoreksi; dengan `-fsized-deallocation`
  file lane ini bersih di clang 18).
