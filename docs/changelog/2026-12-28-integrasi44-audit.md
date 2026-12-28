# Integrasi44 audit: invokasi implisit claim — 28 Des 2026

Lane audit adversarial di atas integrasi43
(`2ffbc40f`). Residual tercatat integrasi43
diperiksa ulang sebagai keluarga adversarial
(assign elemen/field/Span sibling, store sibling
lewat helper, store Span lokal/elemen field/
reassign, generic stash self-store di `arm`,
call-then-push lewat payload `get_mut`, saturasi
claim komposisi rekursif, alloc claimer di
samping handle lalu reset): semua bentuk
berbahaya yang terprobe tetap tertolak benar di
basis. Eksplorasi bebas keluarga dispatch/claim/
provenance menemukan keluarga baru yang lolos:
invokasi implisit. Probe RED terbukti eksekusi di
basis (`check`/`validate`/`llvm`/`build` lolos,
lalu panic `already taken` debug dan release),
lalu fix akar dan pasangan legal exact
debug+release. Tidak ada keputusan belum
ratifikasi yang diputuskan sepihak; tidak ada
sintaks/entri/status baru.

## RED terbukti dan akar

Implementasi yang meng-claim static Pool berjalan
tanpa event claim bila dipanggil implisit,
padahal panggilan eksplisit yang sama tertolak
`CAT0202` di samping handle hidup:

- Hash/Equal kunci Set/Map: `s.insert(t)`,
  `m.get(ref probe)`, `contains`, `remove`,
  `get_mut`, literal `set(...)`/`map{...}`, dan
  bentuk helper/metode/closure yang membungkusnya.
- Show: interpolasi f-string `f"{bag}"`, Show
  generik `render[T](x)`, Show `Vec[Bag]`, dan
  `@derive(Show)` yang menjalankan Show field
  (termasuk panggilan langsung `outer.show()`).
- Operator: `a + b`, `a - b`, `a == b`, `a < b`
  menjalankan implementasi add/sub/equal/compare.
- `@derive(Hash, Equal)` menjalankan Hash/Equal
  field saat insert.

Akarnya tiga lapis yang sama-sama hanya mengenal
panggilan eksplisit: event claim hanya
dikumpulkan dari `CallExpr` (builtin kontainer
dianggap tidak meng-claim, operator/f-string/
literal bukan `CallExpr`), ringkasan event/mayClaim
badan fungsi tidak memuat situs implisit sehingga
helper pembungkus terlihat tidak meng-claim, dan
implementasi derive/builtin tidak punya deklarasi
lokal yang ringkasannya bisa dibawa, jadi
resolusi dispatch-nya hilang. Provenance bentuk
yang sama sudah tertolak benar di basis (guard
menempel pada nilai carrier); yang hilang hanya
event claim di situsnya.

Fix: `implicitClaimEventSummaryIn` menamai tiap
situs implisit sebagai dispatch term effect yang
sama dengan panggilan eksplisitnya (operator,
Show f-string per tipe, Hash+Equal kunci
Set/Map literal dan builtin search/store,
show/hash/equal derive/builtin), kolektor
ringkasan event dan scan mayClaim memuatnya,
`checkImplicitClaimExpr` menolak root claim yang
bertabrakan dengan claim hidup di situsnya
persis seperti panggilan closure/dispatch, dan
resolusi dispatch mensintesis term field/elemen
untuk implementasi derive/builtin (shape/choice
derive, kontainer/tuple Show, skalar/teks terbukti
tidak meng-claim). Root tetap presisi per static:
Hash yang meng-claim Pool lain di samping handle
hidup tetap legal exact, begitu juga Show skalar
generik dan insert `Set[Int32]` di samping
handle.

## Tertutup / bukan RED (terprobe)

- Residual integrasi43 di atas: bentuk berbahaya
  assign/store/Span/generic-stash/call-then-push/
  alloc-reset semua `CAT0202` (atau kode staged
  bernama) di basis; bentuk legalnya tetap
  residual false-reject lane sebelah, tidak diubah
  di lane ini.
- Saturasi claim komposisi rekursif: wrap
  rekursif/mutual/generik/dispatch penuh dan
  parsial `CAT0202`. Satu bentuk parsial lewat
  dispatch rekursif sangat lambat di mesin berbagi
  (timeout probe 60 dtk dengan user time kecil);
  tidak terbukti hang dan tidak diubah lane ini.
- Dispatch return/second-arg/Span-arg, arm ke
  Queue/Maybe/choice/Anchor/Arena, transfer dan
  swap antar-kontainer, insert/remove/replace
  claimer, scan claimer, branch/tuple/Result
  claim: `CAT0202` di basis.
- Guard release call-then-push: panggilan kedua
  lewat helper/dispatch/alias/closure/indeks
  variabel/kondisional/loop/pop: `CAT0202`.
- Ref carrier invalidation lewat kontainer/Map/
  Maybe/tuple/generik/dispatch return ref:
  tertolak benar.
- Workspace: Token impor yang Hash-nya meng-claim
  Pool modul asal tertolak di situs insert
  importer sesudah fix; helper impor pembungkus
  insert/render di dalam closure yang dipanggil
  di samping handle tertolak di basis maupun
  sesudah fix.
- `Set[fn]`/`Map[fn,V]` opsi B, Span contract
  `ref mut Span[T]`, progress 6/6, provenance
  `fn` implisit, `as_c_str` Result: tidak diubah.

## Fixture

Bad `CAT0202` (semua RED `check` lolos di basis):
`revise_bad_static_claim_hash_insert`,
`..._hash_map_get`, `..._equal_insert`,
`..._show_fstring`, `..._add_operator`,
`..._equal_operator`, `..._compare_operator`,
`..._derive_show`, `..._derive_hash`,
`..._set_literal`, `..._helper_insert`,
`..._generic_show`, `..._closure_insert`,
`..._vec_show`. Legal exact debug+release:
`revise_implicit_dispatch_claim_legal_native`
(claim sekali tiap situs, Hash Pool lain di
samping handle, situs bebas-claim di samping
handle).

## Gate

- Build produk SDK LLVM 23.1.3: 0 warning.
  Produk clang sistem 18.1.3: 0 warning.
- Frontend suite penuh: `[frontend/pass] 1760
  counted cases` (1745 basis + 15 lane ini).
- Fixture legal exact debug+release; fixture bad
  `CAT0202` di frontend suite, dan parity
  `check`/`validate`/`llvm` terverifikasi untuk
  bentuk Hash/Show/operator/derive (basis lolos
  ketiganya, sesudah fix ketiganya menolak).

## Residual jujur

- False-reject konservatif residual integrasi43
  tidak diubah lane audit ini (assign
  elemen/field/Span sibling, store sibling lewat
  helper, store Span lokal/elemen field/reassign,
  generic stash self-store di `arm`,
  call-then-push lewat payload `get_mut`,
  saturasi claim komposisi rekursif, alloc
  claimer di samping handle lalu reset).
- Bentuk parsial dispatch rekursif yang lambat di
  atas belum terbukti hang di mesin tak berbagi.
- Perf belum linear (lane perf terpisah).
