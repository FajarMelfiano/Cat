# Integrasi37 audit: dispatch closure tersimpan dan helper generik — 27 Des 2026

Lane audit di atas basis integrasi36 `b0dbd425`.
Probe RED dulu: komposisi summary dispatch yang
ditutup integrasi36 ternyata masih bocor lewat dua
keluarga bentuk gaya pemakai nyata — dispatch
closure yang disimpan sebagai nilai, dan helper
generik yang memanggil argumennya di dalam closure.
Semuanya lolos `check`/`build`/`validate`/`llvm`
di basis lalu panic runtime `static value was
already taken` (exit 134). Ditutup di akarnya;
pasangan legal tetap exact. Tidak ada keputusan
desain baru, tidak ada entri/status sintaks baru,
tidak ada label G2 baru. Gesekan Snake belum
masuk dan tidak dikarang di sini.

## Celah terbukti

- Dispatch closure tersimpan sebagai nilai
  (`val g = |f| apply(f)`, field shape, elemen
  Vec/Array/Anchor, field shape generik) lalu
  dipanggil dengan closure claimer dari closure
  lain di samping handle hidup Pool yang sama:
  `val outer = || g(|| claim_len())`. Panggilan
  langsung `g(|| claim_len())` di samping handle
  sudah ditolak di basis; lewat `outer` lolos.
- Maker yang menangkap parameter dispatch closure
  dan mengembalikan closure yang menyerahkan
  claimer kepadanya (`make(|f| apply(f))`), lokal
  maupun impor.
- Helper generik yang memanggil argumennya di
  dalam closure: `val outer = || gapply(|| claim_len())`
  dengan `fn gapply[T](f: fn() -> T) -> T`, juga
  bentuk maker dan return carrier `Maybe[T]`.
  Panggilan langsung di samping handle dan helper
  non-generik di dalam closure sudah ditolak di
  basis; impor generik juga sudah ditolak.

Akar bersama ada dua. Pertama, dependency
placeholder milik parameter closure itu sendiri
tetap ditandai `identityPlaceholder` pada summary
closure konkret, sehingga komposisi di situs call
mencatatnya ulang sebagai invokasi parameter tak
dikenal alih-alih mengomposisikannya dengan
argumen aktual; dependency itu lalu ter-route
menjadi `paramDeps` simbolik yang tidak pernah
terkomposisi. Kedua, event summary callee lokal
dibuang oleh early-return `viewReturnSourceProven`:
return generik terbukti di deklarasi, tetapi
instansiasi scalar/carrier-nya claim lewat
memanggil argumen, dan event kosong itu hilang
di dalam summary closure.

## Perbaikan

- Routing placeholder closure menjadi satu
  operasi aljabar bersama
  `routeClosureClaimDeps` di
  `claim_summary.cpp`, dipakai checker lokal dan
  walk ekspor workspace (sebelumnya dua salinan
  loop yang sama). Dependency milik parameter
  closure sendiri terikat ke `callDeps` dengan
  `identityPlaceholder` dibersihkan: memanggil
  closure konkret ini mengomposisikan dependency
  dengan argumen aktual, persis seperti memanggil
  helper bernama. Parameter tangkapan dari
  namespace melingkupi tetap `paramDeps` dengan
  placeholder utuh sampai namespace pemiliknya
  mengomposisikannya.
- Early-return event kosong untuk return view
  terbukti dibatasi ke callee non-lokal (impor,
  yang claim-nya distempel token). Callee lokal
  selalu mengomposisikan event summary-nya,
  termasuk helper generik pada instansiasi
  scalar/carrier.

## Bukti fixture

Semua fixture bad di bawah lolos `check` di basis
(RED terverifikasi; bentuk lokal, field, Vec,
generik, dan maker juga build+run panic 134) dan
sekarang `CAT0202`; pasangan legalnya tetap lolos
check dan run exact debug+release (output `7`):

- `revise_bad_static_claim_stored_dispatch_local`,
  `revise_bad_static_claim_stored_dispatch_field`,
  `revise_bad_static_claim_stored_dispatch_vec`,
  `revise_bad_static_claim_generic_apply_closure`,
  `revise_bad_static_claim_maker_capture_dispatch`,
  `revise_static_claim_stored_dispatch_legal`.
- `revise_bad_static_claim_imported_maker_capture_dispatch`.

Probe langsung ±60 bentuk (lokal + impor:
dispatch tersimpan di shape/Vec/Array/Anchor/
shape generik/Maybe/choice/Queue, method dan
bound dispatch, helper generik/method/maker,
provenance Str lewat dispatch tersimpan dan
bound) semuanya `CAT0202` atau ditolak bernama
sesudah perbaikan; yang tetap lolos hanya
double-`take()` sekuensial tanpa handle hidup,
yang panic-nya memang perilaku terdefinisi
`take()` kedua, bukan celah. Parity
check/build/validate/llvm atas bentuk pertama
semuanya menolak.

## Residual jujur

- Tuple berisi `fn` ditolak bernama `CAT0111`
  (staged), generic method ditolak bernama;
  keduanya bukan celah claim.
- Bukti irisan ini probe + fixture + gate di
  bawah, bukan bukti formal.

## Gate

- Build produk Release LLVM SDK 23.1.3
  (`~/workspace/tools/LLVM-23.1.3-Linux-X64/bin/clang++`,
  bukan clang sistem): 0 warning.
- Frontend penuh: 1639 counted cases lolos
  (1632 basis + 7 fixture lane ini).
- CTest relevan 9/9 lolos: mir-analysis,
  driver-fs, syntax-form-inventory,
  frontend-inventory-audit, diagnostic-quality,
  property-fuzz-gate, native-direct-integration,
  native-direct-lld-integration,
  native-direct-sweep. Indeks
  `docs/changelog/README.md` tidak diedit tangan
  (digenerate ulang oleh proses integrasi), dan
  lampiran sintaks tidak disentuh.
