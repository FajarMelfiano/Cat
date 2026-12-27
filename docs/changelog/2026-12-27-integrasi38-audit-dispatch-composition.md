# Integrasi38 audit: komposisi dispatch, bound-return, kedalaman claim — 27 Des 2026

Lane audit di atas basis integrasi37 `ffca3e17`
(tree `53753457`). Probe RED dulu: 159 probe gaya
pemakai nyata (dispatch tersimpan/generik/contract/
impor/nested/kontainer, provenance `fn`, `Set[fn]`
opsi B semua jalur kunci, parity
check/build/validate/llvm). Empat keluarga bentuk
lolos `check`/`build`/`validate`/`llvm` di basis
lalu panic runtime `static value was already taken`
(exit 134). Semuanya ditutup di akarnya; pasangan
legal tetap exact. Tidak ada keputusan desain baru,
tidak ada entri/status sintaks baru, tidak ada label
G2 baru.

## Celah terbukti

- Helper yang mengambil dispatch dan claimer
  sekaligus (`call_with(g, f)` mengembalikan `g(f)`)
  dipanggil dari closure lain di samping handle
  hidup Pool yang sama, termasuk bentuk generik,
  method, field-param, maker, dan impor. Panggilan
  langsung di samping handle sudah ditolak di basis.
- Forwarder tersimpan (`|g, f| call_with(g, f)`)
  dipanggil dengan dispatch + claimer dari closure
  lain.
- Bound dispatch yang mengembalikan dispatch
  closure (atau holder berfield dispatch), lalu
  dipanggil dengan claimer dari closure lain.
- Maker impor yang mengembalikan dispatch closure
  (langsung, terikat lokal, lewat Map, lewat holder):
  summary ekspornya `unknown`, bukan exact, dan
  unknown itu tidak menstamp token di importer.
- Claim bersarang 17 panggilan closure/maker dalam:
  cap kedalaman summary 16 membuang claim-nya
  diam-diam.

Akar bersama: komposisi summary berhenti di
argumen invokasi. Dependency tercatat membawa
argumen invokasi dalam namespace input callee yang
tidak pernah disubstitusi input aktual; seed
parameter di dalam argumen invokasi tidak pernah
disubstitusi argumen call pemiliknya; term dispatch
tidak mencatat argumen invokasi hasil dispatch-nya;
summary efek ekspor tidak membawa argumen invokasi
dependency parameter (termasuk invokasi tanpa
argumen `f()`), sehingga summary maker impor jadi
unknown; dan kedalaman claim di atas cap dibuang
alih-alih disaturasi.

## Perbaikan

- `applyClaimSummary` mensubstitusi argumen
  invokasi tercatat dengan input aktual sebelum
  mengomposisikannya dengan call dependency aktual.
- `applyClaimCallDeps` mensubstitusi seed parameter
  di dalam argumen invokasi dengan argumen call
  aktual pemilik seed.
- `DispatchTerm` membawa `callArgs`: term yang
  dihasilkan panggilan closure atas hasil dispatch
  mencatat argumen invokasinya, dan resolusi
  mengomposisikan call dependency nilai kembalian
  implementasi dengan argumen itu (termasuk
  subvalue `resultPath` holder). Resolusi juga tidak
  lagi membuang `callDeps` summary.
- `ClaimEffectSummary` membawa `paramArgs` per
  dependency parameter (satu entri per invokasi,
  termasuk invokasi tanpa argumen): walk ekspor
  mencatatnya, importer (event summary, cek efek,
  `eventFromEffects`) mengomposisikannya. Summary
  maker impor yang mengembalikan dispatch kini
  exact, bukan unknown.
- Kedalaman claim saturasi di cap 16, tidak pernah
  dibuang: claim lebih dalam tercatat di cap.
  Konservatif hanya untuk invokasi parsial di
  samping handle hidup tepat di cap.

## Bukti fixture

Semua fixture bad di bawah lolos `check` di basis
(RED terverifikasi, bentuk pertama/ketiga/kelima
juga parity check/build/validate/llvm lolos lalu
run panic 134) dan sekarang `CAT0202`; pasangan
legalnya tetap lolos check dan run exact
debug+release (output `12`):

- `revise_bad_static_claim_dispatch_param_helper`,
  `revise_bad_static_claim_stored_forwarder`,
  `revise_bad_static_claim_bound_returns_dispatch`,
  `revise_bad_static_claim_bound_returns_holder_dispatch`,
  `revise_bad_static_claim_deep_nested_closure`.
- `revise_bad_static_claim_imported_maker_dispatch`,
  `revise_bad_static_claim_imported_call_with`.
- `revise_static_claim_dispatch_composition_legal_native`.

Probe lain tertutup di basis: dispatch tersimpan
Map/Queue/Maybe/choice/Array/Span/nested
Vec/Anchor/shape generik/method/scan/f-string/
rekursi/mutual/generic-id/maker-return/Set-wrapper
scan, provenance `fn` lewat Map/Queue/Maybe/
choice/Array/Anchor/Box/generic-id/Set-wrapper/
bound-Str/method/contract/impor, dan `Set[fn]` opsi
B di semua jalur kunci (param/return/field/Vec/
Maybe/choice/Map-value/static/Array/Maybe/Vec/Map/
Anchor/Queue/shape-tanpa-derive/derive
Hash-saja/Equal-saja/choice-derive/bare/generic
tanpa bound/ref-param/ref-return/impor) semuanya
`CAT0202`/`CAT0109` bertutor atau ditolak bernama;
`Queue[fn]`/`Map[id, fn]`/wrapper identitas tetap
legal exact.

## Residual jujur

- Summary `unknown` yang tersisa dari bentuk lain
  tetap tidak menstamp token claim di importer;
  irisan ini membuat bentuk dispatch di atas exact,
  bukan mengubah kebijakan unknown secara umum.
- Saturasi kedalaman: invokasi parsial tepat di cap
  di samping handle hidup bisa tertolak konservatif;
  invokasi penuh dan Pool lain tetap exact.
- Bukti irisan ini probe + fixture + gate di bawah,
  bukan bukti formal.

## Gate

- Build produk Release LLVM SDK 23.1.3
  (`~/workspace/tools/LLVM-23.1.3-Linux-X64/bin/clang++`,
  bukan clang sistem): 0 warning.
- Frontend penuh: 1654 counted cases lolos.
- CTest relevan 9/9 lolos: mir-analysis, driver-fs,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate,
  native-direct-integration,
  native-direct-lld-integration,
  native-direct-sweep. Indeks
  `docs/changelog/README.md` tidak diedit tangan
  (digenerate ulang oleh proses integrasi), dan
  lampiran sintaks tidak disentuh.
