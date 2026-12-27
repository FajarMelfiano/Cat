# Integrasi39 audit: branch-return maker, helper-of-helper, unknown, saturasi — 27 Des 2026

Lane audit di atas basis integrasi38 `1af9e2aa`
(tree `ef752eb2`). Probe RED dulu: 93 probe gaya
pemakai nyata (komposisi dispatch bertingkat,
branch/pick-return maker, merge dispatch/param,
provenance view, tuple closure staged, saturasi
kedalaman, parity check/build/validate/llvm).
Tiga keluarga bentuk lolos
`check`/`build`/`validate`/`llvm` di basis lalu
panic runtime `static value was already taken`
(exit 134). Semuanya ditutup di akarnya; pasangan
legal tetap exact. Tidak ada keputusan desain baru,
tidak ada entri/status sintaks baru, tidak ada label
G2 baru. Span contract dispatch generik tidak
diputuskan di lane ini dan tetap konservatif
`CAT0202` seperti residual integrasi38.

## Celah terbukti

- Maker yang mengembalikan closure pengklaim dari
  cabang statement-`if`/`pick` dan closure polos di
  fallthrough (`if flag { return || claim_len() }`
  lalu `return || 7`), termasuk bentuk method,
  generik, holder, Vec, dispatch, dan merge dengan
  bound dispatch/parameter. Return di cabang yang
  sama untuk nilai scalar sudah tertolak di basis.
- Helper-of-helper (`call_with2(g, f)` meneruskan
  ke `call_with(g, f)`) dipanggil dari closure lain
  di samping handle hidup Pool yang sama, termasuk
  bentuk generik, stored forwarder, maker, dan
  impor. Panggilan langsung di samping handle sudah
  ditolak di basis.
- Closure bersarang 70 dalam dipanggil penuh di
  samping handle hidup: walk summary berhenti di
  kedalaman rekursi 64 dan claim-nya hilang.
- Pasangan legal yang tertolak konservatif di
  basis: invokasi parsial 16 dari 20 closure
  bersarang di samping handle hidup (saturasi cap
  16), dan closure tail cabang/loop/scope yang
  dibuang dan tidak pernah dipanggil.

Akar bersama: statement `if`/`pick` terparse
sebagai expression statement, dan walk summary
hanya mewalk cabangnya untuk store dengan returns
dibuang, sehingga `return` eksplisit di cabang
tidak pernah tercatat sebagai return fungsi;
sebaliknya tail loop/scope tercatat sebagai return
padahal nilainya dibuang. Komposisi summary
membuang argumen invokasi tercatat ketika actual
adalah seed parameter itu sendiri, di algebra
lokal maupun walk ekspor. Summary `unknown`,
dispatch belum teresolusi, dan dependensi simbolik
menghapus root claim yang sudah terbukti di sisi
lain merge, di env, di record binding, dan di
stamp. Cap kedalaman claim 16 dan cap rekursi
walk 64 membuat bentuk dalam yang sah tertolak
atau claim dalam hilang.

## Perbaikan

- `claimEnvBlock` mewalk cabang statement-`if`/
  `pick` ke `returns` yang sama (tail cabang bukan
  return), dan tail blok bersarang/scope/loop/
  scan/try/pick tidak lagi tercatat sebagai return
  fungsi; hanya tail badan fungsi/closure dan
  `return` eksplisit yang tercatat.
- `applyClaimSummary` dan walk ekspor
  (`eventFromEffects`) mencatat argumen invokasi
  tersubstitusi pada dependensi identitas seed
  parameter, sehingga helper-of-helper lokal dan
  impor mengomposisi dispatch dengan claimer yang
  benar-benar diserahkan.
- Root claim terbukti tetap distamp dan terkomposisi
  walau summary `unknown`, dispatch belum
  teresolusi, atau dependensi simbolik ikut merge:
  env, record binding/place, resolusi dispatch,
  `viewClaimsIn`, dan token event mempertahankan
  bagian terbukti di bawah flag unknown, bukan
  menghapusnya.
- Cap kedalaman claim 16 menjadi 64 (saturasi,
  tidak pernah dibuang) dan cap rekursi walk
  summary/event/store/env serta kunci summary
  64/32 menjadi 512, melewati batas nesting parser
  256. Loop kedalaman `applyClaimSummary` melewati
  kedalaman tanpa dependensi.

## Bukti fixture

Semua fixture bad di bawah lolos `check` di basis
(RED terverifikasi; tiga bentuk pertama juga parity
check/build/validate/llvm lolos lalu run panic 134)
dan sekarang `CAT0202`; pasangan legalnya tetap
lolos check dan run exact debug+release (output
`12`):

- `revise_bad_static_claim_branch_return_maker`,
  `revise_bad_static_claim_pick_return_maker`,
  `revise_bad_static_claim_helper_of_helper`,
  `revise_bad_static_claim_merge_dispatch_maker`,
  `revise_bad_static_claim_imported_helper_of_helper`.
- `revise_static_claim_branch_return_legal_native`:
  branch-return maker dan helper-of-helper di
  samping Pool lain, tail cabang/loop/scope yang
  dibuang di samping Pool yang sama, tuple closure
  pengklaim sederhana, dan invokasi parsial 16
  dari 20 closure bersarang di samping handle
  hidup.
- Tuple closure staged tidak punya bypass yang
  terbukti: dispatch closure di field tuple tetap
  `CAT0111` (`revise_bad_tuple_dispatch_closure`),
  tuple closure di shape/Vec/Maybe tetap `CAT0113`,
  tuple pengklaim sederhana destructure/proyeksi
  tetap exact dan tertolak `CAT0202` di samping
  handle yang sama.

Probe lain tertutup di basis atau sesudah
perbaikan: bound dispatch bertingkat, forwarder
field/Vec, contract method dispatch+claimer,
generic bound dispatch, branch/pick dispatch,
capture Vec, maker capture dispatch, provenance
view branch-return, dan merge param/dispatch
langsung/luar/Vec.

## Residual jujur

- Saturasi kedalaman: invokasi parsial tepat di
  cap 64 di samping handle hidup masih bisa
  tertolak konservatif bila claim lebih dalam
  (terbukti 70 dalam, invokasi 64); invokasi penuh
  tetap `CAT0202` dan invokasi parsial di bawah
  cap exact.
- Summary `unknown` tanpa root terbukti tetap
  tidak menstamp token claim; irisan ini
  mempertahankan root terbukti di bawah unknown,
  bukan mengubah kebijakan unknown secara umum.
- Span contract dispatch generik tetap keputusan
  pemilik bahasa (residual integrasi38), tidak
  diputuskan di sini.
- Bukti irisan ini probe + fixture + gate di
  bawah, bukan bukti formal.

## Gate

- Build produk Release LLVM SDK 23.1.3
  (`~/workspace/tools/LLVM-23.1.3-Linux-X64/bin/clang++`,
  bukan clang sistem; `libzstd.a`/`libxml2.a` dari
  `~/workspace/tools/{zstd,xml2}-dev/root` karena
  paket apt hilang dari VM): 0 warning.
- Frontend penuh: 1665 counted cases lolos.
- CTest relevan 9/9 lolos: mir-analysis, driver-fs,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate,
  native-direct-integration,
  native-direct-lld-integration,
  native-direct-sweep. Indeks
  `docs/changelog/README.md` tidak diedit tangan
  (digenerate ulang oleh proses integrasi), dan
  lampiran sintaks tidak disentuh.
