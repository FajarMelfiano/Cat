# Integrasi35 audit: shape impor, scalar claimer, provenance holder — 27 Des 2026

Lane audit/parity di atas basis `cde3b8b9` (integrasi34
ter-rebase). Probe RED dulu, tiga kelompok celah
terbukti ditutup di akarnya, false-reject dicatat tanpa
dipaksakan. Tidak ada keputusan desain baru, tidak ada
entri/status sintaks baru, tidak ada label G2 baru.

Akar bersama ketiganya: nilai shape yang memegang
closure tidak terlihat oleh gate yang memutuskan —
ident shape di gate callable-only, summary closure
scalar yang kosong, kandidat provenance shape owned
yang known-empty, dan shape hasil maker impor yang
tipenya tidak diimpor namanya sehingga field-nya tidak
dikenal importer sama sekali.

## Celah terbukti 1: ident shape reader + kontainer claimer impor

Bentuk gaya pemakai nyata yang lolos `check` dan
`build` di basis, lalu panic runtime
`static value was already taken` (exit 134):

- `src.lib` mengekspor `Reader { reader: fn() -> USize }`,
  `make_reader(reader)`, `take_handle()`,
  `claim_len()` (claim `pool` yang sama), dan
  `evil(fs: Vec[fn() -> USize], r: Reader)` yang
  memanggil `fs[0]()` lalu `r.reader()` dengan kedua
  hasil hidup bersama.
- `main` mengambil handle, closure `reader` menangkap
  handle itu (`move || handle.len()`), membungkusnya
  jadi ident shape `r = make_reader(reader)`, dan
  memanggil `evil(fs, r)` dengan `fs` berisi closure
  claimer pool yang sama. Varian ident hasil branch
  (`chosen = if cond { r } else { r }`) juga lolos.

Akarnya `heldClaimRootsOf`: gerbang
`callableOnly = typeContainsFnDeep(type)` membuat
`mayHold` salah untuk setiap nilai fn-deep, dan
cabang `IdentExpr` hanya membaca guard token binding
bila `mayHold`. Ident shape yang closure-nya sudah
menangkap handle ter-take karena itu menyumbang nol
held root, sehingga pasangan simultanitas efek impor
(claim kontainer vs held shape) tidak pernah bertemu
root yang sama.

Perbaikannya membedakan dua token guard statis pada
binding fn-deep: token capture guard
(`captureSourceName` terisi — handle sudah ter-take
dan ditangkap closure) dan seed held-claim parameter
recheck/store effect (`heldClaimGuard`) adalah claim
yang sudah dipegang, sedangkan token kandidat closure
claimer adalah claim masa depan saat dipanggil dan
tetap tidak dihitung held, jadi satu claim sah lewat
closure claimer dan bentuk sequential tidak ikut
tertolak. Root held tetap root capture persis: reader
pool lain di samping claimer tetap sah exact.

## Celah terbukti 2: closure claimer return scalar

Closure yang claim static Pool saat dipanggil tetapi
mengembalikan scalar summary-nya kosong, di lokal
maupun ekspor workspace: `val f = || claim_len()`
dipanggil di samping handle hidup lolos check/build
lalu panic `already taken`. Sama untuk badan blok
yang take lalu return length, parameter `fn`, elemen
`Vec[fn]`, dan shape `Claimer { f }` lokal maupun
impor lewat maker. Named `claim_len()` langsung di
samping handle sudah tertangkap recheck; lubangnya
persis summary closure.

Perbaikannya di algebra summary kedua jalur:

- Summary closure menyatukan claim event badannya
  pada depth 1 apa pun tipe return-nya (ekspresi dan
  blok, termasuk statement claim yang dibuang);
  nested closure tidak diwalk — claim-nya milik
  summary-nya sendiri, maker yang mengembalikan
  claimer tetap claim pada depth 2. Di workspace,
  sink root claim per level suppress menjaga claim
  nested closure tidak bocor ke outer.
- Root claim konkret per deklarasi lokal
  (`fnClaimRoots`, fixpoint bersama `fnMayClaim` dan
  summary maker dalam dua ronde) membuat event call
  lokal menamai root-nya, bukan hanya boolean
  may-claim.
- Memanggil closure value yang summary-nya menamai
  root depth 1 sementara binding lain masih memegang
  root itu adalah `CAT0202` di call itu, apa pun
  return-nya; root yang dipegang callee sendiri
  (reader mengembalikan view handle tangkapannya)
  bukan claim baru, dan claim sequential sesudah
  last use handle tetap lolos compile dengan panic
  take-once yang sama seperti claim named sequential.

## Celah terbukti 3: provenance ident shape holder impor

`evil_holder(h, ref mut text)` impor — callee
mengubah `text` lalu memanggil `h.f()`, closure di
shape `h` meminjam `text` — lolos check/build dan
membaca view basi sesudah owner diganti (mencetak
`4` lalu `x`). Bentuk lokal dan ident kontainer
impor tertangkap; yang lolos persis ident shape.

Dua akar bertumpuk:

- Kandidat provenance input fn-deep hanya membaca
  guard token binding bila candidate set unknown.
  Shape owned membuktikan known-empty untuk nilai
  shape itu sendiri, padahal guard capture closure di
  dalamnya menamai owner persisnya. Guard token
  sekarang selalu disatukan ke kandidat.
- Shape hasil maker impor yang tipenya tidak diimpor
  namanya (`val c = make_claimer()` tanpa
  `import ...{ Claimer }`) tidak dikenal field-nya
  di importer: `typeContainsFnDeep` salah, summary
  maker tidak pernah diadopsi binding, gate
  callable/provenance melewatinya. Deklarasi
  shape/choice yang dinamai transitif oleh tipe
  binding impor (return/param maker, field shape,
  payload choice, method kontrak) sekarang
  terdaftar identity-only di importer — tipenya
  tetap tidak bisa dinamai di sana, tetapi field-nya
  dikenal, persis seperti bila diimpor namanya.
  Import modul membawa semua deklarasi shared dengan
  cara yang sama.

## Bukti fixture

Semua fixture bad di bawah lolos `check` di basis
(RED terverifikasi) dan sekarang `CAT0202`; pasangan
legalnya tetap lolos:

- `revise_bad_static_claim_imported_reader_shape` /
  `revise_static_claim_imported_reader_shape_legal`
  (reader pool berbeda).
- `revise_bad_static_claim_scalar_claimer_shape` /
  `revise_static_claim_scalar_claimer_legal`
  (claimer pool berbeda di samping handle).
- `revise_bad_static_claim_imported_scalar_claimer_shape`.
- `revise_bad_provenance_imported_holder_shape` /
  `revise_provenance_imported_holder_shape_legal`
  (closure meminjam owner berbeda).

Probe langsung scalar claimer (direct, blok, take
langsung, parameter fn, Vec, shape lokal) semuanya
`CAT0202`; reader/view-reader call, satu claim sah,
claim sequential sesudah last use, dan maker yang
mengembalikan claimer tetap lolos.

## Audit adversarial: yang terbukti tertutup di basis

±110 probe gaya pemakai nyata di basis, semuanya
ditolak `CAT0202` (atau kode bernama lain yang tepat)
kecuali bentuk sah exact dan celah di atas:

- Provenance: identity/choose generik dan polos atas
  kontainer/shape/Maybe/Queue/nested Vec/Wrap[T],
  branch merge dua sumber (mutasi sumber mana pun),
  helper `evil(container/shape, ref mut sumber)`
  lokal, forwarding, registry handler method,
  scan/loop store-mutate-call, shadow kontainer/
  shape/alias/handle.
- Claim: identity/choose/branch kontainer/shape,
  dua pool ambigu disandingkan handle pool mana pun,
  index/Map dinamis, maker parameter/rekursif/method/
  kontrak dispatch, nested capture, copy closure,
  mixed reader+claimer satu shape/kontainer lokal dan
  impor lewat factory, wrap forwarding impor.
- Parity check/build atas seluruh probe: tidak ada
  divergensi selain celah di atas yang sama-sama
  lolos check/build lalu panic/stale runtime. Sweep
  korpus fixture pass-named (721 berkas ber-`fn main`):
  divergensi hanya yang sudah tercatat (Float128
  staged, Array raksasa di batas admission, raw
  foreign staged, tanpa entry) di luar artefak
  harness workspace.

## Residual jujur

- False-reject successor alias tetap: store sah lewat
  alias `ref mut` kontainer/shape-field
  (`val r = ref mut fs; stash(f, r); println(fs[0]());
  a.push(4)`, juga `r.push(...)` langsung) masih
  `CAT0202` padahal mutasi sesudah last use; bentuk
  berbahayanya juga `CAT0202`, jadi sound tetapi
  belum exact. Menutupnya butuh resolusi root alias
  (termasuk alias cabang ambigu fs/gs) yang konsisten
  di walker liveness dan adopsi guard store; tidak
  dipaksakan di lane ini.
- Summary closure yang memanggil closure parameter
  atau dispatch tak ter-resolusi tetap unknown/
  simbolik seperti sebelumnya; tidak ada root yang
  ditebak.
- Bukti irisan ini probe + fixture + gate di bawah,
  bukan bukti formal.

## Gate

- Frontend penuh (binary produk LLVM lane ini):
  1598 counted cases lolos (basis 1591 + 7 fixture
  baru lane ini).
- CTest relevan 6/6 lolos: mir-analysis,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate,
  native-direct-integration.
- Fixture legal scalar claimer, reader shape impor,
  dan holder shape impor lolos build debug dan run
  exact (output `0`, `0`, `2`); fixture bad impor
  ditolak `CAT0202` di `build` juga, bukan hanya
  `check` — parity check/build untuk bentuk ini.
Indeks `docs/changelog/README.md` tidak diedit tangan
(digenerate ulang oleh proses integrasi), dan
lampiran sintaks tidak disentuh: tidak ada bentuk
atau status sintaks yang berubah.
