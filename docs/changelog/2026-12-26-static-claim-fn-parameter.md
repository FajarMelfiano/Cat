# Claim static lewat parameter `fn` polos — 26 Des 2026

Menutup celah claim static Pool lewat parameter `fn`
polos yang terbukti di basis `0b72f7be` (batch integrasi
34): `evil(f: fn() -> ref mut Pool, p: ref mut Pool)`
dipanggil `evil(|| pool.take(), pool.take())` dan
`evil(make(), pool.take())` lolos `check`, padahal body
mengklaim `pool` lewat `f` selagi handle `p` masih
hidup — dua claim hidup yang baru panic
`static value was already taken` saat run.

## Akar

- Handle langsung `pool.take()` dan claim lewat
  ringkasan closure/maker hidup di entri root berbeda
  (`pool` vs `module::pool`), jadi claim-vs-handle
  tidak pernah bertemu; claim-vs-claim dan
  handle-vs-handle sudah konflik.
- Argumen handle transient tidak di-seed ke recheck
  body callee lokal: parameter `p` tidak punya guard
  token root, jadi claim sekali lewat `f` tidak
  konflik dengannya.
- Ringkasan efek ekspor (`ClaimEffectSummary`) hanya
  menyimpan maksimum per key, tidak bisa menyatakan
  dua key berbeda hidup bersamaan: `evil(f, p)` impor
  hanya punya `(f, 1) -> 1`.
- Walk ekspor tidak men-seed parameter handle sebagai
  claim hidup, dan closure `|| pool.take()` ringkasan
  ekspornya kosong karena pola `take()` terbaca owned
  `Pool` hasil strip view.
- `fnMayClaim` tidak transitif: forwarder yang
  meneruskan handle ke callee pengklaim tidak
  ter-recheck.
- Bound dispatch lokal (`g.grab()` lewat contract)
  membuktikan tidak ada claim dari signature contract
  saja, tanpa menyelesaikan implementasi yang
  diterima instansiasi.
- Body impor yang membaca lewat handle hasil claim
  (`a.get(id)`) meracuni ringkasan efeknya jadi
  unknown: pola binding hasil panggilan parameter
  `fn` tidak dikenal, jadi ekstraksi builtin tidak
  terbaca.

## Perbaikan

- Token claim static kini satu entri root kanonis
  untuk handle langsung maupun ringkasan, ejaan
  diagnostik token dipertahankan.
- Recheck callee lokal di-seed root yang sudah
  dipegang argumen (`heldClaimRootsOf`: token static,
  claim event ter-resolve, guard binding; skalar hasil
  claim dan nilai callable tidak dianggap held).
  Guard parameter rilis mengikuti last-use-nya, jadi
  claim sequential sesudah last-use handle tetap
  compile lalu panic take-once, dan handle pool lain
  tetap sah.
- `ClaimEffectSummary.livePairs` mencatat pasangan
  key claim yang hidup bersamaan (root/parameter
  delta 0 held/dispatch); importer me-resolve kedua
  key terhadap argumen aktual dan menolak `CAT0202`
  hanya bila keduanya menamai root yang sama. Body
  sequential tidak mencatat pasangan.
- Walk ekspor men-seed parameter handle sebagai claim
  hidup, memasangkan setiap claim event dengan claim
  lain yang hidup (binding tak pernah dibaca atau
  last-use sebelum statement tidak hidup), pola
  `take()` adalah view `ref mut`, pola tipe `fn`
  bernama `Fn` dengan return pattern-nya, dan
  ekstraksi builtin kontainer tidak meracuni efek.
  Pasangan konflik provenance yang terbukti kini ikut
  tersalin ke signature ekspor.
- `fnMayClaim` fixpoint transitif; claim event bound
  dispatch mencatat term efek yang di-resolve
  instansiasi dan menstamp token root implementasi
  pada hasilnya.

Dua claim hidup lewat jalur mana pun — direct closure,
maker, generik, field holder, kontainer `Vec[fn]`,
store lalu ekstrak, return/pass, forwarder, method
receiver, direct `take()` di body, bound dispatch,
dan impor share — ditolak `CAT0202` di `check`,
paritas `validate`. Sekali tetap exact debug+release
(maker dan direct closure di samping handle pool
lain, termasuk bentuk impor share). Sequential
sesudah last-use handle compile dan panic bernama
`static value was already taken` debug+release.

## Gate

- Build produk LLVM 23.1.3: rc=0, 0 warning pada log
  build terakhir.
- Frontend suite penuh: 1585 counted cases lolos,
  termasuk 14 registrasi baru slice ini (11 lokal
  dua-claim, 1 impor dua-claim, 2 legal pool lain).
- Native direct integration (ctest): lolos; fixture
  sekali exact debug+release mencetak
  `41 0 0 41 0 0`, bentuk impor share `41 0`, fixture
  sequential panic bernama debug+release sesudah
  mencetak `0`.
- ctest relevan 6/6: mir-analysis,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate,
  native-direct-integration.
- Paritas representatif direct/maker/impor:
  `check`/`validate` menolak `CAT0202` yang sama;
  legal exact dan sequential panic lolos
  `check`/`validate`.

## Residual tercatat

- Membuat closure pengklaim selagi binding handle
  masih hidup (`var held = pool.take(); val g =
  || pool.take()`) tetap ditolak di pembuatan closure
  oleh guard capture yang sudah ada, termasuk bentuk
  sequential lewat binding; sequential yang sah
  adalah argumen transient. Ini semantik guard lama,
  bukan false-accept.
- Ident kontainer/shape yang guard token-nya ambigu
  antara handle field dan `fn` field belum presisi:
  held handle di dalam ident semacam itu bisa terlewat
  gate callable-only. Bentuk literal/field/kontainer
  yang terfixture tertutup.
