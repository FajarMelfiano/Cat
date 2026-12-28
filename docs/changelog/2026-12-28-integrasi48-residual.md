# Integrasi48 residual: assign sibling aggregate + indeks panjang-terkenal, Anchor tuple teranotasi, generic foreign — 28 Des 2026

Lane residual di atas integrasi47 (`cee508a5`).
Empat residual tercatat diperiksa ulang sebagai
keluarga: tuple closure tersemat `CAT0113`, generic
method `CAT0002`, saturasi claim, dan assign sibling
sisa. Yang matang tanpa keputusan desain baru
ditutup exact; yang membuka permukaan baru dicatat
untuk Setya di bawah, tidak diputuskan sepihak.
Tidak ada sintaks/entri/status baru.

## RED terbukti dan akar

Assign sibling slot bernilai kontainer:
`g = vec[m]` lewat Map `get_mut`/Arena
`try_get_mut`, `makers[0] = vec[m]`, `bag.fs =
vec[m]`, `outer.bag = Bag { f: m }`, `makers[0] =
map { 1: m }`/`Some(m)`/`Anchor.new(m)`, dan assign
inner `g[0] = m` atas slot Map bernilai Vec semua
ditolak `CAT0202` di basis, padahal nilai lama slot
utuh literal non-capturing dan bentuk polosnya
(`g = m`) exact sejak integrasi47. Akarnya
`markAssignSiblingTransfer` hanya menerima nilai
ident polos dan bukti harmless hanya dibaca di
tempat persisnya. Perbaikan: nilai literal agregat
(Vec/Map/shape/tuple/`Some`/`Ok`/`Err`/`Anchor.new`)
yang memindahkan sibling ter-guard diterima, bukti
nilai lama dibaca rekursif mengikuti bentuk nilai
baru (kontainer butuh bukti every-element, shape
tiap field, wrapper payload-nya), tiap elemen
ter-guard di-retarget, kunci Map/Set duplikat atau
tak terbukti beda tetap menolak (konstruksi bisa
men-drop sibling-nya), dan komposisi tempat carrier
mencoba langkah elemen slot yang tidak dieja
derivasi `get_mut`. Nilai lama berisi elemen/field
unknown, `pop` sesudah assign sebelum carrier
terakhir, dan assign kedua ke slot yang sama tetap
`CAT0202`.

Assign sibling elemen baru push: `makers =
vec[unknown]; makers.push(move || || false);
makers[1] = m` ditolak di basis (indeks elemen baru
tidak terlacak), begitu juga `replace(1, harmless)`
lalu `makers[1] = m`, push harmless lewat alias/
field/branch-join, dan assign ke elemen harmless
lama sesudah `push(unknown)`. Perbaikan: literal
Vec/Array mencatat panjang terkenalnya (`#len=N`
di set tempat harmless yang sama, intersect di
branch join), growth harmless mendarat di indeks
persis N dan mencatat bukti tempatnya di sana,
`replace` berindeks literal mencatat di indeks itu,
growth unknown hanya mengakhiri bukti
every-element (bukti indeks literal elemen lama
bertahan), dan alloc/insert nilai agregat utuh
harmless ke kontainer yang tiap slotnya sudah
terbukti mempertahankan bukti every-slot. Bukti
juga mengikuti binding yang dipindah
(`var makers2 = makers`, `vec[slot]` ber-`slot`
harmless) dan nilai literal yang di-assign ke
tempat langsung. Penilaian harmless elemen literal
kini utuh mengikuti bentuknya: elemen kontainer
berisi unknown tidak lagi menyisakan bukti
every-element hanya karena ia menyumbang tempat
`#len`/field harmless.

Tuple closure: `Anchor[(fn() -> Bool, Int32)]`
teranotasi ditolak `CAT0113` di basis padahal
bentuk inferensinya (`Anchor.new((closure, 7))`)
exact dan jalan native sejak lama, dan Anchor
tercatat exact di changelog integrasi39. Payload
langsung Anchor kini dikecualikan dari penolakan
tuple tersemat, persis Array/Pool. Di sebelahnya
ditemukan parity check-build: bentuk teranotasi
menghasilkan `drop %t : ref Tuple[...]` di MIR
(ditolak admission native) karena
`hasOwnedTupleField` membaca view tuple sebagai
pemilik field; view tidak memiliki apa pun untuk
di-drop, jadi helper itu kini menolak view.
Bentuk teranotasi exact debug dan `--release`.

Generic method/foreign: generic method
(inherent/contract/receiver generik) tetap ditolak
parser `CAT0002` bertutor di basis dan lane ini —
permukaannya keputusan Setya. Di sebelahnya,
signature `foreign c` generik
(`fn abs[T](value: Int32) -> Int32`) lolos `check`
di basis dan baru gagal admission native, padahal
`foreign c` menamai satu fungsi C konkret.
Signature generik foreign kini ditolak bernama di
parser `CAT0002` dengan tutor bentuk konkretnya.

Saturasi claim: cap sudah 256 sejak integrasi43.
Probe ulang di basis: invokasi parsial kedalaman
100/120 di samping handle hidup exact, invokasi
penuh 100/120 `CAT0202`, dan literal bersarang
kedalaman 127 ke atas ditolak parser `CAT0002`
(batas nesting sumber), jadi kedalaman yang bisa
dieja tetap di bawah cap. Komposisi helper wrap
sekuensial untuk melewati cap tidak terbentuk:
closure yang mengembalikan capture owned ditolak
`CAT0201` (capture move di closure multi-call).
Tidak ada residual saturasi yang terbukti; tidak
ada perubahan.

## Fixture

Native exact debug dan `--release`:
`revise_i48_residual_native` (assign aggregate
Map/Arena/Vec/field/shape/Map-value/Some/Anchor,
push ke kontainer sebagian unknown, push unknown
assign lama, replace harmless, branch-join push,
tempat tercatat, push Vec ke unknown, push field,
move kontainer, elemen binding harmless, inner
Map Vec, Anchor tuple teranotasi; output
`true/true/0` ×10 + `true/true/true/0` +
`true/true/0` ×7 + `true/7`). Bad `CAT0202`:
`revise_bad_i48_assign_vec_old_unknown_elem`,
`revise_bad_i48_assign_shape_old_unknown_field`,
`revise_bad_i48_assign_push_onto_unknown_old_index`,
`revise_bad_i48_assign_aggregate_pop`,
`revise_bad_i48_assign_aggregate_second`. Bad
`CAT0002`: `revise_bad_i48_foreign_generic`.

## Gate

- Frontend suite penuh: `[frontend/pass] 1810
  counted cases` rc=0 (7 registrasi i48 baru: 1
  pass native fixture + 6 bad).
- Native fixture i48 debug dan `--release` rc=0,
  output 57 baris identik.
- Robustness 52 kasus rc=0; diagnostic-quality 69
  kasus rc=0; syntax-form inventory dan frontend
  inventory audit OK. Appendix tetap 198 entri
  127N/6C/63R/2?.
- Build produk penuh rc=0 dengan clang SDK LLVM
  23.1.3 sesudah VM reset menghapus clang 18 apt;
  gate clang 18 lokal tidak dijalankan di lane ini
  (paket apt hilang, restore di sesi utama), CI
  Linux tetap gerbangnya.

## Residual jujur / butuh Setya

- Tuple closure tersemat teranotasi di
  Vec/Map/Arena/Queue/Maybe/Result/shape/choice
  tetap `CAT0113` staged, padahal bentuk
  inferensinya (`vec[(closure, 1)]`,
  `map { 1: (closure, 1) }`, alloc Arena tuple)
  lolos check dan jalan native di basis maupun
  lane ini (scan atas elemen tuple ditolak
  admission bernama). Membuka anotasi atau menutup
  bypass inferensi sama-sama mengubah permukaan
  yang tercatat staged: keputusan Setya, tidak
  dikarang di lane ini. `Vec[Anchor[(fn, Int)]]`
  dan field shape `Anchor[(fn, Int)]` teranotasi
  juga masih `CAT0113` walau bentuk inferensi
  Vec-nya jalan.
- Generic method tetap `CAT0002` parser bertutor;
  permukaannya keputusan Setya.
- Assign sibling ke slot hasil `insert` kunci baru
  harmless ke Map berisi unknown, dan ke slot hasil
  `alloc` harmless Arena/Pool yang slot lainnya
  unknown, tetap false-reject konservatif: tempat
  carrier tidak menamai kunci/id slotnya, jadi
  bukti per-slot belum bisa dicatat tanpa mengubah
  encoding tempat carrier.
- Push sibling ke Vec di dalam slot Arena/Pool
  (`g.push(m)` lewat `try_get_mut`) tetap `CAT0202`
  konflik borrow arena/pool, walau bentuk Map-nya
  exact dan assign aggregate ke slot yang sama
  exact di lane ini.
- Assign inner `makers[0][0] = m` tetap `CAT0112`
  aturan mutable-storage umum, bukan khusus
  sibling.
