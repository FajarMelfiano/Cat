# Integrasi41 lane false-reject/staged — 27 Des 2026

Lane di atas basis `f9e9cb42` (union integrasi40,
tree `6a20f824`). Residual yang diprobe berpasangan
legal/berbahaya: tuple closure tersemat `CAT0113`,
generic method parser `CAT0002`, `Span[fn]` dari
field sendiri `CAT0202` lama, dan summary
`unknown`/saturasi claim melewati kedalaman 64.
Yang bisa exact tanpa keputusan desain baru adalah
keluarga builtin atas field sendiri; sisanya tetap
staged/konservatif bernama di bawah, tidak
diputuskan sepihak.

## Builtin atas field closure sendiri exact

RED basis: metode yang mengembalikan `Span[fn]`
dari field miliknya sendiri (`self.fs.span()`,
inherent maupun contract `ref mut Span[fn]`, field
bersarang, field `Array`, parameter holder
`ref mut`) ditolak `CAT0202` walk provenance
closure, padahal derivasi yang sama dari parameter
`Vec[fn]` `ref mut` dan `Span[Int32]` dari field
sendiri exact. Keluarga yang sama ikut tertolak:
`len`/`is_empty`/`capacity`/`contains`, ekstraksi
`pop`/`remove`, dan view `get`/`get_mut`/`try_get`/
`try_get_mut` atas field `Vec[fn]`/`Queue[fn]`/
`Map[_, fn]`/`Arena[fn]` sendiri.

Akarnya satu: pasangan alias provenance parameter
`fn` memperlakukan receiver builtin sebagai input
pengubah yang mungkin memanggil closure tersimpan
di dalamnya, karena kandidat over-approximate
receiver menunjuk root pemilik (`self`) sedangkan
place receiver adalah proyeksinya (`self.fs`).
Pengecualian yang sudah ada untuk builtin penyimpan
(`push`/`try_push`/`alloc`/`try_alloc`/`insert`/
`replace`) digeneralisasi ke semua builtin kontainer
yang tidak pernah memanggil dan tidak pernah
men-drop closure tersimpan di receiver: penyimpan,
derivasi view (`span`/`try_span`/`get`/`get_mut`/
`try_get`/`try_get_mut`), ekstraksi yang
mengembalikan elemen (`pop`/`remove`), dan baca
polos (`len`/`is_empty`/`capacity`/`contains`).
Hanya pasangan receiver-dengan-dirinya yang
dikecualikan; kandidat argumen tetap berpasangan
melawan place receiver. View/elemen yang
dikembalikan membawa provenance receiver ke
pemanggil, jadi guard tangkapan tetap menolak
perubahan pemilik tertangkap sebelum panggilan
terakhir. `reset` sengaja tidak ikut: ia men-drop
semua closure tersimpan, jadi pasangan receivernya
tetap konservatif.

Pasangan berbahaya tetap `CAT0202`: mutasi pemilik
selagi Span field-sendiri hidup, simpan closure
penangkap field lain lewat Span lalu mutasi field
itu sebelum call, mutasi Map selagi view `get_mut`
hidup, `pop` lalu mutasi pemilik tertangkap
sebelum call, dan dua view
writable hidup atas field yang sama.

## Bukti

Fixture native `revise_own_field_builtin_native.cat`
(Span inherent/bersarang/Array/parameter holder,
baca polos, `pop`/`remove`, `get`/`get_mut`/
`try_get`, Queue `pop`) exact debug+release, dan
fixture Span contract integrasi40 kini menurunkan
`Span[fn]` dispatch dari field implementasi sendiri
alih-alih parameter workaround. Lima fixture bad
baru tetap `CAT0202` dari guard yang dimaksud.

Gate lane: build produk Release (LLVM SDK 23.1.3,
ninja portable) 0 warning; frontend penuh 1702
counted cases lolos (6 kasus baru lane ini: 1 pass
+ 5 fail); ctest `mir-analysis`,
`syntax-form-inventory`, `frontend-inventory-audit`,
`diagnostic-quality`, `native-object-api`, dan
`native-direct-integration` lolos (fixture native
baru exact debug+release di suite). Lampiran
sintaks: entri Span dan `implements` diperluas
tanpa entri/status baru (tetap 198 entri
127N/6C/63R/2?, ledger 101/509).

## Residual decision-ready, tidak dikarang

- Tuple closure disematkan ke tipe lain tetap
  `CAT0113` staged bertutor (elemen Vec/Queue,
  payload Maybe/Result/choice, nilai Map, field
  shape) dan closure borrow-capture di tuple tetap
  `CAT0111`; tuple langsung/parameter/return,
  Array, dan Anchor sudah exact. Membukanya butuh
  keputusan permukaan drop glue semua kontainer.
- Generic method dengan parameter tipe sendiri
  tetap ditolak parser `CAT0002` bertutor (parameter
  tipe di blok `implements`, atau fn generik
  top-level), di inherent maupun contract;
  permukaannya keputusan desain baru.
- Summary `unknown`/saturasi kedalaman claim:
  invokasi parsial melewati cap 64 di samping handle
  hidup tetap konservatif `CAT0202` (invokasi penuh
  tetap ditolak, tanpa handle sah). Exact-nya butuh
  representasi kedalaman exact untuk rantai
  non-rekursif dengan saturasi hanya saat siklus,
  atau cap lebih tinggi dengan biaya perf terukur —
  menaikkan cap begitu saja bukan perbaikan akar.
- `reset` atas field `Arena[fn]`/`Pool[fn]` sendiri
  tetap konservatif `CAT0202`: ia men-drop closure
  tersimpan, di luar argumen non-calling/non-dropping
  lane ini.
