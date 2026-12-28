# Integrasi45 audit: Default tersintesis claim — 28 Des 2026

Lane audit adversarial di atas integrasi44
(`23892fa9`, tree `aaa0652e`). Temuan Koda yang
sudah masuk divalidasi mandiri: residual claim
lewat parameter `ref` bersama ke holder/`fn`
(empat bentuk abort retest integrasi34) kini
tertutup di basis — bentuk lokal holder/`fn`
dan `ref mut` tertolak `CAT0202` di `check`.
Audit eksplorasi bebas Koda atas main
`209af570` cek ulang `1aad1a80` (62 probe + 7
CLI, lima bagian) masuk dan divalidasi mandiri
dari repro aslinya: residual claim dua lapis
helper/generik terbukti di basis integrasi44
dan ditutup di lane ini (di bawah); progress
6/6, Span contract, Set/Map[fn] opsi B, dan
depth-guard sesuai kontrak pada bentuk teruji;
sisa atribusi personal changelog integrasi35
baris 78/116 dinetralkan. Laporan Snake
pemakaian nyata masuk lengkap (kode tiga bagian
dari koneksi); gesekannya dicatat di bawah
sebagai residual, tanpa keputusan stdlib/IO
sebelum 0.4 dan tanpa klaim build/run/commit
asal. Eksplorasi keluarga dispatch/claim/
provenance/invokasi implisit menemukan keluarga
baru yang lolos: Default tersintesis. Probe RED
terbukti eksekusi di basis (`check` lolos, lalu
panic `already taken` debug dan release), lalu
fix akar dan pasangan legal exact debug+release.
Tidak ada keputusan belum ratifikasi yang
diputuskan sepihak; tidak ada sintaks/entri/
status baru.

## RED terbukti dan akar

Implementasi Default yang meng-claim static Pool
berjalan tanpa event claim bila dispatch-nya
tersintesis, padahal panggilan manual yang sama
(`Bag.default()`) tertolak `CAT0202` di samping
handle hidup:

- `@derive(Default)` shape berfield manual
  Default peng-claim: `Outer.default()`, juga
  lewat helper, closure, loop, shape generik
  konkret `Box[Bag].default()`, dan impor
  workspace `share` (claim kedua lewat
  `take_pool()` impor).
- Bound generik `T.default()` diinstansiasi
  `Bag`, `Outer` derive, dan `Array[Bag, 2]`.
- `Array[Bag, 2].default()` dan
  `Array[Outer, 2].default()` menjalankan Default
  elemen per elemen.

Akarnya kelanjutan persis keluarga integrasi44:
event claim invokasi implisit hanya menamai
show/hash/equal tersintesis, bukan `default`.
Signature Default tersintesis (derive/builtin/
bound) tidak punya deklarasi lokal yang
ringkasannya bisa dibawa, jadi situsnya tidak
terlihat kolektor ringkasan, scan mayClaim, dan
cek claim hidup — padahal resolusi dispatch
sudah bisa mensintesis term field Default
derive. Bentuk manual tertolak benar di basis
karena ringkasan deklarasinya terbawa; yang
hilang hanya event di situs tersintesis.

Fix: `implicitClaimEventSummaryIn` menamai
`default` tersintesis sebagai dispatch term
effect `builtin::Default` atas tipe target tanpa
input receiver (belum ada nilai receiver),
persis term yang panggilan manualnya bawa.
Resolusi dispatch mencocokkan implementasi
Default manual lewat tipe return-nya (tidak ada
parameter `self`, jadi tidak ada receiver type
di signature), mensintesis term Default elemen
`Array` dan per-parameter `Tuple`, serta
membuktikan default kontainer kosong/`None`
(`Vec`/`Set`/`Map`/`Queue`/`Maybe`) dan
skalar/teks tidak meng-claim. Parameter tipe
return-only (`make[Bag]()`) kini terikat dari
tipe return terinstansiasi yang dibuktikan sema
di situs panggilan, jadi bound `T.default()` di
dalamnya menamai implementasi konkret; di dalam
pemanggil generik term tetap simbolik. Root tetap presisi
per static: Default yang meng-claim Pool lain di
samping handle hidup tetap legal exact, begitu
juga default kosong/skalar/derive-scalar di
samping handle.

## Tertutup / bukan RED (terprobe)

- Residual Koda claim lewat parameter `ref`
  bersama holder/`fn`: tertolak `CAT0202` di
  basis (validasi mandiri bentuk lokal; bentuk
  impor dua holder tidak diulang karena bentuk
  lokal dan workspace Default di atas menutup
  jalur summary yang sama — dicatat jujur,
  bukan klaim retest penuh 46 probe).
- `println(bag)`/`print(bag)` Show: ditolak
  `CAT0101` bertutor `value.show()`; compound
  `+=` bentuk shape ditolak numerik; unary
  `-bag` ditolak numerik; `Vec.contains` tidak
  ada (`CAT0103`); `bag.clone()` tidak ada;
  `String.from(bag)` staged bernama. Tidak ada
  invokasi implisit lain yang lolos dari keluarga
  ini.
- Claimer hasil Default (`Bag { f: || claim }`)
  dipanggil di samping handle: tertolak benar di
  basis (ringkasan nested terbawa). Dipanggil
  dua kali berurutan lolos compile lalu panic
  kedua — kontrak claim kedua sesudah last-use,
  bukan temuan.
- `Vec[Bag].default()`/`Maybe[Bag].default()`
  kosong/`None` di samping handle: legal di
  basis dan tetap legal sesudah fix (pasangan
  exact).

## Residual Koda integrasi40: claim dua lapis

Repro asli Koda divalidasi mandiri di basis:
`outer(ref h)` dua kali (a09), `outer` lalu
`inner` (a15), dan helper generik
`call_any[T](ref h, access)` dua kali (a06)
lolos `check` lalu panic `already taken`;
urutan `inner` lalu `outer` (a16) tertolak
benar. Akarnya komposisi ringkasan claim:
event `inner` memilih subplace `.f` dari input
parameternya, tetapi saat `outer` meneruskan
seed parameter utuh sebagai input itu,
komposisi `applyClaimSummary` membuang
dependensi yang duduk di atas place terpilih
(seed di path kosong, pilihan `.f`), jadi claim
hilang menyeberang lapis helper kedua dan
claim pertama tidak terdaftar hidup. Fix:
dependensi di atas place terpilih kini
terkomposisi dengan path dep diperpanjang
remainder subplace-nya, persis propagasi
ekstraksi `claimSummaryAtPath`. Pasangan sekali
panggil kedua jalur legal exact debug+release
(`revise_nested_claim_legal_native`); bentuk
dua kali `CAT0202` di frontend suite.

## Snake pemakaian nyata (residual, bukan keputusan)

Kode Snake Koda (tiga bagian pesan koneksi,
dirakit persis untuk validasi) lolos
`claw check` di basis integrasi44; rakitan
terbaca 219 baris, bukan 243 seperti laporan
bagian 1 — selisihnya tidak dikarang (komentar/
header asal tidak ikut terkirim). Build/run/
commit asal tidak tercatat dan tidak diklaim.
Gesekan terverifikasi dari kode aslinya, masuk
antrean residual pemakaian nyata untuk
keputusan stdlib/IO 0.4, tidak diputuskan di
lane ini:

- stdin dan terminal raw belum permukaan bahasa:
  `foreign c getchar` + `raw`, dan
  `foreign c system` + `stty` manual dengan
  `as_c_str()`/`pick Ok/Fail`; pemulihan
  terminal dijaga manual semua jalur keluar.
- Posisi dikemas `Int32` `y * 14 + x`; kepala
  dicari scan penuh tiap render/gerak. Tuple
  koordinat di `Vec[(Int32, Int32)]` sebenarnya
  sah dan exact terprobe, jadi ini gesekan
  keterlihatan/contoh, bukan lubang bahasa.
- Geser ular rebuild `Vec` manual (scan salin
  kecuali ekor + push); tidak ada pop-front
  yang dipakai. `Queue` pop/push sah terprobe
  tetapi tanpa akses kepala/contains/index
  untuk render dan tabrakan.
- Input kode angka mentah. Literal `Char` ada,
  tetapi perbandingan `Int32 == 'w'` ditolak
  `CAT0101` dan `print(Char)` mencetak codepoint
  (celah lama tercatat; Show Char mencetak
  karakternya), jadi konstanta tombol belum
  ergonomis.
- Render if/else bersarang tiga tingkat;
  `else if` sebenarnya native terprobe, lagi-lagi
  keterlihatan. Tidak ada timer/tick otomatis,
  acak LCG manual: permukaan waktu/acak stdlib
  belum ada.

## Fixture

Bad `CAT0202` (semua RED `check` lolos di
basis): `revise_bad_static_claim_derive_default`,
`..._generic_default`, `..._array_default`,
`..._helper_default`, `..._closure_default`,
`..._generic_array_default`,
`..._generic_shape_default`, dan workspace
`revise_bad_static_claim_default_workspace`.
Legal exact debug+release:
`revise_default_dispatch_claim_legal_native`
(claim sekali tiap situs tersintesis, Pool lain
di samping handle, default bebas-claim di
samping handle).

## Gate

- Build produk SDK LLVM 23.1.3: 0 warning.
  Produk clang sistem 18.1.3: 0 warning.
- Frontend suite penuh: `[frontend/pass] 1780
  counted cases` (1767 basis + 13 lane ini:
  9 Default tersintesis + 4 claim dua lapis).
- Fixture legal exact debug+release
  (`revise_default_dispatch_claim_legal_native`,
  `revise_nested_claim_legal_native`); fixture
  bad `CAT0202` di frontend suite.

## Residual jujur

- Bentuk Koda lain (Anchor/Arena dispatch dua
  lapis, Span contract elemen fn peng-claim,
  fuzzing acak, Windows/ASan) belum teruji di
  laporan asal dan tidak diklaim di sini.
- Gesekan Snake di atas residual pemakaian
  nyata; permukaan stdin/terminal/waktu/acak
  keputusan stdlib 0.4, tidak diputuskan di
  sini.
- Perf belum linear (lane perf terpisah).
