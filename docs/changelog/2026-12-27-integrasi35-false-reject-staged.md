# Integrasi35 lane false-reject/staged — 27 Des 2026

Lane di atas basis `cde3b8b9` (integrasi34 ter-rebase).
Empat residual tercatat diprobe RED satu per satu di
basis, lalu yang semantik teratifikasinya jelas
diperbaiki exact (debug+release, pasangan berbahaya
tetap ditolak); yang butuh keputusan desain tidak
diputuskan sepihak, melainkan staged bernama jujur
dengan rumusan decision-ready di bawah.

## Store sah lewat successor alias: exact

RED basis: `val r = ref mut fs; stash(f, r);
println(fs[0]()); a.push(4)` ditolak `CAT0202` padahal
bentuk langsung `stash(f, ref mut fs)` exact; bentuk
berbahayanya (mutasi sebelum call) juga `CAT0202`,
jadi sound tetapi belum exact.

Akarnya dua sisi yang harus berubah bersama: walker
last-use menganggap successor lewat alias tidak
terlacak (argumen closure escaping, sumber beku
se-frame), dan adopsi store-effect men-tag guard
tangkapan pada binding alias `r`, yang berakhir di
last-use alias — membuka sisi walker saja akan
melepas guard sebelum kontainer memanggil closure.

Perbaikannya: walker mencatat target alias yang
terbukti (`ref mut` place owned lokal, alias-of-alias,
branch alias dua kontainer; union konservatif atas
rebind/shadow, parameter/call/Span-derivation tetap
unknown/escaping), dan checker men-tag guard pada
root owned ultimat yang mungkin ditunjuk alias
(`successorUltimateRoots`, resolusi token `ref mut`
alias, rekursi alias-of-alias, racun bila ada target
parameter/static/unknown). Situs adopsi yang sama:
store-effect helper, receiver builtin `r.push(f)`,
assign `r[0] = f` / `r.f = f`, dan claim static yang
disimpan lewat alias.

Bukti: `revise_closure_successor_alias_native.cat`
exact debug+release (helper, receiver push, field
alias, alias-of-alias, reborrow, branch dua kontainer,
assign index/field); negatif mutasi-lalu-call dan
alias berakar parameter tetap `CAT0202`.

Residual jujur: successor lewat alias hasil call
(`val r = get(ref mut fs)`) dan alias Span writable
tetap escaping konservatif; keduanya sound.

## `Anchor[fn() -> ref Pool]`: exact

RED basis: `Anchor.new(|| claim())` dan anotasi
`Anchor[fn() -> ref Pool[Int32, 4]]` ditolak `CAT0111`
"requires an owned payload", padahal payload closure
owned yang sama sah di `Vec`/`Arena`/`Pool`/`Map` dan
`Anchor[fn(Int32) -> Int32]` sudah native.

Akarnya walker payload Anchor menelusuri parameter
tipe `Fn` sebagai storage, sehingga `ref Pool` di
signature terbaca payload pinjaman. Aturan payload
Arena sudah eksplisit: signature `fn` adalah view
saat call, bukan storage. Tiga walker Anchor
(`validateAnchorPayloadType`,
`isAnchorPayloadTypeAllowed`, `containsAnchorPayload`)
kini memperlakukan `Fn` sebagai daun owned yang sama;
`Anchor[ref Pool]`, payload Anchor bersarang, dan
closure tangkapan pinjam tetap ditolak bernama.

Ekstraksi claim lewat `get()` sudah terlacak ringkasan
claim kontainer, jadi claim sekali exact dan dua
claim hidup tetap `CAT0202` di `check`.

Bukti: `revise_anchor_fn_ref_native.cat` exact
debug+release (anotasi, parameter signature `ref`,
`Vec[fn() -> ref Pool]` di Anchor, field shape);
negatif claim dua kali `CAT0202`.

## `Set[fn]`: staged bernama, keputusan teratifikasi

RED basis: `Set[fn() -> Int32]` ditolak `CAT0109`,
tetapi tutornya menyuruh `@derive(Hash, Equal)` pada
`Fn` atau menulis `implements fn() -> Int32 with
Hash` — keduanya mustahil (tipe dan kontrak sama-sama
builtin, aturan orphan menolaknya). Tutor bohong itu
diperbaiki; penolakannya sendiri dipertahankan.

Semantiknya belum teratifikasi: daftar `Hash`/`Equal`
builtin teratifikasi 24 Des 2026 (integer, `Bool`,
`Char`, teks, `Unit`; float tidak pernah kunci) tidak
memuat `fn`, dan identitas closure sebagai kunci
adalah pilihan desain yang teramati program:

1. **Identitas code+environment** (hash/equal atas
   pasangan fat pointer): dua literal sama dengan
   tangkapan berbeda adalah kunci berbeda; closure
   yang sama disalin adalah kunci sama. Konsekuensi:
   alamat environment masuk semantik bahasa (hash
   berubah antar run, urutan scan Set tetap urutan
   sisip), dan closure tangkapan `move` yang
   environment-nya di-drop lalu dialokasi ulang bisa
   bertabrakan identitasnya dengan kunci lama yang
   masih di Set — perlu jaminan compiler bahwa
   identitas tidak dipakai ulang selama kunci hidup.
2. **Tidak pernah kunci, seperti float** (ditolak by
   design): kunci closure selalu lewat wrapper
   identitas eksplisit yang dipilih pemakai.
3. **Identitas code saja**: semua closure dari literal
   yang sama sama kunci walau tangkapannya berbeda —
   mengejutkan dan hampir pasti bukan yang dimaksud
   pemakai Set.

Rekomendasi terhadap Fast/Safe/Simple: opsi 2 untuk
sekarang (satu cara, tanpa alamat masuk semantik),
opsi 1 hanya bila ada kebutuhan nyata dan jaminan
non-reuse identitas bisa dibuktikan. Keputusan
desain teratifikasi; sampai itu `Set[fn]`/`Map[fn, V]` staged
`CAT0109` bertutor wrapper identitas eksplisit
(shape berisi field id + closure, `Hash`/`Equal`
tulisan tangan atas id — terbukti lolos `check`) atau
kunci integer/teks dengan closure sebagai value Map.
Bentuk bersarang (field `fn` di `@derive(Hash,
Equal)`, bound generik terinstansiasi `fn`) memakai
tutor staged yang sama.

Bukti: `revise_bad_set_fn_key.cat` memin `CAT0109` +
tutor staged.

## Maker+hasil dalam tuple/shape: exact bersama

RED basis: `val f = m(); return (m, f)` (dan bentuk
lokal/shape) ditolak `CAT0202` "cannot change `m`",
padahal environment maker berpindah bersama hasil
yang meminjamnya; mengembalikan hasil saja tetap
ditolak dengan benar.

Perbaikannya: pindah maker ke literal tuple/shape
yang sama dengan closure turunan yang guard-nya
ber-carrier elemen lain adalah transfer, bukan
perubahan/drop — guard di-retarget ke agregat
pengadopsi (`aggregate:<carrier key>`), sumber beku
sampai last-use agregat, dan frame-exit provenance
mengampuni clone turunan yang kembali dalam agregat
yang sama dengan owner-nya. Mengembalikan agregat
utuh (`val q = p`, `return p`) transfer yang sama.

Audit bentuk ini menemukan lubang basis yang lebih
tua: destructure tuple closure membuang guard
tangkapan (`val (f, n) = pair; a.push(...); f()`
lolos `check` dan membaca view basi sesudah realloc).
Binding hasil destructure kini mengadopsi guard
tangkapan + ringkasan claim per elemen, persis
binding copy biasa.

Pemisahan pasangan maker/hasil tetap ditolak bernama
`CAT0202` bertutor menjaga pasangan tetap bersama:
destructure agregat maker lokal, destructure literal
`(m, f)`, dan destructure tuple dua elemen closure
dari call/parameter/binding agregat (relasi
maker/hasilnya tidak terbukti independen, jadi tidak
ditebak; tuple literal tanpa transfer maker terbukti
independen dan tetap bisa didestructure). Audit
pemisahan juga menemukan ekstraksi handle closure
dari agregat (`consume(pair.0)`, `val mc = pair.0`
lalu `consume(mc)`, bentuk `Holder { f }` yang sama
sudah ada di basis) membuang environment yang dimiliki
agregat sementara agregat masih hidup — terbukti
membaca memori bebas. Agregat fn-deep kini distempel
guard environment sendiri; copy ekstraksi boleh
dipanggil, tetapi mentransfer copy keluar
(consume/return/store) ditolak bernama `CAT0201`,
memindahkan agregat utuh tetap exact. Mutasi sumber
tangkapan sebelum call elemen hasil tetap `CAT0202`;
hasil saja tetap ditolak.

Bukti: `revise_closure_maker_tuple_native.cat` exact
debug+release (tuple return, tuple lokal, shape
return, destructure tuple closure biasa); negatif
mutasi-lalu-call, destructure pasangan, dan
destructure-lalu-mutasi-lalu-call `CAT0202`.

Residual jujur: pindah maker polos ke binding lain
selagi hasil hidup (`val m2 = m`) tetap false-reject
konservatif; destructure pasangan maker/hasil dan
transfer copy ekstraksi staged bernama di atas, bukan
exact; destructure tuple dua closure independen dari
binding/call ikut tertolak konservatif karena
independensinya tidak terbukti.

## Gate

Build produk LLVM 23.1.3 (Ninja/Clang SDK lokal,
`libzstd.a`/`libxml2` dev dipulihkan dari salinan
tools sesudah drift VM): sukses. Frontend suite
penuh: 1601 counted cases lolos (1591 basis + 10
kasus lane: 3 check-pass native fixture, 7
check-fail). Native direct integration (ctest
`native-direct-integration`, debug+release termasuk
tiga fixture lane exact stdout): lolos. CTest
`mir-analysis`, `syntax-form-inventory`,
`frontend-inventory-audit`, `diagnostic-quality`:
4/4 lolos. Checker lampiran: 197 entri
126N/6C/63R/2? tidak berubah (cakupan entri N/R yang
ada diperluas, basis dinaikkan ke `cde3b8b9`).
Probe adversarial pasangan berbahaya tiap bentuk
(mutasi-lalu-call successor/maker/destructure, alias
parameter, claim Anchor dua kali, pemisahan
destructure/ekstraksi maker, `Anchor[ref Pool]`,
closure tangkapan pinjam ke Anchor, `Map[fn, V]` dan
derive field `fn` bertutor staged yang sama) tetap
ditolak dengan kode bernama masing-masing.
