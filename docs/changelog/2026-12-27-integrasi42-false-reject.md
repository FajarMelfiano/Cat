# Integrasi42 lane false-reject — 27 Des 2026

Lane di atas basis `1003401d` (union integrasi41,
tree `8caa2552`). Residual yang diprobe berpasangan
legal/berbahaya di keluarga successor alias/maker/
destructure/Span writable/field builtin/claim
parsial: alias `ref mut` ke field closure sendiri,
assign lewat payload `get_mut`, consume sibling
`Map.insert`/`replace`, `reset` field closure
sendiri, tuple closure tersemat `CAT0113`, generic
method `CAT0002`, dan saturasi claim melewati
kedalaman 64. Yang exact tanpa keputusan desain
baru adalah alias/get_mut dan insert/replace
ber-old terikat; sisanya tetap staged/konservatif
bernama di bawah, tidak diputuskan sepihak.

## Alias field closure dan payload get_mut exact

RED basis: `val fs = ref mut self.fs; fs.span()`
(store lewat Span-nya), `fs.push(...)`, `fs.pop()`,
dan `fs[0] = ...` di metode atas field closure
sendiri ditolak `CAT0202`, padahal bentuk langsung
`self.fs.span()`/`push`/`pop` exact sejak
integrasi41 dan alias atas field non-closure exact.
Keluarga yang sama: alias parameter holder,
`slot = f` lewat payload `Map.get_mut`/
`Arena.try_get_mut` yang memegang closure,
`row[0] = ...` dan store lewat Span turunan `row`
dari `Map.get_mut` atas `Vec[fn]`.

Akarnya satu: guard tangkapan carrier alias
menamai pemilik utuh (`self`/`m`) karena closure
tersimpan mungkin meminjam field sibling, dan guard
itu konflik dengan token place alias itu sendiri,
dengan reborrow receiver/Span turunannya, dan
dengan store lewat carrier-nya. Perbaikan di akar
yang sama, tanpa sintaks/semantik baru: guard
ancestor se-root bersarang di bawah token place
alias (dan clone guard yang sudah diadopsi carrier
tujuan), reborrow carrier men-suspend keluarga
borrow se-carrier, dan write-through carrier
diotorisasi guard se-carrier/se-keluarga sumbernya.
Guard tetap konflik dengan mutasi lain pemilik:
mutasi field sibling selagi alias/Span hidup, dua
view writable hidup, dan mutasi pemilik tertangkap
sesudah assign `get_mut` sebelum call terakhir
tetap `CAT0202`; mutasi sibling sesudah last use
alias exact.

## Consume sibling insert/replace ber-old terikat

RED basis: pasangan destructure tak terbukti
`(m, f)` ditolak `CAT0202` untuk
`val old = makers.insert(1, m)` (Map lokal maupun
parameter) dan `val old = makers.replace(0, m)`
(Vec/Array, binding maupun assign), padahal store
growth/`try_push` terikat exact sejak
integrasi38/40. Elemennya heap-stable dan tetap di
kontainer; elemen lama yang terganti mendarat di
hasil terikat, bukan di-drop.

Perbaikannya retarget guard yang sama: store
`Map.insert` (argumen nilai saja; kunci duplikat
men-drop kunci masuk, jadi argumen kunci tidak
ikut) dan `replace` Vec/Array memenuhi syarat
hanya bila hasilnya langsung terikat, dan guard
sibling retarget ke kontainer dan binding elemen
lama sekaligus — carrier mungkin meminjam
environment elemen tersimpan maupun elemen lama,
jadi konsumsi elemen lama, pop kontainer
parameter, dan bentuk tak terikat (scrutinee pick)
sebelum last use sibling tetap `CAT0202`.
Parity MIR: argumen nilai `Map.insert`/
`Vec.replace`/`Array.replace` ditandai
`storedElementMove` seperti store growth, argumen
kunci/indeks tidak. `Set.insert` (duplikat
men-drop elemen masuk) dan `try_alloc` (gagal
men-drop elemen) tetap konservatif.

## Bukti

Fixture native `revise_alias_bound_store_native.cat`
(alias Span store/push/pop/assign/sibling-after,
alias parameter holder, assign slot/row/Span
`get_mut`, insert lokal+parameter, replace
Vec+Array assign) exact debug+release, stdout 24
baris cocok registrasi. Enam fixture bad baru
tetap `CAT0202` dari guard yang dimaksud: mutasi
sibling di bawah alias, dua view alias, konsumsi
elemen lama insert, insert tak terikat, pop
kontainer parameter sesudah replace, dan mutasi
pemilik di bawah slot `get_mut`.

Probe successor lain yang sudah exact di basis dan
tidak diubah: builtin field non-kontainer
(`as_str`/`clone`/`starts_with`/`checked_add` atas
field holder ber-closure), Span range/`try_span`
field sendiri, alias lokal owned, wrap
`Ok(m)`/literal Vec sibling, Queue push sibling,
claim parsial lokal/tuple/field/Span/Map `get_mut`
di samping handle hidup. Probe yang tetap ditolak
dan dicatat di residual: assign elemen
Array/field/Span sibling (men-drop elemen lama
tanpa binding), `try_push` scrutinee pick, store
sibling lewat helper, wrap literal Map sibling,
destructure tuple bersarang/payload Maybe, claim
parsial lewat parameter/helper.

Gate lane: build produk Release (LLVM SDK 23.1.3,
ninja portable) 0 warning compiler; build no-LLVM
0 warning; frontend penuh 1715 counted cases lolos
(7 kasus baru lane ini: 1 pass + 6 fail); ctest
`mir-analysis`, `syntax-form-inventory`,
`frontend-inventory-audit`, `diagnostic-quality`,
`native-object-api`, dan `native-direct-integration`
6/6 lolos (fixture native baru exact debug+release
di suite). File C++ berubah juga dicompile dengan
`/usr/bin/clang++` 18.1.3 (`-fsyntax-only`, flag
produk) rc=0 tanpa warning. Lampiran sintaks:
entri Span dan closure field tuple diperluas tanpa
entri/status baru (tetap 198 entri 127N/6C/63R/2?,
ledger 101/509).

## Residual decision-ready, tidak dikarang

- Tuple closure disematkan ke tipe lain tetap
  `CAT0113` staged bertutor dan generic method
  tetap `CAT0002` parser bertutor; keduanya
  keputusan permukaan pemilik bahasa.
- Saturasi claim melewati kedalaman 64: invokasi
  parsial di samping handle hidup tetap konservatif
  `CAT0202`. Claim parsial lewat parameter `fn`/
  helper yang mengembalikan sisa closure juga tetap
  konservatif: kedalaman claim tidak ada di tipe
  `fn`, jadi badan generik/parameter tidak bisa
  membuktikan invokasi parsialnya belum claim;
  exact-nya butuh kedalaman di summary/tipe atau
  recheck instansiasi claim, keputusan desain.
- `reset` atas field `Arena[fn]`/`Pool[fn]` sendiri
  (metode, parameter holder, alias) tetap
  konservatif `CAT0202`: ia men-drop semua closure
  tersimpan, di luar argumen non-calling/
  non-dropping builtin field integrasi41; reset
  lokal/parameter Arena langsung sudah exact.
- Consume sibling yang men-drop elemen lama tanpa
  binding hasil (assign elemen Array/field/Span,
  assign lewat `get_mut` sibling), `try_push`
  tanpa binding hasil, wrap literal Map (kunci
  duplikat men-drop entri terganti), dan store
  sibling lewat helper (summary remain-stored belum
  ada) tetap konservatif `CAT0202`.
- Destructure tuple bersarang ber-closure
  `CAT0108` dan tuple di payload Maybe `CAT0113`
  tetap staged bernama; pola destructure shape
  tidak ada di permukaan (`CAT0002`).
- Catatan audit terpisah, bukan lane ini: metode
  yang memutasi field sibling lalu memanggil
  closure field sendiri (`self.xs.push(..);
  self.fs[0]()`) lolos check di basis maupun lane
  ini, padahal komposisi install-closure-penangkap
  -field-itu + metode tersebut bisa membaca buffer
  basi; bentuk alias/Span-nya tetap `CAT0202`.
  Ini celah komposisi summary antar-metode untuk
  lane audit, tidak ditutup diam-diam di sini.
