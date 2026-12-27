# Claim static lewat ekstraksi kontainer/payload — 26 Des 2026

Menutup celah claim static Pool lewat ekstraksi
kontainer/payload yang terbukti di basis `fe7addac`
(batch integrasi 33): closure pembuat claim yang disimpan
di kontainer lalu diekstrak bisa dipanggil dua kali
selagi kedua claim hidup, lolos `check`/`validate`/`build`,
dan baru panic `static value was already taken` saat run.
`fs[0]()` langsung sudah `CAT0202` dan sekali tetap sah;
yang bocor adalah jalur ekstraksinya.

## Akar

Ringkasan claim bersarang menyimpan claim elemen di path
`[]` (field di `.f`, payload di `[]`), tetapi ringkasan
itu tidak merambat melewati ekstraksi:

- metode builtin ekstraksi (`span`/`try_span`, `pop`,
  `get`/`get_mut`/`try_get`/`try_get_mut`, `replace`,
  `remove`, `insert` yang mengembalikan nilai lama,
  `try_push` yang mengembalikan argumen) tidak punya
  ringkasan signature, jadi hasilnya terbaca
  unknown/kosong;
- binding payload `pick`, item `scan`, dan payload `try`
  tidak dicatat ringkasan claim-nya di walk borrow-check;
- store `push`/`insert`/`alloc`/`replace` tidak
  memperbarui ringkasan kontainer penerima (termasuk
  place `holder.fs.push(...)`), dan konstruktor kontainer
  kosong (`Queue.default()`, `Pool.new()`) terbaca unknown
  sehingga meracuni binding-nya;
- ekstraksi dari kontainer parameter membuang dependensi
  simboliknya: `claimSummaryAtPath` hanya mengambil
  dependensi di path yang sama/lebih dalam, bukan
  dependensi di atas place yang diekstrak;
- helper yang menyimpan maker ke kontainer `ref mut`
  (`stash(ref mut fs)` lalu `fs[0]()` dua kali, termasuk
  maker lewat parameter `fn`) tidak meninggalkan ringkasan
  claim apa pun di kontainer pemanggil: efek store hanya
  membawa sumber provenance, bukan ringkasan claim
  bersarang;
- walk ekspor workspace mengosongkan claim `span()`,
  menggeser claim `get`/`try_get` Map/Pool ke path yang
  salah untuk hasil `Maybe`/`Result`, dan tidak mengenal
  `pop`, jadi maker kontainer impor kehilangan claim-nya
  di signature ekspor.

## Perbaikan

Semua jalur ekstraksi kini merambatkan ringkasan elemen
ke path tempat hasil menuliskannya, di ketiga walk yang
memakai aljabar ringkasan yang sama (ownership lokal,
fixpoint ringkasan `fn`, dan ekspor workspace): index dan
`span` Vec/Array, `pop` Vec/Queue, `get`/`get_mut`/
`try_get`/`try_get_mut` Map/Arena/Pool/Anchor, payload
`pick` choice/`Maybe`/`Result` (termasuk pola bersarang
dan pick-expression), item `scan` (entry Map di `.1`),
`replace`/`remove`/`insert` nilai lama, payload `try`,
field, generik, maker yang mengembalikan kontainer
(lokal, generik, closure, dan impor antar-modul termasuk
Queue dan Holder berisi Vec), merge cabang, dan store
`push`/`insert`/`alloc`/`replace` ke binding maupun
place. Dependensi parameter di atas place kini turun ke
subvalue yang diekstrak, jadi kontainer parameter
(`Span[fn]`, `Maybe[fn]`, `Queue[fn]`) ter-recheck di
call site persis parameter `fn` langsung.

Ringkasan store kini ikut di signature/fixpoint: helper
yang push maker ke `ref mut Vec[fn]` (lokal maupun impor,
termasuk hasil maker parameter) menstamp claim elemen di
kontainer pemanggil persis push langsung. Elemen literal
vec/array bernama indeksnya (`[]0`, `[]1`), jadi dua
maker pool berbeda di elemen literal berbeda tetap sah
hidup bersama, sedangkan ekstraksi indeks tak dikenal
tetap union semua elemen. Nilai lama `insert`/`replace`
mengklaim isi sebelum store, bukan union dengan elemen
baru.

Dua claim hidup lewat ekstraksi mana pun ditolak
`CAT0202` di `check`, paritas `validate`/`build` debug
dan release. Sekali tetap exact: hasil ekstraksi
mengklaim static-nya tepat sekali lewat `take()` dan
mutasi lewat handle mencapai storage static. Claim kedua
sesudah last-use hasil pertama bukan error compile:
kontrak `take()` sekali tetap panic bernama
`static value was already taken` di semua mode.

## Dua residual rendah

- Tulis lewat alias lokal tangkapan `ref mut` closure
  (`var s = if c { r } else { r }; s = 42`, payload
  `pick Some(r)`, closure bersarang yang mengembalikan
  `r`) lolos `check`: tulisan hilang di salinan snapshot
  environment atau build menolak unsupported. Kini alias
  view dilacak di pengumpul capture dan tulisan lewat
  alias adalah tulisan lewat capture itu sendiri:
  `CAT0114` bertutor di `check` persis bentuk langsung.
  Baca lewat alias dan tulis salinan owned tetap sah dan
  exact. Bentuk yang sama lewat helper
  (`move || grow(text)` dengan `grow(ref mut String)`)
  juga `CAT0114` di `check`, bukan unsupported di build.
- `scan` atas `Vec[fn]` claim: sekali exact (fixture
  native), dua claim hidup di body scan `CAT0202`;
  tidak ada lagi jalur staged untuk bentuk ini.

## Gate

- Build produk LLVM 23.1.3: rc=0, 0 warning.
- Frontend suite penuh: 1553 counted cases lolos,
  termasuk 37 registrasi baru slice ini (27 ekstraksi
  lokal dua-claim, 5 ekstraksi impor, 1 legal sekali,
  3 tulis capture `ref mut` alias/helper, 1 baca alias
  legal).
- Native direct integration (ctest): lolos; fixture
  ekstraksi sekali exact debug+release mencetak
  `41 42 0 0 0 0`, fixture claim kedua sesudah last-use
  panic bernama debug+release.
- ctest relevan 6/6: mir-analysis, syntax-form-inventory,
  frontend-inventory-audit, diagnostic-quality,
  property-fuzz-gate, native-direct-integration.
- Paritas representatif span/helper-store/scan/impor
  Maybe+Queue/tulis-helper: `check`/`validate`/`build`
  debug/`build --release` semua menolak kode yang sama.

## Residual tercatat

- `Anchor[fn() -> ref Pool[...]]` masih ditolak bernama
  `CAT0111` (staged), dan ekstraksi `fn` lewat method
  (`self.g`) masih `CAT0114`; keduanya penolakan bernama
  di `check`, bukan false-accept.
- Provenance (bukan claim) lewat maker parameter dan
  helper jahat (`run(m) -> m()`, `evil(f, ref mut text)`)
  serta store impor `stash_len` lalu mutasi owner masih
  lolos `check` di probe audit; akar adopsi stamp claim
  tertutup, guard provenance keluarga itu residual
  terpisah.
