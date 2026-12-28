# Integrasi47 residual: forwarding self-store + assign sibling slot/push exact — 28 Des 2026

Lane residual di atas integrasi46 (`765f5bcf`, tree
`e432794d`, frontend 1786). Dua residual false-reject
tercatat di changelog integrasi46 audit ditutup exact:
self-store lewat forwarding helper (polos dan generik),
dan assign sibling terjaga lewat slot Arena/Pool
`try_get_mut`, Map `get_mut`, dan elemen hasil
`push`/`try_push`. Tidak ada sintaks/entri/status baru;
tidak ada keputusan belum ratifikasi yang diputuskan
sepihak.

## RED terbukti dan akar

Forwarding: `stash_forward(make(ref self.xs),
ref mut self.fs)` di `arm` (dan bentuk generiknya)
ditolak `CAT0202` pair-check di basis, padahal bentuk
langsung `stash(...)` exact. Akarnya di scan alias
provenance: di dalam recheck badan `stash_forward`,
alias tersemai menamai parameter kontainer itu sendiri
(source = mutated = `makers`, guard tersemai di tempat
yang persis sama), dan scan melewati alias
source==mutated pada path yang sama, jadi pembuatan
view `ref mut makers` untuk panggilan forwarding
konflik dengan guard tersemai alih-alih didefer ke
pair-check yang me-recheck badan `stash` (exact,
`makers.push(m)`). Perbaikan: alias source==mutated
pada path sama tetap dicatat bila ada guard hidup di
tempat itu yang merupakan guard tersemai pair atau
stored-element guard; guard Span/view hidup biasa
tetap konflik biasa dengan view `ref mut` (regresi
`revise_bad_span_fn_helper_refmut_push` tetap
`CAT0202`, tertangkap gate frontend dan dipersempit
ke dua jenis guard itu).

Assign sibling: `g = m` dengan `g` payload
`try_get_mut`/`get_mut` atas slot berisi literal
non-capturing ditolak `Cannot drop g` (guard retarget
ke binding payload yang mati di akhir `pick`), dan
`makers[0] = m` atas elemen hasil `push` literal
non-capturing ditolak `Cannot change m`. Akarnya tiga
lapis, semuanya bukti known-harmless yang tidak
mengikuti tempatnya:

1. `get_mut`/`try_get_mut` menghapus bukti
   known-harmless kontainernya padahal hanya
   menurunkan view slot; assign lewat payload yang
   mengakhiri bukti itu.
2. Growth store (`push`/`try_push`/`alloc`/
   `try_alloc`/`insert`/`replace`) menghapus seluruh
   bukti: elemen lama tidak berubah oleh growth, dan
   bukti every-element `[]` bertahan bila elemen yang
   disimpan known harmless. Kontainer kosong
   (`vec[]`, `map {}`, `Arena[T].new()`,
   `Pool[T,N].new()`) kini membawa bukti `[]` vakum
   yang diakhiri growth elemen unknown. Evaluasi
   argumen/receiver yang mungkin memanggil user code
   tetap mengakhiri seluruh bukti. Bukti juga kini
   diakhiri di ultimate root yang ditunjuk alias
   (sebelumnya `r.push(old)` lewat alias membiarkan
   bukti basi di kontainer dan `makers[1] = m`
   lolos di basis; kini `CAT0202`).
3. Assign target binding carrier write-through
   (`g = m`) tidak pernah masuk jalur
   known-harmless assign: kini guard retarget ke
   kontainer ultimate (bukan payload), transfer
   plain-maker yang menarget payload dilewati bila
   store ini kualifikasi, cek write-through
   mengecualikan guard yang baru diretargert store
   ini, dan bukti tempat slot berakhir sesudah
   assign kecuali nilai baru known harmless.
   Pointee kontainer utuh (`val g = ref mut makers;
   g = other`) tidak mengambil langkah elemen.

Pasangan berbahaya tetap `CAT0202`: forwarding helper
yang menumbuhkan sibling sesudah store, sibling
tumbuh di caller sebelum call terakhir, elemen lama
unknown (parameter) di slot Arena/Map/elemen push,
`reset` Arena dan `pop` Vec sesudah assign sebelum
call carrier terakhir. Probe adversarial tambahan
terverifikasi: push unknown lewat alias, assign
kedua ke slot sama, payload ditahan lalu kontainer
dimutasi, `remove` Map sesudah assign, dan bukti
branch-join campuran semua tetap ditolak; forwarding
dua lapis dan `cell` binding di scope dalam exact.

## Fixture

Native exact debug dan `--release`:
`revise_i47_residual_native` (forwarding polos +
generik call-then-grow; assign Arena/Pool
`try_get_mut`, Map `get_mut` literal + `insert`,
`push`, `try_push`, push ke Vec all-harmless;
output `7/65/9/65` + `true/true/0` ×7). Bad
`CAT0202`: `revise_bad_i47_forward_self_store_grow_call`,
`revise_bad_i47_forward_self_store_grow_first`,
`revise_bad_i47_assign_arena_unknown`,
`revise_bad_i47_assign_map_unknown`,
`revise_bad_i47_assign_push_unknown`,
`revise_bad_i47_assign_arena_reset`,
`revise_bad_i47_assign_push_pop`.

## Gate

- Frontend suite penuh: `[frontend/pass] 1794
  counted cases` rc 0 (1786 basis + 8 lane ini).
- Robustness: `robustness: 52 cases passed` rc 0.
- Fixture native exact debug dan `--release`:
  stdout persis, rc 0; ketujuh fixture bad
  `CAT0202` di frontend suite.
- Binary uji lane ini dilink dari object basis
  integrasi46 plus empat TU ownership yang berubah
  (build produk penuh dari nol tidak selesai di
  mesin berbagi lane ini; union wajib rebuild penuh
  sebelum merge, seperti biasa).

## Residual jujur

- Assign sibling ke slot bernilai kontainer
  (`Vec[fn]` di dalam Map/Arena) dan ke elemen baru
  hasil push ke kontainer yang hanya sebagian
  elemennya known harmless (indeks elemen baru tidak
  terlacak) tetap false-reject konservatif.
- Tuple closure tersemat `CAT0113`, generic method
  `CAT0002`, saturasi claim, dan perf depth tidak
  disentuh lane ini.
