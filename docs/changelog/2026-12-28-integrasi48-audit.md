# Integrasi48 audit: growth `try_alloc` sesudah assign sibling exact — 28 Des 2026

Lane audit adversarial di atas integrasi47
(`cee508a5`, frontend 1803): claim/dispatch/Default
tersintesis/self-store/assign sibling/Map hybrid
remove/strip release dan pemakaian aset release,
eksplorasi bebas dengan fokus interaksi antar-lane
union i47. Sembilan puluh dua berkas probe nyata
check, sebagian build+run debug dan release. Satu
false-reject exactness terbukti dan ditutup: growth
`try_alloc` sesudah assign sibling ditolak padahal
`alloc`/`push`/`try_push` exact. Tidak ditemukan
lubang memory-safety baru. Tidak ada keputusan
belum ratifikasi yang diputuskan sepihak; tidak
ada sintaks/status baru.

## RED terbukti dan akar

Assign sibling terjaga ke slot Arena/Pool yang
known harmless exact sejak integrasi47, dan growth
sesudahnya exact: `arena.alloc(...)` 64 kali,
`pool.alloc(...)`, dan `makers.push(...)`/
`try_push(...)` di Vec semua lolos, carrier dan
closure tersimpan dipanggil sesudahnya. Tetapi
bentuk `try_alloc`-nya ditolak `CAT0202` di basis,
di Arena maupun Pool, receiver lokal maupun field
(`h.makers.try_alloc(...)`):

```cat
pick arena.try_get_mut(id) {
    Ok(g) { g = m }
    Fail(_) { println(0) }
}
pick arena.try_alloc(move || || true) { ... }
println(f())
```

Akarnya daftar nama growth yang tidak konsisten.
Guard elemen tersimpan membekukan mutasi kontainer
kecuali growth, karena growth tidak membuang
elemen tersimpan dan hanya menyalin header elemen
yang heap-stable. Semua daftar growth/storing lain
di ownership memuat `push`/`try_push`/`alloc`/
`try_alloc` (termasuk `recordGrowthStoreHarmless`),
tetapi dua situs yang menaikkan `growthStoreDepth`
di `ownership_calls.cpp` — receiver tertunda dan
receiver bukan-ident — hanya memuat
`push`/`try_push`/`alloc`. Jadi borrow `ref mut`
receiver `try_alloc` konflik dengan guard elemen
tersimpan, sementara `alloc` yang semantiknya sama
terhadap elemen lama dikecualikan.

Perbaikan: kedua situs memuat `try_alloc`, dan
komentar growth di `ownership_borrows.cpp`
menyebut keempatnya. Pengecualian tetap hanya
untuk guard elemen tersimpan; view/Span hidup,
claim, dan mutasi lain tetap konflik. `try_alloc`
yang gagal (Pool penuh) tidak membuang elemen
tersimpan mana pun, jadi bentuk gagalnya pun
exact. Pasangan berbahaya tetap `CAT0202`: reset
Arena/Pool sesudah growth sebelum panggilan
carrier terakhir (fixture bad baru), dan bentuk
lama remove/pop/replace/insert-duplikat/assign
kedua sesudah assign sibling.

Test pengunci: fixture native
`revise_i48_assign_try_alloc_native` exact debug
dan release (Arena 64 `try_alloc` realokasi, Pool,
Pool penuh gagal, receiver field; carrier dan
closure tersimpan dipanggil sesudah growth), dan
dua fixture semantik
`revise_bad_i48_assign_try_alloc_{arena,pool}_reset`
`CAT0202`.

## Negatif terprobe (tanpa lubang)

- Self-store transfer baru: wrap field dan
  ekstraksinya, generik `id`, Vec/Map/Arena
  holder, branch if/else, loop arm, arm dua kali
  panggil satu, swap/reassign, Array, Maybe/
  Result payload, pop/remove holder, dispatch
  helper grow, Default holder arm — grow sebelum
  panggilan terakhir semua `CAT0202`; pop/remove
  closure tersimpan lalu buang di caller exact,
  simpan lalu grow `CAT0202`, dua kunci Map
  remove satu lalu grow `CAT0202`, replace Map
  simpan lama lalu grow `CAT0202`. Forwarding
  helper lewat Map `insert` exact call-then-grow
  debug+release, grow di arm `CAT0202`.
  `try_alloc` self-store di arm lalu grow sibling
  `CAT0202`, bentuk legalnya exact.
- Assign sibling: remove/replace-duplikat/move/
  assign kedua/overwrite Vec/reset Arena+Pool/
  return makers lalu remove semua `CAT0202`;
  push/try_push Vec dan alloc Arena/Pool exact;
  insert Map dan ekstraksi bound-kept
  (remove/pop/insert) tetap beku konservatif
  sesuai desain guard (bukan lubang, tidak
  diubah lane ini).
- Claim/dispatch/Default: Hash claim saat
  Map/Set `remove` di samping handle hidup
  `CAT0202`, claimer diekstrak lewat Map
  `remove` dan Arena `try_alloc`/`try_get` lalu
  dipanggil di samping handle `CAT0202`, closure
  Default dipanggil di samping handle `CAT0202`,
  Default di argumen `try_alloc` di samping
  handle `CAT0202`, self-store closure claimer
  dipanggil di samping handle `CAT0202`. Field
  `Map[Int32, Bag]`/`Queue[Bag]` derive Default
  dan `make[Map[Int32, Bag]]` di samping handle
  exact tanpa dispatch (run 0/0); field
  Arena/Pool/Anchor/Result derive Default
  ditolak bernama `CAT0109`.
- Map hybrid remove: alias `get`/`get_mut` dan
  scan yang me-remove di dalam semua `CAT0202`.
  Churn remove-heavy 4000 operasi nilai String
  owned (insert/remove/get/get_mut/scan) dan
  3000 operasi Hash konstan maksimum identik
  debug dan release (173 dan 107 baris).
- Strip/release: release stripped tanpa
  symtab/`.comment`, build-id/eh_frame/
  `.claw.artifact` utuh, rebuild debug di atas
  hasil stripped dan release lagi exact, output
  eksplisit symlink dan dangling symlink exact,
  churn Map release identik debug.

## Gate

Build produk clang 18.1.3 + LLVM SDK 23.1.3 rc=0
(inkremental sesudah edit: 2 TU ownership +
relink rc=0). Gate frontend penuh hijau: 1806
counted cases (1803 basis + 1 legal + 2 bad i48).
Fixture native exact debug dan release (79 baris
identik, release stripped). CTest
`native-direct-integration` lulus (106 detik).
Robustness 52 kasus dan alloc-fault 23 eksekusi
exact lulus. `run_all_tests.sh` berjalan sampai
seksi Windows argv lalu berhenti karena VM restart
menghapus `clang++` apt di tengah run (seksi
syntax inventory, PRD doc-test, documentation
command, dan native path sudah lulus sebelum itu);
seksi relevan sisanya dijalankan terpisah di atas,
run_all penuh tidak diklaim hijau di lane ini.
