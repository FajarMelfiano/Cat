# Batch integrasi 43: tiga lane di atas integrasi 42 — 28 Des 2026

Union audit, false-reject, dan perf di atas
integrasi42 `771e1f78` (main `1aad1a80`, PR #148).
Tidak ada sintaks/entri/status baru; lampiran tetap
198 entri 127N/6C/63R/2?, ledger 101/509, basis
lampiran naik ke `771e1f78`.

Isi lane:

- Audit: store claimer/provenance lewat carrier
  (payload `get_mut`/`try_get_mut`, parameter
  `ref mut Span`, Span contract) dan dispatch
  terforward (claimer dibuat implementasi lalu
  disimpan lewat bound dispatch; self-store lewat
  wrapper/metode/generik bersarang/impor) lolos di
  basis lalu panic `already taken` atau membaca
  buffer stale — ditutup `CAT0202` di tempat
  ultimat; pasangan legal exact debug+release.
- False-reject: reset field `Arena[fn]`/`Pool[fn]`
  sendiri, store bound dispatch berantai dua lapis
  generik, call-then-push sibling sesudah arm
  (guard release di slot simpan), kedalaman claim
  exact sampai 256 (batas nesting parser), dan
  wrap sibling literal Map kunci terbukti beda
  exact; pasangan berbahaya tetap `CAT0202`.
  Tuple closure `CAT0113` dan generic method
  `CAT0002` tetap staged bernama.
- Perf: `ClaimEnv.aliases` menjadi
  `PersistentEnvMap` dan merge fork menjadi union
  trie; depth200 membaik di empat bentuk
  (scan-rebind −2%, loop-carrier −11%,
  carrier-live −8%, scan polos −5% sesi
  interleaved lane), rasio penggandaan masih
  2,15–3,22×, belum linear.

Resolusi union: `evalForward` sema menggabungkan
dua pemicu re-evaluasi persamaan callee — type
arguments tertangkap di forward (audit, sah di
fixpoint generik) dan komposisi instansiasi
tercatat khusus rantai spesialisasi per-call
(false-reject, tidak mengontaminasi efek generik)
— lewat satu jalur `evalEffectAt` agar locals,
slot simpan, dan sumber sadar-binding tetap exact
di kedua konteks. Situs alias payload audit
diadaptasi ke API `PersistentEnvMap` perf
(union-insert, semantik sama).

Gate union: build produk + no-LLVM + fuzz harness
SDK LLVM 23.1.3 dan produk clang sistem 18.1.3,
semua 0 warning; frontend 1745 counted cases
(1728 basis + 12 audit + 5 false-reject); probe
kombinasi union — arm claimer lewat dua lapis
generik dan store sibling lewat payload `get_mut`
lalu sibling tumbuh dan closure dipanggil lagi
tetap `CAT0202`, reset sesudah arm exact, handle
hidup sebelum arm lalu reset tetap `CAT0202`,
call-then-push lewat payload `get_mut` tanpa call
kedua masih konservatif `CAT0202` (slot simpan
payload tidak bernama, residual aman).
`run_all_tests.sh` penuh rc=0 (property fuzz 922,
coverage fuzz 6000 tanpa temuan, robustness 48,
doc/CLI/MIR/native/alloc-fault/composition);
ctest produk 17/17, no-LLVM 7/7; checker lampiran
198 entri 127N/6C/63R/2? dan validator ledger
PASS pada basis `771e1f78`.

Residual jujur: perf belum linear; false-reject
konservatif assign elemen/field/Span sibling,
store sibling lewat helper, store Span lokal/
elemen field/reassign, generic stash self-store
di `arm`, call-then-push lewat payload
`get_mut`, saturasi claim komposisi rekursif,
reset field closure sendiri sesudah alloc claimer
di samping handle hidup; keputusan belum
ratifikasi tidak diputuskan sepihak.
