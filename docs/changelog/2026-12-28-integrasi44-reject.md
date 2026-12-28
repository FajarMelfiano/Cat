# Integrasi44 lane false-reject + CLI progress — 28 Des 2026

Basis commit lokal `2ffbc40f` (union integrasi43).
Lane ini menutup false-reject residual tercatat
integrasi43 dan kosmetik progress CLI, tanpa sintaks
baru dan tanpa memutuskan keputusan yang belum
ratifikasi: tuple closure `CAT0113` dan generic method
`CAT0002` tetap staged bernama, keputusan final
`Set[fn]` opsi B dan kontrak Span `ref mut` tidak
berubah.

## CLI progress

Render progress pertama menunggu nama package dan
total langkah asli dikenal, jadi placeholder `app`
v0.1.0 dan total tebakan tidak pernah tampil; render
identik konsekutif (stage + counter + total sama)
didedupe, jadi `Checking` tidak lagi tampil dua kali
di counter yang sama. Urutan exact teruji PTY:
`Resolving [0/6]` … `Linking [6/6]` sebelum
`Completed`, multi-unit `[0/8]` … `[8/8]` dengan
Checking/ownership per unit, kegagalan sebelum load
tanpa baris progress sama sekali, dan non-TTY bersih
(`run_build_ux_tests.py`, termasuk test missing-input
PTY baru: rc=1 tanpa Building/Completed/counter).

## Probe RED di basis → exact

Semua probe legal di bawah ditolak `CAT0202` di basis
(residual tercatat changelog integrasi43; probe RED
dikonfirmasi di binary lane reject integrasi43) dan
exact sesudah lane ini, debug dan release
(`revise_i44_false_reject_native.cat`):

1. **Assign sibling ke tempat harmless dikenal.**
   `makers[0] = m`, `bag.f = m`, dan `v[0] = m` lewat
   Span writable dari alias/`ref mut` ditolak karena
   elemen lama yang di-drop tidak dikenal. Binding kini
   mengingat tempat elemen yang literalnya dikenal
   harmless (closure non-capturing, rekursif
   shape/tuple/Vec/Array/Map/Set; merge cabang =
   intersection, invalidasi saat call/assign menimpa
   tempat itu; tempat disjoint tetap dikenal). Assign
   sibling ke tempat harmless meretarget guard ke
   kontainer persis growth store; assign itu sendiri
   exempt dari guard yang baru diretarget
   (`siblingStoreGuardExemptions` terikat node store).
   Kontainer parameter/elemen lama tak dikenal tetap
   `CAT0202` (`revise_bad_i44_assign_param.cat`), pop
   sesudah assign sebelum carrier terakhir dipakai
   tetap `CAT0202`
   (`revise_bad_i44_assign_then_pop.cat`).
2. **Store sibling lewat helper terbukti keeping.**
   `stash(m, ref mut makers)` ditolak konservatif.
   Badan callee lokal (termasuk metode dan generik)
   kini dibuktikan: tepat satu store growth tak
   bersyarat `Q.push(P)`/`Q.alloc(P)` top-level atau
   forwarding ke helper terbukti (kedalaman ≤4), `P`
   hanya disebut di store, `Q` hanya di store + baca
   header, tanpa call lain. Guard meretarget ke
   kontainer caller dan pair-check provenance tidak
   melaporkan ulang alias yang sudah diputuskan
   retarget. Helper pop/drop tetap `CAT0202`
   (`revise_bad_i44_helper_pop.cat`), caller pop
   sesudah store tetap `CAT0202`
   (`revise_bad_i44_helper_caller_pop.cat`); helper
   insert/replace/assign-elemen sengaja tidak
   dibuktikan (elemen lama di-drop), dispatch/impor
   tanpa bukti badan tetap konflik.
3. **Self-store Span lokal/elemen/reassign dan
   get_mut.** Store closure peminjam sibling ke
   `h.fs[0]`/`h.fs.push(...)` lokal, lewat alias Span,
   Span reassign, `arm` lewat alias Span, dan payload
   `get_mut` di `arm` ditolak saat sibling tumbuh
   sesudah call terakhir closure tersimpan. Summary
   store-effect carrier kini mencatat slot tempat
   (`placePaths` terkomposisi, mis. `fs[]`), token
   guard baru ter-tag slot itu, dan guard release di
   last use slot persis mekanisme call-then-push
   integrasi43. Tumbuh sebelum call terakhir tetap
   `CAT0202`
   (`revise_bad_i44_span_store_call_after_grow.cat`).
4. **Alloc claimer + reset.** Claimer yang dibuat atau
   disimpan di samping handle hidup ditolak saat
   creation karena badan closure dicek dengan snapshot
   outer dan call claim di badannya memicu recheck
   tersemai root hidup, padahal claim terjadi saat
   invocation. Root claim hidup tidak lagi disemai di
   dalam badan closure literal; summary claim menamai
   root di kedalaman invocation dan tiap invocation
   site (langsung, ekstraksi, parameter helper,
   dispatch) tetap mengecek root hidup di sana.
   `arena.alloc(|| claim_len())` lalu `arena.reset()`
   di samping handle exact, claimer lokal tak dipanggil
   exact, call sesudah last use handle exact di check;
   call di samping handle (alloc+get+call, immediate
   invoke, lokal) tetap `CAT0202`
   (`revise_bad_i44_claimer_call_beside_handle.cat`).

## Residual jujur

- Self-store lewat helper generik
  (`stash[T](make(ref self.xs), ref mut self.fs)` di
  `arm` maupun lokal) tetap `CAT0202` di pembuatan
  `ref mut self`; bentuk polosnya exact sejak basis.
  Sibling store lewat helper generik exact (butir 2).
- Assign sibling kedua ke field disjoint sesudah
  assign sibling pertama (`bag.f = m; bag.g = n`)
  tetap `CAT0202`; tempat harmless field kedua
  dikenal, tetapi guard/clone container dari store
  pertama belum exempt di semua jalur acquire.
- Assign sibling lewat slot Arena `try_get_mut`
  tetap `CAT0202` ("Cannot drop `slot`…").
- Tuple closure `CAT0113` dan generic method
  `CAT0002` tetap staged bernama.

## Gate

- Build produk Release SDK LLVM 23.1.3: rc=0,
  0 warning.
- Build no-LLVM (`CLAW_WITHOUT_LLVM=ON`) SDK LLVM
  23.1.3: rc=0, 0 warning.
- Build clang sistem Ubuntu 18.1.3 (produk, LLVM SDK
  23.1.3): rc=0, 0 warning, 146/146.
- Frontend penuh: 1752 counted cases, rc=0 (produk). ctest subset produk 5/5 (mir-analysis, driver-fs, syntax-form-inventory, frontend-inventory-audit, diagnostic-quality).
- CLI build-UX PTY: pass (urutan progress exact
  6/6 dan 8/8 sebelum Completed, missing-input bersih).
- Fixture `revise_i44_false_reject_native.cat` exact
  debug dan release, output sama dengan registrasi;
  enam fixture bad `CAT0202`.
- Lampiran sintaks tetap 198 entri 127N/6C/63R/2?,
  tanpa entri/status baru; entri tuple closure
  diperluas cakupannya.

## Koreksi CI PR150

CI full-suite Release gagal di
`cli/run_cli_status_tests.sh`: assertion PTY lama
menuntut `\n` sebelum diagnostic parse, mengencode
perilaku placeholder lama. Kegagalan parse terjadi
saat load, sebelum nama package/total dikenal, jadi
kontrak baru memang diagnostic baris pertama tanpa
baris progress. Assertion diperbaiki ke kontrak
exact itu (diagnostic di posisi 0, tanpa
Building/Completed), dan guard interleave dipindah
ke kegagalan semantic sesudah load: progress
`Checking [1/6]` tertutup `\n` sebelum diagnostic
`CAT0101`, tanpa Completed/`[6/6]`. Reproduksi dan
gate lokal persis CI (Release, clang sistem Ubuntu
18.1.3, LLVM SDK 23.1.3): build 146/146 rc=0,
cli-status rc=0, robustness 52 kasus rc=0, frontend
1767 counted cases rc=0, diagnostic-format dan
build-UX rc=0, `run_all_tests.sh` penuh rc=0.
