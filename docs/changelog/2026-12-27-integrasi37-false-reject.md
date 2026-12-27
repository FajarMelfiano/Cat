# Integrasi37 lane false-reject — 27 Des 2026

Lane di atas basis `b0dbd425` (union integrasi36).
Dua residual false-reject integrasi36 diprobe RED di
basis, lalu diperbaiki di akar provenance/writable
proof tanpa melemahkan pasangan berbahayanya:
consume/mutasi sibling sebelum last use closure dan
store lewat Span shared/contract tetap `CAT0202`.
`Set[fn]` opsi B final dari integrasi36 tidak diubah.

## Destructure pasangan tak terbukti: exact ter-guard

RED basis: destructure tuple parameter, hasil contract
dispatch, dan hasil maker impor ditolak `CAT0202`
"Cannot destructure a maker and its result apart",
karena elemennya tidak terbukti independen. Pasangan
`fn` lewat `foreign c` sudah ditolak di tipe
`CAT0115`, jadi tidak ada pasangan yang bisa tiba
lewat foreign. Probing menemukan lubang lama:
destructure wildcard yang membuang maker
(`val (_, f2) = p` atas pasangan maker/result lokal)
lolos check dan run menghasilkan nilai basi.

Perbaikannya bukan penolakan blanket dan bukan
independensi karangan: destructure tuple yang
elemennya tidak terbukti independen memasang guard
mutual — tiap closure terekstrak memegang token
`ref` berakar di tiap binding sibling owned
non-scalar non-view, sehingga sibling tidak boleh
di-consume/dimutasi/drop sebelum last use closure;
operasi berbahaya itulah yang tetap `CAT0202`.
Discard elemen owned non-scalar di samping closure
terekstrak ditolak bernama `CAT0202` karena elemennya
drop di destructure dan tidak bisa di-guard; lubang
wildcard tertutup. Elemen yang terbukti independen
(literal, call berbadan lokal, binding terbukti)
tidak memasang guard, jadi presisi integrasi36 —
termasuk consume satu elemen sebelum call elemen
lain — dipertahankan. Untuk impor, bukti
independensi badan pendefinisi `share` dibawa di
signature ekspor; contract dispatch dan maker tanpa
summary tetap jalur ter-guard.

Bukti: `revise_tuple_destructure_unproven_native.cat`
(parameter, contract, maker/result lokal,
branch-mixed) dan `revise_imported_pair_span_workspace/`
(maker impor terbukti independen, consume elemen
sebelum call elemen lain) exact debug+release;
negatif consume sibling/maker lalu call
(`revise_bad_tuple_destructure_param_pair.cat`,
`revise_bad_closure_maker_tuple_destructure.cat`,
`revise_bad_tuple_destructure_branch_mixed.cat`) dan
discard elemen
(`revise_bad_tuple_destructure_discard_element.cat`)
tetap `CAT0202`.

## Span polos hasil call terbukti writable: exact

RED basis: `view_of(fs: ref mut Vec[fn]) -> Span[fn]`
lalu `view[0] = f` ditolak `CAT0202` mutate owner
selagi borrowed; bentuk closure literal, method
`self.xs.span()`, generik, `Maybe[Span]` lewat
forwarder + pick, dan impor `view_of` ditolak sama.

Perbaikannya bukti dari badan callee: call return
plain `Span[T]`/`Maybe[Span[T]]`/`Result[Span[T], _]`
terbukti writable bila semua jalur return menurunkan
Span dari sumber unique mutable — place/parameter
`ref mut`, sub-span dari Span terbukti writable,
forwarding call terbukti, wrap `Some`/`Ok`, if/pick
semua cabang (termasuk cabang dua sumber dan return
di dalam cabang), binding lokal terbukti, payload
pick/try dari Maybe terbukti. Rekursi forwarding
dibuktikan greatest-fixpoint (induksi pada base
case; base shared menghapus dirinya lalu semua yang
forward ke sana). Untuk impor, bukti badan
pendefinisi dibawa di signature ekspor. Sumber
shared, contract dispatch, dan foreign tetap tidak
terbukti dan read-only.

Bukti: `revise_span_call_writable_native.cat`
(forwarder lokal, forwarding, closure literal,
branch merge dua sumber, Maybe pick, generik,
method, rekursi) dan workspace impor di atas exact
debug+release; negatif store lewat Span shared
(`revise_bad_span_call_shared_replace.cat`), mutasi
owner selagi view hasil call hidup
(`revise_bad_span_call_mutate_call.cat`), dan store
lewat Span contract dispatch
(`revise_bad_span_contract_replace.cat`) tetap
`CAT0202`.

Residual jujur: Span contract dispatch tetap tidak
terbukti writable (tidak ada badan untuk dibuktikan);
pasangan `fn` foreign tetap `CAT0115`; consume
sibling pasangan tak terbukti sebelum last use
closure tetap `CAT0202` konservatif (termasuk
menyimpan kedua elemen ke kontainer berurutan dan
return result selagi maker lokal); `Set[fn]`/
`Map[fn, V]` tetap ditolak final `CAT0109` bertutor wrapper
identitas eksplisit (opsi B).

## Gate

Toolchain: clang/clang++ SDK LLVM 23.1.3
(`~/workspace/tools/LLVM-23.1.3-Linux-X64`), ninja
portable 1.12.1. Frontend 1639 counted cases
(1632 basis + 7: 3 pass native, 4 fail semantik).
CTest relevan tanpa property-fuzz-gate: 16/16
(driver-fs dan native-object-api hijau pada rerun
sesudah `/tmp` penuh oleh lane lain dibersihkan
seperlunya dan target test-nya dibangun). Tiga
fixture native baru exact debug+release dengan
stdout terdaftar. Lampiran sintaks tetap 197 entri
126N/6C/63R/2?, ledger G2 101/509; entri Span dan
field tuple closure diperluas tanpa entri/status
baru.
