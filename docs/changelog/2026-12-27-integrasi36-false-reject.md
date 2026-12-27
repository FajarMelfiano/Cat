# Integrasi36 lane false-reject — 27 Des 2026

Lane di atas basis `4870b063` (integrasi35). Tiga
residual false-reject konservatif integrasi35 diprobe
RED di basis, lalu diperbaiki di akar presisi
provenance/guard tanpa melemahkan pasangan
berbahayanya: mutasi-lalu-call tetap `CAT0202`.
`Set[fn]` tidak diputuskan; tetap staged wrapper
`CAT0109`.

## Successor alias hasil call / Span writable: exact

RED basis: `val r = id(ref mut fs)` (closure identity
mengembalikan `ref mut`), `val r = pool.get_mut(id)`,
`arena.get_mut`, Span writable di atas alias lalu
`fs.push`, Span di atas `Pool.get_mut` lalu
`pool.get`, dan `try pool.try_get_mut(pid)` semuanya
ditolak `CAT0202` sesudah last use alias, padahal
bentuk langsungnya exact. Bentuk harfiah
`fn get(fs: ref mut Vec[fn]) -> ref mut Vec[fn]`
tetap `CAT0114` (safe function tidak boleh return
`ref mut`) dan Span polos hasil call tetap tidak
terbukti writable.

Akarnya walker last-use menganggap hasil call dan
derivasi Span `unknown`, sehingga alias escaping dan
token successor tidak release. Perbaikannya: walker
mencatat alias terbukti dari `get_mut`/`try_get_mut`,
`span()`/`try_span()` hanya dari receiver `ref mut`
terbukti, call dengan ringkasan sumber return
terbukti, dan closure literal berbadan single-tail
yang membuktikan alias parameternya (badan dengan
statement lain tetap unknown); argumen `ref`/`ref mut`
fn-deep ke closure tercatat diperlakukan seperti ke
callee bernama. Span shared/hasil call sengaja tidak
dilacak: `poke(f, ref mut view)` di atas Span shared
tetap `CAT0202`.

Menemukan bug native lama di jalur yang sama: closure
mengembalikan `ref mut Vec` menyalin header pointee,
sehingga push lewat hasil call tidak menumbuhkan
vector pemanggil. Return `ref mut` sekarang membawa
alamat owner (shared `ref` hanya untuk kind pointee
yang memang berjalan by-address sebagai parameter;
scalar/String/Span/Str tetap ABI salinan pointee),
dan hasil call view adalah identitas alamat.

Bukti: `revise_closure_successor_call_span_native.cat`
exact debug+release; negatif mutasi-lalu-call (alias
call dan Span) dan alias berakar parameter tetap
`CAT0202`.

## Pindah maker polos selagi result hidup: exact

RED basis: `val m2 = m` selagi result `f = m()` masih
hidup ditolak `CAT0202`, padahal environment hanya
berpindah binding. Perbaikannya: frontend menyimpan
token guard turunan sebelum consume dan me-retarget
root-nya ke binding penerima (binding, rantai
`val m3 = m2`, assign ke binding lama, maker
parameter yang dikembalikan sesudah result terakhir),
hanya bila penerima outlive result dan successor
clone-nya; MIR mengecualikan move Fn ke destinasi
plain dan me-retarget root borrower di flow state.
Move kontainer di bawah Span tidak ikut longgar.

Bukti: `revise_closure_maker_move_native.cat` exact
debug+release; mutasi sumber sebelum result call,
consume maker pindahan, dan pindah ke scope lebih
sempit tetap `CAT0202`. Test MIR lama yang menuntut
move slot closure konflik diperbarui ke semantik
baru plus pasangan drop-nya.

## Destructure dua closure independen: exact

RED basis: destructure pasangan dua closure
independen (literal lewat binding, hasil call
langsung/lewat binding, forwarding, maker closure)
ditolak pesan maker/result, karena stamp aggregate
tidak membedakan independen dari maker+result.
Perbaikannya bukti independensi eksplisit: relasi
elemen (parameter, dependensi environment, root
ekstraksi) dianalisis di badan callee lokal, semua
jalur return harus terbukti, branch merge adalah
AND/intersection; destructure yang terbukti
mengadopsi guard tiap elemen seperti biasa.

Bukti: `revise_tuple_destructure_independent_native.cat`
exact debug+release; mutasi-lalu-call tetap
`CAT0202`, pasangan maker/result lokal/call/branch
campuran tetap ditolak bernama.

Residual jujur: pasangan tuple parameter dan maker
impor/contract/foreign tanpa badan lokal tidak
terbukti independen, destructure-nya tetap ditolak
bernama; Span polos hasil call tetap tidak terbukti
writable; `Set[fn]`/`Map[fn, V]` tetap staged
`CAT0109` bertutor wrapper identitas eksplisit.

## Gate

Toolchain: clang/clang++ SDK LLVM 23.1.3
(`~/workspace/tools/LLVM-23.1.3-Linux-X64`), ninja
portable 1.12.1, CMake 3.28.3. Build produk penuh
0 warning. Frontend 1619 counted cases (1608 basis
+ 11: 3 pass native, 8 fail semantik). CTest relevan
tanpa property-fuzz-gate: 16/16. Lampiran sintaks
197 entri 126N/6C/63R/2?, ledger G2 101/509, basis
header `4870b063`.
