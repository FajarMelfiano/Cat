# Integrasi38 lane false-reject — 27 Des 2026

Lane di atas basis `ffca3e17` (union integrasi37).
Tiga residual diprobe di basis: Span contract
dispatch tidak terbukti writable, consume sibling
pasangan tuple tak terbukti sebelum last use closure
konservatif `CAT0202`, dan tuple-`fn` `CAT0111`/
generic method staged. Yang terbukti sound tanpa
keputusan desain baru diperbaiki; sisanya dilaporkan
decision-ready di bawah, tidak dikarang.

Probe basis yang sudah exact dan tidak diubah:
dispatch contract pada receiver konkret (lokal dan
impor `share`, bukti badan impl terbawa), pasangan
sebagai dua argumen call yang sama, consume sibling
di cabang yang closure-nya hanya dipakai di cabang
sebelah, dan rename sibling (`val m2 = m`).

## Store berurutan ke kontainer lokal: exact ter-guard

RED basis: `makers.push(m)` lalu `results.push(f)`
(atau keduanya ke Vec yang sama) ditolak `CAT0202`
karena sibling guard menganggap store itu consume.
Padahal elemennya tidak di-drop/dimutasi: ia pindah
ke kontainer lokal yang hidup melewati last use
sibling, dan tipe elemennya heap-stable (environment
closure, sel Anchor, buffer String/Vec), jadi move
itu sendiri tidak men-stale view yang mungkin
dipegang sibling.

Perbaikannya retarget guard, bukan pelemahan: store
growth (`push` Vec/Queue, `alloc` Arena/Pool) elemen
heap-stable ke kontainer lokal terbukti (binding
owned atau alias `ref mut` yang resolve ke root
lokal) di scope sama/luar scope carrier memindahkan
root token guard sibling ke binding kontainer.
Sesudah itu kontainerlah owner yang dibekukan:
drop/assign/pop/index-assign/consume kontainer atau
return sibling sendirian sebelum last use tetap
`CAT0202`. Growth berikutnya (`push`/`alloc` lagi)
sah karena hanya menyalin header elemen dan tidak
men-drop apa pun; view/Span asli atas kontainer
tetap konflik dengan growth. `try_push`/`try_alloc`
(bisa mengembalikan elemen), `insert` (bisa men-drop
nilai lama), `replace`, kontainer parameter/static/
tak terbukti, dan kontainer inner-scope tetap
`CAT0202` konservatif. Alias provenance parameter
`fn` polos untuk call store yang sama diputuskan
oleh retarget ini, bukan ditolak ulang.

Bukti: `revise_pair_sequential_store_native.cat`
(dua Vec, satu Vec bersama + growth, Arena alloc,
sibling Anchor) exact debug+release; negatif drop
kontainer, inner-scope, dan return satu elemen
(`revise_bad_pair_store_drop_container.cat`,
`revise_bad_pair_store_inner_scope.cat`,
`revise_bad_pair_reassemble_return_single.cat`)
tetap `CAT0202`, dan tiga fixture buruk lama yang
bentuk push-nya kini legal diubah ke bentuk drop
kontainer yang tetap berbahaya.

## Rakit ulang pasangan + `return None`: exact

RED basis: destructure pasangan parameter lalu
`return (m, f)` (atau shape berisi keduanya, atau
lewat binding tuple lokal) ditolak `CAT0202` escape
tak terbukti, padahal return tuple utuh tanpa
destructure exact. Akarnya binding pattern tuple
tidak mewarisi may-set provenance nilai tuple-nya,
tidak seperti payload pick/try yang sudah mewarisi
scrutinee-nya. Kini elemen terekstrak membawa
may-set utuh tuple-nya; return bersama meneruskan
sumber parameter, sedangkan return satu elemen
sendirian tetap ditolak guard sibling ownership
yang root-nya binding sibling. Bentuk terkait yang
sama akarnya: `return None` di samping
`return Some(f)` untuk `Maybe[fn]` ditolak escape
karena `None` hanya dikenali tak-berpayload untuk
carrier borrow, bukan carrier `fn`; kini keduanya
terbukti tak meminjam owner.

## Residual decision-ready (tidak dikarang)

- Span contract dispatch generik (`use_view[T](h:
  ref mut T) with T: Viewer`, store lewat
  `h.view()`) tetap `CAT0202`. Receiver konkret
  sudah exact dari bukti badan impl; yang belum ada
  adalah jaminan di signature contract itu sendiri,
  karena impl sah hari ini boleh mengembalikan Span
  dari sumber shared. Tiga jalan, keputusan pemilik
  bahasa: (1) ejaan return `ref mut Span[T]`
  diratifikasi khusus contract (permukaan menunjukkan
  efeknya, impl wajib membuktikan derivasi `ref mut`,
  Span polos tetap seperti sekarang); (2) kewajiban
  implisit `self: ref mut -> Span[T]` berarti
  writable (impl shared yang sah hari ini jadi
  ditolak, efek tak terlihat di permukaan);
  (3) penundaan per-instansiasi (badan generik baru
  diputuskan di instansiasi konkret, melawan prinsip
  generik dicek di definisi). Rekomendasi lane: (1).
- Tuple closure disematkan ke tipe lain (field shape,
  elemen Vec, argumen generik) tetap `CAT0113`
  staged dan closure borrow-capture di tuple tetap
  `CAT0111`; generic method dengan type parameter
  sendiri tetap ditolak parser bernama. Keduanya
  kelengkapan implementasi/permukaan, bukan celah:
  mengerjakannya berarti drop glue tuple-owned di
  semua kontainer atau permukaan generik metode baru,
  di luar irisan false-reject ini.
- Consume sibling yang benar-benar men-drop elemen
  (sink call, discard, return sibling sendirian)
  tetap `CAT0202` karena memang berbahaya; store
  sibling String lewat capture view (`val s =
  text.as_str()` lalu closure atas `s`, kemudian
  `texts.push(text)`) tetap konservatif karena
  capture source-nya binding view, bukan owner-nya.

## Gate

Toolchain: clang/clang++ SDK LLVM 23.1.3
(`~/workspace/tools/LLVM-23.1.3-Linux-X64`), ninja
portable 1.12.1. Build produk Release 0 warning.
Frontend penuh: 1650 counted cases (1646 basis +
4: 1 pass native, 3 fail semantik). Suite native
direct penuh lolos (fixture baru exact debug+release
dengan stdout terdaftar), CTest relevan 5/5
(mir-analysis, driver-fs, syntax-form-inventory,
frontend-inventory-audit, diagnostic-quality).
Lampiran sintaks tetap 197 entri 126N/6C/63R/2?,
ledger G2 101/509; entri field tuple closure
diperluas tanpa entri/status baru. Indeks changelog
tidak diedit tangan (digenerate ulang oleh proses
integrasi).
