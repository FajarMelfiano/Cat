# Integrasi40 lane false-reject — 27 Des 2026

Lane di atas basis `d51b6fb2` (union integrasi39,
tree `2918ac5e`), menginkorporasi koreksi basis
lampiran `c15bf348` (tree `4ab17cc6`, cherry-pick
lokal `669e4f11`; hanya
`docs/language/syntax-appendix.md`). Residual yang
diprobe berpasangan legal/berbahaya: summary
`unknown` non-simbolik konservatif, tuple closure
`CAT0113`/`CAT0111` staged, generic method ditolak
parser, Span contract generik (belum diputuskan
pemilik bahasa, tidak diputuskan/diimplementasikan
di lane ini), consume sibling konservatif, dan
successor alias residual. Yang bisa exact tanpa
keputusan desain baru adalah consume sibling dan
last-use carrier tuple; sisanya tetap staged/
konservatif bernama di bawah.

## Consume sibling: wrap, store parameter/inner, try_push, view-capture

RED basis: pasangan destructure tak terbukti
`(m, f)` (`f` mungkin meminjam environment `m`)
ditolak `CAT0202` untuk semua bentuk consume `m`
selain store growth kontainer lokal integrasi38 —
wrap `Some(m)`/field shape/`Anchor.new(m)`/tuple/
elemen Array, store ke kontainer parameter
`ref mut`, store ke kontainer inner-scope (sibling
hanya dipakai di dalam scope), `try_push` ke hasil
terikat, dan pemilik tangkapan view
(`val s = text.as_str()`, `f` menangkap `s`,
`texts.push(text)`).

Akarnya satu: guard sibling hanya retarget untuk
store growth lokal. Perbaikan di akar yang sama,
tanpa sintaks/semantik baru: elemen heap-stable
(Fn/Anchor/String/Vec/Queue/Map/Set/Arena) yang
di-wrap ke binding agregat, di-store growth ke
kontainer parameter (carrier terbukti tidak escape
frame) atau kontainer inner-scope di luar loop, atau
di-`try_push` ke binding hasil, memindahkan buffer/
environment tanpa mengubah alamatnya, jadi guard
retarget ke binding/kontainer pengadopsi (kedua
tempat untuk `try_push`). Scope exit menolak carrier
yang masih dipakai sesudah pengadopsi inner-scope
drop. Pick/destructure pengadopsi mewariskan guard
ke binding payload (termasuk wildcard `_`), jadi
consume payload sebelum last use sibling tetap
`CAT0202`, sedangkan pick itu sendiri exact.
Sumber tangkapan view ikut ter-guard ke pengadopsi,
jadi memakai `s` sesudah kontainer di-pop tetap
`CAT0202` dan memakai `s` sesudah store sah.

Parity MIR yang ditemukan dan ditutup di lane ini:
maker lokal yang di-wrap/di-store (`val m = ...;
val f = m(); Holder { m: m }`, `makers.push(m)`)
lolos frontend tetapi ditolak MIR `CAT0201` — celah
lama sejak store sekuensial integrasi38. Move elemen
heap-stable ke storage agregat/kontainer kini
ditandai `storedElementMove` + destination di event
MIR (field/index store, payload choice, push/
try_push/alloc/try_alloc, `Anchor.new`, literal
Vec) dan gate borrow mengecualikannya untuk sibling
yang root-nya elemen itu, persis analog plain maker
move; argumen user call, return, insert/replace
tidak ditandai dan tetap separasi. Growth kontainer
pengadopsi sesudah store (`makers.push(other)`,
`arena.alloc(other)`) juga exact di MIR: growth
tidak men-drop elemen, jadi environment slot sibling
selamat, sedangkan Span/view atas kontainer yang
sama tetap konflik realokasi.

## Last-use carrier tuple

RED basis: `val p = (move || s[0], 1); println(p.0());
a.push(4)` ditolak `CAT0202` padahal carrier shape
exact, dan bentuk bersarang/ekstrak copy sama.
Akarnya dua lapis: walker last-use frontend tidak
mengenal proyeksi tuple sebagai direct closure place
dan membaca field plain (`p.1`) sebagai escape
carrier; dan lowering MIR memecah drop tuple menjadi
ekstraksi field di scope exit sehingga binding tuple
terlihat dipakai sampai akhir scope di gate borrow.
Perbaikan: proyeksi tuple adalah direct closure
place seperti field shape, baca field plain adalah
use root non-escaping, dan drop tuple adalah satu
drop utuh (drop glue backend sudah rekursi ke field,
seperti bentuk kondisionalnya). Mutasi pemilik
sebelum `p.0()` tetap `CAT0202`.

## Bukti

Fixture native `revise_pair_wrap_store_native.cat`
(wrap Maybe/shape/Anchor/tuple/Array, kontainer
parameter, kontainer inner-scope, `try_push` terikat,
view-capture String dan Vec, last-use carrier tuple,
wrap inner String) exact debug+release, stdout 29
baris cocok registrasi. Sembilan fixture bad baru
tetap `CAT0202` dari guard yang dimaksud: consume
holder, pick lalu consume payload, pop kontainer
parameter, return sibling sesudah store parameter,
store sibling keluar dari inner scope, drop
kontainer view-capture, consume elemen hasil
`try_push`, mutasi sebelum call carrier tuple, dan
sibling dipakai sesudah wrap inner drop. Probe
tambahan: wrap bersarang `Some(Some(m))`, wrap
assign, growth sesudah wrap Vec/store lokal/Arena,
dan destructure tuple wrap exact; pop sesudah wrap
Vec, consume sesudah wrap assign, `try_push` sebagai
scrutinee pick langsung, inner-scope di dalam loop,
sibling disimpan lalu pop kontainer parameter, view
dipakai sesudah kontainer drop, wildcard pick lalu
sibling dipakai, dan destructure lalu consume elemen
tetap `CAT0202`; push di bawah Span hidup tetap
`CAT0202`.

Gate lane: build produk Release (LLVM SDK 23.1.3,
ninja portable) 0 warning; frontend penuh 1678
counted cases lolos (10 kasus baru lane ini: 1 pass
+ 9 fail); ctest `mir-analysis`, `driver-fs`,
`syntax-form-inventory`, `frontend-inventory-audit`,
`diagnostic-quality`, `native-object-api`, dan
`native-direct-integration` lolos. Lampiran sintaks:
entri closure field tuple diperluas tanpa entri/
status baru (tetap 197 entri, ledger 101/509), basis
header `d51b6fb2` dari koreksi `c15bf348`.

## Residual decision-ready, tidak dikarang

- Summary `unknown`/saturasi kedalaman claim:
  invokasi parsial melewati cap 64 di samping handle
  hidup tetap konservatif `CAT0202` (invokasi penuh
  tetap ditolak, tanpa handle sah). Exact-nya butuh
  representasi kedalaman exact untuk rantai
  non-rekursif dengan saturasi hanya saat siklus,
  atau cap lebih tinggi dengan biaya perf terukur —
  menaikkan cap begitu saja bukan perbaikan akar.
- Tuple closure disematkan ke tipe lain tetap
  `CAT0113` staged (elemen Vec/Queue, payload
  Maybe/Result/choice, nilai Map, field shape) dan
  closure borrow-capture di tuple/storage tetap
  `CAT0111`/`CAT0114`; Array/Anchor tuple sudah
  exact. Implementasinya butuh keputusan permukaan
  drop glue semua kontainer.
- Generic method dengan parameter tipe sendiri tetap
  ditolak parser `CAT0002` bertutor; permukaannya
  keputusan desain baru.
- Span contract dispatch generik tetap `CAT0202` dan
  belum diputuskan pemilik bahasa; lane ini tidak
  memutuskan/mengimplementasikannya.
- Store sibling lewat helper (`stash(m, ref mut
  makers)`) tetap `CAT0202`: summary store-effect
  yang ada hanya membuktikan may-store, bukan
  remain-stored sampai return (helper bisa push lalu
  pop/drop). Butuh summary remain-stored.
- `Map.insert` sibling, assign elemen Array/field
  yang men-drop elemen lama, dan `try_push` tanpa
  binding hasil langsung (scrutinee pick, return,
  temporary bersarang) tetap konservatif: elemen lama
  yang drop belum terbukti aman secara umum.
- Successor alias staged permukaan tidak berubah:
  field tuple `ref mut` `CAT0111`, method return
  `ref mut` `CAT0114`, rebind binding `ref mut`
  `CAT0112`, borrow elemen Vec langsung `CAT0114`
  (lewat Span). Bentuk alias lain yang diprobe
  (branch, `Map.get_mut`, elemen Array, field shape,
  identity closure) sudah exact di basis.
