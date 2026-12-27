# Integrasi34 residual: scan/loop superlinear, alias kontainer closure, audit adversarial — 26 Des 2026

Integration batch 34 residual slice di atas basis `0b72f7be`
(batch integrasi 34: provenance parameter `fn` polos +
static claim). Empat residual diprobe satu per satu di
basis ini dan diperbaiki di akarnya tanpa keputusan desain
baru; keputusan tertunda tidak disentuh. Dua regresi
native yang sudah ada di basis (bukan dari slice ini)
ikut ditutup karena audit adversarial menemukannya:
tangkapan `move` carrier `ref mut` Pool dan ringkasan
pasangan konflik `share` yang tidak pernah terpasang.

## Loop/scan pengubah binding: eksponensial → polinomial

Terbukti di basis (Release, `claw check`): scan must-enter
bersarang yang tiap level me-rebind carrier berbeda
(`s{i} = a.span()`, semua dipakai sesudah) n=8 0,311 dtk,
n=12 5,607 dtk, n=16 timeout >15 dtk; loop berkondisi
pola sama n=12 7,703 dtk, n=16 timeout; satu carrier
di-rebind di scan terdalam n=16 13,118 dtk.

Akarnya perbandingan entry state pass kedua di
`checkRepeatedBody`: `activeBorrows` dibandingkan sebagai
list token, padahal rebind mencetak id token baru untuk
guard yang sama dan merge back-edge menyimpan token lama
+ baru, jadi list tumbuh tiap pass dan pass kedua selalu
jalan di tiap level bersarang. Pada scan must-enter,
release last-use di entry sudah membuktikan borrow lama
mati dan me-reset `lexicalBorrow`, jadi baseline guard
list bisa kosong sedangkan entry guard terisi guard yang
sama yang diciptakan ulang body.

Perbaikannya: guard dibandingkan sebagai identitas
(root/path/kind/identitas root, carrier key, sumber
tangkapan, `moveCarrierCapture`, `reservedPlace`; id
token dan id ancestor sengaja tidak ikut), satu arah —
entry guard harus tercakup baseline active guard,
baseline lexical guard, atau guard lexical yang sudah
ter-release **sebelum** loop (`releasedLexicalGuards`,
disnapshot di entry; guard yang baru release di dalam
body tidak menutupi entry guard). Guard baru sungguhan
dari body (closure pertama disimpan ke kontainer) tetap
memicu pass kedua. Bukti flow last-use di-cache hanya
pada konteks terstruktur yang persis sama (reuse lintas
cabang terbukti salah: mutasi sah di cabang yang tidak
memanggil closure), dengan memo transform segmen
terstruktur per carrier; indeks token release dibangun
sekali per statement dan cek fn-deep dibuat lazy.

Sesudahnya (Release, mesin yang sama, contention lane
lain): `scan_rebind_each` n=12 0,017 dtk, n=64 0,186,
n=128 0,516, n=200 1,299; `loop_carrier_cond` n=12
0,015, n=64 0,121, n=128 0,448, n=200 1,356;
`scan_rebind1` n=200 0,287. Eksponensial hilang, tetapi
carrier-per-level n=200 masih ±1,3 dtk dan superlinear
polinomial — tidak diklaim linear. Robustness menambah
scan/loop rebind carrier depth 64 dan scan must-enter
depth 200 / carrier-live depth 128 (timeout harness
10 dtk per kasus).

## Scan must-enter superlinear di gerbang borrow MIR

Terbukti di basis: `scan_plain` bersarang n=50 0,290 dtk,
n=100 0,886, n=200 4,222 (user ±0,993; atribusi fase
`mir-check` user ±0,979 dari total `check` ±0,993, jadi
gerbang borrow MIR dominan); carrier berbeda hidup
sesudah scan n=200 9,394 dtk.

Akarnya liveness `unordered_set<string>` dicopy/dihash
per block per revisit, urutan worklist stack yang
mempropagasi satu level nesting per ronde, `isAncestor`
DFS + hash set per event per borrow hidup, region
must-enter `unordered_set` + pencarian label linear per
scan, dan forward provenance map dicopy dengan equality
dalam per revisit.

Perbaikannya: borrow binding diberi bit index tetap,
liveness menjadi bitset dengan ringkasan gen/kill per
block, ancestor/reborrow parent bitset dihitung sekali,
region must-enter `vector<char>` + map label→block
sekali, worklist heap reverse-postorder (backward
descending, forward ascending), join predecessor mulai
dari present slot terbanyak, dan forward state shared
copy-on-write per slot (state tak berubah mengembalikan
pointer yang sama). Semantik fixpoint dipertahankan:
union unknown/anon-root, replace-equal keep pointer,
name fill, first-arrival liveness must-enter, provenance
exit-edge hanya dari back edge, try-fail mid-block.

Sesudahnya `scan_plain` n=200 0,303 dtk (dari 4,222);
carrier-live n=200 turun dari 9,394 ke kisaran ±2,3 dtk
pada run sebelumnya (angka gabungan gerbang MIR +
release/proof ownership, bukan MIR saja).

## Alias kontainer closure: false-reject last-use ditutup

Audit adversarial ±58 bentuk alias/ekstraksi/mutasi:
bentuk berbahaya di basis umumnya sudah benar ditolak
`CAT0202` (move kontainer, alias ref/ref-mut call sesudah
mutasi, Span alias, ekstraksi index/helper/field, Maybe
kontainer, Queue pop, Arena/Pool extract, closure
menangkap kontainer, nested Vec, replace extract, alias
store extract, helper store ke kontainer lain), dan
last-use ekstraksi/move/Span/replace/Queue-pop sudah
lolos. Yang terbukti false-reject `CAT0202` di basis
padahal mutasi sesudah last use: `val r = ref fs;
println(r[0]()); a.push(4)`, alias `ref mut`, alias
cabang/loop/field `ref bag.fs`/alias-of-alias/rebind/
dari ekspresi `if`, helper `call_first(ref fs)`, helper
ref kontainer + ref-mut scalar out, closure polos
`apply(f, ref mut out)` yang hanya menulis scalar, dan
identity helper mengembalikan `ref Vec[fn]`.

Akarnya walker last-use menandai `fs` escaping pada
`val r = ref fs`, argumen call `ref` kontainer fn
escaping (hanya `ref mut` yang non-escaping), closure
polos ke callee bernama escaping bila ada argumen
`ref mut`, dan `adoptClosureValue` early-return untuk
sumber view/Span sehingga alias tidak mengkloning guard
tangkapan ke binding alias — sekadar menandai sumber
non-escaping tanpa klon akan unsound karena guard sumber
bisa release sebelum call lewat alias.

Perbaikannya: alias binding mengkloning guard tangkapan
ke binding alias (eksklusi token lexical/view-authorizing
yang sudah ada memastikan klon tidak menduplikasi borrow
yang di-reborrow alias; hanya guard owner ultimat yang
travel dan berakhir di last use alias), argumen
`ref`/`ref mut` fn-deep ke callee bernama non-escaping,
dan closure/kontainer polos ke callee bernama yang
result-nya tidak mengandung fn non-escaping **hanya
bila semua successor store yang mungkin adalah tracked
local owned place** — receiver/argumen `ref mut`
may-contain-fn yang berakar parameter atau alias tetap
escaping, karena successor itu tidak mengadopsi klon
yang bisa di-release frame ini (bentuk forwarding ke
parameter kontainer terbukti false-accept tanpa batasan
ini dan kembali `CAT0202` sesudahnya). Callee
closure/foreign tetap escaping.

Bukti: `revise_closure_container_alias_native.cat`
exact debug+release (alias ref/ref-mut/field/
alias-of-alias/rebind/cabang, helper call, `apply`
scalar read sebelum mutasi, shape `CounterBag` scalar
write + return shape berisi closure last-use); negatif
`revise_bad_closure_container_alias_mutate_call`,
`revise_bad_closure_container_ref_arg_store_mutate`,
`revise_bad_closure_apply_store_mutate`,
`revise_bad_closure_apply_bag_store_mutate`,
`revise_bad_closure_param_store_successor` semuanya
`CAT0202` di suite frontend.

Residual jujur: store sah lewat successor alias masih
false-reject (`val r = ref mut fs; stash(f, r);
println(fs[0]()); a.push(4)` tetap `CAT0202`; bentuk
berbahayanya juga `CAT0202`, jadi sound tetapi belum
exact). Alias successor tidak diklaim exact.

## Escape closure MIR: successor/result type-aware

Audit lanjutan menemukan false-reject gerbang escape
MIR: `apply(f, ref mut out)` dengan `out: Vec[Int32]`
lolos, tetapi menambah `println(out[0])` sebelum mutasi
sumber membuatnya ditolak `CAT0202` padahal
`Vec[Int32]` tidak bisa menyimpan closure. Akarnya mode
carrier menyisipkan identitas turunan closure ke **semua**
argumen/receiver `ref mut` tanpa memeriksa tipe pointee,
lalu index scalar menjadi turunan dan `println` scalar
diklasifikasikan escape.

Perbaikannya `typeMayContainFn` type-aware: ekspansi
shape/choice dengan substitusi parameter tipe, generik/
abstrak dan nominal tak dikenal konservatif
may-contain, `Id[fn]`/`Anchor[fn]` handle bukan storage,
konstanta generik numerik bukan nilai, nominal rekursif
tidak infinite. Identitas turunan hanya propagate ke
argumen/receiver `ref mut` may-contain-fn, result call
turunan bila tipe result may-contain-fn (menutup return
`Bag { fs: Vec[fn] }`), ekstraksi field/index dan item
scan hanya turunan bila tipe hasilnya may-contain-fn.
Payload pick/try tetap konservatif (MIR tidak membawa
tipe payload langsung di struktur yang dipakai).

Probe adversarial sesudahnya: bentuk sah apply scalar
read, apply Bag scalar, apply Bag store last-use,
generic scalar out, Maybe none kill, return Bag
last-use, Span fn alias lolos; bentuk berbahaya apply
Bag store, closure callee store, generic stash fn, loop
rebind owner, loop store mutate, Maybe mutate use,
return Bag, Span fn alias tetap `CAT0202`; foreign
callee `CAT0115` bernama.

## Dua regresi basis yang ditutup audit

Keduanya terbukti gagal juga di basis `0b72f7be` murni
(checkout basis + rebuild), jadi bukan regresi slice
ini, tetapi native-direct-integration merah karenanya:

- Tangkapan `move` carrier `ref mut` Pool
  (`pick pool.try_get_mut(id) { Ok(cell) { val h = move
  || ... } }`, fixture
  `revise_closure_ref_owned_pointee_native`) ditolak
  `CAT0202` cannot create ref view of `pool`: klon
  tangkapan eksklusif `ref mut` pool dan kandidat
  provenance shared `ref` pool dari token lexical
  tangkapan adalah sibling descendant token scrutinee
  yang sama, dan kandidat di-acquire sebelum klon
  di-tag carrier. Perbaikannya klon pending di-tag
  sebelum akuisisi kandidat dan dedup kandidat
  menghormati guard eksklusif yang sudah ter-tag
  carrier yang sama (guard `ref mut` menutupi kandidat
  `ref` tempat yang sama); kandidat yang sudah ter-tag
  dilaporkan sebagai acquired agar binding carrier
  (Span[fn] writable dari `r.span()`) tetap memegang
  token lexical proven-mutable-nya.
- Ringkasan pasangan konflik `share` tidak pernah
  terpasang ke signature ekspor: walk body menghitung
  `fnConflictPairs`/`fnMutatedPaths`/`fnConflictProven`
  tetapi assembly ekspor tidak menyalinnya, dan early
  return untuk return scalar tanpa store target
  (`ok_last(f, ref mut text) -> USize`) melewatkan walk
  sama sekali, jadi importer menolak bentuk last-use
  exact secara konservatif
  (`revise_closure_provparam_workspace`). Perbaikannya
  kebutuhan ringkasan konflik fn (input may-hold-fn di
  samping input changeable) ikut menjalankan walk dan
  hasilnya disalin ke signature.

## Gate

Build produk 0 warning; frontend penuh 1577 counted
cases; robustness 48 cases; ctest relevan 6/6
(mir-analysis, syntax-form-inventory,
frontend-inventory-audit, diagnostic-quality,
property-fuzz-gate, native-direct-integration).
Tidak ada entri/status sintaks baru dan tidak ada label
G2 baru; lampiran sintaks mencatat delta cakupan saja.
Indeks `docs/changelog/README.md` tidak diedit tangan
(generatornya tidak ditemukan di repo; indeks digenerate
ulang oleh proses integrasi).
