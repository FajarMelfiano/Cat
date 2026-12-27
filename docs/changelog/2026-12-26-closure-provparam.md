# Provenance parameter `fn` polos — 26 Des 2026

Irisan batch integrasi 34 di atas basis `fe7addac`.
Keputusan desain yang sama dengan provenance `fn` implisit
batch integrasi 32 tetap berlaku: tanpa sintaks baru dan
tanpa lifetime di permukaan, compiler yang melacak sumber
closure. Irisan ini menutup jalur ketika closure yang
meminjam owner masuk parameter `fn` polos (atau nilai yang
mungkin memegangnya) bersama input lain yang memberi callee
kemampuan mengubah owner itu.

## Aturan

Panggilan yang memasangkan closure/carrier provenance dengan
`ref mut`, owned non-scalar, receiver method, atau input
generik yang mungkin mengubah owner yang sama dinilai dari
badan callee lokal secara exact, dari ringkasan pasangan
`share`/impor yang terbukti, atau konservatif `CAT0202`
bila callee closure/foreign/builtin/dispatch tidak punya
ringkasan terbukti. Mutasi sebelum pemanggilan/escape,
store lalu mutasi, forwarding helper, loop, cabang yang
memutasi sebelum call, closure bersarang, kontainer
(`Vec`/`Span`/`Array`/`Map`/`Queue`/`Arena`/`Pool`/
`Maybe`/`Result`/choice/tuple/field), generik, method,
hasil panggilan closure, dan maker parameter
`fn() -> fn() -> T` yang hasilnya meminjam environment
maker semuanya menjaga sumbernya. Owned owner yang drop
di frame callee selagi closure escape juga konflik.

Bentuk exact tetap sah: sumber berbeda, callee read-only,
mutasi sesudah pemakaian terakhir yang terbukti, cabang
disjoint, field disjoint, closure non-capturing/owned
capture, dispatch kontrak yang implementasi konkretnya
read-only, generik sumber berbeda, dan store sumber
berbeda atau mutasi sesudah last-use kontainer. Bila caller
masih memakai closure sesudah call, mutasi owner apa pun
di callee konflik walaupun mutasi itu sesudah last-use
di dalam callee.

Ekstraksi handle `fn` dari field/index adalah copy handle,
bukan partial move; guard provenance ikut ke binding tujuan
dan guard asal tetap ada. Menulis lewat tangkapan carrier
`ref mut` dengan meneruskannya ke parameter `ref mut`
ditolak `CAT0114` di `check`, sama seperti assignment dan
metode mutasi lewat carrier: environment memegang snapshot
bit view, bukan slot owner. Tangkapan owned `var` yang
diteruskan ke helper `ref mut` tetap exact.

`share` menurunkan ringkasan pasangan konflik, path yang
diubah, dan efek store dari badan ekspor. Khususnya
`stash_len(ref text, ref mut box)` yang push closure ke
kontainer parameter kini mengikat guard sumber ke `box`
di importer, sehingga ekstraksi lalu mutasi sumber
ditolak sama seperti bentuk lokal.

## Akar implementasi

Ownership memindai alias sebelum argumen dievaluasi,
menunda hanya konflik borrow yang menyatakan ulang alias
itu, lalu memeriksa ulang badan callee lokal dengan token
guard seed pada parameter sumber. Ringkasan fungsi membawa
pasangan `(sumber, input yang diubah, path)` dan semua path
yang diubah untuk pemakaian caller sesudah call. Walk
workspace mencatat event use/escape/mutation dengan urutan,
cabang, dan loop, lalu mengomposisikan ringkasan sibling/
impor; callee tak terbukti menjadi pasangan konservatif.
Tidak ada alokasi atau salinan owner diam-diam dan tidak
ada sintaks lifetime baru.

## Bukti

Fixture frontend `revise_closure_provparam_exact.cat`
memin pasangan legal exact; negatif
`revise_bad_closure_provparam_*.cat` memin direct, Span
push, store callee, helper forwarding, generik, `Maybe`,
method receiver, owned mutate/drop-escape, loop, nested
capture, closure callee, maker parameter, ekstraksi field,
serta workspace `share` direct dan store-effect, semuanya
`CAT0202`. `revise_bad_closure_ref_mut_write_arg.cat`
memin `CAT0114`. Native
`revise_closure_provparam_native.cat` dan
`revise_closure_provparam_workspace/` exact debug+release.

Residual jujur: `Set[fn]` tetap ditolak `CAT0109` karena
`fn` tidak mengimplementasikan `Hash`/`Equal`; alias ke
callee closure/builtin tanpa ringkasan terbukti konservatif;
dispatch kontrak di dalam ringkasan `share` dapat
konservatif; mengembalikan hasil maker bersama maker-nya
dalam tuple masih false-reject terukur; MIR/admission bukan
backstop khusus konflik pasangan ini, ownership AST adalah
gerbangnya. Lampiran sintaks memperluas cakupan entri
carrier closure yang sudah N tanpa entri/status/ledger baru.
