# Integrasi42 audit2: self-store provenance antar-metode — 27 Des 2026

Lane audit-lanjutan di atas basis union lokal
`220089d9` (di atas i41 terkoreksi `8bda4791`, main
`e1dfb51f`), dari catatan lane false-reject: metode
yang memutasi field sibling lalu memanggil closure
field sendiri (`self.xs.push(..); self.fs[0]()`)
lolos check, dan komposisi install closure penangkap
field itu + metode tersebut diduga membaca buffer
basi. Terbukti eksekusi RED, diperbaiki di akar
komposisi summary antar-metode tanpa sintaks atau
semantik permukaan baru, tanpa keputusan desain baru.

## RED terbukti

```cat
shape Holder {
    fs: Vec[fn() -> Int32]
    xs: Vec[Int32]
}
fn make(xs: ref Vec[Int32]) -> fn() -> Int32 {
    val s = xs.span()
    return move || s[0]
}
implements Holder {
    fn arm(self: ref mut) {
        self.fs.push(make(ref self.xs))
    }
    fn go(self: ref mut) -> Int32 {
        scan i over 0..64 {
            self.xs.push(100 + i)
        }
        return self.fs[0]()
    }
}
fn main() -> Int32 {
    var h = Holder { fs: vec[], xs: vec[7] }
    h.arm()
    println(h.go())
    return 0
}
```

Basis: check lolos, debug mencetak `490084116`,
release `-122328292`, seharusnya `7` — buffer basi
terbaca sesudah `xs` tumbuh. Keluarga akar yang sama
juga RED di basis: arm lewat binding lokal dan lewat
helper `stash`, helper bebas `arm(ref mut h)`,
mutasi sibling langsung sesudah `h.arm()`, maker
`make_holder()` yang mengembalikan holder
self-referential lalu `h.go()` (debug `1058220688`),
escape closure penangkap owner lokal lewat parameter
(run `-41806539`), generic bound dispatch
`run_arm[T](v) { v.arm() }` lalu `h.go()` (run
`236066733`), dan bentuk imported workspace
`arm`/`make_holder` (run `2113844917`/`-481797295`).
Bentuk direct install (`h.fs.push(make(ref h.xs))`)
sudah `CAT0202` di basis dan tetap begitu. Claim
sudah konservatif di basis (probe arm claimer +
claim bersamaan caller/metode tetap `CAT0202`);
lane ini tidak mengubah claim.

## Akar dan perbaikan

Tiga lubang satu keluarga. Pertama, store-effect
summary tidak membawa path dan adoption membuang
source yang sama dengan target, jadi self-store
(`arm` menyimpan closure penangkap `self.xs` ke
`self.fs`) tidak memasang guard apa pun di caller.
Kedua, provenance owner lokal tidak dinamai di
equation sema/workspace, jadi return holder dan
escape lewat parameter kehilangan guard/escape-nya.
Ketiga, return self-referential tidak punya summary,
jadi binding penerima tidak meng-guard sibling-nya
sendiri.

Perbaikan summary internal: `ViewSourceExpr`
membawa `selfPaths` (path di dalam value sendiri yang
mungkin dipinjam closure tersimpannya) dan
`localPaths` (owner lokal + path di dalamnya);
`StoreEffect` membawa `sourcePaths` dan `selfPaths`;
signature membawa `viewReturnSelfPaths`. Plumbing
penuh di equation/evaluation/fixpoint store-effect/
forward composition/return refinement/specialization
sema dan di export walk workspace (termasuk return
nominal fn-deep, lift local-path input call, dan
join yang mempertahankan path bernama), lalu adoption
ownership memasang guard token presisi path
(`[xs]`, bukan whole-root) terikat carrier target,
termasuk guard tertunda untuk binding penerima
maker. Bound dispatch di dalam body generik dicatat
sebagai forward contract: evaluasi generik
konservatif atas semua input termasuk self, dan
specialization per-call menyelesaikan implementasi
yang diterima sehingga arm owned exact dan arm
self-store ter-guard presisi. Escape owner lokal
lewat parameter/return dilaporkan `CAT0202` di
definisi; alias parameter dan handle static-claim
tidak dinamai sebagai owner lokal (guard-nya sudah
bepergian lewat summary parameter/claim).

## Pasangan legal exact dan fixture

`revise_self_store_provenance_native.cat` exact
debug+release `42 7 11 7 7 42`: arm owned + `go`,
arm self-borrow call-only + pertumbuhan sibling
disjoint `ys`/`fs`, maker self-referential
call-only, arm borrow eksternal + `go` (mutasi owner
eksternal tetap `CAT0202`), generic dispatch arm
owned + `go`. Enam fixture bad semantic
`revise_bad_self_store_*.cat` (arm+go, arm+mutasi
langsung, helper bebas, return+go, escape parameter,
dispatch+go) semuanya `CAT0202`. Probe successor
lain: wrapper `arm2`, nested `o.inner.arm()`,
elemen `bag.hs.push(make_holder())` lalu mutasi
lewat Span, dan imported workspace arm/make_holder
semuanya tertolak; direct install yang basis tolak
tetap tolak. Call-then-push sibling sesudah arm
tetap konservatif, konsisten dengan direct install
di basis; tidak dilonggarkan tanpa keputusan desain.

## Gate

Build produk LLVM 23.1.3 incremental rc=0, 0
warning; build no-LLVM (`CLAW_WITHOUT_LLVM=ON`)
rc=0, 0 warning; frontend penuh 1728 counted cases
(basis 1721 + 7 fixture baru); ctest
`mir-analysis`, `syntax-form-inventory`,
`frontend-inventory-audit`, `diagnostic-quality`,
`native-object-api`, `native-direct-integration`
6/6 lolos; 7 file C++ berubah `-fsyntax-only`
clang18 18.1.3 rc=0, 0 warning. Lampiran sintaks
tidak berubah (perilaku permukaan yang
didokumentasikan tidak berubah; yang berubah hanya
komposisi yang sebelumnya lolos tidak aman kini
`CAT0202`). Indeks changelog basis aktual 410
entri, lane ini membuatnya 411; union menyesuaikan.
