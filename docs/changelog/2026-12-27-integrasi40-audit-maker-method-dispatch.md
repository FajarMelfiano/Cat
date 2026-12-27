# Integrasi40 audit: maker closure dispatch, method helper-of-helper — 27 Des 2026

Lane audit di atas basis integrasi39 `d51b6fb2`
(tree `2918ac5e`) plus koreksi basis lampiran
`c15bf348` (tree `4ab17cc6`, hanya
`docs/language/syntax-appendix.md`). Probe RED dulu:
110 probe gaya pemakai nyata (stored dispatch
Array/Map/Queue/Maybe/Result/choice/Anchor/Arena/
Pool/shape bersarang, bound return, maker impor,
branch/pick/loop/scan/scope return, helper-of-helper
tiga tingkat/rekursif/mutual, nested 70/100/200,
generik/contract dispatch, ekstraksi kontainer/shape,
provenance `fn`, parity check/build/validate/llvm).
Dua keluarga bentuk lolos
`check`/`build`/`validate`/`llvm` di basis lalu
panic runtime `static value was already taken`
(exit 134). Semuanya ditutup di akarnya; pasangan
legal tetap exact. Tidak ada keputusan desain baru,
tidak ada entri/status sintaks baru, tidak ada label
G2 baru.

## Celah terbukti

- Maker closure yang mengembalikan dispatch closure
  (`val mk = || |f| apply(f)` lalu `mk()(|| claim_len())`
  di dalam closure lain di samping handle hidup Pool
  yang sama), termasuk ekstraksi dulu (`val g = mk()`),
  maker bersarang dua tingkat, maker tersimpan di
  Vec/shape, cabang/merge maker, maker yang
  mengembalikan helper bound, dan hasil maker sebagai
  argumen helper. Maker `fn` yang sama sudah tertolak
  di basis.
- Method polos yang meneruskan dispatch+claimer ke
  helper (`s.go(|f| apply(f), || claim_len())` dengan
  `go` memanggil `call_with`/`call_with2(g, f)`),
  termasuk forward ke method sendiri, cabang,
  method tersimpan di Vec, helper yang memanggil
  method, dispatch-saja dengan claimer literal di
  badan method, dan bentuk impornya. Method yang
  langsung `apply(f)`/`g(f)` dan helper-of-helper
  `fn` polos sudah tertolak di basis.

Akar pertama: routing dependensi closure
(`routeClosureClaimDeps`) memindahkan dependensi
panggilan milik dispatch yang dikembalikan maker
(depth 2) menjadi dependensi parameter enclosing,
sehingga argumen panggilan berikutnya dinamai
sebagai input enclosing yang tidak ada dan claim-nya
hilang. Akar kedua: komposisi summary hanya mencatat
argumen invokasi pada dependensi identitas seed bila
indeks seed sama dengan indeks dependensi; seed
parameter method bergeser oleh `self`, jadi argumen
invokasi yang diserahkan method ke helper dibuang
dan dependensi terkomposisi menamai dispatch yang
dipanggil tanpa argumen. Celah yang sama ada di walk
ekspor (`eventFromEffects`) untuk bentuk impor.

## Perbaikan

- `routeClosureClaimDeps` hanya meroute dependensi
  depth 0/1 (panggilan closure ini sendiri);
  dependensi lebih dalam menamai panggilan nilai yang
  dikembalikan closure dan tetap dependensi panggilan,
  dan dependensi parameter lebih dalam pada argumen
  closure ini tetap terkomposisi di call site closure
  ini.
- `applyClaimSummary` dan `eventFromEffects`
  mencatat argumen invokasi pada setiap dependensi
  identitas seed tanpa argumen, berapa pun indeks
  seed di namespace ini: memanggil nilai seed adalah
  memanggil parameter itu dengan argumen tersebut.

## Bukti fixture

Semua fixture bad di bawah lolos `check` di basis
(RED terverifikasi; dua bentuk pertama juga parity
check/build/validate/llvm lolos lalu run panic 134)
dan sekarang `CAT0202` di keempatnya; pasangan
legalnya tetap lolos check dan run exact
debug+release (output `12`):

- `revise_bad_static_claim_maker_closure_dispatch`,
  `revise_bad_static_claim_method_helper_dispatch`,
  `revise_bad_static_claim_imported_method_helper`.
- `revise_static_claim_maker_method_legal_native`:
  maker closure dispatch, method helper-of-helper,
  dan maker tersimpan Vec di samping Pool lain.

Probe lain tertutup di basis atau sesudah perbaikan:
stored dispatch semua kontainer, bound return,
branch/pick/loop/scan/scope/else-if/nested-if maker,
helper tiga tingkat/rekursif/mutual, generik dan
contract dispatch (termasuk bound generik),
ekstraksi claimer kontainer/shape, nested penuh
70/100, dan provenance `fn` lewat bentuk-bentuk di
atas. Bentuk yang tertolak bernama di basis tetap
tertulis apa adanya (mis. dispatch tuple `CAT0111`,
ekstraksi Queue/Map `CAT0114`/`CAT0101` pada ejaan
probe tertentu), bukan bypass.

## Residual jujur

- Span contract dispatch generik tetap keputusan
  pemilik bahasa, tidak diputuskan di lane ini dan
  tetap konservatif `CAT0202`. Rekomendasi
  decision-ready tetap opsi (1) integrasi38: ejaan
  return `ref mut Span[T]` diratifikasi khusus
  contract — permukaan menunjukkan efeknya, impl
  wajib membuktikan derivasi `ref mut`, Span polos
  tetap seperti sekarang; opsi (2) kewajiban implisit
  `self: ref mut -> Span[T]` menolak impl shared yang
  sah hari ini tanpa terlihat di permukaan, opsi (3)
  penundaan per-instansiasi melawan prinsip generik
  dicek di definisi.
- Saturasi kedalaman claim parsial melewati cap 64
  dan kebijakan summary `unknown` tanpa root terbukti
  tidak berubah (residual integrasi39).
- Bukti irisan ini probe + fixture + gate di bawah,
  bukan bukti formal.

## Gate

- Build produk Release LLVM SDK 23.1.3
  (`~/workspace/tools/LLVM-23.1.3-Linux-X64/bin/clang++`,
  bukan clang sistem; `libzstd.a`/`libxml2.a` dari
  `~/workspace/tools/{zstd,xml2}-dev/root` karena
  paket apt hilang dari VM sesudah reset): 0 warning.
- Frontend penuh: 1672 counted cases lolos.
- CTest relevan 3/3 lolos: syntax-form-inventory,
  frontend-inventory-audit, diagnostic-quality.
  Lampiran sintaks tidak disentuh (basis `c15bf348`
  diinkorporasi apa adanya).
