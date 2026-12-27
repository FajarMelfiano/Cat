# Integrasi39 lane false-reject — 27 Des 2026

Lane di atas basis `1af9e2aa` (union integrasi38,
tree `ef752eb2`). Residual yang diprobe berpasangan
legal/berbahaya: summary `unknown` konservatif,
saturasi cap kedalaman claim parsial, tuple closure
staged, generic method parser, dan Span contract
generik (belum diputuskan pemilik bahasa, tidak
diputuskan di lane ini).

## Kedalaman claim exact sampai 64, unknown konservatif

RED basis: closure bersarang 17–64 dalam yang
diinvokasi parsial (semua kecuali panggilan terakhir)
di samping handle hidup Pool yang sama ditolak
`CAT0202`, padahal claim belum terjadi; dan closure
bersarang 65–100 dalam yang diinvokasi penuh di
samping handle hidup justru lolos `check` lalu panic
runtime `static value was already taken`. Akarnya
dua: kedalaman claim disaturasi di cap 16 sehingga
invokasi parsial melewati cap terlihat seperti claim,
dan melewati guard rekursi summary (64) summary jadi
`unknown` yang diperlakukan sebagai terbukti-kosong
sehingga claim-nya tak pernah distamp.

Perbaikan di akar yang sama, tanpa keputusan desain
baru: cap kedalaman claim naik 16 → 64, menyamai
guard rekursi summary, jadi setiap summary yang
diterima guard depth-exact dan invokasi parsial
sampai kedalaman 64 sah exact (rantai maker 60
dalam juga parsial-exact). Melewati cap claim tetap
disaturasi, tidak dibuang, jadi invokasi penuh di
samping handle hidup tetap `CAT0202`; konservatif
hanya invokasi parsial melewati 64. Summary `unknown`
non-simbolik (tanpa dependensi parameter/dispatch
yang diputuskan recheck instansiasi) kini konservatif
di samping claim hidup: setiap root hidup konflik
`CAT0202`, dan tetap sah tanpa handle hidup, persis
seperti claim terbukti. Unknown simbolik tidak
berubah: root terbuktinya saja yang konflik, sisanya
diputuskan recheck instansiasi.

Bukti: `revise_claim_depth_partial_legal_native.cat`
(20 dalam, parsial di samping handle sama) exact
debug+release; `revise_bad_static_claim_deep_unknown.cat`
(70 dalam, penuh di samping handle) `CAT0202`;
`revise_static_claim_deep_unknown_legal.cat` (70
dalam, tanpa handle) tetap diterima. Probe matriks
kedalaman 17/24/32/40/48/56/63/64 parsial diterima
dan penuh ditolak, 65/72/80 keduanya ditolak
konservatif di samping handle.

## Staged bernama jujur, tidak dikarang

- Tuple closure disematkan ke tipe lain (elemen
  Vec/Queue, payload Maybe/Result/choice, nilai Map,
  field shape) tetap `CAT0113` staged dan closure
  borrow-capture di tuple tetap `CAT0111`; yang sudah
  exact tidak berubah (tuple langsung/parameter/
  return, Array, Anchor, tuple bersarang, argumen
  generik). Diagnostik `CAT0113` kini membawa tutor
  jalan keluarnya (tuple langsung, atau field
  disimpan terpisah), bukan hanya penolakan.
- Generic method dengan type parameter sendiri
  (`fn choose[U](...)` di inherent/contract/generic
  receiver) tetap ditolak parser bernama `CAT0002`
  dengan tutor type parameter di blok `implements`
  atau fn generik top-level. Permukaan generik metode
  baru tidak dikarang di lane ini.
- Span contract dispatch generik (`use_view[T]`
  store lewat `h.view()`) tetap `CAT0202`: jaminan
  writable di signature contract belum diputuskan
  pemilik bahasa (tiga jalan di changelog integrasi38
  false-reject, rekomendasi ejaan return
  `ref mut Span[T]` khusus contract). Receiver
  konkret tetap exact dari bukti badan impl.

## Gate

Toolchain: clang/clang++ SDK LLVM 23.1.3
(`~/workspace/tools/LLVM-23.1.3-Linux-X64`), ninja
portable 1.12.1. Build produk Release 0 warning
compiler (satu warning ninja soal log build yang
terpotong saat link gagal `-lxml2` di tengah
pemulihan toolchain, build ulang bersih). Frontend
penuh: 1661 counted cases lolos (1658 basis + 3
baru). CTest relevan 9/9 lolos: mir-analysis,
driver-fs, syntax-form-inventory,
frontend-inventory-audit, diagnostic-quality,
property-fuzz-gate, native-direct-integration,
native-direct-lld-integration, native-direct-sweep
(fixture native baru exact debug+release di suite).
Lampiran sintaks tetap 197 entri 126N/6C/63R/2?,
ledger G2 101/509, tanpa entri/status/label baru.
Indeks changelog tidak diedit tangan (digenerate
ulang oleh proses integrasi).

Residual jujur: invokasi parsial melewati kedalaman
64 di samping handle hidup tetap tertolak konservatif
(summary unknown/saturasi), dan summary unknown dari
bentuk lain kini konservatif di samping claim hidup
alih-alih tidak distamp — sah tanpa handle hidup,
tetapi bentuk legal yang summary-nya tak terbukti di
samping handle Pool lain bisa tertolak sampai
summary-nya dibuat exact.
