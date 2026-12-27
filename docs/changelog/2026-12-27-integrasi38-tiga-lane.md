# Batch integrasi 38: tiga lane di atas integrasi 37 — 27 Des 2026

Union tiga lane di atas basis integrasi37 `ffca3e17`
(tree `53753457`, main `20f5e509`): audit komposisi
dispatch, false-reject pasangan, dan perf
carrier-per-level. Tidak ada sintaks baru, tidak ada
entri/status lampiran baru, tidak ada label G2 baru,
tidak ada keputusan desain belum teratifikasi yang
diputuskan sepihak. Lampiran tetap 197 entri
126N/6C/63R/2?, ledger G2 tetap 101/509.

- Audit (159 probe): empat keluarga dispatch
  composition/bound-return/maker impor/kedalaman
  claim yang lolos check/build/validate/llvm lalu
  panic `static value was already taken` ditutup
  `CAT0202` di akarnya; pasangan legal exact.
  Rincian:
  `2026-12-27-integrasi38-audit-dispatch-composition.md`.
- False-reject: store sibling berurutan ke kontainer
  ter-guard, rakit ulang pasangan tuple/shape, dan
  `return None` carrier `fn` exact; pasangan
  berbahaya tetap `CAT0202`. Span contract dispatch
  generik tetap konservatif dan decision-ready
  (ejaan return `ref mut Span[T]` khusus contract
  direkomendasikan lane, belum diputuskan). Rincian:
  `2026-12-27-integrasi38-false-reject.md`.
- Perf: depth200 membaik 1,00–1,18× tergantung
  bentuk; rasio penggandaan 1,95–3,59×, belum linear
  dan tidak diklaim linear. Rincian:
  `2026-12-27-integrasi38-perf.md`.

Gate union dicatat di laporan integrasi; indeks
changelog digenerate ulang pada union ini.
