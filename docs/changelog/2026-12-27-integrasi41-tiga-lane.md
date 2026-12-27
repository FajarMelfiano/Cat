# Batch integrasi 41: tiga lane di atas integrasi 40 — 27 Des 2026

Union tiga lane di atas basis `f9e9cb42` (tree
`6a20f824`, integrasi40; main publik `209af570`
PR #146 tree sama). Cherry-pick bersih tanpa konflik
tekstual; tumpang tindih registrasi fixture
auto-merge mempertahankan semua kasus.

- Perf: delta join/prune MIR per pop, worklist RPO
  bitset, pool node HAMT. Depth200 membaik 3–13%,
  rasio penggandaan 2,84–3,60×, belum linear dan
  tidak diklaim linear.
- Audit: implementasi contract `ref mut Span[T]`
  yang mengembalikan derivasi shared lewat cabang
  statement/ekspresi atau shadow scope kini
  `CAT0109`; store closure provenance/claimer lewat
  binding Span lokal kini `CAT0202` di
  check/build/validate/llvm. Pasangan legal exact
  debug+release, progress CLI tidak regresi.
- False-reject: builtin kontainer non-calling atas
  field closure sendiri (`self.fs.span()` dan
  keluarga len/pop/get/get_mut dan sejenisnya)
  exact; pasangan berbahaya tetap `CAT0202`.
  Tuple closure tersemat `CAT0113`, generic method
  `CAT0002`, dan saturasi claim >64 tetap staged/
  konservatif bernama, tidak diputuskan sepihak.

Basis lampiran sintaks dinaikkan ke `f9e9cb42`;
tidak ada entri/status baru (198 entri
127N/6C/63R/2?), ledger G2 tetap 101/509.
Gate union dicatat di laporan integrasi41.
