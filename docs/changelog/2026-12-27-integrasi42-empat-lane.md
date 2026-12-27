# Batch integrasi 42: empat lane di atas integrasi 41 — 27 Des 2026

Union audit, false-reject, perf, dan audit-lanjutan
di atas integrasi41 terkoreksi `8bda4791` (main
`e1dfb51f`, PR #147). Integrasi41 sendiri sempat
gagal CI Linux 4/4: sized delete ditolak clang 18
CI dan deteksi AddressSanitizer `__SANITIZE_ADDRESS__`
tidak dikenal clang 18 sehingga free-list node
tidak ter-bypass di build sanitizer (LeakSanitizer
menandai node ter-recycle); koreksi unsized delete
+ deteksi `__has_feature(address_sanitizer)`
terbukti build clang 18 dan ctest ASan 16/16 lokal
sebelum CI ulang hijau 4/4 dan merge.

Isi lane:

- Audit: store claimer lewat Span binding field,
  store lewat bound dispatch generik, dan nilai
  generik di kontainer kehilangan summary
  claim/provenance — ditutup `CAT0202`; parity
  cetak NaN debug/release dikanonisasi.
- False-reject: alias `ref mut` field closure
  sendiri, payload `get_mut`, dan consume sibling
  `Map.insert`/`replace` ber-old terikat exact;
  pasangan berbahaya tetap `CAT0202`.
- Perf: slot carrier body-local tidak lagi
  live-in header luar; pop worklist MIR depth200
  80.601 → 801, loop-carrier −41% dan
  carrier-live −36% depth200, rasio penggandaan
  masih 2,57–3,36×, belum linear.
- Audit-lanjutan: self-store provenance
  antar-metode (`arm` memasang closure penangkap
  sibling, `go` memutasi sibling lalu memanggil)
  terbukti UAF/stale-buffer di basis, kini
  ter-guard presisi path `CAT0202`; pasangan legal
  exact debug+release.

Residual jujur: perf belum linear; tuple closure
tersemat `CAT0113`, generic method `CAT0002`,
saturasi claim >64, reset field closure sendiri,
dan store bound dispatch konservatif tetap
staged/konservatif bernama; keputusan belum
ratifikasi tidak diputuskan sepihak. Audit Koda
main `209af570` eksplorasi bebas dan gesekan Snake
belum masuk laporan ini, tidak dikarang.
