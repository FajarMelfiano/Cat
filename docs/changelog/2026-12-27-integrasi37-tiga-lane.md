# Batch integrasi 37: tiga lane di atas integrasi 36 — 27 Des 2026

Union tiga lane lokal di atas basis integrasi36
`b0dbd425` (main `e1562bbc` sesudah merge PR #142):
audit dispatch tersimpan, false-reject pasangan/Span,
dan perf carrier-per-level. Cherry-pick bersih tanpa
konflik tekstual; tumpang tindih ownership auto-merge
dan dibuktikan gate penuh union.

- Audit: dua keluarga celah claim static lewat
  dispatch ditutup — closure dispatch tersimpan sebagai
  nilai (field/elemen/Anchor/generik/maker impor) dan
  helper generik di dalam closure, keduanya lolos
  check/build/validate di basis lalu panic
  `static value was already taken`; kini `CAT0202`
  check/build/validate/llvm, pasangan legal exact.
- False-reject: destructure pasangan tuple tak terbukti
  independen exact ter-guard mutual (parameter,
  contract, maker impor; lubang wildcard discard
  tertutup), Span polos hasil call terbukti writable
  dari badan callee termasuk forwarding rekursif dan
  impor; pasangan berbahaya tetap `CAT0202`.
- Perf: depth200 membaik 1,10–1,29× tergantung
  bentuk; rasio penggandaan 100→200 masih
  2,20–3,81×, belum linear dan tidak diklaim linear.
- `Set[fn]` opsi B final integrasi36 tidak diubah:
  tidak pernah kunci langsung, `CAT0109` bertutor
  wrapper identitas eksplisit.

Gate union dicatat di laporan integrasi; lampiran
sintaks tetap 197 entri 126N/6C/63R/2?, ledger G2
101/509, tanpa entri/status/label baru. Residual:
perf belum linear, Span contract dispatch tidak
terbukti writable, consume sibling pasangan tak
terbukti sebelum last use tetap konservatif,
double-`take()` sekuensial tanpa handle hidup panic
terdefinisi. Gesekan Snake Koda belum masuk.
