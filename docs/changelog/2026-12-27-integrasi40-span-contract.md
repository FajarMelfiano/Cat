# Integrasi40 lane Span contract — 27 Des 2026

Lane di atas basis `c15bf348` (tree `4ab17cc6`).
Keputusan desain teratifikasi 27 Des 2026 opsi A
persis: "Span contract generik pakai ejaan
`ref mut Span[T]` khusus contract, impl wajib bukti
derivasi `ref mut`."

## Semantik

Metode contract boleh mengeja return
`-> ref mut Span[T]`, dan hanya di sana. Setiap
implementasi wajib mengeja bentuk yang sama persis
dan membuktikan semua jalur return menurunkan Span
dari sumber `ref mut` unik — mekanisme bukti yang
sama dengan Span polos hasil call (derivasi
`span()`/`try_span()` dari receiver/parameter
`ref mut`, binding terbukti, forwarding call
terbukti termasuk dispatch contract berejaan lain,
cabang hanya bila semua cabang terbukti, rekursi
lewat fixpoint yang sama).

Nilai yang menyeberang batas tetap `Span[T]` polos
(alamat + panjang): ejaan adalah kewajiban bukti di
signature, bukan pinjaman atas slot Span, jadi tidak
ada ABI baru dan tidak ada alokasi/salinan tambahan.
Dispatch generik lewat bound, dispatch lokal konkret,
dan dispatch impor/`share` lintas modul menghasilkan
Span writable persis seperti derivasi `ref mut`
sendiri, termasuk store closure lewat `Span[fn]`
dengan guard sumber terlepas sesudah panggilan
terakhir kontainer tujuan. Forwarder ekspor yang
meneruskan dispatch generik membawa bukti itu di
signature ekspornya.

Penolakan bertutor, tidak ada penurunan diam-diam:

- Implementasi yang menurunkan dari sumber bersama,
  parameter `Span[T]` polos, owner lokal, atau satu
  cabang campuran ditolak di definisi implementasi
  (`CAT0109`), bukan dispatch-nya yang diam-diam
  menjadi hanya-baca.
- Ejaan hilang di salah satu sisi (contract berejaan
  impl polos, atau sebaliknya) adalah mismatch
  `CAT0109` bertutor dua arah.
- Bentuk yang sama di fn biasa, metode inherent,
  atau metode ekstra di blok implementasi tetap
  aturan lama `CAT0114` bertutor ejaan contract;
  bentuknya tidak bocor jadi sintaks umum.
  `Maybe[ref mut Span[T]]`, anotasi binding, dan
  tipe `fn` tidak ikut terbuka.
- Dispatch contract tanpa ejaan tetap hanya-baca
  (fixture lama `revise_bad_span_contract_replace`
  tetap `CAT0202`).

Pasangan berbahaya tetap `CAT0202`: mutasi owner
selagi Span dispatch hidup, dua view writable hidup
atas owner yang sama (konkret dan generik), baca
Span bersama sesudah store dispatch, dan simpan
closure lewat `Span[fn]` dispatch lalu mutasi sumber
tertangkap dan panggil lewat kontainer.

## Bukti

- Native exact debug+release:
  `revise_span_contract_writable_native.cat`
  (dispatch generik bound, implementasi generik
  `Box[T]`, cabang dua sumber `ref mut`, forwarding
  implementasi dan forwarder polos atas dispatch,
  salinan binding, compound assign, store closure
  `Span[fn]`) dan `revise_span_contract_workspace/`
  (`share contract` + implementasi `share`, dispatch
  generik dan konkret di pengimpor, forwarder
  generik ekspor, implementasi lokal atas contract
  impor), terdaftar di runner direct dan frontend.
- Negatif frontend terdaftar:
  `revise_bad_span_contract_shared_impl`,
  `_mixed_impl`, `_plain_param_impl` (`CAT0109`),
  `_impl_plain`, `_impl_spelling` (`CAT0109`
  bertutor), `_fn_spelling`, `_inherent_spelling`
  (`CAT0114`), `_owner_mutate`, `_two_views`,
  `_generic_two_views`, `_shared_store`,
  `_mutate_call` (`CAT0202`).
- Gate: build product `claw` 0 warning; frontend
  1682 kasus terhitung lolos; ctest 17/17;
  checker lampiran 198 entri 127N/6C/63R/2? (satu
  entri N baru kelompok 7, basis header naik ke
  `c15bf348`); ledger G2 tetap 101/509, label
  `G2-PRD-22-SPAN` meluas cakupannya tanpa label
  baru. PRD, SPEC, spec/semantics, lampiran, dan
  ledger diselaraskan; ringkasan PRD digenerate
  ulang.

## Residual jujur

- Metode yang mengembalikan `Span[fn]` dari field
  miliknya sendiri masih ditolak walk provenance
  closure (`CAT0202`), juga untuk return Span polos
  dan sudah begitu di basis; bukti store closure di
  lane ini menurunkan dari parameter `ref mut`.
  Itu false-reject umum di luar ejaan contract,
  dicatat bukan disembunyikan.
- Implementasi yang tidak pernah menghasilkan Span
  (hanya rekursi/divergensi) lolos bukti fixpoint
  yang sama dengan mekanisme Span hasil call lama;
  ia tidak pernah menghasilkan nilai, jadi tidak
  ada Span writable yang bisa disalahgunakan.
- Receiver contract tidak diwajibkan `ref mut`:
  yang wajib adalah bukti derivasi unik, jadi
  sumber parameter `ref mut` di samping receiver
  bersama tetap sah selama semua jalur terbukti.
