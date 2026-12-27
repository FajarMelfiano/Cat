# Integrasi40 perf: carrier-per-level — 27 Des 2026

Slice perf di atas basis `d51b6fb2` (tree `2918ac5e`),
dengan koreksi basis lampiran `c15bf348` diinkorporasi
(cherry-pick `0973715f`, hanya
`docs/language/syntax-appendix.md`). Residual
integrasi39 adalah copy map baseline ownership per
level, scan release atas semua binding per statement,
crossing flow proof per carrier per level, dan
hash/union HAMT yang tersebar di gate MIR. Profil
sampling basis depth200 (LD_PRELOAD, SIGPROF) tidak
menunjukkan satu fungsi dominan: leaf terbesar
tersebar di gate MIR (subset/union HAMT, worklist
borrow/move/drop), `checkRepeatedBody`/`checkStmt`,
release + flow proof, dan claim env, masing-masing di
bawah ±9%. Perbaikan di bawah menyerang biaya per
copy/per pop/per query yang terukur di sebaran itu.
Semantik, sintaks, dan diagnostik tidak berubah;
tidak ada keputusan desain baru dan tidak ada label
G2 baru.

## Akar dan perbaikan

Ownership:

- Refcount bersama di ownership tidak lagi atomik:
  `SharedBox<T>` (tipe binding, token lexical, dua
  string binding) dan `IntrusivePtr<Node>` (node
  treap `BorrowTokenList` beserta tokennya) memakai
  counter intrusif polos, satu alokasi untuk counter
  + nilai. Copy `TrackedVar` sebelumnya membump lima
  counter atomik `shared_ptr` (plus pointer
  node/token treap di tiap path-copy), dan snapshot
  menyalin setiap binding di tiap level nesting.
  Asumsi satu worker thread sama seperti
  `PersistentStateMap`/ClaimEnv. API dan semantik
  identik, termasuk detach copy-on-write `mut()` dan
  identitas `sharesWith`.
- Fused pass `checkRepeatedBody`: binding yang tidak
  disentuh body mencapai konstruksi after-state
  dengan setiap exit edge memegang nilai entry-nya
  field-per-field; mematerialisasi after value lalu
  meng-assign-nya kembali menyalin `TrackedVar` dua
  kali per binding per level tanpa perubahan state.
  Bentuk itu sekarang mempertahankan entry apa
  adanya (join seed atas edge identik adalah merge
  identitas kecuali reset lexical pada slot
  maybe-unavailable, yang diterapkan langsung;
  seed tanpa exit edge tetap entry persis).
- Flow proof: tabel memo segment dan crossing satu
  entri per carrier (`FlowCarrierCache`), jadi query
  meng-hash binding key yang panjang sekali, bukan
  sekali per tabel; binding key lewat `string_view`;
  stack prefix konteks adalah scratch checker yang
  dipakai ulang antar query, bukan alokasi + copy
  rantai O(depth) per query; jawaban
  chain-fails-closed di-memo per konteks terdalam
  (rantai adalah jalur terstruktur unik ke konteks
  itu), bukan re-hash setiap konteks di rantai per
  query. Memo ikut save/restore bersama cache flow
  lain di recheck claim/provparam dan dibersihkan di
  `collectLastUses`.

Gate MIR:

- `pruneToLiveIn` memilih sisi yang lebih murah:
  mengiterasi slot yang tidak live dan meng-erase
  yang present (O(kata slot + kandidat mati)) bila
  kandidat mati lebih sedikit daripada slot present,
  selain itu scan present seperti sebelumnya. State
  header carrier-per-level memegang O(depth) slot
  present dengan sedikit yang mati di back edge, jadi
  scan present per edge per pop adalah sisi mahal di
  sana. Diukur lalu ditolak: cache hasil prune per
  identitas root state membuat scan polos depth200
  ±17–21% lebih lambat (hash/insert + state tertahan
  per prune), jadi di-revert total dan diganti
  strategi dua sisi ini.
- Tabel must-enter scan dan dependents first-arrival
  terindeks vektor per blok, bukan hash map: worklist
  liveness menanyakannya per pop dan per edge
  successor, dan lookup hash per pop adalah traffic
  sebanding jumlah pop.

## Angka

CPU median anak proses, Release, 11 run per titik,
basis/slice interleaved bergantian urutan dalam sesi
yang sama (detik CPU). Toolchain SDK LLVM 23.1.3.
Mesin dipakai lane lain bersamaan, jadi hanya
perbandingan interleaved dalam sesi ini yang sah;
angka absolut antar sesi bergeser.

| bentuk | basis 100/200 | slice 100/200 | rasio 100→200 basis→slice |
| --- | --- | --- | --- |
| scan-rebind | 0,078 / 0,300 | 0,073 / 0,277 | 3,85× → 3,79× |
| loop-carrier | 0,061 / 0,200 | 0,053 / 0,158 | 3,28× → 2,98× |
| carrier-live | 0,064 / 0,259 | 0,058 / 0,224 | 4,05× → 3,86× |
| scan polos | 0,028 / 0,100 | 0,026 / 0,093 | 3,57× → 3,58× |

Depth 50 membaik 7–9% di semua bentuk; depth 200
membaik 7–21% (scan-rebind −8%, loop-carrier −21%,
carrier-live −14%, scan polos −7%). Jujur residual:
rasio penggandaan slice masih 2,98–3,86×, belum
linear dan tidak diklaim linear. Lantai tersisa:
satu copy map baseline ownership per level atas
O(depth) binding (representasi flat/COW untuk
`varStates` tetap dinilai terlalu berisiko tanpa
audit referensi menyeluruh), scan release yang masih
mengiterasi semua binding per statement, pop
worklist MIR yang tumbuh kuadratik-ish di nest
carrier-per-level (live set tumbuh satu carrier
sekali jalan saat merambat keluar), dan
subset/union HAMT per join. Profil basis tidak
menunjukkan satu fungsi dominan berikutnya yang
murah; leaf terbesar tersebar di bawah ±9%.

## Exactness dan gate

16 probe legal/berbahaya identik basis pada rc + set
kode CAT (`DIFF []`): scan/loop/carrier-live legal,
mutasi owner saat carrier hidup di scan/loop/deep
`CAT0202`, mutasi sesudah last use dan sesudah
rebind-kill legal, mutasi sebelum last use
`CAT0202`, alias dan closure disimpan `CAT0202`,
branch merge legal, mutasi carrier luar dari
kedalaman `CAT0202`, move owner saat carrier hidup
`CAT0201`, skip sebelum rebind `CAT0202`, rebind
bersarang legal. Gate: build produk Release 0
warning compiler; frontend 1668 counted cases;
robustness 48 cases; ctest `mir-analysis`,
`syntax-form-inventory`, `frontend-inventory-audit`,
`diagnostic-quality`, dan `property-fuzz-gate` lolos
(5/5). Tidak ada entri/status sintaks baru; basis
lampiran `d51b6fb2` dari `c15bf348` dipertahankan.
