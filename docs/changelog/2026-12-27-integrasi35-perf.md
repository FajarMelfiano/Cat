# Integrasi35 perf: carrier-per-level depth 200 — 27 Des 2026

Slice perf di atas basis lokal integrasi34 `cde3b8b9`.
Residual yang ditutup sebagian: scan/loop bersarang yang
tiap level me-rebind carrier berbeda (`s{i} = a.span()`,
semua dipakai sesudah) dan carrier hidup per level masih
superlinear polinomial di `claw check` — depth 200
±1,3 dtk wall di laporan integrasi34, terukur ulang di
basis ini sebagai CPU median (Release, 3 run, mesin
dengan contention lane lain sehingga wall tidak dipakai):
scan-rebind depth 100 0,355 dtk CPU, depth 200 1,645;
loop-carrier depth 200 1,754; carrier-live depth 200
1,599; scan polos depth 200 0,244. Rasio per penggandaan
depth ±4–6×: kubik-ish, bukan sekadar kuadratik.
Semantik dan sintaks tidak berubah; tidak ada keputusan
desain baru.

## Akar dan perbaikan

Ownership (dominan di atribusi fase):

- `mergeTrackedState` dan `guardsCovered` memindai daftar
  token/guard secara linear per token: owner yang
  dipinjam satu carrier per level memegang O(depth)
  token, jadi tiap join scan/loop kuadratik di jumlah
  itu, kubik sepanjang nesting. Keduanya sekarang
  terindeks hash pada identitas yang persis sama dengan
  yang dibandingkan scan lama (field equality token +
  borrowId, set identity-only untuk join transient
  id 0; field sameGuard untuk coverage), daftar kecil
  tetap scan langsung.
- `retainExistingStates` menyalin baseline lalu menimpa
  tiap entri dengan state current: tiap TrackedVar
  (dan daftar borrow owner) tersalin dua kali per join.
  Sekarang satu copy per binding. `checkRepeatedBody`
  tidak lagi mematerialisasi retained map per edge
  (merge langsung dari edge/baseline) dan tidak
  menyalin body-end state; guard lexical dibandingkan
  lewat pointer ke baseline/record released, hanya
  guard yang carrier key-nya harus diisi yang disalin.
- Bukti flow last-use (`carrierNoUseBeforeKill`)
  dievaluasi per statement per carrier dan menyeberangi
  semua level konteks tiap kali, dengan copy vektor
  konteks per entry dan copy prefix per segmen anak.
  Sekarang: entry meminjam record walker (merge dua
  stream terurut, tanpa sort/copy konteks), segmen
  di-memo pada rentang entry yang dipilih range-nya,
  crossing di-memo rekursif per carrier pada
  (konteks terdalam, entry berikutnya, bit live/stop/
  skip) sehingga crossing luar dipakai ulang, dan
  prefix segmen adalah stack scratch yang ditimpa per
  kedalaman. Cache bukti di release membandingkan
  konteks lewat node terdalam + kedalaman, bukan
  vektor utuh per carrier per statement.
- `releaseDeadLexicalBorrows` membangun indeks token
  (hash map per statement) dan memindai semua carrier
  dengan ±7 lookup hash nama per carrier per statement,
  juga saat tidak ada borrow yang mati. Sekarang fakta
  per nama walker dilipat ke satu lookup
  (`carrierNameInfo`), carrier yang terbukti hidup
  (bukti false ter-cache / use masih di depan) dilewati
  sebelum indeks disentuh, dan indeks token dibangun
  lazy hanya untuk carrier pertama yang benar-benar
  bisa release, dengan key string_view dan daftar
  id berantai tanpa copy string/vektor per key.
  Urutan guard shared/closure dan evaluasi bukti
  dipertahankan: bukti hanya dievaluasi sesudah guard
  mengizinkan, persis seperti sebelumnya.

MIR gate (kedua di atribusi):

- Analisis drop dan move menjalankan fixpoint ronde
  penuh: state merambat satu level nesting per ronde
  melalui scan bersarang, tiap ronde mentransfer semua
  block dengan state sebesar jumlah binding. Keduanya
  sekarang worklist reverse-postorder (block
  dikunjungi ulang hanya saat entry state-nya berubah);
  transfer monoton dan join hanya menambah bit, jadi
  chaotic iteration mencapai fixpoint yang sama.
  Event operand move dihitung sekali per
  block/instruksi, bukan dibangun ulang (beserta
  string-nya) per ronde; statistik use tetap dihitung
  sekali di pass pencatatan akhir.
- Forward provenance borrow-check: `unionChanges`
  menyalin state per slot untuk menguji apakah union
  mengubah sesuatu; sekarang uji subset tanpa copy
  (root/parent subset, bit mut/unresolved, kombinasi
  env-kind — field yang sama dengan yang diabaikan
  perbandingan union). Kesetaraan state edge
  dibandingkan atas slot present saja, bukan semua
  slot kunci.

## Angka sesudahnya

CPU median yang sama, sesi yang sama, basis vs slice:
scan-rebind depth 100 0,355 → 0,167 dtk, depth 200
1,645 → 0,834; loop-carrier depth 200 1,754 → 0,659;
carrier-live depth 200 1,599 → 0,610; scan polos
depth 200 0,244 → 0,157. Perbaikan ±2–2,7× di
depth 200. Jujur residual: rasio depth 100 → 200
masih ±4–5×, jadi masih superlinear kuadratik —
copy state per level di ownership (baseline/entry/
after per level atas O(depth) binding) dan state
vektor per block×binding di analisis MIR adalah
lantai kuadratik yang tersisa; tidak diklaim linear.
Robustness menaikkan scan/loop rebind carrier dari
depth 64 ke 128 sebagai lantai terkunci.

## Exactness dan gate

Pasangan legal/berbahaya diprobe di basis dan slice
dengan rc + kode diagnostik identik: scan rebind legal,
mutasi owner saat carrier hidup di scan/nested
`CAT0202`, loop rebind + mutasi sesudah last use legal,
mutasi sesudah last use legal, closure disimpan ke
kontainer di loop lalu owner dimutasi ditolak sama
seperti basis. Gate: build produk Release 0 warning
di file yang diubah; frontend penuh 1591 counted
cases; robustness 48 cases; ctest mir-analysis,
syntax-form-inventory, frontend-inventory-audit,
diagnostic-quality, property-fuzz-gate lolos. Tidak
ada entri/status sintaks baru dan tidak ada label G2
baru. Indeks `docs/changelog/README.md` tidak diedit
tangan (digenerate ulang oleh proses integrasi).
