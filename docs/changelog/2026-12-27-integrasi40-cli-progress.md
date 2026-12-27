# Integrasi40 CLI progress: counter penuh sebelum Completed — 27 Des 2026

Slice CLI di atas basis lokal `c15bf348` (tree `4ab17cc6`,
sama dengan main `bcfa8ded` hasil merge integrasi39).
Kritik yang ditutup: progress compiling berhenti di 5/6
lalu baris Completed muncul di bawahnya, padahal progress
harus penuh 6/6 dulu baru lanjutannya di bawah. Semantik,
sintaks, dan diagnostik bahasa tidak berubah; tidak ada
keputusan desain baru dan tidak ada label G2 baru.

## Akar

Dua sebab bertumpuk, keduanya di jalur progress TTY:

- Baris progress ditutup (`beforeMessage`, newline) sebelum
  linking berjalan, lewat callback `beforeLinkOutput` di
  `buildNativeExecutable`. Render terakhir yang terlihat
  membeku di counter satu langkah sebelum penuh (5/6 untuk
  project satu unit), dan Completed tercetak di bawah baris
  beku itu.
- Langkah terakhir memang dihitung, tetapi di `succeed()`
  sesudah Completed siap dicetak dan tanpa render: counter
  mencapai 6/6 hanya di dalam state, tidak pernah terlihat.

Padahal langkah yang dihitung adalah kerja nyata: resolving
(1), checking dan checking ownership per unit (2 per unit),
lalu lowering, generating code, dan linking (3); total
`2 * units + 4`. Yang hilang hanya penutupannya yang jujur
di layar.

## Perbaikan

- Callback `beforeLinkOutput` dihapus dari
  `buildNativeExecutable` (satu-satunya pemanggil adalah
  driver). Baris progress tetap terbuka selama link: tidak
  ada yang mencetak di atasnya, karena output LLD ditangkap
  ke string dan dilaporkan lewat jalur exception, di mana
  driver menutup baris sebelum mencetak kegagalan.
- `BuildProgress::completeFinalStep()` menghitung langkah
  terakhir dan me-render baris penuh lalu menutupnya dengan
  newline, sehingga baris 6/6 (atau 8/8 untuk dua unit)
  tetap terlihat dan semua baris lanjutan — warning debug,
  Completed package, Completed profile, Output/Running —
  tercetak di bawahnya. Driver memanggilnya hanya sesudah
  linking dan publish auxiliary (build-info dan kawan-kawan)
  sama-sama kembali sukses; kegagalan di salah satunya tidak
  pernah mencapai titik itu, jadi tidak pernah mengklaim
  counter penuh atau Completed palsu. `succeed()` sendiri
  juga menutup progress dulu, jadi Completed tidak bisa
  mendahului baris penuh dari jalur pemanggil mana pun.
- Urutan sukses sekarang: baris progress penuh, warning
  debug (tetap sebelum Completed), Completed package,
  Completed profile, Output/Running. Non-TTY, `NO_COLOR`,
  dan TERM plain tidak berubah: tanpa byte progress/escape,
  hanya ringkasan plain yang persis sama. Kegagalan link
  berhenti di 5/6 dengan error di bawah baris beku itu;
  gerbang warning release berhenti sebelum langkah native;
  keduanya tanpa counter penuh dan tanpa Completed.

## Bukti urutan

Project satu unit di PTY warna, sebelum (counter berhenti
5/6, Completed di bawahnya):

```text
Building repro v0.1.0 [================>   ] Linking [5/6]
Completed repro v0.1.0
Completed `[debug + unoptimized]` build in ...s
     Output .../target/debug/repro
```

Sesudah (5/6 ditimpa render penuh pada baris yang sama):

```text
Building repro v0.1.0 [====================] Linking [6/6]
Completed repro v0.1.0
Completed `[debug + unoptimized]` build in ...s
     Output .../target/debug/repro
```

## Test dan gate

`run_build_ux_tests.py` sekarang mem-pin urutan byte/line
persis di PTY: urutan counter eksak dan ekor output eksak
untuk project satu unit (6 langkah) pada `build`,
`build --release`, dan `build-native`; project dua unit
(8 langkah) pada `build` dan `run` sampai Running dan output
program; warning debug di antara baris penuh dan Completed;
kegagalan link berhenti 5/6 dan gerbang warning release
berhenti sebelum langkah native, keduanya tanpa `[6/6]` dan
tanpa Completed; pipe non-TTY dan PTY `NO_COLOR` persis
ringkasan plain tanpa byte progress. Suite yang sama gagal
di binary basis `c15bf348` pada counter
`[0/6, 1/6, 1/6, 2/6, 3/6, 4/6, 5/6]` yang tidak mencapai
6/6, jadi regresinya tertangkap test.

Gate lane: build produk Release dan build no-LLVM
frontend-only (SDK LLVM 23.1.3, clang++ SDK) 0 warning;
frontend 1668 counted cases; suite CLI build-UX,
cli-status, diagnostic-format, dan terminal contract lolos;
ctest relevan produk 5/5 (`driver-fs`,
`syntax-form-inventory`, `frontend-inventory-audit`,
`diagnostic-quality`, `native-direct-lld-integration`) dan
ctest relevan no-LLVM 5/5 (empat yang sama tanpa
`native-direct-lld-integration`, ditambah
`native-no-llvm-rejection`). Indeks
`docs/changelog/README.md` diperbarui dengan entri ini.
