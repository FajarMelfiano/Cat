# Integrasi48 ast+logo: `claw ast` berwarna/JSON + `a` logo teal — 28 Des 2026

Lane ast+logo di atas basis integrasi48 `1b03283e`.

## `claw ast [--json] <input> [output]`

Satu bentuk, alias `emit-ast` mengikuti pola `emit-hir`/`emit-mir`/`emit-lir`.
Inspeksi tahap parse: pohon persis seperti diparse, sebelum sema menulis ulang
apa pun (pola pick, capture closure); bukan cek semantik — `claw check` tetap
gerbangnya. Program valid-parse tapi invalid-semantik tetap ter-dump; invalid
parse gagal di loader sebelum file output disentuh. Project yang masuk lewat
root `main.cat` mencetak semua modul termuat; file modul/standalone mencetak
satu modul itu, sama seperti hir/mir/lir. Peringatan parse (doc comment) ke
stderr seperti `claw doc`.

Satu pohon dump (`compiler/claw_driver/driver_ast.cpp`, semua node
decl/stmt/expr/type/import/pattern/annotation/bound) memberi makan tiga
render, jadi teks dan JSON tidak bisa beda pohon:

- stdout TTY berwarna (palet help: kind bold cyan, nama atribut kuning, nilai
  string hijau, label/span dim silver) hanya bila streamColorEnabled:
  pipe/redirect, `NO_COLOR`, atau `TERM` unset/kosong/`dumb` mencetak teks
  yang persis sama tanpa byte escape; Windows selalu plain.
- `--json`: JSON bersih `{"modules":[...]}` dengan kind/span/atribut/anak,
  tidak pernah berwarna, termasuk di TTY.
- `[output]` eksplisit: teks plain atau JSON ke file, tidak pernah berwarna;
  boleh mengganti file reguler yang dinamainya (symlink diikuti ke target,
  link utuh), tidak pernah file source/input (dijaga terhadap semua unit
  termuat + claw.toml + input); folder/parent hilang error bernama exit 1.

Help global + `claw ast --help`/`-h`/`help ast`/`help emit-ast` satu teks;
usage error bernama + bentuk tunggalnya di stderr exit 1 (missing input, extra
positional, opsi tak dikenal, `--json` dobel, `--release` bukan untuk ast).
Varian frontend-only menjalankan ast; pesan penolakannya kini menyebut
`ast/hir/mir/lir`.

Test baru `compiler/claw_tests/cli/run_ast_tests.py` (terdaftar di
run_all_tests.sh): single plain/alias, JSON bersih sepohon, sumber kaya tanpa
kind Unknown, output file teks/JSON + ganti file lama, TTY berwarna dan
strip-ANSI = plain, NO_COLOR/dumb/unset/kosong plain di TTY, JSON bersih di
TTY, output plain dari TTY, workspace semua modul vs file modul satu modul,
parse-valid/semantic-invalid ter-dump tapi check menolak, invalid parse exit 1
output tak tersentuh, guard source/folder/parent, usage error exact, help
tiga ejaan + daftar global. `ast` masuk COMMANDS help-surface build-ux dan
MODES lexer-comment; pin no-LLVM diperbarui. Docs: CLI.md + README.

## Logo: `a` tengah teal samakan compiler

`docs/assets/cat-logo.png` + `cat-logo-dark.png` (1024px RGBA transparan,
README light/dark): aksen cyan `(0,174,239)` menjadi teal claw
`(0,164,164)` persis. Transformasi hanya piksel dominan-cyan (`B>G>R`):
`G'=B'=R+round((G-R)*164/174)`, R dan alpha utuh, sehingga gradien/antialias
blend ke loop gelap/putih tetap kontinu. Verifikasi piksel: alpha identik,
piksel non-cyan identik, cyan tersisa 0, teal `(0,164,164,255)` dominan aksen
(light 34.354 px, dark 35.629 px); komposit visual light/dark berdampingan
logo claw: `a` dan slash claw satu teal.

## Gate

- Product build (CMake default, LLVM SDK 23.1.3, clang++ 23 lokal — bukan
  clang 18 gate CI): `claw` rc 0; frontend-only build rc 0.
- `run_ast_tests.py` hijau di kedua binary (15 grup pass).
- Frontend suite product: 1813 counted cases pass.
- Lexer-comment: 13 kasus negatif x 14 mode (termasuk ast/emit-ast) pass.
- CLI status + build-UX (help surface termasuk ast) pass.
- ctest frontend-only 7/7 (termasuk native-no-llvm-rejection pin baru).
- Doc tests: 83 test OK; guard syntax-appendix basis gagal dari basis
  `1b03283e` sendiri (appendix berubah di basis tanpa bump Basis line) —
  bukan perubahan lane ini, diserahkan ke koordinator integrasi.
