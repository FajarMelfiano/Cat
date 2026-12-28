# Strip release aktif: `--strip-all` + `.comment` dibuang in-process — 28 Des 2026

Keputusan desain teratifikasi 28 Des 2026 (menutup catatan batch
integrasi 45 bahwa strip release belum diputuskan): executable
`claw build --release` kini stripped, debug tidak strip sama
sekali, `.comment` hanya dibuang di release, build-id dan
`.eh_frame` dipertahankan.

Implementasi satu tempat di `compiler/claw_backend/linker/elf_linker.cpp`:
profil `release` menambah LLD `--strip-all` di samping
`--gc-sections` yang sudah ada, lalu `.comment` — yang selalu
disisakan LLD walau `--strip-all`, dan tidak ada flag LLD untuk
membuangnya — dihapus dari berkas staging lewat API ELF LLVM
ObjCopy dari SDK 23.1.3 yang sama, in-process, tanpa objcopy
eksternal dan tanpa fallback. Linker script `/DISCARD/` terukur
merusak layout (orphan berhenti bergabung, PT_LOAD salah, ld.so
assertion, berkas membesar) dan ditolak. Hasil tulis-ulang
divalidasi sebelum dipublish: `.comment`/`.symtab` wajib hilang,
build-id + `.eh_frame` wajib ada; kegagalan membuang staging dan
executable lama tetap byte-identik. `.claw.artifact` dipertahankan
sehingga rebuild di atas output implisit tetap terbukti artefak
Claw. Help `--release` kini menyebut stripped.

Terukur basis `e3feee3d`: hello release 8.176 → 6.312 B (−22,8%),
fixture koleksi Set/Map/Queue release 18.576 → 16.408 B (−11,7%);
debug byte-identik (hello 27.728 B, koleksi 90.088 B) dengan
`.symtab` + `.comment` utuh. Release: `file` = `stripped`, `nm`
tanpa simbol, build-id/`.eh_frame`/`.dynsym`/`.claw.artifact` ada,
output run identik. Biaya: binary `claw` +313.288 B (+0,44%,
arsip ObjCopy). Detail + tabel di
`compiler/claw_backend/optimization/README.md`.

Bukti: suite `run_llvm_direct_lld_tests.py` kini menegaskan
section release/debug di atas untuk semua kasus release (spy PATH
membuktikan tidak ada objcopy eksternal; 38 run exact), overflow
(4 sukses, 50 defect trap), stack guard (exit 101 debug+release),
foreign release exact, workspace release exact + rebuild di atas
hasil stripped, dead-code release tetap `error[CAT0301]` +
`CAT0008` tanpa executable. Tanpa entri/status sintaks baru;
lampiran tetap 198 entri 127N/6C/63R/2?, ledger 101/509. Versi
tetap 0.3.0 development build.
