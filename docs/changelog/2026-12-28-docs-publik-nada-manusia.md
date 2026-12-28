# Docs publik: CONTRIBUTING fokus manusia, disclosure AI proporsional — 28 Des 2026

Kritik promosi: `CONTRIBUTING.md` membuka dengan seksi authorship/
AI-assisted dan mewajibkan membaca `AGENTS.md` lebih dulu, sehingga
panduan kontribusi terbaca ditujukan ke agent, bukan manusia.
Diperbaiki nada dan strukturnya tanpa mengubah fakta transparansi:

- `CONTRIBUTING.md` disusun ulang untuk kontributor manusia: sambutan
  dan bentuk kontribusi, otoritas desain, build lokal, tes dan bukti,
  standar perubahan, branch/pull request, lalu checklist review.
  Disclosure author-led AI-assisted (nama lengkap Inggrit Setya Budi,
  supervisi dan review akhir penulis, gerbang bukti yang sama,
  kewajiban disclose + memahami dan cross-check kiriman) tetap utuh
  tetapi ringkas di akhir; `AGENTS.md` disebut satu paragraf sebagai
  instruksi kerja agent otomatis yang opsional bagi manusia, bukan
  kewajiban baca. Anchor `#authorship-and-ai-assisted-development`
  dipertahankan agar tautan README/AGENTS tidak putus. Butir checklist
  "mengikuti AGENTS.md" dan "tidak commit tanpa izin eksplisit"
  (bahasa agent) diganti standar desain dan diff fokus.
- `README.md`: jalur Development cukup menunjuk `CONTRIBUTING.md`;
  seksi Authorship tidak berubah faktanya.
- `docs/README.md` dan `docs/ARCHITECTURE.md`: entri `AGENTS.md`
  sebagai "aturan kontributor" diganti `CONTRIBUTING.md`.
- `docs/compiler/frontend-syntax-inventory.md`: rujukan standar
  `AGENTS.md` dinetralkan ke PRD/standar kontribusi proyek.
- `docs/bench/RESULTS.md`: nama internal agent pada tujuan dan
  rekomendasi pengujian dinetralkan menjadi pengujian independen;
  angka dan metode tidak berubah.

Batas: entri changelog lama, rencana bertanggal di
`docs/compiler/plans/`, dan catatan historis lampiran sintaks tidak
ditulis ulang — itu catatan sejarah, bukan panduan publik aktif.
Sebutan "proyek AI" di roadmap GPU adalah domain produk, bukan nada
agent, dan dipertahankan. Tidak ada perubahan kode, sintaks, status
fitur, atau klaim implementasi; lampiran dan ledger tidak berubah.

Validasi: grep audit AI/agent/AGENTS/nama internal atas Markdown
publik (di luar changelog/arsip) menyisakan hanya disclosure di
CONTRIBUTING/README, catatan historis, dan roadmap GPU; cek tautan
relatif berkas berubah (bersih; dua tautan `...` lama di inventaris
sintaks bukan dari perubahan ini); suite dokumentasi
`compiler/claw_tests/docs/run_doc_tests.sh` hijau rc=0 (PRD summary
in sync, FEATURE-STATUS PASS, feature-status examples PASS, 83 unit
test OK, syntax appendix 198 entri 127N/6C/63R/2?, diagnostic codes
cocok, PRD doc-test COMPLETE) dengan `CLAW_EXE` binary basis
`714d8888`.
