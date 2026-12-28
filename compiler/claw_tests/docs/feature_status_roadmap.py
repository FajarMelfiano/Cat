#!/usr/bin/env python3
"""Independent, source-bound inventory requirements for non-rewrite roadmap atoms.

The source is never generated or modified. Each tuple specifies one bounded
proposal, its original source line, and a verbatim distinguishing phrase.
Ratified names/staging/basic rules are cross-referenced, not reclassified.
"""
from pathlib import Path

# section, suffix, original source line, exact phrase, bounded semantic scope
SPECS = [
    (0, 'DESIGN-FIRST', 11, 'Written design first', 'Desain fitur pasca-v1 ditulis lebih dulu.'),
    (0, 'NON-GOALS', 11, 'a list of what is deliberately not done', 'Desain menyertakan daftar yang sengaja tidak dikerjakan.'),
    (0, 'NEGATIVE-TESTS', 12, 'programs that must be rejected', 'Fitur pasca-v1 menyertakan tes negatif khusus Safe.'),
    (0, 'MEASURABLE-CRITERIA', 13, 'Measurable Fast/Safe/Simple criteria', 'Fitur pasca-v1 mempunyai kriteria Fast/Safe/Simple terukur.'),
    (0, 'BOOTSTRAP-GATE', 14, 'still produces an identical binary', 'Fitur pasca-v1 lolos bootstrap dengan hasil biner identik.'),
    (1, 'V11', 23, 'v1.1', 'Urutan v1.1 untuk pustaka standar/tooling adalah usulan prasyarat self-hosting dan pengujian Simple.'),
    (1, 'V12', 24, 'v1.2', 'Penempatan bootstrap pada v1.2 adalah usulan; mulai setelah v1 tetap keputusan staging, bukan target versi yang sudah diratifikasi.'),
    (1, 'V13', 25, 'v1.3', 'Penempatan rewrite pada v1.3 dan ekspander ditulis dalam C@ adalah usulan; staging ratifikasi v1.x tetap G2-PRD-15-REWRITE.'),
    (1, 'V14', 26, 'v1.4', 'Urutan threading pada v1.4 sebagai fondasi concurrency aman adalah usulan.'),
    (1, 'V15', 27, 'v1.5', 'Urutan channel pada v1.5 setelah threading adalah usulan.'),
    (1, 'V16', 28, 'v1.6', 'Urutan profil embedded pada v1.6 adalah usulan.'),
    (1, 'V17', 29, 'v1.7', 'Urutan keputusan async pada v1.7 adalah usulan dan hanya dikerjakan bila terbukti perlu.'),
    (1, 'V20', 30, 'v2.0', 'Penempatan penguatan formal, ref mut[s], SIMD dan backend tambahan pada v2.0 adalah usulan.'),
    (2, 'LIBRARY-FILE-IO', 36, 'file I/O', 'Cakupan pustaka v1.1 mencakup file I/O; kecukupan workload v1 dimiliki G2-PLAN-M10-SELFHOST-FILE-IO.'),
    (2, 'LIBRARY-STRING-BUILDER', 36, 'string builder', 'Cakupan pustaka v1.1 mencakup string builder; API dasar dan kecukupan v1 tetap pada owner PRD/PLAN.'),
    (2, 'LIBRARY-VEC', 36, '`vec`', 'Cakupan pustaka v1.1 mencakup vec; literal dan kecukupan v1 tetap pada owner PRD/PLAN.'),
    (2, 'LIBRARY-MAP', 36, '`map`', 'Cakupan pustaka v1.1 mencakup map; literal dan kecukupan v1 tetap pada owner PRD/PLAN.'),
    (2, 'LIBRARY-SET', 36, '`set`', 'Cakupan pustaka v1.1 mencakup set; ini bukan duplikasi keputusan literal set.'),
    (2, 'LIBRARY-TIME', 36, 'time', 'Cakupan pustaka v1.1 mencakup waktu.'),
    (2, 'LIBRARY-PROCESS-ARGS', 36, 'process arguments', 'Cakupan pustaka v1.1 mencakup argumen proses.'),
    (2, 'LIBRARY-MAYBE-RESULT-HELPERS', 36, '`Maybe`/`Result` helpers', 'Cakupan pustaka v1.1 mencakup helper Maybe/Result, bukan penamaan atau varian dasar tipe.'),
    (2, 'FMT', 37, 'one style, no options', 'claw fmt memakai satu gaya tanpa opsi.'),
    (2, 'DOC', 37, 'from `///` on `share` items', 'claw doc menghasilkan dokumentasi dari /// pada item share; visibilitas dasar tetap G2-PRD-17-SHARE.'),
    (2, 'TEST', 37, 'from `@test`', 'claw test menggunakan @test; keberadaan annotation bawaan dimiliki G2-PRD-15-ANNOTATION-TEST.'),
    (2, 'LANGUAGE-SERVER-INLAY', 37, 'parameter-name inlay hints', 'Language server memberikan inlay hint nama parameter sebagai mitigasi tanpa argumen bernama.'),
    (2, 'SELFHOST-ADEQUACY', 38, 'using only this library', 'Compiler C@ dapat ditulis hanya memakai pustaka yang diusulkan di bagian ini; berbeda dari kecukupan empat komponen gerbang v1.'),
    (3, 'STAGE0', 48, 'the current C++ compiler', 'stage0 adalah biner awal yang dibangun oleh compiler C++ saat ini.'),
    (3, 'STAGE1', 49, 'stage0 compiles the C@ source', 'stage0 mengompilasi sumber C@ untuk menghasilkan compiler C@ pertama, stage1.'),
    (3, 'STAGE2', 50, 'stage1 compiles the same source', 'stage1 mengompilasi sumber sama untuk menghasilkan compiler C@ kedua, stage2.'),
    (3, 'STAGE3', 51, 'stage2 compiles the same source', 'stage2 mengompilasi sumber sama untuk menghasilkan stage3.'),
    (3, 'BYTE-IDENTICAL', 51, 'byte-identical', 'stage3 harus identik byte dengan stage2, yakni fixed point pada L53 yang menunjukkan konsistensi compiler dengan dirinya sendiri, bukan bukti bebas bug atau safety universal.'),
    (3, 'SAME-SUITE', 59, 'stage0, stage1, and stage2; results must match', 'Suite sama dijalankan pada stage0, stage1 dan stage2 dengan hasil sama.'),
    (3, 'LANGUAGE-FINDINGS', 60, 'not a sudden patch', 'Kekurangan fitur saat self-hosting dicatat sebagai temuan tertunda atau edition berikutnya, bukan tambalan mendadak.'),
    (3, 'CPP-RETENTION', 61, 'across several releases', 'Compiler C++ dipertahankan sampai stage3 identik selama beberapa rilis.'),
    (5, 'RACE-FREE-GOAL', 101, 'with no extra runtime cost', 'Tujuan threading adalah bebas data race oleh sistem tipe tanpa biaya runtime tambahan; ini target desain, bukan bukti tercapai.'),
    (5, 'STRUCTURAL-DERIVATION', 105, 'derived automatically from type structure', 'Kontrak thread diturunkan otomatis dari struktur tipe; nama Send/Sync tetap owner PRD:20.'),
    (5, 'SEND-TRANSFER', 109, '**moved**', 'Send berarti nilai boleh dipindahkan ke thread lain; keputusan nama tetap G2-PRD-20-SEND.'),
    (5, 'SYNC-SHARING', 110, '**used concurrently**', 'Sync berarti ref ke nilai boleh dipakai bersama dari beberapa thread; keputusan nama tetap G2-PRD-20-SYNC.'),
    (5, 'SPAWN-SEND', 130, '`Send`-typed arguments', 'spawn hanya menerima argumen bertipe Send.'),
    (5, 'SCOPED-BORROW', 130, 'a `scope` that will wait', 'Pinjaman pada spawn terikat ke scope yang menunggu selesainya thread.'),
    (5, 'MUTABLE-EXCLUSION', 131, 'Two threads must not hold', 'Dua thread tidak boleh memegang ref mut ke data sama; ini perluasan lintas spawn dari G2-PRD-9-MUTABLE-OVERLAP.'),
    (5, 'DATAFLOW-SPAWN', 131, 'dataflow borrow checker (v0.7) is extended', 'Borrow checker dataflow diperluas melintasi spawn; aturan liveness dasar tetap G2-PRD-9-DATAFLOW.'),
    (5, 'STATIC-SYNC', 132, 'without a `Sync` type = error', 'static mutable tanpa tipe Sync ditolak.'),
    (5, 'CHILD-DEFECT', 133, 'stops the whole program', 'Defect pada thread anak menghentikan seluruh program; alternatif join mengembalikan Result hanya pertimbangan nanti.'),
    (5, 'THREAD-RUNTIME', 135, 'pthread or equivalent', 'Thread dilaksanakan lewat runtime pthread atau setara.'),
    (5, 'ATOMIC-LLVM', 135, '`atomicrmw`, `cmpxchg`, and `fence`', 'Atomik memakai LLVM atomicrmw, cmpxchg dan fence.'),
    (5, 'SEQ-CST-DEFAULT', 135, 'default memory ordering is **seq_cst**', 'Urutan memori default adalah seq_cst.'),
    (5, 'EXPLICIT-ORDERING', 145, 'weaker ordering only explicit and documented', 'Ordering lebih lemah hanya eksplisit dan terdokumentasi; L135 menyebut acquire/release untuk kebutuhan kecepatan.'),
    (5, 'SPAWN-CLOSURE', 137, '`spawn` accepts a closure', 'spawn menerima closure; keberadaan dan bentuk dasar closure tetap owner PRD/PLAN, bukan proposal baru.'),
    (5, 'OWNED-CAPTURE-MOVE', 137, 'capturing an owned value must be `move`', 'Closure untuk spawn yang menangkap nilai milik wajib move; arti move dasar tetap G2-PRD-20-CLOSURE-MOVE.'),
    (5, 'CAPTURE-SEND', 137, 'all its captures are `Send`', 'Closure hanya Send jika semua tangkapannya Send.'),
    (5, 'NEGATIVE-MUTABLE', 143, 'two `ref mut`', 'Suite negatif threading mencakup dua ref mut lintas thread ke data sama.'),
    (5, 'NEGATIVE-NON-SYNC', 143, 'a non-`Sync` `ref` across threads', 'Suite negatif threading mencakup ref non-Sync lintas thread.'),
    (5, 'NEGATIVE-STATIC', 143, 'a bare `static mut`', 'Suite negatif threading mencakup static mut telanjang.'),
    (5, 'TSAN', 143, 'ThreadSanitizer on the runtime', 'Runtime threading diuji memakai ThreadSanitizer.'),
    (5, 'SCHEDULE-EXPLORATION', 144, 'schedule exploration', 'Primitif inti diuji dengan eksplorasi urutan eksekusi thread.'),
    (6, 'CHANNEL-SEND', 159, '`T: Send`', 'channel[T] dibatasi pada T: Send.'),
    (6, 'MOVE-AFTER-SEND', 160, 'cannot be used again by the sender', 'Nilai yang dikirim tidak boleh dipakai lagi oleh pengirim; konteks channel, bukan aturan move umum baru.'),
    (6, 'RECEIVER-END', 156, 'stops when every sender is done', 'Contoh channel mengakhiri scan receiver saat seluruh pengirim selesai.'),
    (6, 'DEADLOCK-LIMIT', 161, 'deadlock cannot be prevented by types', 'Sistem tipe channel tidak diklaim mencegah deadlock.'),
    (6, 'CAPACITY', 161, 'bounded channels', 'Mitigasi channel menyediakan kapasitas.'),
    (6, 'TRY-SEND', 161, '`try_send`', 'Mitigasi channel menyediakan try_send tanpa menetapkan signature atau hasil baru.'),
    (6, 'TRY-RECV', 161, '`try_recv`', 'Mitigasi channel menyediakan try_recv tanpa menetapkan signature atau hasil baru.'),
    (6, 'SAFE-PATTERNS-DOC', 161, 'safe-pattern documentation', 'Mitigasi deadlock mencakup dokumentasi pola channel yang aman.'),
    (7, 'CORE', 169, '`core` (no allocation, no OS)', 'core tidak memakai alokasi maupun OS; program embedded hanya memakai core.'),
    (7, 'STD', 169, '`std` (needs an OS and heap)', 'std adalah lapisan yang membutuhkan OS dan heap.'),
    (7, 'LLVM-TRIPLE', 170, 'LLVM triple', 'Target embedded ditentukan lewat triple LLVM, dengan Cortex-M/RISC-V sebagai contoh, bukan jaminan target diterima.'),
    (7, 'BARE-PROFILE', 171, '`claw build --profile bare`', 'claw build --profile bare tidak memakai thread runtime.'),
    (7, 'RAW-REGISTERS', 171, 'register access through `raw`', 'Akses register pada profil bare memakai raw.'),
    (7, 'INTERRUPT-HANDLER', 171, 'interrupt handlers as special functions', 'Penangan interupsi pada profil bare berupa fungsi khusus, tanpa signature baru yang disimpulkan.'),
    (7, 'ARENA-OFFICIAL-STAGE', 172, 'Arena officially first here', 'Arena resmi ditargetkan pertama kali pada profil embedded; eksperimental dan pengecualian gerbang v1 tetap owner PLAN.'),
    (7, 'ARENA-FIXED-POOL', 172, 'fixed memory pool over a user-provided buffer (no heap)', 'Arena merupakan pool tetap tanpa heap pada buffer yang disediakan pemakai.'),
    (7, 'ARENA-READ-ONLY', 172, 'data is filled once then only read (`ref[a]`)', 'Data Arena diisi sekali lalu dibaca melalui ref[a].'),
    (7, 'ARENA-PLAIN-TYPES', 172, 'plain types only', 'Arena hanya menyimpan tipe polos.'),
    (7, 'ARENA-ALLOC-REF', 172, '`alloc` uses `ref Arena`', 'alloc Arena memakai ref Arena.'),
    (7, 'ARENA-RESET-BORROW', 172, '`reset()` is rejected while references are active', 'reset Arena ditolak selama referensi masih aktif.'),
    (7, 'ARENA-FULL-MAYBE', 172, 'A full pool returns `Maybe`, not a crash.', 'Arena penuh mengembalikan Maybe, bukan crash.'),
    (7, 'ARENA-WRITABLE-DEFERRED', 172, 'A writable Arena waits for `ref mut[s]` (v2.0)', 'Arena writable menunggu ref mut[s] pada usulan v2.0; larangan ref mut[s] v1 tetap G2-PRD-9-REFMUT.'),
    (7, 'STD-WRAPS-CORE', 173, '`std` only wraps `core`', 'std hanya membungkus core sebagai satu sumber kebenaran tipe dasar.'),
    (7, 'CORE-EMULATOR-TESTS', 173, '`core` tests run in an emulator', 'Tes core dijalankan di emulator.'),
    (8, 'A-THREAD-CHANNEL-POLLING', 183, 'Threads + channels + polling I/O', 'Pilihan A adalah thread, channel dan polling I/O: sederhana tanpa fitur baru tetapi kurang efisien untuk puluhan ribu koneksi; belum menjadi keputusan.'),
    (8, 'B-ASYNC-AWAIT', 184, '`async/await` (state machines)', 'Pilihan B adalah async/await mesin keadaan: efisien untuk I/O dengan pewarnaan fungsi dan compiler lebih rumit; belum menjadi keputusan.'),
    (8, 'C-GREEN-THREADS', 185, 'Lightweight tasks (*green threads*)', 'Pilihan C adalah green threads runtime tanpa pewarnaan, dengan runtime lebih berat dan stack per task; belum menjadi keputusan.'),
    (8, 'RECOMMEND-A', 187, '**Recommendation:** start from A.', 'Mulai dari A hanya rekomendasi, bukan ratifikasi pilihan concurrency.'),
    (8, 'BENCHMARK-GATE', 187, 'server benchmarks show a thread per connection is not enough', 'B atau C hanya dipertimbangkan bila benchmark server menunjukkan thread per koneksi tidak cukup.'),
    (8, 'NO-DECISION-WITHOUT-DATA', 187, 'This decision is deferred until there is data.', 'Keputusan async ditunda sampai ada data; tidak ada implementasi async yang dikreditkan.'),
    (9, 'BORROW-FORMAL-MODEL', 195, 'A small formally checked model', 'Borrow checker memiliki model kecil yang diperiksa formal.'),
    (9, 'BORROW-DIFFERENTIAL', 195, 'differential testing against a reference', 'Borrow checker diuji differential terhadap referensi.'),
    (9, 'BORROW-RANDOM-SAFETY', 195, 'No unsafe program passes on a random test corpus', 'Gerbang verifikasi adalah tidak ada program tak aman lolos pada korpus uji acak; bukan klaim pembuktian universal.'),
    (9, 'REFMUT-SCOPED', 196, 'Scoped mutable borrows', 'ref mut[s] mutable ber-scope adalah usulan pasca-v1; larangan v1 tetap G2-PRD-9-REFMUT.'),
    (9, 'REFMUT-EXCLUSIVITY', 196, 'Exclusivity proof', 'Usulan ref mut[s] memerlukan bukti eksklusivitas.'),
    (9, 'REFMUT-NEGATIVES', 196, 'complete negative tests', 'Usulan ref mut[s] memerlukan tes negatif lengkap.'),
    (9, 'SIMD-LLVM', 197, 'mapping to LLVM vectors', 'Tipe SIMD seperti Vec4[Float32] dipetakan ke vektor LLVM.'),
    (9, 'SIMD-BENCHMARK', 197, 'Numeric benchmarks', 'SIMD memiliki gerbang benchmark numerik.'),
    (9, 'BACKEND-TARGETS', 198, 'WASM, other backends through LLVM', 'Backend tambahan mencakup WASM dan backend lain lewat LLVM.'),
    (9, 'BACKEND-SUITE-PARITY', 198, 'The same test suite on every target', 'Backend tambahan wajib menjalankan suite tes yang sama pada semua target.'),
    (9, 'GPU-EXPLORATION', 199, 'Exploration only', 'GPU/akselerator hanya eksplorasi.'),
    (9, 'GPU-NEED-GATE', 199, 'a real need from an AI project', 'Eksplorasi GPU/akselerator hanya bila ada kebutuhan nyata dari proyek AI.'),
    (10, 'CONVERT-DESIGN', 207, 'written design', 'Kontrak Convert tertunda pada v1.x dan memerlukan desain tertulis; tidak ada konversi diam-diam tetap rujukan PRD:5.'),
    (10, 'CONVERT-NEGATIVES', 207, 'negative tests', 'Kontrak Convert tertunda memerlukan tes negatif.'),
    (10, 'DEFAULT-TYPE-LIST', 208, 'type list', 'Kontrak Default tertunda memerlukan daftar tipe; nama dan API dasar tetap owner PRD:20/10.'),
    (10, 'DEFAULT-GENERIC', 208, 'generic behavior', 'Kontrak Default tertunda memerlukan perilaku generik yang ditentukan.'),
    (10, 'OPEN-SHAPE-GATE', 209, 'lint + inlay hints prove insufficient', 'open shape tetap tidak ada; usulan v1.x hanya bila lint dan inlay hint terbukti tidak cukup, melengkapi konteks mitigasi PRD:1.'),
    (10, 'FUNCTION-CONST-GENERIC', 210, 'a real need from the library', 'Const generic fungsi fn f[N] tertunda v1.x; sementara gunakan Span[T], dan perlu kebutuhan nyata dari pustaka.'),
    (10, 'USER-ANNOTATION-GATE', 212, 'macro engine complete', 'Annotation pengguna menunggu mesin macro selesai pada usulan v1.3; annotation bawaan v1 tetap owner PRD:15.'),
    (10, 'QUEUE-CONSISTENCY', 214, 'consistency with `vec`/`set`/`map`', 'Literal Queue tertunda v1.x mempunyai syarat konsistensi vec/set/map; status Queue.new tetap G2-PRD-2-QUEUE.'),
    (10, 'NARROW-CONVERSION-TABLE-TESTS', 215, 'conversion table tests', 'Keputusan narrowing yang sudah ratifikasi mempunyai syarat tes tabel konversi; semantik tetap owner G2-PRD-20-NARROW-*.'),
    (10, 'ARENA-COMPILER-AST', 217, 'compile-time data', 'Arena untuk AST compiler sementara memakai Anchor atau vec + indeks; keputusan usulan v1.2 berdasarkan data waktu kompilasi.'),
]

PREFIX = 'G2-ROADMAP-'

def atom_id(spec):
    return f'{PREFIX}{spec[0]}-{spec[1]}'


def validate_roadmap_inventory(root: Path, rows):
    errors = []
    row_map = {cells[0]: cells for _, cells in rows if len(cells) == 9}
    lines = (root / 'docs/design/roadmap/ROADMAP-v1-plus.md').read_text(encoding='utf-8').splitlines()
    for spec in SPECS:
        section, _, line, phrase, description = spec
        ident = atom_id(spec)
        if line > len(lines) or phrase not in lines[line - 1]:
            errors.append(f'roadmap inventory: original source clause changed or missing for {ident}')
        cells = row_map.get(ident)
        if cells is None:
            errors.append(f'roadmap inventory: missing canonical owner {ident}')
            continue
        if cells[1] != f'ROADMAP:{section}' or cells[3] != '[diusulkan]':
            errors.append(f'roadmap inventory: {ident} must retain its ROADMAP section and proposal label')
        if description not in cells[4]:
            errors.append(f'roadmap inventory: {ident} bounded scope does not match inventory requirement')
    return errors
