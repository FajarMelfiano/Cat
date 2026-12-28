# Integrasi48 lane a06: claim literal accessor generik CAT0202, tutor `set{}` — 28 Des 2026

Lane a06 di atas integrasi48 residual (`1b03283e`).
Retest Koda atas release alpha: a09/a15/a16 sudah
`CAT0202` dan pasangan legal sekali exact, tetapi
helper generik `call_any[T](h: ref T, f: fn(ref T)
-> ref Pool)` yang accessor-nya diserahkan sebagai
literal (`call_any[Holder](ref h, |x| x.f())`) dua
kali masih false-accept di check/build/debug+release
lalu abort 134 panic `already taken`; varian dua
lapis generik dan generik-lalu-direct juga lolos.
Klaim tertutup integrasi45 adalah bentuk accessor
terikat nama (`val access: fn(...) = |x| x.f()`),
yang tetap `CAT0202` di basis.

## Akar

Summary generiknya sendiri benar: summary literal
`|x| x.f()` membawa call dependency `.f` pada
argumennya, dan event summary pemanggilan
`call_any` mengomposisikannya menjadi root statis
`pool` di depth 1 (terbukti dump sementara, lalu
dibuang). Yang hilang adalah guard root itu pada
binding hasil pertama. Candidate set hasil call
tidak terbukti untuk bentuk literal — candidate
set literal accessor tidak ada karena return-nya
menamai parameternya — sehingga
`acquireCarrierCandidateTokens` jatuh ke koleksi
konservatif yang hanya menamai tempat holder dan
membuang token claim statis yang sudah ditambahkan
candidate set pada jalur terbukti. Hasil pertama
tidak memegang guard statis, pemanggilan kedua
tidak melihat root hidup, dan recheck instansiasi
lolos. Bentuk plain (non-generik) literal yang sama
juga false-accept di basis.

## Perbaikan

`acquireCarrierCandidateTokens`: sesudah candidate
set terbukti atau koleksi fallback, token claim
statis terbukti dari ekspresi yang memperoleh nilai
(call/operator/if/pick) selalu ikut di-acquire
sebagai guard carrier, dedup terhadap candidate
yang sudah ada. Memegang nilai closure saja tidak
menstamp apa pun — claim terjadi saat dipanggil,
dan summary-nya yang menstamp hasil call itu.

Hasil: literal generik dua kali, dua lapis generik,
generik-lalu-direct, dan plain literal dua kali
semua `CAT0202` di check (paritas build dan
build --release untuk bentuk asal); sekali panggil
legal exact debug+release. Test pengunci: empat
fixture check-fail baru, pasangan legal literal
sekali ditambahkan ke
`revise_nested_claim_legal_native` (output
`0/0/0`, ekspektasi native diperbarui).

## Gesekan `set{}`

Terbukti: `var s: Set[Int32] = set{}` memberi
`CAT0103` dengan tutor menyarankan
`import ...{ set }` dan `set.new(...)`, padahal
`set{}` adalah tebakan literal koleksi. Tutor
sekarang menamai bentuk yang ada: `set(1, 2)`,
`set()` dengan binding teranotasi, atau
`Set[Int32].default()`; `vec{}` serupa menunjuk
`vec[1, 2]`/`Vec[Int32].default()`. Kode tetap
`CAT0103`, fixture pengunci baru. Tidak ada
sintaks/entri/status baru; lampiran sintaks tidak
berubah.
