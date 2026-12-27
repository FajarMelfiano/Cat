# Integrasi43 audit: store lewat carrier dan dispatch terforward — 28 Des 2026

Lane audit adversarial di atas integrasi42 (`771e1f78`). Probe RED
terbukti eksekusi di basis (panic `already taken` debug+release atau
output stale-buffer berbeda debug/release, `check`/`validate`/`llvm`
semua lolos), lalu fix akar dan pasangan legal exact debug+release.
Tidak ada keputusan belum ratifikasi yang diputuskan sepihak.

## RED terbukti dan akar

1. **Claimer dibuat implementasi lalu disimpan lewat bound dispatch.**
   `run_arm(ref mut holder)` dengan `arm` mem-push `|| claim_len()`,
   handle hidup, lalu `holder.fs[0]()` panic. Dispatch langsung
   `holder.arm()` tertolak benar. Akar: ringkasan dispatch konservatif
   integrasi42 hanya meng-union ringkasan argumen may-carry ke target;
   claimer yang dibuat implementasi sendiri tidak punya argumen.
   Fix: `DispatchTerm.storeTarget` — term menamai apa yang dispatch
   mungkin simpan ke input place itu, resolve membaca store summary
   implementasi terpilih untuk target tersebut. Term hanya untuk
   target mutabel dan input target dikosongkan (term read-dispatch
   dan substitusi-diri membuat resolusi meledak; fixture subset
   kontrak kembali 0,065 dtk).
2. **Self-store provenance/claim diteruskan lewat wrapper dispatch.**
   Helper konkret, metode `arm2(self)`, generik bersarang, dan dua
   lapis helper di sekitar `run_arm` semuanya lolos lalu `go()` membaca
   buffer stale; varian claim panic. Dispatch langsung tertolak benar.
   Akar: forward store-effect sema membaca efek generik callee yang
   unproven, bukan mengevaluasi ulang persamaan callee pada type
   arguments konkret. Fix: `StoreForward.calleeTypeArgs` dan
   re-evaluasi persamaan callee dengan binding tersubstitusi
   (memoized per ronde, siklus generik rekursif membaca efek generik
   konservatif, binding identitas dilewati). Workspace: walk ekspor
   membuktikan ulang sibling generik pada instansiasi konkret
   (`proveSiblingAt`), jadi pasangan maker/helper impor tertolak di
   importer sama seperti lokal.
3. **Assign lewat payload `get_mut`/`try_get_mut`.** Slot Map, Arena,
   Pool, row, Span turunan row, field lewat payload, helper/metode:
   claimer panic, provenance stale. Akar: env claim payload tidak
   beralias ke tempat kontainer ultimat dan retarget ownership
   mengadopsi guard/claim hanya ke binding carrier yang mati di akhir
   branch; token leksikal carrier `get_mut` Map dan Span writable
   berkind `ref` sehingga successor melewatkannya. Fix: alias payload
   di env claim (scrutinee ident/call `get_mut`/`try_get_mut`/`get`/
   `try_get`), `successorUltimatePlaces` membawa path tempat ultimat
   dan menerima token leksikal carrier, assign/write-through dan
   store helper mencatat guard+claim di tempat ultimat.
4. **Store claim lewat parameter `ref mut Span[T]` dan Span contract.**
   Helper Span, claimer dibuat di helper, contract `put(self, ref mut
   Span, f)` dan implementasi yang membuat claimer sendiri: panic.
   Bentuk provenance tertolak benar. Akar: store summary helper dicatat
   di root carrier `v`, bukan kontainer ultimat `fs`/`bag.fs`.
   Fix keluarga 3 (successor place + dispatch store term) menutupnya.

## Tertutup / bukan RED (terprobe)

- `Set[fn]`/`Map[fn,V]` generik, derive Hash berfield fn,
  `Set[Maybe[fn]]`: `CAT0109` (opsi B final).
- Saturasi claim: partial 69/70 dan full 70 di samping handle
  `CAT0202` konservatif; partial 60 legal exact `1`.
- Self-store varian assign-index/replace/Map/Queue/nested/cross-holder/
  conditional/maker/swap/capture-field-sendiri: tertolak benar.
- Dispatch store argumen (receiver kedua, return Bag, nested/helper,
  impl via helper): tertolak benar pola handle hidup.
- Nilai generik kontainer (`make_vec[T]`, `make_map[T]`, nested Wrap,
  identity): tertolak benar pola handle hidup.
- Progress CLI PTY (`TERM=xterm-256color`): build/run debug+release
  mencapai `Linking [6/6]` sebelum Completed. Kosmetik tersisa:
  render awal nama placeholder `app` dan `Checking` ter-render dua
  kali; tidak diubah lane ini.
- Claim-first lalu `take()` kedua panic adalah semantik take-once
  teratifikasi, bukan RED ringkasan.

## Fixture

Bad `CAT0202`: `revise_bad_self_store_dispatch_wrapper_go`,
`..._method_go`, `..._nested_go`, `..._workspace`,
`revise_bad_static_claim_dispatch_arm_store`,
`..._dispatch_wrapper_store`, `..._get_mut_assign_store`,
`revise_bad_span_fn_get_mut_assign_store`,
`revise_bad_static_claim_span_param_store`,
`..._span_contract_store`. Legal exact debug+release:
`revise_store_carrier_dispatch_legal_native` (`42 0 7 8 7 9`) dan
`revise_dispatch_store_workspace` (`42`).

## Gate

- Build produk SDK LLVM 23.1.3: 0 warning. No-LLVM: 0 warning.
  Produk clang sistem 18.1.3: 0 warning.
- Frontend suite: `[frontend/pass] 1740 counted cases`.
- ctest no-LLVM 7/7. ctest produk: run penuh 15/17 dengan
  `native-object-api` Not Run (exe test belum terbuild, hanya target
  `claw`) dan `native-direct-integration` Timeout 240 dtk di mesin
  berbagi; sesudah build semua target, rerun keduanya 2/2
  (native-direct 136,81 dtk), jadi 17/17 terverifikasi gabungan.
- Fixture legal exact debug+release seperti di atas; fixture bad
  `CAT0202` di frontend suite.

## Residual jujur

- False-reject konservatif teramati, tidak diubah: store Span lokal
  `r1/r3`, Span elemen field, Span reassign, Span store di `arm`,
  generic stash self-store di `arm`.
- Saturasi claim >64, reset field closure sendiri, claim parsial
  lewat parameter/helper tetap konservatif tercatat integrasi42.
- Perf belum linear (lane perf terpisah).
