# stdlib/std/fs

Implemented as `stdlib/std/fs.cat` (i66): `import std.fs.{ File, IoError, remove_file }` — a move-only `File` handle with consuming `close`, binary-exact `write_bytes`/`read_bytes`/`read_chunk`, `write_text`/`read_text` (strict UTF-8), `size`, and named `IoError` failures, built on the confined `raw Bytes`/`raw MutBytes` foreign borrow. Public names are provisional pending author ratification of the 0.4 stdlib surface; errno and close-on-drop are still open decisions. See `docs/changelog/2026-12-30-i66-fileio-bytes-std-fs.md`.
