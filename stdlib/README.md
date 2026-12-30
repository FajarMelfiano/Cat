# stdlib

The standard library is written in Cat itself as the 0.4 prerequisite for self-hosting (ratified design decision, 2026-12-23: file I/O, a string builder, Vec, Set/Map, and just enough foreign support; the Cat lexer/parser starts at 0.5).

The compiler resolves the `std` and `core` import roots to module files in this tree, shipped beside the `claw` executable (`stdlib/` next to it or one level above; `CLAW_STDLIB_DIR` overrides the location for packaging and tests). `import std.string.{ StringBuilder, append_show, chars }` loads `stdlib/std/string.cat` in single-file mode and inside a project alike; a project folder named `std/` does not shadow the bundled tree, and a missing stdlib module is a diagnostic naming the searched locations, never an opaque binding. The `sys` root and claw.toml dependency roots stay opaque staged bindings for now.

Implemented so far: `std/string.cat` — `StringBuilder` (chunk appends of `Str`/`Char`/owned `String`/`Show`, reserve, clear, pairwise `finish`) and `chars` (strict UTF-8 decoding to `Vec[Char]`). Its public names are provisional until the author ratifies the 0.4 stdlib surface. Every other subfolder is an honest staged marker, not an implementation; today's builtin compiler surface is in docs/compiler/STATUS.md.
