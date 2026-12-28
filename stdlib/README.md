# stdlib

Structure reserved for later: the standard library will be written in Cat itself as the 0.4 prerequisite for self-hosting (ratified design decision, 2026-12-23: file I/O, a string builder, Vec, Set/Map, and just enough foreign support; the Cat lexer/parser starts at 0.5). Every subfolder is an honest staged marker, not an implementation; today's builtin compiler surface is in docs/compiler/STATUS.md.
