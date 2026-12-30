# stdlib/alloc/string

The string builder lives in `stdlib/std/string.cat` (`import std.string.{ StringBuilder, append_show, chars }`), the first Cat-written stdlib module. Whether the eventual layering keeps it under `std` or moves it under `alloc` is an open author decision; this folder stays a staged marker until then, and no second implementation grows here.
