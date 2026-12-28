# compiler/claw_semantic/trait_resolution

Staged marker: there is no separate `trait` surface — contracts (`contract`/`implements`/`with`, the orphan rule, `@derive`) are the surface, and their resolution currently lives in `compiler/claw_semantic/type_checking/`. Do not invent trait semantics outside those contracts.
