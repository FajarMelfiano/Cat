# Docs in English (i48 lane): active surface translated, historical boundary recorded — 2026-12-28

Repository documentation is English. This slice, on top of `1b03283e`,
translates the active documentation surface that was still Indonesian or
mixed Indonesian/English, and records the boundary of what was deliberately
not rewritten. Author: Inggrit Setya Budi (full name unchanged wherever it
appears).

## Translated in this slice

- All 61 staged-marker READMEs under `compiler/`, `stdlib/` (including the
  repeated standard-library staging note), and the bootstrap/target/runtime
  markers.
- `docs/design/README.md`, `docs/design/GLOBAL-EXAMPLES.md`,
  `docs/ownership/README.md`, `spec/ownership/README.md`,
  `docs/archive/ideas/README.md`, and `docs/bench/RESULTS.md` (numbers
  converted to English decimal points/thousands separators; measured values
  unchanged).
- Compiler notes: MIR drop/move analysis, MIR validation, runtime
  stack/startup, the formatter note, and the integration-gate README.
- All six `src/examples/*/README.md` prose (code and expected-output blocks
  unchanged). Note: the generics and collections example prose still carries
  older staged claims (closure type parameters, `@derive(Show)`,
  `Set`/`Map`/`Queue`); this slice translated language only and did not
  silently change those claims — they need a separate accuracy pass.
- The Indonesian tail section of `docs/ARCHITECTURE.md` (ownership-checking
  split contract) and mixed fragments in `docs/compiler/STATUS.md`'s
  neighbours: `frontend-safety-status.md`, `roadmap-next.md`,
  `syntax-form-inventory.md` (the PRD quote is now marked as translated),
  and `docs/language/README.md` (also corrected: SPEC lives under `spec/`,
  not the repository root).
- A documentation-language policy section in `docs/README.md`.

Already English before this slice (verified, not rewritten): root
`README.md`, `CONTRIBUTING.md`, `docs/README.md`, `docs/getting_started/`,
`spec/SPEC.md`, and `docs/compiler/STATUS.md` prose.

## Deliberately not rewritten (the boundary)

- **Historical changelog:** the dated entries under `docs/changelog/` are
  evidence written at the time. They are not silently rewritten; this entry
  and future entries are in English. The index intro in
  `docs/changelog/README.md` is translated; entry titles in the index keep
  their historical wording.
- **Machine-read markers:** the G2 ledger labels `[diusulkan]` /
  `[diputuskan]` / `[diterima compiler]` and the PRD summary marker
  `Ringkas:` are validated exact spellings
  (`compiler/claw_tests/docs/validate_feature_status.py`,
  `generate_prd_summary.py`). Renaming them is a coordinated
  ledger/validator/generator change, not a documentation edit. Link anchors
  into untranslated design documents keep their current slugs.
- **Large internal design documents** still Indonesian and queued as later
  slices, largest first: `docs/design/FEATURE-STATUS.md` (617 lines, the G2
  ledger — translation must move with its validator/manifest),
  `docs/language/syntax-appendix.md` (1,541),
  `docs/design/prd/PRD.md` (1,149; its `Ringkas:` markers feed
  `PRD-RINGKAS.md`, so PRD + summary regenerate together),
  `docs/design/memory-safety-invariants.md` (1,079),
  `spec/semantics/README.md` (931),
  `docs/compiler/frontend-syntax-inventory.md` (801),
  `compiler/claw_backend/optimization/README.md` (447),
  `docs/compiler/plans/` (474 + 73, dated plans),
  `spec/memory_model/arena.md` (311),
  `compiler/claw_ir/mir/analysis/borrow_check/README.md` (246),
  `docs/design/roadmap/ROADMAP-v1-plus.md` (217),
  `docs/compiler/v0.1-v0.3-acceptance-matrix.md` (171),
  `compiler/claw_ir/mir/analysis/closure_escape/README.md` (99),
  `compiler/claw_tests/semantic/fixtures/arena_final/README.md` (99),
  `docs/design/prd/PRD-CHANGES-v0.1-to-v1.0.md` (117),
  `docs/design/prd/PRD-RINGKAS.md` (136, generated),
  `docs/compiler/native-llvm-migration.md` (72), and the design archive
  summaries under `docs/design/archive/` (1,468 + 2,537, historical).
  Until a document's slice lands, its Indonesian text remains the ratified
  record.

## Terminal color audit (recorded, code unchanged)

One color decision exists and is consistent: `streamColorEnabled`
(`driver_output.cpp`) — TTY + no `NO_COLOR` + `TERM` set, non-empty, not
`dumb`; Windows always plain; help follows stdout, diagnostics/progress
stderr. The palette, however, is defined only for help
(`driver_cli.cpp`: bold cyan headings, bold green commands, yellow options,
dim silver placeholders, silver descriptions) while progress, diagnostics,
and completion hard-code their own codes in `driver_internal.h`,
`driver_output.cpp`, `driver_paths.cpp`, and `main.cpp`. Recorded
inconsistencies for a later code slice: progress `Building`/bar cyan `36`
(not the help heading bold cyan), package bold silver `1;37`, stage yellow
`33`, version/counter dim `2`; `Completed`/`Running` bold green `1;32`
with the running path uncolored, but the build `Output` line dim cyan
`36;2` as a whole line; error bold red `1;31` everywhere, warning amber
256-color `1;38;5;214` (the only 256-color code), `= help:` cyan `36`,
`= note:` dim blue `2;34` (only in the diagnostic recoloring path).
`docs/getting_started/CLI.md` described stage names as bold and the module
as dim; that description is corrected to match the code in this slice.
