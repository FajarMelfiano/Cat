# Docs in English (i51 lane): memory-safety invariants and frontend syntax inventory translated — 2026-12-29

On top of `42d6dd40` (integrasi50). Author: Inggrit Setya Budi.
Language only: no semantic, staging, or status claim changes; measured
numbers are unchanged (decimal commas/thousands separators converted to
English form, dates to ISO form, verified by a numeric-multiset
comparison: no number lost, only ISO date components added).

## Translated in this slice

- `docs/design/memory-safety-invariants.md` (7,993 words before,
  1,079 lines), the written formal argument: theorem statement and
  status, trusted base, per-layer invariants P/S/O/M/L/B/D, proof
  obligations, explicit guarantee limits, the argument-vs-implementation
  gap list, and how safety claims may be read. Machine-read spellings
  keep their exact form: `[conflict]` markers, CAT codes, fixture and
  changelog file names, and every link target (link multiset
  identical). No active document links into a heading anchor of this
  document (checked by grep), so no anchor migration was needed.
- `docs/compiler/frontend-syntax-inventory.md` (10,852 words before,
  801 lines), the per-form sema/HIR/MIR/LIR completeness audit:
  mechanical numbers, the [conflict] list with its resolutions, the
  110 form rows (F-LEX/F-TYPE/F-DECL/F-STMT/F-EXPR/F-PAT/F-BUILTIN,
  status symbols and row IDs unchanged), diagnostics, dead code, HIR,
  MIR→LIR, supporting AST nodes, audit probes, and the
  lowering-readiness assessment. The G2 labels `[diusulkan]` /
  `[diputuskan]` / `[diterima compiler]` and `[conflict]` markers
  keep exact spelling; illustrative identifiers inside code spans
  were translated with the prose (`Tipe` -> `Type`, `Nama[...]` ->
  `Name[...]`, `get_mut(...) = nilai` -> `get_mut(...) = value`);
  no fixture path, row ID, status symbol, or link changed
  (multisets identical). No active document links into a heading
  anchor of this document (checked by grep).
- `docs/README.md`'s language-policy queue no longer lists either
  document.

## Boundary (deliberately not rewritten)

- Dated `docs/changelog/` entries and the design/ideas archives keep
  their historical language.
- Still queued, largest first (words by `wc -w` on basis `42d6dd40`):
  `docs/design/FEATURE-STATUS.md` (50,639; translation must move with
  validator headers, labels, descriptions, and quoted PRD excerpts),
  `docs/design/prd/PRD.md` (19,333; with generated `PRD-RINGKAS.md`,
  1,228), and `docs/language/syntax-appendix.md` (16,841; with
  `check_syntax_appendix.py` table headers and its basis-line rule) —
  88,041 words in total including `PRD-RINGKAS.md`. Until each slice
  lands, its Indonesian text remains the ratified record.

## Validation actually run

- `audit_frontend_inventory.py --quiet`: OK, inventory covers every
  AST struct, TokenKind, CAT code, MirInst and LirInst; 157 cited
  `.cat` fixtures exist; 110 form rows.
- `check_syntax_appendix.py`: ok, 198 entries (N=127 C=6 R=63 ?=2).
- `check_diagnostic_codes.py`: ok.
- `validate_feature_status.py`: PASS.
- Numeric-multiset, code-span, link, label, row-ID, and status-symbol
  comparisons of the two translated documents against the base
  commit: no number, label, row, status, or link lost (only ISO date
  components added and the illustrative identifiers named above).
- No compiler build: no compiler code changed.
