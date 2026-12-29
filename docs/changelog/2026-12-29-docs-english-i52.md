# Docs in English (i52 lane): canonical syntax appendix translated — 2026-12-29

On top of `24dacd51` (docs-English i51). Author: Inggrit Setya Budi.
Language only: no semantic, staging, or status claim changes; the
entry count is unchanged at 198 entries (127N/6C/63R/2?), verified
mechanically against the base commit (status sequence, CAT codes, G2
labels and IDs, F-* IDs, fixture names, and link targets all identical
as multisets; numbers identical apart from ISO date components, the
basis-hash bump, and decimal/thousands separators converted to English
form).

## Translated in this slice

- `docs/language/syntax-appendix.md` (16,841 words before, 1,543
  lines), the canonical per-syntax-form status appendix: the basis
  header and its reconciliation chain, status-code definitions, source
  shorthands, all ten entry groups (modules/share/import, declarations,
  types and generics, expressions/operators/auto-deref, control flow
  and patterns, ownership/borrow/move, collections, closures/f-strings,
  foreign/raw, annotations/derive), the N/C/R count table with its
  honest-count note, and the full status-delta history. Machine-read
  spellings keep their exact form: N/C/R/? status codes, the G2 labels
  `[diusulkan]` / `[diputuskan]` / `[diterima compiler]`, CAT codes,
  fixture and changelog file names, and every link target. Illustrative
  identifiers inside code spans were translated with the prose
  (`[elemen, ...]` -> `[element, ...]`); no fixture path, row status, or
  link changed. No active document links into a heading anchor of this
  document (checked by grep), so no anchor migration was needed.
- The appendix Basis line is raised to this slice's base `24dacd51`
  per the checker's basis discipline (an appendix edit after the basis
  must change the Basis line in the same commit); the header records
  that entries and statuses are unchanged from the `2935c68e`
  reconciliation of 2026-12-28, whose lane chain is preserved in
  translation.
- `compiler/claw_tests/docs/check_syntax_appendix.py`: the four
  machine-read header literals move with the translation
  (`## Delta status` -> `## Status delta`, `## Hitungan` ->
  `## N/C/R counts`, table headers `Bentuk`/`Kelompok` -> `Form`/
  `Group`). No check logic changed.
- `docs/README.md`'s language-policy queue no longer lists the syntax
  appendix.

## Boundary (deliberately not rewritten)

- Dated `docs/changelog/` entries and the design/ideas archives keep
  their historical language, including the appendix's own delta
  history above, which is translated as part of the living appendix
  document, not as a dated changelog entry.
- `docs/design/prd/PRD-RINGKAS.md` (1,228 words) is generated from
  `PRD.md` headings and `Ringkas:` lines by
  `generate_prd_summary.py` and marked do-not-edit; it cannot be
  translated ahead of the PRD itself, so it moves with the PRD slice.
- Still queued, largest first (words by `wc -w` on basis `24dacd51`):
  `docs/design/FEATURE-STATUS.md` (50,639; translation must move with
  validator headers, labels, descriptions, and quoted PRD excerpts) and
  `docs/design/prd/PRD.md` (19,333; with generated `PRD-RINGKAS.md`,
  1,228) — 71,200 words in total including `PRD-RINGKAS.md`. Until each
  slice lands, its Indonesian text remains the ratified record.

## Validation actually run

- `check_syntax_appendix.py`: ok, 198 entries (N=127 C=6 R=63 ?=2).
- `check_diagnostic_codes.py`: ok.
- `validate_feature_status.py`: PASS.
- `generate_prd_summary.py --check` and `test_prd_summary.py`: in sync
  (PRD and its generated summary untouched).
- Numeric, code-span, link, label, ID, fixture, and status-sequence
  multiset comparisons of the translated appendix against the base
  commit: nothing lost (only the basis-hash bump, ISO date components,
  and the illustrative identifiers named above).
- No compiler build: no compiler code changed (only the appendix
  checker's header literals).
