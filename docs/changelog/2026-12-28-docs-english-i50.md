# Docs in English (i50 lane): normative semantics and the dated plans translated — 2026-12-28

On top of `2935c68e` (integrasi49). Author: Inggrit Setya Budi.
Language only: no semantic, staging, or status claim changes; measured
numbers are unchanged (decimal commas/thousands separators converted to
English form, dates to ISO form, verified by a numeric-multiset
comparison: no number lost, only ISO date components added).

## Translated in this slice

- `spec/semantics/README.md` (6,987 words before, 931 lines preserved),
  the normative semantics contract for the 13 final decisions, the
  Arena/`Pool` revision, and the `Set`/`Map`/`Queue` and zero-size
  decisions, including the per-point status table and the open-conflicts
  list. Machine-read spellings keep their exact form: the G2 labels
  `[diputuskan]` (13) and `[diterima compiler]` (36), `[conflict]` (9),
  the atom IDs (including `G2-PRD-6-KEPUTUSAN-FE1`), and the two link
  anchors into the not-yet-translated PRD
  (`#21-arena-final-arenat-dan-idt`,
  `#22-keputusan-final-19-desember-2026-13-keputusan-dan-revisi-arena`),
  which move with the PRD slice. Illustrative identifiers inside code
  spans were translated with the prose (`value_lama` -> `old_value`,
  `kunci`/`nilai` -> `key`/`value`, the f-string example); no fixture,
  path, or link changed (link multiset identical). The resolved-conflict
  markers `[selesai ...]` became `[resolved ...]`; they are not
  validator-read.
- The dated plans `docs/compiler/plans/cat_native_design_2026-12-11.md`
  (3,438 words, 474 lines preserved) and
  `docs/compiler/plans/cat_structure_tidiness_plan_2026-12-11.md`
  (520 words). Both keep their historical banner and dated-plan status;
  translating them does not promote any plan statement to current
  contract. The one `[diputuskan]` label and one `[conflict]` marker in
  the native plan keep exact spelling.
- `docs/README.md`'s language-policy queue no longer lists
  `spec/semantics/README.md` or the dated plans. No active document
  links into a heading anchor of the three translated documents
  (checked by grep), so no anchor migration was needed.

## Boundary (deliberately not rewritten)

- Dated `docs/changelog/` entries and the design/ideas archives keep
  their historical language.
- Still queued, largest first (words, measured this slice):
  `docs/design/FEATURE-STATUS.md` (50,639; translation must move with
  validator headers, labels, descriptions, and quoted PRD excerpts),
  `docs/design/prd/PRD.md` (19,195; with generated `PRD-RINGKAS.md`,
  1,228), `docs/language/syntax-appendix.md` (16,803; with
  `check_syntax_appendix.py` table headers and its basis-line rule),
  `docs/compiler/frontend-syntax-inventory.md` (10,847), and
  `docs/design/memory-safety-invariants.md` (7,993) — 106,705 words in
  total. Until each slice lands, its Indonesian text remains the
  ratified record.

## Validation actually run

- `check_syntax_appendix.py`: ok, 198 entries (N=127 C=6 R=63 ?=2).
- `check_diagnostic_codes.py`: ok.
- `validate_feature_status.py`: PASS.
- Docs unit tests (`test_feature_status`, `test_feature_status_roadmap`,
  `test_feature_status_rewrite`, `test_feature_status_source_index`,
  `test_prd_summary`, run from `compiler/claw_tests/docs/`): 71 tests OK.
- Numeric-multiset, G2-label-count, code-span, and link-multiset
  comparisons of the three translated documents against the base
  commit: no number, label, or link lost.
- No compiler build: no compiler code changed.
