# Docs in English (i49 lane): design plan, roadmap, arena contract, and compiler notes translated — 2026-12-28

On top of `f1f1d889` (integrasi48). Author: Inggrit Setya Budi.
Language only: no semantic, staging, or status claim changes; measured
numbers are unchanged (decimal commas/thousands separators converted to
English form, verified by a numeric-multiset comparison on the bench and
optimization documents).

## Translated in this slice

- `docs/design/prd/PRD-CHANGES-v0.1-to-v1.0.md` and
  `docs/design/roadmap/ROADMAP-v1-plus.md`, line-count preserving
  (117 and 217 lines), so `PLAN:S<line>` sources and roadmap line
  references stay exact. Heading slugs moved to English; every active
  anchor into them was migrated (ledger rows, atom manifest, source
  index, `GLOBAL-EXAMPLES.md`, validator and its tests — verified
  slug-only diffs on the ledger/manifest). The 194 PLAN/ROADMAP
  `source_excerpt` quotes in `feature-status-source-index.json` and the
  roadmap inventory phrases in `feature_status_roadmap.py` now quote the
  English text verbatim; `requirement_description` fields and ledger row
  text stay Indonesian until the ledger slice, because the validator
  binds descriptions to ledger cells.
- `spec/memory_model/arena.md` (the normative Arena/Pool contract),
  `docs/bench/RESULTS.md` (the i48 dense-holes section had overwritten
  the i48 English translation when the Map lane integrated; restored and
  completed), `docs/compiler/v0.1-v0.3-acceptance-matrix.md`,
  `docs/compiler/native-llvm-migration.md`,
  `compiler/claw_backend/optimization/README.md`,
  `compiler/claw_ir/mir/analysis/borrow_check/README.md`,
  `compiler/claw_ir/mir/analysis/closure_escape/README.md`, and
  `compiler/claw_tests/semantic/fixtures/arena_final/README.md`
  (its stale "frontend only" Pool sentence was translated as-is, not
  silently corrected; the table row in the same file already records
  native Pool lowering).
- Mixed fragments in otherwise-English active documents: `Fase` →
  `Phase` (CONTRIBUTING, AGENTS, compiler README, STATUS, ARCHITECTURE;
  no anchor pointed at those headings), `dense berlubang` and one
  Indonesian parenthetical in STATUS, glosses for the historical
  `[sudah]`/`[parsial]` labels in AGENTS.

## CONTRIBUTING human-first audit

CONTRIBUTING was already English and author-led with proportional AI
disclosure. Added: a smallest-first ways-to-help list (bug report and
language-feedback issue templates, documentation fix, regression test),
an explicit note that a documentation-only change needs the three
no-build documentation checkers (commands given, including the
ledger validator and its anchor/excerpt coupling), a short-entry
clarification for the per-change changelog rule, and the
dated-entries-are-historical / new-entries-in-English rule. No policy
change: design authority order, ratification, evidence bar, and the
authorship/AI-assistance section are unchanged.

## Boundary (deliberately not rewritten)

- Dated `docs/changelog/` entries and the design/ideas archives keep
  their historical language.
- Machine-read markers keep exact spelling: G2 labels
  `[diusulkan]`/`[diputuskan]`/`[diterima compiler]`, `Ringkas:`, and
  historical `[eksperimental]`/`[sudah]`/`[parsial]` mentions.
- Still queued, largest first (words, measured this slice):
  `docs/design/FEATURE-STATUS.md` (50,704; translation must move with
  validator headers, labels, descriptions, and quoted PRD excerpts),
  `docs/design/prd/PRD.md` (19,355; with generated `PRD-RINGKAS.md`),
  `docs/language/syntax-appendix.md` (16,878; with
  `check_syntax_appendix.py` table headers),
  `docs/compiler/frontend-syntax-inventory.md` (11,466),
  `docs/design/memory-safety-invariants.md` (8,098),
  `spec/semantics/README.md` (7,017), and the dated
  `docs/compiler/plans/` (3,982). Until each slice lands, its Indonesian
  text remains the ratified record. `docs/README.md`'s language policy
  now names this queue.

## Validation actually run

- `check_syntax_appendix.py`: ok, 198 entries (N=127 C=6 R=63 ?=2).
- `check_diagnostic_codes.py`: ok.
- `validate_feature_status.py`: PASS (after excerpt/anchor migration;
  it correctly failed on every stale excerpt before).
- Docs unit tests: `test_feature_status`, `test_feature_status_roadmap`,
  `test_feature_status_rewrite`, `test_feature_status_source_index`,
  `test_prd_summary` — 71 tests; the 18 initial failures were stale
  Indonesian phrase assertions in the rewrite/roadmap tests, updated to
  the English source text, then green (rewrite module re-run 3/3, the
  roadmap header test re-run individually).
- Numeric-multiset check on `docs/bench/RESULTS.md` and
  `compiler/claw_backend/optimization/README.md`: no measured value lost
  (only December month numbers added by ISO dates).
- No compiler build: no compiler code changed; the only code touched is
  documentation validators/tests quoting the translated documents.
