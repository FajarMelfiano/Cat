# Docs in English (i54 lane): G2 ledger translated — 2026-12-29

On top of `afbae481` (integrasi53 residual). Author: Inggrit Setya
Budi. Language only: no semantic, staging, label, or status claim
changes. The translation is line-for-line (617 lines before and
after), so every heading, table row, and crosswalk entry keeps its
place; the 509 ledger rows keep their IDs, sources, and labels
(101 `[diterima compiler]` / 284 `[diputuskan]` / 124 `[diusulkan]`),
and link targets, CAT codes, G2 IDs, and numbers are unchanged as
multisets (dates move to English month form, e.g. `19 Des 2026` ->
`19 Dec 2026`; three illustrative placeholder code spans move with
the prose: `[elemen, ...]` -> `[element, ...]`,
`a <= b <= panjang` -> `a <= b <= length`, and
`<ekspresi bertipe Result>` -> `<Result-typed expression>`).

## Translated in this slice

- `docs/design/FEATURE-STATUS.md` (50,639 words before by `wc -w`,
  56,419 after), the whole G2 ledger: the audit header and counting
  rules, all 509 rows (semantic decision, implementation scope,
  acceptance evidence, remainder, non-compiler dimension), the
  §§11–20 no-duplicate-label references, the open-residuals and
  PRD-CHANGES governance sections, the S84 corpus checklist, the
  S96–115 milestone acceptance crosswalk, the roadmap proposal rows,
  and the gate-status history. The table header is now
  `ID | Source | Slice | Label | Semantic decision |
  Implementation scope | Acceptance evidence | Remainder |
  Non-compiler dimension`, and an accepted row's scope prefix moves
  `Teruji:` -> `Tested:`. The machine-read G2 labels keep their exact
  spelling; renaming them remains a coordinated ledger/validator
  change, not a documentation edit.
- Quoted evidence excerpts («...») are translated as text following
  the already-English source wording as closely as the ledger's
  sub-phrase quoting allows. They are translations, not guaranteed
  verbatim quotations of the PRD/ROADMAP lines they cite; the
  verbatim record stays in `feature-status-source-index.json`'s
  `source_excerpt`s, which this slice does not touch.
- `validate_feature_status.py` moves with the ledger: the exact
  9-column header tuple, the accepted-scope `Tested:` prefix, and its
  two Indonesian error messages. The universal/none claim regexes
  stay bilingual on purpose: they still guard both languages'
  completion vocabulary, so nothing is weakened.
- `feature-status-source-index.json` `requirement_description`s move
  with the row text they mirror: 432 were byte-identical to their
  ledger decision cell and propagate mechanically from the
  translated cell; the 77 that differ (shorter or older variants)
  are translated individually, keeping their own wording.
- `feature_status_roadmap.py`'s 108 inventory `SPECS` descriptions
  move to the translated decision cells they pin.
- Documentation tests that pinned ledger prose move with it:
  `test_feature_status.py` (synthetic header, `Tested:` prefix),
  `test_feature_status_global_evidence.py` (`PR #26 open/unmerged`),
  `test_feature_status_pick_evidence.py` (`Does not prove
  exhaustiveness`), `test_feature_status_rewrite.py` (`Only rewrite
  staging/existence`, `ROADMAP header`, `S80 is only historical
  migration provenance`, `G2 remains NOT CLOSED`), and
  `test_feature_status_roadmap.py` (`G2 remains NOT CLOSED`).
- `docs/README.md`'s language-policy queue no longer lists the
  ledger. With this slice the active-document queue is empty; what
  remains untranslated is historical only.

## Boundary (deliberately not rewritten)

- Dated `docs/changelog/` entries and the historical summaries
  under `docs/design/archive/` and `docs/archive/` keep their
  historical language, including old anchor slugs and the ledger's
  old Indonesian headings.
- `CONTRIBUTING.md` is untouched and stays human-first.
- No heading in the ledger is linked from an active document
  (`FEATURE-STATUS.md#` has no inbound references outside
  changelogs), so the translated headings break no anchor.

## Validation actually run

- `validate_feature_status.py`: PASS.
- unittest `test_feature_status*.py`: 83 tests OK (two translation
  wordings were adjusted to keep existing guards exact: the
  `**509 ID**` count pin format, and one scope sentence reworded
  from "all `error[CAT01xx]`" to "each `error[CAT01xx]`" so the
  broad-completion-claim guard keeps its meaning).
- `generate_prd_summary.py --check`: PRD summary in sync;
  `test_prd_summary.py` 14 tests OK; `feature_status_examples.py`
  PASS; syntax appendix ok (198 entries, N=127 C=6 R=63 ?=2);
  diagnostic codes ok.
- Line-count, blank-line, row-structure, label-count, link-target,
  CAT-code, G2-ID, quote-count, and number multiset comparisons of
  the translated ledger against the base commit: nothing lost
  (only the date-form and placeholder code-span changes named
  above).
- `run_doc_tests.sh`'s final PRD doc-test step was not run in this
  slice: no `claw` binary exists in this worktree yet, and the PRD
  fences it would check are unchanged by this slice. No compiler
  code changed (only documentation tests and the ledger validator).
