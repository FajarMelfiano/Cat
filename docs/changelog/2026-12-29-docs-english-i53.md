# Docs in English (i53 lane): PRD and its generated summary translated — 2026-12-29

On top of `3e7f3d85` (docs-English i52). Author: Inggrit Setya Budi.
Language only: no semantic, staging, or status claim changes. The
translation is line-for-line (1,153 lines before and after), so every
section, table row, and decision keeps its place; fenced code blocks
are byte-identical, and inline code spellings, CAT codes, G2 IDs and
labels (`[diusulkan]` / `[diputuskan]` / `[diterima compiler]`,
`[sudah]` / `[parsial]`), fixture and changelog file names, link
targets, and numbers are unchanged as multisets (dates move to
English month form, e.g. `19 Des 2026` -> `19 Dec 2026`; the two
verbatim quoted decision phrases in §15/§16 and the zero-size
`Ringkas:` quote keep their original wording as quotations).

## Translated in this slice

- `docs/design/prd/PRD.md` (19,333 words before, 1,153 lines), the
  whole authoritative PRD: the solution-package header and slogan,
  §0 safeguards, the 19-decision summary table, §1–§22 (shape
  construction, collection literals, `if`/`pick` expressions, letter
  rules and pattern grammar, `try`, operators, ranges/`scan`, tuples,
  lifetime/dataflow, default initialization, numeric literals/`Char`,
  strings, generic contracts, `slice`, `foreign c`/annotations/
  `rewrite`, PRD synchronization, modularity, milestones, closing
  decisions, final Arena, and the 13 final decisions with the Arena
  revision), and the dated decision sections after §22 (module,
  deref, uninit, built-in type names, self-hosting, Set/Map/Queue
  with its representation notes, zero-size, `Map.get_mut`, and the
  Span contract).
- `docs/design/prd/PRD-RINGKAS.md` (1,228 words before) regenerated
  from the translated headings and `Ringkas:` lines by
  `generate_prd_summary.py`; the generator's generated header is
  translated with it (`# C@ — PRD summary`, `Source: ...`). The
  machine-read `Ringkas:` marker keeps its exact spelling.
- Heading anchors migrate with the headings: 34 heading slugs change
  (§14 `slice` is unchanged), and 938 `PRD.md#...` references in
  active documents move to the new slugs — the G2 ledger rows in
  `FEATURE-STATUS.md` (315), `feature-status-atoms.json` (304), and
  `feature-status-source-index.json` (304), plus the README, STATUS,
  GLOBAL-EXAMPLES, design README, change plan, roadmap, standard
  library, and semantics references. Ledger row text itself does not
  move; it belongs to the ledger slice.
- The 315 PRD `source_excerpt`s in
  `feature-status-source-index.json` move with their source: each
  excerpt is now the translated line it quoted (the exact
  corresponding sentence, hand-mapped, for the 34 excerpts quoting
  lines over 80 words, including `G2-PRD-22-BITWISE-IS`, whose phrase
  occurs in both §6 and §22 and is mapped to its §22 occurrence).
  `requirement_description`s stay as they are; they mirror ledger row
  text and move with the ledger slice.
- Two documentation tests that pinned PRD prose move with it:
  `test_feature_status_global_evidence.py` (`**Valid variant —
  Unit:**`) and `test_feature_status_rewrite.py` (the `✅ Decided:
  enters **v1.x**, not v1.` excerpt); one anchor literal in
  `test_feature_status_source_index.py` follows the slug migration.
- `docs/README.md`'s language-policy queue no longer lists the PRD.

## Boundary (deliberately not rewritten)

- Dated `docs/changelog/` entries and the design/ideas archives keep
  their historical language, including their old PRD anchor slugs.
- `CONTRIBUTING.md` is untouched and stays human-first.
- Still queued: `docs/design/FEATURE-STATUS.md` (50,639 words by
  `wc -w` on basis `3e7f3d85`; translation must move with validator
  headers, labels, descriptions, and quoted excerpts) — the only
  remaining queued document, 50,639 words in total. Until its slice
  lands, its Indonesian row text remains the ratified record.

## Validation actually run

- `generate_prd_summary.py --check`: PRD summary in sync.
- `validate_feature_status.py`: PASS (all 315 migrated PRD excerpts
  verbatim in their anchored sections, anchors resolve).
- `run_doc_tests.sh` through its unittest step: summary sync,
  `test_prd_summary.py`, `validate_feature_status.py`,
  `feature_status_examples.py` PASS, unittest discover
  `test_feature_status*.py` 83 tests OK, syntax appendix ok
  (198 entries, N=127 C=6 R=63 ?=2), diagnostic codes ok. Its final
  PRD doc-test step was not run: no `claw` binary exists in this
  worktree (`doc-test setup failed: compiler executable not found`);
  the PRD fences it would check are byte-identical to the base.
- Line-count, fenced-code, link-target, CAT-code, G2-ID/label, and
  number multiset comparisons of the translated PRD against the base
  commit: nothing lost (only the date-form and illustrative
  `panjang` -> `length` code-span changes named above).
- No compiler build: no compiler code changed (only the summary
  generator's generated header text and documentation tests).
