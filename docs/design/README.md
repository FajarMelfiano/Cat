# Design — the main C@ language reference

**Status:** the author's approved design reference source, 2026-10-11.

This folder is the home of the main C@ language documents: `prd/` for the PRD and its change plan, `roadmap/` for the post-v1 direction, `archive/` for the old PRDs, and the G2 ledger (`FEATURE-STATUS.md` with its JSON manifest) plus `GLOBAL-EXAMPLES.md` at this folder's root. The three decision documents provided are preserved here; source contents are copied without changing the decisions or examples in them.

## Main documents

1. [`PRD.md`](./prd/PRD.md) — the language design decision package; the reference for syntax, semantics, and design principles.
2. [`PRD-CHANGES-v0.1-to-v1.0.md`](./prd/PRD-CHANGES-v0.1-to-v1.0.md) — the PRD change list, compiler versions, v0.1–v1.0 milestones, and acceptance evidence.
3. [`ROADMAP-v1-plus.md`](./roadmap/ROADMAP-v1-plus.md) — the direction after v1, including deliberately deferred features and the gates before working on them; its self-hosting placement (v1.1/v1.2) is superseded by the ratified design decision of 2026-12-23 — self-hosting starts at 0.5 and is fully self-hosted toward 1.0, referenced in [`PRD.md`](./prd/PRD.md#self-hosting-decision-23-dec-2026-starting-at-05-fully-toward-10).

**Ratification:** on 2026-10-11, the author explicitly ratified every decision in the PRD table, including entries originally marked 🟦. That mark is only a status trace from when the document was drafted, not an open issue. Ratification does not change the version boundaries and staging in the roadmap.

Use the three together: the PRD sets the design, the change plan governs the work up to v1, and the roadmap sets the post-v1 boundaries and order. Preserve the status markers and version boundaries as written; an item placed after v1 is not a v1 implementation requirement.

## Order of authority

- Documents in this folder reflect the latest design decisions and override conflicting old designs.
- [`archive/`](./archive/) holds two old PRDs for history and comparison only; its contents are not the latest decision source.
- The `docs/archive/ideas/` folder at the repository root is only a background archive. Some of its files use old syntax and decisions that conflict, so do not use it as the active specification.
- Design approval does not automatically mean a feature is available in the compiler. Implementation status must be proven from code, the test suite, and [`docs/changelog/`](../changelog); do not treat a `[sudah]` ("done") label in an old PRD as proof of current implementation.

## Decision sources

`PRD.md` comes from `cat-paket-solusi.md`, the change plan from `cat-perubahan-prd-v0.md`, and the roadmap from `cat-roadmap-v1-plus.md`. The document names here state their role as the project reference.

## Automatic summary (G7)

[`PRD-RINGKAS.md`](./prd/PRD-RINGKAS.md) is a derived output, not a second authoritative PRD. Its summary source is only human-written lines in [`PRD.md`](./prd/PRD.md): exactly one `Ringkas: <non-empty text>` on the first non-empty line after **every level-two heading (`##`) outside a code fence**, including the summary table and numbered sections 0–22. The document title, introduction, and `###` or deeper subsections need no marker of their own. The marker must be one line, with no indentation or trailing whitespace; the spelling `Ringkas: ` is exact. A marker inside a fence is not a summary source. An extra, malformed, or misplaced marker, or a section without a marker, fails the generator.

Run from the repository root (Python 3, standard library only):

```bash
python3 compiler/claw_tools/documentation/generate_prd_summary.py
python3 compiler/claw_tools/documentation/generate_prd_summary.py --check
```

Commit the marker source and the regenerated output together; do not edit the output directly. The generator copies headings and marker contents in source order, without summarizing other paragraphs, taking legacy text, or changing decision status. The output header/provenance still comes from the generator template. If a section/marker is deleted or changed, regeneration rebuilds the whole output so no old text remains.

I/O uses bytes and strict UTF-8 decoding: the source is never rewritten, and there is no Unicode normalization or automatic mojibake repair. LF and CRLF sources are accepted; the output is always UTF-8 without a BOM, with LF and exactly one final newline, including on Windows. This is a tooling default that can be changed through review, not a language design decision.

`--check` mode only reads and compares exact bytes, failing if the output is missing or stale. [`compiler/claw_tests/docs/run_doc_tests.sh`](../../compiler/claw_tests/docs/run_doc_tests.sh) runs this check, the generator regressions, and strict UTF-8 checks over the six existing source/archive documents in this folder. That runner is called by the full suite and Linux and Windows UCRT64 CI; CI does not silently fix or regenerate files.

The G2 inventory, classification, and evidence gate is closed on `main`, as recorded in the [G2 closure changelog](../changelog/2026-10-19-g2-inventory-gate-closure.md). Closing that gate is not a claim of compiler completeness or acceptance of all of v0.1; completing G7 likewise grants no version acceptance. There is no change to Arena, language features, v0.4+ staging, versions, or release policy.
