# Integrasi50 ergonomics: workspace default input on every project verb — 2026-12-28

Author decision (28 Dec 2026): workspace `claw run` already works
with no input, so `claw build` and `claw build --release` must too.
Auditing the other verbs for the same consistency, the driver now
has exactly one default-input rule instead of a per-verb
requirement: every project verb (`build`, `run`, `check`,
`validate`, `llvm`, and the `ast`/`hir`/`mir`/`lir`/`mir-check`
inspection forms, aliases included) takes an optional `[input]`,
and with no input the current folder is the input, so it must be a
project root containing `claw.toml`. Usage forms are
`claw build [--release] [input] [output]`,
`claw llvm [--release] [input]`, `claw ast [--json] [input]
[output]`, `claw check [input]`, and likewise for the rest, in
help, usage-error tutors, README, CLI reference, architecture,
building guide, and SPEC. The first positional is always the
input, never an output, so no lone name is guessed.

The exceptions are named, not accidental: `claw doc <source.cat>`
keeps its file required (workspace-wide documentation is not
generated yet; bare `claw doc` is `error: missing <source.cat> for
'claw doc'` plus its help), and `fmt`/`clean`/`init` already
defaulted to the current folder. A current folder without
`claw.toml` — a lone `.cat` file, `main.cat` plus modules, a
project subfolder, a legacy manifest — is rejected by the loader
with the same init/single-file/project-root tutor on every verb,
never searched for an entry, and bare `build` there creates no
`target/` or `build/`. Single-file programs are unchanged: pass
the file itself.

Exactness fixes on the same surface: a build failure before the
project loads (usage error, frontend-only rejection, folder
without `claw.toml`) now names the current folder instead of the
placeholder `` `<input>` `` or a bare `` `.` `` (once the project
loads, the manifest name takes over as before), and colored
diagnostics stripped of escapes are now byte-identical to the
pipe text (the color line loop used to invent a final blank
line). Help/progress/error keep the stream rule: colored on a
color TTY, exact plain text through a pipe, `NO_COLOR`, or TERM
unset/empty/`dumb`; bare-build progress paints the same exact
counter/pass sequence as the explicit folder form. The
frontend-only no-LLVM variant rejects bare `build`/`build
--release`/`run`/`llvm` honestly naming the folder, while bare
`check`/`validate`/`ast`/`mir-check` work in the root.

Evidence: `run_build_ux_tests.py` gains
`run_workspace_default_tests` (bare vs explicit byte-identical
for check/validate/ast/hir/mir/mir-check/lir/llvm/llvm
--release, exact pipe summaries and executed output for bare
build/build --release/build-native/run, bare fmt/clean, doc
exception, invalid-usage exactness, single-file-folder and
subfolder rejection on every verb) plus PTY bare-build progress
and colored-tutor exactness; `run_ast_tests.py`,
`run_cli_status_tests.sh` folder matrix, and
`run_no_llvm_rejection_tests.py` pin the same forms. No syntax,
semantics, or G2 label change; appendix and ledger unchanged.
Version stays 0.3.0 development build.
