# compiler/claw_ir/mir/validation

First real slice (2026-12-18): `mir_validation.{h,cpp}` structurally validates MIR against the CFG (duplicate labels, missing jump targets, instructions after a terminator, empty pick, try without a failure target; notes: unreachable blocks, missing terminators, duplicate temporary definitions) and `mir_check.cpp` orchestrates validation + drop dataflow, the `claw mir-check` report, and the pipeline gate at the MIR -> LIR boundary (`enforceMirCheck`, called by `buildLirProgram`). The report includes dataflow coverage statistics (`moves`, `untracked-call-args`, `untracked-receivers`, `scrutinee-consumes`, `scan-borrows`, `tracked-borrows`, `untracked-borrow-bindings`) so the part not yet tracked is never silently claimed.

Not yet full MIR validation: operand types, call arity, and layout consistency are not checked here.
