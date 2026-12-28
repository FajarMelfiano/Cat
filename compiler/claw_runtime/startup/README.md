# compiler/claw_runtime/startup

Startup is currently the platform CRT + runtime IR. The `main` wrapper emitted by the builder (`compiler/claw_backend/codegen/direct/builder.cpp`) calls `claw.runtime.stack_guard.install` once before the user entry (the stack-overflow guard; see `../stack/README.md`); there is no other runtime init. Platform-specific startup outside GNU/Linux x86_64 remains staged.
