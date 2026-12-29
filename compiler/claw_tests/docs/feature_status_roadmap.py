#!/usr/bin/env python3
"""Independent, source-bound inventory requirements for non-rewrite roadmap atoms.

The source is never generated or modified. Each tuple specifies one bounded
proposal, its original source line, and a verbatim distinguishing phrase.
Ratified names/staging/basic rules are cross-referenced, not reclassified.
"""
from pathlib import Path

# section, suffix, original source line, exact phrase, bounded semantic scope
SPECS = [
    (0, 'DESIGN-FIRST', 11, 'Written design first', 'A post-v1 feature design written first.'),
    (0, 'NON-GOALS', 11, 'a list of what is deliberately not done', 'A design including a list of what is deliberately not done.'),
    (0, 'NEGATIVE-TESTS', 12, 'programs that must be rejected', 'A post-v1 feature including Safe-specific negative tests.'),
    (0, 'MEASURABLE-CRITERIA', 13, 'Measurable Fast/Safe/Simple criteria', 'A post-v1 feature having measurable Fast/Safe/Simple criteria.'),
    (0, 'BOOTSTRAP-GATE', 14, 'still produces an identical binary', 'A post-v1 feature passing bootstrap with an identical binary result.'),
    (1, 'V11', 23, 'v1.1', 'The v1.1 order for the standard library/tooling is a self-hosting-prerequisite and Simple-testing proposal.'),
    (1, 'V12', 24, 'v1.2', 'Placing bootstrap at v1.2 is a proposal; starting after v1 stays the staging decision, not an already-ratified version target.'),
    (1, 'V13', 25, 'v1.3', 'Placing rewrite at v1.3 and an expander written in C@ are proposals; the ratified v1.x staging stays G2-PRD-15-REWRITE.'),
    (1, 'V14', 26, 'v1.4', 'The threading order at v1.4 as a safe-concurrency foundation is a proposal.'),
    (1, 'V15', 27, 'v1.5', 'The channel order at v1.5 after threading is a proposal.'),
    (1, 'V16', 28, 'v1.6', 'The embedded-profile order at v1.6 is a proposal.'),
    (1, 'V17', 29, 'v1.7', 'The async-decision order at v1.7 is a proposal and only done if proven necessary.'),
    (1, 'V20', 30, 'v2.0', 'Placing formal strengthening, ref mut[s], SIMD, and extra backends at v2.0 is a proposal.'),
    (2, 'LIBRARY-FILE-IO', 36, 'file I/O', 'The v1.1 library scope includes file I/O; v1 workload sufficiency is owned by G2-PLAN-M10-SELFHOST-FILE-IO.'),
    (2, 'LIBRARY-STRING-BUILDER', 36, 'string builder', 'The v1.1 library scope includes a string builder; the basic API and v1 sufficiency stay with the PRD/PLAN owners.'),
    (2, 'LIBRARY-VEC', 36, '`vec`', 'The v1.1 library scope includes vec; the literal and v1 sufficiency stay with the PRD/PLAN owners.'),
    (2, 'LIBRARY-MAP', 36, '`map`', 'The v1.1 library scope includes map; the literal and v1 sufficiency stay with the PRD/PLAN owners.'),
    (2, 'LIBRARY-SET', 36, '`set`', 'The v1.1 library scope includes set; this is not a duplicate of the set-literal decision.'),
    (2, 'LIBRARY-TIME', 36, 'time', 'The v1.1 library scope includes time.'),
    (2, 'LIBRARY-PROCESS-ARGS', 36, 'process arguments', 'The v1.1 library scope includes process arguments.'),
    (2, 'LIBRARY-MAYBE-RESULT-HELPERS', 36, '`Maybe`/`Result` helpers', "The v1.1 library scope includes Maybe/Result helpers, not the type's naming or basic variants."),
    (2, 'FMT', 37, 'one style, no options', 'claw fmt uses one style with no options.'),
    (2, 'DOC', 37, 'from `///` on `share` items', 'claw doc generates documentation from /// on share items; basic visibility stays G2-PRD-17-SHARE.'),
    (2, 'TEST', 37, 'from `@test`', "claw test uses @test; the builtin annotation's existence is owned by G2-PRD-15-ANNOTATION-TEST."),
    (2, 'LANGUAGE-SERVER-INLAY', 37, 'parameter-name inlay hints', 'The language server gives parameter-name inlay hints as the no-named-arguments mitigation.'),
    (2, 'SELFHOST-ADEQUACY', 38, 'using only this library', "The C@ compiler can be written using only the library proposed in this section; different from the v1 gate's four-component sufficiency."),
    (3, 'STAGE0', 48, 'the current C++ compiler', 'stage0 is the initial binary built by the current C++ compiler.'),
    (3, 'STAGE1', 49, 'stage0 compiles the C@ source', 'stage0 compiles the C@ source to produce the first C@ compiler, stage1.'),
    (3, 'STAGE2', 50, 'stage1 compiles the same source', 'stage1 compiles the same source to produce the second C@ compiler, stage2.'),
    (3, 'STAGE3', 51, 'stage2 compiles the same source', 'stage2 compiles the same source to produce stage3.'),
    (3, 'BYTE-IDENTICAL', 51, 'byte-identical', "stage3 must be byte-identical to stage2, the L53 fixed point showing the compiler's consistency with itself, not proof of bug-freedom or universal safety."),
    (3, 'SAME-SUITE', 59, 'stage0, stage1, and stage2; results must match', 'The same suite run on stage0, stage1, and stage2 with the same result.'),
    (3, 'LANGUAGE-FINDINGS', 60, 'not a sudden patch', 'A feature shortcoming during self-hosting recorded as a deferred finding or for the next edition, not a sudden patch.'),
    (3, 'CPP-RETENTION', 61, 'across several releases', 'The C++ compiler kept until stage3 is identical for several releases.'),
    (5, 'RACE-FREE-GOAL', 101, 'with no extra runtime cost', 'The threading goal is data-race freedom by the type system with no extra runtime cost; a design target, not proof achieved.'),
    (5, 'STRUCTURAL-DERIVATION', 105, 'derived automatically from type structure', 'The thread contracts derived automatically from the type structure; the Send/Sync names stay with the PRD:20 owners.'),
    (5, 'SEND-TRANSFER', 109, '**moved**', 'Send means a value may be moved to another thread; the naming decision stays G2-PRD-20-SEND.'),
    (5, 'SYNC-SHARING', 110, '**used concurrently**', 'Sync means a ref to a value may be shared from several threads; the naming decision stays G2-PRD-20-SYNC.'),
    (5, 'SPAWN-SEND', 130, '`Send`-typed arguments', 'spawn only accepts Send-typed arguments.'),
    (5, 'SCOPED-BORROW', 130, 'a `scope` that will wait', 'A borrow at spawn bound to a scope waiting for the thread to finish.'),
    (5, 'MUTABLE-EXCLUSION', 131, 'Two threads must not hold', 'Two threads may not hold a ref mut to the same data; a cross-spawn extension of G2-PRD-9-MUTABLE-OVERLAP.'),
    (5, 'DATAFLOW-SPAWN', 131, 'dataflow borrow checker (v0.7) is extended', 'The dataflow borrow checker extended across spawn; the basic liveness rule stays G2-PRD-9-DATAFLOW.'),
    (5, 'STATIC-SYNC', 132, 'without a `Sync` type = error', 'A mutable static without a Sync type rejected.'),
    (5, 'CHILD-DEFECT', 133, 'stops the whole program', 'A defect in a child thread stopping the whole program; the join-returns-Result alternative only a later consideration.'),
    (5, 'THREAD-RUNTIME', 135, 'pthread or equivalent', 'Threads executed through a pthread or equivalent runtime.'),
    (5, 'ATOMIC-LLVM', 135, '`atomicrmw`, `cmpxchg`, and `fence`', 'Atomics using LLVM atomicrmw, cmpxchg, and fence.'),
    (5, 'SEQ-CST-DEFAULT', 135, 'default memory ordering is **seq_cst**', 'The default memory order is seq_cst.'),
    (5, 'EXPLICIT-ORDERING', 145, 'weaker ordering only explicit and documented', 'A weaker ordering only explicit and documented; L135 names acquire/release for speed needs.'),
    (5, 'SPAWN-CLOSURE', 137, '`spawn` accepts a closure', "spawn accepting a closure; the closure's existence and basic form stay with the PRD/PLAN owners, not a new proposal."),
    (5, 'OWNED-CAPTURE-MOVE', 137, 'capturing an owned value must be `move`', 'A spawn closure capturing owned values required to move; the basic move meaning stays G2-PRD-20-CLOSURE-MOVE.'),
    (5, 'CAPTURE-SEND', 137, 'all its captures are `Send`', 'A closure only Send if all its captures are Send.'),
    (5, 'NEGATIVE-MUTABLE', 143, 'two `ref mut`', 'The threading negative suite including two cross-thread ref mut to the same data.'),
    (5, 'NEGATIVE-NON-SYNC', 143, 'a non-`Sync` `ref` across threads', 'The threading negative suite including a non-Sync ref across threads.'),
    (5, 'NEGATIVE-STATIC', 143, 'a bare `static mut`', 'The threading negative suite including a bare static mut.'),
    (5, 'TSAN', 143, 'ThreadSanitizer on the runtime', 'The threading runtime tested using ThreadSanitizer.'),
    (5, 'SCHEDULE-EXPLORATION', 144, 'schedule exploration', 'The core primitives tested with thread schedule exploration.'),
    (6, 'CHANNEL-SEND', 159, '`T: Send`', 'channel[T] bounded to T: Send.'),
    (6, 'MOVE-AFTER-SEND', 160, 'cannot be used again by the sender', 'A sent value may not be used again by the sender; a channel context, not a new general move rule.'),
    (6, 'RECEIVER-END', 156, 'stops when every sender is done', 'The channel example ending the receiver scan when every sender is done.'),
    (6, 'DEADLOCK-LIMIT', 161, 'deadlock cannot be prevented by types', 'The channel type system not claimed to prevent deadlock.'),
    (6, 'CAPACITY', 161, 'bounded channels', 'The channel mitigation providing capacity.'),
    (6, 'TRY-SEND', 161, '`try_send`', 'The channel mitigation providing try_send without setting a new signature or result.'),
    (6, 'TRY-RECV', 161, '`try_recv`', 'The channel mitigation providing try_recv without setting a new signature or result.'),
    (6, 'SAFE-PATTERNS-DOC', 161, 'safe-pattern documentation', 'The deadlock mitigation including safe channel-pattern documentation.'),
    (7, 'CORE', 169, '`core` (no allocation, no OS)', 'core using neither allocation nor an OS; an embedded program using only core.'),
    (7, 'STD', 169, '`std` (needs an OS and heap)', 'std the layer needing an OS and heap.'),
    (7, 'LLVM-TRIPLE', 170, 'LLVM triple', 'An embedded target set through an LLVM triple, with Cortex-M/RISC-V as examples, not an accepted-target guarantee.'),
    (7, 'BARE-PROFILE', 171, '`claw build --profile bare`', 'claw build --profile bare using no thread runtime.'),
    (7, 'RAW-REGISTERS', 171, 'register access through `raw`', 'Register access in the bare profile using raw.'),
    (7, 'INTERRUPT-HANDLER', 171, 'interrupt handlers as special functions', 'An interrupt handler in the bare profile as a special function, with no new signature inferred.'),
    (7, 'ARENA-OFFICIAL-STAGE', 172, 'Arena officially first here', 'Arena officially targeted first at the embedded profile; experimental and the v1-gate exception stay PLAN owners.'),
    (7, 'ARENA-FIXED-POOL', 172, 'fixed memory pool over a user-provided buffer (no heap)', 'Arena a fixed heap-less pool over a user-supplied buffer.'),
    (7, 'ARENA-READ-ONLY', 172, 'data is filled once then only read (`ref[a]`)', 'Arena data filled once then read through ref[a].'),
    (7, 'ARENA-PLAIN-TYPES', 172, 'plain types only', 'Arena storing plain types only.'),
    (7, 'ARENA-ALLOC-REF', 172, '`alloc` uses `ref Arena`', 'Arena alloc using ref Arena.'),
    (7, 'ARENA-RESET-BORROW', 172, '`reset()` is rejected while references are active', 'Arena reset rejected while a reference is still active.'),
    (7, 'ARENA-FULL-MAYBE', 172, 'A full pool returns `Maybe`, not a crash.', 'A full Arena returning Maybe, not a crash.'),
    (7, 'ARENA-WRITABLE-DEFERRED', 172, 'A writable Arena waits for `ref mut[s]` (v2.0)', 'A writable Arena waiting for ref mut[s] at the v2.0 proposal; the v1 ref mut[s] ban stays G2-PRD-9-REFMUT.'),
    (7, 'STD-WRAPS-CORE', 173, '`std` only wraps `core`', 'std only wrapping core as one source of truth for the basic types.'),
    (7, 'CORE-EMULATOR-TESTS', 173, '`core` tests run in an emulator', 'core tests run in an emulator.'),
    (8, 'A-THREAD-CHANNEL-POLLING', 183, 'Threads + channels + polling I/O', 'Option A is threads, channels, and I/O polling: simple with no new feature but less efficient for tens of thousands of connections; not yet a decision.'),
    (8, 'B-ASYNC-AWAIT', 184, '`async/await` (state machines)', 'Option B is async/await state machines: efficient for I/O with function colouring and a more complicated compiler; not yet a decision.'),
    (8, 'C-GREEN-THREADS', 185, 'Lightweight tasks (*green threads*)', 'Option C is runtime green threads with no colouring, a heavier runtime, and a stack per task; not yet a decision.'),
    (8, 'RECOMMEND-A', 187, '**Recommendation:** start from A.', 'Starting from A only a recommendation, not a concurrency-option ratification.'),
    (8, 'BENCHMARK-GATE', 187, 'server benchmarks show a thread per connection is not enough', 'B or C only considered if a server benchmark shows a thread per connection is not enough.'),
    (8, 'NO-DECISION-WITHOUT-DATA', 187, 'This decision is deferred until there is data.', 'The async decision deferred until there is data; no async implementation credited.'),
    (9, 'BORROW-FORMAL-MODEL', 195, 'A small formally checked model', 'The borrow checker having a small formally checked model.'),
    (9, 'BORROW-DIFFERENTIAL', 195, 'differential testing against a reference', 'The borrow checker differential-tested against a reference.'),
    (9, 'BORROW-RANDOM-SAFETY', 195, 'No unsafe program passes on a random test corpus', 'The verification gate is no unsafe program passing on a random test corpus; not a universal proof claim.'),
    (9, 'REFMUT-SCOPED', 196, 'Scoped mutable borrows', 'A scoped mutable ref mut[s] a post-v1 proposal; the v1 ban stays G2-PRD-9-REFMUT.'),
    (9, 'REFMUT-EXCLUSIVITY', 196, 'Exclusivity proof', 'The ref mut[s] proposal needing an exclusivity proof.'),
    (9, 'REFMUT-NEGATIVES', 196, 'complete negative tests', 'The ref mut[s] proposal needing complete negative tests.'),
    (9, 'SIMD-LLVM', 197, 'mapping to LLVM vectors', 'A SIMD type like Vec4[Float32] mapped to an LLVM vector.'),
    (9, 'SIMD-BENCHMARK', 197, 'Numeric benchmarks', 'SIMD having a numeric benchmark gate.'),
    (9, 'BACKEND-TARGETS', 198, 'WASM, other backends through LLVM', 'Extra backends including WASM and other backends through LLVM.'),
    (9, 'BACKEND-SUITE-PARITY', 198, 'The same test suite on every target', 'Extra backends required to run the same test suite on every target.'),
    (9, 'GPU-EXPLORATION', 199, 'Exploration only', 'GPU/accelerator exploration only.'),
    (9, 'GPU-NEED-GATE', 199, 'a real need from an AI project', 'GPU/accelerator exploration only if there is a real need from an AI project.'),
    (10, 'CONVERT-DESIGN', 207, 'written design', 'The Convert contract deferred at v1.x and needing a written design; no silent conversion stays the PRD:5 reference.'),
    (10, 'CONVERT-NEGATIVES', 207, 'negative tests', 'The deferred Convert contract needing negative tests.'),
    (10, 'DEFAULT-TYPE-LIST', 208, 'type list', 'The deferred Default contract needing a type list; the name and basic API stay PRD:20/10 owners.'),
    (10, 'DEFAULT-GENERIC', 208, 'generic behavior', 'The deferred Default contract needing its generic behaviour determined.'),
    (10, 'OPEN-SHAPE-GATE', 209, 'lint + inlay hints prove insufficient', 'open shape still absent; a v1.x proposal only if lint and inlay hints are proven insufficient, completing the PRD:1 mitigation context.'),
    (10, 'FUNCTION-CONST-GENERIC', 210, 'a real need from the library', 'A function const generic fn f[N] deferred to v1.x; Span[T] used meanwhile, and a real library need required.'),
    (10, 'USER-ANNOTATION-GATE', 212, 'macro engine complete', 'A user annotation waiting for the macro engine to finish at the v1.3 proposal; builtin v1 annotations stay PRD:15 owners.'),
    (10, 'QUEUE-CONSISTENCY', 214, 'consistency with `vec`/`set`/`map`', "A deferred v1.x Queue literal having a vec/set/map consistency requirement; the Queue.new status stays G2-PRD-2-QUEUE. Note 24 Dec 2026: today's construction `Queue[T].default()` + `push` and `Queue.new()` is not a Cat form (ratified design decision, G2-PRD-2-QUEUE); the literal form itself stays an unratified proposal."),
    (10, 'NARROW-CONVERSION-TABLE-TESTS', 215, 'conversion table tests', 'The already-ratified narrowing decision having a conversion-table test requirement; semantics stay with the G2-PRD-20-NARROW-* owners.'),
    (10, 'ARENA-COMPILER-AST', 217, 'compile-time data', 'An Arena for the compiler AST meanwhile using Anchor or vec + index; a v1.2 proposal decision based on compile-time data.'),
]

PREFIX = 'G2-ROADMAP-'

def atom_id(spec):
    return f'{PREFIX}{spec[0]}-{spec[1]}'


def validate_roadmap_inventory(root: Path, rows):
    errors = []
    row_map = {cells[0]: cells for _, cells in rows if len(cells) == 9}
    lines = (root / 'docs/design/roadmap/ROADMAP-v1-plus.md').read_text(encoding='utf-8').splitlines()
    for spec in SPECS:
        section, _, line, phrase, description = spec
        ident = atom_id(spec)
        if line > len(lines) or phrase not in lines[line - 1]:
            errors.append(f'roadmap inventory: original source clause changed or missing for {ident}')
        cells = row_map.get(ident)
        if cells is None:
            errors.append(f'roadmap inventory: missing canonical owner {ident}')
            continue
        if cells[1] != f'ROADMAP:{section}' or cells[3] != '[diusulkan]':
            errors.append(f'roadmap inventory: {ident} must retain its ROADMAP section and proposal label')
        if description not in cells[4]:
            errors.append(f'roadmap inventory: {ident} bounded scope does not match inventory requirement')
    return errors
