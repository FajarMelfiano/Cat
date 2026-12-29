# G3–G8 global migration examples

This companion document to the [PRD](prd/PRD.md) shows syntax replacements, not compiler acceptance or a replacement for whole historical chapters. The obligation source remains [PRD-CHANGES sections 2–3](prd/PRD-CHANGES-v0.1-to-v1.0.md#3-changes-per-prd-section). The `docs/design/archive/` archive is not changed and is not used as an active example. `cat proposal` fences are checked by the lexical validator but are not compiled by the doc tests.

## Config — shape/choice and identity

> **Partly superseded (2026-12-19):** the `r1 is r2` example below uses the old `ref` identity meaning. PRD section 22 point 9 establishes that `is` only tests a `choice` variant; this example is preserved as a migration archive and is not rewritten — the reference in force is [PRD sections 21–22](prd/PRD.md#21-final-arena-arenat-and-idt).

[PRD section 1](prd/PRD.md#1-shape-construction-and-named-arguments) already shows `Config.new` returning a `Result` and the `Config { ... }` literal in the defining module. The replacement for the historical section 22 identity example below uses the same constructor, rather than treating a `Result` result directly as a `Config`. The `Equal` contract and the identity error matrix remain outside this syntax proof.

```cat proposal
val a = try Config.new("localhost", 8080) else err { return Fail(err) }
val b = try Config.new("localhost", 8080) else err { return Fail(err) }
val r1 = ref a
val r2 = ref a
val r3 = ref b
val same = r1 is r2
val different = r1 is r3
```

## Buffer and Circle — defining module

The replacement for the historical section 14 constructor expression preserves fields and positional arguments. The local literal below is deliberately not replaced with a recursive `new` call. The historical collection constructor is replaced with the `vec[]` literal typed from the `data` field. This snippet does not claim that every Buffer and Circle method/contract has been migrated or compiler-tested.

```cat proposal
shape Buffer {
    data: Vec[UInt8]
}
implements Buffer {
    share fn new() -> Buffer {
        return Buffer { data: vec[] }
    }
}
val buffer = Buffer.new()

shape Circle {
    x: Float32
    y: Float32
    radius: Float32
}
implements Circle {
    share fn new(x: Float32, y: Float32, r: Float32) -> Circle {
        return Circle { x: x, y: y, radius: r }
    }
}
val circle = Circle.new(0.0, 0.0, 1.0)
```

## Vector2 — call from the operator example

The replacement for the historical section 15 expression below assumes `Vector2.new(x, y)` is available from the type's module. The type definition, the `Add`/`Equal`/`Mul` implementations, and operator diagnostics are not proven by this snippet. In the `add` implementation, the old named-field result is replaced with `Vector2.new(self.x + other.x, self.y + other.y)`; it adds no operator rule.

```cat proposal
implements Vector2 with Add[Vector2] {
    fn add(self: ref, other: ref Vector2) -> Vector2 {
        return Vector2.new(self.x + other.x, self.y + other.y)
    }
}
val v1 = Vector2.new(1.0, 2.0)
val v2 = Vector2.new(3.0, 4.0)
val v3 = v1 + v2
```

## Node and Cache — syntax migration, not Arena acceptance

> **Superseded (2026-12-19 to 2026-12-21):** the statement "Arena remains experimental" and the ref-returning `arena.alloc(...)` form below have been replaced by the final `Arena[T]`/`Id[T]` contract (PRD section 21) and the `Pool[T, N]` revision (PRD section 22 point 14), both accepted and implemented on the default backend. The example is preserved as-is as a migration archive, not the surface in force — reference [PRD sections 21–22](prd/PRD.md#21-final-arena-arenat-and-idt).

The replacement for the historical section 11 calls below only demonstrates positional arguments. `Node.new` and `Cache.new` are assumed to be provided by the defining module. `Maybe[ref Node]` uses `Some`/`None`; borrowed storage, lifetimes, and recursion are not compiler-support claims. Arena remains experimental, outside the v1 gate; doubly-linked/graph migration to `vec` + indices and the safety audit remain separate residuals. `Cache` uses an owned `String` per PRD section 12, not the historical claim that `Str` is owned.

```cat proposal
val n1 = arena.alloc(Node.new(1, None))
val n2 = arena.alloc(Node.new(2, Some(ref n1)))
val n3 = arena.alloc(Node.new(3, Some(ref n2)))
val cache = Cache.new(Anchor.new("hello".to_string()))
```

## Evidence boundaries

The examples here repair gaps in the migration artifacts; they do not prove that every negative/positive archive context has been replaced. Literal locality validation, constructor resolution, contracts, ownership, and whole chapters require further evidence. The [ledger](FEATURE-STATUS.md) preserves the remainder per artifact; there is no compiler-label promotion or G2 closure.
