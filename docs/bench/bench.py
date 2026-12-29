#!/usr/bin/env python3
"""Compile+runtime benchmark harness for Claw (C@).

Usage: CLAW=/path/to/claw python3 docs/bench/bench.py [--reps N] [--out results.json]
Generates workloads in docs/bench/workloads/, times check/hir/mir/lir/llvm/build/
build --release (cold = first run, warm = median of reps), then runtime of
release binaries. Phase split is approximated by differencing subcommands:
check ~= parse+sema+ownership, llvm-check ~= MIR/LIR+LLVM IR,
build-llvm ~= opt+object+LLD link. No safety/semantics are weakened.
"""
import json, os, statistics, subprocess, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))
WL = os.path.join(ROOT, "workloads")
CLAW = os.environ.get("CLAW", "claw")
REPS = int(sys.argv[sys.argv.index("--reps") + 1]) if "--reps" in sys.argv else 5


def gen():
    os.makedirs(WL, exist_ok=True)
    w = {}
    w["hello"] = "fn main() -> Int32 {\n    println(42)\n    return 0\n}\n"
    # representative: 200 generic+shape functions chained
    s = ["shape P { x: Int32, y: Int32 }",
         "fn ident[T](a: T) -> T { return a }"]
    for i in range(200):
        prev = f"f{i-1}(v)" if i else "v"
        s.append(f"fn f{i}(v: Int32) -> Int32 {{ val p = P {{ x: {prev}, y: {i} }} "
                 f"return ident(p.x) + p.y }}")
    s.append("fn main() -> Int32 {\n    println(f199(1))\n    return 0\n}")
    w["repr200"] = "\n".join(s) + "\n"
    # depth/adversarial: nested scan+span carrier (ownership stress)
    for d in (50, 100, 200):
        lines = ["fn main() -> Int32 {",
                 "    var data: Array[Int32, 3] = [1, 2, 3]",
                 "    var total = 0"]
        for i in range(d):
            ind = "    " * (1 + min(i, 3))
            lines.append(f"{ind}scan x{i} over data {{")
            lines.append(f"{ind}    val s{i} = data.span()")
            lines.append(f"{ind}    total += x{i} + (s{i}.len() as Int32)")
        lines += ["    }"] * d
        lines.append("    println(total)")
        lines.append("    return 0")
        lines.append("}")
        w[f"depth{d}"] = "\n".join(lines) + "\n"
    # runtime workloads (release)
    w["rt_vec"] = """fn main() -> Int32 {
    var v: Vec[Int32] = vec[]
    scan i over 0..10000000 { v.push(i) }
    var total: Int64 = 0
    scan x over v { total = total + (x as Int64) }
    println(total)
    return 0
}
"""
    for n in (10000, 30000, 100000):
        w[f"rt_map{n}"] = f"""fn main() -> Int32 {{
    var m: Map[Int32, Int32] = map{{}}
    scan i over 0..{n} {{ val _ = m.insert(i, i * 2) }}
    var total: Int64 = 0
    scan i over 0..{n} {{
        pick m.get(ref i) {{
            Some(x) {{ total = total + (x as Int64) }}
            None {{ total = total + 1 }}
        }}
    }}
    println(total)
    return 0
}}
"""
    # Map removal patterns (i47, dense berlubang i48): back =
    # remove last slot repeatedly, front = remove first
    # repeatedly, mid = remove median outward, even = remove
    # half the keys ascending then scan the rest, first =
    # scan+stop take-first then remove repeatedly (first_live),
    # mixed = churn rounds (remove front half, reinsert,
    # remove evens, reinsert, scan).
    for name, n, body in [
        ("rt_map_rm_back100000", 100000,
         "scan j over 0..100000 { val i = 99999 - j\n"
         "        pick m.remove(ref i) { Some(x) { total = total + (x as Int64) } None { total = total + 1 } } }"),
        ("rt_map_rm_front30000", 30000,
         "scan i over 0..30000 { pick m.remove(ref i) { Some(x) { total = total + (x as Int64) } None { total = total + 1 } } }"),
        ("rt_map_rm_front100000", 100000,
         "scan i over 0..100000 { pick m.remove(ref i) { Some(x) { total = total + (x as Int64) } None { total = total + 1 } } }"),
        ("rt_map_rm_mid100000", 100000,
         "val mid = 50000\n    scan j over 0..100000 { var i = mid\n"
         "        if j == 0 { i = mid } else { if j % 2 == 1 { i = mid + (j + 1) / 2 } else { i = mid - j / 2 } }\n"
         "        pick m.remove(ref i) { Some(x) { total = total + (x as Int64) } None { total = total + 1 } } }"),
        ("rt_map_rm_first100000", 100000,
         "scan _ over 0..100000 {\n        var first_key = 0 - 1\n"
         "        scan entry over m { first_key = entry.0\n            stop }\n"
         "        pick m.remove(ref first_key) { Some(x) { total = total + (x as Int64) } None { total = total + 1 } } }"),
        ("rt_map_rm_mixed100000", 100000,
         "scan _ over 0..4 {\n"
         "        scan i over 0..50000 { pick m.remove(ref i) { Some(x) { total = total + (x as Int64) } None { total = total + 1 } } }\n"
         "        scan i over 0..50000 { val _ = m.insert(i, i) }\n"
         "        scan j over 0..50000 { val i = j * 2\n"
         "            pick m.remove(ref i) { Some(x) { total = total + (x as Int64) } None { total = total + 1 } } }\n"
         "        scan j over 0..50000 { val i = j * 2\n"
         "            val _ = m.insert(i, i) }\n"
         "        scan entry over m { total = total + (entry.0 as Int64) }\n"
         "    }"),
        ("rt_map_rm_even100000", 100000,
         "scan j over 0..50000 { val i = j * 2\n"
         "        pick m.remove(ref i) { Some(x) { total = total + (x as Int64) } None { total = total + 1 } } }\n"
         "    scan entry over m { total = total + (entry.0 as Int64) }"),
    ]:
        w[name] = ("fn main() -> Int32 {\n"
                   "    var m: Map[Int32, Int32] = map{}\n"
                   f"    scan i over 0..{n} {{ val _ = m.insert(i, i * 2) }}\n"
                   "    var total: Int64 = 0\n    " + body + "\n"
                   "    println(total)\n    println(m.len())\n"
                   "    return 0\n}\n")
    # Queue FIFO patterns (i50 head offset): drain = push n
    # then pop n (the old pop memmoved the rest down, so
    # this was quadratic); churn = pop/push at fixed length
    # n (steady state across the compaction threshold).
    for n in (25000, 50000, 100000, 200000):
        w[f"rt_queue_drain{n}"] = f"""fn main() -> Int32 {{
    var q: Queue[Int32] = Queue[Int32].default()
    scan i over 0..{n} {{ q.push(i) }}
    var total: Int64 = 0
    scan _ over 0..{n} {{
        pick q.pop() {{ Some(x) {{ total = total + (x as Int64) }} None {{ total = total + 1 }} }}
    }}
    println(total)
    println(q.len())
    return 0
}}
"""
        w[f"rt_queue_churn{n}"] = f"""fn main() -> Int32 {{
    var q: Queue[Int32] = Queue[Int32].default()
    scan i over 0..{n} {{ q.push(i) }}
    var total: Int64 = 0
    scan i over 0..{n} {{
        pick q.pop() {{ Some(x) {{ total = total + (x as Int64) }} None {{ total = total + 1 }} }}
        q.push(i + {n})
    }}
    scan entry over q {{ total = total + (entry as Int64) }}
    println(total)
    println(q.len())
    return 0
}}
"""
        w[f"rt_set{n}"] = f"""fn main() -> Int32 {{
    var s: Set[Int32] = set()
    scan i over 0..{n} {{ val _ = s.insert(i) }}
    var total: Int64 = 0
    scan i over 0..{n} {{ if s.contains(ref i) {{ total = total + 1 }} }}
    scan i over 0..{n} {{ if s.remove(ref i) {{ total = total + 1 }} }}
    println(total)
    println(s.len())
    return 0
}}
"""
    w["rt_closure"] = """fn main() -> Int32 {
    val base = 3
    val f = |n: Int32| n * base + 1
    var total: Int64 = 0
    scan i over 0..100000000 { total = (total + (f(i) as Int64)) % 1000000007 }
    println(total)
    return 0
}
"""
    w["rt_generic"] = """fn ident[T](x: T) -> T { return x }
fn main() -> Int32 {
    var total: Int64 = 0
    scan i over 0..100000000 { total = (total + ident(i as Int64) * 2) % 1000000007 }
    println(total)
    return 0
}
"""
    w["rt_foreign"] = """foreign c {
    fn abs(value: Int32) -> Int32
}
fn magnitude(v: Int32) -> Int32 { raw { return abs(v) } }
fn main() -> Int32 {
    var total: Int64 = 0
    scan i over 0..100000000 { total = (total + (magnitude(0 - i) as Int64)) % 1000000007 }
    println(total)
    return 0
}
"""
    w["rt_string"] = """fn main() -> Int32 {
    var total: USize = 0
    scan i over 0..1000000 {
        val s = f"value-{i}-abcdefghijklmnopqrstuvwxyz"
        total = total + s.len()
    }
    println(total)
    return 0
}
"""
    for name, src in w.items():
        with open(os.path.join(WL, name + ".cat"), "w") as fh:
            fh.write(src)
    return sorted(w)


def timed(cmd):
    t0 = time.perf_counter()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=180)
    except subprocess.TimeoutExpired:
        class R: returncode = -9; stdout = ""; stderr = "TIMEOUT>180s"
        r = R()
    return time.perf_counter() - t0, r


def bench_cmd(cmd, reps=REPS):
    cold, r = timed(cmd)
    if r.returncode != 0:
        return {"error": (r.stdout + r.stderr)[-500:], "cold_s": cold}
    warm = [timed(cmd)[0] for _ in range(reps)]
    return {"cold_s": round(cold, 4), "warm_median_s": round(statistics.median(warm), 4),
            "warm_min_s": round(min(warm), 4)}


def main():
    names = gen()
    out = {"claw": CLAW, "reps": REPS, "compile": {}, "runtime": {}}
    compile_names = [n for n in names if not n.startswith("rt_")]
    for n in compile_names:
        src = os.path.join(WL, n + ".cat")
        exe = os.path.join(WL, n + ".bin")
        entry = {"loc": sum(1 for _ in open(src))}
        for label, cmd in [
            ("check", [CLAW, "check", src]),
            ("hir", [CLAW, "hir", src]),
            ("mir", [CLAW, "mir", src]),
            ("llvm", [CLAW, "llvm", src]),
            ("build", [CLAW, "build", src, exe]),
            ("build_release", [CLAW, "build", "--release", src, exe]),
        ]:
            entry[label] = bench_cmd(cmd, reps=1 if n.startswith('depth') else REPS)
            print(n, label, entry[label], flush=True)
        if os.path.exists(exe):
            entry["exe_bytes"] = os.path.getsize(exe)
        out["compile"][n] = entry
    for n in [x for x in names if x.startswith("rt_")] + ["hello"]:
        src = os.path.join(WL, n + ".cat")
        exe = os.path.join(WL, n + ".bin")
        _, r = timed([CLAW, "build", "--release", src, exe])
        if r.returncode != 0:
            out["runtime"][n] = {"error": (r.stdout + r.stderr)[-500:]}
            continue
        reps = 20 if n == "hello" else 3
        times, stdout = [], ""
        for _ in range(reps):
            t, rr = timed([exe])
            times.append(t); stdout = rr.stdout.strip()
        out["runtime"][n] = {"median_s": round(statistics.median(times), 4),
                             "min_s": round(min(times), 4), "stdout": stdout,
                             "exe_bytes": os.path.getsize(exe)}
        print("runtime", n, out["runtime"][n], flush=True)
    dest = os.path.join(ROOT, "results.json")
    with open(dest, "w") as fh:
        json.dump(out, fh, indent=2)
    print("wrote", dest)


if __name__ == "__main__":
    main()
