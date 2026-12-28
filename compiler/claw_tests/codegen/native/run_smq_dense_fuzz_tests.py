#!/usr/bin/env python3
"""Seeded model fuzz for Set/Map dense holes + compaction (i48).

Generates one Cat program running three fixed LCG seeds of
mixed insert/remove/get/get_mut/contains over a 700-key space
(so holes, the holes > live compaction threshold, shrink,
reinsert-at-end, and duplicate replacement all recur), with a
scan-order checksum and len printed every 2000 operations.
The expected stdout comes from a naive Python model
(OrderedDict = insertion order, remove deletes the position,
reinsert appends at the end) running the identical LCG and
checksum arithmetic; the program is built and run in debug
and release and both outputs must match the model exactly.
"""
from __future__ import annotations

import argparse
import os
from collections import OrderedDict
from pathlib import Path
import subprocess
import sys
import tempfile

SEEDS = (1, 12345, 987654321)
OPS = 20000
KEYS = 700
MOD = 1000000007

SOURCE = """fn run_seed(seed: Int64) -> Int64 {
    var table = Map[Int32, Int32].default()
    var tags = Set[Int32].default()
    var state: Int64 = seed
    var total: Int64 = 0
    scan step over 0..OPS {
        state = (state * 1103515245 + 12345) % 2147483648
        val key = ((state / 65536) % KEYS) as Int32
        val op = (state / 128) % 100
        if op < 45 {
            val value = ((state / 1024) % 100000) as Int32
            pick table.insert(key, value) {
                Some(old) { total = (total * 31 + (old as Int64) + 7) % MOD }
                None { total = (total * 31 + 11) % MOD }
            }
            if tags.insert(key) {
                total = (total * 31 + 13) % MOD
            } else {
                total = (total * 31 + 17) % MOD
            }
        } else {
            if op < 75 {
                pick table.remove(ref key) {
                    Some(value) { total = (total * 31 + (value as Int64) + 19) % MOD }
                    None { total = (total * 31 + 23) % MOD }
                }
                if tags.remove(ref key) {
                    total = (total * 31 + 29) % MOD
                } else {
                    total = (total * 31 + 37) % MOD
                }
            } else {
                if op < 90 {
                    pick table.get(ref key) {
                        Some(value) { total = (total * 31 + (value as Int64) + 41) % MOD }
                        None { total = (total * 31 + 43) % MOD }
                    }
                    if tags.contains(ref key) {
                        total = (total * 31 + 47) % MOD
                    } else {
                        total = (total * 31 + 53) % MOD
                    }
                } else {
                    pick table.get_mut(ref key) {
                        Some(value) {
                            value = value + 1
                            total = (total * 31 + (value as Int64) + 59) % MOD
                        }
                        None { total = (total * 31 + 61) % MOD }
                    }
                }
            }
        }
        if step % 2000 == 1999 {
            var order: Int64 = 0
            var position: Int64 = 1
            scan entry over table {
                order = (order + position * ((entry.0 as Int64) + 1)
                    + (entry.1 as Int64)) % MOD
                position = position + 1
            }
            var tag_order: Int64 = 0
            position = 1
            scan tag over tags {
                tag_order = (tag_order + position * ((tag as Int64) + 1)) % MOD
                position = position + 1
            }
            println(total)
            println(table.len())
            println(order)
            println(tags.len())
            println(tag_order)
        }
    }
    return total
}

fn main() -> Int32 {
    println(run_seed(SEED1))
    println(run_seed(SEED2))
    println(run_seed(SEED3))
    return 0
}
"""


def model(seed: int) -> list[str]:
    table: OrderedDict[int, int] = OrderedDict()
    tags: OrderedDict[int, None] = OrderedDict()
    state = seed
    total = 0
    lines: list[str] = []
    for step in range(OPS):
        state = (state * 1103515245 + 12345) % 2147483648
        key = (state // 65536) % KEYS
        op = (state // 128) % 100
        if op < 45:
            value = (state // 1024) % 100000
            if key in table:
                total = (total * 31 + table[key] + 7) % MOD
                table[key] = value  # position kept
            else:
                total = (total * 31 + 11) % MOD
                table[key] = value
            if key in tags:
                total = (total * 31 + 17) % MOD
            else:
                tags[key] = None
                total = (total * 31 + 13) % MOD
        elif op < 75:
            if key in table:
                total = (total * 31 + table.pop(key) + 19) % MOD
            else:
                total = (total * 31 + 23) % MOD
            if key in tags:
                del tags[key]
                total = (total * 31 + 29) % MOD
            else:
                total = (total * 31 + 37) % MOD
        elif op < 90:
            if key in table:
                total = (total * 31 + table[key] + 41) % MOD
            else:
                total = (total * 31 + 43) % MOD
            total = (total * 31 + (47 if key in tags else 53)) % MOD
        else:
            if key in table:
                table[key] += 1
                total = (total * 31 + table[key] + 59) % MOD
            else:
                total = (total * 31 + 61) % MOD
        if step % 2000 == 1999:
            order = 0
            for position, (k, v) in enumerate(table.items(), start=1):
                order = (order + position * (k + 1) + v) % MOD
            tag_order = 0
            for position, k in enumerate(tags, start=1):
                tag_order = (tag_order + position * (k + 1)) % MOD
            lines += [str(total), str(len(table)), str(order),
                      str(len(tags)), str(tag_order)]
    lines.append(str(total))
    return lines


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--artifacts", type=Path)
    args = parser.parse_args()
    claw = args.compiler.resolve()
    source = (SOURCE.replace("OPS", str(OPS)).replace("KEYS", str(KEYS))
              .replace("MOD", str(MOD))
              .replace("SEED1", str(SEEDS[0])).replace("SEED2", str(SEEDS[1]))
              .replace("SEED3", str(SEEDS[2])))
    expected = "\n".join(line for seed in SEEDS for line in model(seed)) + "\n"
    work = args.artifacts or Path(tempfile.mkdtemp(prefix="smq-dense-fuzz-"))
    work.mkdir(parents=True, exist_ok=True)
    program = work / "smq_dense_fuzz.cat"
    program.write_text(source)
    for mode in ([], ["--release"]):
        label = "release" if mode else "debug"
        exe = work / f"smq_dense_fuzz_{label}"
        build = subprocess.run(
            [str(claw), "build", *mode, str(program), str(exe)],
            text=True, capture_output=True, timeout=300)
        if build.returncode != 0:
            print(f"smq-dense-fuzz {label} build failed:\n"
                  f"{build.stdout}{build.stderr}", file=sys.stderr)
            return 1
        run = subprocess.run([str(exe)], text=True, capture_output=True,
                             timeout=120)
        if run.returncode != 0 or run.stdout != expected:
            print(f"smq-dense-fuzz {label} mismatch rc={run.returncode}\n"
                  f"expected:\n{expected}\ngot:\n{run.stdout}{run.stderr}",
                  file=sys.stderr)
            return 1
        print(f"[smq-dense-fuzz/{label}] exact vs naive model "
              f"({len(SEEDS)} seeds x {OPS} ops)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
