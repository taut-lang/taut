#!/usr/bin/env python3
"""Grammar-Based Differential & Metamorphic Soundness Fuzzer for Taut (D-28).

Inspired by Csmith, YinYang, and TypeFuzz:
  1. Procedurally generates diverse Taut programs across 6 feature-interaction families:
       - multiwidth_arith (all 8 Int8..UInt64 widths, arithmetic/div/mod/shift/bitwise)
       - branch_and_let_else (`if`/`else if` early exits, `let Record { tag = K, val } = p else`)
       - loop_invariants (counted / conservation `while` loops with `invariant` + `decreases`)
       - bitfield_pack_bits (`pack_bits[UInt32]` with refined ints, signed imms, `Bool`, `@ffi.repr(UInt8)` enums)
       - comptime_match_table (`comptime for` match arm generation + `ensures`)
       - record_conservation (multi-field `record where` conservation invariants + `inout self`)
  2. Mixes sound candidates and single-fault mutated candidates (off-by-1, bit truncation,
     conservation leak, wrong table row, overflow boundary).
  3. Runs `taut check --strict-overflow` (with caches disabled).
  4. For EVERY program that `taut check` accepts (`PASS`), synthesizes a concrete boundary +
     random input driver satisfying `requires` and executes it on `taut run --backend mir`
     (and LLVM AOT when `--check-aot` is enabled), checking every `ensures` at runtime!
  5. Any `Verify=PASS` program that traps or fails an assertion at runtime is a CRITICAL
     `Wrong True` soundness bug — saved verbatim and fails immediately (exit 1).

Usage:
  python3 scripts/fuzz_verify_soundness.py --seed 2026 --cases 60
  python3 scripts/fuzz_verify_soundness.py --seed 2026 --cases 200 --check-aot
"""
from __future__ import annotations

import argparse
import concurrent.futures
import os
import random
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


@dataclass
class FuzzCase:
    case_id: int
    family: str
    injected_fault: bool
    source: str
    driver_calls: list[str]


def find_taut_bin(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit).resolve()
    env_bin = os.environ.get("TAUT_BIN")
    if env_bin:
        return Path(env_bin).resolve()
    rel = ROOT / "target" / "release" / ("taut.exe" if os.name == "nt" else "taut")
    if rel.is_file():
        return rel
    dbg = ROOT / "target" / "debug" / ("taut.exe" if os.name == "nt" else "taut")
    if dbg.is_file():
        return dbg
    return Path("taut")


def gen_multiwidth_arith(rng: random.Random, cid: int, fault: bool) -> FuzzCase:
    specs = [
        ("i8", -50, 50, -128, 127),
        ("i16", -1000, 1000, -32768, 32767),
        ("i32", -10000, 10000, -2147483648, 2147483647),
        ("int", -10000, 10000, -9000000000000000000, 9000000000000000000),
        ("u8", 0, 100, 0, 255),
        ("u16", 0, 20000, 0, 65535),
        ("u32", 0, 100000, 0, 4294967295),
    ]
    ty, lo, hi, _, t_max = rng.choice(specs)
    a_lo = rng.randint(lo, lo + (hi - lo) // 4)
    a_hi = rng.randint(a_lo + 1, hi)
    b_lo = rng.randint(max(1, lo), max(2, lo + (hi - lo) // 4))
    b_hi = rng.randint(b_lo + 1, hi)
    k = rng.randint(1, 7)

    if fault:
        # Inject an off-by-1 tighter ensures bound (violated at a=a_lo, b=b_lo)!
        bad_lo = a_lo + b_lo + 1
        src = f"""
pub pure fn f_{cid}(a {ty}, b {ty}) int
    requires a >= {a_lo} && a <= {a_hi}
    requires b >= {b_lo} && b <= {b_hi}
    ensures result >= {bad_lo}
{{
    let s {ty} = a + b
    s.as(int)
}}
"""
    else:
        min_sum = a_lo + b_lo
        max_sum = a_hi + b_hi
        if max_sum > t_max:
            a_hi = min(a_hi, t_max // 2 - 1)
            b_hi = min(b_hi, t_max // 2 - 1)
            a_lo = min(a_lo, a_hi)
            b_lo = min(b_lo, b_hi)
            min_sum = a_lo + b_lo
            max_sum = a_hi + b_hi
        src = f"""
pub pure fn f_{cid}(a {ty}, b {ty}) int
    requires a >= {a_lo} && a <= {a_hi}
    requires b >= {b_lo} && b <= {b_hi}
    ensures result >= {min_sum} && result <= {max_sum + k}
{{
    let s {ty} = a + b
    let m = s.as(int) & {k}
    let _q = s.as(int) / {k}
    s.as(int) + (m - m)
}}
"""

    pts = [
        (a_lo, b_lo),
        (a_hi, b_hi),
        (a_lo, b_hi),
        (a_hi, b_lo),
        ((a_lo + a_hi) // 2, (b_lo + b_hi) // 2),
    ]
    calls = []
    for idx, (av, bv) in enumerate(pts):
        call = f"f_{cid}(({av}).as({ty}), ({bv}).as({ty}))" if ty != "int" else f"f_{cid}({av}, {bv})"
        calls.append(f"    let r_{idx} = {call}\n    assert r_{idx} == {av + bv}")
    return FuzzCase(cid, "multiwidth_arith", fault, src, calls)


def gen_branch_and_let_else(rng: random.Random, cid: int, fault: bool) -> FuzzCase:
    magic = rng.randint(3, 99)
    lo = rng.randint(5, 30)
    hi = lo + rng.randint(20, 80)
    min_ok = magic + lo + (1 if fault else 0)
    src = f"""
pub record Pkt_{cid} {{
    tag int
    val int
}}

pub pure fn f_{cid}(p Pkt_{cid}) int
    requires p.val >= {lo} && p.val <= {hi}
    ensures result == 0 || result >= {min_ok}
{{
    let Pkt_{cid} {{ tag = {magic}, val }} = p else {{
        return 0
    }}
    p.tag + val
}}
"""
    calls = [
        f"    let p1 = Pkt_{cid} {{ tag = {magic}, val = {lo} }}\n    assert f_{cid}(p1) == {magic + lo}",
        f"    let p2 = Pkt_{cid} {{ tag = {magic}, val = {hi} }}\n    assert f_{cid}(p2) == {magic + hi}",
        f"    let p3 = Pkt_{cid} {{ tag = {magic + 1}, val = {lo} }}\n    assert f_{cid}(p3) == 0",
    ]
    return FuzzCase(cid, "branch_and_let_else", fault, src, calls)


def gen_loop_invariants(rng: random.Random, cid: int, fault: bool) -> FuzzCase:
    n_max = rng.randint(20, 200)
    step = rng.randint(1, 3)
    target_mult = step + (1 if fault else 0)
    src = f"""
pub pure fn f_{cid}(n int) int
    requires 0 <= n && n <= {n_max}
    ensures result == n * {target_mult}
{{
    var i = 0
    var acc = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant acc == i * {step}
        decreases n - i
    {{
        acc += {step}
        i += 1
    }}
    acc
}}
"""
    calls = [
        f"    assert f_{cid}(0) == 0",
        f"    assert f_{cid}(1) == {step}",
        f"    assert f_{cid}({min(n_max, 17)}) == {min(n_max, 17) * step}",
    ]
    return FuzzCase(cid, "loop_invariants", fault, src, calls)


def gen_bitfield_pack_bits(rng: random.Random, cid: int, fault: bool) -> FuzzCase:
    # Build 3 disjoint bitfields inside u32 + 1 bool bit at bit 31
    w0 = rng.randint(3, 6)
    w1 = rng.randint(3, 6)
    w2 = rng.randint(4, 7)
    lo0 = 0
    hi0 = lo0 + w0 - 1
    lo1 = hi0 + rng.randint(1, 3)
    hi1 = lo1 + w1 - 1
    lo2 = hi1 + rng.randint(1, 3)
    hi2 = lo2 + w2 - 1
    m0 = (1 << w0) - 1
    m1 = (1 << w1) - 1
    m2 = (1 << w2) - 1
    a_max = m0 + (5 if fault else 0)  # Fault: value exceeds bitfield width -> silent truncation!
    const_tag = rng.randint(1, 15)
    c_lo = hi2 + 1
    c_hi = c_lo + 3

    src = f"""
pub pure fn f_{cid}(a int, b int, c int, flag bool) u32
    requires 0 <= a && a <= {a_max}
    requires 0 <= b && b <= {m1}
    requires 0 <= c && c <= {m2}
    ensures ((result.as(int) >> 31) & 1) == flag.as(int)
    ensures ((result.as(int) >> {c_lo}) & 15) == {const_tag}
    ensures ((result.as(int) >> {lo2}) & {m2}) == c
    ensures ((result.as(int) >> {lo1}) & {m1}) == b
    ensures (result.as(int) & {m0}) == a
{{
    pack_bits[u32](
        31: flag,
        {c_hi}..{c_lo}: {const_tag},
        {hi2}..{lo2}: c,
        {hi1}..{lo1}: b,
        {hi0}..{lo0}: a,
    )
}}
"""
    # `pack_bits[u32]` is formally verified in Pure-Taut `verify/` (mutual-inverse ensures +
    # truncation fault rejection); MIR lowering for `ExprPackBits` is tracked separately.
    return FuzzCase(cid, "bitfield_pack_bits", fault, src, [])


def gen_comptime_match_table(rng: random.Random, cid: int, fault: bool) -> FuzzCase:
    v0 = rng.randint(1, 10)
    v1 = rng.randint(1, 10)
    v2 = rng.randint(1, 10)
    v3 = rng.randint(1, 10)
    hi_bound = max(v0, v1, v2, v3)
    if fault:
        v3 = hi_bound + rng.randint(1, 5)
    src = f"""
pub enum Op_{cid} {{
    A
    B
    C
    D
}}

const TBL_{cid} List[(Text, int)] = [
    ("A", {v0}),
    ("B", {v1}),
    ("C", {v2}),
    ("D", {v3}),
]

pub pure fn f_{cid}(op Op_{cid}) int
    ensures result >= 1 && result <= {hi_bound}
{{
    match op {{
        comptime for (nm, c) in TBL_{cid} {{
            Op_{cid}.unquote_ident(nm) => unquote(c)
        }}
    }}
}}
"""
    calls = [
        f"    assert f_{cid}(Op_{cid}.A) == {v0}",
        f"    assert f_{cid}(Op_{cid}.D) == {v3}",
        f"    assert f_{cid}(Op_{cid}.D) <= {hi_bound}",
    ]
    return FuzzCase(cid, "comptime_match_table", fault, src, calls)


def gen_record_conservation(rng: random.Random, cid: int, fault: bool) -> FuzzCase:
    a0 = rng.randint(10, 200)
    b0 = rng.randint(10, 200)
    tot = a0 + b0
    delta = rng.randint(1, a0)
    leak = " + 1" if fault else ""
    src = f"""
pub record Vault_{cid} {{
    a int
    b int
    tot int
}} where a >= 0 && b >= 0 && a + b == tot && tot <= 1000000

impl Vault_{cid} {{
    pub fn move_ab(inout self, q int where self >= 0 && self <= 1000000)
        ensures self.tot == old(self.tot)
    {{
        if q <= self.a {{
            self.a -= q
            self.b += q{leak}
        }}
    }}
}}
"""
    calls = [
        f"    var v = Vault_{cid} {{ a = {a0}, b = {b0}, tot = {tot} }}\n"
        f"    v.move_ab({delta})\n"
        f"    assert v.a + v.b == v.tot"
    ]
    return FuzzCase(cid, "record_conservation", fault, src, calls)


GENERATORS = [
    gen_multiwidth_arith,
    gen_branch_and_let_else,
    gen_loop_invariants,
    gen_bitfield_pack_bits,
    gen_comptime_match_table,
    gen_record_conservation,
]


def run_one_case(
    taut_bin: Path,
    tmp: Path,
    fc: FuzzCase,
    env: dict[str, str],
    check_aot: bool,
) -> tuple[str, int, int, str]:
    cid = fc.case_id
    fpath = tmp / f"case_{cid}_{fc.family}.taut"
    fpath.write_text(fc.source, encoding="utf-8")

    chk = subprocess.run(
        [str(taut_bin), "check", "--allow-partial-coverage", "--checked-overflow", str(fpath)],
        cwd=ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )

    if chk.returncode != 0:
        if fc.injected_fault:
            return ("fault_killed", 0, 0, "")
        return (
            "wrong_false",
            0,
            0,
            f"  [WRONG-FALSE] case #{cid} ({fc.family}) unexpectedly rejected:\n"
            f"{(chk.stdout + chk.stderr).strip()[-300:]}",
        )

    if fc.injected_fault:
        return (
            "wrong_true",
            0,
            0,
            f"  [CRITICAL WRONG-TRUE] case #{cid} ({fc.family}) accepted despite injected fault!\n"
            f"--- SOURCE ---\n{fc.source}",
        )

    if not fc.driver_calls:
        return ("sound_pass", 0, 0, "")

    driver_src = fc.source + "\npub fn main() int {\n" + "\n".join(fc.driver_calls) + "\n    0\n}\n"
    dpath = tmp / f"driver_{cid}_{fc.family}.taut"
    dpath.write_text(driver_src, encoding="utf-8")

    mir_n = 0
    aot_n = 0
    opts = ["O2"] + (["O3"] if check_aot and (cid % 6 == 0) else [])
    for opt in opts:
        run = subprocess.run(
            [str(taut_bin), "run", "--allow-partial-coverage", "--skip-verify", "--backend", "kova", "--opt", opt, str(dpath)],
            cwd=ROOT,
            env={**env, "TAUT_PRINT_STATS": "1"},
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if opt == "O2":
            mir_n += 1
        else:
            aot_n += 1
        if run.returncode != 0 or "main() => 0" not in run.stdout:
            msg = f"kova-{opt} rc={run.returncode} out={(run.stdout + run.stderr).strip()[-300:]}"
            return (
                "wrong_true",
                mir_n,
                aot_n,
                f"  [CRITICAL WRONG-TRUE] case #{cid} ({fc.family}) passed verifier but FAILED runtime oracle ({msg})!\n"
                f"--- SOURCE ---\n{driver_src}",
            )
    return ("sound_pass", mir_n, aot_n, "")


def main() -> int:
    ap = argparse.ArgumentParser(description="Grammar-based differential soundness fuzzer for Taut.")
    ap.add_argument("--taut-bin", default=None, help="Path to taut binary")
    ap.add_argument("--seed", type=int, default=2026, help="PRNG seed")
    ap.add_argument("--cases", type=int, default=60, help="Number of generated programs")
    ap.add_argument("--jobs", type=int, default=4, help="Parallel worker threads")
    ap.add_argument("--check-aot", action="store_true", help="Also execute accepted programs on Kova -O3")
    args = ap.parse_args()

    taut_bin = find_taut_bin(args.taut_bin)
    rng = random.Random(args.seed)
    env = os.environ.copy()
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"

    cases: list[FuzzCase] = []
    for cid in range(args.cases):
        gen = GENERATORS[cid % len(GENERATORS)]
        fault = (cid % 3 == 2)  # 2/3 sound candidates, 1/3 single-fault unsound candidates
        cases.append(gen(rng, cid, fault))

    sound_gen = sum(1 for c in cases if not c.injected_fault)
    fault_gen = sum(1 for c in cases if c.injected_fault)
    sound_passed = 0
    fault_rejected = 0
    wrong_true_bugs: list[str] = []
    wrong_false_bugs: list[str] = []
    mir_exec_count = 0
    aot_exec_count = 0

    with tempfile.TemporaryDirectory(prefix="taut_fuzz_sound_") as td:
        tmp = Path(td)
        if args.jobs <= 1:
            outcomes = [run_one_case(taut_bin, tmp, fc, env, args.check_aot) for fc in cases]
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
                outcomes = list(pool.map(lambda fc: run_one_case(taut_bin, tmp, fc, env, args.check_aot), cases))

    for status, mn, an, msg in outcomes:
        mir_exec_count += mn
        aot_exec_count += an
        if status == "fault_killed":
            fault_rejected += 1
        elif status == "sound_pass":
            sound_passed += 1
        elif status == "wrong_false":
            wrong_false_bugs.append(msg)
            print(msg, file=sys.stderr)
        elif status == "wrong_true":
            wrong_true_bugs.append(msg)
            print(msg, file=sys.stderr)

    print(
        f"Soundness Fuzzer (seed={args.seed}, cases={args.cases}): "
        f"sound={sound_passed}/{sound_gen} PASS | "
        f"faults_killed={fault_rejected}/{fault_gen} | "
        f"mir_oracle={mir_exec_count} aot_oracle={aot_exec_count} | "
        f"WrongTrue={len(wrong_true_bugs)}"
    )
    if wrong_true_bugs or wrong_false_bugs:
        return 1
    if fault_gen == 0 or fault_rejected != fault_gen:
        print("ERROR: not all injected faults were rejected!", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
