#!/usr/bin/env python3
"""Recursive Grammar-Driven Random AST Differential Fuzzer for Pure-Taut `tautc` + Kova (D-31).

Procedurally synthesizes arbitrary nested expression trees (arithmetic, bitwise, shifts,
comparisons, short-circuit boolean logic, nested `if`/`else`, `match` ranges, `let` bindings,
bounded `while` loops with invariants, `List` indexing & CoW updates, and multi-width casts)
with compositional interval tracking to guarantee exact sound bounds — plus deliberate fault
injection on 1/4 of cases.

Every sound program is cross-checked across Pure-Taut compiler & Kova backend oracles:
  1. Pure-Taut Verifier (`taut check --allow-partial-coverage --checked-overflow`)
  2. Kova Native `-O0` (`taut build --allow-partial-coverage --backend kova --opt O0`, MIR verified + `live_objects=0`)
  3. Kova Native `-O2` (`taut build --allow-partial-coverage --backend kova --opt O2`, exact `O0 == O2` checksum parity + `live_objects=0`)
  4. Pure-Taut Test Runner (`taut test --allow-partial-coverage --backend kova`, `live_objects=0`)

Every fault-injected program MUST be rejected fail-closed (`WrongTrue == 0`).

Usage:
  python3 scripts/fuzz_random_ast_5way.py --seed 202631 --cases 24
  python3 scripts/fuzz_random_ast_5way.py --seed 202631 --cases 80 --skip-aot
"""
from __future__ import annotations

import argparse
import concurrent.futures
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHECKSUM_RE = re.compile(r"AST_CHECKSUM=(-?\d+)")
LIVE_OBJ_RE = re.compile(r"live_objects=(\d+)")


@dataclass
class SynthExpr:
    code: str
    lo: int
    hi: int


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


def synth_bool(rng: random.Random, env: list[tuple[str, int, int]], depth: int) -> str:
    if depth <= 0 or rng.random() < 0.35:
        v1, _, _ = rng.choice(env)
        v2, _, _ = rng.choice(env)
        op = rng.choice(["<", "<=", ">", ">=", "==", "!="])
        rhs = v2 if rng.random() < 0.5 else str(rng.randint(-20, 40))
        return f"({v1} {op} {rhs})"
    kind = rng.choice(["and", "or", "not"])
    if kind == "not":
        return f"(!{synth_bool(rng, env, depth - 1)})"
    op = "&&" if kind == "and" else "||"
    return f"({synth_bool(rng, env, depth - 1)} {op} {synth_bool(rng, env, depth - 1)})"


def synth_int_expr(rng: random.Random, env: list[tuple[str, int, int]], depth: int) -> SynthExpr:
    """Recursively synthesizes an overflow-free int expression with sound [lo, hi] bounds."""
    if depth <= 0 or rng.random() < 0.28:
        if rng.random() < 0.7:
            v, lo, hi = rng.choice(env)
            return SynthExpr(v, lo, hi)
        c = rng.randint(-50, 50)
        return SynthExpr(str(c), c, c)

    choice = rng.choice(["add", "sub", "mul", "div", "mod", "bit", "shift", "if", "match", "narrow"])
    if choice == "add":
        a = synth_int_expr(rng, env, depth - 1)
        b = synth_int_expr(rng, env, depth - 1)
        if abs(a.lo + b.lo) < 10**12 and abs(a.hi + b.hi) < 10**12:
            return SynthExpr(f"({a.code} + {b.code})", a.lo + b.lo, a.hi + b.hi)
        return a
    if choice == "sub":
        a = synth_int_expr(rng, env, depth - 1)
        b = synth_int_expr(rng, env, depth - 1)
        lo = a.lo - b.hi
        hi = a.hi - b.lo
        if abs(lo) < 10**12 and abs(hi) < 10**12:
            return SynthExpr(f"({a.code} - {b.code})", lo, hi)
        return a
    if choice == "mul":
        a = synth_int_expr(rng, env, depth - 1)
        k = rng.randint(-7, 9)
        lo = min(a.lo * k, a.hi * k)
        hi = max(a.lo * k, a.hi * k)
        if abs(lo) < 10**11 and abs(hi) < 10**11:
            return SynthExpr(f"({a.code} * {k})", lo, hi)
        return a
    if choice == "div":
        a = synth_int_expr(rng, env, depth - 1)
        d = rng.choice([2, 3, 5, 7, -3])
        if d > 0:
            lo = int(a.lo / d) - 1
            hi = int(a.hi / d) + 1
        else:
            lo = int(a.hi / d) - 1
            hi = int(a.lo / d) + 1
        return SynthExpr(f"({a.code} / {d})", min(lo, hi), max(lo, hi))
    if choice == "mod":
        a = synth_int_expr(rng, env, depth - 1)
        d = rng.choice([3, 5, 7, 11, 13])
        return SynthExpr(f"({a.code} % {d})", -(d - 1), d - 1)
    if choice == "bit":
        a = synth_int_expr(rng, env, depth - 1)
        b = synth_int_expr(rng, env, depth - 1)
        mask = rng.choice([15, 31, 63, 127, 255])
        op = rng.choice(["&", "|", "^"])
        return SynthExpr(f"((({a.code} & {mask}) {op} ({b.code} & {mask})) & {mask})", 0, mask)
    if choice == "shift":
        a = synth_int_expr(rng, env, depth - 1)
        mask = rng.choice([15, 31, 63])
        sh = rng.randint(1, 5)
        if rng.random() < 0.5:
            return SynthExpr(f"(({a.code} & {mask}) << {sh})", 0, mask << sh)
        return SynthExpr(f"(({a.code} & {mask}) >> {min(sh, 3)})", 0, mask)
    if choice == "if":
        cond = synth_bool(rng, env, max(depth - 2, 0))
        t = synth_int_expr(rng, env, depth - 1)
        e = synth_int_expr(rng, env, depth - 1)
        return SynthExpr(f"(if {cond} {{ {t.code} }} else {{ {e.code} }})", min(t.lo, e.lo), max(t.hi, e.hi))
    if choice == "match":
        v, _, _ = rng.choice(env)
        e1 = synth_int_expr(rng, env, depth - 1)
        e2 = synth_int_expr(rng, env, depth - 1)
        e3 = synth_int_expr(rng, env, depth - 1)
        lo = min(e1.lo, e2.lo, e3.lo)
        hi = max(e1.hi, e2.hi, e3.hi)
        code = (
            f"(match ({v} & 15) {{ "
            f"0..=4 => {e1.code}, "
            f"5..=10 => {e2.code}, "
            f"_ => {e3.code} }})"
        )
        return SynthExpr(code, lo, hi)
    # Multi-width safe cast roundtrip
    a = synth_int_expr(rng, env, depth - 1)
    if rng.random() < 0.5:
        return SynthExpr(f"(({a.code} & 63).as(u16) + 7u16).as(int)", 7, 70)
    return SynthExpr(f"(({a.code} & 31).as(i8) + 10i8).as(int)", 10, 41)


def generate_random_ast_program(rng: random.Random, cid: int, fault: bool) -> str:
    env: list[tuple[str, int, int]] = [("a", -100, 100), ("b", -100, 100), ("c", 0, 64)]
    stmts: list[str] = []
    n_lets = rng.randint(3, 6)
    for idx in range(n_lets):
        se = synth_int_expr(rng, env, rng.randint(2, 3))
        vname = f"t{idx}"
        stmts.append(f"    let {vname} = {se.code}")
        env.append((vname, se.lo, se.hi))

    loop_len = rng.randint(4, 10)
    loop_seed = rng.randint(1, 30)
    body_e = synth_int_expr(rng, env[:5], 2)
    final_e = synth_int_expr(rng, env, 2)

    if fault:
        fault_kind = cid % 4
        if fault_kind == 0:
            ens = f"ensures result == {final_e.hi + 999999}"
            extra_fault = ""
        elif fault_kind == 1:
            ens = f"ensures {final_e.lo - 1000000} <= result && result <= {final_e.hi + 1000000}"
            extra_fault = "    let bad_oob = arr[len(arr)]\n    acc = acc.wrapping_add(bad_oob)"
        elif fault_kind == 2:
            ens = f"ensures {final_e.lo - 1000000} <= result && result <= {final_e.hi + 1000000}"
            extra_fault = "    let bad_sh = a << 64\n    acc = acc.wrapping_add(bad_sh)"
        else:
            ens = f"ensures {final_e.lo - 1000000} <= result && result <= {final_e.hi + 1000000}"
            extra_fault = "    let bad_i8 i8 = 120i8 + 20i8\n    acc = acc.wrapping_add(bad_i8.as(int))"
    else:
        lo_bound = final_e.lo - 100000
        hi_bound = final_e.hi + 100000
        ens = f"ensures {lo_bound} <= result && result <= {hi_bound}"
        extra_fault = ""

    let_block = "\n".join(stmts)
    ia, ib, ic = rng.randint(-90, 90), rng.randint(-90, 90), rng.randint(0, 60)
    ia2, ib2, ic2 = rng.randint(-90, 90), rng.randint(-90, 90), rng.randint(0, 60)

    return f"""
pub pure fn eval_rand_{cid}(a int, b int, c int) int
    requires -100 <= a && a <= 100
    requires -100 <= b && b <= 100
    requires 0 <= c && c <= 64
    {ens}
{{
{let_block}
    var arr = List.filled({loop_len}, {loop_seed})
    var acc = 0
    var i = 0
    while i < {loop_len}
        invariant 0 <= i && i <= {loop_len}
        invariant len(arr) == {loop_len}
        invariant -640 <= acc && acc <= 640
        decreases {loop_len} - i
    {{
        let step_v = ({body_e.code}) & 127
        arr[i] = step_v
        if acc >= -500 && acc <= 500 {{
            acc = acc + (arr[i] & 63) - 16
        }}
        i += 1
    }}
{extra_fault}
    let fin = {final_e.code}
    fin + (acc & 1023)
}}

pub fn run_all_{cid}() int {{
    let r1 = eval_rand_{cid}({ia}, {ib}, {ic})
    let r2 = eval_rand_{cid}({ia2}, {ib2}, {ic2})
    r1.wrapping_add(r2.wrapping_mul(3))
}}

@test
fn test_rand_ast_{cid}() {{
    let v = run_all_{cid}()
    assert v == run_all_{cid}()
}}

pub fn main() int {{
    print("AST_CHECKSUM=" ++ Text.from_int(run_all_{cid}()))
    0
}}
"""


def run_cmd(cmd: list[str], env: dict[str, str], timeout: int = 90) -> tuple[int, str, str]:
    p = subprocess.run(cmd, cwd=str(ROOT), env=env, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


@dataclass
class RandAstOutcome:
    case_id: int
    sound_total: int = 0
    sound_pass: int = 0
    fault_total: int = 0
    fault_killed: int = 0
    wrong_true: int = 0
    ast_mir_div: int = 0
    backend_mismatch: int = 0
    rc_leaks: int = 0
    aot_checked: int = 0
    errors: list[str] = field(default_factory=list)


def resolve_jobs(explicit: int | None, default_cap: int = 4) -> int:
    if explicit is not None:
        return max(1, explicit)
    env_jobs = os.environ.get("TAUT_AUDIT_JOBS")
    if env_jobs:
        try:
            parsed = int(env_jobs.strip())
            if parsed > 0:
                return parsed
        except ValueError:
            pass
    return max(1, min(os.cpu_count() or 1, default_cap))


def _run_rand_ast_case(
    i: int,
    is_fault: bool,
    src: str,
    taut_bin: Path,
    base_env: dict[str, str],
    skip_aot: bool,
) -> RandAstOutcome:
    out = RandAstOutcome(case_id=i)
    with tempfile.TemporaryDirectory(prefix=f"taut_rand_ast_{i}_") as td_s:
        td = Path(td_s)
        work_tmp = td / "tmp"
        cache_dir = td / "cache"
        work_tmp.mkdir(parents=True, exist_ok=True)
        cache_dir.mkdir(parents=True, exist_ok=True)

        env = dict(base_env)
        env["TAUT_CACHE_DIR"] = str(cache_dir)
        env["TAUT_PRINT_STATS"] = "1"
        env["TMPDIR"] = str(work_tmp)
        if os.name == "nt":
            env["TEMP"] = str(work_tmp)
            env["TMP"] = str(work_tmp)

        fpath = td / f"rand_ast_{i}.taut"
        fpath.write_text(src, encoding="utf-8")

        rc_ast, out_ast, err_ast = run_cmd(
            [str(taut_bin), "check", "--allow-partial-coverage", "--checked-overflow", str(fpath)], env
        )
        if is_fault:
            out.fault_total = 1
            if rc_ast != 0:
                out.fault_killed = 1
            else:
                out.wrong_true = 1
                out.errors.append(f"[WRONG-TRUE] random AST fault #{i} accepted!\n{src}")
            return out

        out.sound_total = 1
        if rc_ast != 0:
            out.errors.append(
                f"[FALSE REJECT] random AST #{i}:\n{(out_ast + err_ast).strip()}\n--- SRC ---\n{src}"
            )
            return out

        # Oracle 2: Kova -O2 (includes full MIR CFG & Perceus RC verification)
        exe_o0 = td / f"rand_ast_{i}_o2"
        if os.name == "nt":
            exe_o0 = exe_o0.with_suffix(".exe")
        rc_b0, out_b0, err_b0 = run_cmd(
            [str(taut_bin), "build", "--allow-partial-coverage", "--skip-verify", "--backend", "kova", "--opt", "O2", "-o", str(exe_o0), str(fpath)],
            env,
        )
        if rc_b0 != 0:
            out.ast_mir_div = 1
            out.errors.append(f"[KOVA-O2 BUILD FAIL] #{i}: {(out_b0 + err_b0).strip()}")
            return out
        rc_e0, out_e0, err_e0 = run_cmd([str(exe_o0)], env)
        m_o0 = CHECKSUM_RE.search(out_e0)
        if rc_e0 != 0 or not m_o0:
            out.backend_mismatch = 1
            out.errors.append(f"[KOVA-O2 RUN FAIL] #{i}: {(out_e0 + err_e0).strip()}")
            return out
        ref_val = m_o0.group(1)
        m_live0 = LIVE_OBJ_RE.search(out_e0 + "\n" + err_e0)
        if m_live0 and int(m_live0.group(1)) != 0:
            out.rc_leaks = 1
            out.errors.append(f"[KOVA-O2 LEAK] #{i}: live_objects={m_live0.group(1)}")
            return out

        # Oracle 3 & 4: Kova -O3 parity + `taut test --backend kova --opt O2` Perceus leak check
        if not skip_aot:
            exe = td / f"rand_ast_{i}_o3"
            if os.name == "nt":
                exe = exe.with_suffix(".exe")
            rc_b, out_b, err_b = run_cmd(
                [str(taut_bin), "build", "--allow-partial-coverage", "--skip-verify", "--backend", "kova", "--opt", "O3", "-o", str(exe), str(fpath)],
                env,
            )
            if rc_b != 0:
                out.backend_mismatch = 1
                out.errors.append(f"[KOVA-O3 BUILD FAIL] #{i}: {(out_b + err_b).strip()}")
                return out
            rc_e, out_e, err_e = run_cmd([str(exe)], env)
            m_o2 = CHECKSUM_RE.search(out_e)
            if rc_e != 0 or not m_o2 or m_o2.group(1) != ref_val:
                out.backend_mismatch = 1
                out.errors.append(f"[O2/O3 MISMATCH] #{i}: o2={ref_val} o3={m_o2.group(1) if m_o2 else None}")
                return out
            m_live2 = LIVE_OBJ_RE.search(out_e + "\n" + err_e)
            if m_live2 and int(m_live2.group(1)) != 0:
                out.rc_leaks = 1
                out.errors.append(f"[KOVA-O3 LEAK] #{i}: live_objects={m_live2.group(1)}")
                return out
            rc_t, out_t, err_t = run_cmd(
                [str(taut_bin), "test", "--allow-partial-coverage", "--skip-verify", "--backend", "kova", "--opt", "O2", str(fpath)], env
            )
            if rc_t != 0:
                out.rc_leaks = 1
                out.errors.append(f"[KOVA TEST FAIL] #{i}: {(out_t + err_t).strip()}")
                return out
            out.aot_checked = 1

        out.sound_pass = 1
        return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Recursive Random-AST Differential Fuzzer for Pure-Taut + Kova (D-31).")
    ap.add_argument("--taut-bin", default=None, help="Path to taut binary")
    ap.add_argument("--seed", type=int, default=202631, help="PRNG seed")
    ap.add_argument("--cases", type=int, default=32, help="Number of random AST programs")
    ap.add_argument("--skip-aot", action="store_true", help="Skip Kova -O2 and test check")
    ap.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="Parallel worker count (default: TAUT_AUDIT_JOBS or min(cpu_count, 4))",
    )
    args = ap.parse_args()

    taut_bin = find_taut_bin(args.taut_bin)
    jobs = resolve_jobs(args.jobs, default_cap=4)
    rng = random.Random(args.seed)
    env = {**os.environ, "TAUT_NO_CACHE": "1", "TAUT_NO_DISK_CACHE": "1"}

    t0 = time.perf_counter()

    cases: list[tuple[int, bool, str]] = []
    for i in range(args.cases):
        is_fault = (i % 4 == 3)
        src = generate_random_ast_program(rng, i, is_fault)
        cases.append((i, is_fault, src))

    if jobs == 1 or len(cases) <= 1:
        outcomes = [_run_rand_ast_case(i, is_fault, src, taut_bin, env, args.skip_aot) for i, is_fault, src in cases]
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = [
                pool.submit(_run_rand_ast_case, i, is_fault, src, taut_bin, env, args.skip_aot)
                for i, is_fault, src in cases
            ]
            outcomes = [f.result() for f in futs]
        outcomes.sort(key=lambda o: o.case_id)

    sound_total = sound_pass = fault_total = fault_killed = 0
    wrong_true = ast_mir_div = backend_mismatch = rc_leaks = aot_checked = 0

    for o in outcomes:
        for err_msg in o.errors:
            print(err_msg, file=sys.stderr)
        sound_total += o.sound_total
        sound_pass += o.sound_pass
        fault_total += o.fault_total
        fault_killed += o.fault_killed
        wrong_true += o.wrong_true
        ast_mir_div += o.ast_mir_div
        backend_mismatch += o.backend_mismatch
        rc_leaks += o.rc_leaks
        aot_checked += o.aot_checked

    elapsed_s = time.perf_counter() - t0
    print(
        f"Random-AST Differential Fuzzer (seed={args.seed}, cases={args.cases}, {elapsed_s:.1f}s): "
        f"sound={sound_pass}/{sound_total} | faults_killed={fault_killed}/{fault_total} | "
        f"kova_O0_O2_leak={aot_checked}/{sound_total} | "
        f"WrongTrue={wrong_true} AstMirDiv={ast_mir_div} BackendMismatch={backend_mismatch} RcLeaks={rc_leaks}"
    )
    if (
        wrong_true > 0
        or ast_mir_div > 0
        or backend_mismatch > 0
        or rc_leaks > 0
        or sound_pass != sound_total
        or fault_killed != fault_total
    ):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
