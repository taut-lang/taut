#!/usr/bin/env python3
"""Reproducible developer inner-loop latency & artifact footprint benchmark.

Measures median end-to-end latency across N independent trials (default 5) for:
  1. `taut run` (Cranelift JIT): cold cache, warm repeat, 1-line edit (`fib(10)` -> `fib(11)`)
  2. `taut build --opt O0` + exec (LLVM AOT): cold cache, warm repeat, 1-line edit
  3. `taut check`: cold cache, warm repeat, 1-line edit
  4. `taut test` on a multi-test file (cold, warm, 1-line edit)
  5. Optional Stage 4 backends (`--backend ...`) if supported by `taut`
  6. Wasm artifact footprint (raw & gzip bytes) if present on disk

Usage:
  python3 scripts/bench_dev_loop.py [--trials 5] [--taut ./target/release/taut] [--json out.json]
"""

import argparse
import gzip
import json
import os
import platform
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FIB_SRC_10 = """\
fn fib(n Int) Int {
    if n <= 1 {
        return n
    }
    return fib(n - 1) + fib(n - 2)
}

pub fn main() Int {
    print(fib(10))
    return 0
}
"""

FIB_SRC_11 = FIB_SRC_10.replace("fib(10)", "fib(11)")

MULTI_TEST_SRC_A = """\
fn add(a Int, b Int) Int { a + b }
fn mul(a Int, b Int) Int { a * b }

@test
fn test_add_basic() { assert add(2, 3) == 5 }
@test
fn test_add_zero() { assert add(0, 7) == 7 }
@test
fn test_add_neg() { assert add(-4, 9) == 5 }
@test
fn test_mul_basic() { assert mul(3, 4) == 12 }
@test
fn test_mul_zero() { assert mul(0, 99) == 0 }
@test
fn test_mul_neg() { assert mul(-3, 5) == -15 }
@test
fn test_combo_1() { assert add(mul(2, 3), 4) == 10 }
@test
fn test_combo_2() { assert mul(add(1, 2), add(3, 4)) == 21 }
"""

MULTI_TEST_SRC_B = MULTI_TEST_SRC_A.replace("add(2, 3) == 5", "add(2, 4) == 6")


def run_timed(cmd: list[str], env: dict[str, str], cwd: Path) -> tuple[float, str]:
    t0 = time.perf_counter()
    r = subprocess.run(cmd, env=env, cwd=cwd, capture_output=True, text=True)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if r.returncode != 0:
        raise RuntimeError(
            f"Command failed ({r.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{r.stdout}\nstderr:\n{r.stderr}"
        )
    return elapsed_ms, r.stdout


def bench_fib_cycle(taut: Path, trials: int, mode: str) -> dict[str, float]:
    cold_ms, warm_ms, edit_ms = [], [], []
    for _ in range(trials):
        with tempfile.TemporaryDirectory(prefix="taut_bench_") as td:
            td_path = Path(td)
            src = td_path / "fib.taut"
            out_bin = td_path / "fib_bin"
            cache_dir = td_path / "cache"
            env = os.environ.copy()
            env["TAUT_CACHE_DIR"] = str(cache_dir)

            def exec_once(expected_out: str) -> float:
                if mode == "jit_run":
                    dt, out = run_timed([str(taut), "run", str(src)], env, td_path)
                    assert expected_out in out, f"Unexpected stdout: {out!r}"
                    return dt
                elif mode == "aot_o0_build_and_run":
                    t0 = time.perf_counter()
                    r1 = subprocess.run(
                        [str(taut), "build", "--opt", "O0", "-o", str(out_bin), str(src)],
                        env=env,
                        cwd=td_path,
                        capture_output=True,
                        text=True,
                    )
                    if r1.returncode != 0:
                        raise RuntimeError(f"build failed:\n{r1.stdout}\n{r1.stderr}")
                    r2 = subprocess.run(
                        [str(out_bin)], env=env, cwd=td_path, capture_output=True, text=True
                    )
                    if r2.returncode != 0:
                        raise RuntimeError(f"run failed:\n{r2.stdout}\n{r2.stderr}")
                    dt = (time.perf_counter() - t0) * 1000.0
                    assert expected_out in r2.stdout, f"Unexpected stdout: {r2.stdout!r}"
                    return dt
                elif mode == "check":
                    dt, _ = run_timed([str(taut), "check", str(src)], env, td_path)
                    return dt
                elif mode == "run_aot":
                    dt, out = run_timed(
                        [str(taut), "run", "--backend", "aot", str(src)], env, td_path
                    )
                    assert expected_out in out, f"Unexpected stdout: {out!r}"
                    return dt
                elif mode == "run_mir":
                    dt, out = run_timed(
                        [str(taut), "run", "--backend", "mir", str(src)], env, td_path
                    )
                    assert expected_out in out, f"Unexpected stdout: {out!r}"
                    return dt
                else:
                    raise ValueError(mode)

            src.write_text(FIB_SRC_10, encoding="utf-8")
            cold_ms.append(exec_once("55"))
            warm_ms.append(exec_once("55"))
            src.write_text(FIB_SRC_11, encoding="utf-8")
            edit_ms.append(exec_once("89"))

    return {
        "cold_median_ms": round(statistics.median(cold_ms), 2),
        "warm_median_ms": round(statistics.median(warm_ms), 2),
        "edit_median_ms": round(statistics.median(edit_ms), 2),
        "trials": trials,
    }


def bench_test_cycle(taut: Path, trials: int, extra_args: list[str] | None = None) -> dict[str, float]:
    cold_ms, warm_ms, edit_ms = [], [], []
    extra = extra_args or []
    for _ in range(trials):
        with tempfile.TemporaryDirectory(prefix="taut_bench_test_") as td:
            td_path = Path(td)
            src = td_path / "suite.taut"
            cache_dir = td_path / "cache"
            env = os.environ.copy()
            env["TAUT_CACHE_DIR"] = str(cache_dir)

            src.write_text(MULTI_TEST_SRC_A, encoding="utf-8")
            dt1, _ = run_timed([str(taut), "test", *extra, str(src)], env, td_path)
            dt2, _ = run_timed([str(taut), "test", *extra, str(src)], env, td_path)
            src.write_text(MULTI_TEST_SRC_B, encoding="utf-8")
            dt3, _ = run_timed([str(taut), "test", *extra, str(src)], env, td_path)
            cold_ms.append(dt1)
            warm_ms.append(dt2)
            edit_ms.append(dt3)

    return {
        "cold_median_ms": round(statistics.median(cold_ms), 2),
        "warm_median_ms": round(statistics.median(warm_ms), 2),
        "edit_median_ms": round(statistics.median(edit_ms), 2),
        "trials": trials,
    }


def supports_backend_flag(taut: Path) -> bool:
    r = subprocess.run([str(taut), "run", "--help"], capture_output=True, text=True)
    return "--backend" in (r.stdout + r.stderr)


def wasm_sizes() -> dict[str, dict[str, int]]:
    out = {}
    for label, rel in [
        ("playground_wasm", "site/playground/taut_playground.wasm"),
        ("ai_demo_wasm", "site/ai-demo/taut_ai_engine.wasm"),
    ]:
        p = ROOT / rel
        if p.is_file():
            raw = p.read_bytes()
            gz = gzip.compress(raw, compresslevel=9)
            out[label] = {"raw_bytes": len(raw), "gzip_bytes": len(gz)}
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=5)
    ap.add_argument("--taut", type=Path, default=ROOT / "target/release/taut")
    ap.add_argument("--json", type=Path, default=None)
    args = ap.parse_args()

    taut = args.taut.resolve()
    if not taut.is_file():
        print(f"ERROR: taut binary not found at {taut}", file=sys.stderr)
        return 1

    rev = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, text=True).strip()
    ver = subprocess.check_output([str(taut), "--version"], text=True).strip()

    results: dict[str, object] = {
        "commit": rev,
        "compiler": ver,
        "host": f"{platform.system()} {platform.machine()}",
        "trials": args.trials,
        "benchmarks": {},
        "wasm_artifacts": wasm_sizes(),
    }

    benches: dict[str, dict[str, float]] = {}
    benches["fib_taut_run_jit"] = bench_fib_cycle(taut, args.trials, "jit_run")
    benches["fib_taut_build_o0_and_run"] = bench_fib_cycle(taut, args.trials, "aot_o0_build_and_run")
    benches["fib_taut_check"] = bench_fib_cycle(taut, args.trials, "check")
    benches["suite8_taut_test_jit"] = bench_test_cycle(taut, args.trials)

    if supports_backend_flag(taut):
        benches["fib_taut_run_aot"] = bench_fib_cycle(taut, args.trials, "run_aot")
        benches["fib_taut_run_mir"] = bench_fib_cycle(taut, args.trials, "run_mir")
        benches["suite8_taut_test_aot"] = bench_test_cycle(taut, args.trials, ["--backend", "aot"])
        benches["suite8_taut_test_mir"] = bench_test_cycle(taut, args.trials, ["--backend", "mir"])

    results["benchmarks"] = benches

    print(f"Taut Dev-Loop Baseline ({ver} @ {rev}, {results['host']}, {args.trials} trials median):")
    print(f"{'Path':<30} {'Cold (ms)':>10} {'Warm (ms)':>10} {'Edit-1L (ms)':>13}")
    print("-" * 66)
    for k, v in benches.items():
        print(f"{k:<30} {v['cold_median_ms']:>10.2f} {v['warm_median_ms']:>10.2f} {v['edit_median_ms']:>13.2f}")

    if results["wasm_artifacts"]:
        print("\nWasm Artifact Footprint:")
        for k, v in results["wasm_artifacts"].items():
            print(f"  {k}: {v['raw_bytes']:,} B raw ({v['raw_bytes']/1024:.1f} KiB) | {v['gzip_bytes']:,} B gzip ({v['gzip_bytes']/1024:.1f} KiB)")

    if args.json:
        args.json.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        print(f"\nWrote JSON report -> {args.json}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
