#!/usr/bin/env python3
"""Phase 3.0 Automated Formal Verification Performance & Architecture-Reduction Baseline.

Zero-external-dependency Python 3 script measuring deterministic latency and
architecture-reduction baselines against a compiled `taut` binary:
  1. Simple `fib` (`taut check --profile-compile`): cold / warm / 1-line edit (ms)
  2. `keel` RV64 `kernel/boot.taut` (`--target riscv64-unknown-none-elf`):
     cold / warm / 1-line diagnostic-string edit (ms) + fn-cache hit/miss counts
     (gracefully skipped when `../keel` is absent, e.g. on standalone CI runners)
  3. Inline `@verify.lean(by = "omega")` 1-fn check: cold / warm / 1-line edit (ms)
     (gracefully skipped when `lean` is absent on PATH)
  4. Architecture-reduction baseline:
     - total production `.taut` LOC (non-empty, non-comment, excluding `*_test.taut`)
     - redundant manual boundary checks (`--warn-redundant-checks` / `W0451` hits)
     - 5-class `obligation_classes` & honest `function_coverage` from `--trust-report-json`

Usage:
  python3 scripts/bench_formal_phase3.py [--taut ./target/release/taut] [--keel ../keel]
                                         [--trials 3 | --quick] [--json out.json]
"""
from __future__ import annotations

import argparse
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent

FIB_SRC_A = """\
pure fn fib(n Int) Int
    requires n >= 0 && n <= 30
    decreases n
{
    if n <= 1 {
        return n
    }
    fib(n - 1) + fib(n - 2)
}

pub fn main() Int {
    let v = fib(10)
    v - 55
}
"""

FIB_SRC_B = FIB_SRC_A.replace("fib(10)", "fib(11)").replace("v - 55", "v - 89")

INLINE_LEAN_SRC_A = """\
import std.verify

@verify.lean(by = "omega")
pub pure fn lean_add_bound(a Int, b Int) Int
    requires a >= 0 && a <= 1000 && b >= 0 && b <= 1000
    ensures result >= a && result <= 2000
{
    a + b
}

pub pure fn helper_scale(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 0 && result <= 200
{
    x + x
}
"""

INLINE_LEAN_SRC_B = INLINE_LEAN_SRC_A.replace(
    "ensures result >= 0 && result <= 200",
    "ensures result >= 0 && result <= 300",
)

FALLBACK_ARCH_SRC = """\
pub type SmallIdx = UInt32 where self < 16u32

pub pure fn safe_slot(idx SmallIdx) Int
    ensures result >= 0 && result < 16
{
    if idx.raw() < 16u32 {
        idx.raw().as(Int)
    } else {
        0
    }
}

pub pure fn only_req(x Int) Int
    requires x >= 0 && x < 100
{
    x + 1
}

pub pure fn bare_add(a Int, b Int) Int {
    a + b
}
"""

FN_CACHE_RE = re.compile(r"fn_cache=HIT:(\d+)/MISS:(\d+)")
W0451_RE = re.compile(r"\bW0451\b")


def find_taut_binary(explicit: str | None) -> Path:
    if explicit:
        p = Path(explicit).expanduser().resolve()
        if p.is_file():
            return p
        raise FileNotFoundError(f"specified --taut binary not found: {p}")
    exe = "taut.exe" if os.name == "nt" else "taut"
    candidates = [
        ROOT / "target" / "release" / exe,
        ROOT / "target" / "debug" / exe,
    ]
    for c in candidates:
        if c.is_file():
            return c
    on_path = shutil.which("taut")
    if on_path:
        return Path(on_path).resolve()
    raise FileNotFoundError(
        "could not find `taut` binary (pass `--taut <path>` or build `cargo build --release -p taut-cli`)"
    )


def find_keel_dir(explicit: str | None) -> Path | None:
    if explicit:
        p = Path(explicit).expanduser().resolve()
        return p if (p / "kernel" / "boot.taut").is_file() else None
    for cand in [ROOT.parent / "keel", ROOT.parent.parent / "keel"]:
        if (cand / "kernel" / "boot.taut").is_file():
            return cand.resolve()
    return None


def make_env(cache_dir: Path) -> dict[str, str]:
    env = os.environ.copy()
    env["TAUT_CACHE_DIR"] = str(cache_dir)
    env.pop("TAUT_NO_CACHE", None)
    env.pop("TAUT_NO_DISK_CACHE", None)
    env.setdefault("RAYON_NUM_THREADS", "2")
    # Ensure Pure-Taut tools (`packages/taut-kernel`) resolve from this checkout.
    if (ROOT / "packages" / "taut-kernel" / "main.taut").is_file():
        env.setdefault("TAUT_PACKAGES_DIR", str(ROOT / "packages"))
    if (ROOT / "std").is_dir():
        env.setdefault("TAUT_STD_DIR", str(ROOT / "std"))
    return env


def run_timed(cmd: list[str], env: dict[str, str], cwd: Path) -> tuple[float, str, str]:
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, env=env, cwd=cwd, capture_output=True, text=True)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    if proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return dt_ms, proc.stdout, proc.stderr


def parse_fn_cache(stdout: str) -> dict[str, int]:
    m = FN_CACHE_RE.search(stdout)
    if not m:
        return {"hits": 0, "misses": 0}
    return {"hits": int(m.group(1)), "misses": int(m.group(2))}


def bench_fib(taut: Path, trials: int) -> dict[str, Any]:
    cold, warm, edit = [], [], []
    for _ in range(trials):
        with tempfile.TemporaryDirectory(prefix="taut_p3_fib_") as td:
            tdp = Path(td)
            src = tdp / "fib.taut"
            env = make_env(tdp / "cache")

            src.write_text(FIB_SRC_A, encoding="utf-8")
            dt_c, _, _ = run_timed([str(taut), "check", "--profile-compile", str(src)], env, tdp)
            cold.append(dt_c)

            dt_w, _, _ = run_timed([str(taut), "check", "--profile-compile", str(src)], env, tdp)
            warm.append(dt_w)

            src.write_text(FIB_SRC_B, encoding="utf-8")
            dt_e, _, _ = run_timed([str(taut), "check", "--profile-compile", str(src)], env, tdp)
            edit.append(dt_e)

    return {
        "status": "ok",
        "trials": trials,
        "cold_median_ms": round(statistics.median(cold), 2),
        "warm_median_ms": round(statistics.median(warm), 2),
        "edit_median_ms": round(statistics.median(edit), 2),
    }


def copy_keel_sources(src_keel: Path, dst_keel: Path) -> None:
    dst_keel.mkdir(parents=True, exist_ok=True)
    taut_toml = src_keel / "taut.toml"
    if taut_toml.is_file():
        shutil.copy2(taut_toml, dst_keel / "taut.toml")
    for sub in ("core", "arch", "kernel", "profiles"):
        sdir = src_keel / sub
        if sdir.is_dir():
            shutil.copytree(
                sdir,
                dst_keel / sub,
                ignore=shutil.ignore_patterns(".taut*", ".lake", "build", "target", "__pycache__"),
            )


def bench_keel_rv64(taut: Path, keel_dir: Path | None, trials: int) -> dict[str, Any]:
    if keel_dir is None:
        return {"status": "skipped", "reason": "keel repository not found"}

    cold, warm, edit = [], [], []
    last_cold_fc: dict[str, int] = {"hits": 0, "misses": 0}
    last_warm_fc: dict[str, int] = {"hits": 0, "misses": 0}
    last_edit_fc: dict[str, int] = {"hits": 0, "misses": 0}

    for _ in range(trials):
        with tempfile.TemporaryDirectory(prefix="taut_p3_keel_") as td:
            tdp = Path(td)
            keel_copy = tdp / "keel"
            copy_keel_sources(keel_dir, keel_copy)
            boot_path = keel_copy / "kernel" / "boot.taut"
            env = make_env(tdp / "cache")
            cmd = [
                str(taut),
                "check",
                str(boot_path),
                "--target",
                "riscv64-unknown-none-elf",
                "--profile-compile",
            ]

            dt_c, out_c, _ = run_timed(cmd, env, keel_copy)
            cold.append(dt_c)
            last_cold_fc = parse_fn_cache(out_c)

            dt_w, out_w, _ = run_timed(cmd, env, keel_copy)
            warm.append(dt_w)
            last_warm_fc = parse_fn_cache(out_w)

            orig_txt = boot_path.read_text(encoding="utf-8")
            needle = 'c"[KEEL] BOOT arch="'
            if needle in orig_txt:
                edited_txt = orig_txt.replace(needle, 'c"[KEEL] BOOT_P3 arch="', 1)
            else:
                edited_txt = orig_txt + "\n// phase3_bench_edit\n"
            boot_path.write_text(edited_txt, encoding="utf-8")

            dt_e, out_e, _ = run_timed(cmd, env, keel_copy)
            edit.append(dt_e)
            last_edit_fc = parse_fn_cache(out_e)

    return {
        "status": "ok",
        "target": "riscv64-unknown-none-elf",
        "entry": "kernel/boot.taut",
        "trials": trials,
        "cold_median_ms": round(statistics.median(cold), 2),
        "warm_median_ms": round(statistics.median(warm), 2),
        "edit_median_ms": round(statistics.median(edit), 2),
        "fn_cache": {
            "cold": last_cold_fc,
            "warm": last_warm_fc,
            "edit": last_edit_fc,
        },
    }


def bench_inline_lean(taut: Path, trials: int) -> dict[str, Any]:
    lean_bin = shutil.which("lean")
    if not lean_bin:
        return {"status": "skipped", "reason": "`lean` binary not found on PATH"}

    cold, warm, edit = [], [], []
    for _ in range(trials):
        with tempfile.TemporaryDirectory(prefix="taut_p3_lean_") as td:
            tdp = Path(td)
            src = tdp / "inline_lean.taut"
            env = make_env(tdp / "cache")

            src.write_text(INLINE_LEAN_SRC_A, encoding="utf-8")
            dt_c, _, _ = run_timed([str(taut), "check", "--profile-compile", str(src)], env, tdp)
            cold.append(dt_c)

            dt_w, _, _ = run_timed([str(taut), "check", "--profile-compile", str(src)], env, tdp)
            warm.append(dt_w)

            src.write_text(INLINE_LEAN_SRC_B, encoding="utf-8")
            dt_e, _, _ = run_timed([str(taut), "check", "--profile-compile", str(src)], env, tdp)
            edit.append(dt_e)

    return {
        "status": "ok",
        "lean_bin": lean_bin,
        "trials": trials,
        "cold_median_ms": round(statistics.median(cold), 2),
        "warm_median_ms": round(statistics.median(warm), 2),
        "edit_median_ms": round(statistics.median(edit), 2),
    }


def count_prod_loc(dirs: list[Path]) -> int:
    loc = 0
    for d in dirs:
        if not d.is_dir():
            continue
        for p in sorted(d.rglob("*.taut")):
            if p.name.endswith("_test.taut"):
                continue
            for line in p.read_text(encoding="utf-8").splitlines():
                s = line.strip()
                if s and not s.startswith("//"):
                    loc += 1
    return loc


def measure_arch_reduction_baseline(taut: Path, keel_dir: Path | None) -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="taut_p3_arch_") as td:
        tdp = Path(td)
        env = make_env(tdp / "cache")
        trust_json_path = tdp / "trust_report.json"

        if keel_dir is not None:
            keel_copy = tdp / "keel"
            copy_keel_sources(keel_dir, keel_copy)
            target_file = keel_copy / "kernel" / "boot.taut"
            cwd = keel_copy
            prod_loc = count_prod_loc([keel_copy / "core", keel_copy / "arch", keel_copy / "kernel"])
            extra = ["--target", "riscv64-unknown-none-elf"]
            source_label = "keel/kernel/boot.taut (rv64)"
        else:
            target_file = tdp / "arch_fixture.taut"
            target_file.write_text(FALLBACK_ARCH_SRC, encoding="utf-8")
            cwd = tdp
            prod_loc = sum(
                1
                for ln in FALLBACK_ARCH_SRC.splitlines()
                if ln.strip() and not ln.strip().startswith("//")
            )
            extra = []
            source_label = "embedded_arch_fixture.taut"

        # 1. Count redundant manual boundary checks (`--warn-redundant-checks` / `W0451`).
        _, out_w, err_w = run_timed(
            [str(taut), "check", str(target_file), *extra, "--warn-redundant-checks"],
            env,
            cwd,
        )
        w0451_hits = len(W0451_RE.findall(out_w + "\n" + err_w))

        # 2. Extract 5-class obligation counts & honest coverage from `--trust-report-json`.
        run_timed(
            [
                str(taut),
                "check",
                str(target_file),
                *extra,
                "--trust-report",
                "--trust-report-json",
                str(trust_json_path),
            ],
            env,
            cwd,
        )
        trust_doc = json.loads(trust_json_path.read_text(encoding="utf-8"))
        obl = trust_doc.get(
            "obligation_classes",
            {
                "safety": 0,
                "functional_contract": 0,
                "state_transition": 0,
                "domain_theorem": 0,
                "translation_validation": 0,
            },
        )
        fcov = trust_doc.get("function_coverage", {})
        traps = trust_doc.get("residual_trap_density", {})
        engines = trust_doc.get("proof_engine_breakdown", {})

        return {
            "status": "ok",
            "source": source_label,
            "prod_loc": prod_loc,
            "w0451_redundant_boundary_checks": w0451_hits,
            "grade": trust_doc.get("grade"),
            "obligation_classes": obl,
            "function_coverage": fcov,
            "residual_traps": traps.get("residual_traps"),
            "eliminated_traps": traps.get("eliminated_traps"),
            "residual_per_kloc": traps.get("residual_per_kloc"),
            "proof_engines": {
                "l0_fast": engines.get("l0_fast_count"),
                "l1_smt": engines.get("l1_smt_count"),
                "kernel_rechecked": engines.get("kernel_rechecked_count"),
                "lean4_certified_contracts": engines.get("lean4_certified_contracts"),
                "domain_theorem_pinned": engines.get("domain_theorem_pinned"),
            },
        }


def format_markdown(results: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append("## Phase 3.0 Formal Performance & Architecture-Reduction Baseline")
    lines.append("")
    lines.append("| Workload | Cold (ms) | Warm (ms) | 1-Line Edit (ms) | Notes |")
    lines.append("|---|---:|---:|---:|---|")

    fib = results["fib"]
    lines.append(
        f"| `fib.taut` (`taut check`) | {fib['cold_median_ms']:.2f} | "
        f"{fib['warm_median_ms']:.2f} | {fib['edit_median_ms']:.2f} | trials={fib['trials']} |"
    )

    keel = results["keel_rv64"]
    if keel.get("status") == "ok":
        fc_e = keel["fn_cache"]["edit"]
        lines.append(
            f"| `keel` RV64 `kernel/boot.taut` | {keel['cold_median_ms']:.2f} | "
            f"{keel['warm_median_ms']:.2f} | {keel['edit_median_ms']:.2f} | "
            f"edit fn_cache=HIT:{fc_e['hits']}/MISS:{fc_e['misses']} |"
        )
    else:
        lines.append(f"| `keel` RV64 `kernel/boot.taut` | - | - | - | skipped ({keel.get('reason')}) |")

    lean = results["inline_lean"]
    if lean.get("status") == "ok":
        lines.append(
            f"| Inline `@verify.lean(by=\"omega\")` (1 fn) | {lean['cold_median_ms']:.2f} | "
            f"{lean['warm_median_ms']:.2f} | {lean['edit_median_ms']:.2f} | trials={lean['trials']} |"
        )
    else:
        lines.append(f"| Inline `@verify.lean` (1 fn) | - | - | - | skipped ({lean.get('reason')}) |")

    arch = results["arch_reduction"]
    obl = arch["obligation_classes"]
    fcov = arch["function_coverage"]
    lines.append("")
    lines.append(f"### Architecture-Reduction Baseline (`{arch['source']}`)")
    lines.append("")
    lines.append(
        f"- **Prod LOC**: {arch['prod_loc']} | **Redundant boundary checks (`W0451`)**: {arch['w0451_redundant_boundary_checks']} | "
        f"**Traps**: {arch['eliminated_traps']} eliminated / {arch['residual_traps']} residual ({arch['residual_per_kloc']} / KLOC)"
    )
    lines.append(
        f"- **5-Class Obligations**: safety={obl.get('safety', 0)}, functional_contract={obl.get('functional_contract', 0)}, "
        f"state_transition={obl.get('state_transition', 0)}, domain_theorem={obl.get('domain_theorem', 0)}, "
        f"translation_validation={obl.get('translation_validation', 0)}"
    )
    if fcov:
        lines.append(
            f"- **Honest Coverage**: postcondition_proved={fcov.get('postcondition_proved', 0)}, "
            f"precondition_only={fcov.get('precondition_only', 0)}, safety_only={fcov.get('safety_only', 0)}, "
            f"domain_theorem_pinned={fcov.get('domain_theorem_pinned', 0)}, unverified={fcov.get('unverified', 0)}"
        )
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Phase 3.0 formal verification performance & architecture-reduction baseline."
    )
    ap.add_argument("--taut", type=str, default=None, help="Path to compiled `taut` binary")
    ap.add_argument("--keel", type=str, default=None, help="Path to `keel` repository (default: ../keel)")
    ap.add_argument("--trials", type=int, default=3, help="Trials per latency workload (default: 3)")
    ap.add_argument("--quick", action="store_true", help="Run 1 trial per workload for fast smoke check")
    ap.add_argument("--json", dest="json_out", type=str, default=None, help="Write structured JSON report to path")
    ap.add_argument(
        "--markdown-stderr",
        action="store_true",
        help="Print compact Markdown table to stderr and pure JSON to stdout",
    )
    args = ap.parse_args()

    trials = 1 if args.quick else max(1, args.trials)
    taut = find_taut_binary(args.taut)
    keel_dir = find_keel_dir(args.keel)

    results: dict[str, Any] = {
        "schema": "taut-phase3-formal-baseline-v1",
        "taut_bin": str(taut),
        "platform": f"{platform.system()}-{platform.machine()}",
        "trials": trials,
        "fib": bench_fib(taut, trials),
        "keel_rv64": bench_keel_rv64(taut, keel_dir, trials),
        "inline_lean": bench_inline_lean(taut, trials),
        "arch_reduction": measure_arch_reduction_baseline(taut, keel_dir),
    }

    json_text = json.dumps(results, indent=2, sort_keys=False)
    md_text = format_markdown(results)

    if args.json_out:
        out_p = Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json_text + "\n", encoding="utf-8")

    if args.markdown_stderr:
        print(md_text, file=sys.stderr)
        print(json_text)
    else:
        print(md_text, file=sys.stderr)
        print(json_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
