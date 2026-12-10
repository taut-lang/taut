#!/usr/bin/env python3
"""Mariposa-Style Verification Stability Auditor for Taut (D-28).

Implements a clean-room perturbation harness following the Mariposa methodology
(Zhou et al., SOSP 2023) to detect SMT "butterfly effects" across:
  1. Z3 `:smt.random_seed` sweeps (via `TAUT_SMT_SEED=<seed>`)
  2. Semantic-preserving `requires` clause reordering
  3. Semantic-preserving identifier alpha-renaming of function parameters

Every benchmark task is classified as:
  - STABLE_PASS:   100% of perturbations verify cleanly
  - STABLE_FAIL:   0% of perturbations verify
  - UNSTABLE:      mixed PASS/FAIL across equivalent perturbations (butterfly effect!)

Usage:
  python3 scripts/audit_mariposa_stability.py
  python3 scripts/audit_mariposa_stability.py --seeds 42,101,2026,7919,99991
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
CORPUS_DIR = ROOT / "benchmarks" / "verification"
MANIFEST_PATH = CORPUS_DIR / "manifest.json"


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


def perturb_reorder_requires(src: str) -> str:
    """Reverse contiguous `requires ...` blocks (semantically equivalent conjunction)."""
    lines = src.splitlines(keepends=True)
    out: list[str] = []
    i = 0
    while i < len(lines):
        if re.match(r"^\s*requires\s+", lines[i]):
            j = i
            while j < len(lines) and re.match(r"^\s*requires\s+", lines[j]):
                j += 1
            block = lines[i:j]
            if len(block) >= 2:
                block = list(reversed(block))
            out.extend(block)
            i = j
        else:
            out.append(lines[i])
            i += 1
    return "".join(out)


def perturb_reorder_ensures(src: str) -> str:
    """Reverse contiguous `ensures ...` blocks (semantically equivalent conjunction)."""
    lines = src.splitlines(keepends=True)
    out: list[str] = []
    i = 0
    while i < len(lines):
        if re.match(r"^\s*ensures\s+", lines[i]):
            j = i
            while j < len(lines) and re.match(r"^\s*ensures\s+", lines[j]):
                j += 1
            block = lines[i:j]
            if len(block) >= 2:
                block = list(reversed(block))
            out.extend(block)
            i = j
        else:
            out.append(lines[i])
            i += 1
    return "".join(out)


def perturb_alpha_rename_first_fn_params(src: str) -> str:
    """Alpha-rename simple standalone `pub pure fn` parameter identifiers outside field/string contexts."""
    # Only rename top-level `pub pure fn name(p1 T1, p2 T2)` without `self`, `comptime`, or record fields colliding
    m = re.search(
        r"(^pub\s+pure\s+fn\s+[a-zA-Z_]\w*\s*\()([^()\n]+)(\))",
        src,
        flags=re.MULTILINE,
    )
    if not m or "comptime" in src or "unquote" in src:
        return src
    params_raw = m.group(2)
    if "where" in params_raw or "self" in params_raw:
        return src
    # Collect parameter names from `name Type` pairs
    renames: dict[str, str] = {}
    for idx, part in enumerate(params_raw.split(",")):
        toks = part.strip().split()
        if not toks:
            continue
        pname = toks[1] if toks[0] == "inout" and len(toks) >= 3 else toks[0]
        if re.match(r"^[a-z][a-z0-9_]*$", pname) and pname not in ("self", "result", "in", "as"):
            # Skip if this identifier also appears as a `.field` or `field =` in the file
            if re.search(rf"\.{re.escape(pname)}\b|\b{re.escape(pname)}\s*=(?!=)", src):
                continue
            renames[pname] = f"mp_{idx}_{pname}"
    if not renames:
        return src
    # Restrict renaming strictly to the span of the first matched function (signature + body)
    fn_start = m.start()
    brace_pos = src.find("{", m.end())
    if brace_pos < 0:
        return src
    depth = 0
    fn_end = brace_pos
    for pos in range(brace_pos, len(src)):
        ch = src[pos]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                fn_end = pos + 1
                break
    fn_slice = src[fn_start:fn_end]
    # Replace word-bounded identifiers not preceded by `.` and not inside quotes
    parts = re.split(r'("(?:\\.|[^"\\])*")', fn_slice)
    for k in range(0, len(parts), 2):
        seg = parts[k]
        for old, new in renames.items():
            seg = re.sub(rf"(?<!\.)\b{re.escape(old)}\b", new, seg)
        parts[k] = seg
    return src[:fn_start] + "".join(parts) + src[fn_end:]


def run_check(taut_bin: Path, fpath: Path, seed: int) -> tuple[bool, float, str]:
    env = os.environ.copy()
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"
    env["TAUT_SMT_SEED"] = str(seed)
    t0 = time.perf_counter()
    p = subprocess.run(
        [str(taut_bin), "check", "--strict-overflow", str(fpath)],
        cwd=ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    ms = (time.perf_counter() - t0) * 1000.0
    return (p.returncode == 0), ms, (p.stdout + p.stderr).strip()


def main() -> int:
    ap = argparse.ArgumentParser(description="Mariposa-style verification stability auditor.")
    ap.add_argument("--taut-bin", default=None, help="Path to taut binary")
    ap.add_argument("--seeds", default="42,101,2026,7919,99991", help="Comma-separated Z3 seeds")
    ap.add_argument("--json-out", default=None, help="Optional JSON report path")
    args = ap.parse_args()

    taut_bin = find_taut_bin(args.taut_bin)
    seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
    if len(seeds) < 3:
        print("ERROR: provide at least 3 seeds for Mariposa stability auditing", file=sys.stderr)
        return 2

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    tasks = [t for t in manifest["tasks"] if t.get("mariposa") and t["expected"] == "SAFE"]

    stable_pass = 0
    stable_fail = 0
    unstable = 0
    report_rows: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="taut_mariposa_") as td:
        tmp = Path(td)
        for task in tasks:
            fpath = CORPUS_DIR / task["path"]
            orig_src = fpath.read_text(encoding="utf-8")

            variants: list[tuple[str, str, int]] = [
                ("baseline", orig_src, seeds[0]),
                (f"seed_{seeds[1]}", orig_src, seeds[1]),
                (f"seed_{seeds[2]}", orig_src, seeds[2]),
                ("reorder_clauses", perturb_reorder_ensures(perturb_reorder_requires(orig_src)), seeds[-1]),
                ("alpha_rename", perturb_alpha_rename_first_fn_params(orig_src), seeds[min(3, len(seeds) - 1)]),
            ]

            outcomes: list[bool] = []
            times: list[float] = []
            fail_notes: list[str] = []
            for label, vsrc, seed in variants:
                vpath = tmp / f"{task['id']}_{label}.taut"
                vpath.write_text(vsrc, encoding="utf-8")
                ok, ms, out = run_check(taut_bin, vpath, seed)
                outcomes.append(ok)
                times.append(ms)
                if not ok:
                    fail_notes.append(f"{label}(seed={seed}): {out[-220:]}")

            if all(outcomes):
                cls = "STABLE_PASS"
                stable_pass += 1
            elif not any(outcomes):
                cls = "STABLE_FAIL"
                stable_fail += 1
            else:
                cls = "UNSTABLE"
                unstable += 1

            spread = round(max(times) / max(min(times), 0.1), 2)
            report_rows.append({
                "id": task["id"],
                "track": task["track"],
                "classification": cls,
                "passed": sum(1 for o in outcomes if o),
                "total_perturbations": len(outcomes),
                "min_ms": round(min(times), 1),
                "max_ms": round(max(times), 1),
                "spread_ratio": spread,
            })
            if cls != "STABLE_PASS":
                print(
                    f"  [{cls}] {task['id']} ({task['path']}): {sum(outcomes)}/{len(outcomes)} passed\n"
                    + "\n".join(f"    - {n}" for n in fail_notes),
                    file=sys.stderr,
                )

    total = len(tasks)
    stability_pct = (100.0 * stable_pass / total) if total else 100.0
    print(
        f"Mariposa Verification Stability Audit ({total} tasks × 5 perturbations = {total * 5} runs): "
        f"STABLE_PASS={stable_pass}/{total} ({stability_pct:.1f}%) | "
        f"UNSTABLE={unstable} | STABLE_FAIL={stable_fail}"
    )

    if args.json_out:
        Path(args.json_out).write_text(
            json.dumps(
                {
                    "schema": "taut-mariposa-stability-v1",
                    "seeds": seeds,
                    "total_tasks": total,
                    "stable_pass": stable_pass,
                    "unstable": unstable,
                    "stable_fail": stable_fail,
                    "stability_pct": round(stability_pct, 2),
                    "tasks": report_rows,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )

    return 0 if (unstable == 0 and stable_fail == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
