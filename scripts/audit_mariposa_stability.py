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
import concurrent.futures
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


def resolve_jobs(explicit: int | None, default_cap: int = 8) -> int:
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


def run_check(
    taut_bin: Path,
    fpath: Path,
    seed: int,
    tmp_dir: Path | None = None,
    cache_dir: Path | None = None,
) -> tuple[bool, float, str]:
    env = os.environ.copy()
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"
    env["TAUT_SMT_SEED"] = str(seed)
    if cache_dir is not None:
        env["TAUT_CACHE_DIR"] = str(cache_dir)
    if tmp_dir is not None:
        env["TMPDIR"] = str(tmp_dir)
        if os.name == "nt":
            env["TEMP"] = str(tmp_dir)
            env["TMP"] = str(tmp_dir)
    t0 = time.perf_counter()
    p = subprocess.run(
        [str(taut_bin), "check", "--allow-partial-coverage", str(fpath)],
        cwd=ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    ms = (time.perf_counter() - t0) * 1000.0
    return (p.returncode == 0), ms, (p.stdout + p.stderr).strip()


def _audit_task(
    idx: int,
    task: dict[str, Any],
    taut_bin: Path,
    seeds: list[int],
) -> tuple[int, dict[str, Any], str, list[str], dict[str, Any]]:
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
    with tempfile.TemporaryDirectory(prefix=f"taut_mariposa_{idx}_") as td:
        tmp = Path(td)
        work_tmp = tmp / "tmp"
        cache_dir = tmp / "cache"
        work_tmp.mkdir(parents=True, exist_ok=True)
        cache_dir.mkdir(parents=True, exist_ok=True)
        for label, vsrc, seed in variants:
            vpath = tmp / f"{task['id']}_{label}.taut"
            vpath.write_text(vsrc, encoding="utf-8")
            ok, ms, out = run_check(taut_bin, vpath, seed, tmp_dir=work_tmp, cache_dir=cache_dir)
            outcomes.append(ok)
            times.append(ms)
            if not ok:
                fail_notes.append(f"{label}(seed={seed}): {out[-220:]}")

    if all(outcomes):
        cls = "STABLE_PASS"
    elif not any(outcomes):
        cls = "STABLE_UNSUPPORTED"
    else:
        cls = "UNSTABLE"

    spread = round(max(times) / max(min(times), 0.1), 2)
    row = {
        "id": task["id"],
        "track": task["track"],
        "classification": cls,
        "passed": sum(1 for o in outcomes if o),
        "total_perturbations": len(outcomes),
        "min_ms": round(min(times), 1),
        "max_ms": round(max(times), 1),
        "spread_ratio": spread,
    }
    return idx, row, cls, fail_notes, task


def main() -> int:
    ap = argparse.ArgumentParser(description="Mariposa-style verification stability auditor.")
    ap.add_argument("--taut-bin", default=None, help="Path to taut binary")
    ap.add_argument("--seeds", default="42,101,2026,7919,99991", help="Comma-separated Z3 seeds")
    ap.add_argument("--json-out", default=None, help="Optional JSON report path")
    ap.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="Parallel worker count (default: TAUT_AUDIT_JOBS or min(cpu_count, 8))",
    )
    args = ap.parse_args()

    taut_bin = find_taut_bin(args.taut_bin)
    jobs = resolve_jobs(args.jobs, default_cap=8)
    seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
    if len(seeds) < 3:
        print("ERROR: provide at least 3 seeds for Mariposa stability auditing", file=sys.stderr)
        return 2

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    tasks = [t for t in manifest["tasks"] if t.get("mariposa") and t["expected"] == "SAFE"]

    if jobs == 1 or len(tasks) <= 1:
        results = [_audit_task(idx, task, taut_bin, seeds) for idx, task in enumerate(tasks)]
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = [pool.submit(_audit_task, idx, task, taut_bin, seeds) for idx, task in enumerate(tasks)]
            results = [f.result() for f in futs]
        results.sort(key=lambda item: item[0])

    stable_pass = 0
    stable_unsupported = 0
    unstable = 0
    report_rows: list[dict[str, Any]] = []

    for _idx, row, cls, fail_notes, task in results:
        if cls == "STABLE_PASS":
            stable_pass += 1
        elif cls == "STABLE_UNSUPPORTED":
            stable_unsupported += 1
        else:
            unstable += 1
        report_rows.append(row)
        if cls == "UNSTABLE":
            print(
                f"  [{cls}] {task['id']} ({task['path']}): {row['passed']}/{row['total_perturbations']} passed\n"
                + "\n".join(f"    - {n}" for n in fail_notes),
                file=sys.stderr,
            )

    total = len(tasks)
    deterministic = stable_pass + stable_unsupported
    stability_pct = (100.0 * deterministic / total) if total else 100.0
    print(
        f"Mariposa Verification Stability Audit ({total} tasks × 5 perturbations = {total * 5} runs): "
        f"DETERMINISTIC={deterministic}/{total} ({stability_pct:.1f}%) | "
        f"STABLE_PASS={stable_pass} | STABLE_UNSUPPORTED={stable_unsupported} | UNSTABLE={unstable}"
    )

    if args.json_out:
        Path(args.json_out).write_text(
            json.dumps(
                {
                    "schema": "taut-mariposa-stability-v1",
                    "seeds": seeds,
                    "total_tasks": total,
                    "stable_pass": stable_pass,
                    "stable_unsupported": stable_unsupported,
                    "unstable": unstable,
                    "stability_pct": round(stability_pct, 2),
                    "tasks": report_rows,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )

    min_pass = min(30, total)
    if unstable > 0 or stable_pass < min_pass:
        print(
            f"FAIL: unstable={unstable} (must be 0), stable_pass={stable_pass} (min required {min_pass})",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
