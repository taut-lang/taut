#!/usr/bin/env python3
"""Run the 6-encoder x 122-mutation AArch64 verification sensitivity benchmark.

Extracted from the 2026-12-13 empirical study (docs/research/2026-12-13-taut-verification-study/,
Section 09) to permanently gate Taut's bitfield contract refutation precision and concrete
counterexample generation across `fixed_bit` (66), `reg` (40), and `bool` (16) mutations.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def classify_result(taut_bin: str, path: Path, use_mir_verify: bool) -> dict:
    cmd = [taut_bin, "check", "--json", "--strict-overflow"]
    if use_mir_verify:
        cmd.append("--mir-verify")
    cmd.append(str(path))
    env = os.environ.copy()
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env)
    raw = proc.stdout.strip()
    try:
        data = json.loads(raw)
    except Exception:
        return {
            "status": "error",
            "has_counterexample": False,
            "counterexample": {},
            "codes": [],
            "stderr": proc.stderr[:300],
        }
    if data.get("ok") is True and not data.get("diagnostics"):
        return {
            "status": "passed",
            "has_counterexample": False,
            "counterexample": {},
            "codes": [],
        }
    diags = data.get("diagnostics", [])
    codes = [d.get("code", "") for d in diags]
    refuted_diags = [
        d
        for d in diags
        if d.get("code") == "V1004"
        or any("verdict: refuted" in n for n in d.get("notes", []))
    ]
    if refuted_diags:
        ce = {}
        for d in refuted_diags:
            if d.get("counterexample"):
                ce = d["counterexample"]
                break
        return {
            "status": "refuted",
            "has_counterexample": bool(ce),
            "counterexample": ce,
            "codes": codes,
        }
    return {
        "status": "undetermined",
        "has_counterexample": False,
        "counterexample": {},
        "codes": codes,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Run AArch64 6-encoder x 122-mutation benchmark")
    ap.add_argument(
        "--taut",
        default=str(ROOT.parents[2] / "target" / "release" / "taut"),
        help="Path to taut binary",
    )
    ap.add_argument(
        "--suite",
        choices=["strengthened", "original"],
        default="strengthened",
        help="Specification suite to run",
    )
    ap.add_argument("--jobs", type=int, default=4, help="Parallel worker threads")
    ap.add_argument("--no-mir-verify", action="store_true", help="Omit --mir-verify flag")
    args = ap.parse_args()

    taut_bin = args.taut
    if not Path(taut_bin).is_file():
        print(f"error: taut binary not found at {taut_bin}", file=sys.stderr)
        return 2

    suite_dir = ROOT / args.suite
    baselines = sorted(suite_dir.glob("*__baseline.taut"))
    rows = list(csv.DictReader((ROOT / "cases.csv").open(encoding="utf-8")))

    t0 = time.monotonic()
    use_mir = not args.no_mir_verify

    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        base_futs = [(p, pool.submit(classify_result, taut_bin, p, use_mir)) for p in baselines]
        mut_futs = [
            (r, pool.submit(classify_result, taut_bin, suite_dir / f"{r['id']}.taut", use_mir))
            for r in rows
        ]
        base_results = [(p.name, f.result()) for p, f in base_futs]
        mut_results = [(r, f.result()) for r, f in mut_futs]

    elapsed = time.monotonic() - t0
    base_passed = sum(1 for _, res in base_results if res["status"] == "passed")

    buckets = {k: {"count": 0, "passed": 0, "refuted": 0, "refuted_ce": 0, "undetermined": 0, "error": 0}
               for k in ["fixed_bit", "reg", "bool", "all"]}
    undetermined_ids = []
    passed_mut_ids = []
    for row, res in mut_results:
        kind = row["kind"]
        st = res["status"]
        for key in (kind, "all"):
            buckets[key]["count"] += 1
            buckets[key][st] += 1
            if st == "refuted" and res["has_counterexample"]:
                buckets[key]["refuted_ce"] += 1
        if st == "undetermined":
            undetermined_ids.append(row["id"])
        elif st == "passed":
            passed_mut_ids.append(row["id"])

    print(f"Suite: {args.suite} (mir_verify={use_mir}) in {elapsed:.2f}s")
    print(f"Baselines: {base_passed}/{len(base_results)} passed")
    print(f"{'Kind':<12} {'Total':>6} {'Pass':>6} {'Refuted':>8} {'w/ CE':>7} {'Unknown':>8} {'Error':>6}")
    for key in ["fixed_bit", "reg", "bool", "all"]:
        b = buckets[key]
        print(
            f"{key:<12} {b['count']:>6} {b['passed']:>6} {b['refuted']:>8} "
            f"{b['refuted_ce']:>7} {b['undetermined']:>8} {b['error']:>6}"
        )
    if undetermined_ids:
        print(f"Undetermined ({len(undetermined_ids)}): {undetermined_ids[:10]}")
    if passed_mut_ids:
        print(f"Passed mutations ({len(passed_mut_ids)}): {passed_mut_ids[:10]}")

    if args.suite == "strengthened":
        ok = (
            base_passed == len(base_results)
            and buckets["all"]["passed"] == 0
            and buckets["all"]["undetermined"] == 0
            and buckets["all"]["error"] == 0
            and buckets["all"]["refuted"] == len(rows)
        )
        return 0 if ok else 1
    return 0 if base_passed == len(base_results) and buckets["all"]["error"] == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
