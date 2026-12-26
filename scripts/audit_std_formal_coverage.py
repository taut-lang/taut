#!/usr/bin/env python3
"""Permanent regression gate for `std/` formal verification proof coverage.

Enforces fail-closed `--require-full-coverage` (`0 NeedsProofOrSpec`, non-vacuous)
across every certified 100.0% `std/` package and standalone certified module, and
enforces monotonic zero-regression proved-function floors across partially-verifiable
`std/` packages (host-syscall / FFI / unsafe boundaries).

Usage:
    python3 scripts/audit_std_formal_coverage.py --tautc /path/to/tautc [--all] [--json out.json]
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent

# Certified 100.0% `std/` packages (`--require-full-coverage` PASS, 0 NeedsProofOrSpec).
CERTIFIED_100_PACKAGES: List[Tuple[str, int]] = [
    ("std/prelude", 2),
    ("std/net/sse", 3),
    ("std/encoding/csv", 7),
    ("std/encoding/url", 7),
    ("std/math/linalg", 7),
    ("std/random", 10),
    ("std/math/fft", 11),
    ("std/encoding/base64", 13),
    ("std/os/path", 13),
    ("std/math/numerics", 13),
    ("std/regex", 17),
    ("std/math/decimal", 22),
    ("std/encoding/compress", 31),
    ("std/net/http2", 37),
    ("std/math/bigint", 46),
    ("std/time", 58),
    ("std/crypto", 99),
    ("std/math", 147),
]

# Certified 100.0% standalone modules inside multi-file `std/` packages.
CERTIFIED_100_MODULES: List[Tuple[str, int]] = [
    ("std/os/fs/dir_root.taut", 9),
    ("std/net/http/http_async.taut", 11),
    ("std/encoding/json/parser.taut", 12),
    ("std/sync/topology.taut", 12),
    ("std/core/types.taut", 14),
    ("std/testing/sim.taut", 14),
    ("std/net/http/http_server.taut", 15),
    ("std/collections/cyclic_graph.taut", 16),
    ("std/encoding/json/f64_fmt.taut", 18),
    ("std/collections/bitvec.taut", 24),
    ("std/collections/heap.taut", 26),
]

# Non-regression floors `(pkg, min_proved)` for partially-verifiable `std/` packages
# (packages containing OS syscalls, `unsafe` pointer ops, `extern "C"`, or Stage-1 L0 limits).
PACKAGE_PROVED_FLOORS: List[Tuple[str, int]] = [
    ("std/core", 526),
    ("std/collections", 248),
    ("std/net/http", 174),
    ("std/encoding/json", 122),
    ("std/os/fs", 94),
    ("std/os/net", 72),
    ("std/encoding/toml", 58),
    ("std/text", 56),
    ("std/sync", 48),
    ("std/encoding/wire", 46),
    ("std/io", 33),
    ("std/net/async_net", 32),
    ("std/testing", 21),
    ("std/context", 20),
    ("std/freestanding", 17),
    ("std/mem", 17),
    ("std/os/vmem", 16),
    ("std/net/reactor", 16),
    ("std/os/io", 8),
    ("std/os/process", 8),
    ("std/log", 5),
    ("std/os/args", 4),
    ("std/net/ws", 4),
    ("std/encoding/dotenv", 2),
    ("std/encoding/serde", 1),
]

AGGREGATE_MIN_PROVED = 2188
AGGREGATE_MIN_EXACT_CONTRACTS = 1636


def find_tautc(explicit: str | None) -> str:
    if explicit:
        return explicit
    for cand in (
        REPO_ROOT / "target" / "release" / "tautc",
        REPO_ROOT / "target" / "tautc",
    ):
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    which = shutil.which("tautc")
    if which:
        return which
    raise SystemExit(
        "error: could not locate Pure-Taut `tautc` binary; pass `--tautc /path/to/tautc`"
    )


def run_coverage_json(
    tautc: str, std_dir: Path, cache_dir: Path, target: str, require_full: bool
) -> Tuple[int, Dict]:
    cmd = [
        tautc,
        "check",
        "--std",
        str(std_dir),
        "--cache-dir",
        str(cache_dir),
        "--proof-coverage-json",
    ]
    if require_full:
        cmd.append("--require-full-coverage")
    cmd.append(target)
    proc = subprocess.run(cmd, cwd=str(REPO_ROOT), capture_output=True, text=True)
    out = proc.stdout.strip()
    start = out.find("{")
    end = out.rfind("}")
    if start < 0 or end <= start:
        return proc.returncode, {
            "target": target,
            "error": f"no JSON report (rc={proc.returncode}): {proc.stderr.strip()[:300]}",
        }
    return proc.returncode, json.loads(out[start : end + 1])


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tautc", default=None, help="Path to Pure-Taut `tautc` compiler binary")
    ap.add_argument("--std", default=str(REPO_ROOT / "std"), help="Path to `std/` directory")
    ap.add_argument("--cache-dir", default=None, help="Optional persistent verification cache dir")
    ap.add_argument(
        "--all",
        action="store_true",
        help="Also enforce non-regression proved floors across all partially-verifiable `std/` packages",
    )
    ap.add_argument("--json", default=None, help="Optional path to write full JSON summary")
    args = ap.parse_args()

    tautc = find_tautc(args.tautc)
    std_dir = Path(args.std).resolve()

    tmp_cache = None
    if args.cache_dir:
        cache_dir = Path(args.cache_dir).resolve()
        cache_dir.mkdir(parents=True, exist_ok=True)
    else:
        tmp_cache = tempfile.TemporaryDirectory(prefix="taut_std_cov_gate_")
        cache_dir = Path(tmp_cache.name)

    failures: List[str] = []
    report_pkgs: List[Dict] = []
    report_mods: List[Dict] = []

    try:
        print("=== 1. Certified 100.0% `std/` Packages (`--require-full-coverage`) ===")
        cert_tot = 0
        for pkg, min_fns in CERTIFIED_100_PACKAGES:
            rc, data = run_coverage_json(tautc, std_dir, cache_dir, pkg, require_full=True)
            report_pkgs.append(data)
            if "error" in data:
                failures.append(f"{pkg}: {data['error']}")
                print(f"  FAIL  {pkg:<24} {data['error']}")
                continue
            tot = int(data.get("total_fns", 0))
            proved = int(data.get("auto_proved", 0)) + int(data.get("external_lean", 0))
            needs = int(data.get("needs_proof", 0))
            ok = rc == 0 and bool(data.get("full_coverage_ok")) and needs == 0 and tot >= min_fns
            cert_tot += tot
            status = "PASS" if ok else "FAIL"
            print(f"  {status}  {pkg:<24} {proved:>3}/{tot:<3} (100.0% req, needs={needs})")
            if not ok:
                failures.append(
                    f"{pkg}: rc={rc} proved={proved}/{tot} (min_fns={min_fns}) needs={needs}"
                )

        print(f"  -> Certified 100.0% packages: {len(CERTIFIED_100_PACKAGES)} pkgs, {cert_tot} fns")

        print("\n=== 2. Certified 100.0% Standalone `std/` Modules (`--require-full-coverage`) ===")
        for mod, min_fns in CERTIFIED_100_MODULES:
            rc, data = run_coverage_json(tautc, std_dir, cache_dir, mod, require_full=True)
            report_mods.append(data)
            if "error" in data:
                failures.append(f"{mod}: {data['error']}")
                print(f"  FAIL  {mod:<32} {data['error']}")
                continue
            tot = int(data.get("total_fns", 0))
            proved = int(data.get("auto_proved", 0)) + int(data.get("external_lean", 0))
            needs = int(data.get("needs_proof", 0))
            ok = rc == 0 and bool(data.get("full_coverage_ok")) and needs == 0 and tot >= min_fns
            status = "PASS" if ok else "FAIL"
            print(f"  {status}  {mod:<32} {proved:>3}/{tot:<3} (100.0% req, needs={needs})")
            if not ok:
                failures.append(
                    f"{mod}: rc={rc} proved={proved}/{tot} (min_fns={min_fns}) needs={needs}"
                )

        agg = collections.Counter()
        if args.all:
            print("\n=== 3. Partially-Verifiable `std/` Package Non-Regression Floors ===")
            # Tally certified 100% packages first (excluding sub-packages already counted inside `std/math`?
            # Note: `tautc check std/math` includes subpackages if nested or only direct files depending on loader;
            # match the exact per-package inventory from `std_baseline.json` / `std_after.json`).
            for d in report_pkgs:
                for k in ("total_fns", "auto_proved", "external_lean", "needs_proof", "exact_auto_contracts"):
                    agg[k] += int(d.get(k, 0))

            for pkg, min_proved in PACKAGE_PROVED_FLOORS:
                rc, data = run_coverage_json(tautc, std_dir, cache_dir, pkg, require_full=False)
                report_pkgs.append(data)
                if "error" in data:
                    failures.append(f"{pkg}: {data['error']}")
                    print(f"  FAIL  {pkg:<24} {data['error']}")
                    continue
                tot = int(data.get("total_fns", 0))
                proved = int(data.get("auto_proved", 0)) + int(data.get("external_lean", 0))
                needs = int(data.get("needs_proof", 0))
                pct = (100.0 * proved / tot) if tot else 0.0
                ok = proved >= min_proved
                status = "PASS" if ok else "FAIL"
                print(
                    f"  {status}  {pkg:<24} {proved:>3}/{tot:<3} ({pct:5.1f}%, floor>={min_proved})"
                )
                if not ok:
                    failures.append(f"{pkg}: proved={proved} < floor {min_proved}")
                for k in ("total_fns", "auto_proved", "external_lean", "needs_proof", "exact_auto_contracts"):
                    agg[k] += int(data.get(k, 0))

            agg_proved = agg["auto_proved"] + agg["external_lean"]
            agg_exact = agg["exact_auto_contracts"]
            print(
                f"\n  -> Aggregate across checked packages: {agg_proved}/{agg['total_fns']} "
                f"({100.0 * agg_proved / max(agg['total_fns'], 1):.2f}%), "
                f"exact_auto_contracts={agg_exact}"
            )
            if agg_proved < AGGREGATE_MIN_PROVED:
                failures.append(
                    f"aggregate proved {agg_proved} < floor {AGGREGATE_MIN_PROVED}"
                )
            if agg_exact < AGGREGATE_MIN_EXACT_CONTRACTS:
                failures.append(
                    f"aggregate exact_auto_contracts {agg_exact} < floor {AGGREGATE_MIN_EXACT_CONTRACTS}"
                )

        if args.json:
            Path(args.json).write_text(
                json.dumps(
                    {
                        "certified_100_packages": report_pkgs[: len(CERTIFIED_100_PACKAGES)],
                        "certified_100_modules": report_mods,
                        "all_packages": report_pkgs,
                        "aggregate": dict(agg),
                        "failures": failures,
                    },
                    indent=2,
                )
                + "\n"
            )
    finally:
        if tmp_cache is not None:
            tmp_cache.cleanup()

    if failures:
        print(f"\nFAIL: {len(failures)} formal coverage gate failure(s):")
        for f in failures:
            print(f"  - {f}")
        return 1

    print("\nPASS: all `std/` formal verification coverage gates satisfied.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
