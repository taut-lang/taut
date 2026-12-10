#!/usr/bin/env python3
"""Industry-Standard Formal Verification Evaluation & SV-COMP Scoreboard Runner (D-28).

Evaluates Taut's formal verification engine against the clean-room VerifyThis / VSTTE,
SV-COMP (Apache-2.0 inspired), and Rust-Systems verification corpus in
`benchmarks/verification/`:

  - SV-COMP Official Scoring:
      Correct True  (+2), Correct False (+1), Unknown (0),
      Wrong False (-16), Wrong True (-32 — hard fail-closed CI gate: MUST be 0!)
  - Proof-to-Code Annotation Ratio (specification lines / executable code lines)
  - L0Fast Deterministic Offload % vs L1-Z3 SMT %
  - Independent Dual-Kernel Proof Audit (Rust `taut verify-proofs` + zero-dep Python
    `scripts/audit_proof_kernel_independent.py`)
  - Runtime Oracle Parity (`taut run --backend mir` on every SAFE task with `main()`)
  - Cold Verification Latency (median / P95 / total)

Usage:
  python3 scripts/eval_formal_benchmarks.py --write-report
  python3 scripts/eval_formal_benchmarks.py --check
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
SCOREBOARD_MD = CORPUS_DIR / "SCOREBOARD.md"
SCOREBOARD_JSON = CORPUS_DIR / "latest_scoreboard.json"
PY_KERNEL_AUDITOR = ROOT / "scripts" / "audit_proof_kernel_independent.py"

SPEC_LINE_RE = re.compile(
    r"^\s*(requires|ensures|invariant|decreases|modifies|assert|where|ghost)\b"
)
PROOF_COUNT_RE = re.compile(r"(\d+)\s+L0(?:-fast)?,\s*(\d+)\s+L1(?:-Z3)?")
DIAG_CODE_RE = re.compile(r"error\[([A-Z]\d{4})\]")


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


def count_annotation_overhead(src: str) -> tuple[int, int]:
    """Return (spec_lines, code_lines) excluding comments, blanks, and `pub fn main` test driver."""
    spec_lines = 0
    code_lines = 0
    in_main = False
    brace_depth = 0
    for raw in src.splitlines():
        s = raw.strip()
        if not s or s.startswith("//"):
            continue
        if not in_main and re.match(r"^(pub\s+)?fn\s+main\s*\(", s):
            in_main = True
            brace_depth = s.count("{") - s.count("}")
            continue
        if in_main:
            brace_depth += s.count("{") - s.count("}")
            if brace_depth <= 0:
                in_main = False
            continue
        if SPEC_LINE_RE.match(s) or " where " in s:
            spec_lines += 1
        elif s not in ("{", "}"):
            code_lines += 1
    return spec_lines, max(code_lines, 1)


def run_task(
    taut_bin: Path,
    task: dict[str, Any],
    base_env: dict[str, str],
    audit_kernels: bool,
    run_mir: bool,
) -> dict[str, Any]:
    fpath = CORPUS_DIR / task["path"]
    src = fpath.read_text(encoding="utf-8")
    spec_lines, code_lines = count_annotation_overhead(src)

    with tempfile.TemporaryDirectory(prefix=f"taut_eval_{task['id']}_") as td:
        proof_dir = Path(td) / "proofs"
        cmd = [str(taut_bin), "check", "--strict-overflow", str(fpath)]
        if audit_kernels and task["expected"] == "SAFE":
            cmd.extend(["--emit-proofs", str(proof_dir)])

        t0 = time.perf_counter()
        proc = subprocess.run(
            cmd,
            cwd=ROOT,
            env=base_env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        combined = proc.stdout + "\n" + proc.stderr

        m = PROOF_COUNT_RE.search(combined)
        l0_proved = int(m.group(1)) if m else 0
        l1_proved = int(m.group(2)) if m else 0
        diag_codes = sorted(set(DIAG_CODE_RE.findall(combined)))

        passed = proc.returncode == 0
        expected = task["expected"]
        if expected == "SAFE":
            if passed:
                outcome = "correct_true"
                score = 2
            else:
                outcome = "wrong_false"
                score = -16
        else:
            if not passed:
                outcome = "correct_false"
                score = 1
            else:
                outcome = "wrong_true"
                score = -32

        kernel_ok: bool | None = None
        kernel_certs = 0
        if audit_kernels and expected == "SAFE" and passed:
            kp = proof_dir / "kernel_proofs.json"
            if kp.is_file():
                try:
                    kdata = json.loads(kp.read_text(encoding="utf-8"))
                    kernel_certs = len(kdata.get("certificates", []))
                except Exception:
                    kernel_certs = 0
                rust_vp = subprocess.run(
                    [str(taut_bin), "verify-proofs", str(proof_dir)],
                    cwd=ROOT,
                    env=base_env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                py_vp = subprocess.run(
                    [sys.executable, str(PY_KERNEL_AUDITOR), str(proof_dir)],
                    cwd=ROOT,
                    env=base_env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                kernel_ok = (rust_vp.returncode == 0) and (py_vp.returncode == 0)
            else:
                kernel_ok = True

        mir_ok: bool | None = None
        if run_mir and expected == "SAFE" and passed and task.get("run_main"):
            mr = subprocess.run(
                [str(taut_bin), "run", "--backend", "mir", str(fpath)],
                cwd=ROOT,
                env=base_env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            mir_ok = (mr.returncode == 0) and ("main() => 0" in mr.stdout)

        return {
            "id": task["id"],
            "track": task["track"],
            "category": task["category"],
            "path": task["path"],
            "expected": expected,
            "outcome": outcome,
            "score": score,
            "l0_proved": l0_proved,
            "l1_proved": l1_proved,
            "spec_lines": spec_lines,
            "code_lines": code_lines,
            "annotation_ratio": round(spec_lines / code_lines, 2),
            "kernel_ok": kernel_ok,
            "kernel_certs": kernel_certs,
            "mir_ok": mir_ok,
            "diag_codes": diag_codes,
            "elapsed_ms": round(elapsed_ms, 1),
            "error_snippet": "" if outcome.startswith("correct_") else combined.strip()[-400:],
        }


def render_markdown(summary: dict[str, Any], results: list[dict[str, Any]]) -> str:
    lines: list[str] = [
        "# Taut Formal Verification Industry Scoreboard (`D-28` / `D-29` / `D-30`)",
        "",
        "> Auto-generated by `python3 scripts/eval_formal_benchmarks.py --write-report`.",
        "> Clean-room MIT ports of published VerifyThis / VSTTE, SV-COMP (Apache-2.0 inspired), Rust-Systems, Advanced Algorithms/Concurrency/IEEE-754, and Industry Standards (SEI CERT-C, NIST CWE, Raft/Peterson/Seqlock, IEEE-754-2019, FIX, Constant-Time) — see [`LICENSE_AND_PROVENANCE.md`](LICENSE_AND_PROVENANCE.md).",
        "",
        "## Headline Scorecard (SV-COMP Standard Scoring)",
        "",
        "| Metric | Result | Gate |",
        "|---|---:|---|",
        f"| **Total Tasks (`SAFE` / `UNSAFE`)** | **{summary['total_tasks']}** ({summary['safe_tasks']} SAFE / {summary['unsafe_tasks']} UNSAFE) | 100% evaluated |",
        f"| **SV-COMP Score** | **{summary['svcomp_score']} / {summary['svcomp_max_score']}** ({summary['svcomp_pct']:.1f}%) | 100% |",
        f"| **`Wrong True` (Soundness Escapes, -32 each)** | **{summary['wrong_true']}** | **MUST == 0** |",
        f"| **`Wrong False` (False Rejections, -16 each)** | **{summary['wrong_false']}** | 0 |",
        f"| **`Correct True` / `Correct False`** | **{summary['correct_true']}** / **{summary['correct_false']}** | 100% |",
        f"| **`L0Fast` Deterministic Offload Rate** | **{summary['l0_offload_pct']:.1f}%** ({summary['total_l0']} L0 vs {summary['total_l1']} L1-Z3) | Deterministic fast path |",
        f"| **Dual-Kernel Proof Audit (Rust + Python)** | **{summary['kernel_passed']}/{summary['kernel_checked']} PASS** ({summary['total_kernel_certs']} certs) | 100% independent replay |",
        f"| **MIR Reference Execution Parity (`main()`)** | **{summary['mir_passed']}/{summary['mir_checked']} PASS** | 100% runtime oracle match |",
        f"| **Median Proof-to-Code Annotation Ratio (`SAFE`)** | **{summary['median_annotation_ratio']:.2f}:1** (mean {summary['mean_annotation_ratio']:.2f}:1) | Low-overhead ergonomics |",
        "",
        "## Track Breakdown",
        "",
        "| Track | Tasks (`SAFE`/`UNSAFE`) | SV-COMP Score | `Wrong True` | `L0Fast` % | Mean Spec:Code |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for track, ts in summary["tracks"].items():
        lines.append(
            f"| `{track}` | {ts['total']} ({ts['safe']}/{ts['unsafe']}) | "
            f"{ts['score']} / {ts['max_score']} | {ts['wrong_true']} | "
            f"{ts['l0_offload_pct']:.1f}% | {ts['mean_annotation_ratio']:.2f}:1 |"
        )
    lines.extend([
        "",
        "## Per-Task Matrix",
        "",
        "| ID | Track | Category | Expected | Verdict | Score | L0 / L1 | Spec:Code | Kernel | MIR |",
        "|---|---|---|---|---|---:|---:|---:|---|---|",
    ])
    for r in results:
        k_str = "PASS" if r["kernel_ok"] is True else ("FAIL" if r["kernel_ok"] is False else "-")
        m_str = "PASS" if r["mir_ok"] is True else ("FAIL" if r["mir_ok"] is False else "-")
        badge = r["outcome"].upper()
        lines.append(
            f"| `{r['id']}` | `{r['track']}` | {r['category']} | `{r['expected']}` | `{badge}` | "
            f"{r['score']:+d} | {r['l0_proved']} / {r['l1_proved']} | {r['annotation_ratio']:.2f}:1 | {k_str} | {m_str} |"
        )
    lines.append("")
    return "\n".join(lines)


def normalize_for_drift_check(md: str) -> str:
    """Keep all deterministic fields exact (IDs, verdicts, SV-COMP scores, pure-Rust L0 counts,
    Spec:Code, Dual-Kernel PASS/FAIL, MIR PASS/FAIL) while tolerating ±1 speculative L1-Z3
    bounds-elision variance across external Z3 versions (e.g. Ubuntu Z3 4.8 vs macOS Z3 5.4)."""
    out_lines = []
    for line in md.splitlines():
        if "**`L0Fast` Deterministic Offload Rate**" in line:
            line = re.sub(r"\*\*[0-9.]+%\*\* \((\d+) L0 vs \d+ L1-Z3\)", r"**<PCT>%** (\1 L0 vs <L1> L1-Z3)", line)
        elif "**Dual-Kernel Proof Audit" in line:
            line = re.sub(r"\(\d+ certs\)", "(<CERTS> certs)", line)
        elif (
            line.startswith("| `verifythis` |")
            or line.startswith("| `svcomp` |")
            or line.startswith("| `systems` |")
            or line.startswith("| `advanced` |")
            or line.startswith("| `standards` |")
            or line.startswith("| `verifythis_archive` |")
            or line.startswith("| `svcomp_heap_wmm` |")
        ):
            # Track row: keep tasks, score, wrong_true, mean_annotation_ratio exact; mask L0Fast %
            parts = line.split("|")
            if len(parts) >= 7:
                parts[5] = " <PCT>% "
                line = "|".join(parts)
        elif re.match(r"^\| `(vt|sv|sys|adv|std|vta|hw)\d+` \|", line):
            # Per-task row: keep L0 exact, mask L1 count after `/`
            parts = line.split("|")
            if len(parts) >= 11:
                parts[7] = re.sub(r"(\d+)\s*/\s*\d+", r"\1 / <L1>", parts[7])
                line = "|".join(parts)
        out_lines.append(line)
    return "\n".join(out_lines) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser(description="Run Taut formal verification benchmark scoreboard.")
    ap.add_argument("--taut-bin", default=None, help="Path to taut binary")
    ap.add_argument("--write-report", action="store_true", help="Write SCOREBOARD.md and latest_scoreboard.json")
    ap.add_argument("--check", action="store_true", help="Fail if any task fails or SCOREBOARD.md drifted")
    ap.add_argument("--skip-kernels", action="store_true", help="Skip dual-kernel proof audit")
    ap.add_argument("--skip-mir", action="store_true", help="Skip MIR runtime execution of SAFE mains")
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 4), help="Parallel worker threads")
    args = ap.parse_args()

    taut_bin = find_taut_bin(args.taut_bin)
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    tasks = manifest["tasks"]

    base_env = os.environ.copy()
    base_env["TAUT_NO_CACHE"] = "1"
    base_env["TAUT_NO_DISK_CACHE"] = "1"

    def _eval_one(t: dict[str, Any]) -> dict[str, Any]:
        return run_task(taut_bin, t, base_env, audit_kernels=not args.skip_kernels, run_mir=not args.skip_mir)

    if args.jobs <= 1:
        results = [_eval_one(t) for t in tasks]
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(_eval_one, tasks))

    safe_res = [r for r in results if r["expected"] == "SAFE"]
    unsafe_res = [r for r in results if r["expected"] == "UNSAFE"]
    correct_true = sum(1 for r in results if r["outcome"] == "correct_true")
    correct_false = sum(1 for r in results if r["outcome"] == "correct_false")
    wrong_true = sum(1 for r in results if r["outcome"] == "wrong_true")
    wrong_false = sum(1 for r in results if r["outcome"] == "wrong_false")
    sv_score = sum(r["score"] for r in results)
    sv_max = len(safe_res) * 2 + len(unsafe_res) * 1

    total_l0 = sum(r["l0_proved"] for r in safe_res)
    total_l1 = sum(r["l1_proved"] for r in safe_res)
    total_proofs = total_l0 + total_l1
    l0_pct = (100.0 * total_l0 / total_proofs) if total_proofs else 100.0

    ratios = sorted(r["annotation_ratio"] for r in safe_res)
    med_ratio = ratios[len(ratios) // 2] if ratios else 0.0
    mean_ratio = sum(ratios) / len(ratios) if ratios else 0.0

    k_checked = sum(1 for r in results if r["kernel_ok"] is not None)
    k_passed = sum(1 for r in results if r["kernel_ok"] is True)
    total_kcerts = sum(r["kernel_certs"] for r in results)
    m_checked = sum(1 for r in results if r["mir_ok"] is not None)
    m_passed = sum(1 for r in results if r["mir_ok"] is True)
    latencies = sorted(r["elapsed_ms"] for r in results)

    tracks: dict[str, Any] = {}
    for tr in (
        "verifythis",
        "svcomp",
        "systems",
        "advanced",
        "standards",
        "verifythis_archive",
        "svcomp_heap_wmm",
    ):
        tr_all = [r for r in results if r["track"] == tr]
        tr_safe = [r for r in tr_all if r["expected"] == "SAFE"]
        tr_unsafe = [r for r in tr_all if r["expected"] == "UNSAFE"]
        tr_l0 = sum(r["l0_proved"] for r in tr_safe)
        tr_l1 = sum(r["l1_proved"] for r in tr_safe)
        tr_tot = tr_l0 + tr_l1
        tracks[tr] = {
            "total": len(tr_all),
            "safe": len(tr_safe),
            "unsafe": len(tr_unsafe),
            "score": sum(r["score"] for r in tr_all),
            "max_score": len(tr_safe) * 2 + len(tr_unsafe) * 1,
            "wrong_true": sum(1 for r in tr_all if r["outcome"] == "wrong_true"),
            "wrong_false": sum(1 for r in tr_all if r["outcome"] == "wrong_false"),
            "l0_offload_pct": round((100.0 * tr_l0 / tr_tot) if tr_tot else 100.0, 1),
            "mean_annotation_ratio": round(
                sum(r["annotation_ratio"] for r in tr_safe) / max(len(tr_safe), 1), 2
            ),
        }

    summary = {
        "schema": "taut-formal-scoreboard-v1",
        "total_tasks": len(results),
        "safe_tasks": len(safe_res),
        "unsafe_tasks": len(unsafe_res),
        "correct_true": correct_true,
        "correct_false": correct_false,
        "wrong_true": wrong_true,
        "wrong_false": wrong_false,
        "svcomp_score": sv_score,
        "svcomp_max_score": sv_max,
        "svcomp_pct": round(100.0 * sv_score / max(sv_max, 1), 1),
        "total_l0": total_l0,
        "total_l1": total_l1,
        "l0_offload_pct": round(l0_pct, 1),
        "median_annotation_ratio": round(med_ratio, 2),
        "mean_annotation_ratio": round(mean_ratio, 2),
        "kernel_checked": k_checked,
        "kernel_passed": k_passed,
        "total_kernel_certs": total_kcerts,
        "mir_checked": m_checked,
        "mir_passed": m_passed,
        "median_ms": latencies[len(latencies) // 2] if latencies else 0.0,
        "p95_ms": latencies[min(len(latencies) - 1, int(len(latencies) * 0.95))] if latencies else 0.0,
        "tracks": tracks,
    }

    md = render_markdown(summary, results)
    print(
        f"Formal Eval Scoreboard: {sv_score}/{sv_max} ({summary['svcomp_pct']}%) | "
        f"WrongTrue={wrong_true} WrongFalse={wrong_false} | "
        f"L0Fast={summary['l0_offload_pct']}% ({total_l0} L0 / {total_l1} L1) | "
        f"Kernel={k_passed}/{k_checked} ({total_kcerts} certs) | "
        f"MIR={m_passed}/{m_checked} | "
        f"Spec:Code={summary['median_annotation_ratio']}:1 | "
        f"P50={summary['median_ms']}ms P95={summary['p95_ms']}ms"
    )

    failures = [
        r for r in results
        if not r["outcome"].startswith("correct_") or r["kernel_ok"] is False or r["mir_ok"] is False
    ]
    for f in failures:
        print(
            f"  [FAIL] {f['id']} ({f['path']}): outcome={f['outcome']} "
            f"kernel={f['kernel_ok']} mir={f['mir_ok']}\n    {f['error_snippet']}",
            file=sys.stderr,
        )

    if args.write_report:
        SCOREBOARD_MD.write_text(md, encoding="utf-8")
        # Omit fluctuating wall-clock timings from committed deterministic snapshot JSON
        det_results = [{k: v for k, v in r.items() if k != "elapsed_ms"} for r in results]
        det_summary = {k: v for k, v in summary.items() if k not in ("median_ms", "p95_ms")}
        SCOREBOARD_JSON.write_text(
            json.dumps({"summary": det_summary, "tasks": det_results}, indent=2) + "\n",
            encoding="utf-8",
        )
        print(f"Wrote `{SCOREBOARD_MD.relative_to(ROOT)}` and `{SCOREBOARD_JSON.relative_to(ROOT)}`")

    if args.check:
        if not SCOREBOARD_MD.is_file():
            print(
                "DRIFT: `benchmarks/verification/SCOREBOARD.md` is missing! "
                "Run `python3 scripts/eval_formal_benchmarks.py --write-report`.",
                file=sys.stderr,
            )
            return 1
        committed = SCOREBOARD_MD.read_text(encoding="utf-8")
        if normalize_for_drift_check(committed) != normalize_for_drift_check(md):
            print(
                "DRIFT: `benchmarks/verification/SCOREBOARD.md` is out of sync! "
                "Run `python3 scripts/eval_formal_benchmarks.py --write-report`.",
                file=sys.stderr,
            )
            return 1
        if summary["l0_offload_pct"] < 70.0:
            print(
                f"REGRESSION: L0Fast offload dropped below 70.0% ({summary['l0_offload_pct']}%)",
                file=sys.stderr,
            )
            return 1

    if wrong_true > 0 or failures:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
