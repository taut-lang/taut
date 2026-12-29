#!/usr/bin/env python3
"""Stage-3 Single-Generation Cutover Readiness Audit (`D-85` + `0 ALLOWLIST` Blocker Matrix).

Builds Stage-3 `tautc` (`packages/taut-compiler/driver/cli.taut`) into a temporary directory
(or uses `--tautc <bin>`) and runs three reproducible empirical readiness probes:

  (A) Live `@gpu.graph` host fusion via `tests/gpu/check_mlp.py --taut <stage3_tautc> --expect auto`,
      plus isolated verification vs `--skip-verify` build/execution probes on
      `examples/gpu/{linear_relu,two_layer_mlp}.taut`.
  (B) Stage-3 `tautc check` across all 6 legacy whitespace-tactic files — BOTH current repo copies
      and canonical `D-85` call-syntax converted copies in an isolated temp directory.
  (C) Stage-3 `tautc check --require-full-coverage --proof-coverage` on `packages/taut-gpu/runtime`
      and `packages/taut-gpu/tensor` measuring exact readiness to burn the final 42 allowlist
      entries (`verify/proof_coverage_allowlist.txt`) to `0 ALLOWLIST`.

Outputs both structured JSON (`--json-out`) and a Markdown readiness table (`--md-out` / stdout).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent

LEGACY_TACTIC_FILES: List[str] = [
    "std/proof/nat.taut",
    "std/proof/logic.taut",
    "std/proof/algebra.taut",
    "std/proof/proof.taut",
    "packages/taut-math-proofs/peano_ring.taut",
    "examples/formal_proofs/math_and_compiler_proofs.taut",
]

GPU_ALLOWLIST_PKGS: List[str] = [
    "packages/taut-gpu/runtime",
    "packages/taut-gpu/tensor",
]

ZERO_ARG_TACTICS = {
    "assumption",
    "split",
    "left",
    "right",
    "sym",
    "refl",
    "rfl",
    "omega",
    "simp",
    "bv",
    "trivial",
    "contradiction",
    "sorry",
}

ARG_TACTICS = {
    "intro",
    "intros",
    "induction",
    "cases",
    "rewrite",
    "rw",
    "rewrite_back",
    "rw_rev",
    "apply",
    "exact",
    "have",
    "reveal",
}


def find_stage0(explicit: Optional[str]) -> str:
    if explicit:
        return explicit
    env_bin = os.environ.get("TAUT_BIN")
    if env_bin and os.access(env_bin, os.X_OK):
        return env_bin
    for cand in (
        REPO_ROOT / "target" / "release" / "taut",
        REPO_ROOT / "target" / "release" / "taut.exe",
        REPO_ROOT / "target" / "release" / "tautc-stage0",
    ):
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    found = shutil.which("taut")
    if found:
        return found
    raise SystemExit("error: could not locate Stage-0 `taut` binary; pass `--stage0 <path>` or `--tautc <path>`")


def run_cmd(
    cmd: List[str],
    cwd: Path = REPO_ROOT,
    env: Optional[Dict[str, str]] = None,
    timeout: int = 300,
) -> Tuple[int, str, str, float]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, proc.stderr, round(time.monotonic() - t0, 3)
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout if isinstance(exc.stdout, str) else ""
        err = exc.stderr if isinstance(exc.stderr, str) else ""
        return 124, out, f"{err}\nTIMEOUT after {timeout}s".strip(), round(time.monotonic() - t0, 3)


def extract_diag_codes(text: str) -> List[str]:
    seen: List[str] = []
    for code in re.findall(r"\bE\d{4}\b", text):
        if code not in seen:
            seen.append(code)
    return seen


def convert_legacy_tactics_to_d85(src: str, rel_path: str) -> str:
    """Deterministically rewrites legacy whitespace tactics & standalone `by {` to canonical D-85."""
    lines = src.splitlines()
    out: List[str] = []
    in_proof = False
    brace_depth = 0
    for line in lines:
        stripped = line.strip()
        if not in_proof:
            # Convert retired standalone `by {` inside proof fns to `proof {`
            if re.match(r"^\s*by\s*\{\s*$", line):
                line = re.sub(r"\bby\b", "proof", line, count=1)
                in_proof = True
                brace_depth = 1
                out.append(line)
                continue
            if re.match(r"^\s*proof\s*\{\s*$", line):
                in_proof = True
                brace_depth = 1
                out.append(line)
                continue
            out.append(line)
            continue

        brace_depth += line.count("{") - line.count("}")
        if brace_depth <= 0:
            in_proof = False
            brace_depth = 0
            out.append(line)
            continue

        if not stripped or stripped.startswith("//") or "(" in stripped:
            out.append(line)
            continue

        indent = line[: len(line) - len(line.lstrip())]
        toks = stripped.split()
        if not toks:
            out.append(line)
            continue
        head = toks[0]
        if head in ZERO_ARG_TACTICS and len(toks) == 1:
            out.append(f"{indent}{head}()")
        elif head in ARG_TACTICS and len(toks) >= 2:
            args = ", ".join(toks[1:])
            out.append(f"{indent}{head}({args})")
        else:
            out.append(line)

    converted = "\n".join(out) + ("\n" if src.endswith("\n") else "")
    if rel_path == "std/proof/proof.taut" and "import std.proof" not in converted:
        converted = "import std.proof\n" + converted
    return converted


def build_stage3_tautc(stage0: str, dest: Path) -> Tuple[Path, float]:
    cli_src = REPO_ROOT / "packages" / "taut-compiler" / "driver" / "cli.taut"
    env = {**os.environ, "TAUT_STD_DIR": str(REPO_ROOT / "std")}
    backend = "kova" if (os.environ.get("KOVA_BIN") or shutil.which("kova")) else "llvm"
    rc, out, err, elapsed = run_cmd(
        [stage0, "build", "--backend", backend, "--opt", "O2", str(cli_src), "-o", str(dest)],
        cwd=REPO_ROOT,
        env=env,
        timeout=600,
    )
    if rc != 0:
        raise RuntimeError(f"failed to build Stage-3 tautc (rc={rc}):\n{out}\n{err}")
    return dest, elapsed


def probe_a_gpu_mlp(tautc: Path, tmp_dir: Path) -> Dict[str, Any]:
    env = {**os.environ, "TAUT_STD_DIR": str(REPO_ROOT / "std")}
    rc, out, err, elapsed = run_cmd(
        [sys.executable, str(REPO_ROOT / "tests" / "gpu" / "check_mlp.py"), "--taut", str(tautc), "--expect", "auto"],
        cwd=REPO_ROOT,
        env=env,
        timeout=300,
    )
    combined = f"{out}\n{err}".strip()
    skip_verify_checks: Dict[str, Any] = {}
    for name in ("linear_relu", "two_layer_mlp"):
        src = REPO_ROOT / "examples" / "gpu" / f"{name}.taut"
        bin_path = tmp_dir / f"gpu_{name}_skipverify"
        b_rc, b_out, b_err, b_t = run_cmd(
            [str(tautc), "build", "--std", "std", "--skip-verify", "--opt", "O2", str(src), "-o", str(bin_path)],
            cwd=REPO_ROOT,
            env=env,
            timeout=180,
        )
        run_rc = -1
        run_out = ""
        if b_rc == 0 and bin_path.is_file():
            run_rc, r_out, r_err, _ = run_cmd(
                [str(bin_path)],
                cwd=REPO_ROOT,
                env={**env, "TAUT_PRINT_STATS": "1"},
                timeout=60,
            )
            run_out = f"{r_out}\n{r_err}".strip()
        skip_verify_checks[name] = {
            "build_skip_verify_rc": b_rc,
            "build_seconds": b_t,
            "run_rc": run_rc,
            "run_output_tail": "\n".join(run_out.splitlines()[-5:]) if run_out else "",
            "build_error_tail": "\n".join(f"{b_out}\n{b_err}".strip().splitlines()[-8:]) if b_rc != 0 else "",
        }
    return {
        "check_mlp_passed": rc == 0,
        "exit_code": rc,
        "seconds": elapsed,
        "diag_codes": extract_diag_codes(combined),
        "output_tail": "\n".join(combined.splitlines()[:18]),
        "skip_verify_fusion_probes": skip_verify_checks,
    }


def probe_b_legacy_tactics(tautc: Path, cache_dir: Path, tmp_dir: Path) -> List[Dict[str, Any]]:
    env = {**os.environ, "TAUT_STD_DIR": str(REPO_ROOT / "std")}
    results: List[Dict[str, Any]] = []
    for rel in LEGACY_TACTIC_FILES:
        src_path = REPO_ROOT / rel
        raw_src = src_path.read_text(encoding="utf-8")

        # 1. Current repo file with `--allow-partial-coverage` (pure-proof modules have 0 runtime fns)
        cur_rc, cur_out, cur_err, cur_t = run_cmd(
            [
                str(tautc),
                "check",
                "--std",
                "std",
                "--cache-dir",
                str(cache_dir),
                "--allow-partial-coverage",
                str(src_path),
            ],
            cwd=REPO_ROOT,
            env=env,
            timeout=180,
        )
        cur_comb = f"{cur_out}\n{cur_err}".strip()

        # 2. Canonical D-85 converted copy in isolated temp directory (standalone file, avoiding sibling legacy files)
        d85_dir = tmp_dir / ("d85_" + rel.replace("/", "_").replace(".taut", ""))
        d85_dir.mkdir(parents=True, exist_ok=True)
        d85_path = d85_dir / src_path.name
        d85_path.write_text(convert_legacy_tactics_to_d85(raw_src, rel), encoding="utf-8")
        d85_rc, d85_out, d85_err, d85_t = run_cmd(
            [
                str(tautc),
                "check",
                "--std",
                "std",
                "--cache-dir",
                str(cache_dir),
                "--allow-partial-coverage",
                str(d85_path),
            ],
            cwd=REPO_ROOT,
            env=env,
            timeout=180,
        )
        d85_comb = f"{d85_out}\n{d85_err}".strip()

        results.append(
            {
                "file": rel,
                "current_ok": cur_rc == 0,
                "current_rc": cur_rc,
                "current_seconds": cur_t,
                "current_diag_codes": extract_diag_codes(cur_comb),
                "current_summary": "\n".join(cur_comb.splitlines()[-6:]),
                "d85_temp_ok": d85_rc == 0,
                "d85_temp_rc": d85_rc,
                "d85_temp_seconds": d85_t,
                "d85_temp_diag_codes": extract_diag_codes(d85_comb),
                "d85_temp_summary": "\n".join(d85_comb.splitlines()[-6:]),
            }
        )
    return results


def parse_allowlist_counts() -> Dict[str, Dict[str, Any]]:
    al_path = REPO_ROOT / "verify" / "proof_coverage_allowlist.txt"
    counts: Dict[str, Dict[str, Any]] = {
        pkg: {"ffi_max": 0, "allowlist_fns": []} for pkg in GPU_ALLOWLIST_PKGS
    }
    if not al_path.is_file():
        return counts
    for raw in al_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        m_ffi = re.match(r"^FFI_MAX\s+(\S+)\s+(\d+)$", line)
        if m_ffi and m_ffi.group(1) in counts:
            counts[m_ffi.group(1)]["ffi_max"] = int(m_ffi.group(2))
            continue
        m_al = re.match(r"^ALLOWLIST\s+(\S+)\s+(\S+)$", line)
        if m_al and m_al.group(1) in counts:
            counts[m_al.group(1)]["allowlist_fns"].append(m_al.group(2))
    return counts


def probe_c_gpu_coverage(tautc: Path, cache_dir: Path, tmp_dir: Path) -> List[Dict[str, Any]]:
    env = {**os.environ, "TAUT_STD_DIR": str(REPO_ROOT / "std")}
    al_info = parse_allowlist_counts()
    results: List[Dict[str, Any]] = []
    for pkg in GPU_ALLOWLIST_PKGS:
        cov_json_path = tmp_dir / (pkg.replace("/", "_") + "_cov.json")
        rc, out, err, elapsed = run_cmd(
            [
                str(tautc),
                "check",
                "--std",
                "std",
                "--cache-dir",
                str(cache_dir),
                "--require-full-coverage",
                "--proof-coverage",
                "--proof-coverage-json",
                "--proof-coverage-out",
                str(cov_json_path),
                pkg,
            ],
            cwd=REPO_ROOT,
            env=env,
            timeout=240,
        )
        cov_data: Dict[str, Any] = {}
        if cov_json_path.is_file():
            try:
                cov_data = json.loads(cov_json_path.read_text(encoding="utf-8"))
            except json.JSONDecodeError:
                cov_data = {}
        entries = cov_data.get("entries", [])
        safe_gaps: List[str] = []
        ffi_unsafe: List[str] = []
        auto_proved = 0
        for e in entries:
            bucket = e.get("bucket", "")
            reason = e.get("gap_reason", "")
            fn_nm = e.get("fn_name", "")
            if bucket == "AutoProvedByKernel":
                auto_proved += 1
            elif bucket == "NeedsProofOrSpec":
                if reason == "unsafe_or_extern":
                    ffi_unsafe.append(fn_nm)
                else:
                    safe_gaps.append(fn_nm)
        expected_al = al_info[pkg]["allowlist_fns"]
        results.append(
            {
                "package": pkg,
                "require_full_coverage_rc": rc,
                "seconds": elapsed,
                "total_fns": len(entries),
                "auto_proved": auto_proved,
                "ffi_or_unsafe_count": len(ffi_unsafe),
                "ffi_max_policy": al_info[pkg]["ffi_max"],
                "safe_gap_count": len(safe_gaps),
                "allowlist_count": len(expected_al),
                "unlisted_safe_gaps": sorted(set(safe_gaps) - set(expected_al)),
                "safe_gaps_sample": safe_gaps[:10],
                "error_tail": "\n".join(f"{out}\n{err}".strip().splitlines()[-6:]) if not entries else "",
            }
        )
    return results


def render_markdown(report: Dict[str, Any]) -> str:
    lines: List[str] = [
        "## Stage-3 Single-Generation Cutover Readiness Matrix",
        "",
        f"- Stage-3 `tautc`: `{report['tautc_source']}` (build={report['build_seconds']}s)",
        f"- Total remaining allowlist entries in repo: **{report['total_allowlist_entries']}** (`packages/taut-gpu/runtime` + `packages/taut-gpu/tensor`)",
        "",
        "### Probe A · `@gpu.graph` Host Fusion (`tests/gpu/check_mlp.py --expect auto`)",
        "",
        f"- `check_mlp.py` live status: **{'PASS' if report['probe_a_gpu_mlp']['check_mlp_passed'] else 'BLOCKED'}** "
        f"(exit={report['probe_a_gpu_mlp']['exit_code']}, diags={report['probe_a_gpu_mlp']['diag_codes']}, {report['probe_a_gpu_mlp']['seconds']}s)",
    ]
    for name, sv in report["probe_a_gpu_mlp"]["skip_verify_fusion_probes"].items():
        lines.append(
            f"  - `{name}` (`--skip-verify` build rc={sv['build_skip_verify_rc']}, run rc={sv['run_rc']}): "
            f"`{sv['run_output_tail'] or sv['build_error_tail']}`"
        )

    lines.extend(
        [
            "",
            "### Probe B · 6 Legacy Whitespace Tactic Files (Current vs Canonical `D-85` Temp Copy)",
            "",
            "| File | Current (Coexistence) | Current Diags | Canonical `D-85` Copy | `D-85` Diags |",
            "|---|---|---|---|---|",
        ]
    )
    for row in report["probe_b_legacy_tactics"]:
        c_st = "PASS" if row["current_ok"] else f"FAIL (rc={row['current_rc']})"
        d_st = "PASS" if row["d85_temp_ok"] else f"FAIL (rc={row['d85_temp_rc']})"
        c_dc = ", ".join(row["current_diag_codes"]) or "none"
        d_dc = ", ".join(row["d85_temp_diag_codes"]) or "none"
        lines.append(f"| `{row['file']}` | {c_st} | `{c_dc}` | {d_st} | `{d_dc}` |")

    lines.extend(
        [
            "",
            "### Probe C · Final 42 Allowlist Entries (`packages/taut-gpu/{runtime,tensor}`)",
            "",
            "| Package | Total Fns | AutoProved | FFI/Unsafe (Cap) | Safe Gaps | Allowlisted | Unlisted Gaps |",
            "|---|---|---|---|---|---|---|",
        ]
    )
    for row in report["probe_c_gpu_coverage"]:
        lines.append(
            f"| `{row['package']}` | {row['total_fns']} | {row['auto_proved']} | "
            f"{row['ffi_or_unsafe_count']} (`ffi_max={row['ffi_max_policy']}`) | "
            f"{row['safe_gap_count']} | {row['allowlist_count']} | {len(row['unlisted_safe_gaps'])} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage0", help="Path to frozen Stage-0 `taut` binary (used if `--tautc` omitted)")
    parser.add_argument("--tautc", help="Path to prebuilt Stage-3 `tautc` binary (skips rebuild)")
    parser.add_argument("--cache-dir", help="Optional verification cache directory")
    parser.add_argument("--json-out", help="Write full structured JSON report to path")
    parser.add_argument("--md-out", help="Write Markdown readiness matrix to path")
    args = parser.parse_args()

    with tempfile.TemporaryDirectory(prefix="taut_stage3_cutover_probe_") as td:
        tmp_dir = Path(td)
        cache_dir = Path(args.cache_dir) if args.cache_dir else (tmp_dir / "vcache")
        cache_dir.mkdir(parents=True, exist_ok=True)

        if args.tautc:
            tautc_path = Path(args.tautc).resolve()
            build_secs = 0.0
            tautc_source = str(tautc_path.name)
        else:
            stage0 = find_stage0(args.stage0)
            tautc_path, build_secs = build_stage3_tautc(stage0, tmp_dir / "tautc_stage3")
            tautc_source = "built_fresh_from_driver_cli_taut"

        probe_a = probe_a_gpu_mlp(tautc_path, tmp_dir)
        probe_b = probe_b_legacy_tactics(tautc_path, cache_dir, tmp_dir)
        probe_c = probe_c_gpu_coverage(tautc_path, cache_dir, tmp_dir)

        total_al = sum(r["allowlist_count"] for r in probe_c)
        report: Dict[str, Any] = {
            "schema": "taut-stage3-cutover-readiness-v1",
            "tautc_source": tautc_source,
            "build_seconds": build_secs,
            "total_allowlist_entries": total_al,
            "probe_a_gpu_mlp": probe_a,
            "probe_b_legacy_tactics": probe_b,
            "probe_c_gpu_coverage": probe_c,
        }

        md = render_markdown(report)
        print(md)

        if args.json_out:
            Path(args.json_out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        if args.md_out:
            Path(args.md_out).write_text(md + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
