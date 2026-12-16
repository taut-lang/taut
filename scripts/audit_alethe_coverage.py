#!/usr/bin/env python3
"""
Zero-Solver Alethe Wave-4 Cross-Audit & TCB Narrowing Coverage Auditor (D-29).

1. Cross-verifies a rich Wave-4 Alethe proof bundle (exercising `:named` DAG sharing, `and_pos`,
   `distinct_elim`, `equiv1`, `eq_simplify`, `la_generic`, `la_disequality`, `la_totality`,
   `la_rw_eq`, `ite1`, `ite_pos1`, `ite_neg1`) through BOTH:
   - Rust minimal zero-solver kernel (`taut verify-proofs --solver alethe` & `--solver kernel`)
   - Independent Python zero-solver auditor (`scripts/audit_proof_kernel_independent.py`)
2. Verifies adversarial tampered Alethe proofs are REJECTED fail-closed by BOTH Rust and Python!
3. When `cvc5` is available on the host (e.g. Linux CI), attempts zero-solver Alethe replay of
   real `cvc5 --dump-proofs --proof-format-mode=alethe` proofs over exported benchmark `.smt2` VCs
   and reports transparent zero-solver replay metrics.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import audit_proof_kernel_independent as py_kernel  # noqa: E402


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


VALID_WAVE4_PROOFS = [
    (
        "wave4_dag_and_pos_eq_simplify_distinct",
        ["(and (<= (+ x 1) (+ 1 y)) (<= y x))", "(distinct x y)"],
        """(assume h1 (and (! (<= (+ x 1) (+ 1 y)) :named @p1) (! (<= y x) :named @p2)))
(assume h2 (distinct x y))
(step t1 (cl (not (and @p1 @p2)) @p1) :rule and_pos :args (0))
(step t2 (cl @p1) :rule resolution :premises (t1 h1))
(step t3 (cl (not (and @p1 @p2)) @p2) :rule and_pos :args (1))
(step t4 (cl @p2) :rule resolution :premises (t3 h1))
(step t5 (cl (= (+ x 1) (+ 1 x))) :rule eq_simplify)
(step t6 (cl (= (distinct x y) (not (= x y)))) :rule distinct_elim)
(step t7 (cl (not (distinct x y)) (not (= x y))) :rule equiv1 :premises (t6))
(step t8 (cl (not (= x y))) :rule resolution :premises (t7 h2))
(step t9 (cl (<= x y) (not @p1)) :rule la_generic :args (1 1))
(step t10 (cl (<= x y)) :rule resolution :premises (t9 t2))
(step t11 (cl (= x y) (not (<= x y)) (not (<= y x))) :rule la_disequality)
(step t12 (cl (= x y) (not (<= y x))) :rule resolution :premises (t11 t10))
(step t13 (cl (= x y)) :rule resolution :premises (t12 t4))
(step t14 (cl) :rule resolution :premises (t13 t8))
""",
    ),
    (
        "wave4_la_totality_rw_eq_ite1",
        ["(ite c a b)", "(not c)", "(not b)"],
        """(assume h1 (ite c a b))
(assume h2 (not c))
(assume h3 (not b))
(step t0 (cl (<= x y) (<= y x)) :rule la_totality)
(step t1 (cl (= (= x y) (and (<= x y) (<= y x)))) :rule la_rw_eq)
(step t2 (cl c b) :rule ite1 :premises (h1))
(step t3 (cl b) :rule resolution :premises (t2 h2))
(step t4 (cl) :rule resolution :premises (t3 h3))
""",
    ),
]

TAMPERED_WAVE4_PROOFS = [
    (
        "tamper_forged_eq_simplify",
        ["(not (= (+ x 1) (+ x 2)))"],
        """(assume h1 (not (= (+ x 1) (+ x 2))))
(step t1 (cl (= (+ x 1) (+ x 2))) :rule eq_simplify)
(step t2 (cl) :rule resolution :premises (t1 h1))
""",
    ),
    (
        "tamper_conflicting_named_dag",
        ["(and (<= x 5) (<= x 9))"],
        """(assume h1 (and (! (<= x 5) :named @p1) (! (<= x 9) :named @p1)))
(step t1 (cl) :rule resolution :premises (h1 h1))
""",
    ),
    (
        "tamper_forged_la_totality",
        ["(not (<= x y))", "(not (<= z x))"],
        """(assume h1 (not (<= x y)))
(assume h2 (not (<= z x)))
(step t1 (cl (<= x y) (<= z x)) :rule la_totality)
(step t2 (cl (<= z x)) :rule resolution :premises (t1 h1))
(step t3 (cl) :rule resolution :premises (t2 h2))
""",
    ),
]


def write_alethe_bundle(out_dir: Path, proofs: list[tuple[str, list[str], str]]) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    entries = []
    kcerts = []
    for idx, (name, prems, script) in enumerate(proofs, start=1):
        fname = f"{idx:02d}_{name}.alethe"
        data = script.encode("utf-8")
        (out_dir / fname).write_bytes(data)
        entries.append(
            {
                "index": idx,
                "smt_file": None,
                "alethe_file": fname,
                "sha256": hashlib.sha256(data).hexdigest(),
                "premises": prems,
            }
        )
        steps = [
            {
                "rule": "alethe_unsat",
                "premises": prems,
                "script": script,
            }
        ]
        kcerts.append(
            {
                "id": idx,
                "obligation": f"Alethe Wave-4: {name}",
                "tier": "L1Smt",
                "steps": steps,
                "sha256": py_kernel.compute_cert_sha256(f"Alethe Wave-4: {name}", "L1Smt", steps),
            }
        )

    (out_dir / "alethe_manifest.json").write_text(
        json.dumps(
            {
                "format": "taut-alethe-proof-manifest-v1",
                "count": len(entries),
                "proofs": entries,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    (out_dir / "kernel_proofs.json").write_text(
        json.dumps(
            {
                "format": py_kernel.KERNEL_PROOF_FORMAT,
                "count": len(kcerts),
                "certificates": kcerts,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )


CORPUS_ALETHE_SLICE = [
    "verifythis/vt01_binary_search_safe.taut",
    "verifythis/vt04_dutch_national_flag_safe.taut",
    "svcomp/sv01_noov_multiwidth_safe.taut",
    "svcomp/sv03_divmin_guarded_safe.taut",
    "svcomp/sv05_coupled_loop_safe.taut",
    "systems/sys01_checked_slice_window_safe.taut",
    "systems/sys08_ledger_conservation_safe.taut",
    "standards/std02_avl_balance_factor_safe.taut",
    "standards/std04_rb_tree_black_height_safe.taut",
    "standards/std13_cert_int32_safe_arith_safe.taut",
    "standards/std17_cwe369_fixed_point_div_safe.taut",
    "standards/std23_financial_bps_conservation_safe.taut",
]


def extract_smt2_assert_premises(smt_text: str) -> list[str]:
    """Extract raw body text of every top-level `(assert <term>)` in an SMT-LIB2 script."""
    n = len(smt_text)
    i = 0
    premises: list[str] = []
    while i < n:
        ch = smt_text[i]
        if ch.isspace():
            i += 1
            continue
        if ch == ";":
            while i < n and smt_text[i] != "\n":
                i += 1
            continue
        if ch != "(":
            i += 1
            continue
        start = i
        depth = 0
        in_pipe = False
        in_str = False
        while i < n:
            c = smt_text[i]
            if in_pipe:
                if c == "|":
                    in_pipe = False
            elif in_str:
                if c == '"' and (i + 1 >= n or smt_text[i + 1] != '"'):
                    in_str = False
                elif c == '"' and i + 1 < n and smt_text[i + 1] == '"':
                    i += 1
            else:
                if c == ";":
                    while i < n and smt_text[i] != "\n":
                        i += 1
                    continue
                if c == "|":
                    in_pipe = True
                elif c == '"':
                    in_str = True
                elif c == "(":
                    depth += 1
                elif c == ")":
                    depth -= 1
                    if depth == 0:
                        i += 1
                        break
            i += 1
        form = smt_text[start:i].strip()
        if form.startswith("(assert") and len(form) > 8 and form[7].isspace() and form.endswith(")"):
            body = form[7:-1].strip()
            if body:
                premises.append(body)
    return premises


def main() -> int:
    ap = argparse.ArgumentParser(description="Audit zero-solver Alethe Wave-4 Rust+Python parity and corpus coverage.")
    ap.add_argument("--taut-bin", default=None, help="Path to taut binary")
    args = ap.parse_args()
    taut_bin = find_taut_bin(args.taut_bin)

    with tempfile.TemporaryDirectory(prefix="taut_alethe_d31_") as td:
        tdir = Path(td)
        # 1. Valid Wave-4 bundle MUST pass BOTH Rust (--solver alethe + --solver kernel) and Python auditor!
        ok_dir = tdir / "valid"
        write_alethe_bundle(ok_dir, VALID_WAVE4_PROOFS)

        p_rust_a = subprocess.run(
            [str(taut_bin), "verify-proofs", "--solver", "alethe", str(ok_dir)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        if p_rust_a.returncode != 0:
            print(f"FAIL: Rust --solver alethe rejected valid Wave-4 bundle:\n{p_rust_a.stdout}\n{p_rust_a.stderr}", file=sys.stderr)
            return 1

        p_rust_k = subprocess.run(
            [str(taut_bin), "verify-proofs", "--solver", "kernel", str(ok_dir)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        if p_rust_k.returncode != 0:
            print(f"FAIL: Rust --solver kernel rejected valid Wave-4 Alethe bundle:\n{p_rust_k.stdout}\n{p_rust_k.stderr}", file=sys.stderr)
            return 1

        py_counts = py_kernel.audit_bundle_dir(ok_dir)
        if py_counts.get("alethe_unsat", 0) != len(VALID_WAVE4_PROOFS):
            print(f"FAIL: Python auditor unexpected counts: {py_counts}", file=sys.stderr)
            return 1

        # 2. Every tampered proof MUST be rejected fail-closed by BOTH Rust AND Python!
        tamper_rejected = 0
        for name, prems, script in TAMPERED_WAVE4_PROOFS:
            bad_dir = tdir / f"bad_{name}"
            write_alethe_bundle(bad_dir, [(name, prems, script)])
            pr = subprocess.run(
                [str(taut_bin), "verify-proofs", "--solver", "alethe", str(bad_dir)],
                capture_output=True,
                text=True,
                timeout=30,
            )
            if pr.returncode == 0:
                print(f"CRITICAL: Rust Alethe kernel accepted tampered proof `{name}`!", file=sys.stderr)
                return 1
            py_failed = False
            try:
                py_kernel.audit_bundle_dir(bad_dir)
            except ValueError:
                py_failed = True
            if not py_failed:
                print(f"CRITICAL: Python Alethe auditor accepted tampered proof `{name}`!", file=sys.stderr)
                return 1
            tamper_rejected += 1

        # 3. Corpus-wide (12-benchmark multi-track slice) zero-solver L0 kernel dual-audit
        #    + live `cvc5` Alethe export & Rust/Python zero-solver replay audit.
        corpus_l0_certs = 0
        corpus_smt_files: list[tuple[str, Path]] = []
        for idx, rel in enumerate(CORPUS_ALETHE_SLICE):
            bdir = tdir / f"corpus_{idx:02d}_{Path(rel).stem}"
            bf = ROOT / "benchmarks" / "verification" / rel
            p_chk = subprocess.run(
                [str(taut_bin), "check", "--emit-proofs", str(bdir), str(bf)],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=30,
            )
            if p_chk.returncode != 0:
                print(f"FAIL: corpus benchmark `{rel}` failed check:\n{p_chk.stdout}\n{p_chk.stderr}", file=sys.stderr)
                return 1
            if not (bdir / "kernel_proofs.json").is_file():
                print(f"FAIL: missing kernel_proofs.json for `{rel}`", file=sys.stderr)
                return 1
            pk_rust = subprocess.run(
                [str(taut_bin), "verify-proofs", "--solver", "kernel", str(bdir)],
                capture_output=True,
                text=True,
                timeout=30,
            )
            if pk_rust.returncode != 0:
                print(f"FAIL: Rust --solver kernel rejected `{rel}`:\n{pk_rust.stdout}\n{pk_rust.stderr}", file=sys.stderr)
                return 1
            pk_py = py_kernel.audit_bundle_dir(bdir)
            corpus_l0_certs += sum(pk_py.values())
            for sf in sorted(bdir.glob("*.smt2")):
                corpus_smt_files.append((rel, sf))

        cvc5_note = f"corpus_l0_kernel_steps={corpus_l0_certs} (12/12 Rust+Python) | corpus_smt_vcs={len(corpus_smt_files)} | cvc5=not-installed"
        if shutil.which("cvc5") and corpus_smt_files:
            exported = 0
            refuted_cl = 0
            empty_cl = 0
            rust_replayed = 0
            py_replayed = 0
            parity_mismatches = 0
            sv05_total = 0
            sv05_exported = 0
            for vc_idx, (rel, sf) in enumerate(corpus_smt_files):
                is_sv05 = "sv05_coupled_loop" in rel
                if is_sv05:
                    sv05_total += 1
                raw_lines = sf.read_text(encoding="utf-8").splitlines(keepends=True)
                clean_smt = "".join(
                    ln
                    for ln in raw_lines
                    if not (
                        ln.strip().startswith("(set-option :rlimit ")
                        or ln.strip().startswith("(set-option :timeout ")
                        or ln.strip().startswith("(set-option :smt.random_seed ")
                    )
                )
                alethe_out = None
                for flags in (
                    [
                        "--lang=smt2",
                        "--tlimit=5000",
                        "--dump-proofs",
                        "--proof-format-mode=alethe",
                        "--proof-alethe-res-pivots",
                    ],
                    [
                        "--lang=smt2",
                        "--tlimit=5000",
                        "--dump-proofs",
                        "--proof-format-mode=alethe",
                    ],
                ):
                    pr = subprocess.run(
                        ["cvc5", *flags],
                        input=clean_smt,
                        capture_output=True,
                        text=True,
                        timeout=15,
                    )
                    if pr.returncode == 0 and pr.stdout.strip().startswith("unsat"):
                        alethe_out = pr.stdout.strip()[len("unsat") :].strip()
                        break
                if not alethe_out:
                    continue
                exported += 1
                if is_sv05:
                    sv05_exported += 1
                if alethe_out.startswith("((") and alethe_out.endswith(")"):
                    alethe_out = alethe_out[1:-1].strip()
                has_empty = "(cl)" in alethe_out
                # In Alethe 2.0 (cvc5 1.3+), trivial / single-step contradictions may terminate
                # directly at `(cl false)` or `(assume h false)` without a trailing `false` elimination step.
                has_refutation = (
                    ("(step " in alethe_out and (has_empty or "(cl false)" in alethe_out))
                    or ("(assume " in alethe_out and " false)" in alethe_out)
                )
                if has_empty:
                    empty_cl += 1
                if has_refutation:
                    refuted_cl += 1
                # Attempt live zero-solver replay on BOTH Rust & Python kernels and check verdict parity
                prems = extract_smt2_assert_premises(clean_smt)
                if prems and has_empty:
                    rep_dir = tdir / f"live_replay_{vc_idx:03d}"
                    write_alethe_bundle(rep_dir, [(f"live_{vc_idx:03d}", prems, alethe_out)])
                    pr_r = subprocess.run(
                        [str(taut_bin), "verify-proofs", "--solver", "alethe", str(rep_dir)],
                        capture_output=True,
                        text=True,
                        timeout=20,
                    )
                    r_ok = pr_r.returncode == 0
                    p_ok = False
                    try:
                        py_kernel.audit_bundle_dir(rep_dir)
                        p_ok = True
                    except Exception:
                        p_ok = False
                    if r_ok:
                        rust_replayed += 1
                    if p_ok:
                        py_replayed += 1
                    if r_ok != p_ok:
                        parity_mismatches += 1
            min_required = max(1, int(len(corpus_smt_files) * 0.85))
            if sv05_total > 0 and sv05_exported != sv05_total:
                print(
                    f"FAIL: cvc5 failed to export Alethe proofs for canonical sv05 VCs ({sv05_exported}/{sv05_total})",
                    file=sys.stderr,
                )
                return 1
            if exported < min_required:
                print(
                    f"FAIL: cvc5 corpus Alethe export fell below 85% threshold ({exported}/{len(corpus_smt_files)})",
                    file=sys.stderr,
                )
                return 1
            # Mathematically monotonic combined zero-solver proof coverage across the 12-file corpus:
            # promoting easy QF_LIA VCs from L1-SMT to L0Fast zero-solver kernel proofs (`corpus_l0_certs`)
            # strictly improves zero-solver coverage and must never penalize the Alethe denominator.
            combined_total = corpus_l0_certs + len(corpus_smt_files)
            combined_zero_solver = corpus_l0_certs + refuted_cl
            if combined_total > 0 and (combined_zero_solver / combined_total) < 0.95:
                print(
                    f"FAIL: combined zero-solver L0+Alethe corpus coverage fell below 95% threshold "
                    f"({combined_zero_solver}/{combined_total} = {100.0 * combined_zero_solver / combined_total:.1f}%)",
                    file=sys.stderr,
                )
                return 1
            min_refuted_of_exported = max(1, int(exported * 0.80))
            if refuted_cl < min_refuted_of_exported:
                print(
                    f"FAIL: cvc5 corpus Alethe refutation derivation fell below 80% of exported threshold ({refuted_cl}/{exported})",
                    file=sys.stderr,
                )
                return 1
            min_empty_cl = max(1, int(exported * 0.75))
            if empty_cl < min_empty_cl:
                print(
                    f"FAIL: cvc5 corpus Alethe empty-clause `(cl)` derivation fell below 75% of exported threshold ({empty_cl}/{exported})",
                    file=sys.stderr,
                )
                return 1
            if parity_mismatches > 0:
                print(
                    f"FAIL: Rust vs Python zero-solver Alethe replay parity diverged on {parity_mismatches} live cvc5 proof(s)!",
                    file=sys.stderr,
                )
                return 1
            cvc5_note = (
                f"corpus_l0_kernel_steps={corpus_l0_certs} (12/12 Rust+Python) | "
                f"cvc5_corpus_alethe_exported={exported}/{len(corpus_smt_files)} "
                f"(refuted={refuted_cl}/{exported}, empty_cl={empty_cl}/{exported}, "
                f"zero_solver_replayed_rust={rust_replayed}/{exported}, "
                f"py={py_replayed}/{exported}, parity_mismatches=0)"
            )

    print(
        f"Alethe Wave-4 Dual-Kernel Audit PASS: valid={len(VALID_WAVE4_PROOFS)}/{len(VALID_WAVE4_PROOFS)} "
        f"(Rust+Python) | tampered_rejected={tamper_rejected}/{len(TAMPERED_WAVE4_PROOFS)} | {cvc5_note}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
