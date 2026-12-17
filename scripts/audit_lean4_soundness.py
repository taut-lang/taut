#!/usr/bin/env python3
"""Mechanized Lean 4 Soundness, Compiler-Export & Live Conformance Auditor (D-32 / D-33).

Eliminates external/split-brain Lean 4 models via THREE coupled CI gates:

  Gate 1 — Core Taut Mechanized Metatheory (`proofs/lean4/CoreTautSoundness.lean`):
    - Static scan: ZERO `sorry`, ZERO `admit`, ZERO custom `axiom` declarations.
    - Live Lean 4 machine-check (when `lean` is installed): all 7 top-level metatheorems
      typecheck cleanly and `#print axioms` reports ONLY standard Lean kernel axioms.

  Gate 2 — Compiler-Generated Production Proof Sync (`taut check --export-lean4`):
    - Runs the real Rust compiler (`taut check packages/taut-rt-core/rt_core.taut --export-lean4`)
      to synthesize zero-`sorry` Lean 4 proof obligations directly from production runtime code.
    - Runs `taut verify-proofs <dir> --solver lean4` AND (when `lean` is installed) checks
      `#print axioms` on EVERY compiler-generated theorem (0 `sorryAx`, 0 custom axioms).

  Gate 3 — Live Rust Compiler <-> `CoreTautSoundness.lean` Conformance Sync:
    - Executes 8 Core Taut programs (4 well-typed + 4 ill-typed negative controls covering
      refinements, linear exact-once/leak/double-consume, and ghost non-interference) through
      the real Rust `taut check` & `taut run --backend mir`.
    - Auto-generates `CoreTautConformance.lean` directly against `CoreTautSoundness.lean` and
      machine-checks in Lean 4 that:
        * Positive cases: `HasType [] .rt e τ` AND `Eval [] e (.int <exact MIR value>) c d`
          (matching Rust `taut run --backend mir` output bit-for-bit!).
        * Negative cases: Rust `taut check` rejects AND Lean 4 proves `¬ ∃ τ, HasType [] .rt e τ`.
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
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROOF_FILE = ROOT / "proofs" / "lean4" / "CoreTautSoundness.lean"
RT_CORE_FILE = ROOT / "packages" / "taut-rt-core" / "rt_core.taut"
RT_VERIFIED_MATH_FILE = ROOT / "packages" / "taut-rt" / "core" / "verified_math.taut"

REQUIRED_THEOREMS = [
    "CoreTaut.env_split_lin_conservation",
    "CoreTaut.eval_type_soundness",
    "CoreTaut.refinement_soundness",
    "CoreTaut.linear_exact_once_conservation",
    "CoreTaut.ghost_non_interference",
    "CoreTaut.ghost_erasure_typing",
    "CoreTaut.core_taut_progress_and_preservation",
    "CoreTaut.subst_type_preservation",
    "CoreTaut.inout_frame_preservation",
    "CoreTaut.state_machine_inductive_and_ghost_erasure_soundness",
    "CoreTaut.biased_rc_ownership_and_promotion_soundness",
    "CoreTaut.perceus_fip_reuse_and_recursive_drop_soundness",
    "CoreTaut.generic_monomorphization_soundness",
    "CoreTaut.comptime_hygienic_expansion_soundness",
    "CoreTaut.tracked_borrow_record_header_soundness",
]

CONSTRUCTIVE_THEOREMS = {
    "CoreTaut.tracked_borrow_record_header_soundness",
}

VERIFYTHIS_LOOP_BENCHMARKS = [
    "benchmarks/verification/verifythis/vt01_binary_search_safe.taut",
    "benchmarks/verification/verifythis/vt03_sum_and_max_safe.taut",
    "benchmarks/verification/verifythis/vt04_dutch_national_flag_safe.taut",
    "benchmarks/verification/verifythis/vt09_gcd_euclid_safe.taut",
    "benchmarks/verification/verifythis/vt10_kadane_max_subarray_safe.taut",
    "benchmarks/verification/verifythis/vt11_balanced_parens_safe.taut",
    "benchmarks/verification/verifythis/vt12_majority_vote_safe.taut",
    "benchmarks/verification/verifythis/vt13_lower_bound_safe.taut",
]

ALLOWED_STD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
MIR_RET_RE = re.compile(r"main\(\)\s*=>\s*(-?\d+)")


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def find_taut_bin(explicit: str | None) -> Path | None:
    if explicit:
        p = Path(explicit).resolve()
        return p if p.is_file() else None
    env_bin = os.environ.get("TAUT_BIN")
    if env_bin:
        p = Path(env_bin).resolve()
        if p.is_file():
            return p
    exe = "taut.exe" if os.name == "nt" else "taut"
    candidates = []
    if os.environ.get("CARGO_TARGET_DIR"):
        td = Path(os.environ["CARGO_TARGET_DIR"])
        candidates.extend([td / "release" / exe, td / "debug" / exe])
    candidates.extend([ROOT / "target" / "release" / exe, ROOT / "target" / "debug" / exe])
    for cand in candidates:
        if cand.is_file():
            return cand
    return None


def check_axioms_stdout(stdout: str, thms: list[str]) -> tuple[bool, str]:
    for thm in thms:
        # Lean outputs either `'thm' does not depend on any axioms` or `'thm' depends on axioms: [...]`
        if re.search(rf"'{re.escape(thm)}' does not depend on any axioms", stdout):
            continue
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", stdout)
        if not m:
            return False, f"missing `#print axioms` output for `{thm}`:\n{stdout}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        allowed = (
            ALLOWED_STD_AXIOMS - {"Classical.choice"}
            if thm in CONSTRUCTIVE_THEOREMS
            else ALLOWED_STD_AXIOMS
        )
        bad = axioms - allowed
        if bad:
            return False, f"theorem `{thm}` depends on disallowed axiom(s): {sorted(bad)}"
    return True, ""


def gate1_metatheory(lean_bin: str | None) -> tuple[bool, str]:
    if not PROOF_FILE.is_file():
        return False, f"missing `{PROOF_FILE}`"
    raw = PROOF_FILE.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    for forbidden in (r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b"):
        if re.search(forbidden, code, flags=re.MULTILINE):
            return False, f"forbidden keyword `{forbidden}` found in {PROOF_FILE}"
    for thm in REQUIRED_THEOREMS:
        if f"#print axioms {thm}" not in code:
            return False, f"missing `#print axioms {thm}` in {PROOF_FILE}"
    if not lean_bin:
        return True, f"Gate1(static {len(REQUIRED_THEOREMS)}/{len(REQUIRED_THEOREMS)} metatheorems)"
    proc = subprocess.run([lean_bin, str(PROOF_FILE)], capture_output=True, text=True, timeout=120)
    if proc.returncode != 0:
        return False, f"Lean 4 rejected `{PROOF_FILE}`:\n{proc.stdout}\n{proc.stderr}"
    ok, err = check_axioms_stdout(proc.stdout, REQUIRED_THEOREMS)
    if not ok:
        return False, err
    return True, f"Gate1(live {len(REQUIRED_THEOREMS)}/{len(REQUIRED_THEOREMS)} metatheorems)"


def gate2_compiler_export(taut_bin: Path, lean_bin: str | None) -> tuple[bool, str]:
    if not RT_CORE_FILE.is_file():
        return False, f"missing `{RT_CORE_FILE}`"
    env = dict(os.environ)
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"
    with tempfile.TemporaryDirectory(prefix="taut_lean4_rt_core_") as td:
        out_dir = Path(td) / "lean4"
        exp = subprocess.run(
            [str(taut_bin), "check", str(RT_CORE_FILE), "--export-lean4", str(out_dir)],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if exp.returncode != 0:
            return False, f"taut check --export-lean4 failed:\n{exp.stdout}\n{exp.stderr}"
        manifest_path = out_dir / "lean4_manifest.json"
        if not manifest_path.is_file():
            return False, f"missing `{manifest_path}` after --export-lean4"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        obls = manifest.get("obligations", [])
        if len(obls) < 49:
            return False, f"expected >= 49 exported rt_core obligations, got {len(obls)}"
        spec_path = out_dir / manifest["spec_file"]
        spec_code = strip_lean_comments(spec_path.read_text(encoding="utf-8"))
        for forbidden in (r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b"):
            if re.search(forbidden, spec_code, flags=re.MULTILINE):
                return False, f"compiler-exported `{spec_path.name}` contains forbidden `{forbidden}`"

        vp = subprocess.run(
            [str(taut_bin), "verify-proofs", str(out_dir), "--solver", "lean4"],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if vp.returncode != 0:
            return False, f"taut verify-proofs --solver lean4 failed:\n{vp.stdout}\n{vp.stderr}"

        if not lean_bin:
            return True, f"Gate2(static {len(obls)}/{len(obls)} rt_core exported)"

        spec_raw = spec_path.read_text(encoding="utf-8")
        m_ns = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", spec_raw, flags=re.MULTILINE)
        ns = m_ns.group(1) if m_ns else manifest.get("module_name", "TautSpec")
        thm_names = [f"{ns}.{o['lean_theorem_name']}" for o in obls]
        audit_lean = out_dir / "AuditExportAxioms.lean"
        axiom_lines = "\n".join(f"#print axioms {t}" for t in thm_names)
        audit_lean.write_text(
            spec_raw + "\n" + axiom_lines + "\n",
            encoding="utf-8",
        )
        proc = subprocess.run([lean_bin, str(audit_lean)], capture_output=True, text=True, timeout=120)
        if proc.returncode != 0:
            return False, f"Lean 4 rejected compiler-exported `{spec_path.name}`:\n{proc.stdout}\n{proc.stderr}"
        ok, err = check_axioms_stdout(proc.stdout, thm_names)
        if not ok:
            return False, f"compiler-exported rt_core axiom violation: {err}"
        return True, f"Gate2(live {len(obls)}/{len(obls)} rt_core compiler-exported)"


def gate2c_verified_rt_math(taut_bin: Path, lean_bin: str | None) -> tuple[bool, str]:
    if not RT_VERIFIED_MATH_FILE.is_file():
        return False, f"missing `{RT_VERIFIED_MATH_FILE}`"
    vm_src = RT_VERIFIED_MATH_FILE.read_text(encoding="utf-8")
    if "unsafe {" in vm_src or "unsafe{" in vm_src:
        return False, f"`{RT_VERIFIED_MATH_FILE}` must contain ZERO unsafe blocks"
    env = dict(os.environ)
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"
    with tempfile.TemporaryDirectory(prefix="taut_lean4_rt_math_") as td:
        td_path = Path(td)
        standalone = td_path / "verified_math_standalone.taut"
        standalone.write_text(vm_src, encoding="utf-8")
        out_dir = td_path / "lean4"
        exp = subprocess.run(
            [str(taut_bin), "check", str(standalone), "--export-lean4", str(out_dir)],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if exp.returncode != 0:
            return False, f"taut check --export-lean4 failed on verified_math.taut:\n{exp.stdout}\n{exp.stderr}"
        mf_path = out_dir / "lean4_manifest.json"
        if not mf_path.is_file():
            return False, f"missing `{mf_path}` for verified_math.taut"
        mf = json.loads(mf_path.read_text(encoding="utf-8"))
        obls = mf.get("obligations", [])
        if len(obls) < 60:
            return False, f"expected >= 60 verified_math obligations, got {len(obls)}"
        spec_path = out_dir / mf["spec_file"]
        spec_code = strip_lean_comments(spec_path.read_text(encoding="utf-8"))
        for forbidden in (r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b"):
            if re.search(forbidden, spec_code, flags=re.MULTILINE):
                return False, f"verified_math export contains forbidden `{forbidden}`"
        vp = subprocess.run(
            [str(taut_bin), "verify-proofs", str(out_dir), "--solver", "lean4"],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if vp.returncode != 0:
            return False, f"verify-proofs --solver lean4 failed on verified_math.taut:\n{vp.stdout}\n{vp.stderr}"
        if not lean_bin:
            return True, f"Gate2c(static {len(obls)}/{len(obls)} rt_math)"
        spec_raw = spec_path.read_text(encoding="utf-8")
        m_ns = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", spec_raw, flags=re.MULTILINE)
        ns = m_ns.group(1) if m_ns else mf.get("module_name", "TautSpec")
        thm_names = [f"{ns}.{o['lean_theorem_name']}" for o in obls]
        audit_lean = out_dir / "AuditRtMathAxioms.lean"
        audit_lean.write_text(
            spec_raw + "\n" + "\n".join(f"#print axioms {t}" for t in thm_names) + "\n",
            encoding="utf-8",
        )
        proc = subprocess.run([lean_bin, str(audit_lean)], capture_output=True, text=True, timeout=120)
        if proc.returncode != 0:
            return False, f"Lean 4 rejected verified_math.taut:\n{proc.stdout}\n{proc.stderr}"
        ok, err = check_axioms_stdout(proc.stdout, thm_names)
        if not ok:
            return False, f"verified_math axiom violation: {err}"
        return True, f"Gate2c(live {len(obls)}/{len(obls)} rt_math)"


def gate2d_bytes_and_cross_module_export(taut_bin: Path, lean_bin: str | None) -> tuple[bool, str]:
    """Audit Bytes endian algebraic axioms + cross-module imported-struct & reserved-keyword export."""
    env = dict(os.environ)
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"

    bytes_src = """pub pure fn oop_write_u16_keeps_len(b_in Bytes, off Int, x Int) Bytes
    ensures result.len() == b_in.len()
{
    var b = b_in
    b.write_u16_le(off, x)
    b
}

pub pure fn oop_write_u32_keeps_len(b_in Bytes, off Int, x Int) Bytes
    ensures result.len() == b_in.len()
{
    var b = b_in
    b.write_u32_le(off, x)
    b
}

pub pure fn oop_write_u64_keeps_len(b_in Bytes, off Int, x Int) Bytes
    ensures result.len() == b_in.len()
{
    var b = b_in
    b.write_u64_le(off, x)
    b
}

pub pure fn oop_roundtrip_u16(b_in Bytes, off Int, x Int) Int
    requires 0 <= off && off + 2 <= b_in.len()
    ensures result == (x & 65535)
{
    var b = b_in
    b.write_u16_le(off, x)
    b.read_u16_le(off).as(Int)
}

pub pure fn oop_roundtrip_u32(b_in Bytes, off Int, x Int) Int
    requires 0 <= off && off + 4 <= b_in.len()
    ensures result == (x & 4294967295)
{
    var b = b_in
    b.write_u32_le(off, x)
    b.read_u32_le(off).as(Int)
}

pub pure fn oop_roundtrip_u64_bounded(b_in Bytes, off Int, x Int) Int
    requires 0 <= off && off + 8 <= b_in.len()
    requires 0 <= x && x <= 9223372036854775807
    ensures result == x
{
    var b = b_in
    b.write_u64_le(off, x)
    b.read_u64_le(off).as(Int)
}

pub pure fn oop_disjoint_u32_u16_header(b_in Bytes, x Int, y Int) Int
    requires b_in.len() >= 8
    ensures result == (x & 4294967295)
{
    var b = b_in
    b.write_u32_le(0, x)
    b.write_u16_le(4, y)
    b.read_u32_le(0).as(Int)
}
"""

    cross_mod_kw_src = """import std.collections as store

pub record AttrRecord {
    handle store.Handle
    attribute Int
    section Int
    class Int
    def Int
    rec Int
    axiom Int
    structure Int
    Prop Int
    Type Int
    Sort Int
    where attribute >= 0
}

pub pure fn update_attr_record(r AttrRecord, attribute Int) AttrRecord
    requires attribute >= 0
    ensures result.attribute == attribute
    ensures result.section == r.section
    ensures result.rec == r.rec
{
    AttrRecord { ..r, attribute = attribute }
}

pub pure fn read_attr_handle_index(r AttrRecord) Int
    requires r.handle.index >= 0
    ensures result == r.handle.index
{
    r.handle.index
}

pub pure fn read_imported_handle_index(h store.Handle) Int
    requires h.index >= 0
    ensures result >= 0
{
    h.index
}
"""

    total_obls = 0
    with tempfile.TemporaryDirectory(prefix="taut_lean4_bytes_crossmod_") as td:
        td_path = Path(td)
        cases = [
            ("bytes_endian_audit", bytes_src, 7, ["def bytesReadU16Le", "def bytesWriteU32Le", "def bytesWriteU64Le"]),
            ("cross_mod_kw_audit", cross_mod_kw_src, 5, ["structure Handle where", "«attribute» : Int", "rec_taut : Int", "axiom_taut : Int"]),
        ]
        for name, src_text, min_obls, must_contain in cases:
            src_path = td_path / f"{name}.taut"
            src_path.write_text(src_text, encoding="utf-8")
            out_dir = td_path / f"lean4_{name}"
            exp = subprocess.run(
                [str(taut_bin), "check", str(src_path), "--export-lean4", str(out_dir)],
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            if exp.returncode != 0:
                return False, f"taut check --export-lean4 failed on `{name}`:\n{exp.stdout}\n{exp.stderr}"
            mf_path = out_dir / "lean4_manifest.json"
            if not mf_path.is_file():
                return False, f"missing `{mf_path}` for `{name}`"
            mf = json.loads(mf_path.read_text(encoding="utf-8"))
            obls = mf.get("obligations", [])
            if len(obls) < min_obls:
                return False, f"expected >= {min_obls} obligations for `{name}`, got {len(obls)}"
            spec_path = out_dir / mf["spec_file"]
            spec_raw = spec_path.read_text(encoding="utf-8")
            spec_code = strip_lean_comments(spec_raw)
            for needle in must_contain:
                if needle not in spec_code:
                    return False, f"`{name}` exported spec missing expected `{needle}`"
            for forbidden in (r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b"):
                if re.search(forbidden, spec_code, flags=re.MULTILINE):
                    return False, f"`{name}` exported spec contains forbidden `{forbidden}`"
            vp = subprocess.run(
                [str(taut_bin), "verify-proofs", str(out_dir), "--solver", "lean4"],
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            if vp.returncode != 0:
                return False, f"verify-proofs --solver lean4 failed on `{name}`:\n{vp.stdout}\n{vp.stderr}"
            if lean_bin:
                m_ns = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", spec_raw, flags=re.MULTILINE)
                ns = m_ns.group(1) if m_ns else mf.get("module_name", "TautSpec")
                thm_names = [f"{ns}.{o['lean_theorem_name']}" for o in obls]
                audit_lean = out_dir / f"Audit_{name}.lean"
                audit_lean.write_text(
                    spec_raw + "\n" + "\n".join(f"#print axioms {t}" for t in thm_names) + "\n",
                    encoding="utf-8",
                )
                proc = subprocess.run([lean_bin, str(audit_lean)], capture_output=True, text=True, timeout=120)
                if proc.returncode != 0:
                    return False, f"Lean 4 rejected `{name}`:\n{proc.stdout}\n{proc.stderr}"
                ok, err = check_axioms_stdout(proc.stdout, thm_names)
                if not ok:
                    return False, f"`{name}` axiom violation: {err}"
            total_obls += len(obls)
    mode = "live" if lean_bin else "static"
    return True, f"Gate2d({mode} {total_obls}/{total_obls} Bytes+CrossModKw)"


def gate2b_verifythis_loops(taut_bin: Path, lean_bin: str | None) -> tuple[bool, str]:
    env = dict(os.environ)
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"
    total_obls = 0
    with tempfile.TemporaryDirectory(prefix="taut_lean4_loops_") as td:
        for rel in VERIFYTHIS_LOOP_BENCHMARKS:
            src = ROOT / rel
            if not src.is_file():
                return False, f"missing VerifyThis benchmark `{src}`"
            out_dir = Path(td) / src.stem
            exp = subprocess.run(
                [str(taut_bin), "check", str(src), "--export-lean4", str(out_dir)],
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            if exp.returncode != 0:
                return False, f"taut check --export-lean4 failed on `{rel}`:\n{exp.stdout}\n{exp.stderr}"
            mf_path = out_dir / "lean4_manifest.json"
            if not mf_path.is_file():
                return False, f"missing `{mf_path}` for `{rel}`"
            mf = json.loads(mf_path.read_text(encoding="utf-8"))
            obls = mf.get("obligations", [])
            if len(obls) < 2:
                return False, f"expected >= 2 loop-invariant VCs for `{rel}`, got {len(obls)}"
            spec_path = out_dir / mf["spec_file"]
            spec_code = strip_lean_comments(spec_path.read_text(encoding="utf-8"))
            for forbidden in (r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b"):
                if re.search(forbidden, spec_code, flags=re.MULTILINE):
                    return False, f"loop-VC export for `{rel}` contains forbidden `{forbidden}`"
            vp = subprocess.run(
                [str(taut_bin), "verify-proofs", str(out_dir), "--solver", "lean4"],
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            if vp.returncode != 0:
                return False, f"verify-proofs --solver lean4 failed on `{rel}`:\n{vp.stdout}\n{vp.stderr}"
            if lean_bin:
                spec_raw = spec_path.read_text(encoding="utf-8")
                m_ns = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", spec_raw, flags=re.MULTILINE)
                ns = m_ns.group(1) if m_ns else mf.get("module_name", "TautSpec")
                thm_names = [f"{ns}.{o['lean_theorem_name']}" for o in obls]
                audit_lean = out_dir / "AuditLoopAxioms.lean"
                audit_lean.write_text(
                    spec_raw + "\n" + "\n".join(f"#print axioms {t}" for t in thm_names) + "\n",
                    encoding="utf-8",
                )
                proc = subprocess.run([lean_bin, str(audit_lean)], capture_output=True, text=True, timeout=120)
                if proc.returncode != 0:
                    return False, f"Lean 4 rejected loop VCs for `{rel}`:\n{proc.stdout}\n{proc.stderr}"
                ok, err = check_axioms_stdout(proc.stdout, thm_names)
                if not ok:
                    return False, f"loop VC axiom violation in `{rel}`: {err}"
            total_obls += len(obls)
    mode = "live" if lean_bin else "static"
    return True, f"Gate2b({mode} {len(VERIFYTHIS_LOOP_BENCHMARKS)}/{len(VERIFYTHIS_LOOP_BENCHMARKS)} VerifyThis loops, {total_obls} VCs)"


POSITIVE_CONFORMANCE_CASES = [
    {
        "name": "arith_let_ite",
        "taut_src": """pub fn main() Int {
    let a = 7
    let b = 12
    if a < b { a + b } else { a }
}
""",
        "expected_val": 19,
        "lean_expr": ".letIn (.litInt 7) (.letIn (.litInt 12) (.ite (.lt (.var 1) (.var 0)) (.add (.var 1) (.var 0)) (.var 1)))",
        "lean_ty": ".int",
        "lean_typing_proof": """by
  refine .letIn .nil (.litInt 7 trivial) ?_
  refine .letIn (.copy rfl .nil) (.litInt 12 ⟨rfl, trivial⟩) ?_
  refine .ite (.copy rfl (.copy rfl .nil)) ?_ ?_ ?_
  · refine .lt (.copy rfl (.copy rfl .nil)) ?_ ?_
    · exact .var (.succUnr rfl (.zero trivial)) (fun _ => rfl)
    · exact .var (.zero ⟨rfl, trivial⟩) (fun _ => rfl)
  · refine .add (.copy rfl (.copy rfl .nil)) ?_ ?_
    · exact .var (.succUnr rfl (.zero trivial)) (fun _ => rfl)
    · exact .var (.zero ⟨rfl, trivial⟩) (fun _ => rfl)
  · exact .var (.succUnr rfl (.zero trivial)) (fun _ => rfl)""",
        "lean_eval_proof": """by
  simpa using Eval.letIn (Eval.litInt [] 7) (Eval.letIn (Eval.litInt [.int 7] 12)
    (Eval.iteTrue (Eval.lt (Eval.var (i := 1) (v := .int 7) rfl) (Eval.var (i := 0) (v := .int 12) rfl))
      (Eval.add (Eval.var (i := 1) (v := .int 7) rfl) (Eval.var (i := 0) (v := .int 12) rfl))))""",
        "created": 0,
        "consumed": 0,
    },
    {
        "name": "refined_positive",
        "taut_src": """alias Pos = Int where self > 0

pure fn make_pos() Pos {
    let x = 5
    x + 9
}

pub fn main() Int {
    make_pos()
}
""",
        "expected_val": 14,
        "lean_expr": ".refine (fun n => decide (n > 0)) (.letIn (.litInt 5) (.add (.var 0) (.litInt 9)))",
        "lean_ty": ".refined (fun n => decide (n > 0))",
        "lean_typing_proof": """by
  refine .refine ?_ ?_
  · refine .letIn .nil (.litInt 5 trivial) ?_
    refine .add (.copy rfl .nil) (.var (.zero trivial) (fun _ => rfl)) (.litInt 9 ⟨rfl, trivial⟩)
  · intro ρ n c d hρ he
    cases he with
    | letIn h1 h2 =>
      cases h1
      cases h2 with
      | add ha hb =>
        cases ha with | var hg =>
          cases hg
          cases hb
          decide""",
        "lean_eval_proof": """by
  simpa using Eval.refine (p := fun n => decide (n > 0))
    (Eval.letIn (Eval.litInt [] 5) (Eval.add (Eval.var (i := 0) (v := .int 5) rfl) (Eval.litInt [.int 5] 9)))""",
        "created": 0,
        "consumed": 0,
    },
    {
        "name": "linear_exact_once",
        "taut_src": """@linear record Tok {
    id Int
}

impl Tok {
    pub fn open(id Int) Tok {
        Tok { id }
    }

    pub fn consume(self) Int {
        self.id - self.id
    }
}

pub fn main() Int {
    let t = Tok.open(1)
    t.consume()
}
""",
        "expected_val": 0,
        "lean_expr": ".letIn .mkLin (.consumeLin (.var 0))",
        "lean_ty": ".int",
        "lean_typing_proof": """by
  refine .letIn .nil (.mkLin trivial) ?_
  exact .consumeLin (.var (.zero trivial) (fun h => nomatch h))""",
        "lean_eval_proof": """by
  exact .letIn (.mkLin _) (.consumeLin (.var rfl))""",
        "created": 1,
        "consumed": 1,
    },
    {
        "name": "ghost_non_interference",
        "taut_src": """pub fn main() Int {
    let x = 10
    ghost {
        let g = x + 100
        assert g == 110
    }
    x + 5
}
""",
        "expected_val": 15,
        "lean_expr": ".letIn (.litInt 10) (.ghostBlock (.add (.var 0) (.litInt 100)) (.add (.var 0) (.litInt 5)))",
        "lean_ty": ".int",
        "lean_typing_proof": """by
  refine .letIn .nil (.litInt 10 trivial) ?_
  refine .ghostBlock (τg := .int) ?_ ?_
  · exact .add (.copy rfl .nil) (.var (.zero trivial) (fun _ => rfl)) (.litInt 100 ⟨rfl, trivial⟩)
  · exact .add (.copy rfl .nil) (.var (.zero trivial) (fun _ => rfl)) (.litInt 5 ⟨rfl, trivial⟩)""",
        "lean_eval_proof": """by
  simpa using Eval.letIn (Eval.litInt [] 10)
    (Eval.ghostBlock (g := .add (.var 0) (.litInt 100))
      (Eval.add (Eval.var (i := 0) (v := .int 10) rfl) (Eval.litInt [.int 10] 5)))""",
        "created": 0,
        "consumed": 0,
    },
]

NEGATIVE_CONFORMANCE_CASES = [
    {
        "name": "reject_linear_leak",
        "taut_src": """@linear record Tok {
    id Int
}

pub fn main() Int {
    let t = Tok { id = 1 }
    42
}
""",
        "lean_expr": ".letIn .mkLin (.litInt 42)",
        "lean_reject_proof": """by
  rintro ⟨τ, h⟩
  cases h with
  | letIn hs h1 h2 =>
    cases hs
    cases h1
    cases h2 with
    | litInt _ hu => exact absurd hu.1 (by decide)""",
    },
    {
        "name": "reject_linear_double_consume",
        "taut_src": """@linear record Tok {
    id Int
}

impl Tok {
    pub fn consume(self) Int {
        self.id - self.id
    }
}

pub fn main() Int {
    let t = Tok { id = 1 }
    t.consume() + t.consume()
}
""",
        "lean_expr": ".letIn .mkLin (.add (.consumeLin (.var 0)) (.consumeLin (.var 0)))",
        "lean_reject_proof": """by
  rintro ⟨τ, h⟩
  cases h with
  | letIn hs h1 h2 =>
    cases hs
    cases h1
    cases h2 with
    | add hs2 ha hb =>
      cases hs2 with
      | copy hu _ => exact absurd hu (by decide)
      | left _ =>
        cases hb with | consumeLin hbv => cases hbv with | var hbl _ => cases hbl
      | right _ =>
        cases ha with | consumeLin hav => cases hav with | var hal _ => cases hal""",
    },
    {
        "name": "reject_refinement_violation",
        "taut_src": """alias Pos = Int where self > 0

pub pure fn bad_pos() Pos {
    -3
}
""",
        "lean_expr": ".refine (fun n => decide (n > 0)) (.litInt (-3))",
        "lean_reject_proof": """by
  rintro ⟨τ, h⟩
  cases h with
  | refine _ hvalid =>
    have hv := hvalid [] (-3) 0 0 .nil (.litInt [] (-3))
    exact absurd hv (by decide)""",
    },
    {
        "name": "reject_ghost_uses_linear",
        "taut_src": """@linear record Tok {
    id Int
}

impl Tok {
    pub fn consume(self) Int {
        self.id - self.id
    }
}

pub fn main() Int {
    let t = Tok { id = 1 }
    ghost {
        let _ = t.consume()
    }
    t.consume()
}
""",
        "lean_expr": ".letIn .mkLin (.ghostBlock (.consumeLin (.var 0)) (.consumeLin (.var 0)))",
        "lean_reject_proof": """by
  rintro ⟨τ, h⟩
  cases h with
  | letIn hs h1 h2 =>
    cases hs
    cases h1
    cases h2 with
    | ghostBlock hg _ => cases hg""",
    },
]


def gate3_live_conformance(taut_bin: Path, lean_bin: str | None) -> tuple[bool, str]:
    env = dict(os.environ)
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"

    observed_vals: dict[str, int] = {}
    with tempfile.TemporaryDirectory(prefix="taut_lean4_conf_") as td:
        tdir = Path(td)
        # Step A: Execute all 8 cases through REAL Rust `taut check` (+ `taut run --backend mir` for positives).
        for case in POSITIVE_CONFORMANCE_CASES:
            src_path = tdir / f"pos_{case['name']}.taut"
            src_path.write_text(case["taut_src"], encoding="utf-8")
            chk = subprocess.run(
                [str(taut_bin), "check", str(src_path)],
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            if chk.returncode != 0:
                return False, f"Gate3 positive `{case['name']}` failed `taut check`:\n{chk.stdout}\n{chk.stderr}"
            run = subprocess.run(
                [str(taut_bin), "run", "--backend", "mir", str(src_path)],
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            if run.returncode != 0:
                return False, f"Gate3 positive `{case['name']}` failed `taut run --backend mir`:\n{run.stdout}\n{run.stderr}"
            m = MIR_RET_RE.search(run.stdout)
            if not m:
                return False, f"Gate3 positive `{case['name']}` missing `main() => N` in MIR output:\n{run.stdout}"
            val = int(m.group(1))
            if val != case["expected_val"]:
                return False, f"Gate3 positive `{case['name']}` MIR value {val} != expected {case['expected_val']}"
            observed_vals[case["name"]] = val

        for case in NEGATIVE_CONFORMANCE_CASES:
            src_path = tdir / f"neg_{case['name']}.taut"
            src_path.write_text(case["taut_src"], encoding="utf-8")
            chk = subprocess.run(
                [str(taut_bin), "check", str(src_path)],
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            if chk.returncode == 0:
                return False, f"Gate3 negative `{case['name']}` MUST FAIL `taut check`, but passed!\n{chk.stdout}"

        if not lean_bin:
            total_cases = len(POSITIVE_CONFORMANCE_CASES) + len(NEGATIVE_CONFORMANCE_CASES)
            return True, f"Gate3(rust-only {total_cases}/{total_cases} conformance)"

        # Step B: Synthesize live `CoreTautConformance.lean` importing the exact `CoreTautSoundness.lean`
        # definitions and machine-checking every observed Rust MIR return value & negative rejection!
        chunks = [PROOF_FILE.read_text(encoding="utf-8"), "\nnamespace CoreTautConformance\nopen CoreTaut\n"]
        thm_names: list[str] = []
        for case in POSITIVE_CONFORMANCE_CASES:
            nm = case["name"]
            val = observed_vals[nm]
            t_ty = f"conformance_pos_{nm}_typed"
            t_ev = f"conformance_pos_{nm}_matches_rust_mir"
            thm_names.extend([f"CoreTautConformance.{t_ty}", f"CoreTautConformance.{t_ev}"])
            chunks.append(
                f"theorem {t_ty} : HasType [] .rt ({case['lean_expr']}) ({case['lean_ty']}) :=\n"
                f"  {case['lean_typing_proof']}\n\n"
                f"theorem {t_ev} : Eval [] ({case['lean_expr']}) (.int ({val})) {case['created']} {case['consumed']} :=\n"
                f"  {case['lean_eval_proof']}\n"
            )
            if nm == "ghost_non_interference":
                t_gh = f"conformance_pos_{nm}_erased_matches_rust_mir"
                thm_names.append(f"CoreTautConformance.{t_gh}")
                chunks.append(
                    f"theorem {t_gh} : Eval [] (eraseGhost ({case['lean_expr']})) (.int ({val})) 0 0 :=\n"
                    f"  (ghost_non_interference [] ({case['lean_expr']}) (.int ({val})) 0 0).mp {t_ev}\n"
                )
        for case in NEGATIVE_CONFORMANCE_CASES:
            nm = case["name"]
            t_rej = f"conformance_neg_{nm}_rejected"
            thm_names.append(f"CoreTautConformance.{t_rej}")
            chunks.append(
                f"theorem {t_rej} : ¬ ∃ τ, HasType [] .rt ({case['lean_expr']}) τ :=\n"
                f"  {case['lean_reject_proof']}\n"
            )
        # D-38 live instantiation checks exercising `subst_type_preservation` and `inout_frame_preservation`
        thm_names.extend([
            "CoreTautConformance.conformance_d38_generic_pair_inst",
            "CoreTautConformance.conformance_d38_inout_frame_step",
        ])
        chunks.append(
            "theorem conformance_d38_generic_pair_inst :\n"
            "    HasType [some .lin, some .int] .rt (.mkPair (.var 0) (.var 1)) (.pair .lin .int) := by\n"
            "  have hpoly : PolyHasType (fun k => decide (k = 1)) [some (.tvar 0), some (.tvar 1)] .rt\n"
            "      (.mkPair (.var 0) (.var 1)) (.pair (.tvar 0) (.tvar 1)) :=\n"
            "    .mkPair (.left (.right .nil))\n"
            "      (.var (.zero trivial) (fun h => nomatch h))\n"
            "      (.var (.succNone (.zero trivial)) (fun h => nomatch h))\n"
            "  have hkind : SubstRespectsKind (fun k => decide (k = 1)) (fun k => if k = 0 then .lin else .int) := by\n"
            "    intro k hk; cases k with | zero => simp at hk | succ _ => rfl\n"
            "  simpa [envSubst, PolyTy.subst] using subst_type_preservation hkind hpoly\n\n"
            "theorem conformance_d38_inout_frame_step :\n"
            "    ∃ v' c d,\n"
            "      Eval [.int 10, .linTok] (.add (.var 0) (.litInt 5)) v' c d ∧\n"
            "      (∀ j, j ≠ 0 → (storeUpdate [.int 10, .linTok] 0 v')[j]? = ([.int 10, .linTok] : Store)[j]?) ∧\n"
            "      StoreTyped [some .int, some .lin] (storeUpdate [.int 10, .linTok] 0 v') ∧\n"
            "      storeLinCount (storeUpdate [.int 10, .linTok] 0 v') + d = storeLinCount [.int 10, .linTok] + c := by\n"
            "  refine inout_frame_preservation (Γ := [some .int, some .lin]) (k := 0) (τ := .int)\n"
            "    .zero (.consSome (.int 10) (.consSome .lin .nil)) ?_\n"
            "  exact .add (.copy rfl (.none .nil)) (.var (.zero trivial) (fun _ => rfl)) (.litInt 5 ⟨rfl, trivial⟩)\n"
        )
        chunks.append("end CoreTautConformance\n")
        for t in thm_names:
            chunks.append(f"#print axioms {t}\n")

        conf_lean = tdir / "CoreTautConformance.lean"
        conf_lean.write_text("\n".join(chunks), encoding="utf-8")
        proc = subprocess.run([lean_bin, str(conf_lean)], capture_output=True, text=True, timeout=120)
        if proc.returncode != 0:
            return False, f"Lean 4 rejected live conformance file:\n{proc.stdout}\n{proc.stderr}"
        ok, err = check_axioms_stdout(proc.stdout, thm_names)
        if not ok:
            return False, f"Gate3 conformance axiom violation: {err}"
        total_cases = len(POSITIVE_CONFORMANCE_CASES) + len(NEGATIVE_CONFORMANCE_CASES)
        return True, f"Gate3(live {total_cases}/{total_cases} Rust<->Lean conformance, {len(thm_names)} thms)"


def main() -> int:
    ap = argparse.ArgumentParser(description="Audit Lean 4 soundness, compiler export, and Rust<->Lean conformance")
    ap.add_argument("--taut-bin", default=None, help="Path to taut CLI binary")
    args = ap.parse_args()

    lean_bin = shutil.which("lean")
    taut_bin = find_taut_bin(args.taut_bin)

    summaries: list[str] = []

    ok1, msg1 = gate1_metatheory(lean_bin)
    if not ok1:
        print(f"FAIL [Gate 1]: {msg1}", file=sys.stderr)
        return 1
    summaries.append(msg1)

    if taut_bin is not None:
        ok2, msg2 = gate2_compiler_export(taut_bin, lean_bin)
        if not ok2:
            print(f"FAIL [Gate 2]: {msg2}", file=sys.stderr)
            return 1
        summaries.append(msg2)

        ok2b, msg2b = gate2b_verifythis_loops(taut_bin, lean_bin)
        if not ok2b:
            print(f"FAIL [Gate 2b]: {msg2b}", file=sys.stderr)
            return 1
        summaries.append(msg2b)

        ok2c, msg2c = gate2c_verified_rt_math(taut_bin, lean_bin)
        if not ok2c:
            print(f"FAIL [Gate 2c]: {msg2c}", file=sys.stderr)
            return 1
        summaries.append(msg2c)

        ok2d, msg2d = gate2d_bytes_and_cross_module_export(taut_bin, lean_bin)
        if not ok2d:
            print(f"FAIL [Gate 2d]: {msg2d}", file=sys.stderr)
            return 1
        summaries.append(msg2d)

        ok3, msg3 = gate3_live_conformance(taut_bin, lean_bin)
        if not ok3:
            print(f"FAIL [Gate 3]: {msg3}", file=sys.stderr)
            return 1
        summaries.append(msg3)
    else:
        summaries.append("Gate2+3(skipped: taut binary not built yet)")

    mode = "LIVE machine-checked" if lean_bin else "static; `lean` not installed"
    print(
        f"Lean 4 Core Taut Soundness Audit PASS ({mode}): "
        + " | ".join(summaries)
        + ", 0 sorryAx, 0 custom axioms"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
