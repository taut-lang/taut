#!/usr/bin/env python3
"""Mechanized Lean 4 Core Taut Soundness Proof Auditor (D-32).

Enforces:
  1. Static integrity on `proofs/lean4/CoreTautSoundness.lean`:
     - ZERO `sorry`, ZERO `admit`, ZERO custom `axiom` declarations.
     - All 7 top-level Core Taut metatheorems present with `#print axioms` checks.
  2. Live Lean 4 machine-checking (whenever `lean` is installed on PATH):
     - Runs `lean proofs/lean4/CoreTautSoundness.lean` and asserts exit code 0.
     - Parses `#print axioms` output and fails closed on `sorryAx` or any non-standard axiom.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROOF_FILE = ROOT / "proofs" / "lean4" / "CoreTautSoundness.lean"

REQUIRED_THEOREMS = [
    "CoreTaut.env_split_lin_conservation",
    "CoreTaut.eval_type_soundness",
    "CoreTaut.refinement_soundness",
    "CoreTaut.linear_exact_once_conservation",
    "CoreTaut.ghost_non_interference",
    "CoreTaut.ghost_erasure_typing",
    "CoreTaut.core_taut_progress_and_preservation",
]

ALLOWED_STD_AXIOMS = {"propext", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    # Remove block comments `/- ... -/` and line comments `-- ...`
    out = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def main() -> int:
    if not PROOF_FILE.is_file():
        print(f"FAIL: missing `{PROOF_FILE}`", file=sys.stderr)
        return 1

    raw = PROOF_FILE.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)

    for forbidden in (r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b"):
        if re.search(forbidden, code, flags=re.MULTILINE):
            print(f"FAIL: forbidden keyword matching `{forbidden}` found in {PROOF_FILE}", file=sys.stderr)
            return 1

    for thm in REQUIRED_THEOREMS:
        if f"#print axioms {thm}" not in code:
            print(f"FAIL: missing `#print axioms {thm}` in {PROOF_FILE}", file=sys.stderr)
            return 1

    lean_bin = shutil.which("lean")
    if not lean_bin:
        print(
            f"Lean 4 Core Taut Soundness Audit PASS (static; `lean` not installed): "
            f"{len(REQUIRED_THEOREMS)}/7 metatheorems, 0 sorry, 0 custom axioms"
        )
        return 0

    proc = subprocess.run([lean_bin, str(PROOF_FILE)], capture_output=True, text=True, timeout=120)
    if proc.returncode != 0:
        print(f"FAIL: Lean 4 rejected `{PROOF_FILE}`:\n{proc.stdout}\n{proc.stderr}", file=sys.stderr)
        return 1

    verified_thms = 0
    for thm in REQUIRED_THEOREMS:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", proc.stdout)
        if not m:
            print(f"FAIL: missing `#print axioms` output for `{thm}`:\n{proc.stdout}", file=sys.stderr)
            return 1
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        bad = axioms - ALLOWED_STD_AXIOMS
        if bad:
            print(f"FAIL: theorem `{thm}` depends on disallowed axiom(s): {sorted(bad)}", file=sys.stderr)
            return 1
        verified_thms += 1

    print(
        f"Lean 4 Core Taut Soundness Audit PASS (LIVE machine-checked): "
        f"{verified_thms}/{len(REQUIRED_THEOREMS)} metatheorems, 0 sorryAx, 0 custom axioms"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
