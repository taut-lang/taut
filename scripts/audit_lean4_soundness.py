#!/usr/bin/env python3
"""Mechanized Lean 4 Soundness, Pure-Taut Compiler-Export & Live Conformance Auditor (D-32 / D-33).

Eliminates external/split-brain Lean 4 models via THREE coupled CI gates:

  Gate 1 — Core Taut Mechanized Metatheory (`proofs/lean4/CoreTautSoundness.lean`):
    - Static scan: ZERO `sorry`, ZERO `admit`, ZERO custom `axiom` declarations.
    - Live Lean 4 machine-check (when `lean` is installed): all 15 top-level metatheorems
      typecheck cleanly and `#print axioms` reports ONLY standard Lean kernel axioms.

  Gate 2 — Pure-Taut Compiler-Generated Proof Sync (`tautc check --export-lean4` + `verify-proofs`):
    - Checks `packages/taut-rt-core/rt_core.taut` at 100% `--proof-coverage --require-full-coverage`.
    - Exports a canonical SHA-256-sealed Lean 4 proof bundle (frame preservation, bounded linear
      Farkas contracts, negative-int contracts, and boolean resolution contracts) via Pure-Taut
      `tautc check --strict-coverage --export-lean4 <dir>`.
    - Machine-checks the exported bundle with ALL available solvers (`kernel`, `taut-lean`, `lean4`),
      checks `#print axioms`, AND verifies fail-closed rejection of tampered `.lean` proofs!

  Gate 3 — Live Pure-Taut Compiler <-> `CoreTautSoundness.lean` Conformance Sync:
    - Executes 8 Core Taut programs (4 well-typed + 4 ill-typed negative controls covering
      refinements, linear exact-once/leak/double-consume, and ghost non-interference) through
      real Pure-Taut `tautc check` & `tautc run --backend kova --opt O2`.
    - Auto-generates `CoreTautConformance.lean` directly against `CoreTautSoundness.lean` and
      machine-checks in Lean 4 that:
        * Positive cases: `HasType [] .rt e τ` AND `Eval [] e (.int <exact Kova value>) c d`
          (matching Pure-Taut Kova execution output bit-for-bit!).
        * Negative cases: Pure-Taut `tautc check` rejects AND Lean 4 proves `¬ ∃ τ, HasType [] .rt e τ`.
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

ALLOWED_STD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
MAIN_RET_RE = re.compile(r"main\(\)\s*=>\s*(-?\d+)")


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
    for cand in (ROOT / "target" / "release" / exe, ROOT / "target" / "debug" / exe):
        if cand.is_file():
            return cand
    return None


def find_taut_lean_bin() -> str | None:
    env_tl = os.environ.get("TAUT_LEAN_BIN")
    if env_tl and Path(env_tl).is_file():
        return env_tl
    w = shutil.which("taut-lean")
    if w:
        return w
    home_tl = Path.home() / ".local" / "bin" / "taut-lean"
    if home_tl.is_file():
        return str(home_tl)
    return None


def check_axioms_stdout(stdout: str, thms: list[str], strict_constructive: bool = False) -> tuple[bool, str]:
    for thm in thms:
        if re.search(rf"'{re.escape(thm)}' does not depend on any axioms", stdout):
            continue
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", stdout)
        if not m:
            return False, f"missing `#print axioms` output for `{thm}`:\n{stdout}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        allowed = (
            ALLOWED_STD_AXIOMS - {"Classical.choice"}
            if (strict_constructive and thm in CONSTRUCTIVE_THEOREMS)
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


GATE2_EXPORT_SPEC_TAUT = """pub record Counter {
    pub count int
    pub limit int
    where count >= 0
    where limit >= 0
    where count <= limit
}

fn reset_count(inout c Counter) {
    c.count = 0
}

pub pure fn bounded_add(a int, b int) int
    requires a >= 0 && a <= 100
    requires b >= 0 && b <= 100
    ensures result >= 0 && result <= 200
{
    a + b
}

pub pure fn neg_step(x int) int
    requires x == 0
    ensures (0 - 1) < x && result == x - 1
{
    x - 1
}

pub pure fn guard_bool(b bool) bool
    requires b
    ensures result
{
    b
}

pub pure fn guard_not_bool(b bool) bool
    requires !b
    ensures result
{
    !b
}

pub pure fn imply_bool(b bool) bool
    ensures result => b
{
    b
}
"""


def gate2_compiler_export(taut_bin: Path, lean_bin: str | None) -> tuple[bool, str]:
    if not RT_CORE_FILE.is_file():
        return False, f"missing `{RT_CORE_FILE}`"
    env = dict(os.environ)
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"

    # 2a. Verify production `packages/taut-rt-core/rt_core.taut` hits 100% full proof coverage.
    rt_chk = subprocess.run(
        [str(taut_bin), "check", "--proof-coverage", "--require-full-coverage", str(RT_CORE_FILE)],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if rt_chk.returncode != 0:
        return False, f"rt_core.taut failed 100% proof coverage:\n{rt_chk.stdout}\n{rt_chk.stderr}"

    # 2b. Export canonical Gate C3 SHA-256-sealed Lean 4 bundle & verify with kernel + taut-lean + lean4 + tamper reject.
    with tempfile.TemporaryDirectory(prefix="taut_lean4_gate2_") as td:
        tdir = Path(td)
        src_path = tdir / "verified_spec.taut"
        src_path.write_text(GATE2_EXPORT_SPEC_TAUT, encoding="utf-8")
        out_dir = tdir / "lean4"
        rec_out = tdir / "receipt.json"
        exp = subprocess.run(
            [
                str(taut_bin),
                "check",
                "--strict-coverage",
                "--receipt-out",
                str(rec_out),
                "--export-lean4",
                str(out_dir),
                str(src_path),
            ],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if exp.returncode != 0:
            return False, f"taut check --export-lean4 failed:\n{exp.stdout}\n{exp.stderr}"
        manifest_path = out_dir / "manifest.json"
        if not manifest_path.is_file():
            return False, f"missing `{manifest_path}` after --export-lean4"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        obls = manifest.get("obligations", [])
        if len(obls) < 7:
            return False, f"expected >= 7 exported obligations, got {len(obls)}"

        for lf in sorted(out_dir.glob("*.lean")):
            code = strip_lean_comments(lf.read_text(encoding="utf-8"))
            for forbidden in (r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b"):
                if re.search(forbidden, code, flags=re.MULTILINE):
                    return False, f"compiler-exported `{lf.name}` contains forbidden `{forbidden}`"

        solvers_checked = ["kernel"]
        vp_k = subprocess.run(
            [str(taut_bin), "verify-proofs", str(out_dir), "--solver", "kernel"],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if vp_k.returncode != 0:
            return False, f"verify-proofs --solver kernel failed:\n{vp_k.stdout}\n{vp_k.stderr}"

        tl_bin = find_taut_lean_bin()
        if tl_bin:
            env_tl = {**env, "TAUT_LEAN_BIN": tl_bin}
            vp_tl = subprocess.run(
                [str(taut_bin), "verify-proofs", str(out_dir), "--solver", "taut-lean"],
                cwd=ROOT,
                env=env_tl,
                capture_output=True,
                text=True,
                timeout=120,
            )
            if vp_tl.returncode != 0:
                return False, f"verify-proofs --solver taut-lean failed:\n{vp_tl.stdout}\n{vp_tl.stderr}"
            solvers_checked.append("taut-lean")

        if lean_bin:
            env_l4 = {**env, "LEAN_BIN": lean_bin}
            vp_l4 = subprocess.run(
                [str(taut_bin), "verify-proofs", str(out_dir), "--solver", "lean4"],
                cwd=ROOT,
                env=env_l4,
                capture_output=True,
                text=True,
                timeout=120,
            )
            if vp_l4.returncode != 0:
                return False, f"verify-proofs --solver lean4 failed:\n{vp_l4.stdout}\n{vp_l4.stderr}"
            solvers_checked.append("lean4")

        # Tampered negative control: corrupting an exported `.lean` file MUST be rejected fail-closed!
        tamper_dir = tdir / "lean4_tampered"
        shutil.copytree(out_dir, tamper_dir)
        lean_obls = sorted(p for p in tamper_dir.glob("*.lean") if p.name != "TautSpecDefs.lean")
        assert lean_obls, "missing per-obligation .lean files in bundle"
        lean_obls[0].write_text(lean_obls[0].read_text(encoding="utf-8") + "\n-- tampered\n", encoding="utf-8")
        vp_bad = subprocess.run(
            [str(taut_bin), "verify-proofs", str(tamper_dir), "--solver", "kernel"],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        if vp_bad.returncode == 0:
            return False, "CRITICAL: verify-proofs --solver kernel accepted tampered Lean 4 bundle!"

        return True, f"Gate2(rt_core=100% + {len(obls)}/{len(obls)} exported, solvers={'+'.join(solvers_checked)}, tamper=rejected)"


POSITIVE_CONFORMANCE_CASES = [
    {
        "name": "arith_let_ite",
        "taut_src": """pub fn main() int {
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
        "taut_src": """alias Pos = int where self > 0

pure fn make_pos() Pos {
    let x = 5
    x + 9
}

pub fn main() int {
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
        "taut_src": """@linear
pub record Tok {
    id int
}

impl Tok {
    pub fn open(id int) Tok {
        Tok { id = id }
    }

    @mem.consume
    pub fn consume(self) int {
        self.id - self.id
    }
}

pub fn main() int {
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
        "taut_src": """pub fn main() int {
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
        "taut_src": """@linear
pub record Tok {
    id int
}

pub fn main() int {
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
        "taut_src": """@linear
pub record Tok {
    id int
}

@mem.consume
pub fn consume_tok(t Tok) int {
    t.id - t.id
}

pub fn main() int {
    let t = Tok { id = 1 }
    consume_tok(t) + consume_tok(t)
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
        "taut_src": """alias Pos = int where self > 0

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
        "taut_src": """@linear
pub record Tok {
    id int
}

@mem.consume
pub fn consume_tok(t Tok) int {
    t.id - t.id
}

pub fn main() int {
    let t = Tok { id = 1 }
    ghost {
        let _ = consume_tok(t)
    }
    consume_tok(t)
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
        for case in POSITIVE_CONFORMANCE_CASES:
            src_path = tdir / f"pos_{case['name']}.taut"
            src_path.write_text(case["taut_src"], encoding="utf-8")
            chk = subprocess.run(
                [str(taut_bin), "check", "--allow-partial-coverage", str(src_path)],
                cwd=ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            if chk.returncode != 0:
                return False, f"Gate3 positive `{case['name']}` failed `taut check`:\n{chk.stdout}\n{chk.stderr}"
            run = subprocess.run(
                [
                    str(taut_bin),
                    "run",
                    "--allow-partial-coverage",
                    "--skip-verify",
                    "--backend",
                    "kova",
                    "--opt",
                    "O2",
                    str(src_path),
                ],
                cwd=ROOT,
                env={**env, "TAUT_PRINT_STATS": "1"},
                capture_output=True,
                text=True,
                timeout=60,
            )
            if run.returncode != case["expected_val"]:
                return False, f"Gate3 positive `{case['name']}` failed `taut run --backend kova` (rc={run.returncode}, expected={case['expected_val']}):\n{run.stdout}\n{run.stderr}"
            m = MAIN_RET_RE.search(run.stdout)
            if not m:
                return False, f"Gate3 positive `{case['name']}` missing `main() => N` in Kova output:\n{run.stdout}"
            val = int(m.group(1))
            if val != case["expected_val"]:
                return False, f"Gate3 positive `{case['name']}` Kova value {val} != expected {case['expected_val']}"
            observed_vals[case["name"]] = val

        for case in NEGATIVE_CONFORMANCE_CASES:
            src_path = tdir / f"neg_{case['name']}.taut"
            src_path.write_text(case["taut_src"], encoding="utf-8")
            chk = subprocess.run(
                [str(taut_bin), "check", "--allow-partial-coverage", str(src_path)],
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
            return True, f"Gate3(compiler-only {total_cases}/{total_cases} conformance)"

        chunks = [PROOF_FILE.read_text(encoding="utf-8"), "\nnamespace CoreTautConformance\nopen CoreTaut\n"]
        thm_names: list[str] = []
        for case in POSITIVE_CONFORMANCE_CASES:
            nm = case["name"]
            val = observed_vals[nm]
            t_ty = f"conformance_pos_{nm}_typed"
            t_ev = f"conformance_pos_{nm}_matches_kova"
            thm_names.extend([f"CoreTautConformance.{t_ty}", f"CoreTautConformance.{t_ev}"])
            chunks.append(
                f"theorem {t_ty} : HasType [] .rt ({case['lean_expr']}) ({case['lean_ty']}) :=\n"
                f"  {case['lean_typing_proof']}\n\n"
                f"theorem {t_ev} : Eval [] ({case['lean_expr']}) (.int ({val})) {case['created']} {case['consumed']} :=\n"
                f"  {case['lean_eval_proof']}\n"
            )
            if nm == "ghost_non_interference":
                t_gh = f"conformance_pos_{nm}_erased_matches_kova"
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
        return True, f"Gate3(live {total_cases}/{total_cases} Pure-Taut<->Lean conformance, {len(thm_names)} thms)"


def main() -> int:
    ap = argparse.ArgumentParser(description="Audit Lean 4 soundness, compiler export, and Pure-Taut<->Lean conformance")
    ap.add_argument("--taut-bin", default=None, help="Path to taut CLI binary")
    args = ap.parse_args()

    lean_bin = os.environ.get("LEAN_BIN") or shutil.which("lean")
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
