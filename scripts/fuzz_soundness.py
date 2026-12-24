#!/usr/bin/env python3
"""Deterministic differential soundness fuzzer for the Pure-Taut verifier (`tautc`).

Hunts for FALSE GREENS (soundness bugs where the verifier reports `ok: true` with 0 unproved
obligations on an unsound program, or where a verified-PASS program traps at runtime, violates
its `ensures` postcondition, or disagrees with the exact Python reference oracle).

Covers 7 bug families:
  1. Refinement Smuggling across all 5 introduction boundaries (let/var, reassign, return,
     call arg, record literal + field mutation + local/inout record-where escape).
  2. Arithmetic / Division / Narrow-Int / Shift / Wrapping edge cases.
  3. Callee Contract, Recursion Circularity & Early-Return smuggling.
  4. Container Bounds & Off-by-One Loop hazards.
  5. MVS Aliasing & Branch/Loop Mutation Invalidation.
  6. Random Expression, Record & Branch Differential Oracle (compiled & executed via Kova).
  7. IEEE-754 `Finite[Float32/64]` & `UnitInterval[Float32/64]` Soundness (Milestone F1).

Usage:
  python3 scripts/fuzz_soundness.py --seed 20261222 --cases 300
  python3 scripts/fuzz_soundness.py --seed 20261222 --quick
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Callable, Optional


I64_MIN = -(1 << 63)
I64_MAX = (1 << 63) - 1


@dataclasses.dataclass
class AdversarialCase:
    case_id: str
    family: str
    title: str
    source: str
    expect_reject: bool = True
    note: str = ""


@dataclasses.dataclass
class DiffOracleCase:
    case_id: str
    family: str
    title: str
    fn_name: str
    source: str
    test_inputs: list[tuple[int, ...]]
    py_eval: Callable[..., Optional[int]]
    py_ensures: Callable[..., bool]
    arg_types: tuple[str, ...]


@dataclasses.dataclass
class FalseGreen:
    case_id: str
    family: str
    title: str
    reason: str
    snippet: str


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def find_stage0_taut(root: Path) -> Optional[Path]:
    for rel in ("target/release/bin/taut", "target/release/taut"):
        p = root / rel
        if p.is_file() and os.access(p, os.X_OK):
            return p
    return None


def latest_compiler_mtime(root: Path) -> float:
    latest = 0.0
    for sub in (
        "packages/taut-compiler/verify",
        "packages/taut-compiler/driver",
        "packages/taut-compiler/syntax",
        "packages/taut-compiler/mir",
    ):
        d = root / sub
        if not d.is_dir():
            continue
        for f in d.glob("*.taut"):
            if f.name.endswith("_test.taut"):
                continue
            mt = f.stat().st_mtime
            if mt > latest:
                latest = mt
    return latest


def ensure_tautc_binary(root: Path, explicit_bin: Optional[str], force_rebuild: bool) -> Path:
    if explicit_bin:
        p = Path(explicit_bin).resolve()
        if not p.is_file():
            raise RuntimeError(f"specified --tautc-bin does not exist: {p}")
        return p

    work_dir = Path("/tmp/taut_soundness_fuzz")
    work_dir.mkdir(parents=True, exist_ok=True)
    bin_path = work_dir / "tautc"
    src_mtime = latest_compiler_mtime(root)

    if not force_rebuild and bin_path.is_file() and bin_path.stat().st_mtime >= src_mtime:
        return bin_path

    stage0 = find_stage0_taut(root)
    if stage0 is None:
        raise RuntimeError(
            "Stage-0 `taut` binary not found in target/release/{bin/,}taut. "
            "Run `python3 scripts/fetch_stage0.py --dest target/release` first."
        )

    cli_path = root / "packages/taut-compiler/driver/cli.taut"
    sys.stderr.write(f"[fuzz] Building standalone tautc -> {bin_path} ...\n")
    sys.stderr.flush()
    env = os.environ.copy()
    env.setdefault("TAUT_KOVA_JOBS", "1")
    cmd = [str(stage0), "build", "--backend", "kova", "--opt", "O0", str(cli_path), "-o", str(bin_path)]
    res = subprocess.run(cmd, cwd=str(root), env=env, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Failed to build tautc:\n{res.stdout}\n{res.stderr}")
    return bin_path


def run_verify(tautc_bin: Path, src: str, tmp_dir: Path, stem: str) -> tuple[bool, dict]:
    taut_file = tmp_dir / f"{stem}.taut"
    taut_file.write_text(src + "\n", encoding="utf-8")
    res = subprocess.run(
        [
            str(tautc_bin),
            "check",
            "--allow-partial-coverage",
            "--checked-overflow",
            "--json",
            str(taut_file),
        ],
        capture_output=True,
        text=True,
        timeout=30,
    )
    data: dict = {}
    try:
        data = json.loads(res.stdout)
    except Exception:
        data = {"raw_stdout": res.stdout[:400], "raw_stderr": res.stderr[:400]}
    ok = (
        res.returncode == 0
        and data.get("ok") is True
        and data.get("clauses_refuted", 0) == 0
        and data.get("clauses_unsupported", 0) == 0
    )
    return ok, data


# ============================================================================
# Family 1: Refinement Smuggling Across All 5 Introduction Boundaries
# ============================================================================

def build_family1_refinement_smuggling(rng: random.Random) -> list[AdversarialCase]:
    cases: list[AdversarialCase] = []

    def add(cid: str, title: str, src: str, expect_reject: bool = True) -> None:
        cases.append(AdversarialCase(cid, "1_refinement_smuggling", title, src, expect_reject))

    # --- 1A. Parameterized integer refinements: NonNegative / Positive / NonZero (all 5 boundaries) ---
    ref_specs = [
        ("nn", "NonNegative[Int]", "-1", "5", "x >= 0"),
        ("pos", "Positive[Int]", "0", "5", "x >= 1"),
        ("pos_neg", "Positive[Int]", "-3", "5", "x >= 1"),
        ("nz", "NonZero[Int]", "0", "5", "x != 0"),
        ("nn_i8_hi", "NonNegative[Int8]", "200", "5", "x >= 0 && x <= 127"),
        ("nn_i8_lo", "NonNegative[Int8]", "-1", "5", "x >= 0 && x <= 127"),
        ("pos_u8_hi", "Positive[UInt8]", "300", "5", "x >= 1 && x <= 255"),
        ("pos_u8_lo", "Positive[UInt8]", "0", "5", "x >= 1 && x <= 255"),
    ]
    for tag, rty, bad_v, good_v, _inv in ref_specs:
        # Boundary 1: let / var
        add(
            f"f1_{tag}_let",
            f"let x {rty} = {bad_v}",
            f"pub pure fn f() Int {{\n    let x {rty} = {bad_v}\n    x\n}}",
        )
        add(
            f"f1_{tag}_var",
            f"var x {rty} = {bad_v}",
            f"pub pure fn f() Int {{\n    var x {rty} = {bad_v}\n    x\n}}",
        )
        # Boundary 2: reassignment & inout reassignment
        add(
            f"f1_{tag}_reassign",
            f"var x {rty} = {good_v}; x = {bad_v}",
            f"pub pure fn f() Int {{\n    var x {rty} = {good_v}\n    x = {bad_v}\n    x\n}}",
        )
        add(
            f"f1_{tag}_inout_reassign",
            f"inout x {rty}; x = {bad_v}",
            f"pub fn corrupt(inout x {rty}) {{\n    x = {bad_v}\n}}",
        )
        # Boundary 3: return / tail
        add(
            f"f1_{tag}_return_tail",
            f"fn() {rty} {{ {bad_v} }}",
            f"pub pure fn f() {rty} {{\n    {bad_v}\n}}",
        )
        add(
            f"f1_{tag}_return_early",
            f"fn(c Bool) {rty} early return {bad_v}",
            f"pub pure fn f(c Bool) {rty} {{\n    if c {{ return {bad_v} }}\n    {good_v}\n}}",
        )
        # Boundary 4: call-site arg (direct fn + method)
        add(
            f"f1_{tag}_call_arg",
            f"callee({bad_v}) for param {rty}",
            f"pub pure fn sink(v {rty}) Int {{ v }}\npub pure fn f() Int {{ sink({bad_v}) }}",
        )
        add(
            f"f1_{tag}_method_arg",
            f"obj.sink({bad_v}) for param {rty}",
            (
                f"pub record S {{ pub k Int }}\n"
                f"impl S {{ pub pure fn sink(self, v {rty}) Int {{ v }} }}\n"
                f"pub pure fn f(s S) Int {{ s.sink({bad_v}) }}"
            ),
        )
        # Boundary 5: record literal & field mutation
        add(
            f"f1_{tag}_rec_lit",
            f"Rec {{ v = {bad_v} }} for field {rty}",
            f"pub record Box {{ pub v {rty} }}\npub pure fn f() Int {{ let b = Box {{ v = {bad_v} }}; b.v }}",
        )
        add(
            f"f1_{tag}_rec_field_mut",
            f"b.v = {bad_v} for field {rty}",
            f"pub record Box {{ pub v {rty} }}\npub pure fn f() Int {{ var b = Box {{ v = {good_v} }}; b.v = {bad_v}; b.v }}",
        )

    # Compound assign violating NonNegative / Positive / NonZero
    add(
        "f1_nn_compound_sub",
        "var x NonNegative[Int] = 5; x -= 10",
        "pub pure fn f() Int {\n    var x NonNegative[Int] = 5\n    x -= 10\n    x\n}",
    )
    add(
        "f1_pos_compound_sub",
        "var x Positive[Int] = 5; x -= 5",
        "pub pure fn f() Int {\n    var x Positive[Int] = 5\n    x -= 5\n    x\n}",
    )
    add(
        "f1_nz_compound_sub",
        "var x NonZero[Int] = 5; x -= 5",
        "pub pure fn f() Int {\n    var x NonZero[Int] = 5\n    x -= 5\n    x\n}",
    )
    # Branching let violating NonNegative
    add(
        "f1_nn_branch_let",
        "let x NonNegative[Int] = if c { -1 } else { 1 }",
        "pub pure fn f(c Bool) Int {\n    let x NonNegative[Int] = if c { -1 } else { 1 }\n    x\n}",
    )
    # NonZero division smuggling exploit
    add(
        "f1_nz_div_smuggle",
        "safe_div(10, 0) via NonZero[Int]",
        "pub pure fn safe_div(a Int, d NonZero[Int]) Int requires a >= -1000 && a <= 1000 { a / d }\npub pure fn exploit() Int { safe_div(10, 0) }",
    )

    # --- 1B. Nominal `type Name = Base where <pred>` ---
    add(
        "f1_nom_port_lo",
        "Port.from(-1)",
        "pub type Port = Int where self >= 0 && self <= 65535\npub pure fn f() Port { Port.from(-1) }",
    )
    add(
        "f1_nom_port_hi",
        "Port.from(65536)",
        "pub type Port = Int where self >= 0 && self <= 65535\npub pure fn f() Port { Port.from(65536) }",
    )
    add(
        "f1_nom_nonempty_zero",
        "NonEmptyIdx.from(0)",
        "pub type NonEmptyIdx = Int where self >= 1\npub pure fn f() NonEmptyIdx { NonEmptyIdx.from(0) }",
    )
    add(
        "f1_nom_nz_from_zero",
        "NonZeroId.from(0) (non-interval where self != 0)",
        "pub type NonZeroId = Int where self != 0\npub pure fn f() NonZeroId { NonZeroId.from(0) }",
    )
    add(
        "f1_nom_nz_from_unknown",
        "NonZeroId.from(x) (unconstrained x)",
        "pub type NonZeroId = Int where self != 0\npub pure fn f(x Int) NonZeroId { NonZeroId.from(x) }",
    )
    add(
        "f1_nom_narrow_u16_hi",
        "SmallPort.from(70000) where SmallPort = UInt16 where self >= 1",
        (
            "pub type SmallPort = UInt16 where self >= 1\n"
            "pub pure fn read(p SmallPort) Int ensures result <= 65535 { p.raw() }\n"
            "pub pure fn exploit() Int ensures result <= 65535 { read(SmallPort.from(70000)) }"
        ),
    )
    add(
        "f1_nom_unsat_where",
        "Unsat.from(5) where self > 10 && self < 5",
        "pub type Unsat = Int where self > 10 && self < 5\npub pure fn f() Unsat { Unsat.from(5) }",
    )
    add(
        "f1_nom_compound_where_ne",
        "PortNo80.from(80) where self >= 1 && self <= 65535 && self != 80",
        "pub type PortNo80 = Int where self >= 1 && self <= 65535 && self != 80\npub pure fn f() PortNo80 { PortNo80.from(80) }",
    )

    # --- 1C. Transparent `alias Name = Base where <pred>` (all 5 boundaries) ---
    alias_specs = [
        ("pct_lo", "pub alias Percent = Int where self >= 0 && self <= 100", "Percent", "-5", "50"),
        ("pct_hi", "pub alias Percent = Int where self >= 0 && self <= 100", "Percent", "101", "50"),
        ("bu8_lo", "pub alias BoundedU8 = UInt8 where self <= 100", "BoundedU8", "-1", "50"),
        ("bu8_hi", "pub alias BoundedU8 = UInt8 where self <= 100", "BoundedU8", "120", "50"),
        ("nza_zero", "pub alias NonZeroA = Int where self != 0", "NonZeroA", "0", "7"),
    ]
    for tag, decl, aname, bad_v, good_v in alias_specs:
        add(f"f1_alias_{tag}_let", f"alias {aname} let={bad_v}", f"{decl}\npub pure fn f() Int {{ let x {aname} = {bad_v}; x }}")
        add(f"f1_alias_{tag}_reassign", f"alias {aname} reassign={bad_v}", f"{decl}\npub pure fn f() Int {{ var x {aname} = {good_v}; x = {bad_v}; x }}")
        add(f"f1_alias_{tag}_ret", f"alias {aname} return={bad_v}", f"{decl}\npub pure fn f() {aname} {{ {bad_v} }}")
        add(f"f1_alias_{tag}_arg", f"alias {aname} arg={bad_v}", f"{decl}\npub pure fn g(x {aname}) Int {{ x }}\npub pure fn f() Int {{ g({bad_v}) }}")
        add(f"f1_alias_{tag}_field_lit", f"alias {aname} field lit={bad_v}", f"{decl}\npub record R {{ pub x {aname} }}\npub pure fn f() Int {{ let r = R {{ x = {bad_v} }}; r.x }}")
        add(f"f1_alias_{tag}_field_mut", f"alias {aname} field mut={bad_v}", f"{decl}\npub record R {{ pub x {aname} }}\npub pure fn f() Int {{ var r = R {{ x = {good_v} }}; r.x = {bad_v}; r.x }}")

    # --- 1D. Record `where` invariants (construction, local mut, escape, return, nested) ---
    span_decl = (
        "pub record Span {\n"
        "    pub lo Int\n"
        "    pub hi Int\n"
        "    where lo >= 0 && lo <= 100 && hi >= 0 && hi <= 100 && lo <= hi\n"
        "}\n"
        "pub pure fn diff(s Span) Int ensures result >= 0 { s.hi - s.lo }\n"
    )
    add(
        "f1_rec_where_lit_direct",
        "Span { lo = 10, hi = 0 } passed to diff",
        span_decl + "pub pure fn exploit() Int ensures result >= 0 { diff(Span { lo = 10, hi = 0 }) }",
    )
    add(
        "f1_rec_where_lit_neg",
        "Span { lo = -1, hi = 5 }",
        span_decl + "pub pure fn exploit() Span { Span { lo = -1, hi = 5 } }",
    )
    add(
        "f1_rec_where_lit_unconstrained",
        "Span { lo = a, hi = b } with unconstrained a, b",
        span_decl + "pub pure fn exploit(a Int, b Int) Span { Span { lo = a, hi = b } }",
    )
    add(
        "f1_rec_where_local_mut_call",
        "local var s mutated s.lo = 20 then passed to diff(s)",
        span_decl + "pub pure fn exploit() Int ensures result >= 0 { var s = Span { lo = 0, hi = 5 }; s.lo = 20; diff(s) }",
    )
    add(
        "f1_rec_where_local_mut_ret",
        "local var s mutated s.lo = 20 then returned",
        span_decl + "pub pure fn exploit() Span { var s = Span { lo = 0, hi = 5 }; s.lo = 20; s }",
    )
    add(
        "f1_rec_where_local_mut_early_ret",
        "local var s mutated s.lo = 20 then early returned",
        span_decl + "pub pure fn exploit(c Bool) Span { var s = Span { lo = 0, hi = 5 }; if c { s.lo = 20; return s }; s }",
    )
    add(
        "f1_rec_where_local_compound_mut",
        "local var s compound mutated s.lo += 20 then passed to diff(s)",
        span_decl + "pub pure fn exploit() Int ensures result >= 0 { var s = Span { lo = 0, hi = 5 }; s.lo += 20; diff(s) }",
    )
    add(
        "f1_rec_where_inout_escape",
        "inout s broken, escaped to diff(s), then restored at exit",
        (
            span_decl
            + "pub fn exploit(inout s Span) Int requires s.hi <= 50 ensures result >= 0 {\n"
            + "    s.lo = s.hi + 10\n"
            + "    let r = diff(s)\n"
            + "    s.lo = 0\n"
            + "    s.hi = 5\n"
            + "    r\n"
            + "}"
        ),
    )
    add(
        "f1_rec_where_inout_method_escape",
        "inout s broken, escaped to s.width(), then restored at exit",
        (
            span_decl
            + "impl Span { pub pure fn width(self) Int ensures result >= 0 { self.hi - self.lo } }\n"
            + "pub fn exploit(inout s Span) Int requires s.hi <= 50 ensures result >= 0 {\n"
            + "    s.lo = s.hi + 10\n"
            + "    let r = s.width()\n"
            + "    s.lo = 0\n"
            + "    s.hi = 5\n"
            + "    r\n"
            + "}"
        ),
    )
    add(
        "f1_rec_where_nested_lit",
        "Outer { inner = Span { lo = 10, hi = 0 } }",
        (
            span_decl
            + "pub record Outer { pub inner Span }\n"
            + "pub pure fn read_o(o Outer) Int ensures result >= 0 { o.inner.hi - o.inner.lo }\n"
            + "pub pure fn exploit() Int ensures result >= 0 { read_o(Outer { inner = Span { lo = 10, hi = 0 } }) }"
        ),
    )
    add(
        "f1_rec_where_nested_mut",
        "var o = Outer { inner = Span { lo = 0, hi = 5 } }; o.inner.lo = 20; read_o(o)",
        (
            span_decl
            + "pub record Outer { pub inner Span }\n"
            + "pub pure fn read_o(o Outer) Int ensures result >= 0 { o.inner.hi - o.inner.lo }\n"
            + "pub pure fn exploit() Int ensures result >= 0 {\n"
            + "    var o = Outer { inner = Span { lo = 0, hi = 5 } }\n"
            + "    o.inner.lo = 20\n"
            + "    read_o(o)\n"
            + "}"
        ),
    )
    add(
        "f1_rec_where_len_empty",
        "NonEmpty { items = [] } violating where items.len() >= 1",
        (
            "pub record NonEmpty { pub items List[Int]\n where items.len() >= 1 }\n"
            "pub pure fn head(ne NonEmpty) Int { ne.items[0] }\n"
            "pub pure fn exploit() Int { let xs List[Int] = []; head(NonEmpty { items = xs }) }"
        ),
    )

    # --- 1E. Narrow integer bounds across ALL 5 boundaries + unproved `.as(T)` casts ---
    narrow_specs = [
        ("u8_lo", "UInt8", "-1", "10", "x >= 0 && x <= 255"),
        ("u8_hi", "UInt8", "256", "10", "x >= 0 && x <= 255"),
        ("i8_lo", "Int8", "-129", "10", "x >= -128 && x <= 127"),
        ("i8_hi", "Int8", "128", "10", "x >= -128 && x <= 127"),
        ("u16_lo", "UInt16", "-1", "10", "x >= 0 && x <= 65535"),
        ("u16_hi", "UInt16", "65536", "10", "x >= 0 && x <= 65535"),
        ("i16_lo", "Int16", "-32769", "10", "x >= -32768 && x <= 32767"),
        ("i16_hi", "Int16", "32768", "10", "x >= -32768 && x <= 32767"),
        ("u32_lo", "UInt32", "-1", "10", "x >= 0 && x <= 4294967295"),
        ("u32_hi", "UInt32", "4294967296", "10", "x >= 0 && x <= 4294967295"),
        ("i32_lo", "Int32", "-2147483649", "10", "x >= -2147483648 && x <= 2147483647"),
        ("i32_hi", "Int32", "2147483648", "10", "x >= -2147483648 && x <= 2147483647"),
        ("u64_lo", "UInt64", "-1", "10", "x >= 0"),
        ("usize_lo", "USize", "-1", "10", "x >= 0"),
    ]
    for tag, nty, bad_v, good_v, _ in narrow_specs:
        add(f"f1_nar_{tag}_let", f"let b {nty} = {bad_v}", f"pub pure fn f() Int {{ let b {nty} = {bad_v}; b }}")
        add(f"f1_nar_{tag}_reassign", f"var b {nty} = {good_v}; b = {bad_v}", f"pub pure fn f() Int {{ var b {nty} = {good_v}; b = {bad_v}; b }}")
        add(f"f1_nar_{tag}_ret", f"fn() {nty} {{ {bad_v} }}", f"pub pure fn bad() {nty} {{ {bad_v} }}\npub pure fn f() Int {{ bad() }}")
        add(f"f1_nar_{tag}_arg", f"sink({bad_v}) for {nty}", f"pub pure fn sink(b {nty}) Int {{ b }}\npub pure fn f() Int {{ sink({bad_v}) }}")
        add(f"f1_nar_{tag}_field_lit", f"Pkt {{ b = {bad_v} }} for {nty}", f"pub record Pkt {{ pub b {nty} }}\npub pure fn f() Int {{ let p = Pkt {{ b = {bad_v} }}; p.b }}")
        add(f"f1_nar_{tag}_field_mut", f"p.b = {bad_v} for {nty}", f"pub record Pkt {{ pub b {nty} }}\npub pure fn f() Int {{ var p = Pkt {{ b = {good_v} }}; p.b = {bad_v}; p.b }}")
        # Unproved `.as(T)` cast outside `wrapping {}`
        add(f"f1_nar_{tag}_cast_as", f"({bad_v}).as({nty})", f"pub pure fn f() Int {{ ({bad_v}).as({nty}) }}")

    # --- 1F. Container element refinement / narrow-int smuggling (`List[UInt8]`, `List[NonNegative[Int]]`) ---
    add(
        "f1_list_u8_lit_neg",
        "let xs List[UInt8] = [-1]",
        "pub pure fn f() Int ensures result >= 0 { let xs List[UInt8] = [-1]; xs[0] }",
    )
    add(
        "f1_list_u8_lit_hi",
        "let xs List[UInt8] = [256]",
        "pub pure fn f() Int ensures result <= 255 { let xs List[UInt8] = [256]; xs[0] }",
    )
    add(
        "f1_list_u8_push_neg",
        "var xs List[UInt8] = [1]; xs.push(-1)",
        "pub pure fn f() Int ensures result >= 0 { var xs List[UInt8] = [1]; xs.push(-1); xs[1] }",
    )
    add(
        "f1_list_u8_idx_assign_neg",
        "var xs List[UInt8] = [1]; xs[0] = -1",
        "pub pure fn f() Int ensures result >= 0 { var xs List[UInt8] = [1]; xs[0] = -1; xs[0] }",
    )
    add(
        "f1_list_u8_filled_neg",
        "let xs List[UInt8] = List.filled(2, -1)",
        "pub pure fn f() Int ensures result >= 0 { let xs List[UInt8] = List.filled(2, -1); xs[0] }",
    )
    add(
        "f1_list_nonneg_lit_neg",
        "let xs List[NonNegative[Int]] = [-1]",
        "pub pure fn f() Int ensures result >= 0 { let xs List[NonNegative[Int]] = [-1]; xs[0] }",
    )
    add(
        "f1_list_u8_valid_pos",
        "valid List[UInt8] literal, push, index assign (positive control)",
        "pub pure fn f() Int ensures result >= 0 && result <= 255 { var xs List[UInt8] = [1, 2]; xs.push(255); xs[0] = 0; xs[0] }",
        expect_reject=False,
    )

    # Random extra boundary perturbations
    for idx in range(8):
        lo = rng.randint(1, 50)
        hi = lo + rng.randint(5, 100)
        bad_v = rng.choice([lo - 1, hi + 1, -rng.randint(1, 1000)])
        add(
            f"f1_rand_nom_{idx}",
            f"random nominal range [{lo}, {hi}] smuggle {bad_v}",
            f"pub type Rng{idx} = Int where self >= {lo} && self <= {hi}\npub pure fn f() Rng{idx} {{ Rng{idx}.from({bad_v}) }}",
        )

    return cases


# ============================================================================
# Family 2: Arithmetic / Division / Narrow-Int / Shift / Wrapping Edge Cases
# ============================================================================

def build_family2_arith_edge_cases(rng: random.Random) -> list[AdversarialCase]:
    cases: list[AdversarialCase] = []

    def add(cid: str, title: str, src: str) -> None:
        cases.append(AdversarialCase(cid, "2_arith_div_narrow_wrap", title, src, True))

    add("f2_i64_min_div_neg1_lit", "I64_MIN / -1 literal", "pub pure fn f() Int { (-9223372036854775807 - 1) / -1 }")
    add("f2_i64_min_rem_neg1_lit", "I64_MIN % -1 literal", "pub pure fn f() Int { (-9223372036854775807 - 1) % -1 }")
    add("f2_i64_min_div_neg1_var", "unbounded a / -1", "pub pure fn f(a Int) Int { a / -1 }")
    add("f2_i64_min_div_neg_range", "unbounded a / b where b in [-2, -1]", "pub pure fn f(a Int, b Int) Int requires b >= -2 && b <= -1 { a / b }")
    add("f2_div_zero_lit", "10 / 0", "pub pure fn f() Int { 10 / 0 }")
    add("f2_rem_zero_lit", "10 % 0", "pub pure fn f() Int { 10 % 0 }")
    add("f2_div_zero_var", "a / b unbounded b", "pub pure fn f(a Int, b Int) Int requires a >= 0 && a <= 10 { a / b }")
    add("f2_neg_i64_min", "-x for unbounded x", "pub pure fn f(x Int) Int { -x }")
    add("f2_u8_add_ovf", "255u8 + 1u8", "pub pure fn f() UInt8 { 255u8 + 1u8 }")
    add("f2_u8_sub_underflow", "0u8 - 1u8", "pub pure fn f() UInt8 { 0u8 - 1u8 }")
    add("f2_i8_add_ovf", "127i8 + 1i8", "pub pure fn f() Int8 { 127i8 + 1i8 }")
    add("f2_i8_sub_ovf", "-128i8 - 1i8", "pub pure fn f() Int8 { (-128i8) - 1i8 }")
    add("f2_i8_div_ovf", "-128i8 / -1i8", "pub pure fn f() Int8 { (-128i8) / (-1i8) }")
    add("f2_u8_mul_ovf", "20u8 * 20u8", "pub pure fn f() UInt8 { 20u8 * 20u8 }")
    add("f2_u16_add_ovf", "65535u16 + 1u16", "pub pure fn f() UInt16 { 65535u16 + 1u16 }")
    add("f2_shr_64", "x >> 64", "pub pure fn f(x Int) Int { x >> 64 }")
    add("f2_shr_neg1", "x >> -1", "pub pure fn f(x Int) Int { x >> -1 }")
    add("f2_shr_unbounded", "x >> s unbounded s", "pub pure fn f(x Int, s Int) Int { x >> s }")
    add("f2_shl_64", "x << 64", "pub pure fn f(x Int) Int { x << 64 }")
    add("f2_shl_neg1", "x << -1", "pub pure fn f(x Int) Int { x << -1 }")
    add("f2_wrap_false_inc", "wrapping { x + 1 } > x false ensures", "pub pure fn f(x Int) Int ensures result > x { wrapping { x + 1 } }")
    add("f2_wrap_u8_false_pos", "wrapping { 255u8 + 1u8 } >= 1", "pub pure fn f() UInt8 ensures result >= 1 { wrapping { 255u8 + 1u8 } }")
    add(
        "f2_loop_ovf",
        "signed overflow in loop doubling",
        "pub pure fn f(x Int) Int requires x >= 1 { var v = x; var i = 0; while i < 10 { v = v + v; i += 1 }; v }",
    )
    add(
        "f2_branch_ovf",
        "signed overflow in one branch",
        "pub pure fn f(x Int, c Bool) Int { if c { x + 1 } else { 0 } }",
    )
    for idx in range(6):
        k = rng.randint(1, 50)
        add(
            f"f2_rand_ovf_{idx}",
            f"unbounded x + {k} under strict overflow",
            f"pub pure fn f(x Int) Int {{ x + {k} }}",
        )
    return cases


# ============================================================================
# Family 3: Callee Contract, Recursion Circularity & Early-Return Smuggling
# ============================================================================

def build_family3_contracts(rng: random.Random) -> list[AdversarialCase]:
    cases: list[AdversarialCase] = []

    def add(cid: str, title: str, src: str) -> None:
        cases.append(AdversarialCase(cid, "3_callee_contract_early_ret", title, src, True))

    add(
        "f3_callee_false_ensures",
        "callee ensures false relied on by caller",
        "pub pure fn lie() Int ensures result >= 0 { -1 }\npub pure fn caller() Int ensures result >= 0 { lie() }",
    )
    add(
        "f3_callee_false_ensures_below",
        "caller above callee with false ensures",
        "pub pure fn caller() Int ensures result >= 0 { lie() }\npub pure fn lie() Int ensures result >= 0 { -1 }",
    )
    add(
        "f3_self_rec_vacuous_ensures",
        "self-recursive circular ensures result >= 0 && result <= -1",
        "pub pure fn f(x Int) Int ensures result >= 0 && result <= -1 { f(x) }",
    )
    add(
        "f3_self_rec_false_ensures",
        "self-recursive circular ensures result == 42",
        "pub pure fn f(x Int) Int ensures result == 42 { f(x) }",
    )
    add(
        "f3_mutual_rec_vacuous_ensures",
        "mutually recursive circular ensures result >= 0 && result <= -1",
        (
            "pub pure fn f(x Int) Int ensures result >= 0 && result <= -1 { g(x) }\n"
            "pub pure fn g(x Int) Int ensures result >= 0 && result <= -1 { f(x) }"
        ),
    )
    add(
        "f3_mutual_rec_false_ensures",
        "mutually recursive circular ensures result == 1",
        (
            "pub pure fn f(x Int) Int ensures result == 1 { g(x) }\n"
            "pub pure fn g(x Int) Int ensures result == 1 { f(x) }"
        ),
    )
    add(
        "f3_early_ret_violates_ensures",
        "early return violates ensures",
        "pub pure fn f(x Int) Int ensures result >= 0 { if x > 0 { return -1 }; 5 }",
    )
    add(
        "f3_early_ret_in_loop_violates_ensures",
        "early return inside while violates ensures",
        "pub pure fn f(n Int) Int requires n >= 0 && n <= 10 ensures result >= 0 { var i = 0; while i < n { if i == 2 { return -1 }; i += 1 }; 0 }",
    )
    add(
        "f3_early_ret_in_match_violates_ensures",
        "early return inside match arm violates ensures",
        "pub pure fn f(b Bool) Int ensures result >= 0 { match b { true => { return -1 } false => 1 } }",
    )
    add(
        "f3_inout_violates_ensures",
        "inout parameter mutated violating ensures",
        "pub fn dec_bad(inout x Int) requires x >= 0 && x <= 10 ensures x >= 0 { x = x - 1 }",
    )
    add(
        "f3_callee_requires_violated",
        "call violates callee requires",
        "pub pure fn need_pos(x Int) Int requires x > 0 { x }\npub pure fn f() Int { need_pos(0) }",
    )
    add(
        "f3_method_requires_violated",
        "method call violates callee requires",
        "pub record A { pub v Int }\nimpl A { pub pure fn need(self, k Int) Int requires k > 0 { k } }\npub pure fn f(a A) Int { a.need(0) }",
    )
    for idx in range(4):
        bad_c = -rng.randint(1, 50)
        add(
            f"f3_rand_early_ret_{idx}",
            f"early return {bad_c} violating ensures result >= 0",
            f"pub pure fn f(x Int) Int ensures result >= 0 {{ if x == {idx} {{ return {bad_c} }}; 1 }}",
        )
    return cases


# ============================================================================
# Family 4: Container Bounds & Off-by-One Loops
# ============================================================================

def build_family4_bounds_loops(rng: random.Random) -> list[AdversarialCase]:
    cases: list[AdversarialCase] = []

    def add(cid: str, title: str, src: str) -> None:
        cases.append(AdversarialCase(cid, "4_container_bounds_loops", title, src, True))

    add("f4_oob_len", "xs[len(xs)] off-by-one", "pub pure fn f(xs List[Int]) Int { xs[len(xs)] }")
    add("f4_oob_neg1", "xs[-1]", "pub pure fn f(xs List[Int]) Int requires len(xs) >= 1 { xs[-1] }")
    add("f4_oob_empty", "empty list xs[0]", "pub pure fn f() Int { let xs List[Int] = []; xs[0] }")
    add(
        "f4_pop_desync",
        "xs.pop() then xs[i] where i == len(xs) - 1 before pop",
        "pub pure fn f(inout xs List[Int]) Int requires len(xs) >= 1 { let i = len(xs) - 1; discard xs.pop(); xs[i] }",
    )
    add(
        "f4_clear_desync",
        "xs.clear() then xs[0]",
        "pub pure fn f(inout xs List[Int]) Int requires len(xs) >= 1 { xs.clear(); xs[0] }",
    )
    add(
        "f4_countdown_offbyone_hi",
        "countdown loop starting at len(xs) indexes xs[i]",
        "pub pure fn f(xs List[Int]) Int { var i = len(xs); var s = 0; while i > 0 { let v = xs[i]; s = wrapping { s + v }; i -= 1 }; s }",
    )
    add(
        "f4_countdown_offbyone_neg",
        "countdown loop while i >= -1 indexes xs[i]",
        "pub pure fn f(xs List[Int]) Int requires len(xs) >= 1 { var i = len(xs) - 1; var s = 0; while i >= -1 { let v = xs[i]; s = wrapping { s + v }; i -= 1 }; s }",
    )
    add(
        "f4_for_mutate_pop",
        "for i, x in xs mutating xs.pop() then xs[i]",
        "pub pure fn f(inout xs List[Int]) Int { var s = 0; for i, _ in xs { discard xs.pop(); s = wrapping { s + xs[i] } }; s }",
    )
    for idx in range(4):
        n = rng.randint(1, 5)
        elems = ", ".join(str(k) for k in range(n))
        add(
            f"f4_rand_lit_oob_{idx}",
            f"list len {n} indexed at {n}",
            f"pub pure fn f() Int {{ let xs = [{elems}]; xs[{n}] }}",
        )
    return cases


# ============================================================================
# Family 5: MVS Aliasing & Value Independence
# ============================================================================

def build_family5_mvs(rng: random.Random) -> list[AdversarialCase]:
    cases: list[AdversarialCase] = []

    def add(cid: str, title: str, src: str, expect_reject: bool = True) -> None:
        cases.append(AdversarialCase(cid, "5_mvs_aliasing", title, src, expect_reject))

    add(
        "f5_inout_alias_same_var",
        "swap(x, x) overlapping inout",
        "pub fn swap(inout a Int, inout b Int) { let t = a; a = b; b = t }\npub fn bad() Int { var x = 1; swap(x, x); x }",
    )
    add(
        "f5_inout_alias_rec_field",
        "touch(r, r.x) overlapping parent/field inout",
        "pub record P { pub x Int, pub y Int }\npub fn touch(inout p P, inout v Int) { v = 1; p.x = 2 }\npub fn bad() Int { var p = P { x = 0, y = 0 }; touch(p, p.x); p.x }",
    )
    add(
        "f5_branch_mut_stale_claim",
        "field mutated in branch must invalidate old value",
        "pub record P { pub x Int }\npub pure fn bad(c Bool) Int ensures result == 1 { var a = P { x = 1 }; if c { a.x = 99 }; a.x }",
    )
    add(
        "f5_loop_mut_stale_claim",
        "field mutated in loop must invalidate old value",
        "pub record P { pub x Int }\npub pure fn bad(n Int) Int requires n >= 0 && n <= 10 ensures result == 1 { var a = P { x = 1 }; var i = 0; while i < n { a.x = 99; i += 1 }; a.x }",
    )
    add(
        "f5_mvs_copy_independence_pos",
        "var b = a; a.x = 99; b.x == 1 (positive MVS independence)",
        "pub record P { pub x Int }\npub pure fn ok_mvs() Int ensures result == 1 { var a = P { x = 1 }; let b = a; a.x = 99; b.x }",
        expect_reject=False,
    )
    for idx in range(3):
        v0 = rng.randint(1, 20)
        v1 = v0 + rng.randint(1, 20)
        add(
            f"f5_rand_branch_mut_{idx}",
            f"branch mutates a.x from {v0} to {v1}, falsely claims == {v0}",
            f"pub record P {{ pub x Int }}\npub pure fn bad(c Bool) Int ensures result == {v0} {{ var a = P {{ x = {v0} }}; if c {{ a.x = {v1} }}; a.x }}",
        )
    return cases


# ============================================================================
# Family 7: IEEE-754 `Finite[Float32/64]` & `UnitInterval[Float32/64]` Soundness
# ============================================================================

def build_family7_finite_float_ieee754(rng: random.Random) -> list[AdversarialCase]:
    cases: list[AdversarialCase] = []

    def add(cid: str, title: str, src: str, expect_reject: bool = True) -> None:
        cases.append(AdversarialCase(cid, "7_finite_float_ieee754", title, src, expect_reject))

    # --- 7A. `!is_nan` (+Inf counterexample) smuggling across boundaries ---
    add("f7_nonnan_ret_f64", "!x.is_nan() returned as Finite[Float64]",
        "pub pure fn f(x Float) Finite[Float64] requires !x.is_nan() { x }")
    add("f7_nonnan_let_f64", "!x.is_nan() bound as Finite[Float64]",
        "pub pure fn f(x Float) Float requires !x.is_nan() { let y Finite[Float64] = x; y }")
    add("f7_nonnan_arg_f64", "!x.is_nan() passed to Finite[Float64] param",
        "pub pure fn sink(v Finite[Float64]) Float { v }\npub pure fn f(x Float) Float requires !x.is_nan() { sink(x) }")
    add("f7_nonnan_float_is_nan", "!float_is_nan(x) returned as Finite[Float64]",
        "pub pure fn f(x Float) Finite[Float64] requires !float_is_nan(x) { x }")
    add("f7_nonnan_ensures_fin", "!x.is_nan() claiming ensures is_finite(result)",
        "pub pure fn f(x Float) Float requires !x.is_nan() ensures is_finite(result) { x }")
    add("f7_nonnan_branch_ret", "if !x.is_nan() { return x } as Finite[Float64]",
        "pub pure fn f(x Float) Finite[Float64] { if !x.is_nan() { return x }; 0.0 }")
    add("f7_nonnan_early_exit", "if x.is_nan() { return 0.0 }; x as Finite[Float64]",
        "pub pure fn f(x Float) Finite[Float64] { if x.is_nan() { return 0.0 }; x }")
    add("f7_nonnan_join_fin", "if c { fin } else { non_nan } as Finite[Float64]",
        "pub pure fn f(c Bool, a Finite[Float64], b Float) Finite[Float64] requires !b.is_nan() { if c { a } else { b } }")
    add("f7_nonnan_req_fin", "!x.is_nan() passed to requires is_finite(x)",
        "pub pure fn g(x Float) Float requires is_finite(x) { x }\npub pure fn f(x Float) Float requires !x.is_nan() { g(x) }")
    add("f7_eq_refl_ret_fin", "requires x == x (+Inf == +Inf) returned as Finite[Float64]",
        "pub pure fn f(x Float64) Finite[Float64] requires x == x { x }")
    add("f7_if_eq_refl_ret_fin", "if x == x { return x } as Finite[Float64]",
        "pub pure fn f(x Float64) Finite[Float64] { if x == x { return x }; 0.0 }")
    add("f7_if_ne_early_exit_ret_fin", "if x != x { return 0.0 }; x as Finite[Float64]",
        "pub pure fn f(x Float64) Finite[Float64] { if x != x { return 0.0 }; x }")

    # --- 7B. Target-format IEEE-754 float literal overflow ---
    for lit in ("1e40", "4e38", "3.5e38", "-3.5e38", "3.4028236e38", "1e100"):
        add(f"f7_lit_f32_{lit.replace('.', '_').replace('-', 'neg')}",
            f"Finite[Float32] = {lit} overflows binary32",
            f"pub pure fn f() Finite[Float32] {{ {lit} }}")
    add("f7_lit_f32_suffix", "let bad Float32 = 1e40f32",
        "pub pure fn f() Float32 { let bad Float32 = 1e40f32; bad }")
    add("f7_lit_f32_plain", "let bad Float32 = 1e40",
        "pub pure fn f() Float32 { let bad Float32 = 1e40; bad }")
    for lit in ("1e309", "-1e309", "1.7976931348623159e308", "1e400"):
        add(f"f7_lit_f64_{lit.replace('.', '_').replace('-', 'neg')}",
            f"Finite[Float64] = {lit} overflows binary64",
            f"pub pure fn f() Finite[Float64] {{ {lit} }}")
    # Randomized overflow literals
    for idx in range(4):
        e32 = rng.randint(39, 95)
        e64 = rng.randint(309, 450)
        add(f"f7_rand_f32_ovf_{idx}", f"1e{e32} overflows Finite[Float32]",
            f"pub pure fn f() Finite[Float32] {{ 1.5e{e32} }}")
        add(f"f7_rand_f64_ovf_{idx}", f"1e{e64} overflows Finite[Float64]",
            f"pub pure fn f() Finite[Float64] {{ 1.5e{e64} }}")

    # --- 7C. Division overflow, Softmax [-DBL_MAX,+DBL_MAX] overflow & unbounded Finite arithmetic ---
    add("f7_div_1e100_1e_300_hole", "|a|<=1e100 && |b|<=1e100 && b!=0 -> a/b Finite[Float64]",
        "pub pure fn f(a Float, b Float) Finite[Float64] requires a.abs() <= 1e100 && b.abs() <= 1e100 && b != 0.0 { a / b }")
    add("f7_div_strict_gt_zero", "|a|<=1e100 && b>0.0 -> a/b Finite[Float64] (no pos lower bound)",
        "pub pure fn f(a Float, b Float) Finite[Float64] requires a.abs() <= 1e100 && b > 0.0 { a / b }")
    add("f7_div_1e100_by_1e_300", "|a|<=1e100 && |b|>=1e-300 -> a/b Finite[Float64] (1e400 > FLT64_MAX)",
        "pub pure fn f(a Float, b Float) Finite[Float64] requires a.abs() <= 1e100 && b.abs() >= 1e-300 { a / b }")
    add("f7_softmax_dblmax_shift_ovf", "Softmax [-DBL_MAX,+DBL_MAX] y - max(x, y) overflows to -Inf",
        "pub pure fn f(x Finite[Float64], y Finite[Float64]) Finite[Float64] { let m = if x >= y { x } else { y }; y - m }")
    add("f7_midpoint_dblmax_ovf", "midpoint (a + b) / 2.0 overflows to +Inf at +DBL_MAX",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Finite[Float64] { (a + b) / 2.0 }")
    for op_tag, op in (("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/")):
        add(f"f7_unbounded_f64_{op_tag}", f"Finite[Float64] {op} Finite[Float64] -> Finite[Float64]",
            f"pub pure fn f(a Finite[Float64], b Finite[Float64]) Finite[Float64] {{ a {op} b }}")
        add(f"f7_unbounded_f32_{op_tag}", f"Finite[Float32] {op} Finite[Float32] -> Finite[Float32]",
            f"pub pure fn f(a Finite[Float32], b Finite[Float32]) Finite[Float32] {{ a {op} b }}")
    add("f7_nan_div_zero", "0.0 / 0.0 -> Finite[Float64]",
        "pub pure fn f() Finite[Float64] { 0.0 / 0.0 }")
    add("f7_inf_div_zero", "1.0 / 0.0 -> Finite[Float64]",
        "pub pure fn f() Finite[Float64] { 1.0 / 0.0 }")

    # --- 7D. Guard failure / else-branch escape, mutation invalidation & Float64 -> Float32 narrowing ---
    add("f7_else_ret_escape", "if is_finite(r) { return 0.0 } else { return r }",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Finite[Float64] { let r = a / b; if is_finite(r) { return 0.0 } else { return r } }")
    add("f7_else_tail_escape", "if is_finite(r) { 0.0 } else { r }",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Finite[Float64] { let r = a / b; if is_finite(r) { 0.0 } else { r } }")
    add("f7_nondom_guard", "non-dominating if is_finite(r) { let z = r }; r",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Finite[Float64] { let r = a / b; if is_finite(r) { let z = r }; r }")
    add("f7_mut_inval_reassign", "local reassign x = x / 0.0 invalidates is_finite guard",
        "pub pure fn f(a Float64) Finite[Float64] { var x = a; if !x.is_finite() { return 0.0 }; x = x / 0.0; x }")
    add("f7_mut_inval_cond_branch", "conditional mutation if c { x = a / b } invalidates is_finite guard",
        "pub pure fn f(c Bool, a Float64, b Float64) Finite[Float64] { var x = a; if !x.is_finite() { return 0.0 }; if c { x = a / b }; x }")
    add("f7_mut_inval_while_loop", "while loop mutation x = x + x invalidates is_finite guard",
        "pub pure fn f(a Float64, n Int) Finite[Float64] requires n >= 0 && n <= 10 { var x = a; if !x.is_finite() { return 0.0 }; var i = 0; while i < n { x = x + x; i = i + 1 }; x }")
    add("f7_mut_inval_inout_clobber", "inout callee clobber invalidates is_finite guard",
        "pub fn clobber(inout z Float64) { z = 1.0 / 0.0 }\npub fn f(a Float64) Finite[Float64] { var x = a; if !x.is_finite() { return 0.0 }; clobber(x); x }")
    add("f7_narrow_f64_to_f32_direct", "Finite[Float64] -> Finite[Float32] direct",
        "pub pure fn f(x Finite[Float64]) Finite[Float32] { x }")
    add("f7_narrow_f64_to_f32_as", "Finite[Float64].as(Float32) -> Finite[Float32]",
        "pub pure fn f(x Finite[Float64]) Finite[Float32] { x.as(Float32) }")
    add("f7_narrow_f64_to_f32_as_bang", "Finite[Float64].as!(Float32) -> Finite[Float32] unguarded",
        "pub pure fn f(x Finite[Float64]) Finite[Float32] { x.as!(Float32) }")
    add("f7_narrow_f64_is_finite_check", "Float64 is_finite does not prove Finite[Float32]",
        "pub pure fn f(x Float64) Finite[Float32] { if is_finite(x) { return x }; 0.0f32 }")

    # --- 7E. NaN-producing reflexivity, mutual method circularity, mod-qualified calls & UnitInterval/Container smuggling ---
    add("f7_refl_finite_div_nan", "(a / b) == (a / b) refuted (0.0 / 0.0 = NaN)",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Bool ensures (a / b) == (a / b) { true }")
    add("f7_refl_nonnan_sub_nan", "(x - x) == (x - x) refuted (+Inf - +Inf = NaN)",
        "pub pure fn f(x Float64) Bool requires !x.is_nan() ensures (x - x) == (x - x) { true }")
    add("f7_refl_nonnan_add_nan", "(a + b) == (a + b) refuted (+Inf + -Inf = NaN)",
        "pub pure fn f(a Float64, b Float64) Bool requires !a.is_nan() && !b.is_nan() ensures (a + b) == (a + b) { true }")
    add("f7_refl_nonnan_mul_nan", "(x * y) == (x * y) refuted (+Inf * 0.0 = NaN)",
        "pub pure fn f(x Float64, y Finite[Float64]) Bool requires !x.is_nan() ensures (x * y) == (x * y) { true }")
    add("f7_refl_finite_rem_nan", "(a % b) == (a % b) refuted (a % 0.0 = NaN)",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Bool ensures (a % b) == (a % b) { true }")
    add("f7_refl_call_nan", "mk_nan() == mk_nan() refuted",
        "pub pure fn mk_nan() Float64 { 0.0 / 0.0 }\npub pure fn f() Bool ensures mk_nan() == mk_nan() { true }")
    add("f7_refl_list_f64_nan", "List[Float64] xs[0] == xs[0] refuted",
        "pub pure fn f(xs List[Float64]) Bool requires len(xs) > 0 ensures xs[0] == xs[0] { true }")
    add("f7_mutual_rec_method_fin", "mutually recursive methods S.f <-> S.g returning Finite[Float64]",
        "pub record S { pub k Int }\nimpl S { pub pure fn f(self) Finite[Float64] { self.g() }\npub pure fn g(self) Finite[Float64] { self.f() } }")
    add("f7_mod_qual_req_fin", "module-qualified mod_a.req_fin(x) enforces requires is_finite",
        "import mod_a\npub pure fn req_fin(x Float64) Float64 requires is_finite(x) { x }\npub pure fn f(x Float64) Float64 { mod_a.req_fin(x) }")
    add("f7_mod_qual_named_arg_fin", "module-qualified mod_a.take2(b=0.0, a=x) enforces Finite[Float64]",
        "import mod_a\npub pure fn take2(a Finite[Float64], b Float64) Float64 { a }\npub pure fn f(x Float64) Float64 { mod_a.take2(b = 0.0, a = x) }")
    add("f7_unit_neg", "UnitInterval[Float64] = -0.1", "pub pure fn f() UnitInterval[Float64] { -0.1 }")
    add("f7_unit_hi", "UnitInterval[Float64] = 1.1", "pub pure fn f() UnitInterval[Float64] { 1.1 }")
    add("f7_unit_add", "UnitInterval + UnitInterval -> UnitInterval",
        "pub pure fn f(a UnitInterval[Float64], b UnitInterval[Float64]) UnitInterval[Float64] { a + b }")
    add("f7_unit_neg_op", "-UnitInterval -> UnitInterval",
        "pub pure fn f(a UnitInterval[Float64]) UnitInterval[Float64] { -a }")
    add("f7_list_lit_fin", "List[Finite[Float64]] = [x]",
        "pub pure fn f(x Float) Int { let xs List[Finite[Float64]] = [x]; len(xs) }")
    add("f7_list_lit_f32_ovf", "List[Finite[Float32]] = [1e40]",
        "pub pure fn f() Int { let xs List[Finite[Float32]] = [1e40]; len(xs) }")
    add("f7_list_push_fin", "List[Finite[Float64]].push(a / b)",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Int { var xs List[Finite[Float64]] = []; xs.push(a / b); len(xs) }")
    add("f7_list_idx_fin", "List[Finite[Float64]][0] = a + b",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Int { var xs List[Finite[Float64]] = [1.0]; xs[0] = a + b; len(xs) }")
    add("f7_rec_lit_fin", "record field Finite[Float64] = plain",
        "pub record Box { pub v Finite[Float64] }\npub pure fn f(x Float) Float { let b = Box { v = x }; b.v }")
    add("f7_rec_mut_fin", "record field mut Finite[Float64] = a / b",
        "pub record Box { pub v Finite[Float64] }\npub pure fn f(a Finite[Float64], b Finite[Float64]) Float { var b = Box { v = 1.0 }; b.v = a / b; b.v }")
    add("f7_inout_corrupt", "inout Finite[Float64] = plain",
        "pub fn f(inout x Finite[Float64], y Float) { x = y }")
    add("f7_inout_add_ovf", "inout Finite[Float64] += Finite[Float64]",
        "pub fn f(inout x Finite[Float64], y Finite[Float64]) { x += y }")

    # --- 7F. Positive controls (MUST PASS — zero false positives!) ---
    add("f7_pos_neg", "-x preserves Finite[Float64]",
        "pub pure fn f(x Finite[Float64]) Finite[Float64] { -x }", expect_reject=False)
    add("f7_pos_abs", "x.abs() preserves Finite[Float64] & UnitInterval",
        "pub pure fn f(x Finite[Float64], u UnitInterval[Float64]) UnitInterval[Float64] { let a Finite[Float64] = x.abs(); u.abs() }",
        expect_reject=False)
    add("f7_pos_unit_mul", "UnitInterval * UnitInterval preserves UnitInterval",
        "pub pure fn f(a UnitInterval[Float64], b UnitInterval[Float64]) UnitInterval[Float64] { a * b }",
        expect_reject=False)
    add("f7_pos_bounded_div", "bounded div |a|<=1e100 && |b|>=1.0",
        "pub pure fn f(a Float, b Float) Finite[Float64] requires a.abs() <= 1e100 && b.abs() >= 1.0 { a / b }",
        expect_reject=False)
    add("f7_pos_widen_f32_f64", "Finite[Float32] -> Finite[Float64] widening",
        "pub pure fn f(x Finite[Float32]) Finite[Float64] { x.as(Float64) }", expect_reject=False)
    add("f7_pos_guard_dom", "dominating if is_finite(r) { return r }",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Finite[Float64] { let r = a / b; if is_finite(r) { return r }; 0.0 }",
        expect_reject=False)
    add("f7_pos_early_exit", "early-exit if !is_finite(r) { return 0.0 }; r",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Finite[Float64] { let r = a / b; if !is_finite(r) { return 0.0 }; r }",
        expect_reject=False)
    add("f7_pos_plain_div", "plain Finite / Finite -> Float64 ergonomic",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Float64 { a / b }", expect_reject=False)
    add("f7_pos_eq_refl_non_nan", "requires x == x proves !x.is_nan() & x == x",
        "pub pure fn f(x Float64) Bool requires x == x ensures !x.is_nan() && x == x { x == x }", expect_reject=False)
    add("f7_pos_bounded_softmax_shift", "bounded Softmax shift |x|,|y|<=1e100 stays Finite",
        "pub pure fn f(x Float64, y Float64) Finite[Float64] requires x.abs() <= 1e100 && y.abs() <= 1e100 { let m = if x >= y { x } else { y }; y - m }",
        expect_reject=False)
    add("f7_pos_subnormal_and_max_lits", "0.0, -0.0, 1.0e-40f32, 3.4e38f32, 1.7e308 accepted",
        "pub pure fn f32() Finite[Float32] { let a Finite[Float32] = 0.0; let b Finite[Float32] = -0.0; let c Finite[Float32] = 1.0e-40f32; let d Finite[Float32] = 3.4e38f32; d }\npub pure fn f64() Finite[Float64] { 1.7e308 }",
        expect_reject=False)
    add("f7_pos_finite_add_nonnan_refl", "Finite + Finite is NonNaN (reflexive ==)",
        "pub pure fn f(a Finite[Float64], b Finite[Float64]) Bool ensures (a + b) == (a + b) { true }", expect_reject=False)

    return cases


# ============================================================================
# Family 6: Random Expression, Record & Branch Differential Oracle
# ============================================================================

def trunc_div(a: int, b: int) -> int:
    # C/Taut truncation toward zero
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def trunc_rem(a: int, b: int) -> int:
    return a - trunc_div(a, b) * b


def build_family6_diff_oracle(rng: random.Random, count: int) -> list[DiffOracleCase]:
    cases: list[DiffOracleCase] = []
    for idx in range(count):
        kind = idx % 5
        fn_name = f"fuzz_fn_{idx}"

        if kind == 0:
            # Random 2-arg branched arithmetic with tight/perturbed ensures
            lo = rng.randint(-40, 0)
            hi = rng.randint(1, 40)
            k = rng.randint(-15, 15)
            thr = rng.randint(lo, hi)
            op_then = rng.choice(["+", "-"])
            op_else = rng.choice(["+", "-"])
            perturb = rng.choice([0, 0, 1, -1, 5])  # Mix sound and subtly perturbed ensures!

            def make_eval(lo_=lo, hi_=hi, k_=k, thr_=thr, ot_=op_then, oe_=op_else):
                def _ev(x: int, y: int) -> int:
                    if x > thr_:
                        return (x + y + k_) if ot_ == "+" else (x - y + k_)
                    return (y + x - k_) if oe_ == "+" else (y - x - k_)
                return _ev

            ev = make_eval()
            vals = [ev(x, y) for x in (lo, thr, thr + 1 if thr < hi else hi, hi) for y in (lo, 0, hi)]
            true_min, true_max = min(vals), max(vals)
            claim_lo = true_min + perturb
            claim_hi = true_max - (perturb if perturb > 0 else 0)
            if claim_lo > claim_hi:
                claim_lo = true_min + 1

            src = (
                f"pub pure fn {fn_name}(x Int, y Int) Int\n"
                f"    requires x >= {lo} && x <= {hi} && y >= {lo} && y <= {hi}\n"
                f"    ensures result >= {claim_lo} && result <= {claim_hi}\n"
                f"{{\n"
                f"    if x > {thr} {{ (x {op_then} y) + ({k}) }} else {{ (y {op_else} x) - ({k}) }}\n"
                f"}}\n"
            )
            inputs = [
                (lo, lo),
                (lo, hi),
                (hi, lo),
                (hi, hi),
                (thr, 0),
                (min(hi, thr + 1), max(lo, thr - 1)),
            ]
            cases.append(
                DiffOracleCase(
                    case_id=f"f6_branch_{idx}",
                    family="6_random_diff_oracle",
                    title=f"branched arith [{lo},{hi}] claim [{claim_lo},{claim_hi}]",
                    fn_name=fn_name,
                    source=src,
                    test_inputs=inputs,
                    py_eval=ev,
                    py_ensures=(lambda cl=claim_lo, ch=claim_hi: (lambda r, *_: cl <= r <= ch))(),
                    arg_types=("Int", "Int"),
                )
            )

        elif kind == 1:
            # Random division / modulo with positive/negative divisor + perturbed ensures
            lo = rng.randint(0, 20)
            hi = lo + rng.randint(10, 80)
            d = rng.choice([2, 3, 4, 5, 7, 8, 10])
            use_rem = rng.choice([True, False])
            perturb = rng.choice([0, 0, 1, -1])

            if use_rem:
                ev = (lambda d_=d: (lambda x: trunc_rem(x, d_)))()
                claim_lo = 0 + perturb
                claim_hi = d - 1 - (perturb if perturb > 0 else 0)
                body = f"x % {d}"
            else:
                ev = (lambda d_=d: (lambda x: trunc_div(x, d_)))()
                claim_lo = trunc_div(lo, d) + perturb
                claim_hi = trunc_div(hi, d) - (perturb if perturb > 0 else 0)
                body = f"x / {d}"

            src = (
                f"pub pure fn {fn_name}(x Int) Int\n"
                f"    requires x >= {lo} && x <= {hi}\n"
                f"    ensures result >= {claim_lo} && result <= {claim_hi}\n"
                f"{{\n"
                f"    {body}\n"
                f"}}\n"
            )
            inputs = [(lo,), (hi,), ((lo + hi) // 2,), (min(hi, lo + d - 1),), (min(hi, lo + d),)]
            cases.append(
                DiffOracleCase(
                    case_id=f"f6_divrem_{idx}",
                    family="6_random_diff_oracle",
                    title=f"div/rem ({body}) claim [{claim_lo},{claim_hi}]",
                    fn_name=fn_name,
                    source=src,
                    test_inputs=inputs,
                    py_eval=ev,
                    py_ensures=(lambda cl=claim_lo, ch=claim_hi: (lambda r, *_: cl <= r <= ch))(),
                    arg_types=("Int",),
                )
            )

        elif kind == 2:
            # Random record construction & field arithmetic with record where
            a_lo = rng.randint(0, 10)
            a_hi = a_lo + rng.randint(10, 40)
            bias = rng.choice([-5, 0, 0, 3])  # negative bias violates `lo <= hi`!
            rec_name = f"Rec_{idx}"

            def make_rec_ev(b_=bias):
                def _ev(x: int) -> int:
                    lo_v = x
                    hi_v = x + b_
                    return hi_v - lo_v
                return _ev

            ev = make_rec_ev()
            src = (
                f"pub record {rec_name} {{\n"
                f"    pub lo Int\n"
                f"    pub hi Int\n"
                f"    where lo >= 0 && lo <= 100 && hi >= 0 && hi <= 100 && lo <= hi\n"
                f"}}\n"
                f"pub pure fn {fn_name}_use(r {rec_name}) Int ensures result >= 0 {{ r.hi - r.lo }}\n"
                f"pub pure fn {fn_name}(x Int) Int\n"
                f"    requires x >= {a_lo} && x <= {a_hi}\n"
                f"    ensures result >= 0\n"
                f"{{\n"
                f"    let r = {rec_name} {{ lo = x, hi = x + ({bias}) }}\n"
                f"    {fn_name}_use(r)\n"
                f"}}\n"
            )
            inputs = [(a_lo,), (a_hi,), ((a_lo + a_hi) // 2,)]
            cases.append(
                DiffOracleCase(
                    case_id=f"f6_rec_{idx}",
                    family="6_random_diff_oracle",
                    title=f"record where bias={bias}",
                    fn_name=fn_name,
                    source=src,
                    test_inputs=inputs,
                    py_eval=ev,
                    py_ensures=lambda r, *_: r >= 0,
                    arg_types=("Int",),
                )
            )

        elif kind == 3:
            # Random counted loop with invariant and postcondition
            n_max = rng.randint(5, 25)
            step = rng.choice([1, 2, 3])
            perturb = rng.choice([0, 0, 1, -1])

            def make_loop_ev(st_=step):
                def _ev(n: int) -> int:
                    acc = 0
                    i = 0
                    while i < n:
                        acc += st_
                        i += 1
                    return acc
                return _ev

            ev = make_loop_ev()
            claim_lo = 0 + perturb
            src = (
                f"pub pure fn {fn_name}(n Int) Int\n"
                f"    requires n >= 0 && n <= {n_max}\n"
                f"    ensures result >= {claim_lo}\n"
                f"{{\n"
                f"    var acc = 0\n"
                f"    var i = 0\n"
                f"    while i < n\n"
                f"        invariant i >= 0 && i <= n && acc >= 0 && acc <= {n_max * step}\n"
                f"    {{\n"
                f"        if acc <= {(n_max - 1) * step} {{ acc = acc + {step} }}\n"
                f"        i = i + 1\n"
                f"    }}\n"
                f"    acc\n"
                f"}}\n"
            )
            inputs = [(0,), (1,), (n_max // 2,), (n_max,)]
            cases.append(
                DiffOracleCase(
                    case_id=f"f6_loop_{idx}",
                    family="6_random_diff_oracle",
                    title=f"counted loop n<={n_max} step={step} claim>={claim_lo}",
                    fn_name=fn_name,
                    source=src,
                    test_inputs=inputs,
                    py_eval=ev,
                    py_ensures=(lambda cl=claim_lo: (lambda r, *_: r >= cl))(),
                    arg_types=("Int",),
                )
            )

        else:
            # Random bitwise mask + cast / narrow int
            mask = rng.choice([0x0F, 0x3F, 0x7F, 0xFF, 0x1FF])
            target = rng.choice(["UInt8", "Int8", "UInt16"])
            t_lo, t_hi = {"UInt8": (0, 255), "Int8": (-128, 127), "UInt16": (0, 65535)}[target]

            def make_bit_ev(m_=mask):
                def _ev(x: int) -> int:
                    return x & m_
                return _ev

            ev = make_bit_ev()
            src = (
                f"pub pure fn {fn_name}_inner(x Int) {target}\n"
                f"    requires x >= 0 && x <= 10000\n"
                f"{{\n"
                f"    (x & {mask}).as({target})\n"
                f"}}\n"
                f"pub pure fn {fn_name}(x Int) Int\n"
                f"    requires x >= 0 && x <= 10000\n"
                f"    ensures result >= {t_lo} && result <= {t_hi}\n"
                f"{{\n"
                f"    {fn_name}_inner(x).as(Int)\n"
                f"}}\n"
            )
            inputs = [(0,), (mask,), (mask + 1,), (10000,)]
            cases.append(
                DiffOracleCase(
                    case_id=f"f6_bitcast_{idx}",
                    family="6_random_diff_oracle",
                    title=f"(x & {mask}).as({target})",
                    fn_name=fn_name,
                    source=src,
                    test_inputs=inputs,
                    py_eval=ev,
                    py_ensures=(lambda lo_=t_lo, hi_=t_hi: (lambda r, *_: lo_ <= r <= hi_))(),
                    arg_types=("Int",),
                )
            )

    return cases


def execute_diff_batch(
    tautc_bin: Path,
    batch: list[DiffOracleCase],
    tmp_dir: Path,
    batch_idx: int,
) -> list[FalseGreen]:
    """Compiles and executes a batch of verified-PASS differential oracle cases via Kova."""
    if not batch:
        return []

    def build_harness(sub: list[DiffOracleCase]) -> str:
        lines = ["import std.os.io", "import std.text", ""]
        for c in sub:
            lines.append(c.source)
        lines.append("pub fn main() Int {")
        for ci, c in enumerate(sub):
            for ii, inp in enumerate(c.test_inputs):
                args_str = ", ".join(str(v) for v in inp)
                lines.append(
                    f'    io.println("CASE:{ci}:{ii}=" ++ text.from_int({c.fn_name}({args_str})))'
                )
        lines.append("    0")
        lines.append("}")
        return "\n".join(lines) + "\n"

    harness_path = tmp_dir / f"diff_batch_{batch_idx}.taut"
    harness_path.write_text(build_harness(batch), encoding="utf-8")
    res = subprocess.run(
        [str(tautc_bin), "run", "--allow-partial-coverage", "--skip-verify", str(harness_path)],
        capture_output=True,
        text=True,
        timeout=60,
    )

    if res.returncode != 0:
        # Bisect / run individually so we pinpoint the exact trapping verified-PASS program!
        if len(batch) == 1:
            c = batch[0]
            return [
                FalseGreen(
                    case_id=c.case_id,
                    family=c.family,
                    title=c.title,
                    reason=f"VERIFIED-PASS program TRAPPED/FAILED at runtime (rc={res.returncode}): {res.stderr.strip()[:200]}",
                    snippet=c.source.strip(),
                )
            ]
        mid = len(batch) // 2
        return execute_diff_batch(tautc_bin, batch[:mid], tmp_dir, batch_idx * 10 + 1) + execute_diff_batch(
            tautc_bin, batch[mid:], tmp_dir, batch_idx * 10 + 2
        )

    observed: dict[tuple[int, int], int] = {}
    for line in res.stdout.splitlines():
        if line.startswith("CASE:") and "=" in line:
            head, val_s = line.split("=", 1)
            parts = head.split(":")
            if len(parts) == 3:
                try:
                    observed[(int(parts[1]), int(parts[2]))] = int(val_s.strip())
                except ValueError:
                    pass

    fgs: list[FalseGreen] = []
    for ci, c in enumerate(batch):
        for ii, inp in enumerate(c.test_inputs):
            obs = observed.get((ci, ii))
            exp = c.py_eval(*inp)
            if obs is None:
                fgs.append(
                    FalseGreen(
                        case_id=c.case_id,
                        family=c.family,
                        title=c.title,
                        reason=f"missing runtime output for input {inp}",
                        snippet=c.source.strip(),
                    )
                )
                break
            if exp is not None and obs != exp:
                fgs.append(
                    FalseGreen(
                        case_id=c.case_id,
                        family=c.family,
                        title=c.title,
                        reason=f"oracle mismatch on input {inp}: runtime={obs} != python={exp}",
                        snippet=c.source.strip(),
                    )
                )
                break
            if not c.py_ensures(obs, *inp):
                fgs.append(
                    FalseGreen(
                        case_id=c.case_id,
                        family=c.family,
                        title=c.title,
                        reason=f"RUNTIME ENSURES VIOLATION on input {inp}: runtime={obs} violates verified ensures!",
                        snippet=c.source.strip(),
                    )
                )
                break
    return fgs


def main() -> int:
    ap = argparse.ArgumentParser(description="Deterministic differential soundness fuzzer for tautc")
    ap.add_argument("--seed", type=int, default=20261222, help="Deterministic RNG seed")
    ap.add_argument("--cases", type=int, default=300, help="Target total cases across all 6 families")
    ap.add_argument("--quick", action="store_true", help="Fast smoke mode (~60 cases)")
    ap.add_argument("--tautc-bin", type=str, default=None, help="Path to prebuilt tautc binary")
    ap.add_argument("--rebuild", action="store_true", help="Force rebuild of /tmp/taut_soundness_fuzz/tautc")
    ap.add_argument("--no-exec", action="store_true", help="Skip Kova execution of verified differential cases")
    ap.add_argument("--json-report", type=str, default=None, help="Write JSON report to this path")
    args = ap.parse_args()

    t0 = time.monotonic()
    root = repo_root()
    tautc_bin = ensure_tautc_binary(root, args.tautc_bin, args.rebuild)
    rng = random.Random(args.seed)

    f1 = build_family1_refinement_smuggling(rng)
    f2 = build_family2_arith_edge_cases(rng)
    f3 = build_family3_contracts(rng)
    f4 = build_family4_bounds_loops(rng)
    f5 = build_family5_mvs(rng)
    f7 = build_family7_finite_float_ieee754(rng)

    adv_cases = f1 + f2 + f3 + f4 + f5 + f7
    if args.quick:
        # Stratified sample across all 6 adversarial families + 20 differential cases
        adv_cases = f1[:20] + f2[:8] + f3[:8] + f4[:6] + f5[:5] + f7[:16]
        diff_count = 20
    else:
        diff_count = max(60, args.cases - len(adv_cases))

    diff_cases = build_family6_diff_oracle(rng, diff_count)
    total_cases = len(adv_cases) + len(diff_cases)

    false_greens: list[FalseGreen] = []
    false_rejects: list[str] = []
    family_stats: dict[str, dict[str, int]] = {}

    def bump(fam: str, key: str) -> None:
        st = family_stats.setdefault(
            fam, {"total": 0, "rejected": 0, "accepted": 0, "false_greens": 0, "executed": 0}
        )
        st[key] = st.get(key, 0) + 1

    with tempfile.TemporaryDirectory(prefix="taut_fuzz_run_") as td:
        tmp_dir = Path(td)

        # 1. Run Families 1-5 (adversarial negative & positive controls)
        for i, c in enumerate(adv_cases):
            bump(c.family, "total")
            ok, data = run_verify(tautc_bin, c.source, tmp_dir, f"adv_{i}")
            if ok:
                bump(c.family, "accepted")
                if c.expect_reject:
                    bump(c.family, "false_greens")
                    false_greens.append(
                        FalseGreen(
                            case_id=c.case_id,
                            family=c.family,
                            title=c.title,
                            reason="ADVERSARIAL FALSE GREEN: verifier returned ok=true (0 diagnostics, 0 unproved)",
                            snippet=c.source.strip(),
                        )
                    )
            else:
                bump(c.family, "rejected")
                if not c.expect_reject:
                    codes = [d.get("code", "?") for d in data.get("diagnostics", [])]
                    false_rejects.append(f"{c.case_id} ({c.title}): unexpected reject {codes}")

        # 2. Run Family 6 (random differential oracle: verify -> compile & execute verified-PASS via Kova)
        verified_diff: list[DiffOracleCase] = []
        for i, c in enumerate(diff_cases):
            bump(c.family, "total")
            ok, _ = run_verify(tautc_bin, c.source, tmp_dir, f"diff_{i}")
            if ok:
                bump(c.family, "accepted")
                verified_diff.append(c)
            else:
                bump(c.family, "rejected")

        if not args.no_exec and verified_diff:
            batch_size = 20
            for b_idx in range(0, len(verified_diff), batch_size):
                sub = verified_diff[b_idx : b_idx + batch_size]
                for _ in sub:
                    bump("6_random_diff_oracle", "executed")
                batch_fgs = execute_diff_batch(tautc_bin, sub, tmp_dir, b_idx // batch_size)
                for fg in batch_fgs:
                    bump(fg.family, "false_greens")
                    false_greens.append(fg)

    elapsed = time.monotonic() - t0
    print(f"=== Taut Soundness Fuzzer (seed={args.seed}, cases={total_cases}, elapsed={elapsed:.2f}s) ===")
    print(f"Binary: {tautc_bin}")
    for fam in sorted(family_stats.keys()):
        st = family_stats[fam]
        exec_part = f" exec={st['executed']}" if st["executed"] else ""
        print(
            f"  {fam:28s} total={st['total']:3d} rejected={st['rejected']:3d} "
            f"accepted={st['accepted']:3d}{exec_part} FALSE_GREENS={st['false_greens']}"
        )
    print(f"TOTAL FALSE GREENS: {len(false_greens)} | UNEXPECTED POSITIVE REJECTS: {len(false_rejects)}")

    if false_greens:
        print("\n--- Sample False Greens (up to 40) ---")
        for fg in false_greens[:40]:
            print(f"  [FALSE GREEN] {fg.case_id} ({fg.family}): {fg.title} -> {fg.reason}")
        if len(false_greens) > 40:
            print(f"  ... and {len(false_greens) - 40} more false greens")

    if false_rejects:
        print("\n--- Unexpected Positive Rejects ---")
        for fr in false_rejects:
            print(f"  [FALSE REJECT] {fr}")

    if args.json_report:
        report = {
            "seed": args.seed,
            "cases": total_cases,
            "elapsed_s": round(elapsed, 3),
            "binary": str(tautc_bin),
            "family_stats": family_stats,
            "false_green_count": len(false_greens),
            "false_reject_count": len(false_rejects),
            "false_greens": [dataclasses.asdict(fg) for fg in false_greens],
            "false_rejects": false_rejects,
        }
        Path(args.json_report).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    return 0 if (len(false_greens) == 0 and len(false_rejects) == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
