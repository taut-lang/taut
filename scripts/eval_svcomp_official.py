#!/usr/bin/env python3
"""Official External SV-COMP (sosy-lab/sv-benchmarks) Apache-2.0 / BSD Evaluator.

Evaluates Taut's formal verification engine (`taut check --strict-overflow` +
`taut run --backend mir` concrete witness replay) directly against 2,000+ genuine
upstream verification tasks from `sosy-lab/sv-benchmarks` across 29 strictly
license-audited Apache-2.0 and BSD directories (ZERO GPL/LGPL files!).

Architecture (100% Fail-Closed, Hard CI Gate: `Wrong True == 0`):
  1. Programmatic License Audit:
     - Only scans the 29 verified Apache-2.0 / BSD directories.
     - Automatically scans every directory LICENSE* and every task file header
       and aborts/skips if any GPL/LGPL/AGPL license is ever encountered.
  2. Typed Clang C AST Lowering (`clang -fsyntax-only -Xclang -ast-dump=json`):
     - Uses Clang's real C typechecker (honoring `.yml` `data_model`: ILP32/LP64)
       so every implicit integer promotion, signed/unsigned cast, `#define`,
       and `#include` has exact C semantics.
     - Fail-closed: any unsupported C construct (raw pointers, `malloc`/`free`,
       `pthread_create`, arbitrary `goto`, `struct`/`union`, `unsigned long long`,
       float rounding modes, etc.) immediately returns `UNKNOWN` (score 0).
  3. Sound `TRUE` (+2 / -32):
     - Emitted ONLY when `taut check --strict-overflow` proves every obligation
       (exit 0) on the semantically exact Taut lowering (including synthesized
       proof-carrying candidate loop invariants / `decreases` ranking functions,
       which Taut verifies from scratch).
  4. Sound `FALSE` (+1 / -16):
     - Emitted ONLY when a concrete witness (seeded from Z3's counterexample
       model + structured boundary/random inputs) is replayed and confirmed via
       `taut run --backend mir` (for `unreach-call.prp` and `no-overflow.prp`)
       or hits an exact deterministic state-cycle lasso (for `termination.prp`).
  5. Honest `UNKNOWN` (0):
     - Emitted whenever a task is unsupported or neither proved nor witnessed.

Usage:
  python3 scripts/eval_svcomp_official.py --write-report
  python3 scripts/eval_svcomp_official.py --limit 200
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
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CACHE = Path("/tmp/taut_svcomp_cache")
REPORT_MD = ROOT / "benchmarks" / "verification" / "SVCOMP_OFFICIAL_REPORT.md"
REPORT_JSON = ROOT / "benchmarks" / "verification" / "svcomp_official_results.json"

# 29 strictly audited Apache-2.0 / BSD directories in sosy-lab/sv-benchmarks/c/.
# Strictly excludes all GPL/LGPL dirs (`heap-manipulation`, `loop-zilu`,
# `pthread-atomic`) and dirs lacking an explicit permissive LICENSE file.
PERMISSIVE_DIRS: dict[str, str] = {
    "array-cav19": "Apache-2.0",
    "array-crafted": "Apache-2.0",
    "array-examples": "Apache-2.0",
    "array-memsafety": "BSD-3",
    "array-patterns": "Apache-2.0",
    "array-tiling": "Apache-2.0",
    "bitvector-loops": "BSD-2",
    "bitvector-regression": "Apache-2.0",
    "floats-cbmc-regression": "BSD-4-CBMC",
    "floats-esbmc-regression": "Apache-2.0",
    "heap-data": "BSD-4-CBMC",
    "list-simple": "Apache-2.0",
    "loop-acceleration": "BSD-2",
    "loop-crafted": "Apache-2.0",
    "loop-industry-pattern": "Apache-2.0",
    "loop-invariants": "Apache-2.0",
    "loop-lit": "Apache-2.0",
    "loop-new": "Apache-2.0",
    "loop-simple": "Apache-2.0",
    "loops-crafted-1": "Apache-2.0",
    "pthread": "Apache-2.0",
    "pthread-lit": "Apache-2.0",
    "pthread-wmm": "BSD-4-CBMC",
    "recursive": "BSD-3",
    "recursive-simple": "Apache-2.0",
    "signedintegeroverflow-regression": "BSD-3",
    "termination-crafted": "BSD-3",
    "termination-crafted-lit": "BSD-3",
    "termination-restricted-15": "BSD-3",
}

GPL_RE = re.compile(r"\b(GPLv?[23]?|LGPL|AGPL|GNU General Public)\b", re.I)

SUPPORTED_PROPS = {"unreach-call.prp", "no-overflow.prp", "termination.prp"}

# Taut reserved keywords to rename safely if used as C identifiers
TAUT_KEYWORDS = {
    "fn", "pure", "pub", "let", "var", "if", "else", "while", "for", "in",
    "return", "match", "record", "enum", "type", "import", "true", "false",
    "requires", "ensures", "invariant", "decreases", "modifies", "ghost",
    "assert", "where", "self", "result", "discard", "break", "continue",
    "as", "inout", "linear", "trait", "impl", "const", "mod", "extern",
    "unsafe", "async", "await", "spawn", "loop", "old", "forall", "exists",
    "and", "or", "not", "ref", "move", "use", "struct", "class",
}


class UnsupportedC(Exception):
    """Fail-closed exception: triggers honest UNKNOWN (0 points), never Wrong True."""


def find_taut_bin(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit).resolve()
    env_bin = os.environ.get("TAUT_BIN")
    if env_bin:
        return Path(env_bin).resolve()
    local_bin = Path.home() / ".local" / "bin" / "taut"
    if local_bin.is_file():
        return local_bin
    rel = ROOT / "target" / "release" / "taut"
    if rel.is_file():
        return rel
    return Path("taut")


def ensure_svcomp_cache(cache_dir: Path) -> None:
    if (cache_dir / "c").is_dir():
        return
    print(f"[Setup] Sparse-cloning permissive sosy-lab/sv-benchmarks into {cache_dir}...")
    cache_dir.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [
            "git", "clone", "--depth", "1", "--filter=blob:none", "--sparse",
            "https://github.com/sosy-lab/sv-benchmarks.git", str(cache_dir),
        ],
        check=True,
    )
    sparse_paths = [f"c/{d}" for d in sorted(PERMISSIVE_DIRS)]
    subprocess.run(
        ["git", "-C", str(cache_dir), "sparse-checkout", "set", "--no-cone", *sparse_paths, "/README.md", "/LICENSE*"],
        check=True,
    )


def audit_licenses(cache_dir: Path) -> list[str]:
    """Programmatically verify ZERO GPL/LGPL/AGPL contamination in all 29 allowlisted dirs."""
    verified_dirs: list[str] = []
    for d in sorted(PERMISSIVE_DIRS):
        dp = cache_dir / "c" / d
        if not dp.is_dir():
            continue
        for fname in os.listdir(dp):
            fp = dp / fname
            if "license" in fname.lower():
                target = os.readlink(fp) if fp.is_symlink() else fp.read_text(errors="ignore")[:500]
                if GPL_RE.search(target):
                    raise RuntimeError(f"LICENSE GATE FAILURE: GPL detected in {fp}: {target[:120]}")
        verified_dirs.append(d)
    return verified_dirs


def parse_yml(yml_path: Path) -> dict[str, Any] | None:
    txt = yml_path.read_text(errors="ignore")
    if GPL_RE.search(txt[:2000]):
        return None
    m_in = re.search(r"input_files:\s*['\"]?([^'\"\n\r]+)['\"]?", txt)
    if not m_in:
        return None
    input_file = m_in.group(1).strip()
    m_dm = re.search(r"data_model:\s*(ILP32|LP64)", txt)
    data_model = m_dm.group(1) if m_dm else "ILP32"
    props: list[tuple[str, bool]] = []
    for m in re.finditer(
        r"property_file:\s*\S+/([^/\s]+\.prp)\s*\n\s*expected_verdict:\s*(true|false)",
        txt,
    ):
        props.append((m.group(1), m.group(2) == "true"))
    if not props:
        return None
    return {
        "yml": yml_path,
        "dir": yml_path.parent.name,
        "name": yml_path.stem,
        "input_path": yml_path.parent / input_file,
        "data_model": data_model,
        "properties": props,
    }


def c_int_spec(qual_type: str, data_model: str) -> tuple[bool, int] | None:
    """Return (is_signed, bit_width) for supported C integer types, else None."""
    t = qual_type.strip()
    t = re.sub(r"\b(const|volatile|restrict|static|extern|register)\b", "", t).strip()
    t = re.sub(r"\s+", " ", t)
    if t in ("_Bool", "bool"):
        return (False, 1)
    if t in ("signed char", "char"):
        return (True, 8)
    if t == "unsigned char":
        return (False, 8)
    if t in ("short", "signed short", "short int", "signed short int"):
        return (True, 16)
    if t in ("unsigned short", "unsigned short int"):
        return (False, 16)
    if t in ("int", "signed", "signed int"):
        return (True, 32)
    if t in ("unsigned int", "unsigned"):
        return (False, 32)
    if t in ("long", "signed long", "long int", "signed long int"):
        return (True, 32 if data_model == "ILP32" else 64)
    if t in ("unsigned long", "unsigned long int"):
        if data_model == "ILP32":
            return (False, 32)
        return None  # 64-bit unsigned cannot safely wrap inside signed 64-bit Int
    if t in ("long long", "signed long long", "long long int", "signed long long int"):
        return (True, 64)
    return None


def c_bounds(is_signed: bool, bits: int) -> tuple[int, int]:
    if bits == 1:
        return (0, 1)
    if is_signed:
        return (-(1 << (bits - 1)), (1 << (bits - 1)) - 1)
    return (0, (1 << bits) - 1)


def sanitize_ident(name: str) -> str:
    s = re.sub(r"[^a-zA-Z0-9_]", "_", name)
    if not s or s[0].isdigit():
        s = "v_" + s
    if s in TAUT_KEYWORDS or s.startswith("__"):
        s = "c_" + s
    return s


def dump_clang_ast(src_path: Path, data_model: str) -> tuple[dict[str, Any], str] | None:
    """Run clang to produce a real C-standard typed AST JSON matching `data_model`."""
    if not src_path.is_file():
        return None
    # Quick textual pre-screen for unsupported heavy constructs & GPL header check
    try:
        raw = src_path.read_text(errors="ignore")
    except Exception:
        return None
    if GPL_RE.search(raw[:2500]):
        return None
    # Skip multi-threaded C pthreads & heap-alloc tasks immediately (cannot soundly sequentialize!)
    if any(tok in raw for tok in ("pthread_create", "pthread_mutex", "malloc(", "calloc(", "realloc(", "free(")):
        return None
    ext = "cpp-output" if src_path.suffix == ".i" else "c"
    target_triple = "i686-linux-gnu" if data_model == "ILP32" else "x86_64-linux-gnu"
    attempts = [
        (["clang", "-x", ext, "-target", target_triple, "-fsyntax-only", "-Xclang", "-ast-dump=json", "-Wno-everything", str(src_path)], data_model),
    ]
    # Fallback to host clang only when system headers are included (only safe if LP64 or no `long` mismatch)
    if "#include" in raw:
        attempts.append(
            (["clang", "-x", ext, "-fsyntax-only", "-Xclang", "-ast-dump=json", "-Wno-everything", str(src_path)], "LP64")
        )
    for cmd, eff_dm in attempts:
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=8)
        except Exception:
            continue
        if proc.returncode == 0 and proc.stdout:
            try:
                # If ILP32 fell back to LP64 host clang and source mentions `long`, fail-closed!
                if data_model == "ILP32" and eff_dm == "LP64" and re.search(r"\blong\b", raw):
                    return None
                return (json.loads(proc.stdout), eff_dm)
            except Exception:
                continue
    return None


def is_user_decl(node: dict[str, Any], target_name: str) -> bool:
    """Check whether a FunctionDecl is a user-defined function (not system header)."""
    if node.get("kind") != "FunctionDecl":
        return False
    inner = node.get("inner") or []
    has_body = any(c.get("kind") == "CompoundStmt" for c in inner)
    if not has_body:
        return False
    loc = node.get("loc") or {}
    f = loc.get("file", "")
    if f and ("/usr/" in f or "/Library/" in f or "/opt/homebrew/" in f):
        return False
    name = node.get("name", "")
    if name in ("reach_error", "__VERIFIER_assert", "assume_abort_if_not", "__assert_fail", "abort"):
        return False
    return True


class CTautLowerer:
    """Fail-closed Clang Typed AST -> Taut Lowerer with Exact C Integer Semantics."""

    def __init__(self, ast: dict[str, Any], data_model: str, prop: str, mode: str) -> None:
        # prop: "unreach-call.prp" | "no-overflow.prp" | "termination.prp"
        # mode: "proof" | "witness"
        self.ast = ast
        self.data_model = data_model
        self.prop = prop
        self.mode = mode
        self.nondet_params: list[tuple[str, int, int]] = []  # (name, lo, hi)
        self.tmp_counter = 0
        self.loop_depth = 0
        self.loop_count = 0
        self.loops_with_decreases = 0
        self.has_loop = False
        self.has_nondet_in_loop = False
        self.loop_nondet_oracles: list[tuple[str, int, int]] = []  # (fn_name, lo, hi)
        self.uses_nd_step = False
        self.witness_seed_param: str | None = None
        self.has_recursion = False
        self.uses_reach_error = False
        self.user_fns: dict[str, dict[str, Any]] = {}
        self.global_vars: list[dict[str, Any]] = []
        self.var_types: dict[str, tuple[bool, int]] = {}  # taut_name -> (signed, bits)
        self.var_map: dict[str, str] = {}  # c_id -> taut_name
        self.used_names: set[str] = set()
        self.current_fn: str = ""
        self.current_ret_spec: tuple[bool, int] | None = (True, 32)
        self.lines: list[str] = []
        self.error_label_names: set[str] = set()

    def fresh_tmp(self, prefix: str = "t") -> str:
        self.tmp_counter += 1
        return f"_{prefix}_{self.tmp_counter}"

    def alloc_var(self, c_name: str, spec: tuple[bool, int]) -> str:
        base = sanitize_ident(c_name)
        name = base
        idx = 1
        while name in self.used_names:
            name = f"{base}_{idx}"
            idx += 1
        self.used_names.add(name)
        self.var_types[name] = spec
        return name

    def emit(self, indent: int, line: str) -> None:
        self.lines.append("    " * indent + line)

    def parse_qual_type(self, node: dict[str, Any]) -> tuple[bool, int]:
        qt = (node.get("type") or {}).get("desugaredQualType") or (node.get("type") or {}).get("qualType", "")
        spec = c_int_spec(qt, self.data_model)
        if spec is None:
            raise UnsupportedC(f"unsupported type: {qt}")
        return spec

    def emit_overflow_check(self, indent: int, expr_var: str, spec: tuple[bool, int]) -> None:
        is_signed, bits = spec
        if not is_signed or bits >= 64:
            return
        lo, hi = c_bounds(True, bits)
        if self.mode == "proof":
            # In proof mode: ALWAYS enforce signed width bounds (sound for BOTH
            # no-overflow.prp AND unreach-call.prp since C signed overflow is UB!)
            self.emit(indent, f"ghost {{ assert {lo} <= {expr_var} && {expr_var} <= {hi} }}")
        else:
            # In witness mode:
            if self.prop == "no-overflow.prp":
                self.emit(indent, f"if {expr_var} < {lo} || {expr_var} > {hi} {{ return 98 }}")
            else:
                # For unreach-call / termination, signed overflow is UB -> abort trace as non-witness!
                self.emit(indent, f"if {expr_var} < {lo} || {expr_var} > {hi} {{ return 0 }}")

    def emit_reach_error(self, indent: int) -> None:
        self.uses_reach_error = True
        if self.prop == "unreach-call.prp":
            if self.mode == "proof":
                # Use non-literal `0 == 1` so L1-Z3 checks path-condition unreachability
                # instead of syntactically short-circuiting literal `assert false`!
                self.emit(indent, "ghost { assert 0 == 1 }")
                self.emit(indent, "return 0")
            else:
                self.emit(indent, "return 99")
        else:
            # For no-overflow / termination, reach_error() aborts execution cleanly
            self.emit(indent, "return 0")

    def emit_assume(self, indent: int, cond_expr: str) -> None:
        self.emit(indent, f"if !({cond_expr}) {{ return 0 }}")

    def lower_cast(self, indent: int, val_var: str, src_spec: tuple[bool, int], dst_spec: tuple[bool, int]) -> str:
        if src_spec == dst_spec:
            return val_var
        s_sig, s_bits = src_spec
        d_sig, d_bits = dst_spec
        out = self.fresh_tmp("cast")
        if d_bits == 1:
            self.emit(indent, f"let {out} = if {val_var} != 0 {{ 1 }} else {{ 0 }}")
            return out
        if not d_sig:
            # Cast to unsigned width d_bits (exact C modulo 2^d_bits!)
            if d_bits >= 64:
                raise UnsupportedC("cast to unsigned 64-bit")
            mod = 1 << d_bits
            mask = mod - 1
            if s_sig and s_bits <= d_bits:
                self.emit(indent, f"let {out} = if {val_var} < 0 {{ {val_var} + {mod} }} else {{ {val_var} }}")
            elif not s_sig and s_bits <= d_bits:
                return val_var
            else:
                # General narrowing to unsigned d_bits
                self.emit(indent, f"let {out} = (({val_var} % {mod}) + {mod}) % {mod}")
            return out
        else:
            # Cast to signed width d_bits
            lo, hi = c_bounds(True, d_bits)
            if s_sig and s_bits <= d_bits:
                return val_var
            if not s_sig and s_bits < d_bits:
                return val_var
            if d_bits == 64:
                return val_var
            # Narrowing or unsigned->signed of same width: implementation-defined two's complement
            mod = 1 << d_bits
            half = 1 << (d_bits - 1)
            if not s_sig and s_bits == d_bits:
                self.emit(indent, f"let {out} = if {val_var} >= {half} {{ {val_var} - {mod} }} else {{ {val_var} }}")
                return out
            # Narrowing signed/unsigned -> narrower signed: wrap two's complement
            rem = self.fresh_tmp("rem")
            self.emit(indent, f"let {rem} = (({val_var} % {mod}) + {mod}) % {mod}")
            self.emit(indent, f"let {out} = if {rem} >= {half} {{ {rem} - {mod} }} else {{ {rem} }}")
            return out

    def lower_expr(self, indent: int, node: dict[str, Any]) -> tuple[str, tuple[bool, int]]:
        kind = node.get("kind", "")
        if kind == "ParenExpr":
            return self.lower_expr(indent, node["inner"][0])

        if kind == "IntegerLiteral":
            spec = self.parse_qual_type(node)
            val = int(node["value"])
            # Clang on LP64 host may type 2147483648 / 4294967295 as 64-bit `long` even under ILP32.
            lo, hi = c_bounds(spec[0], spec[1])
            if not (lo <= val <= hi):
                if -(1 << 63) <= val <= (1 << 63) - 1:
                    spec = (True, 64)
                else:
                    raise UnsupportedC(f"literal {val} out of {spec}")
            return (str(val), spec)

        if kind == "CharacterLiteral":
            spec = self.parse_qual_type(node)
            val = int(node["value"])
            return (str(val), spec)

        if kind == "DeclRefExpr":
            ref = node.get("referencedDecl") or {}
            rk = ref.get("kind", "")
            if rk == "EnumConstantDecl":
                name = ref.get("name", "")
                if name == "true":
                    t = self.fresh_tmp("ec")
                    self.emit(indent, f"let {t} = 1")
                    return (t, (True, 32))
                if name == "false":
                    t = self.fresh_tmp("ec")
                    self.emit(indent, f"let {t} = 0")
                    return (t, (True, 32))
                raise UnsupportedC(f"enum constant {name}")
            if rk not in ("VarDecl", "ParmVarDecl"):
                raise UnsupportedC(f"DeclRefExpr to {rk}")
            cid = ref.get("id", "")
            if cid not in self.var_map:
                raise UnsupportedC(f"unbound var {ref.get('name')}")
            vname = self.var_map[cid]
            return (vname, self.var_types[vname])

        if kind == "ImplicitCastExpr" or kind == "CStyleCastExpr":
            ck = node.get("castKind", "")
            inner = node.get("inner") or []
            if len(inner) != 1:
                raise UnsupportedC(f"cast inner len {len(inner)}")
            if ck == "LValueToRValue":
                return self.lower_expr(indent, inner[0])
            if ck in ("IntegralCast", "IntegralToBoolean", "NoOp"):
                dst_spec = self.parse_qual_type(node)
                v, src_spec = self.lower_expr(indent, inner[0])
                out = self.lower_cast(indent, v, src_spec, dst_spec)
                return (out, dst_spec)
            raise UnsupportedC(f"castKind {ck}")

        if kind == "UnaryOperator":
            op = node.get("opcode", "")
            is_postfix = node.get("isPostfix", False)
            inner = node["inner"][0]
            spec = self.parse_qual_type(node)
            if op in ("++", "--"):
                if inner.get("kind") != "DeclRefExpr":
                    raise UnsupportedC("inc/dec on non-var")
                cid = (inner.get("referencedDecl") or {}).get("id", "")
                if cid not in self.var_map:
                    raise UnsupportedC("unbound inc/dec var")
                vname = self.var_map[cid]
                vspec = self.var_types[vname]
                old_v = self.fresh_tmp("old")
                self.emit(indent, f"let {old_v} = {vname}")
                delta = "+ 1" if op == "++" else "- 1"
                nv = self.fresh_tmp("nv")
                if vspec[0]:
                    self.emit(indent, f"let {nv} = {vname} {delta}")
                    self.emit_overflow_check(indent, nv, vspec)
                else:
                    mod = 1 << vspec[1]
                    if vspec[1] >= 64:
                        raise UnsupportedC("u64 inc/dec")
                    self.emit(indent, f"let {nv} = (({vname} {delta}) + {mod}) % {mod}")
                self.emit(indent, f"{vname} = {nv}")
                return (old_v if is_postfix else vname, vspec)
            v, vspec = self.lower_expr(indent, inner)
            t = self.fresh_tmp("un")
            if op == "+":
                return (v, spec)
            if op == "-":
                if spec[0] and inner.get("kind") == "IntegerLiteral":
                    neg_val = -int(inner["value"])
                    lo, hi = c_bounds(True, spec[1])
                    if lo <= neg_val <= hi:
                        return (f"({neg_val})", spec)
                if spec[0]:
                    self.emit(indent, f"let {t} = 0 - {v}")
                    self.emit_overflow_check(indent, t, spec)
                else:
                    if spec[1] >= 64:
                        raise UnsupportedC("u64 neg")
                    mod = 1 << spec[1]
                    self.emit(indent, f"let {t} = ({mod} - ({v} % {mod})) % {mod}")
                return (t, spec)
            if op == "!":
                self.emit(indent, f"let {t} = if {v} == 0 {{ 1 }} else {{ 0 }}")
                return (t, (True, 32))
            if op == "~":
                if spec[0]:
                    self.emit(indent, f"let {t} = -1 - {v}")
                else:
                    if spec[1] >= 64:
                        raise UnsupportedC("u64 bitnot")
                    mask = (1 << spec[1]) - 1
                    self.emit(indent, f"let {t} = {mask} - {v}")
                return (t, spec)
            raise UnsupportedC(f"unary op {op}")

        if kind == "BinaryOperator":
            op = node.get("opcode", "")
            lhs_node, rhs_node = node["inner"][0], node["inner"][1]
            spec = self.parse_qual_type(node)
            if op == "=":
                if lhs_node.get("kind") != "DeclRefExpr":
                    raise UnsupportedC("assign to non-var")
                cid = (lhs_node.get("referencedDecl") or {}).get("id", "")
                if cid not in self.var_map:
                    raise UnsupportedC("assign unbound var")
                vname = self.var_map[cid]
                vspec = self.var_types[vname]
                rv, rspec = self.lower_expr(indent, rhs_node)
                rv = self.lower_cast(indent, rv, rspec, vspec)
                self.emit(indent, f"{vname} = {rv}")
                return (vname, vspec)
            if op in ("&&", "||"):
                # Short-circuit C semantics!
                lv, _ = self.lower_expr(indent, lhs_node)
                out = self.fresh_tmp("sc")
                if op == "&&":
                    self.emit(indent, f"var {out} Int = 0")
                    self.emit(indent, f"if {lv} != 0 {{")
                    rv, _ = self.lower_expr(indent + 1, rhs_node)
                    self.emit(indent + 1, f"{out} = if {rv} != 0 {{ 1 }} else {{ 0 }}")
                    self.emit(indent, "}")
                else:
                    self.emit(indent, f"var {out} Int = 1")
                    self.emit(indent, f"if {lv} == 0 {{")
                    rv, _ = self.lower_expr(indent + 1, rhs_node)
                    self.emit(indent + 1, f"{out} = if {rv} != 0 {{ 1 }} else {{ 0 }}")
                    self.emit(indent, "}")
                return (out, (True, 32))
            lv, lspec = self.lower_expr(indent, lhs_node)
            rv, rspec = self.lower_expr(indent, rhs_node)
            if op in ("==", "!=", "<", "<=", ">", ">="):
                t = self.fresh_tmp("cmp")
                self.emit(indent, f"let {t} = if {lv} {op} {rv} {{ 1 }} else {{ 0 }}")
                return (t, (True, 32))
            if op in ("+", "-", "*", "/", "%"):
                t = self.fresh_tmp("bin")
                if op in ("/", "%"):
                    # C division by zero is UB
                    if self.mode == "proof":
                        self.emit(indent, f"ghost {{ assert {rv} != 0 }}")
                    else:
                        self.emit(indent, f"if {rv} == 0 {{ return 0 }}")
                    if spec[0] and spec[1] < 64:
                        lo, _ = c_bounds(True, spec[1])
                        if self.mode == "proof":
                            self.emit(indent, f"ghost {{ assert !({lv} == {lo} && {rv} == -1) }}")
                        elif self.prop == "no-overflow.prp":
                            self.emit(indent, f"if {lv} == {lo} && {rv} == -1 {{ return 98 }}")
                        else:
                            self.emit(indent, f"if {lv} == {lo} && {rv} == -1 {{ return 0 }}")
                    self.emit(indent, f"let {t} = {lv} {op} {rv}")
                    return (t, spec)
                if spec[0]:
                    # Signed arithmetic (for bits <= 32, fits in Taut 64-bit Int except * of 64-bit!)
                    if spec[1] == 64:
                        # Native Taut 64-bit Int with --strict-overflow handles 64-bit overflow!
                        self.emit(indent, f"let {t} = {lv} {op} {rv}")
                    else:
                        self.emit(indent, f"let {t} = {lv} {op} {rv}")
                        self.emit_overflow_check(indent, t, spec)
                    return (t, spec)
                else:
                    # Unsigned wrap-around modulo 2^bits
                    if spec[1] >= 64:
                        raise UnsupportedC("unsigned 64-bit arith")
                    if op == "*" and spec[1] >= 32:
                        # (2^32 - 1)^2 > 2^63 - 1 would overflow Taut signed Int64!
                        raise UnsupportedC("unsigned 32-bit multiply may exceed i64")
                    mod = 1 << spec[1]
                    mask = mod - 1
                    if op == "+":
                        self.emit(indent, f"let {t} = ({lv} + {rv}) & {mask}")
                    elif op == "-":
                        self.emit(indent, f"let {t} = (({lv} - {rv}) + {mod}) & {mask}")
                    elif op == "*":
                        self.emit(indent, f"let {t} = ({lv} * {rv}) & {mask}")
                    return (t, spec)
            if op in ("&", "|", "^"):
                # Safe on non-negative values; for negative signed values C bitwise differs slightly in Taut?
                # Wait: Taut Int is two's complement 64-bit, so &, |, ^ on sign-extended 32-bit ints
                # matches 32-bit C two's complement bit-for-bit!
                t = self.fresh_tmp("bit")
                self.emit(indent, f"let {t} = {lv} {op} {rv}")
                return (t, spec)
            if op in ("<<", ">>"):
                if spec[0]:
                    raise UnsupportedC("signed shift UB semantics")
                if spec[1] >= 64:
                    raise UnsupportedC("u64 shift")
                mask = (1 << spec[1]) - 1
                if self.mode == "proof":
                    self.emit(indent, f"ghost {{ assert 0 <= {rv} && {rv} < {spec[1]} }}")
                else:
                    self.emit(indent, f"if {rv} < 0 || {rv} >= {spec[1]} {{ return 0 }}")
                t = self.fresh_tmp("sh")
                if op == "<<":
                    self.emit(indent, f"let {t} = ({lv} << {rv}) & {mask}")
                else:
                    self.emit(indent, f"let {t} = {lv} >> {rv}")
                return (t, spec)
            raise UnsupportedC(f"binary op {op}")

        if kind == "CompoundAssignOperator":
            op = node.get("opcode", "")
            lhs_node, rhs_node = node["inner"][0], node["inner"][1]
            if lhs_node.get("kind") != "DeclRefExpr":
                raise UnsupportedC("compound assign to non-var")
            cid = (lhs_node.get("referencedDecl") or {}).get("id", "")
            if cid not in self.var_map:
                raise UnsupportedC("compound assign unbound var")
            vname = self.var_map[cid]
            vspec = self.var_types[vname]
            comp_qt = node.get("computeLHSType", {}).get("desugaredQualType") or node.get("computeLHSType", {}).get("qualType", "")
            comp_spec = c_int_spec(comp_qt, self.data_model) or vspec
            base_op = op[:-1]
            if base_op not in ("+", "-", "*", "/", "%", "&", "|", "^"):
                raise UnsupportedC(f"compound assign op {op}")
            rv, rspec = self.lower_expr(indent, rhs_node)
            lv_c = self.lower_cast(indent, vname, vspec, comp_spec)
            rv_c = self.lower_cast(indent, rv, rspec, comp_spec)
            # Reuse arithmetic via synthetic binary computation
            t = self.fresh_tmp("ca")
            if base_op in ("/", "%"):
                if self.mode == "proof":
                    self.emit(indent, f"ghost {{ assert {rv_c} != 0 }}")
                else:
                    self.emit(indent, f"if {rv_c} == 0 {{ return 0 }}")
                self.emit(indent, f"let {t} = {lv_c} {base_op} {rv_c}")
            elif base_op in ("+", "-", "*"):
                if comp_spec[0]:
                    self.emit(indent, f"let {t} = {lv_c} {base_op} {rv_c}")
                    self.emit_overflow_check(indent, t, comp_spec)
                else:
                    if comp_spec[1] >= 64 or (base_op == "*" and comp_spec[1] >= 32):
                        raise UnsupportedC("unsigned compound mul/u64")
                    mod = 1 << comp_spec[1]
                    mask = mod - 1
                    if base_op == "-":
                        self.emit(indent, f"let {t} = (({lv_c} - {rv_c}) + {mod}) & {mask}")
                    else:
                        self.emit(indent, f"let {t} = ({lv_c} {base_op} {rv_c}) & {mask}")
            else:
                self.emit(indent, f"let {t} = {lv_c} {base_op} {rv_c}")
            res = self.lower_cast(indent, t, comp_spec, vspec)
            self.emit(indent, f"{vname} = {res}")
            return (vname, vspec)

        if kind == "ConditionalOperator":
            spec = self.parse_qual_type(node)
            cond_n, t_n, f_n = node["inner"][0], node["inner"][1], node["inner"][2]
            cv, _ = self.lower_expr(indent, cond_n)
            out = self.fresh_tmp("tern")
            self.emit(indent, f"var {out} Int = 0")
            self.emit(indent, f"if {cv} != 0 {{")
            tv, ts = self.lower_expr(indent + 1, t_n)
            tv = self.lower_cast(indent + 1, tv, ts, spec)
            self.emit(indent + 1, f"{out} = {tv}")
            self.emit(indent, "} else {")
            fv, fs = self.lower_expr(indent + 1, f_n)
            fv = self.lower_cast(indent + 1, fv, fs, spec)
            self.emit(indent + 1, f"{out} = {fv}")
            self.emit(indent, "}")
            return (out, spec)

        if kind == "CallExpr":
            inner = node.get("inner") or []
            callee_n = inner[0]
            args_n = inner[1:]
            cname = self.extract_callee_name(callee_n)
            if cname is None:
                raise UnsupportedC("indirect call")
            # Nondet generators
            nondet_map = {
                "__VERIFIER_nondet_bool": (False, 1),
                "__VERIFIER_nondet_char": (True, 8),
                "__VERIFIER_nondet_uchar": (False, 8),
                "__VERIFIER_nondet_short": (True, 16),
                "__VERIFIER_nondet_ushort": (False, 16),
                "__VERIFIER_nondet_int": (True, 32),
                "__VERIFIER_nondet_uint": (False, 32),
                "__VERIFIER_nondet_long": (True, 32 if self.data_model == "ILP32" else 64),
                "__VERIFIER_nondet_ulong": (False, 32) if self.data_model == "ILP32" else None,
            }
            if cname in nondet_map:
                spec = nondet_map[cname]
                if spec is None:
                    raise UnsupportedC("nondet_ulong LP64")
                if self.current_fn != "main":
                    raise UnsupportedC("nondet inside non-main helper")
                lo, hi = c_bounds(spec[0], spec[1])
                if self.loop_depth > 0:
                    self.has_nondet_in_loop = True
                    # In termination witness mode, seeded nondet cannot soundly prove non-termination.
                    if self.mode == "witness" and self.prop == "termination.prp":
                        raise UnsupportedC("nondet inside loop body")
                    idx_o = len(self.loop_nondet_oracles)
                    oname = f"_sv_nd_{idx_o}"
                    self.loop_nondet_oracles.append((oname, lo, hi))
                    self.uses_nd_step = True
                    self.emit(indent, "_nd_step = _nd_step.wrapping_add(1)")
                    t = self.fresh_tmp("nd")
                    if self.mode == "proof":
                        self.emit(indent, f"let {t} = {oname}(_nd_step)")
                    else:
                        if self.witness_seed_param is None:
                            self.witness_seed_param = f"nd_{len(self.nondet_params)}"
                            self.nondet_params.append((self.witness_seed_param, 0, 1000))
                        self.emit(indent, f"let {t} = {oname}(_nd_step, {self.witness_seed_param})")
                    return (t, spec)
                pname = f"nd_{len(self.nondet_params)}"
                self.nondet_params.append((pname, lo, hi))
                return (pname, spec)
            if cname in ("printf", "puts"):
                # Pure side-effect logging — evaluate args (for overflow checks!) and return 0
                for a in args_n:
                    # skip string literals
                    if self.is_string_expr(a):
                        continue
                    self.lower_expr(indent, a)
                t = self.fresh_tmp("pr")
                self.emit(indent, f"let {t} = 0")
                return (t, (True, 32))
            if cname in self.user_fns:
                if cname == self.current_fn:
                    self.has_recursion = True
                fdecl = self.user_fns[cname]
                ret_spec = self.fn_return_spec(fdecl)
                if ret_spec is None:
                    raise UnsupportedC(f"void call {cname} in expr")
                arg_vars = []
                for a in args_n:
                    av, _ = self.lower_expr(indent, a)
                    arg_vars.append(av)
                t = self.fresh_tmp("call")
                self.emit(indent, f"let {t} = sv_{sanitize_ident(cname)}({', '.join(arg_vars)})")
                return (t, ret_spec)
            raise UnsupportedC(f"call to {cname}")

        raise UnsupportedC(f"expr kind {kind}")

    def is_string_expr(self, node: dict[str, Any]) -> bool:
        k = node.get("kind", "")
        if k == "StringLiteral":
            return True
        if k == "ImplicitCastExpr" and len(node.get("inner") or []) == 1:
            return self.is_string_expr(node["inner"][0])
        return False

    def extract_callee_name(self, node: dict[str, Any]) -> str | None:
        k = node.get("kind", "")
        if k == "ImplicitCastExpr" and len(node.get("inner") or []) == 1:
            return self.extract_callee_name(node["inner"][0])
        if k == "DeclRefExpr":
            return (node.get("referencedDecl") or {}).get("name")
        return None

    def fn_return_spec(self, fdecl: dict[str, Any]) -> tuple[bool, int] | None:
        qt = (fdecl.get("type") or {}).get("qualType", "")
        ret_str = qt.split("(")[0].strip()
        if ret_str == "void":
            return None
        spec = c_int_spec(ret_str, self.data_model)
        if spec is None:
            raise UnsupportedC(f"unsupported return type {ret_str}")
        return spec

    def detect_error_labels(self, stmts: list[dict[str, Any]]) -> None:
        """Scan for canonical SV-COMP `ERROR: { reach_error(); abort(); }` labels."""
        for s in stmts:
            if s.get("kind") == "LabelStmt":
                lname = s.get("name", "")
                if self.is_reach_error_stmt(s):
                    self.error_label_names.add(lname)
            for c in s.get("inner") or []:
                if isinstance(c, dict):
                    self.detect_error_labels([c])

    def is_reach_error_stmt(self, node: dict[str, Any]) -> bool:
        k = node.get("kind", "")
        if k == "CallExpr":
            cn = self.extract_callee_name((node.get("inner") or [{}])[0])
            return cn in ("reach_error", "__assert_fail")
        if k in ("CompoundStmt", "LabelStmt"):
            return any(self.is_reach_error_stmt(c) for c in (node.get("inner") or []))
        return False

    def is_safe_eager_cond(self, node: dict[str, Any]) -> bool:
        """True iff evaluating `node` eagerly cannot trap, divide by zero, overflow, or mutate."""
        cur = self.unwrap_parens_and_bool_casts(node)
        k = cur.get("kind", "")
        if k in ("IntegerLiteral", "CharacterLiteral", "DeclRefExpr"):
            return True
        if k == "UnaryOperator":
            return cur.get("opcode") in ("!", "+", "-") and self.is_safe_eager_cond(cur["inner"][0])
        if k == "BinaryOperator":
            op = cur.get("opcode", "")
            if op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||"):
                return self.is_safe_eager_cond(cur["inner"][0]) and self.is_safe_eager_cond(cur["inner"][1])
        return False

    def lower_cond(self, indent: int, node: dict[str, Any]) -> str:
        cur = self.unwrap_parens_and_bool_casts(node)
        k = cur.get("kind", "")
        if k == "UnaryOperator" and cur.get("opcode") == "!":
            sub = self.lower_cond(indent, cur["inner"][0])
            return f"(!({sub}))"
        if k == "BinaryOperator":
            op = cur.get("opcode", "")
            if op in ("==", "!=", "<", "<=", ">", ">="):
                lv, _ = self.lower_expr(indent, cur["inner"][0])
                rv, _ = self.lower_expr(indent, cur["inner"][1])
                return f"({lv} {op} {rv})"
            if op in ("&&", "||") and self.is_safe_eager_cond(cur["inner"][1]):
                ls = self.lower_cond(indent, cur["inner"][0])
                rs = self.lower_cond(indent, cur["inner"][1])
                return f"({ls} {op} {rs})"
        v, _ = self.lower_expr(indent, node)
        return f"({v} != 0)"

    def lower_stmt(self, indent: int, node: dict[str, Any], loop_hint: tuple[str, str] | None = None) -> None:
        kind = node.get("kind", "")
        if kind == "NullStmt":
            return
        if kind == "CompoundStmt":
            children = node.get("inner") or []
            for idx_c, child in enumerate(children):
                self.lower_stmt(indent, child, loop_hint=loop_hint)
                if child.get("kind") == "ReturnStmt":
                    # Stop emitting dead statements after unconditional `return`
                    # (e.g. trailing `ERROR: { reach_error(); abort(); }`, whose
                    # reachable `goto ERROR;` jumps were already lowered inline!).
                    for dead in children[idx_c + 1:]:
                        if dead.get("kind") == "LabelStmt" and dead.get("name", "") not in self.error_label_names:
                            raise UnsupportedC(f"non-ERROR label after return: {dead.get('name')}")
                    break
            return
        if kind == "DeclStmt":
            for d in node.get("inner") or []:
                if d.get("kind") != "VarDecl":
                    raise UnsupportedC(f"decl {d.get('kind')}")
                sc = d.get("storageClass")
                if sc == "extern":
                    raise UnsupportedC("storageClass extern")
                if sc == "static" and (self.current_fn != "main" or self.loop_depth > 0):
                    raise UnsupportedC("storageClass static")
                spec = self.parse_qual_type(d)
                vname = self.alloc_var(d.get("name", "v"), spec)
                self.var_map[d["id"]] = vname
                init_nodes = d.get("inner") or []
                if init_nodes:
                    iv, ispec = self.lower_expr(indent, init_nodes[0])
                    iv = self.lower_cast(indent, iv, ispec, spec)
                    self.emit(indent, f"var {vname} Int = {iv}")
                elif sc == "static":
                    # C99 §6.7.8/10: static storage duration variables zero-initialize.
                    self.emit(indent, f"var {vname} Int = 0")
                else:
                    # Uninitialized local variable: treat as fresh nondet if outside loops
                    if self.loop_depth > 0 or self.current_fn != "main":
                        raise UnsupportedC("uninitialized var inside loop/helper")
                    lo, hi = c_bounds(spec[0], spec[1])
                    pname = f"nd_{len(self.nondet_params)}"
                    self.nondet_params.append((pname, lo, hi))
                    self.emit(indent, f"var {vname} Int = {pname}")
            return
        if kind == "LabelStmt":
            lname = node.get("name", "")
            if lname in self.error_label_names:
                self.emit_reach_error(indent)
                return
            raise UnsupportedC(f"non-ERROR label {lname}")
        if kind == "GotoStmt":
            target = node.get("targetLabelDeclId")
            # Check by looking up label name in text/error_label_names?
            # Clang GotoStmt doesn't always include label name directly; check label name if present!
            # Wait: clang emits `targetLabelDeclId` — match via pre-collected label map!
            if target in self.error_label_names:
                self.emit_reach_error(indent)
                return
            raise UnsupportedC("arbitrary goto")
        if kind == "ReturnStmt":
            inner = node.get("inner") or []
            if inner:
                rv, rspec = self.lower_expr(indent, inner[0])
                if self.current_ret_spec is not None:
                    rv = self.lower_cast(indent, rv, rspec, self.current_ret_spec)
                if self.current_fn == "main" and self.mode == "witness":
                    # Witness mode reserves 98 (overflow) and 99 (reach_error)!
                    self.emit(indent, "return 0")
                else:
                    self.emit(indent, f"return {rv}")
            else:
                self.emit(indent, "return 0")
            return
        if kind == "IfStmt":
            inner = node.get("inner") or []
            if node.get("hasInit") or node.get("hasVar"):
                raise UnsupportedC("if with init/var")
            cond_n = inner[0]
            then_n = inner[1]
            else_n = inner[2] if len(inner) > 2 else None
            # Special pattern: if (cond) { reach_error(); abort(); } or if (cond) goto ERROR;
            if else_n is None and (
                self.is_reach_error_stmt(then_n)
                or (then_n.get("kind") == "GotoStmt" and then_n.get("targetLabelDeclId") in self.error_label_names)
                or (
                    then_n.get("kind") == "CompoundStmt"
                    and len(then_n.get("inner") or []) == 1
                    and then_n["inner"][0].get("kind") == "GotoStmt"
                    and then_n["inner"][0].get("targetLabelDeclId") in self.error_label_names
                )
            ):
                cond_s = self.lower_cond(indent, cond_n)
                if self.prop == "unreach-call.prp" and self.mode == "proof":
                    self.uses_reach_error = True
                    self.emit(indent, f"ghost {{ assert !({cond_s}) }}")
                else:
                    self.emit(indent, f"if {cond_s} {{")
                    self.emit_reach_error(indent + 1)
                    self.emit(indent, "}")
                return
            cond_s = self.lower_cond(indent, cond_n)
            self.emit(indent, f"if {cond_s} {{")
            self.lower_stmt(indent + 1, then_n)
            if else_n is not None:
                self.emit(indent, "} else {")
                self.lower_stmt(indent + 1, else_n)
            self.emit(indent, "}")
            return
        if kind == "DoStmt":
            inner = node.get("inner") or []
            if len(inner) != 2 or self.loop_depth > 0 or self.stmt_has_break_or_continue(inner[0]):
                raise UnsupportedC("DoStmt unsupported shape")
            body_n, cond_n = inner[0], inner[1]
            # Exact C semantics: execute body once, then loop while cond holds.
            self.lower_stmt(indent, body_n)
            synth_while = {"kind": "WhileStmt", "inner": [cond_n, body_n]}
            self.lower_stmt(indent, synth_while, loop_hint=loop_hint)
            return
        if kind == "WhileStmt":
            self.has_loop = True
            self.loop_count += 1
            inner = node.get("inner") or []
            cond_n, body_n = inner[0], inner[1]
            # Support `while (__VERIFIER_nondet_*())` (even wrapped in casts/parens) and
            # `while (pure_cond && __VERIFIER_nondet_*())` for safety properties (NEVER termination!)
            nondet_guard_var: str | None = None
            unwrapped_cond = self.unwrap_parens_and_bool_casts(cond_n)
            if (
                self.prop != "termination.prp"
                and self.loop_depth == 0
                and self.current_fn == "main"
                and self.is_nondet_call_node(unwrapped_cond)
            ):
                pname = f"nd_{len(self.nondet_params)}"
                self.nondet_params.append((pname, 0, 2147483647))
                nondet_guard_var = self.fresh_tmp("it")
                self.emit(indent, f"var {nondet_guard_var} Int = 0")
                cond_expr = f"({nondet_guard_var} < {pname})"
            elif (
                self.prop != "termination.prp"
                and self.loop_depth == 0
                and self.current_fn == "main"
                and unwrapped_cond.get("kind") == "BinaryOperator"
                and unwrapped_cond.get("opcode") == "&&"
                and (
                    self.is_nondet_call_node(self.unwrap_parens_and_bool_casts(unwrapped_cond["inner"][0]))
                    or self.is_nondet_call_node(self.unwrap_parens_and_bool_casts(unwrapped_cond["inner"][1]))
                )
            ):
                lhs_u = self.unwrap_parens_and_bool_casts(unwrapped_cond["inner"][0])
                rhs_u = self.unwrap_parens_and_bool_casts(unwrapped_cond["inner"][1])
                other_n = rhs_u if self.is_nondet_call_node(lhs_u) else lhs_u
                other_cond = self.lower_pure_cond(other_n)
                pname = f"nd_{len(self.nondet_params)}"
                self.nondet_params.append((pname, 0, 2147483647))
                nondet_guard_var = self.fresh_tmp("it")
                self.emit(indent, f"var {nondet_guard_var} Int = 0")
                cond_expr = f"({other_cond} && ({nondet_guard_var} < {pname}))"
            else:
                # Only lower while loops whose condition is a pure side-effect-free expression!
                cond_expr = self.lower_pure_cond(cond_n)
            lasso_vars: list[str] = []
            if self.mode == "witness" and self.prop == "termination.prp" and self.loop_depth == 0 and self.loop_count == 1:
                lasso_vars = sorted(self.var_types.keys())
                if 1 <= len(lasso_vars) <= 5:
                    for idx_v, _vn in enumerate(lasso_vars):
                        self.emit(indent, f"var _lh_{idx_v} List[Int] = []")
                else:
                    lasso_vars = []
            self.emit(indent, f"while {cond_expr}")
            if self.mode == "proof" and loop_hint is not None:
                inv_s, dec_s = loop_hint
                if inv_s:
                    self.emit(indent + 1, f"invariant {inv_s}")
                if dec_s:
                    self.emit(indent + 1, f"decreases {dec_s}")
                    self.loops_with_decreases += 1
            self.emit(indent, "{")
            if self.mode == "witness":
                if lasso_vars:
                    self.emit(indent + 1, "var _li Int = 0")
                    self.emit(indent + 1, "while _li < len(_lh_0) {")
                    eq_parts = " && ".join(f"_lh_{idx_v}[_li] == {vn}" for idx_v, vn in enumerate(lasso_vars))
                    self.emit(indent + 2, f"if {eq_parts} {{ return 97 }}")
                    self.emit(indent + 2, "_li += 1")
                    self.emit(indent + 1, "}")
                    self.emit(indent + 1, "if len(_lh_0) < 96 {")
                    for idx_v, vn in enumerate(lasso_vars):
                        self.emit(indent + 2, f"_lh_{idx_v}.push({vn})")
                    self.emit(indent + 1, "}")
                self.emit(indent + 1, "_step_guard += 1")
                self.emit(indent + 1, "if _step_guard > 2000 { return 0 }")
            self.loop_depth += 1
            self.lower_stmt(indent + 1, body_n)
            if nondet_guard_var is not None:
                self.emit(indent + 1, f"{nondet_guard_var} += 1")
            self.loop_depth -= 1
            self.emit(indent, "}")
            return
        if kind == "ForStmt":
            self.has_loop = True
            self.loop_count += 1
            inner = node.get("inner") or []
            if len(inner) != 5:
                raise UnsupportedC(f"ForStmt inner len {len(inner)}")
            init_n, _condvar, cond_n, inc_n, body_n = inner
            if _condvar and _condvar.get("kind"):
                raise UnsupportedC("ForStmt condvar")
            if init_n and init_n.get("kind"):
                self.lower_stmt(indent, init_n)
            cond_expr = self.lower_pure_cond(cond_n) if (cond_n and cond_n.get("kind")) else "true"
            lasso_vars_f: list[str] = []
            if self.mode == "witness" and self.prop == "termination.prp" and self.loop_depth == 0 and self.loop_count == 1:
                lasso_vars_f = sorted(self.var_types.keys())
                if 1 <= len(lasso_vars_f) <= 5:
                    for idx_v, _vn in enumerate(lasso_vars_f):
                        self.emit(indent, f"var _lh_{idx_v} List[Int] = []")
                else:
                    lasso_vars_f = []
            self.emit(indent, f"while {cond_expr}")
            if self.mode == "proof" and loop_hint is not None:
                inv_s, dec_s = loop_hint
                if inv_s:
                    self.emit(indent + 1, f"invariant {inv_s}")
                if dec_s:
                    self.emit(indent + 1, f"decreases {dec_s}")
                    self.loops_with_decreases += 1
            self.emit(indent, "{")
            if self.mode == "witness":
                if lasso_vars_f:
                    self.emit(indent + 1, "var _li Int = 0")
                    self.emit(indent + 1, "while _li < len(_lh_0) {")
                    eq_parts = " && ".join(f"_lh_{idx_v}[_li] == {vn}" for idx_v, vn in enumerate(lasso_vars_f))
                    self.emit(indent + 2, f"if {eq_parts} {{ return 97 }}")
                    self.emit(indent + 2, "_li += 1")
                    self.emit(indent + 1, "}")
                    self.emit(indent + 1, "if len(_lh_0) < 96 {")
                    for idx_v, vn in enumerate(lasso_vars_f):
                        self.emit(indent + 2, f"_lh_{idx_v}.push({vn})")
                    self.emit(indent + 1, "}")
                self.emit(indent + 1, "_step_guard += 1")
                self.emit(indent + 1, "if _step_guard > 2000 { return 0 }")
            self.loop_depth += 1
            self.lower_stmt(indent + 1, body_n)
            if inc_n and inc_n.get("kind"):
                self.lower_stmt(indent + 1, inc_n)
            self.loop_depth -= 1
            self.emit(indent, "}")
            return
        if kind == "BreakStmt":
            self.emit(indent, "break")
            return
        if kind == "CallExpr":
            inner = node.get("inner") or []
            cname = self.extract_callee_name(inner[0]) if inner else None
            args_n = inner[1:]
            if cname in ("reach_error", "__assert_fail"):
                self.emit_reach_error(indent)
                return
            if cname == "abort":
                self.emit(indent, "return 0")
                return
            if cname == "__VERIFIER_assert" and len(args_n) == 1:
                cs = self.lower_cond(indent, args_n[0])
                if self.prop == "unreach-call.prp" and self.mode == "proof":
                    self.uses_reach_error = True
                    self.emit(indent, f"ghost {{ assert {cs} }}")
                else:
                    self.emit(indent, f"if !({cs}) {{")
                    self.emit_reach_error(indent + 1)
                    self.emit(indent, "}")
                return
            if cname in ("__VERIFIER_assume", "assume_abort_if_not") and len(args_n) == 1:
                cs = self.lower_cond(indent, args_n[0])
                self.emit_assume(indent, cs)
                return
            # Void user function call or expression call
            if cname in self.user_fns and self.fn_return_spec(self.user_fns[cname]) is None:
                arg_vars = []
                for a in args_n:
                    av, _ = self.lower_expr(indent, a)
                    arg_vars.append(av)
                self.emit(indent, f"discard sv_{sanitize_ident(cname)}({', '.join(arg_vars)})")
                return
            self.lower_expr(indent, node)
            return
        # Expression statement
        if kind in ("BinaryOperator", "CompoundAssignOperator", "UnaryOperator", "ParenExpr", "ImplicitCastExpr", "CStyleCastExpr"):
            self.lower_expr(indent, node)
            return
        raise UnsupportedC(f"stmt kind {kind}")

    def lower_pure_cond(self, node: dict[str, Any]) -> str:
        """Lower a side-effect-free C loop guard expression directly into a Taut Bool expression."""
        e, is_bool = self._lower_pure_expr(node)
        return e if is_bool else f"({e} != 0)"

    def _lower_pure_expr(self, node: dict[str, Any]) -> tuple[str, bool]:
        k = node.get("kind", "")
        if k == "ParenExpr":
            return self._lower_pure_expr(node["inner"][0])
        if k == "IntegerLiteral":
            return (str(int(node["value"])), False)
        if k == "DeclRefExpr":
            ref = node.get("referencedDecl") or {}
            cid = ref.get("id", "")
            if cid not in self.var_map:
                raise UnsupportedC("pure cond unbound var")
            return (self.var_map[cid], False)
        if k == "ImplicitCastExpr":
            ck = node.get("castKind", "")
            if ck in ("LValueToRValue", "NoOp"):
                return self._lower_pure_expr(node["inner"][0])
            if ck == "IntegralCast":
                dst = self.parse_qual_type(node)
                src_node = node["inner"][0]
                src = self.parse_qual_type(src_node)
                e, _ = self._lower_pure_expr(src_node)
                if src == dst or (src[0] == dst[0] and src[1] <= dst[1]) or (not src[0] and dst[0] and src[1] < dst[1]):
                    return (e, False)
                # Non-negative integer literal promoted to unsigned
                if src_node.get("kind") == "IntegerLiteral" and int(src_node["value"]) >= 0 and not dst[0] and dst[1] < 64:
                    return (e, False)
                # Signed -> unsigned exact inline conversion for 32-bit
                if src[0] and not dst[0] and src[1] <= dst[1] and dst[1] < 64:
                    mod = 1 << dst[1]
                    return (f"(if {e} < 0 {{ {e} + {mod} }} else {{ {e} }})", False)
            raise UnsupportedC(f"pure cond cast {ck}")
        if k == "UnaryOperator":
            op = node.get("opcode", "")
            e, is_b = self._lower_pure_expr(node["inner"][0])
            if op == "!":
                return (f"(!({e}))" if is_b else f"({e} == 0)", True)
            if op == "-":
                return (f"(0 - ({e}))", False)
            raise UnsupportedC(f"pure cond unary {op}")
        if k == "BinaryOperator":
            op = node.get("opcode", "")
            l, lb = self._lower_pure_expr(node["inner"][0])
            r, rb = self._lower_pure_expr(node["inner"][1])
            if op in ("&&", "||"):
                ls = l if lb else f"({l} != 0)"
                rs = r if rb else f"({r} != 0)"
                return (f"({ls} {op} {rs})", True)
            if op in ("==", "!=", "<", "<=", ">", ">="):
                if lb or rb:
                    raise UnsupportedC("bool cmp in pure cond")
                return (f"({l} {op} {r})", True)
            if op in ("+", "-", "*"):
                spec = self.parse_qual_type(node)
                if not spec[0]:
                    raise UnsupportedC("unsigned arith in pure cond")
                return (f"({l} {op} {r})", False)
            raise UnsupportedC(f"pure cond binop {op}")
        raise UnsupportedC(f"pure cond kind {k}")

    def unwrap_parens_and_bool_casts(self, node: dict[str, Any]) -> dict[str, Any]:
        cur = node
        while isinstance(cur, dict):
            k = cur.get("kind", "")
            inner = cur.get("inner") or []
            if k == "ParenExpr" and len(inner) == 1:
                cur = inner[0]
                continue
            if k == "ImplicitCastExpr" and cur.get("castKind") in ("IntegralToBoolean", "NoOp", "IntegralCast", "LValueToRValue") and len(inner) == 1:
                cur = inner[0]
                continue
            break
        return cur

    def is_nondet_call_node(self, node: dict[str, Any]) -> bool:
        if node.get("kind") != "CallExpr":
            return False
        inner = node.get("inner") or []
        if not inner:
            return False
        cname = self.extract_callee_name(inner[0]) or ""
        return cname.startswith("__VERIFIER_nondet_")

    def stmt_has_break_or_continue(self, node: dict[str, Any]) -> bool:
        k = node.get("kind", "")
        if k in ("BreakStmt", "ContinueStmt"):
            return True
        if k in ("WhileStmt", "ForStmt", "DoStmt"):
            return False
        return any(self.stmt_has_break_or_continue(c) for c in (node.get("inner") or []) if isinstance(c, dict))

    def collect_decl_ref_ids(self, node: dict[str, Any], out: set[str]) -> None:
        if node.get("kind") == "DeclRefExpr":
            cid = (node.get("referencedDecl") or {}).get("id", "")
            if cid:
                out.add(cid)
        for c in node.get("inner") or []:
            if isinstance(c, dict):
                self.collect_decl_ref_ids(c, out)

    def collect_error_label_ids(self, node: dict[str, Any]) -> None:
        if node.get("kind") == "LabelStmt":
            if self.is_reach_error_stmt(node):
                for c in node.get("inner") or []:
                    pass
                # LabelStmt has labelDeclId in Clang AST? Let's collect `declId` if present!
                if "declId" in node:
                    self.error_label_names.add(node["declId"])
                self.error_label_names.add(node.get("name", ""))
        for c in node.get("inner") or []:
            if isinstance(c, dict):
                self.collect_error_label_ids(c)

    def lower_program(self, loop_hint: tuple[str, str] | None = None) -> tuple[str, list[tuple[str, int, int]]]:
        top_inner = self.ast.get("inner") or []
        # Collect file-scope scalar VarDecls; allow them ONLY when zero helper functions reference them
        # (so lowering into `main()` preserves 100% exact C99 semantics including zero-initialization).
        candidate_globals: list[dict[str, Any]] = []
        for n in top_inner:
            if n.get("kind") == "VarDecl":
                loc = n.get("loc") or {}
                f = loc.get("file", "")
                if f and ("/usr/" in f or "/Library/" in f or "/opt/homebrew/" in f):
                    continue
                if n.get("storageClass") != "extern":
                    candidate_globals.append(n)
            if is_user_decl(n, ""):
                self.user_fns[n["name"]] = n

        if "main" not in self.user_fns:
            raise UnsupportedC("no main()")

        if candidate_globals:
            global_ids = {g.get("id", "") for g in candidate_globals}
            helper_refs: set[str] = set()
            for fname, fdecl in self.user_fns.items():
                if fname != "main":
                    self.collect_decl_ref_ids(fdecl, helper_refs)
            if global_ids & helper_refs:
                raise UnsupportedC("global mutable variable")
            # Validate every global has a supported scalar integer type
            for g in candidate_globals:
                self.parse_qual_type(g)
            self.global_vars = candidate_globals

        # Collect ERROR label ids across user functions
        for fn in self.user_fns.values():
            self.collect_error_label_ids(fn)

        # Lower helper functions first (excluding main)
        helper_blocks: list[str] = []
        for fname, fdecl in self.user_fns.items():
            if fname == "main":
                continue
            helper_blocks.append(self.lower_helper_fn(fname, fdecl))

        # Lower main()
        main_decl = self.user_fns["main"]
        main_body = [c for c in (main_decl.get("inner") or []) if c.get("kind") == "CompoundStmt"][0]
        self.current_fn = "main"
        self.current_ret_spec = (True, 32)
        self.var_map = {}
        self.var_types = {}
        self.used_names = set()
        self.nondet_params = []
        self.loop_nondet_oracles = []
        self.uses_nd_step = False
        self.witness_seed_param = None
        self.lines = []
        if self.mode == "witness":
            self.emit(1, "var _step_guard Int = 0")
        # Initialize main-only file-scope scalar globals (C99 §6.7.8/10 zero-init when no initializer)
        for g in self.global_vars:
            gspec = self.parse_qual_type(g)
            vname = self.alloc_var(g.get("name", "g"), gspec)
            self.var_map[g["id"]] = vname
            g_inits = g.get("inner") or []
            if g_inits:
                iv, ispec = self.lower_expr(1, g_inits[0])
                iv = self.lower_cast(1, iv, ispec, gspec)
                self.emit(1, f"var {vname} Int = {iv}")
            else:
                self.emit(1, f"var {vname} Int = 0")
        self.lower_stmt(1, main_body, loop_hint=loop_hint)
        if self.uses_nd_step:
            self.lines.insert(0, "    var _nd_step Int = 0")
        self.emit(1, "0")

        # Assemble Taut source
        out: list[str] = []
        if self.mode == "proof" and self.loop_nondet_oracles:
            out.append("import std.verify")
            out.append("")
        for oname, lo, hi in self.loop_nondet_oracles:
            if self.mode == "proof":
                out.append("@verify.opaque")
                out.append(f"pure fn {oname}(step Int) Int")
                out.append(f"    ensures {lo} <= result && result <= {hi}")
                out.append("{ 0 }")
                out.append("")
            else:
                span = min(hi - lo + 1, 256)
                mid = 0 if (lo <= 0 <= hi) else lo
                base_lo = max(lo, mid - span // 2)
                base_span = max(1, min(hi - base_lo + 1, span))
                out.append(f"fn {oname}(step Int, seed Int) Int {{")
                out.append(f"    let h = ((seed * 31 + step * 17) % {base_span} + {base_span}) % {base_span}")
                out.append(f"    {base_lo} + h")
                out.append("}")
                out.append("")
        for hb in helper_blocks:
            out.append(hb)
            out.append("")
        params_s = ", ".join(f"{p} Int" for p, _, _ in self.nondet_params)
        fn_kw = "pub pure fn" if self.mode == "proof" else "pub fn"
        out.append(f"{fn_kw} svcomp_entry({params_s}) Int")
        for p, lo, hi in self.nondet_params:
            out.append(f"    requires {lo} <= {p} && {p} <= {hi}")
        out.append("{")
        out.extend(self.lines)
        out.append("}")
        if self.mode == "proof":
            out.append("")
            out.append("pub fn main() Int { 0 }")
        return ("\n".join(out) + "\n", list(self.nondet_params))

    def lower_helper_fn(self, fname: str, fdecl: dict[str, Any]) -> str:
        self.current_fn = fname
        ret_spec = self.fn_return_spec(fdecl)
        self.current_ret_spec = ret_spec
        self.var_map = {}
        self.var_types = {}
        self.used_names = set()
        self.lines = []
        params: list[tuple[str, tuple[bool, int]]] = []
        body = None
        for c in fdecl.get("inner") or []:
            if c.get("kind") == "ParmVarDecl":
                pspec = self.parse_qual_type(c)
                vname = self.alloc_var(c.get("name", "p"), pspec)
                self.var_map[c["id"]] = vname
                params.append((vname, pspec))
            elif c.get("kind") == "CompoundStmt":
                body = c
        if body is None:
            raise UnsupportedC(f"helper {fname} has no body")
        if self.mode == "witness":
            self.emit(1, "var _step_guard Int = 0")
        self.lower_stmt(1, body)
        self.emit(1, "0")
        p_str = ", ".join(f"{vn} Int" for vn, _ in params)
        fn_kw = "pub pure fn" if self.mode == "proof" else "pub fn"
        hdr = [f"{fn_kw} sv_{sanitize_ident(fname)}({p_str}) Int"]
        for vn, ps in params:
            lo, hi = c_bounds(ps[0], ps[1])
            hdr.append(f"    requires {lo} <= {vn} && {vn} <= {hi}")
        hdr.append("{")
        hdr.extend(self.lines)
        hdr.append("}")
        return "\n".join(hdr)


def extract_loop_hints(taut_src: str, prop: str) -> list[tuple[str, str]]:
    """Generate sound proof-carrying candidate (invariant, decreases) pairs.

    NOTE: `taut check` verifies every candidate from scratch (Fail-Closed!), so
    a candidate can NEVER cause Wrong True!
    """
    hints: list[tuple[str, str]] = [] if prop == "termination.prp" else [("", "")]
    # Find declared mutable Int vars in svcomp_entry
    vars_found = re.findall(r"\bvar\s+([a-zA-Z_][a-zA-Z0-9_]*)\s+Int\b", taut_src)
    # Find simple `while (X < C)` / `while (X > 0)` / `while (X >= Y)` patterns
    m_lt = re.search(r"while\s+\(([a-zA-Z_]\w*)\s*<\s*(\d+)\)", taut_src)
    if m_lt:
        v, bound = m_lt.group(1), m_lt.group(2)
        hints.append((f"0 <= {v} && {v} <= {bound}", f"{bound} - {v}"))
    m_le = re.search(r"while\s+\(([a-zA-Z_]\w*)\s*<=\s*(\d+)\)", taut_src)
    if m_le:
        v, bound = m_le.group(1), int(m_le.group(2))
        hints.append((f"0 <= {v} && {v} <= {bound + 1}", f"{bound + 1} - {v}"))
    m_gt0 = re.search(r"while\s+\(([a-zA-Z_]\w*)\s*>\s*0\)", taut_src)
    if m_gt0:
        v = m_gt0.group(1)
        hints.append(("", v))
        hints.append((f"{v} >= 0", v))
    m_ge0 = re.search(r"while\s+\(([a-zA-Z_]\w*)\s*>=\s*0\)", taut_src)
    if m_ge0:
        v = m_ge0.group(1)
        hints.append(("", f"{v} + 1"))
    m_cmp = re.search(r"while\s+\(([a-zA-Z_]\w*)\s*(<|<=|>|>=)\s*([a-zA-Z_]\w*)\)", taut_src)
    if m_cmp:
        a, op, b = m_cmp.group(1), m_cmp.group(2), m_cmp.group(3)
        if op in ("<", "<="):
            hints.append(("", f"if {b} >= {a} {{ {b} - {a} + 1 }} else {{ 0 }}"))
            hints.append((f"{a} <= {b} + 1", f"{b} - {a} + 1"))
        else:
            hints.append(("", f"if {a} >= {b} {{ {a} - {b} + 1 }} else {{ 0 }}"))
            hints.append((f"{b} <= {a} + 1", f"{a} - {b} + 1"))
    if prop == "termination.prp" and len(vars_found) <= 4:
        # Filter out synthetic helper counters
        real_vars = [v for v in vars_found if not v.startswith(("_nd_", "_it_", "_step_"))][:4]
        for v in real_vars[:3]:
            hints.append(("", f"if {v} >= 0 {{ {v} }} else {{ 0 - {v} }}"))
            hints.append(("", f"if {v} >= 0 {{ {v} + 1 }} else {{ 0 }}"))
        if len(real_vars) >= 2:
            a, b = real_vars[0], real_vars[1]
            hints.append(("", f"if {a} + {b} >= 0 {{ {a} + {b} }} else {{ 0 }}"))
            hints.append(("", f"if {a} - {b} >= 0 {{ {a} - {b} }} else {{ 0 }}"))
            hints.append(("", f"if {b} - {a} >= 0 {{ {b} - {a} }} else {{ 0 }}"))
            hints.append(("", f"if 2 * {a} + {b} >= 0 {{ 2 * {a} + {b} }} else {{ 0 }}"))
            hints.append(("", f"if {a} + 2 * {b} >= 0 {{ {a} + 2 * {b} }} else {{ 0 }}"))
    # Deduplicate preserving order
    seen: set[tuple[str, str]] = set()
    uniq: list[tuple[str, str]] = []
    for h in hints:
        if h not in seen:
            seen.add(h)
            uniq.append(h)
    return uniq[:10] if prop == "termination.prp" else uniq[:5]


def parse_z3_counterexample(output: str, params: list[tuple[str, int, int]]) -> list[int] | None:
    m = re.search(r"=\s*counterexample:\s*(.+)", output)
    if not m:
        return None
    kv: dict[str, int] = {}
    for pair in m.group(1).split(","):
        if "=" in pair:
            k, v = pair.split("=", 1)
            try:
                kv[k.strip()] = int(v.strip())
            except ValueError:
                pass
    vals: list[int] = []
    for pname, lo, hi in params:
        if pname not in kv:
            return None
        v = kv[pname]
        if not (lo <= v <= hi):
            return None
        vals.append(v)
    return vals


def build_witness_vectors(
    params: list[tuple[str, int, int]], z3_ce: list[int] | None
) -> list[list[int]]:
    if not params:
        return [[]]
    vecs: list[list[int]] = []
    if z3_ce is not None:
        vecs.append(z3_ce)
    # Structured single-axis & boundary probes
    def clamp(v: int, lo: int, hi: int) -> int:
        return max(lo, min(hi, v))

    if len(params) == 1:
        lo, hi = params[0][1], params[0][2]
        cands = [0, 1, -1, 2, 3, 4, 5, 6, 7, 8, 10, 16, -2, -3, -5, -10, 100, -100, lo, hi, lo + 1, hi - 1]
        for c in cands:
            if lo <= c <= hi:
                vecs.append([c])
    elif len(params) <= 6:
        base_vals = [0, 1, -1, 2, 3, 5, -2, 10, 100]
        for bv in base_vals:
            vecs.append([clamp(bv, lo, hi) for _, lo, hi in params])
        vecs.append([lo for _, lo, _ in params])
        vecs.append([hi for _, _, hi in params])
        # Vary one parameter at a time
        for idx, (_, lo, hi) in enumerate(params):
            for bv in (0, 1, -1, 2, 3, -5, 10, lo, hi):
                if lo <= bv <= hi:
                    row = [clamp(0, p_lo, p_hi) for _, p_lo, p_hi in params]
                    row[idx] = bv
                    vecs.append(row)
        # Small deterministic pseudo-random grid
        seed = 1234567
        for _ in range(24):
            row = []
            for _, lo, hi in params:
                seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
                span = min(hi - lo, 256)
                v = clamp((seed % (span + 1)) - span // 2, lo, hi)
                row.append(v)
            vecs.append(row)
    # Deduplicate
    seen: set[tuple[int, ...]] = set()
    uniq: list[list[int]] = []
    for v in vecs:
        t = tuple(v)
        if t not in seen:
            seen.add(t)
            uniq.append(v)
    return uniq[:60]


def run_witness_replay(
    taut_bin: Path,
    witness_base_src: str,
    params: list[tuple[str, int, int]],
    vectors: list[list[int]],
    target_rc: int,
    base_env: dict[str, str],
) -> bool:
    """Replay concrete input vectors inside `taut run --backend mir` (100% sound FALSE!)."""
    if not vectors:
        return False
    driver = [witness_base_src, "", "pub fn main() Int {"]
    for idx, vec in enumerate(vectors):
        args_s = ", ".join(str(x) for x in vec)
        driver.append(f"    let r_{idx} = svcomp_entry({args_s})")
        driver.append(f"    if r_{idx} == {target_rc} {{ return {target_rc} }}")
    driver.append("    0")
    driver.append("}")
    full_src = "\n".join(driver) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".taut", delete=False) as tf:
        tf.write(full_src)
        tpath = tf.name
    try:
        proc = subprocess.run(
            [str(taut_bin), "run", "--backend", "mir", tpath],
            env=base_env,
            capture_output=True,
            text=True,
            timeout=6,
        )
        return proc.returncode == 0 and f"main() => {target_rc}" in proc.stdout
    except Exception:
        return False
    finally:
        try:
            os.unlink(tpath)
        except OSError:
            pass


def evaluate_task(
    taut_bin: Path,
    task: dict[str, Any],
    base_env: dict[str, str],
) -> list[dict[str, Any]]:
    """Evaluate all supported properties of one official SV-COMP .yml task."""
    t0 = time.perf_counter()
    results: list[dict[str, Any]] = []
    relevant_props = [(p, exp) for p, exp in task["properties"] if p in SUPPORTED_PROPS]
    if not relevant_props:
        return []

    dumped = dump_clang_ast(task["input_path"], task["data_model"])
    if dumped is None:
        for prop, exp in relevant_props:
            results.append({
                "dir": task["dir"], "name": task["name"], "property": prop,
                "expected": exp, "verdict": "UNKNOWN", "reason": "clang_skip_or_unsupported",
                "score": 0, "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 1),
            })
        return results
    ast, eff_dm = dumped

    for prop, exp in relevant_props:
        tp0 = time.perf_counter()
        verdict = "UNKNOWN"
        reason = "unproved"
        try:
            # 1. Lower to proof-mode Taut
            low_p = CTautLowerer(ast, eff_dm, prop, mode="proof")
            proof_src, params = low_p.lower_program()
            # If termination.prp and recursion present -> fail-closed (needs recursive decreases)
            if prop == "termination.prp" and low_p.has_recursion:
                raise UnsupportedC("recursive termination")
            # For termination.prp, EVERY loop MUST have a verified `decreases` clause!
            if prop == "termination.prp" and low_p.has_loop:
                hints = [h for h in extract_loop_hints(proof_src, prop) if h[1]]
            elif low_p.has_loop:
                hints = extract_loop_hints(proof_src, prop)
            else:
                hints = [("", "")]

            # Attempt 1: Sound deductive proof via `taut check --strict-overflow`
            z3_ce: list[int] | None = None
            proved = False
            for idx_h, hint in enumerate(hints):
                if idx_h == 0 and hint == ("", ""):
                    src_try = proof_src
                    low_try = low_p
                else:
                    low_try = CTautLowerer(ast, eff_dm, prop, mode="proof")
                    src_try, _ = low_try.lower_program(loop_hint=hint)
                # HARD SOUNDNESS GATE for termination.prp: every loop MUST carry `decreases`!
                if prop == "termination.prp" and low_try.loop_count != low_try.loops_with_decreases:
                    continue
                with tempfile.NamedTemporaryFile("w", suffix=".taut", delete=False) as tf:
                    tf.write(src_try)
                    tpath = tf.name
                try:
                    proc = subprocess.run(
                        [str(taut_bin), "check", "--strict-overflow", tpath],
                        env=base_env,
                        capture_output=True,
                        text=True,
                        timeout=6,
                    )
                    combined = proc.stdout + "\n" + proc.stderr
                    if proc.returncode == 0:
                        proved = True
                        verdict = "TRUE"
                        reason = "proved_taut_check" if hint == ("", "") else f"proved_hint_{idx_h}"
                        break
                    if z3_ce is None and not low_p.has_loop:
                        z3_ce = parse_z3_counterexample(combined, params)
                except subprocess.TimeoutExpired:
                    pass
                finally:
                    try:
                        os.unlink(tpath)
                    except OSError:
                        pass

            # Attempt 2: Concrete Witness Replay in `taut run --backend mir` (for FALSE!)
            # - unreach-call.prp -> target_rc 99 (concrete trace reaches `reach_error()`)
            # - no-overflow.prp  -> target_rc 98 (concrete trace hits signed integer overflow)
            # - termination.prp  -> target_rc 97 (concrete trace hits exact deterministic state-cycle lasso!)
            if not proved and prop in ("unreach-call.prp", "no-overflow.prp", "termination.prp"):
                target_rc = 99 if prop == "unreach-call.prp" else (98 if prop == "no-overflow.prp" else 97)
                low_w = CTautLowerer(ast, eff_dm, prop, mode="witness")
                wit_src, w_params = low_w.lower_program()
                if prop == "termination.prp" and (low_w.loop_count != 1 or low_w.has_nondet_in_loop or low_w.has_recursion):
                    pass
                else:
                    vecs = build_witness_vectors(w_params, z3_ce)
                    if run_witness_replay(taut_bin, wit_src, w_params, vecs, target_rc, base_env):
                        verdict = "FALSE"
                        reason = "concrete_lasso_witness" if prop == "termination.prp" else "concrete_mir_witness"
        except UnsupportedC as ex:
            verdict = "UNKNOWN"
            reason = f"unsupported:{ex}"
        except Exception as ex:
            verdict = "UNKNOWN"
            reason = f"err:{type(ex).__name__}"

        # SV-COMP official scoring
        if verdict == "TRUE":
            score = 2 if exp else -32
        elif verdict == "FALSE":
            score = 1 if (not exp) else -16
        else:
            score = 0

        results.append({
            "dir": task["dir"],
            "name": task["name"],
            "property": prop,
            "expected": exp,
            "verdict": verdict,
            "reason": reason,
            "score": score,
            "elapsed_ms": round((time.perf_counter() - tp0) * 1000.0, 1),
        })
    return results


def render_report(summary: dict[str, Any], by_dir: dict[str, dict[str, Any]], by_prop: dict[str, dict[str, Any]]) -> str:
    lines = [
        "# Official External SV-COMP (`sosy-lab/sv-benchmarks`) Verification Report",
        "",
        "> Auto-generated by `python3 scripts/eval_svcomp_official.py --write-report`.",
        "> **Strict License Gate**: Evaluates ONLY 29 programmatically audited **Apache-2.0 / BSD** directories (ZERO GPL/LGPL files; upstream repo cached externally, never vendored).",
        "> **Soundness Architecture**: `TRUE` requires full `taut check --strict-overflow` proof on Clang-typed exact C lowering; `FALSE` requires verified concrete witness replay in `taut run --backend mir`; all unsupported constructs fail-closed to `UNKNOWN` (0).",
        "",
        "## Headline Official SV-COMP Scorecard",
        "",
        "| Metric | Result | Gate |",
        "|---|---:|---|",
        f"| **Audited Permissive Directories** | **{summary['audited_dirs']}** (Apache-2.0 / BSD only, 0 GPL) | 100% permissive |",
        f"| **Official `.yml` Benchmark Tasks Scanned** | **{summary['total_yml_tasks']}** | >= 1,000 official tasks |",
        f"| **Official `(Task, Property)` Obligations Evaluated** | **{summary['total_obligations']}** | `unreach-call` / `no-overflow` / `termination` |",
        f"| **Decided Tasks (`TRUE` + `FALSE`)** | **{summary['decided']}** ({summary['correct_true']} Correct True + {summary['correct_false']} Correct False) | Sound decisions |",
        f"| **Honest Fail-Closed `UNKNOWN`** | **{summary['unknown']}** | Unsupported C constructs / unannotated loops |",
        f"| **`Wrong True` (Soundness Escapes, -32 each)** | **{summary['wrong_true']}** | **HARD GATE: MUST == 0** |",
        f"| **`Wrong False` (False Rejections, -16 each)** | **{summary['wrong_false']}** | **MUST == 0** |",
        f"| **Official SV-COMP Score** | **{summary['svcomp_score']:+d}** (Precision: **{summary['precision_pct']:.2f}%**) | Positive & 100% sound |",
        f"| **Total Wall-Clock Time** | **{summary['elapsed_sec']:.1f} s** | Parallel 8-worker run |",
        "",
        "## Per-Property Breakdown",
        "",
        "| Property | Obligations | Correct True (+2) | Correct False (+1) | Unknown (0) | Wrong True (-32) | Wrong False (-16) | SV-COMP Score |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for prop, st in sorted(by_prop.items()):
        lines.append(
            f"| `{prop}` | {st['total']} | {st['correct_true']} | {st['correct_false']} | "
            f"{st['unknown']} | {st['wrong_true']} | {st['wrong_false']} | {st['score']:+d} |"
        )
    lines.extend([
        "",
        "## Per-Directory Breakdown (29 Audited Apache-2.0 / BSD Directories)",
        "",
        "| Directory | License | Obligations | Correct True | Correct False | Unknown | Wrong True | Wrong False | Score |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for d, st in sorted(by_dir.items()):
        lines.append(
            f"| `{d}` | `{PERMISSIVE_DIRS.get(d, '?')}` | {st['total']} | {st['correct_true']} | "
            f"{st['correct_false']} | {st['unknown']} | {st['wrong_true']} | {st['wrong_false']} | {st['score']:+d} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(description="Evaluate Taut on official permissive sosy-lab/sv-benchmarks.")
    ap.add_argument("--cache-dir", default=str(DEFAULT_CACHE), help="External sv-benchmarks sparse cache dir")
    ap.add_argument("--taut-bin", default=None, help="Path to taut binary")
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 4), help="Worker threads")
    ap.add_argument("--limit", type=int, default=0, help="Optional max .yml tasks (0 = all)")
    ap.add_argument("--dirs", default="", help="Optional comma-separated subset of directories")
    ap.add_argument("--write-report", action="store_true", help="Write SVCOMP_OFFICIAL_REPORT.md & JSON")
    args = ap.parse_args()

    t_start = time.perf_counter()
    cache_dir = Path(args.cache_dir)
    ensure_svcomp_cache(cache_dir)
    audited_dirs = audit_licenses(cache_dir)
    if args.dirs:
        wanted = set(args.dirs.split(","))
        audited_dirs = [d for d in audited_dirs if d in wanted]

    taut_bin = find_taut_bin(args.taut_bin)
    base_env = os.environ.copy()
    base_env["TAUT_NO_CACHE"] = "1"
    base_env["TAUT_NO_DISK_CACHE"] = "1"

    tasks: list[dict[str, Any]] = []
    for d in audited_dirs:
        for yml in sorted((cache_dir / "c" / d).glob("*.yml")):
            parsed = parse_yml(yml)
            if parsed is not None:
                tasks.append(parsed)
    if args.limit > 0:
        tasks = tasks[: args.limit]

    print(
        f"=== Official SV-COMP Permissive Evaluator ===\n"
        f"  Audited dirs: {len(audited_dirs)} (Apache-2.0 / BSD only, 0 GPL)\n"
        f"  Loaded .yml tasks: {len(tasks)} | Workers: {args.jobs} | Binary: {taut_bin}"
    )

    all_results: list[dict[str, Any]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for chunk in pool.map(lambda t: evaluate_task(taut_bin, t, base_env), tasks):
            all_results.extend(chunk)

    dt_s = time.perf_counter() - t_start
    ct = sum(1 for r in all_results if r["verdict"] == "TRUE" and r["expected"])
    cf = sum(1 for r in all_results if r["verdict"] == "FALSE" and not r["expected"])
    wt = sum(1 for r in all_results if r["verdict"] == "TRUE" and not r["expected"])
    wf = sum(1 for r in all_results if r["verdict"] == "FALSE" and r["expected"])
    unk = sum(1 for r in all_results if r["verdict"] == "UNKNOWN")
    score = sum(r["score"] for r in all_results)
    decided = ct + cf + wt + wf
    prec = (100.0 * (ct + cf) / decided) if decided else 100.0

    def agg(key: str) -> dict[str, dict[str, Any]]:
        buckets: dict[str, dict[str, Any]] = {}
        for r in all_results:
            b = buckets.setdefault(
                r[key],
                {"total": 0, "correct_true": 0, "correct_false": 0, "unknown": 0, "wrong_true": 0, "wrong_false": 0, "score": 0},
            )
            b["total"] += 1
            b["score"] += r["score"]
            if r["verdict"] == "UNKNOWN":
                b["unknown"] += 1
            elif r["verdict"] == "TRUE":
                b["correct_true" if r["expected"] else "wrong_true"] += 1
            else:
                b["correct_false" if not r["expected"] else "wrong_false"] += 1
        return buckets

    by_dir = agg("dir")
    by_prop = agg("property")
    summary = {
        "audited_dirs": len(audited_dirs),
        "total_yml_tasks": len(tasks),
        "total_obligations": len(all_results),
        "decided": decided,
        "correct_true": ct,
        "correct_false": cf,
        "unknown": unk,
        "wrong_true": wt,
        "wrong_false": wf,
        "svcomp_score": score,
        "precision_pct": round(prec, 2),
        "elapsed_sec": round(dt_s, 2),
    }

    print(
        f"\nOfficial SV-COMP Summary ({dt_s:.1f}s):\n"
        f"  .yml tasks={len(tasks)} | obligations={len(all_results)} | decided={decided} "
        f"(CT={ct}, CF={cf}, UNK={unk}) | WrongTrue={wt} WrongFalse={wf} | "
        f"SV-COMP Score={score:+d} (Precision={prec:.2f}%)"
    )

    if wt > 0 or wf > 0:
        print("\n[SOUNDNESS/PRECISION ALERTS]:", file=sys.stderr)
        for r in all_results:
            if (r["verdict"] == "TRUE" and not r["expected"]) or (r["verdict"] == "FALSE" and r["expected"]):
                print(
                    f"  WRONG ({r['verdict']} vs expected={r['expected']}): "
                    f"{r['dir']}/{r['name']} [{r['property']}] reason={r['reason']}",
                    file=sys.stderr,
                )

    if args.write_report:
        md = render_report(summary, by_dir, by_prop)
        REPORT_MD.write_text(md, encoding="utf-8")
        REPORT_JSON.write_text(
            json.dumps({"summary": summary, "by_property": by_prop, "by_directory": by_dir}, indent=2) + "\n",
            encoding="utf-8",
        )
        print(f"Wrote {REPORT_MD.relative_to(ROOT)} and {REPORT_JSON.relative_to(ROOT)}")

    return 1 if (wt > 0 or wf > 0) else 0


if __name__ == "__main__":
    sys.exit(main())
