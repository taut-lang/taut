#!/usr/bin/env python3
"""
Independent Zero-Dependency Proof Kernel Auditor (Meta-Verification Pillar 1).

Cross-checks `kernel_proofs.json` certificates emitted by `taut check --emit-proofs <dir>`
using a completely independent Python 3 standard-library implementation with arbitrary-precision
integer arithmetic (`int`), immune to 64/128-bit overflow or Rust implementation bugs.

Strictly Fail-Closed:
  - Rejects unknown bundle format, count mismatch, empty steps, or tampered SHA-256 commitments.
  - Independently verifies ALL 4 solver-free theory kernels:
      1. `farkas_unsat`     (Exact Farkas' Lemma linear arithmetic UNSAT refutation)
      2. `euf_unsat`        (Ground first-order EUF parser + Union-Find Congruence Closure)
      3. `bv_bounds_unsat`  (Exact fixed-width signed/unsigned BV arithmetic & bitwise bounds)
      4. `resolution_unsat` (DRAT/LRAT-style Reverse Unit Propagation SAT UNSAT refutation)
    plus all auxiliary algebraic rules (`interval_contains`, `interval_add`, `congruence_add`,
    `linear_combination`, `bounds_index_safe`, `octagon_triangle`, `induction_termination`,
    `equal_subst`, `smt_cert_integrity`).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

KERNEL_PROOF_FORMAT = "taut-kernel-proof-cert-v1"


def compute_cert_sha256(obligation: str, tier: str, steps: List[Dict[str, Any]]) -> str:
    payload = {
        "obligation": obligation,
        "steps": steps,
        "tier": tier,
    }
    canonical = json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    ).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def parse_int_exact(val: Any, field: str) -> int:
    if isinstance(val, bool):
        raise ValueError(f"expected integer for `{field}`, got bool")
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        return int(val, 10)
    raise ValueError(f"expected integer or decimal string for `{field}`, got {type(val).__name__}")


def parse_opt_int_exact(val: Any, field: str) -> Optional[int]:
    if val is None:
        return None
    return parse_int_exact(val, field)


# =========================================================================
# 1. Independent Farkas' Lemma UNSAT Verifier (Arbitrary-Precision `int`)
# =========================================================================

def verify_farkas_unsat(step: Dict[str, Any]) -> None:
    constraints = step["constraints"]
    multipliers = step["multipliers"]
    if not constraints:
        raise ValueError("farkas_unsat requires at least one constraint")
    if len(constraints) != len(multipliers):
        raise ValueError(
            f"farkas_unsat length mismatch: {len(constraints)} constraints vs {len(multipliers)} multipliers"
        )
    var_sums: Dict[str, int] = {}
    rhs_sum = 0
    any_pos = False
    for idx, (c, lam_raw) in enumerate(zip(constraints, multipliers)):
        lam = parse_int_exact(lam_raw, f"multipliers[{idx}]")
        if lam < 0:
            raise ValueError(f"farkas_unsat negative multiplier {lam} at index {idx}")
        if lam > 0:
            any_pos = True
        rhs = parse_int_exact(c["rhs"], f"constraints[{idx}].rhs")
        rhs_sum += lam * rhs
        for var, coeff_raw in c["terms"]:
            coeff = parse_int_exact(coeff_raw, f"constraints[{idx}].coeff")
            var_sums[var] = var_sums.get(var, 0) + lam * coeff
    if not any_pos:
        raise ValueError("farkas_unsat requires at least one strictly positive multiplier")
    for var, total in sorted(var_sums.items()):
        if total != 0:
            raise ValueError(f"farkas_unsat variable `{var}` did not cancel (residual {total})")
    if rhs_sum >= 0:
        raise ValueError(f"farkas_unsat failed: combined RHS {rhs_sum} is not strictly negative (< 0)")


# =========================================================================
# 2. Independent EUF Congruence Closure Verifier
# =========================================================================

def parse_euf_term(src: str) -> Tuple[str, Tuple[Any, ...]]:
    n = len(src)
    pos = [0]

    def skip_ws() -> None:
        while pos[0] < n and src[pos[0]].isspace():
            pos[0] += 1

    def parse_rec(depth: int) -> Tuple[str, Tuple[Any, ...]]:
        if depth > 64:
            raise ValueError("euf_unsat term nesting depth exceeded")
        skip_ws()
        start = pos[0]
        while pos[0] < n and (src[pos[0]].isalnum() or src[pos[0]] in "_.-"):
            pos[0] += 1
        if pos[0] == start:
            raise ValueError(f"euf_unsat expected symbol at offset {pos[0]} in `{src}`")
        sym = src[start:pos[0]]
        skip_ws()
        args: List[Any] = []
        if pos[0] < n and src[pos[0]] == "(":
            pos[0] += 1
            skip_ws()
            if pos[0] < n and src[pos[0]] == ")":
                pos[0] += 1
            else:
                while True:
                    args.append(parse_rec(depth + 1))
                    skip_ws()
                    if pos[0] < n and src[pos[0]] == ",":
                        pos[0] += 1
                        continue
                    if pos[0] < n and src[pos[0]] == ")":
                        pos[0] += 1
                        break
                    raise ValueError(f"euf_unsat expected `,` or `)` at offset {pos[0]} in `{src}`")
        return (sym, tuple(args))

    term = parse_rec(0)
    skip_ws()
    if pos[0] != n:
        raise ValueError(f"euf_unsat trailing garbage `{src[pos[0]:]}` in `{src}`")
    return term


def verify_euf_unsat(step: Dict[str, Any]) -> None:
    equalities = step["equalities"]
    diseq = step["diseq"]
    if not equalities:
        raise ValueError("euf_unsat requires at least one equality premise")
    term_ids: Dict[Any, int] = {}
    apps: List[Tuple[int, str, List[int]]] = []

    def intern(t: Tuple[str, Tuple[Any, ...]]) -> int:
        if t in term_ids:
            return term_ids[t]
        arg_ids = [intern(a) for a in t[1]]
        tid = len(term_ids)
        term_ids[t] = tid
        if arg_ids:
            apps.append((tid, t[0], arg_ids))
        return tid

    eq_pairs = [(intern(parse_euf_term(l)), intern(parse_euf_term(r))) for l, r in equalities]
    d_lhs = intern(parse_euf_term(diseq[0]))
    d_rhs = intern(parse_euf_term(diseq[1]))

    parent = list(range(len(term_ids)))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a: int, b: int) -> bool:
        ra, rb = find(a), find(b)
        if ra == rb:
            return False
        if ra < rb:
            parent[rb] = ra
        else:
            parent[ra] = rb
        return True

    for a, b in eq_pairs:
        union(a, b)

    while True:
        changed = False
        sig_table: Dict[Tuple[str, Tuple[int, ...]], int] = {}
        for tid, sym, arg_ids in apps:
            sig = (sym, tuple(find(a) for a in arg_ids))
            prev = sig_table.get(sig)
            if prev is not None:
                if union(prev, tid):
                    changed = True
            else:
                sig_table[sig] = tid
        if not changed:
            break

    if find(d_lhs) != find(d_rhs):
        raise ValueError(f"euf_unsat failed: equalities do not entail `{diseq[0]} == {diseq[1]}`")


# =========================================================================
# 3. Independent Fixed-Width BitVector Bounds Verifier
# =========================================================================

def verify_bv_bounds_unsat(step: Dict[str, Any]) -> None:
    bits = parse_int_exact(step["bits"], "bits")
    signed = bool(step["signed"])
    op = step["op"]
    a_lo = parse_int_exact(step["a_lo"], "a_lo")
    a_hi = parse_int_exact(step["a_hi"], "a_hi")
    b_lo = parse_int_exact(step["b_lo"], "b_lo")
    b_hi = parse_int_exact(step["b_hi"], "b_hi")
    out_lo = parse_int_exact(step["out_lo"], "out_lo")
    out_hi = parse_int_exact(step["out_hi"], "out_hi")
    require_no_wrap = bool(step["require_no_wrap"])
    forbid_lo = parse_opt_int_exact(step.get("forbid_lo"), "forbid_lo")
    forbid_hi = parse_opt_int_exact(step.get("forbid_hi"), "forbid_hi")
    a_mask = parse_opt_int_exact(step.get("a_mask"), "a_mask")
    b_mask = parse_opt_int_exact(step.get("b_mask"), "b_mask")

    if bits not in (8, 16, 32, 64):
        raise ValueError(f"bv_bounds_unsat unsupported bit-width {bits}")
    if signed:
        half = 1 << (bits - 1)
        dom_lo, dom_hi = -half, half - 1
    else:
        dom_lo, dom_hi = 0, (1 << bits) - 1

    if a_lo > a_hi or b_lo > b_hi or out_lo > out_hi:
        raise ValueError("bv_bounds_unsat inverted interval")
    if a_lo < dom_lo or a_hi > dom_hi or b_lo < dom_lo or b_hi > dom_hi:
        raise ValueError("bv_bounds_unsat operand interval exceeds domain")
    if out_lo < dom_lo or out_hi > dom_hi:
        raise ValueError("bv_bounds_unsat output interval exceeds domain")
    if a_mask is not None:
        if a_mask < 0 or a_lo < 0 or a_mask > dom_hi or a_hi > a_mask:
            raise ValueError("bv_bounds_unsat invalid a_mask for operand interval/domain")
        if a_lo == a_hi and (a_lo & (~a_mask)) != 0:
            raise ValueError("bv_bounds_unsat a_mask inconsistent with constant a")
    if b_mask is not None:
        if b_mask < 0 or b_lo < 0 or b_mask > dom_hi or b_hi > b_mask:
            raise ValueError("bv_bounds_unsat invalid b_mask for operand interval/domain")
        if b_lo == b_hi and (b_lo & (~b_mask)) != 0:
            raise ValueError("bv_bounds_unsat b_mask inconsistent with constant b")

    if op == "add":
        exact_lo, exact_hi = a_lo + b_lo, a_hi + b_hi
    elif op == "sub":
        exact_lo, exact_hi = a_lo - b_hi, a_hi - b_lo
    elif op == "mul":
        corners = [a_lo * b_lo, a_lo * b_hi, a_hi * b_lo, a_hi * b_hi]
        exact_lo, exact_hi = min(corners), max(corners)
    elif op == "bit_and":
        if a_lo < 0 or b_lo < 0:
            raise ValueError("bv_bounds_unsat bit_and requires non-negative operands")
        if a_lo == a_hi and b_lo == b_hi:
            v = a_lo & b_lo
            exact_lo, exact_hi = v, v
        else:
            hi = min(a_hi, b_hi)
            if a_mask is not None and b_mask is not None:
                hi = min(hi, a_mask & b_mask)
            exact_lo, exact_hi = 0, hi
    elif op == "bit_or":
        if a_lo < 0 or b_lo < 0:
            raise ValueError("bv_bounds_unsat bit_or requires non-negative operands")
        if a_lo == a_hi and b_lo == b_hi:
            v = a_lo | b_lo
            exact_lo, exact_hi = v, v
        else:
            hi_bits = a_hi | b_hi
            upper_mask = 0 if hi_bits == 0 else (1 << hi_bits.bit_length()) - 1
            hi = min(upper_mask, dom_hi)
            if a_mask is not None and b_mask is not None:
                hi = min(hi, a_mask | b_mask, dom_hi)
            exact_lo, exact_hi = max(a_lo, b_lo), hi
    elif op == "shl":
        if a_lo < 0 or b_lo < 0 or b_hi >= bits:
            raise ValueError("bv_bounds_unsat shl requires non-negative LHS and valid shift")
        exact_lo, exact_hi = a_lo << b_lo, a_hi << b_hi
    elif op == "shr":
        if a_lo < 0 or b_lo < 0 or b_hi >= bits:
            raise ValueError("bv_bounds_unsat shr requires non-negative LHS and valid shift")
        exact_lo, exact_hi = a_lo >> b_hi, a_hi >> b_lo
    elif op == "sext":
        if (not signed) or b_lo != b_hi or b_lo < 1 or b_lo >= bits:
            raise ValueError("bv_bounds_unsat sext requires signed domain and exact width w in [1, bits)")
        half = 1 << (b_lo - 1)
        sext_lo, sext_hi = -half, half - 1
        if a_lo >= sext_lo and a_hi <= sext_hi:
            exact_lo, exact_hi = a_lo, a_hi
        else:
            exact_lo, exact_hi = sext_lo, sext_hi
    else:
        raise ValueError(f"bv_bounds_unsat unsupported op `{op}`")

    if exact_lo >= dom_lo and exact_hi <= dom_hi:
        wrapped_lo, wrapped_hi = exact_lo, exact_hi
    elif require_no_wrap:
        raise ValueError(
            f"bv_bounds_unsat wraparound detected: [{exact_lo}, {exact_hi}] escapes [{dom_lo}, {dom_hi}]"
        )
    elif (not signed) and op in ("add", "sub"):
        modulus = 1 << bits
        if exact_hi - exact_lo >= modulus:
            raise ValueError("bv_bounds_unsat modular interval spans full bit-width")
        w_lo = exact_lo % modulus
        w_hi = exact_hi % modulus
        if w_lo > w_hi:
            raise ValueError("bv_bounds_unsat wrapped interval splits across modulus boundary")
        wrapped_lo, wrapped_hi = w_lo, w_hi
    else:
        raise ValueError("bv_bounds_unsat exceeds domain without single-interval wrap proof")

    if out_lo > wrapped_lo or out_hi < wrapped_hi:
        raise ValueError(
            f"bv_bounds_unsat unsound output [{out_lo}, {out_hi}] does not contain [{wrapped_lo}, {wrapped_hi}]"
        )
    if (forbid_lo is None) != (forbid_hi is None):
        raise ValueError("bv_bounds_unsat must specify both forbid_lo and forbid_hi or neither")
    if forbid_lo is not None and forbid_hi is not None:
        if forbid_lo > forbid_hi:
            raise ValueError("bv_bounds_unsat inverted forbidden region")
        if not (out_hi < forbid_lo or out_lo > forbid_hi):
            raise ValueError("bv_bounds_unsat output overlaps forbidden region")


# =========================================================================
# 4. Independent Propositional Resolution / RUP UNSAT Verifier
# =========================================================================

def verify_resolution_unsat(step: Dict[str, Any]) -> None:
    clauses = step["clauses"]
    rup_lemmas = step["rup_lemmas"]
    if not clauses:
        raise ValueError("resolution_unsat requires at least one clause")
    if not rup_lemmas:
        raise ValueError("resolution_unsat requires at least one RUP lemma ending in []")
    for c in clauses:
        for lit in c:
            if not isinstance(lit, int) or lit == 0:
                raise ValueError(f"resolution_unsat invalid clause literal {lit}")
    for l in rup_lemmas:
        for lit in l:
            if not isinstance(lit, int) or lit == 0:
                raise ValueError(f"resolution_unsat invalid lemma literal {lit}")

    db: List[List[int]] = [list(c) for c in clauses]
    derived_empty = False

    for step_idx, lemma in enumerate(rup_lemmas):
        assignment: Dict[int, bool] = {}
        conflict = False
        for lit in lemma:
            var = abs(lit)
            want_val = lit < 0
            if var in assignment:
                if assignment[var] != want_val:
                    conflict = True
                    break
            else:
                assignment[var] = want_val

        while not conflict:
            propagated = False
            for clause in db:
                satisfied = False
                unassigned_lit: Optional[int] = None
                unassigned_cnt = 0
                for lit in clause:
                    var = abs(lit)
                    if var in assignment:
                        val = assignment[var]
                        if (lit > 0 and val) or (lit < 0 and not val):
                            satisfied = True
                            break
                    else:
                        unassigned_lit = lit
                        unassigned_cnt += 1
                        if unassigned_cnt > 1:
                            break
                if satisfied:
                    continue
                if unassigned_cnt == 0:
                    conflict = True
                    break
                if unassigned_cnt == 1 and unassigned_lit is not None:
                    assignment[abs(unassigned_lit)] = unassigned_lit > 0
                    propagated = True
            if not propagated:
                break

        if not conflict:
            raise ValueError(f"resolution_unsat RUP lemma #{step_idx} `{lemma}` failed unit propagation")
        db.append(list(lemma))
        if len(lemma) == 0:
            derived_empty = True
            break

    if not derived_empty:
        raise ValueError("resolution_unsat did not derive empty clause []")


# =========================================================================
# 5. Auxiliary Algebraic Rules & Bundle Driver
# =========================================================================

def verify_rule(step: Dict[str, Any], cert_dir: Path) -> str:
    rule = step.get("rule")
    if not isinstance(rule, str):
        raise ValueError("missing `rule` tag in kernel step")
    if rule == "farkas_unsat":
        verify_farkas_unsat(step)
    elif rule == "euf_unsat":
        verify_euf_unsat(step)
    elif rule == "bv_bounds_unsat":
        verify_bv_bounds_unsat(step)
    elif rule == "resolution_unsat":
        verify_resolution_unsat(step)
    elif rule == "interval_contains":
        lo, hi = parse_int_exact(step["lo"], "lo"), parse_int_exact(step["hi"], "hi")
        if lo > hi:
            raise ValueError("inverted interval")
        rlo = parse_opt_int_exact(step.get("req_lo"), "req_lo")
        rhi = parse_opt_int_exact(step.get("req_hi"), "req_hi")
        if rlo is not None and lo < rlo:
            raise ValueError("interval violates req_lo")
        if rhi is not None and hi > rhi:
            raise ValueError("interval violates req_hi")
    elif rule == "interval_add":
        a_lo, a_hi = parse_int_exact(step["a_lo"], "a_lo"), parse_int_exact(step["a_hi"], "a_hi")
        b_lo, b_hi = parse_int_exact(step["b_lo"], "b_lo"), parse_int_exact(step["b_hi"], "b_hi")
        s_lo, s_hi = parse_int_exact(step["sum_lo"], "sum_lo"), parse_int_exact(step["sum_hi"], "sum_hi")
        if a_lo > a_hi or b_lo > b_hi or s_lo > s_hi or s_lo > a_lo + b_lo or s_hi < a_hi + b_hi:
            raise ValueError("interval_add unsound")
    elif rule == "congruence_add":
        m = parse_int_exact(step["modulus"], "modulus")
        if m <= 0:
            raise ValueError("non-positive modulus")
        r1 = parse_int_exact(step["r1"], "r1")
        r2 = parse_int_exact(step["r2"], "r2")
        ro = parse_int_exact(step["r_out"], "r_out")
        d_lo = parse_opt_int_exact(step.get("dividend_lo"), "dividend_lo")
        d_hi = parse_opt_int_exact(step.get("dividend_hi"), "dividend_hi")
        if ro <= -m or ro >= m:
            raise ValueError(f"congruence_add remainder {ro} out of canonical truncating range (-{m}, {m})")
        if d_lo is not None and d_hi is not None and d_lo > d_hi:
            raise ValueError(f"congruence_add inverted dividend bounds [{d_lo}, {d_hi}]")
        if ro > 0 and (d_lo is None or d_lo < 0):
            raise ValueError(f"congruence_add positive remainder {ro} requires non-negative dividend_lo >= 0")
        if ro < 0 and (d_hi is None or d_hi > 0):
            raise ValueError(f"congruence_add negative remainder {ro} requires non-positive dividend_hi <= 0")
        if d_lo is not None and d_hi is not None and d_lo == d_hi:
            v = d_lo
            trunc_v = abs(v) % m
            if v < 0 and trunc_v != 0:
                trunc_v = -trunc_v
            if trunc_v != ro:
                raise ValueError(f"congruence_add exact dividend mismatch: {v} % {m} = {trunc_v} != {ro}")
            if (r1 + r2) % m != ro % m:
                raise ValueError(f"congruence_add modular sum mismatch: ({r1} + {r2}) != {ro} (mod {m})")
        elif m == 1 and ro == 0:
            pass
        else:
            if r1 % m == 0 or r2 % m == 0:
                raise ValueError(
                    f"congruence_add rejected circular identity witness ({r1} + {r2} == {ro} mod {m}) without exact dividend bounds (D-11)"
                )
            if (r1 + r2) % m != ro % m:
                raise ValueError(f"congruence_add modular sum mismatch: ({r1} + {r2}) != {ro} (mod {m})")
    elif rule == "linear_combination":
        coeffs = [parse_int_exact(x, "coeff") for x in step["coeffs"]]
        vals = [parse_int_exact(x, "val") for x in step["lhs_vals"]]
        rhs = parse_int_exact(step["rhs_bound"], "rhs_bound")
        if len(coeffs) != len(vals) or not coeffs:
            raise ValueError("linear_combination arity error")
        total = sum(c * v for c, v in zip(coeffs, vals))
        cmp_op = step["cmp"]
        ok = {
            "le": total <= rhs,
            "lt": total < rhs,
            "eq": total == rhs,
            "ge": total >= rhs,
            "gt": total > rhs,
        }.get(cmp_op)
        if not ok:
            raise ValueError(f"linear_combination failed: {total} {cmp_op} {rhs}")
    elif rule == "bounds_index_safe":
        lo = parse_int_exact(step["idx_lo"], "idx_lo")
        hi = parse_int_exact(step["idx_hi"], "idx_hi")
        n = parse_int_exact(step["len_lo"], "len_lo")
        if not (0 <= lo <= hi < n):
            raise ValueError("bounds_index_safe violated")
    elif rule == "octagon_triangle":
        xy = parse_int_exact(step["xy_hi"], "xy_hi")
        yz = parse_int_exact(step["yz_hi"], "yz_hi")
        xz = parse_int_exact(step["xz_hi"], "xz_hi")
        if xy + yz > xz:
            raise ValueError("octagon_triangle violated")
    elif rule == "induction_termination":
        if not step.get("base_ok"):
            raise ValueError("induction_termination base_ok is false")
        mi = parse_int_exact(step["measure_init"], "measure_init")
        ma = parse_int_exact(step["measure_after"], "measure_after")
        if not (0 <= ma < mi):
            raise ValueError("induction_termination measure did not strictly decrease")
    elif rule == "equal_subst":
        if step["template"].replace(step["lhs"], step["rhs"]) != step["substituted"]:
            raise ValueError("equal_subst mismatch")
    elif rule == "alethe_unsat":
        verify_alethe_unsat(step)
    elif rule == "smt_cert_integrity":
        smt_file = step["smt_file"]
        expected = step["sha256"]
        if Path(smt_file).name != smt_file:
            raise ValueError(f"invalid smt_file path `{smt_file}`")
        data = (cert_dir / smt_file).read_bytes()
        actual = hashlib.sha256(data).hexdigest()
        if actual != expected:
            raise ValueError(f"smt_cert_integrity SHA-256 mismatch for `{smt_file}`")
        if b"(check-sat" not in data:
            raise ValueError(f"smt_cert_integrity missing (check-sat) in `{smt_file}`")
    else:
        raise ValueError(f"unknown kernel rule `{rule}` (Fail-Closed)")
    return rule


def verify_alethe_unsat(step: Dict[str, Any]) -> None:
    """Independent zero-solver Alethe UNSAT verifier using exact Python `Fraction` arithmetic."""
    premises_raw = step["premises"]
    script = step["script"]
    if not isinstance(premises_raw, list) or not isinstance(script, str):
        raise ValueError("alethe_unsat requires list `premises` and string `script`")

    def parse_sexps(src: str) -> List[Any]:
        n = len(src)
        pos = [0]

        def skip_ws() -> None:
            while pos[0] < n:
                ch = src[pos[0]]
                if ch.isspace():
                    pos[0] += 1
                elif ch == ";":
                    while pos[0] < n and src[pos[0]] != "\n":
                        pos[0] += 1
                else:
                    break

        def parse_one(depth: int) -> Any:
            if depth > 128:
                raise ValueError("alethe_unsat S-expression depth exceeded")
            skip_ws()
            if pos[0] >= n:
                raise ValueError("alethe_unsat unexpected EOF")
            ch = src[pos[0]]
            if ch == "(":
                pos[0] += 1
                items = []
                while True:
                    skip_ws()
                    if pos[0] >= n:
                        raise ValueError("alethe_unsat unclosed `(`")
                    if src[pos[0]] == ")":
                        pos[0] += 1
                        return tuple(items)
                    items.append(parse_one(depth + 1))
            if ch == ")":
                raise ValueError(f"alethe_unsat unexpected `)` at {pos[0]}")
            if ch == "|":
                pos[0] += 1
                start = pos[0]
                while pos[0] < n and src[pos[0]] != "|":
                    pos[0] += 1
                if pos[0] >= n:
                    raise ValueError("alethe_unsat unclosed `|...|`")
                sym = src[start:pos[0]]
                pos[0] += 1
                return sym
            start = pos[0]
            while pos[0] < n and not src[pos[0]].isspace() and src[pos[0]] not in "();":
                pos[0] += 1
            return src[start:pos[0]]

        out = []
        while True:
            skip_ws()
            if pos[0] >= n:
                break
            out.append(parse_one(0))
        return out

    def parse_single(s: str) -> Any:
        xs = parse_sexps(s)
        if len(xs) != 1:
            raise ValueError(f"alethe_unsat premise `{s}` must be a single S-expression")
        return xs[0]

    def is_not_of(a: Any, b: Any) -> bool:
        return isinstance(a, tuple) and len(a) == 2 and a[0] == "not" and a[1] == b

    def is_comp(a: Any, b: Any) -> bool:
        return is_not_of(a, b) or is_not_of(b, a)

    def as_eq(e: Any) -> Optional[Tuple[Any, Any]]:
        if isinstance(e, tuple) and len(e) == 3 and e[0] == "=":
            return (e[1], e[2])
        return None

    def parse_frac(e: Any) -> Fraction:
        if isinstance(e, str):
            return Fraction(e)
        if isinstance(e, tuple) and len(e) == 2 and e[0] == "-":
            return -parse_frac(e[1])
        if isinstance(e, tuple) and len(e) == 3 and e[0] == "/":
            return parse_frac(e[1]) / parse_frac(e[2])
        raise ValueError(f"alethe_unsat expected rational, got {e!r}")

    def parse_lin(e: Any) -> Tuple[Dict[Any, Fraction], Fraction]:
        try:
            return ({}, parse_frac(e))
        except Exception:
            pass
        if isinstance(e, str):
            return ({e: Fraction(1)}, Fraction(0))
        if isinstance(e, tuple) and e:
            op = e[0]
            if op == "+":
                cs: Dict[Any, Fraction] = {}
                k = Fraction(0)
                for a in e[1:]:
                    ac, ak = parse_lin(a)
                    k += ak
                    for v, c in ac.items():
                        nv = cs.get(v, Fraction(0)) + c
                        if nv == 0:
                            cs.pop(v, None)
                        else:
                            cs[v] = nv
                return (cs, k)
            if op == "-":
                if len(e) == 2:
                    ac, ak = parse_lin(e[1])
                    return ({v: -c for v, c in ac.items()}, -ak)
                cs, k = parse_lin(e[1])
                cs = dict(cs)
                for a in e[2:]:
                    ac, ak = parse_lin(a)
                    k -= ak
                    for v, c in ac.items():
                        nv = cs.get(v, Fraction(0)) - c
                        if nv == 0:
                            cs.pop(v, None)
                        else:
                            cs[v] = nv
                return (cs, k)
            if op == "*" and len(e) == 3:
                try:
                    s = parse_frac(e[1])
                    ac, ak = parse_lin(e[2])
                    return ({v: c * s for v, c in ac.items() if c * s != 0}, ak * s)
                except Exception:
                    s = parse_frac(e[2])
                    ac, ak = parse_lin(e[1])
                    return ({v: c * s for v, c in ac.items() if c * s != 0}, ak * s)
            return ({e: Fraction(1)}, Fraction(0))
        raise ValueError(f"alethe_unsat non-linear term {e!r}")

    def neg_la_lit(lit: Any) -> Tuple[Dict[Any, Fraction], Fraction, bool, bool]:
        negated = isinstance(lit, tuple) and len(lit) == 2 and lit[0] == "not"
        atom = lit[1] if negated else lit
        if not (isinstance(atom, tuple) and len(atom) == 3 and isinstance(atom[0], str)):
            raise ValueError(f"alethe_unsat la_generic non-relation {lit!r}")
        rel, l_e, r_e = atom
        lc, lk = parse_lin(l_e)
        rc, rk = parse_lin(r_e)

        def sub_lin(c1, k1, c2, k2):
            out = dict(c1)
            for v, c in c2.items():
                nv = out.get(v, Fraction(0)) - c
                if nv == 0:
                    out.pop(v, None)
                else:
                    out[v] = nv
            return (out, k1 - k2)

        l_m_r = sub_lin(lc, lk, rc, rk)
        r_m_l = sub_lin(rc, rk, lc, lk)
        table = {
            (True, "<="): (*l_m_r, False, False),
            (True, "<"): (*l_m_r, True, False),
            (True, ">="): (*r_m_l, False, False),
            (True, ">"): (*r_m_l, True, False),
            (True, "="): (*l_m_r, False, True),
            (False, "<="): (*r_m_l, True, False),
            (False, "<"): (*r_m_l, False, False),
            (False, ">="): (*l_m_r, True, False),
            (False, ">"): (*l_m_r, False, False),
        }
        if (negated, rel) not in table:
            raise ValueError(f"alethe_unsat unsupported la_generic relation {rel!r}")
        return table[(negated, rel)]

    allowed = {parse_single(p) for p in premises_raw}
    cmds = parse_sexps(script)
    if not cmds:
        raise ValueError("alethe_unsat empty script")

    named_terms: Dict[str, Any] = {}

    def expand_named(e: Any, depth: int = 0) -> Any:
        if depth > 128:
            raise ValueError("alethe_unsat named-term nesting depth exceeded")
        if isinstance(e, str):
            return named_terms.get(e, e)
        if isinstance(e, tuple):
            if len(e) == 4 and e[0] == "!" and e[2] == ":named" and isinstance(e[3], str):
                inner = expand_named(e[1], depth + 1)
                alias = e[3]
                if alias in named_terms and named_terms[alias] != inner:
                    raise ValueError(f"alethe_unsat conflicting :named redefinition `{alias}`")
                named_terms[alias] = inner
                return inner
            return tuple(expand_named(x, depth + 1) for x in e)
        return e

    derived: Dict[str, Tuple[Any, ...]] = {}
    last_clause: Optional[Tuple[Any, ...]] = None
    steps_n = 0

    for raw_cmd in cmds:
        cmd = expand_named(raw_cmd)
        if not isinstance(cmd, tuple) or not cmd or not isinstance(cmd[0], str):
            raise ValueError(f"alethe_unsat malformed command {cmd!r}")
        head = cmd[0]
        if head == "assume":
            if len(cmd) != 3 or not isinstance(cmd[1], str):
                raise ValueError("alethe_unsat malformed assume")
            sid, form = cmd[1], cmd[2]
            if form not in allowed:
                raise ValueError(f"alethe_unsat undeclared assumption `{sid}`")
            if sid in derived:
                raise ValueError(f"alethe_unsat duplicate id `{sid}`")
            derived[sid] = (form,)
        elif head == "step":
            if len(cmd) < 5 or not isinstance(cmd[1], str):
                raise ValueError("alethe_unsat malformed step")
            sid = cmd[1]
            cl = cmd[2]
            if not (isinstance(cl, tuple) and cl and cl[0] == "cl"):
                raise ValueError(f"alethe_unsat step `{sid}` missing (cl ...)")
            concl = cl[1:]
            rule_name = None
            prem_ids: List[str] = []
            rule_args: Tuple[Any, ...] = ()
            i = 3
            while i < len(cmd):
                kw = cmd[i]
                if i + 1 >= len(cmd):
                    raise ValueError(f"alethe_unsat step `{sid}` dangling keyword {kw!r}")
                val = cmd[i + 1]
                if kw == ":rule":
                    rule_name = val
                elif kw == ":premises":
                    prem_ids = list(val)
                elif kw == ":args":
                    rule_args = tuple(val)
                else:
                    raise ValueError(f"alethe_unsat step `{sid}` unsupported attr {kw!r}")
                i += 2
            if not isinstance(rule_name, str):
                raise ValueError(f"alethe_unsat step `{sid}` missing :rule")
            p_clauses = [derived[pid] for pid in prem_ids]
            if rule_name == "true":
                if concl != ("true",):
                    raise ValueError(f"step `{sid}` invalid true")
            elif rule_name == "false":
                if concl != (("not", "false"),):
                    raise ValueError(f"step `{sid}` invalid false")
            elif rule_name in ("refl", "eq_reflexive"):
                eq = as_eq(concl[0]) if len(concl) == 1 else None
                if not eq or eq[0] != eq[1]:
                    raise ValueError(f"step `{sid}` invalid refl")
            elif rule_name == "symm":
                peq = as_eq(p_clauses[0][0]) if len(p_clauses) == 1 and len(p_clauses[0]) == 1 else None
                ceq = as_eq(concl[0]) if len(concl) == 1 else None
                if not peq or not ceq or ceq != (peq[1], peq[0]):
                    raise ValueError(f"step `{sid}` invalid symm")
            elif rule_name in ("trans", "eq_transitive"):
                ceq = as_eq(concl[0]) if len(concl) == 1 else None
                if not ceq or len(p_clauses) < 2:
                    raise ValueError(f"step `{sid}` invalid trans")
                first_l = None
                cur_r = None
                for pc in p_clauses:
                    peq = as_eq(pc[0]) if len(pc) == 1 else None
                    if not peq:
                        raise ValueError(f"step `{sid}` trans non-eq premise")
                    if cur_r is None:
                        first_l = peq[0]
                    elif peq[0] != cur_r:
                        raise ValueError(f"step `{sid}` trans broken chain")
                    cur_r = peq[1]
                if (first_l, cur_r) != ceq:
                    raise ValueError(f"step `{sid}` trans endpoint mismatch")
            elif rule_name in ("cong", "eq_congruent"):
                ceq = as_eq(concl[0]) if len(concl) == 1 else None
                if not ceq or not (isinstance(ceq[0], tuple) and isinstance(ceq[1], tuple)):
                    raise ValueError(f"step `{sid}` invalid cong")
                if len(ceq[0]) != len(ceq[1]) or not ceq[0] or ceq[0][0] != ceq[1][0]:
                    raise ValueError(f"step `{sid}` cong head/arity mismatch")
                peqs = {as_eq(pc[0]) for pc in p_clauses if len(pc) == 1 and as_eq(pc[0])}
                for la, ra in zip(ceq[0][1:], ceq[1][1:]):
                    if la != ra and (la, ra) not in peqs:
                        raise ValueError(f"step `{sid}` cong missing premise")
            elif rule_name == "and_elim":
                p = p_clauses[0][0]
                if not (isinstance(p, tuple) and p and p[0] == "and" and len(concl) == 1):
                    raise ValueError(f"step `{sid}` invalid and_elim")
                if rule_args:
                    k = int(rule_args[0])
                    if p[1 + k] != concl[0]:
                        raise ValueError(f"step `{sid}` and_elim idx mismatch")
                elif concl[0] not in p[1:]:
                    raise ValueError(f"step `{sid}` and_elim member mismatch")
            elif rule_name == "not_or":
                p = p_clauses[0][0]
                if not (isinstance(p, tuple) and len(p) == 2 and p[0] == "not" and isinstance(p[1], tuple) and p[1] and p[1][0] == "or" and len(concl) == 1):
                    raise ValueError(f"step `{sid}` invalid not_or")
                disj = p[1][1:]
                if rule_args:
                    if not is_not_of(concl[0], disj[int(rule_args[0])]):
                        raise ValueError(f"step `{sid}` not_or idx mismatch")
                elif not any(is_not_of(concl[0], d) for d in disj):
                    raise ValueError(f"step `{sid}` not_or mismatch")
            elif rule_name == "or":
                p = p_clauses[0][0]
                if not (isinstance(p, tuple) and p and p[0] == "or" and p[1:] == concl):
                    raise ValueError(f"step `{sid}` invalid or")
            elif rule_name == "not_not":
                if len(concl) != 1 or p_clauses[0][0] != ("not", ("not", concl[0])):
                    raise ValueError(f"step `{sid}` invalid not_not")
            elif rule_name == "contraction":
                if len(p_clauses) != 1 or set(p_clauses[0]) != set(concl):
                    raise ValueError(f"step `{sid}` invalid contraction")
            elif rule_name == "reordering":
                if len(p_clauses) != 1 or sorted(p_clauses[0], key=repr) != sorted(concl, key=repr):
                    raise ValueError(f"step `{sid}` invalid reordering")
            elif rule_name in ("resolution", "th_resolution"):
                if len(p_clauses) < 2:
                    raise ValueError(f"step `{sid}` resolution needs >=2 premises")
                cur = list(p_clauses[0])
                for si in range(1, len(p_clauses)):
                    nxt = list(p_clauses[si])
                    cands = []
                    for l1 in cur:
                        for l2 in nxt:
                            if is_comp(l1, l2):
                                merged = [x for x in cur if x != l1] + [x for x in nxt if x != l2]
                                cands.append(merged)
                    if not cands:
                        raise ValueError(f"step `{sid}` resolution has no pivot")
                    if si + 1 == len(p_clauses):
                        matched = [c for c in cands if set(c) == set(concl)]
                        if not matched:
                            raise ValueError(f"step `{sid}` resolution conclusion mismatch")
                        cur = matched[0]
                    else:
                        cur = cands[0]
                if set(cur) != set(concl):
                    raise ValueError(f"step `{sid}` resolution mismatch")
            elif rule_name == "la_generic":
                if not concl or len(concl) != len(rule_args):
                    raise ValueError(f"step `{sid}` la_generic arity mismatch")
                comb: Dict[Any, Fraction] = {}
                comb_k = Fraction(0)
                any_strict = False
                any_nz = False
                for lit, arg in zip(concl, rule_args):
                    lam = parse_frac(arg)
                    lc, lk, is_strict, is_eq = neg_la_lit(lit)
                    if not is_eq and lam < 0:
                        raise ValueError(f"step `{sid}` la_generic negative multiplier")
                    if lam != 0:
                        any_nz = True
                        if is_strict:
                            any_strict = True
                        comb_k += lam * lk
                        for v, c in lc.items():
                            nv = comb.get(v, Fraction(0)) + lam * c
                            if nv == 0:
                                comb.pop(v, None)
                            else:
                                comb[v] = nv
                if not any_nz or comb:
                    raise ValueError(f"step `{sid}` la_generic variables did not cancel")
                if not ((comb_k >= 0) if any_strict else (comb_k > 0)):
                    raise ValueError(f"step `{sid}` la_generic no contradiction")
            elif rule_name == "la_disequality":
                if len(concl) != 3:
                    raise ValueError(f"step `{sid}` la_disequality expects 3 lits")
                eq = as_eq(concl[0])
                if not eq:
                    raise ValueError(f"step `{sid}` la_disequality lit 0 must be eq")
                a, b = eq
                le_ab, le_ba = ("<=", a, b), ("<=", b, a)
                if not ((is_not_of(concl[1], le_ab) and is_not_of(concl[2], le_ba)) or (is_not_of(concl[1], le_ba) and is_not_of(concl[2], le_ab))):
                    raise ValueError(f"step `{sid}` la_disequality mismatch")
            elif rule_name == "la_totality":
                if len(concl) != 2:
                    raise ValueError(f"step `{sid}` la_totality expects 2 lits")
                if not (isinstance(concl[0], tuple) and len(concl[0]) == 3 and concl[0][0] == "<=" and isinstance(concl[1], tuple) and len(concl[1]) == 3 and concl[1][0] == "<=" and concl[0][1] == concl[1][2] and concl[0][2] == concl[1][1]):
                    raise ValueError(f"step `{sid}` la_totality mismatch")
            elif rule_name == "la_rw_eq":
                eq = as_eq(concl[0]) if len(concl) == 1 else None
                lhs_eq = as_eq(eq[0]) if eq else None
                if not eq or not lhs_eq or eq[1] != ("and", ("<=", lhs_eq[0], lhs_eq[1]), ("<=", lhs_eq[1], lhs_eq[0])):
                    raise ValueError(f"step `{sid}` la_rw_eq mismatch")
            elif rule_name == "distinct_elim":
                eq = as_eq(concl[0]) if len(concl) == 1 else None
                if not eq or not (isinstance(eq[0], tuple) and len(eq[0]) >= 3 and eq[0][0] == "distinct"):
                    raise ValueError(f"step `{sid}` distinct_elim shape mismatch")
                elems = eq[0][1:]
                if len(elems) == 2:
                    exp = ("not", ("=", elems[0], elems[1]))
                else:
                    exp = ("and",) + tuple(("not", ("=", elems[i], elems[j])) for i in range(len(elems)) for j in range(i + 1, len(elems)))
                if eq[1] != exp:
                    raise ValueError(f"step `{sid}` distinct_elim rhs mismatch")
            elif rule_name in ("eq_simplify", "arith_simplify"):
                eq = as_eq(concl[0]) if len(concl) == 1 else None
                if not eq:
                    raise ValueError(f"step `{sid}` {rule_name} expects unit eq")
                if eq[0] != eq[1]:
                    lc, lk = parse_lin(eq[0])
                    rc, rk = parse_lin(eq[1])
                    if lc != rc or lk != rk:
                        raise ValueError(f"step `{sid}` {rule_name} linear equivalence failed")
            elif rule_name == "and_pos":
                if len(concl) != 2 or not (isinstance(concl[0], tuple) and len(concl[0]) == 2 and concl[0][0] == "not" and isinstance(concl[0][1], tuple) and concl[0][1] and concl[0][1][0] == "and"):
                    raise ValueError(f"step `{sid}` invalid and_pos")
                conj = concl[0][1][1:]
                if rule_args:
                    if conj[int(rule_args[0])] != concl[1]:
                        raise ValueError(f"step `{sid}` and_pos idx mismatch")
                elif concl[1] not in conj:
                    raise ValueError(f"step `{sid}` and_pos member mismatch")
            elif rule_name == "and_neg":
                if len(concl) < 2 or not (isinstance(concl[0], tuple) and concl[0] and concl[0][0] == "and" and len(concl[0]) == len(concl)):
                    raise ValueError(f"step `{sid}` invalid and_neg")
                if not all(is_not_of(c, a) for a, c in zip(concl[0][1:], concl[1:])):
                    raise ValueError(f"step `{sid}` and_neg mismatch")
            elif rule_name == "or_pos":
                if len(concl) < 2 or not (isinstance(concl[0], tuple) and len(concl[0]) == 2 and concl[0][0] == "not" and isinstance(concl[0][1], tuple) and concl[0][1] and concl[0][1][0] == "or" and concl[0][1][1:] == concl[1:]):
                    raise ValueError(f"step `{sid}` invalid or_pos")
            elif rule_name == "or_neg":
                if len(concl) != 2 or not (isinstance(concl[0], tuple) and concl[0] and concl[0][0] == "or"):
                    raise ValueError(f"step `{sid}` invalid or_neg")
                disj = concl[0][1:]
                if rule_args:
                    if not is_not_of(concl[1], disj[int(rule_args[0])]):
                        raise ValueError(f"step `{sid}` or_neg idx mismatch")
                elif not any(is_not_of(concl[1], d) for d in disj):
                    raise ValueError(f"step `{sid}` or_neg mismatch")
            elif rule_name == "not_and":
                p = p_clauses[0][0]
                if not (isinstance(p, tuple) and len(p) == 2 and p[0] == "not" and isinstance(p[1], tuple) and p[1] and p[1][0] == "and" and len(p[1]) - 1 == len(concl) and all(is_not_of(c, a) for a, c in zip(p[1][1:], concl))):
                    raise ValueError(f"step `{sid}` invalid not_and")
            elif rule_name == "and":
                if not p_clauses or len(concl) != 1 or not (isinstance(concl[0], tuple) and concl[0] and concl[0][0] == "and" and len(concl[0]) - 1 == len(p_clauses) and all(len(pc) == 1 and pc[0] == a for pc, a in zip(p_clauses, concl[0][1:]))):
                    raise ValueError(f"step `{sid}` invalid and")
            elif rule_name == "implies":
                p = p_clauses[0][0]
                if not (isinstance(p, tuple) and len(p) == 3 and p[0] == "=>" and len(concl) == 2 and is_not_of(concl[0], p[1]) and concl[1] == p[2]):
                    raise ValueError(f"step `{sid}` invalid implies")
            elif rule_name in ("not_implies1", "not_implies2"):
                p = p_clauses[0][0]
                if not (isinstance(p, tuple) and len(p) == 2 and p[0] == "not" and isinstance(p[1], tuple) and len(p[1]) == 3 and p[1][0] == "=>" and len(concl) == 1):
                    raise ValueError(f"step `{sid}` invalid {rule_name}")
                if rule_name == "not_implies1" and concl[0] != p[1][1]:
                    raise ValueError(f"step `{sid}` not_implies1 mismatch")
                if rule_name == "not_implies2" and not is_not_of(concl[0], p[1][2]):
                    raise ValueError(f"step `{sid}` not_implies2 mismatch")
            elif rule_name in ("equiv1", "equiv2"):
                peq = as_eq(p_clauses[0][0]) if len(p_clauses) == 1 and len(p_clauses[0]) == 1 else None
                if not peq or len(concl) != 2:
                    raise ValueError(f"step `{sid}` invalid {rule_name}")
                if rule_name == "equiv1" and not (is_not_of(concl[0], peq[0]) and concl[1] == peq[1]):
                    raise ValueError(f"step `{sid}` equiv1 mismatch")
                if rule_name == "equiv2" and not (concl[0] == peq[0] and is_not_of(concl[1], peq[1])):
                    raise ValueError(f"step `{sid}` equiv2 mismatch")
            elif rule_name in ("not_equiv1", "not_equiv2"):
                p = p_clauses[0][0] if len(p_clauses) == 1 and len(p_clauses[0]) == 1 else None
                peq = as_eq(p[1]) if (isinstance(p, tuple) and len(p) == 2 and p[0] == "not") else None
                if not peq or len(concl) != 2:
                    raise ValueError(f"step `{sid}` invalid {rule_name}")
                if rule_name == "not_equiv1" and not (concl[0] == peq[0] and concl[1] == peq[1]):
                    raise ValueError(f"step `{sid}` not_equiv1 mismatch")
                if rule_name == "not_equiv2" and not (is_not_of(concl[0], peq[0]) and is_not_of(concl[1], peq[1])):
                    raise ValueError(f"step `{sid}` not_equiv2 mismatch")
            elif rule_name in ("ite1", "ite2"):
                p = p_clauses[0][0] if len(p_clauses) == 1 and len(p_clauses[0]) == 1 else None
                if not (isinstance(p, tuple) and len(p) == 4 and p[0] == "ite" and len(concl) == 2):
                    raise ValueError(f"step `{sid}` invalid {rule_name}")
                c, t, e = p[1], p[2], p[3]
                if rule_name == "ite1" and not (concl[0] == c and concl[1] == e):
                    raise ValueError(f"step `{sid}` ite1 mismatch")
                if rule_name == "ite2" and not (is_not_of(concl[0], c) and concl[1] == t):
                    raise ValueError(f"step `{sid}` ite2 mismatch")
            elif rule_name in ("not_ite1", "not_ite2"):
                p = p_clauses[0][0] if len(p_clauses) == 1 and len(p_clauses[0]) == 1 else None
                it = p[1] if (isinstance(p, tuple) and len(p) == 2 and p[0] == "not") else None
                if not (isinstance(it, tuple) and len(it) == 4 and it[0] == "ite" and len(concl) == 2):
                    raise ValueError(f"step `{sid}` invalid {rule_name}")
                c, t, e = it[1], it[2], it[3]
                if rule_name == "not_ite1" and not (concl[0] == c and is_not_of(concl[1], e)):
                    raise ValueError(f"step `{sid}` not_ite1 mismatch")
                if rule_name == "not_ite2" and not (is_not_of(concl[0], c) and is_not_of(concl[1], t)):
                    raise ValueError(f"step `{sid}` not_ite2 mismatch")
            elif rule_name in ("ite_pos1", "ite_pos2"):
                if len(concl) != 3 or not (isinstance(concl[0], tuple) and len(concl[0]) == 2 and concl[0][0] == "not"):
                    raise ValueError(f"step `{sid}` invalid {rule_name}")
                inner = concl[0][1]
                eq = as_eq(inner)
                ok = False
                if eq and isinstance(eq[0], tuple) and len(eq[0]) == 4 and eq[0][0] == "ite":
                    c, t, e = eq[0][1], eq[0][2], eq[0][3]
                    ok = (is_not_of(concl[1], c) and concl[2] == ("=", t, eq[1])) if rule_name == "ite_pos1" else (concl[1] == c and concl[2] == ("=", e, eq[1]))
                elif isinstance(inner, tuple) and len(inner) == 4 and inner[0] == "ite":
                    c, t, e = inner[1], inner[2], inner[3]
                    ok = (is_not_of(concl[1], c) and concl[2] == t) if rule_name == "ite_pos1" else (concl[1] == c and concl[2] == e)
                if not ok:
                    raise ValueError(f"step `{sid}` {rule_name} mismatch")
            elif rule_name in ("ite_neg1", "ite_neg2"):
                if len(concl) != 3:
                    raise ValueError(f"step `{sid}` invalid {rule_name}")
                eq = as_eq(concl[0])
                ok = False
                if eq and isinstance(eq[0], tuple) and len(eq[0]) == 4 and eq[0][0] == "ite":
                    c, t, e = eq[0][1], eq[0][2], eq[0][3]
                    ok = (is_not_of(concl[1], c) and is_not_of(concl[2], ("=", t, eq[1]))) if rule_name == "ite_neg1" else (concl[1] == c and is_not_of(concl[2], ("=", e, eq[1])))
                elif isinstance(concl[0], tuple) and len(concl[0]) == 4 and concl[0][0] == "ite":
                    c, t, e = concl[0][1], concl[0][2], concl[0][3]
                    ok = (is_not_of(concl[1], c) and is_not_of(concl[2], t)) if rule_name == "ite_neg1" else (concl[1] == c and is_not_of(concl[2], e))
                if not ok:
                    raise ValueError(f"step `{sid}` {rule_name} mismatch")
            else:
                raise ValueError(f"alethe_unsat unsupported rule `{rule_name}` (Fail-Closed)")
            if sid in derived:
                raise ValueError(f"alethe_unsat duplicate id `{sid}`")
            derived[sid] = concl
            last_clause = concl
            steps_n += 1
        else:
            raise ValueError(f"alethe_unsat unsupported command `{head}` (Fail-Closed)")

    if steps_n == 0 or last_clause != ():
        raise ValueError("alethe_unsat did not derive empty clause `(cl)`")


def audit_bundle_dir(cert_dir: Path) -> Dict[str, int]:
    bundle_path = cert_dir / "kernel_proofs.json"
    bundle = json.loads(bundle_path.read_text(encoding="utf-8"))
    if bundle.get("format") != KERNEL_PROOF_FORMAT:
        raise ValueError(f"unknown format `{bundle.get('format')}`")
    certs = bundle.get("certificates")
    if not isinstance(certs, list) or bundle.get("count") != len(certs):
        raise ValueError("certificate count mismatch")
    if "certified_l0_obligations" in bundle and "smt_obligations" in bundle:
        cert_l0 = parse_int_exact(bundle["certified_l0_obligations"], "certified_l0_obligations")
        aux_l0 = parse_int_exact(bundle.get("auxiliary_l0_witnesses", 0), "auxiliary_l0_witnesses")
        smt_n = parse_int_exact(bundle["smt_obligations"], "smt_obligations")
        if cert_l0 + aux_l0 + smt_n != len(certs):
            raise ValueError(
                f"honest accounting mismatch: certified_l0({cert_l0}) + auxiliary_l0({aux_l0}) + smt({smt_n}) != count({len(certs)})"
            )
    if "total_l0_obligations" in bundle and "uncertified_l0_obligations" in bundle and "certified_l0_obligations" in bundle:
        tot_l0 = parse_int_exact(bundle["total_l0_obligations"], "total_l0_obligations")
        cert_l0 = parse_int_exact(bundle["certified_l0_obligations"], "certified_l0_obligations")
        unc_l0 = parse_int_exact(bundle["uncertified_l0_obligations"], "uncertified_l0_obligations")
        if unc_l0 != max(0, tot_l0 - cert_l0):
            raise ValueError(
                f"uncertified_l0 accounting mismatch: got {unc_l0}, expected max(0, {tot_l0} - {cert_l0})"
            )

    rule_counts: Dict[str, int] = {}
    for cert in certs:
        cid = cert["id"]
        steps = cert["steps"]
        if not steps:
            raise ValueError(f"cert #{cid}: empty proof steps (Fail-Closed)")
        expected_sha = compute_cert_sha256(cert["obligation"], cert["tier"], steps)
        if cert["sha256"] != expected_sha:
            raise ValueError(
                f"cert #{cid}: SHA-256 tampered (expected {expected_sha}, got {cert['sha256']})"
            )
        for s_idx, step in enumerate(steps):
            try:
                rule_name = verify_rule(step, cert_dir)
            except Exception as exc:
                raise ValueError(f"cert #{cid} step {s_idx + 1}: {exc}") from exc
            rule_counts[rule_name] = rule_counts.get(rule_name, 0) + 1
    return rule_counts


def main() -> int:
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <proof-bundle-dir>", file=sys.stderr)
        return 2
    cert_dir = Path(sys.argv[1])
    try:
        counts = audit_bundle_dir(cert_dir)
    except Exception as exc:
        print(f"INDEPENDENT KERNEL AUDIT FAILED: {exc}", file=sys.stderr)
        return 1
    total = sum(counts.values())
    summary = ", ".join(f"{k}={v}" for k, v in sorted(counts.items()))
    print(f"INDEPENDENT KERNEL AUDIT OK: {total} steps verified ({summary})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
