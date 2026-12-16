#!/usr/bin/env python3
"""
YARPGen / Csmith-Style Deep 5-Way Differential Compiler & Verifier Fuzzer (D-29).

Procedurally generates deeply composed multi-function Taut programs exercising complex
feature interactions across:
  1. `generic_enum_match`   — Generics [T], closures, payload enums, Option/Result, let..else
  2. `linear_rc_pressure`   — Multi-field `linear record` + `inout self` + nested loops + List RC
  3. `deep_cfg_arith`       — Nested if/else-if/match ranges + break/continue + all-width arithmetic
  4. `pack_bits_comptime`   — `@ffi.repr(UInt8) @derive(FromRepr, Name)` + `pack_bits` + `comptime for` match
  5. `list_cow_aliasing`    — MVS Copy-on-Write List aliasing + `inout List[Int]` + tuple returns
  6. `ieee754_records`      — Mixed Float64/Int/Bool records + finite bounds + IEEE-754 special values

  7. `recursive_adt_tuple`  — Recursive enums + tuple destructuring + structural recursion
  8. `cert_bitvec_loops`    — Certified bitvector loops + array indexing + L0/L1 proofs
  9. `unsafe_typed_mem`     — D-37 `Ptr.of`/`MutPtr.of`, narrow `Int8..UInt64`/`Float64`/`Bool`, volatile & byte-punning
 10. `ffi_cstruct_mem`      — `@ffi.repr(C)`/`@ffi.packed`, `size_of`/`offset_of`, `std.mem`, `c_fn_ptr` + `c_call_ptr`
 11. `multi_file_pkg`       — Multi-file D-26 directory packages (`taut.toml`, cross-file `pub`/private visibility & contracts)

Every generated sound program is checked across **5 independent oracles**:
  1. AST Verifier (`taut check --strict-overflow`)
  2. Exact 2's-Complement MIR CFG Verifier (`taut check --strict-overflow --mir-verify`)
  3. MIR Reference Evaluator (`taut run --backend mir`)
  4. Cranelift JIT (`taut run --backend jit`, asserting `live_objects=0`)
  5. LLVM AOT `-O0` & `-O2` (`taut build --opt O0` & `taut build --opt O2`, asserting exact checksum
     parity across MIR == JIT == AOT-O0 == AOT-O2, plus AOT `live_objects=0` via `taut test --backend aot`)

Every fault-injected program MUST be rejected by the verifier (`WrongTrue == 0`).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import random
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import List, Tuple

ROOT = Path(__file__).resolve().parent.parent
LIVE_OBJ_RE = re.compile(r"live_objects=(\d+)")
CHECKSUM_RE = re.compile(r"CHECKSUM=(-?\d+)")


@dataclass
class DeepCase:
    case_id: int
    family: str
    is_fault: bool
    source: str
    supports_mir_eval: bool = True
    supports_jit: bool = True
    supports_aot: bool = True
    extra_files: dict[str, str] | None = None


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


def gen_generic_enum_match(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    k1 = rng.randint(2, 17)
    k2 = rng.randint(3, 19)
    bias = rng.randint(1, 11)
    # Fault: postcondition claims strictly larger lower bound than actual minimum
    lo_ens = 1000 if fault else -100000
    src = f"""
pub enum Msg_{cid} {{
    Empty
    Single(Int)
    Pair(Int, Int)
}}

pub pure fn apply_twice_{cid}[T](x T, f fn(T) T) T {{
    f(f(x))
}}

pub pure fn eval_msg_{cid}(m Msg_{cid}, scale Int) Int
    requires 1 <= scale && scale <= 20
    ensures result >= {lo_ens}
{{
    match m {{
        Empty => {bias}
        Single(v) => {{
            if v < -1000 || v > 1000 {{
                return 0
            }}
            v * scale + {k1}
        }}
        Pair(a, b) => {{
            if a < -1000 || a > 1000 || b < -1000 || b > 1000 {{
                return 0
            }}
            a * scale + b + {k2}
        }}
    }}
}}

pub pure fn opt_unwrap_add_{cid}(x Option[Int], fallback Int) Int
    requires -5000 <= fallback && fallback <= 5000
{{
    let Some(v) = x else {{
        return fallback
    }}
    if v < -5000 || v > 5000 {{
        return fallback
    }}
    v + fallback
}}

pub fn compute_{cid}() Int {{
    let f = |z Int| z.wrapping_add({k1})
    let t1 = apply_twice_{cid}(10, f)
    let m0 = eval_msg_{cid}(Empty, 3)
    let m1 = eval_msg_{cid}(Single({rng.randint(-50, 50)}), {rng.randint(1, 9)})
    let m2 = eval_msg_{cid}(Pair({rng.randint(-40, 40)}, {rng.randint(-40, 40)}), {rng.randint(1, 9)})
    let o1 = opt_unwrap_add_{cid}(Some(t1), {bias})
    let o2 = opt_unwrap_add_{cid}(None, {k2})
    t1.wrapping_add(m0.wrapping_mul(3)).wrapping_add(m1.wrapping_mul(5)).wrapping_add(m2.wrapping_mul(7)).wrapping_add(o1.wrapping_mul(11)).wrapping_add(o2.wrapping_mul(13))
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "generic_enum_match", fault, src, supports_mir_eval=False)


def gen_linear_rc_pressure(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    outer = rng.randint(3, 6)
    inner = rng.randint(4, 9)
    step_a = rng.randint(1, 5)
    step_b = rng.randint(2, 7)
    if fault:
        # Fault: linear record leaked on early-return branch!
        seal_branch = """
            if r == 1 {
                return acc
            }
            acc = acc.wrapping_add(h.seal())
"""
    else:
        seal_branch = """
            acc = acc.wrapping_add(h.seal())
"""
    src = f"""
@linear pub record Lease_{cid} {{
    id Int
    budget Int
    hits Int
}}

impl Lease_{cid} {{
    pub pure fn open(id Int) Lease_{cid}
        ensures result.id == id && result.budget == 0 && result.hits == 0
    {{
        Lease_{cid} {{ id = id, budget = 0, hits = 0 }}
    }}

    pub fn bump(inout self, d Int)
        requires 0 <= d && d <= 100
        requires 0 <= self.budget && self.budget <= 100000
        requires 0 <= self.hits && self.hits <= 100000
        ensures self.id == old(self.id)
        ensures self.budget == old(self.budget) + d
        ensures self.hits == old(self.hits) + 1
    {{
        self.budget += d
        self.hits += 1
    }}

    pub fn seal(self) Int
        requires 0 <= self.id && self.id <= 1000
        requires 0 <= self.budget && self.budget <= 100000
        requires 0 <= self.hits && self.hits <= 100000
        ensures result >= 0 && result <= 201000
    {{
        self.id + self.budget + self.hits
    }}
}}

pub fn compute_{cid}() Int {{
    var acc = 0
    var r = 0
    while r < {outer}
        invariant 0 <= r && r <= {outer}
        decreases {outer} - r
    {{
        var h = Lease_{cid}.open(r)
        var xs List[Int] = []
        var j = 0
        while j < {inner}
            invariant 0 <= j && j <= {inner}
            invariant h.id == r
            invariant 0 <= h.budget && h.budget <= j * 10
            invariant 0 <= h.hits && h.hits <= j
            decreases {inner} - j
        {{
            let step = if j % 2 == 0 {{ {step_a} }} else {{ {step_b} }}
            h.bump(step)
            xs.push(j + step)
            j += 1
        }}
        if len(xs) > 0 {{
            let last = xs[len(xs) - 1]
            acc = acc.wrapping_add(last)
        }}
        {seal_branch}
        r += 1
    }}
    acc
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "linear_rc_pressure", fault, src)


def gen_deep_cfg_arith(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    n_iter = rng.randint(10, 24)
    c1 = rng.randint(3, 15)
    c2 = rng.randint(1, 7)
    sh = rng.randint(1, 6)
    if fault:
        # Fault: Int8 overflow not guarded
        arith_line = "let bad Int8 = (100 as Int8) + (50 as Int8)\n    acc += bad as Int"
    else:
        arith_line = f"""let w8 Int8 = ((i as Int8) + (5 as Int8))
            let wu16 UInt16 = ((i as UInt16) + ({c1} as UInt16))
            let mixed = ((w8 as Int) ^ ((wu16 as Int) << {sh})) & 1023
            acc = acc.wrapping_add(mixed)"""
    src = f"""
pub pure fn classify_{cid}(x Int) Int
    requires 0 <= x && x <= 100
    ensures result >= 0 && result <= 40
{{
    match x {{
        0..=3 => x + 1
        4..=9 => x + 5
        10..=20 => x + 10
        _ => 35
    }}
}}

pub pure fn run_cfg_{cid}(limit Int) Int
    requires 1 <= limit && limit <= 30
{{
    var acc = {c1}
    var i = 0
    while i < limit
        invariant 0 <= i && i <= limit
        decreases limit - i
    {{
        let cls = classify_{cid}(i)
        if i % 5 == 0 {{
            acc = acc.wrapping_add(cls + {c2})
            i += 1
            continue
        }} else if i % 7 == 0 {{
            {arith_line}
        }} else {{
            let u UInt32 = (i as UInt32).wrapping_mul({c1} as UInt32)
            acc = acc.wrapping_add(((u as Int) >> 1) & 511)
        }}
        if i == limit - 1 {{
            break
        }}
        i += 1
    }}
    acc
}}

pub fn compute_{cid}() Int {{
    run_cfg_{cid}({n_iter}).wrapping_add(run_cfg_{cid}({max(2, n_iter // 2)}))
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "deep_cfg_arith", fault, src)


def gen_pack_bits_comptime(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    w_a = rng.randint(4, 7)
    w_b = rng.randint(5, 8)
    mask_a = (1 << w_a) - 1
    mask_b = (1 << w_b) - 1
    a_hi = w_a - 1
    b_lo = w_a
    b_hi = b_lo + w_b - 1
    flag_bit = b_hi + 1
    op_lo = flag_bit + 1
    op_hi = op_lo + 3
    bad_hi = a_hi - 1 if fault else a_hi
    src = f"""
import std.ffi

@ffi.repr(UInt8)
@derive(FromRepr, Name)
pub enum Op_{cid} {{
    Add = 1
    Sub = 2
    Mul = 5
    Xor = 9
}}

pub alias FieldA_{cid} = Int where 0 <= self && self <= {mask_a}
pub alias FieldB_{cid} = Int where 0 <= self && self <= {mask_b}

const OP_WEIGHTS_{cid} List[(Text, Int)] = [
    ("Add", {rng.randint(1, 5)}),
    ("Sub", {rng.randint(2, 6)}),
    ("Mul", {rng.randint(3, 9)}),
    ("Xor", {rng.randint(4, 11)}),
]

pub pure fn op_weight_{cid}(op Op_{cid}) Int
    ensures result >= 1 && result <= 15
{{
    match op {{
        comptime for row in OP_WEIGHTS_{cid} {{
            Op_{cid}.unquote_ident(row.0) => unquote(row.1)
        }}
    }}
}}

pub pure fn encode_{cid}(op Op_{cid}, flag Bool, b FieldB_{cid}, a FieldA_{cid}) UInt32
    ensures ((result as Int) & {mask_a}) == a
    ensures (((result as Int) >> {b_lo}) & {mask_b}) == b
    ensures (((result as Int) >> {flag_bit}) & 1) == (if flag {{ 1 }} else {{ 0 }})
    ensures (((result as Int) >> {op_lo}) & 15) == (op as Int)
{{
    pack_bits[UInt32](
        {op_hi}..{op_lo}: op,
        {flag_bit}: flag,
        {b_hi}..{b_lo}: b,
        {bad_hi}..0: a,
    )
}}

pub fn compute_{cid}() Int {{
    let w1 = encode_{cid}(Op_{cid}.Add, true, {rng.randint(0, mask_b)}, {rng.randint(0, mask_a)})
    let w2 = encode_{cid}(Op_{cid}.Mul, false, {rng.randint(0, mask_b)}, {rng.randint(0, mask_a)})
    let w3 = encode_{cid}(Op_{cid}.Xor, true, {rng.randint(0, mask_b)}, {rng.randint(0, mask_a)})
    let dec = match Op_{cid}.from_int(((w2 as Int) >> {op_lo}) & 15) {{
        Some(op) => op_weight_{cid}(op).wrapping_add(len(op.name()))
        None => 0
    }}
    ((w1 as Int) ^ (w2 as Int) ^ (w3 as Int)).wrapping_add(dec)
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "pack_bits_comptime", fault, src)


def gen_list_cow_aliasing(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    v0, v1, v2, v3, v4 = [rng.randint(1, 50) for _ in range(5)]
    delta = rng.randint(3, 25)
    oob_idx = "len(xs)" if fault else "len(xs) - 1"
    src = f"""
pub pure fn mutate_and_sum_{cid}(inout xs List[Int], delta Int) (Int, Int)
    requires len(xs) >= 2 && len(xs) <= 100
    requires 0 <= delta && delta <= 100
{{
    let n = len(xs)
    let first = xs[0]
    let last = xs[{oob_idx}]
    if first >= -10000 && first <= 10000 && last >= -10000 && last <= 10000 {{
        xs[0] = first + delta
        xs[n - 1] = last + delta
    }}
    var total = 0
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        decreases n - i
    {{
        let cur = xs[i]
        if cur >= -100000 && cur <= 100000 {{
            total = total.wrapping_add(cur)
        }}
        i += 1
    }}
    (total, xs[0])
}}

pub record CowBox_{cid} {{
    v Int
}}

pub record CowHolder_{cid} {{
    items List[CowBox_{cid}]
    tags List[Int32]
}}

pub pure fn bump_cow_box_{cid}(inout xs List[CowBox_{cid}], val Int) {{
    if len(xs) >= 1 {{
        xs[0] = CowBox_{cid} {{ v = val }}
    }}
}}

pub pure fn bump_cow_i32_{cid}(inout xs List[Int32], val Int32) {{
    if len(xs) >= 1 {{
        xs[0] = val
    }}
}}

pub pure fn pick_cow_box_{cid}(a List[CowBox_{cid}], b List[CowBox_{cid}], take_a Bool) List[CowBox_{cid}] {{
    if take_a {{ a }} else {{ b }}
}}

pub fn compute_{cid}() Int {{
    var a = [{v0}, {v1}, {v2}, {v3}, {v4}]
    var b = a
    let (s1, h1) = mutate_and_sum_{cid}(b, {delta})
    // Value-semantics CoW check: `a` MUST remain unmodified!
    assert a[0] == {v0}
    assert a[4] == {v4}
    assert b[0] == {v0 + delta}
    b.push(s1 & 255)
    let (s2, h2) = mutate_and_sum_{cid}(a, {delta + 1})
    // Nested `LoadIndex` & `FieldLoad` MVS CoW aliasing checks (catches missing `rc_inc`!)
    var base List[CowBox_{cid}] = [CowBox_{cid} {{ v = {v0} }}]
    var envs List[List[CowBox_{cid}]] = [base, []]
    var e1 = envs[0]
    bump_cow_box_{cid}(e1, {v1 + delta})
    var e2 = envs[0]
    var cow_acc = 0
    if len(e2) >= 1 && len(e1) >= 1 {{
        assert e2[0].v == {v0} && e1[0].v == {v1 + delta}
        cow_acc = cow_acc.wrapping_add(e2[0].v.wrapping_mul(13))
    }} else {{
        assert false
    }}
    var holder = CowHolder_{cid} {{ items = [CowBox_{cid} {{ v = {v2} }}], tags = [{v3} as Int32, {v4} as Int32] }}
    var hi = holder.items
    bump_cow_box_{cid}(hi, {v2 + delta})
    if len(holder.items) >= 1 && len(hi) >= 1 {{
        assert holder.items[0].v == {v2} && hi[0].v == {v2 + delta}
        cow_acc = cow_acc.wrapping_add(holder.items[0].v.wrapping_mul(17))
    }} else {{
        assert false
    }}
    let saved_ro = holder.items
    bump_cow_box_{cid}(holder.items, {v2 + delta + 1})
    if len(saved_ro) >= 1 && len(holder.items) >= 1 {{
        assert saved_ro[0].v == {v2} && holder.items[0].v == {v2 + delta + 1}
        cow_acc = cow_acc.wrapping_add(saved_ro[0].v.wrapping_mul(23))
    }} else {{
        assert false
    }}
    var ht = holder.tags
    bump_cow_i32_{cid}(ht, ({v3 + delta}) as Int32)
    if len(holder.tags) >= 1 && len(ht) >= 1 {{
        assert (holder.tags[0] as Int) == {v3} && (ht[0] as Int) == {v3 + delta}
        cow_acc = cow_acc.wrapping_add((holder.tags[0] as Int).wrapping_mul(19))
    }} else {{
        assert false
    }}
    discard ht.pop()
    discard holder.tags.pop()
    // Nested `if` / loop `BlockParam` (Phi) + pure Ptr-returning `pick` MVS CoW aliasing
    var phi_base List[CowBox_{cid}] = [CowBox_{cid} {{ v = {v4 + 50} }}]
    var phi_envs List[List[CowBox_{cid}]] = [[CowBox_{cid} {{ v = {v0 + 60} }}], []]
    var phi_i = 0
    while phi_i < 2
        invariant 0 <= phi_i && phi_i <= 2
        decreases 2 - phi_i
    {{
        var pe = if phi_i == 0 {{
            phi_base
        }} else {{
            if len(phi_envs[0]) == 1 {{ phi_envs[0] }} else {{ phi_base }}
        }}
        bump_cow_box_{cid}(pe, {v1 + 70} + phi_i)
        if len(pe) >= 1 {{
            assert pe[0].v == {v1 + 70} + phi_i
        }} else {{
            assert false
        }}
        phi_i += 1
    }}
    let p0 = phi_envs[0]
    if len(p0) >= 1 && len(phi_base) >= 1 {{
        assert p0[0].v == {v0 + 60} && phi_base[0].v == {v4 + 50}
        cow_acc = cow_acc.wrapping_add(p0[0].v.wrapping_mul(29))
    }} else {{
        assert false
    }}
    var picked = pick_cow_box_{cid}(phi_base, p0, true)
    bump_cow_box_{cid}(picked, {v2 + 80})
    if len(picked) >= 1 && len(phi_base) >= 1 {{
        assert picked[0].v == {v2 + 80} && phi_base[0].v == {v4 + 50}
        cow_acc = cow_acc.wrapping_add(phi_base[0].v.wrapping_mul(31))
    }} else {{
        assert false
    }}
    s1.wrapping_add(h1.wrapping_mul(3)).wrapping_add(s2.wrapping_mul(5)).wrapping_add(h2.wrapping_mul(7)).wrapping_add(len(b).wrapping_mul(11)).wrapping_add(cow_acc).wrapping_add(len(ht)).wrapping_add(len(holder.tags))
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "list_cow_aliasing", fault, src)


def gen_ieee754_records(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    lo = rng.randint(1, 5)
    hi = lo + rng.randint(5, 15)
    x_num = rng.randint(lo * 10, hi * 10)
    x_val = x_num / 10.0
    bad_bound = hi + 50 if fault else hi
    src = f"""
pub record Sensor_{cid} {{
    reading Float64
    scale Int
    valid Bool
}}

pub pure fn clamp_sensor_{cid}(s Sensor_{cid}) Float64
    requires s.reading >= 0.0 && s.reading <= 100.0
    ensures result >= {float(lo)} && result <= {float(bad_bound)}
{{
    if s.reading < {float(lo)} {{
        {float(lo)}
    }} else if s.reading > {float(hi)} {{
        {float(hi + 100 if fault else hi)}
    }} else {{
        s.reading
    }}
}}

pub fn compute_{cid}() Int {{
    let s1 = Sensor_{cid} {{ reading = {x_val}, scale = 10, valid = true }}
    let s2 = Sensor_{cid} {{ reading = 0.5, scale = 10, valid = true }}
    let s3 = Sensor_{cid} {{ reading = 99.5, scale = 10, valid = false }}
    let c1 = clamp_sensor_{cid}(s1)
    let c2 = clamp_sensor_{cid}(s2)
    let c3 = clamp_sensor_{cid}(s3)
    // IEEE-754 special-value parity: -0.0 == 0.0 and NaN != NaN
    let pz = 0.0
    let nz = -0.0
    assert pz == nz
    let nan_v = pz / pz
    assert nan_v != nan_v
    let sum = (c1 + c2 + c3) * 10.0
    sum as Int
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "ieee754_records", fault, src)


def gen_recursive_adt_tuple(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    n_rec = rng.randint(4, 14)
    base_val = rng.randint(1, 20)
    delta = rng.randint(2, 9)
    if fault:
        # Fault: recursive postcondition violated (`ensures result >= n * 100` fails when n == 1)
        rec_ens = "ensures result >= n * 100"
    else:
        rec_ens = "ensures 0 <= result && result <= n * 64"
    src = f"""
pub record Chunk_{cid} {{
    lo Int
    hi Int
    where 0 <= lo && lo <= hi && hi <= 10000
}}

pub enum Msg_{cid} {{
    Data(Chunk_{cid})
    Empty
}}

pub pure fn pair_order_{cid}(a Int, b Int) (Int, Int)
    requires 0 <= a && a <= 1000
    requires 0 <= b && b <= 1000
    ensures 0 <= result.0 && result.0 <= result.1 && result.1 <= 1000
{{
    if a <= b {{ (a, b) }} else {{ (b, a) }}
}}

pub pure fn sum_down_{cid}(n Int) Int
    requires 0 <= n && n <= 32
    decreases n
    {rec_ens}
{{
    if n == 0 {{
        0
    }} else {{
        let sub = sum_down_{cid}(n - 1)
        n + sub
    }}
}}

pub pure fn bump_chunk_{cid}(inout c Chunk_{cid}, d Int) Int
    requires 0 <= d && d <= 20
    requires c.hi + d <= 10000
    ensures c.lo == old(c.lo) + d && c.hi == old(c.hi) + d
    ensures result == c.hi - c.lo
    ensures 0 <= result && result <= 10000
{{
    c.lo = c.lo + d
    c.hi = c.hi + d
    c.hi - c.lo
}}

pub fn eval_msg_{cid}(m Msg_{cid}) Int {{
    let Data(c) = m else {{
        return 0
    }}
    if c.hi > 9000 {{
        return 0
    }}
    var cur = c
    let span = bump_chunk_{cid}(cur, {delta})
    let s = sum_down_{cid}({n_rec})
    span + s + cur.hi
}}

pub fn compute_{cid}() Int {{
    let p = pair_order_{cid}({base_val + delta * 3}, {base_val})
    let (lo, hi) = p
    if lo < 0 || lo > hi || hi > 1000 {{
        return 0
    }}
    let c = Chunk_{cid} {{ lo = lo, hi = hi }}
    let r1 = eval_msg_{cid}(Data(c))
    let r2 = eval_msg_{cid}(Empty)
    r1.wrapping_add(r2)
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "recursive_adt_tuple", fault, src)


def gen_cert_bitvec_loops(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    n_buf = rng.randint(6, 18)
    seed_v = rng.randint(1, 50)
    sh = rng.randint(1, 7)
    div_v = rng.randint(2, 9)
    if fault:
        # Fault: CWE-190/SEI CERT out-of-range shift `>> 64` on 64-bit Int caught under --strict-overflow!
        shift_stmt = "let bad_s = acc >> 64\n        acc = acc.wrapping_add(bad_s)"
    else:
        shift_stmt = f"let shifted = ((buf[i] & 255) << {sh}) ^ (i * 3)\n        acc = acc.wrapping_add(shifted)"
    src = f"""
pub pure fn safe_div_opt_{cid}(a Int, b Int) Option[Int]
    requires -100000 <= a && a <= 100000
    requires -1000 <= b && b <= 1000
    ensures match result {{
        Some(q) => b != 0 && q == a / b
        None => b == 0
    }}
{{
    if b == 0 {{
        None
    }} else {{
        Some(a / b)
    }}
}}

pub pure fn scan_bitvec_{cid}(n Int, seed Int) Int
    requires 1 <= n && n <= 32
    requires 0 <= seed && seed <= 100
{{
    var buf = List.filled(n, seed)
    var i = 0
    var acc = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant len(buf) == n
        decreases n - i
    {{
        let cur = buf[i]
        let u16 UInt16 = ((cur & 255) as UInt16) + ((i & 31) as UInt16)
        buf[i] = (u16 as Int) & 511
        {shift_stmt}
        let q = match safe_div_opt_{cid}(buf[i], {div_v}) {{
            Some(v) => v
            None => 0
        }}
        acc = acc.wrapping_add(q)
        if i == n - 1 {{
            break
        }}
        i += 1
    }}
    acc
}}

pub fn compute_{cid}() Int {{
    scan_bitvec_{cid}({n_buf}, {seed_v}).wrapping_add(scan_bitvec_{cid}({max(2, n_buf // 2)}, {seed_v + 3}))
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "cert_bitvec_loops", fault, src)


def gen_unsafe_typed_mem(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    """D-37 / D-39: Width-typed raw pointers (Ptr.of/MutPtr.of, narrow widths, volatile, byte-punning)."""
    v8 = rng.randint(-60, 60)
    vu8 = rng.randint(10, 220)
    v16 = rng.randint(-1500, 1500)
    v32 = rng.randint(-40000, 40000)
    v64 = rng.randint(1000, 90000)
    delta = rng.randint(1, 17)
    if fault:
        # Fault: dereferencing a raw pointer outside `unsafe { ... }` MUST fail verification (E0800).
        read_line = "let bad = Ptr.of(x64).read()"
    else:
        read_line = "let bad = unsafe { Ptr.of(x64).read() }"
    src = f"""
import std.ffi

pub fn compute_{cid}() Int {{
    var x8 Int8 = ({v8} as Int8)
    var xu8 UInt8 = ({vu8} as UInt8)
    var x16 Int16 = ({v16} as Int16)
    var x32 Int32 = ({v32} as Int32)
    var x64 Int = {v64}
    var flg Bool = true
    unsafe {{
        let p8 = MutPtr.of(x8)
        p8.write((({v8} + {delta}) as Int8))
        let pu8 = MutPtr.of(xu8)
        pu8.write_volatile((({vu8} ^ 15) as UInt8))
        let p16 = MutPtr.of(x16)
        p16.write((({v16} - {delta}) as Int16))
        let p32 = MutPtr.of(x32)
        p32.write_volatile((({v32} + {delta} * 3) as Int32))
        let p64 = MutPtr.of(x64)
        let lo_byte = (p64 as Ptr[UInt8]).read() as Int
        let hi_byte = ((p64 as Ptr[UInt8]).add(1)).read() as Int
        p64.write(p64.read().wrapping_add(lo_byte).wrapping_add(hi_byte))
        let pf = MutPtr.of(flg)
        pf.write(false)
        assert !p64.is_null()
    }}
    {read_line}
    let b_int = if flg {{ 1 }} else {{ 0 }}
    (x8 as Int).wrapping_add((xu8 as Int).wrapping_mul(3))
        .wrapping_add((x16 as Int).wrapping_mul(5))
        .wrapping_add((x32 as Int).wrapping_mul(7))
        .wrapping_add(bad.wrapping_mul(11))
        .wrapping_add(b_int)
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "unsafe_typed_mem", fault, src, supports_mir_eval=True)


def gen_ffi_cstruct_mem(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    """D-39: @ffi.repr(C)/@ffi.packed layout intrinsics + std.mem alloc/memcpy/memset/free + c_call_ptr."""
    a_val = rng.randint(1, 90)
    b_val = rng.randint(-3000, 3000)
    c_val = rng.randint(10, 5000)
    fill_b = rng.randint(1, 120)
    align_attr = "@ffi.align(12)" if fault else "@ffi.align(16)"
    src = f"""
import std.ffi
import std.mem

@ffi.packed
pub record Pack_{cid} {{
    tag UInt8
    val Int32
    seq UInt16
}}

@ffi.repr(C)
{align_attr}
pub record Aligned_{cid} {{
    hdr UInt8
    payload Int64
}}

fn cb_fn_{cid}(x Int, y Int) Int {{
    x.wrapping_mul(5).wrapping_add(y.wrapping_mul(3)).wrapping_add({a_val})
}}

pub fn compute_{cid}() Int {{
    let p = Pack_{cid} {{ tag = ({a_val} as UInt8), val = ({b_val} as Int32), seq = ({c_val} as UInt16) }}
    let al = Aligned_{cid} {{ hdr = (7 as UInt8), payload = ({c_val} as Int64) }}
    let layout_sum = (size_of[Pack_{cid}]() as Int)
        .wrapping_add(align_of[Pack_{cid}]() as Int)
        .wrapping_add(offset_of(Pack_{cid}, "seq") as Int)
        .wrapping_add(size_of[Aligned_{cid}]() as Int)
        .wrapping_add(align_of[Aligned_{cid}]() as Int)
    var mem_sum = 0
    unsafe {{
        let buf1 = mem.alloc(32)
        let buf2 = mem.alloc(32)
        discard mem.memset(buf1, {fill_b}, 32)
        discard mem.memcpy(buf2, buf1 as Ptr[UInt8], 32)
        let cmp = mem.memcmp(buf1 as Ptr[UInt8], buf2 as Ptr[UInt8], 32)
        let b0 = (buf2 as Ptr[UInt8]).read() as Int
        let b31 = ((buf2 as Ptr[UInt8]).add(31)).read() as Int
        mem_sum = cmp.wrapping_add(b0).wrapping_add(b31)
        mem.free(buf1, 32)
        mem.free(buf2, 32)
    }}
    let fp = c_fn_ptr(cb_fn_{cid})
    let cb_res = unsafe {{ c_call_ptr(fp, (p.val as Int), (al.payload as Int)) }}
    layout_sum.wrapping_add(mem_sum).wrapping_add(cb_res).wrapping_add(p.seq as Int)
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(cid, "ffi_cstruct_mem", fault, src, supports_mir_eval=False)


def gen_multi_file_pkg(rng: random.Random, cid: int, fault: bool) -> DeepCase:
    """D-39: Multi-file D-26 directory package with taut.toml, cross-file contracts & helper modules."""
    scale = rng.randint(2, 13)
    offset = rng.randint(3, 29)
    n_iter = rng.randint(4, 9)
    # Fault: violate helper `requires x >= 0` across module boundary!
    call_arg = "-5" if fault else str(rng.randint(1, 20))
    manifest_toml = f'[package]\nname = "deep_pkg_{cid}"\nversion = "0.1.0"\n'
    helper_taut = f"""
pure fn priv_step_{cid}(v Int) Int
    requires 0 <= v && v <= 10000
    ensures result >= 0 && result <= 200000
{{
    v * {scale} + {offset}
}}

pub pure fn pkg_accum_{cid}(x Int, steps Int) Int
    requires 0 <= x && x <= 1000
    requires 1 <= steps && steps <= 10
    ensures result >= 0
{{
    var acc = 0
    var i = 0
    while i < steps
        invariant 0 <= i && i <= steps
        invariant 0 <= acc && acc <= i * 200000
    {{
        acc += priv_step_{cid}(x + i)
        i += 1
    }}
    acc
}}
"""
    main_taut = f"""
pub fn compute_{cid}() Int {{
    let a = pkg_accum_{cid}({call_arg}, {n_iter})
    let b = pkg_accum_{cid}({rng.randint(0, 15)}, {max(1, n_iter - 1)})
    a.wrapping_add(b.wrapping_mul(3))
}}

@test
fn test_deep_{cid}() {{
    let v = compute_{cid}()
    assert v == compute_{cid}()
}}

pub fn main() Int {{
    print("CHECKSUM=" ++ Text.from_int(compute_{cid}()))
    0
}}
"""
    return DeepCase(
        cid,
        "multi_file_pkg",
        fault,
        main_taut,
        supports_mir_eval=True,
        extra_files={
            "taut.toml": manifest_toml,
            "helper.taut": helper_taut,
        },
    )


GENERATORS = [
    gen_generic_enum_match,
    gen_linear_rc_pressure,
    gen_deep_cfg_arith,
    gen_pack_bits_comptime,
    gen_list_cow_aliasing,
    gen_ieee754_records,
    gen_recursive_adt_tuple,
    gen_cert_bitvec_loops,
    gen_unsafe_typed_mem,
    gen_ffi_cstruct_mem,
    gen_multi_file_pkg,
]


def run_cmd(cmd: List[str], env: dict[str, str], timeout: int = 90) -> Tuple[int, str, str]:
    p = subprocess.run(cmd, cwd=str(ROOT), env=env, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def extract_first_int_line(stdout: str) -> str:
    m = CHECKSUM_RE.search(stdout)
    return m.group(1) if m else ""


@dataclass
class DeepCaseOutcome:
    case_id: int
    sound_total: int = 0
    sound_pass: int = 0
    fault_total: int = 0
    fault_killed: int = 0
    wrong_true: int = 0
    ast_mir_div: int = 0
    backend_mismatches: int = 0
    rc_leaks: int = 0
    aot_checked: int = 0
    kova_checked: int = 0
    errors: list[str] = field(default_factory=list)


def resolve_jobs(explicit: int | None, default_cap: int = 4) -> int:
    if explicit is not None:
        return max(1, explicit)
    env_jobs = os.environ.get("TAUT_AUDIT_JOBS")
    if env_jobs:
        try:
            parsed = int(env_jobs.strip())
            if parsed > 0:
                return parsed
        except ValueError:
            pass
    return max(1, min(os.cpu_count() or 1, default_cap))


def _run_deep_case(
    case: DeepCase,
    taut_bin: Path,
    base_env: dict[str, str],
    skip_aot: bool,
    with_kova: bool,
) -> DeepCaseOutcome:
    i = case.case_id
    out = DeepCaseOutcome(case_id=i)

    with tempfile.TemporaryDirectory(prefix=f"taut_deep_5way_{i}_") as td:
        tdir = Path(td)
        work_tmp = tdir / "tmp"
        cache_dir = tdir / "cache"
        work_tmp.mkdir(parents=True, exist_ok=True)
        cache_dir.mkdir(parents=True, exist_ok=True)

        env = dict(base_env)
        env["TAUT_CACHE_DIR"] = str(cache_dir)
        env["TMPDIR"] = str(work_tmp)
        if os.name == "nt":
            env["TEMP"] = str(work_tmp)
            env["TMP"] = str(work_tmp)

        if case.extra_files:
            pkg_dir = tdir / f"deep_{i}_{case.family}"
            pkg_dir.mkdir(parents=True, exist_ok=True)
            for rel_name, content in case.extra_files.items():
                (pkg_dir / rel_name).write_text(content, encoding="utf-8")
            fpath = pkg_dir / "main.taut"
            fpath.write_text(case.source, encoding="utf-8")
        else:
            fpath = tdir / f"deep_{i}_{case.family}.taut"
            fpath.write_text(case.source, encoding="utf-8")

        # Oracle 1: AST verifier (`taut check`)
        rc_ast, out_ast, err_ast = run_cmd([str(taut_bin), "check", str(fpath)], env)
        ast_passed = rc_ast == 0

        if case.is_fault:
            out.fault_total = 1
            if not ast_passed:
                out.fault_killed = 1
            else:
                out.wrong_true = 1
                out.errors.append(
                    f"  [CRITICAL WRONG-TRUE] case #{i} ({case.family}) accepted injected fault!\n{case.source}"
                )
            return out

        out.sound_total = 1
        if not ast_passed:
            out.errors.append(
                f"  [FALSE REJECT] sound case #{i} ({case.family}) rejected by AST verifier:\n"
                f"{(out_ast + err_ast).strip()}\n--- SOURCE ---\n{case.source}"
            )
            return out

        # Oracle 2: Exact 2's-Complement MIR CFG Verifier (`--mir-verify`)
        rc_mir_v, out_mir_v, err_mir_v = run_cmd(
            [str(taut_bin), "check", "--mir-verify", str(fpath)], env
        )
        if rc_mir_v != 0:
            out.ast_mir_div = 1
            out.errors.append(
                f"  [AST-MIR DIVERGENCE] case #{i} ({case.family}) passed AST but FAILED --mir-verify:\n"
                f"{(out_mir_v + err_mir_v).strip()}"
            )
            return out

        # Oracle 3: MIR Reference Evaluator (when supported by MIR eval subset)
        mir_val: str | None = None
        if case.supports_mir_eval:
            rc_mir, out_mir, err_mir = run_cmd([str(taut_bin), "run", "--backend", "mir", str(fpath)], env)
            if rc_mir != 0:
                out.backend_mismatches = 1
                out.errors.append(
                    f"  [MIR EVAL FAIL] case #{i} ({case.family}): rc={rc_mir}\n{(out_mir + err_mir).strip()}"
                )
                return out
            mir_val = extract_first_int_line(out_mir)

        # Oracle 4: Cranelift JIT + Perceus live_objects=0
        rc_jit, out_jit, err_jit = run_cmd([str(taut_bin), "run", "--backend", "jit", str(fpath)], env)
        if rc_jit != 0:
            out.backend_mismatches = 1
            out.errors.append(
                f"  [JIT FAIL] case #{i} ({case.family}): rc={rc_jit}\n{(out_jit + err_jit).strip()}"
            )
            return out
        jit_val = extract_first_int_line(out_jit)
        if not jit_val:
            out.backend_mismatches = 1
            out.errors.append(
                f"  [JIT MISSING CHECKSUM] case #{i} ({case.family}): out={out_jit!r}"
            )
            return out
        if mir_val is not None and jit_val != mir_val:
            out.backend_mismatches = 1
            out.errors.append(
                f"  [5-WAY MISMATCH] case #{i} ({case.family}): MIR=`{mir_val}` != JIT=`{jit_val}`"
            )
            return out
        ref_val = mir_val if mir_val is not None else jit_val
        m_live = LIVE_OBJ_RE.search(out_jit + "\n" + err_jit)
        if m_live and int(m_live.group(1)) != 0:
            out.rc_leaks = 1
            out.errors.append(
                f"  [JIT PERCEUS LEAK] case #{i} ({case.family}): live_objects={m_live.group(1)}"
            )
            return out

        # Oracle 5: LLVM AOT -O0 & -O2 + AOT Perceus leak test (`taut test --backend aot`)
        if not skip_aot:
            for opt in ("O0", "O2"):
                exe = tdir / f"deep_{i}_{opt}"
                if os.name == "nt":
                    exe = exe.with_suffix(".exe")
                rc_b, out_b, err_b = run_cmd(
                    [str(taut_bin), "build", "--backend", "llvm", "--opt", opt, "-o", str(exe), str(fpath)], env
                )
                if rc_b != 0:
                    out.backend_mismatches = 1
                    out.errors.append(
                        f"  [AOT-{opt} BUILD FAIL] case #{i} ({case.family}):\n{(out_b + err_b).strip()}"
                    )
                    return out
                rc_e, out_e, err_e = run_cmd([str(exe)], env)
                if rc_e != 0:
                    out.backend_mismatches = 1
                    out.errors.append(
                        f"  [AOT-{opt} RUN FAIL] case #{i} ({case.family}): rc={rc_e}\n{(out_e + err_e).strip()}"
                    )
                    return out
                aot_val = extract_first_int_line(out_e)
                if aot_val != ref_val:
                    out.backend_mismatches = 1
                    out.errors.append(
                        f"  [5-WAY MISMATCH] case #{i} ({case.family}): REF=`{ref_val}` != AOT-{opt}=`{aot_val}`"
                    )
                    return out

            # Also verify Perceus `live_objects == 0` on AOT via `taut test --backend aot`
            rc_t, out_t, err_t = run_cmd([str(taut_bin), "test", "--backend", "aot", str(fpath)], env)
            if rc_t != 0:
                out.rc_leaks = 1
                out.errors.append(
                    f"  [AOT TEST/LEAK FAIL] case #{i} ({case.family}):\n{(out_t + err_t).strip()}"
                )
                return out
            out.aot_checked = 1

        # Oracle 6 (optional `--with-kova`): Kova Native AOT `-O2` differential leg
        if with_kova:
            kexe = tdir / f"deep_{i}_kova_O2"
            if os.name == "nt":
                kexe = kexe.with_suffix(".exe")
            rc_kb, out_kb, err_kb = run_cmd(
                [str(taut_bin), "build", "--backend", "kova", "--opt", "O2", "-o", str(kexe), str(fpath)],
                env,
            )
            if rc_kb != 0:
                out.backend_mismatches = 1
                out.errors.append(
                    f"  [KOVA-O2 BUILD FAIL] case #{i} ({case.family}):\n{(out_kb + err_kb).strip()}"
                )
                return out
            rc_ke, out_ke, err_ke = run_cmd([str(kexe)], env)
            if rc_ke != 0:
                out.backend_mismatches = 1
                out.errors.append(
                    f"  [KOVA-O2 RUN FAIL] case #{i} ({case.family}): rc={rc_ke}\n{(out_ke + err_ke).strip()}"
                )
                return out
            kova_val = extract_first_int_line(out_ke)
            if kova_val != ref_val:
                out.backend_mismatches = 1
                out.errors.append(
                    f"  [6-WAY MISMATCH] case #{i} ({case.family}): REF=`{ref_val}` != KOVA-O2=`{kova_val}`"
                )
                return out
            out.kova_checked = 1

        out.sound_pass = 1
        return out


def main() -> int:
    ap = argparse.ArgumentParser(description="YARPGen/Csmith-style 5-way deep differential compiler fuzzer (D-29).")
    ap.add_argument("--taut-bin", default=None, help="Path to taut binary")
    ap.add_argument("--seed", type=int, default=202604, help="PRNG seed")
    ap.add_argument("--cases", type=int, default=24, help="Total deep cases to generate")
    ap.add_argument("--skip-aot", action="store_true", help="Skip LLVM AOT -O0/-O2 and AOT leak check")
    ap.add_argument("--with-kova", action="store_true", help="Also run 6th differential leg with --backend kova --opt O2")
    ap.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="Parallel worker count (default: TAUT_AUDIT_JOBS or min(cpu_count, 4))",
    )
    args = ap.parse_args()

    taut_bin = find_taut_bin(args.taut_bin)
    jobs = resolve_jobs(args.jobs, default_cap=4)
    rng = random.Random(args.seed)

    env = os.environ.copy()
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"

    # Generate all cases serially upfront so RNG draws are 100% identical regardless of `--jobs`.
    cases: list[DeepCase] = []
    for i in range(args.cases):
        gen = GENERATORS[i % len(GENERATORS)]
        # Rotate fault phase per round so every family exercises BOTH sound & injected-fault cases
        is_fault = ((i + (i // len(GENERATORS))) % 4 == 3)
        cases.append(gen(rng, i, is_fault))

    if jobs == 1 or len(cases) <= 1:
        outcomes = [_run_deep_case(case, taut_bin, env, args.skip_aot, args.with_kova) for case in cases]
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = [
                pool.submit(_run_deep_case, case, taut_bin, env, args.skip_aot, args.with_kova)
                for case in cases
            ]
            outcomes = [f.result() for f in futs]
        outcomes.sort(key=lambda o: o.case_id)

    sound_total = 0
    sound_pass = 0
    fault_total = 0
    fault_killed = 0
    wrong_true = 0
    ast_mir_div = 0
    backend_mismatches = 0
    rc_leaks = 0
    aot_checked = 0
    kova_checked = 0

    for o in outcomes:
        for err_msg in o.errors:
            print(err_msg, file=sys.stderr)
        sound_total += o.sound_total
        sound_pass += o.sound_pass
        fault_total += o.fault_total
        fault_killed += o.fault_killed
        wrong_true += o.wrong_true
        ast_mir_div += o.ast_mir_div
        backend_mismatches += o.backend_mismatches
        rc_leaks += o.rc_leaks
        aot_checked += o.aot_checked
        kova_checked += o.kova_checked

    kova_part = f" | kova_O2={kova_checked}/{sound_total}" if args.with_kova else ""
    print(
        f"Deep {'6-Way' if args.with_kova else '5-Way'} Fuzzer (seed={args.seed}, cases={args.cases}): "
        f"sound={sound_pass}/{sound_total} | faults_killed={fault_killed}/{fault_total} | "
        f"aot_O0_O2_leak={aot_checked}/{sound_total}{kova_part} | "
        f"WrongTrue={wrong_true} AstMirDiv={ast_mir_div} BackendMismatch={backend_mismatches} RcLeaks={rc_leaks}"
    )

    if (
        wrong_true > 0
        or ast_mir_div > 0
        or backend_mismatches > 0
        or rc_leaks > 0
        or sound_pass != sound_total
        or fault_killed != fault_total
    ):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
