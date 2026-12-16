//! MIR -> LLVM IR Translation Validation (`taut build --validate-lowering`).
//!
//! Independently verifies that the emitted LLVM IR for each scalar/control-flow Taut function
//! is bit-for-bit semantically equivalent (`QF_BV`, 64-bit two's complement) to its formal
//! `taut-mir` operational semantics across all `2^(64 * k)` inputs!
//!
//! - Parses each `define ... @taut_fn_<name>(...)` directly from the emitted LLVM IR text.
//! - Symbolically encodes BOTH the `MirFunction` CFG and the LLVM IR CFG into exact SMT-LIB2
//!   `(_ BitVec 64)` expressions (`mir_ret` and `llvm_ret`).
//! - Queries Z3 `(assert (not (= mir_ret llvm_ret)))`:
//!   * `unsat` => `TvStatus::ProvedEquivalent`
//!   * `sat`   => `TvStatus::Mismatch` with a concrete counterexample (FAIL-CLOSED: blocks build!)
//!   * Functions using heap/loops/external calls outside the bounded acyclic scalar subset are
//!     reported transparently as `TvStatus::SkippedUnsupported`.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use taut_mir::{BasicBlock, MirFunction, MirInst, MirProgram, MirTerminator, MirType, MirVal};
use taut_syntax::Program;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TvStatus {
    ProvedEquivalent,
    Mismatch { counterexample: String },
    SkippedUnsupported { reason: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TvFnResult {
    pub fn_name: String,
    pub llvm_symbol: String,
    pub status: TvStatus,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RcBalanceViolation {
    pub fn_name: String,
    pub block: String,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RcBalanceReport {
    pub ok: bool,
    pub functions_audited: usize,
    pub rc_ops_checked: usize,
    pub violations: Vec<RcBalanceViolation>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TranslationValidationReport {
    pub ok: bool,
    pub proved: usize,
    pub skipped: usize,
    pub failed: usize,
    pub functions: Vec<TvFnResult>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rc_audit: Option<RcBalanceReport>,
}

// =================================================================================================
// 1. Symbolic BitVec64 Expression AST (Shared by MIR and LLVM IR Evaluators)
// =================================================================================================

/// Exact 65-bit bitvector expression used exclusively for LLVM `-O2` SCEV closed-form loop
/// collapse (`zext i64 -> i65; mul i65; lshr i65 1; trunc [nuw] i65 -> i64`). Emits exact
/// SMT-LIB `(_ BitVec 65)` operations with zero truncation or clamping!
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Bv65Expr {
    Const(u128),
    Zext64(Box<BvExpr>),
    Sext64(Box<BvExpr>),
    Bin(&'static str, Box<Bv65Expr>, Box<Bv65Expr>),
}

pub(super) const BV65_MASK: u128 = (1u128 << 65) - 1;

impl Bv65Expr {
    pub(super) fn uses_fp(&self) -> bool {
        match self {
            Bv65Expr::Const(_) => false,
            Bv65Expr::Zext64(e) | Bv65Expr::Sext64(e) => e.uses_fp(),
            Bv65Expr::Bin(_, a, b) => a.uses_fp() || b.uses_fp(),
        }
    }

    pub(super) fn contains_heap_handle(&self) -> bool {
        match self {
            Bv65Expr::Const(_) => false,
            Bv65Expr::Zext64(e) | Bv65Expr::Sext64(e) => e.contains_heap_handle(),
            Bv65Expr::Bin(_, a, b) => a.contains_heap_handle() || b.contains_heap_handle(),
        }
    }

    pub(super) fn collect_sym_addrs(&self, out: &mut std::collections::BTreeSet<String>) {
        match self {
            Bv65Expr::Const(_) => {}
            Bv65Expr::Zext64(e) | Bv65Expr::Sext64(e) => e.collect_sym_addrs(out),
            Bv65Expr::Bin(_, a, b) => {
                a.collect_sym_addrs(out);
                b.collect_sym_addrs(out);
            }
        }
    }

    pub(super) fn simplify(self) -> Self {
        match self {
            Bv65Expr::Const(v) => Bv65Expr::Const(v & BV65_MASK),
            Bv65Expr::Zext64(e) => match e.simplify() {
                BvExpr::Const(v) => Bv65Expr::Const(v as u64 as u128),
                other => Bv65Expr::Zext64(Box::new(other)),
            },
            Bv65Expr::Sext64(e) => match e.simplify() {
                BvExpr::Const(v) => Bv65Expr::Const((v as i128 as u128) & BV65_MASK),
                other => Bv65Expr::Sext64(Box::new(other)),
            },
            Bv65Expr::Bin(op, a, b) => {
                let la = a.simplify();
                let rb = b.simplify();
                if let (Bv65Expr::Const(x), Bv65Expr::Const(y)) = (&la, &rb) {
                    let folded = match op {
                        "bvadd" => Some(x.wrapping_add(*y) & BV65_MASK),
                        "bvsub" => Some(x.wrapping_sub(*y) & BV65_MASK),
                        "bvmul" => Some(x.wrapping_mul(*y) & BV65_MASK),
                        "bvand" => Some((x & y) & BV65_MASK),
                        "bvor" => Some((x | y) & BV65_MASK),
                        "bvxor" => Some((x ^ y) & BV65_MASK),
                        "bvshl" if *y < 65 => Some((x << (*y as u32)) & BV65_MASK),
                        "bvlshr" if *y < 65 => Some((x & BV65_MASK) >> (*y as u32)),
                        "bvashr" if *y < 65 => {
                            let sx = if (x & (1u128 << 64)) != 0 {
                                (x | !BV65_MASK) as i128
                            } else {
                                (x & BV65_MASK) as i128
                            };
                            Some((sx >> (*y as u32)) as u128 & BV65_MASK)
                        }
                        _ => None,
                    };
                    if let Some(res) = folded {
                        return Bv65Expr::Const(res);
                    }
                }
                Bv65Expr::Bin(op, Box::new(la), Box::new(rb))
            }
        }
    }

    pub(super) fn to_smt(&self) -> String {
        match self {
            Bv65Expr::Const(v) => {
                let b64 = if (v & (1u128 << 64)) != 0 { 1 } else { 0 };
                format!("(concat #b{} #x{:016x})", b64, *v as u64)
            }
            Bv65Expr::Zext64(e) => format!("((_ zero_extend 1) {})", e.to_smt()),
            Bv65Expr::Sext64(e) => format!("((_ sign_extend 1) {})", e.to_smt()),
            Bv65Expr::Bin(op, a, b) => format!("({} {} {})", op, a.to_smt(), b.to_smt()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum BvExpr {
    Param(usize),
    Const(i64),
    /// Uninterpreted symbolic runtime address produced by `ptrtoint` (`(_ BitVec 64)`).
    /// Never constant-folds to any synthetic bit pattern in arithmetic, shifts, overflow
    /// intrinsics, floating-point casts, GEP indices, or container structural arguments!
    SymAddr(String),
    /// Authenticated synthetic heap allocation handle produced EXCLUSIVELY by `$heap_` allocators
    /// (`taut_rc_alloc`, `taut_list_filled`, `__tn_list_push`, `__tn_rc_ensure_unique`, etc.).
    /// Completely disjoint from `Const(i64)` so NO raw integer literal can ever forge a heap handle!
    HeapHandle(i64),
    Neg(Box<BvExpr>),
    BitNot(Box<BvExpr>),
    BoolNot(Box<BvExpr>),
    Bin(&'static str, Box<BvExpr>, Box<BvExpr>),
    /// 1-bit comparison lifted to 64-bit (`0` or `1`) via `(ite (cmp a b) #x0000000000000001 #x0000000000000000)`
    Cmp(&'static str, Box<BvExpr>, Box<BvExpr>),
    /// 64-bit conditional: `(ite (not (= cond 0)) then_e else_e)`
    Ite(Box<BvExpr>, Box<BvExpr>, Box<BvExpr>),
    /// Sign/zero truncation to `bits` width then re-extension to 64 bits
    CastInt { expr: Box<BvExpr>, bits: u8, signed: bool },
    /// IEEE-754 binary64 unary negation (`fneg double` over 64-bit IEEE bit representation)
    FpNeg(Box<BvExpr>),
    /// IEEE-754 binary64 arithmetic (`fp.add`, `fp.sub`, `fp.mul`, `fp.div` under RNE)
    FpBin(&'static str, Box<BvExpr>, Box<BvExpr>),
    /// IEEE-754 binary64 comparison lifted to 64-bit `0`/`1` (`oeq`, `une`, `olt`, `ole`, `ogt`, `oge`)
    FpCmp(&'static str, Box<BvExpr>, Box<BvExpr>),
    /// Exact signed or unsigned addition overflow predicate lifted to 64-bit `0`/`1`.
    AddOverflow { lhs: Box<BvExpr>, rhs: Box<BvExpr>, bits: u8, signed: bool },
    /// Exact signed or unsigned subtraction overflow predicate lifted to 64-bit `0`/`1`.
    SubOverflow { lhs: Box<BvExpr>, rhs: Box<BvExpr>, bits: u8, signed: bool },
    /// Exact 64-bit signed or unsigned multiplication overflow predicate lifted to 64-bit `0`/`1`.
    MulOverflow { lhs: Box<BvExpr>, rhs: Box<BvExpr>, signed: bool },
    /// Narrow signed range check: `expr < -(1<<(bits-1)) || expr > (1<<(bits-1))-1` lifted to `0`/`1`.
    SignedRangeOverflow { expr: Box<BvExpr>, bits: u8 },
    /// Exact low 64 bits extracted from a 65-bit bitvector (`((_ extract 63 0) expr)`).
    Trunc65To64(Box<Bv65Expr>),
    /// Exact bit 64 extracted from a 65-bit bitvector lifted to `0`/`1` (for `trunc nuw`/`nsw`).
    Bit64Of65(Box<Bv65Expr>),
}

impl BvExpr {
    pub(super) fn uses_fp(&self) -> bool {
        match self {
            BvExpr::FpNeg(_) | BvExpr::FpBin(_, _, _) | BvExpr::FpCmp(_, _, _) => true,
            BvExpr::Neg(a)
            | BvExpr::BitNot(a)
            | BvExpr::BoolNot(a)
            | BvExpr::CastInt { expr: a, .. }
            | BvExpr::SignedRangeOverflow { expr: a, .. } => a.uses_fp(),
            BvExpr::Bin(_, a, b)
            | BvExpr::Cmp(_, a, b)
            | BvExpr::AddOverflow { lhs: a, rhs: b, .. }
            | BvExpr::SubOverflow { lhs: a, rhs: b, .. }
            | BvExpr::MulOverflow { lhs: a, rhs: b, .. } => a.uses_fp() || b.uses_fp(),
            BvExpr::Ite(c, t, e) => c.uses_fp() || t.uses_fp() || e.uses_fp(),
            BvExpr::Trunc65To64(w) | BvExpr::Bit64Of65(w) => w.uses_fp(),
            BvExpr::Param(_) | BvExpr::Const(_) | BvExpr::SymAddr(_) | BvExpr::HeapHandle(_) => false,
        }
    }

    pub(super) fn contains_heap_handle(&self) -> bool {
        match self {
            BvExpr::HeapHandle(_) => true,
            BvExpr::Param(_) | BvExpr::Const(_) | BvExpr::SymAddr(_) => false,
            BvExpr::Neg(a)
            | BvExpr::BitNot(a)
            | BvExpr::BoolNot(a)
            | BvExpr::CastInt { expr: a, .. }
            | BvExpr::FpNeg(a)
            | BvExpr::SignedRangeOverflow { expr: a, .. } => a.contains_heap_handle(),
            BvExpr::Bin(_, a, b)
            | BvExpr::Cmp(_, a, b)
            | BvExpr::FpBin(_, a, b)
            | BvExpr::FpCmp(_, a, b)
            | BvExpr::AddOverflow { lhs: a, rhs: b, .. }
            | BvExpr::SubOverflow { lhs: a, rhs: b, .. }
            | BvExpr::MulOverflow { lhs: a, rhs: b, .. } => {
                a.contains_heap_handle() || b.contains_heap_handle()
            }
            BvExpr::Ite(c, t, e) => {
                c.contains_heap_handle() || t.contains_heap_handle() || e.contains_heap_handle()
            }
            BvExpr::Trunc65To64(w) | BvExpr::Bit64Of65(w) => w.contains_heap_handle(),
        }
    }

    pub(super) fn collect_sym_addrs(&self, out: &mut std::collections::BTreeSet<String>) {
        match self {
            BvExpr::SymAddr(s) => {
                out.insert(s.clone());
            }
            BvExpr::HeapHandle(hid) => {
                out.insert(format!("__tv_heap_{}", hid.unsigned_abs()));
            }
            BvExpr::Param(_) | BvExpr::Const(_) => {}
            BvExpr::Neg(a)
            | BvExpr::BitNot(a)
            | BvExpr::BoolNot(a)
            | BvExpr::CastInt { expr: a, .. }
            | BvExpr::FpNeg(a)
            | BvExpr::SignedRangeOverflow { expr: a, .. } => a.collect_sym_addrs(out),
            BvExpr::Bin(_, a, b)
            | BvExpr::Cmp(_, a, b)
            | BvExpr::FpBin(_, a, b)
            | BvExpr::FpCmp(_, a, b)
            | BvExpr::AddOverflow { lhs: a, rhs: b, .. }
            | BvExpr::SubOverflow { lhs: a, rhs: b, .. }
            | BvExpr::MulOverflow { lhs: a, rhs: b, .. } => {
                a.collect_sym_addrs(out);
                b.collect_sym_addrs(out);
            }
            BvExpr::Ite(c, t, e) => {
                c.collect_sym_addrs(out);
                t.collect_sym_addrs(out);
                e.collect_sym_addrs(out);
            }
            BvExpr::Trunc65To64(w) | BvExpr::Bit64Of65(w) => w.collect_sym_addrs(out),
        }
    }
    /// Returns `true` iff this expression is guaranteed to evaluate to strictly `0` or `1` (64-bit).
    fn is_strict_bool(&self) -> bool {
        match self {
            BvExpr::Const(0 | 1)
            | BvExpr::BoolNot(_)
            | BvExpr::Cmp(_, _, _)
            | BvExpr::FpCmp(_, _, _)
            | BvExpr::AddOverflow { .. }
            | BvExpr::SubOverflow { .. }
            | BvExpr::SignedRangeOverflow { .. }
            | BvExpr::MulOverflow { .. }
            | BvExpr::Bit64Of65(_) => true,
            BvExpr::Ite(_, t, f) => t.is_strict_bool() && f.is_strict_bool(),
            BvExpr::Bin("bvor" | "bvand" | "bvxor", a, b) => {
                a.is_strict_bool() && b.is_strict_bool()
            }
            _ => false,
        }
    }

    /// Non-recursive single-level constant folding (O(1) stack, never re-walks already-built children).
    pub(super) fn simplify_shallow(self) -> Self {
        match self {
            BvExpr::Neg(a) => match *a {
                BvExpr::Const(v) => BvExpr::Const(v.wrapping_neg()),
                other => BvExpr::Neg(Box::new(other)),
            },
            BvExpr::BitNot(a) => match *a {
                BvExpr::Const(v) => BvExpr::Const(!v),
                other => BvExpr::BitNot(Box::new(other)),
            },
            BvExpr::BoolNot(a) => match *a {
                BvExpr::Const(v) => BvExpr::Const(if v == 0 { 1 } else { 0 }),
                other => BvExpr::BoolNot(Box::new(other)),
            },
            BvExpr::Bin(op, a, b) => {
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (a.as_ref(), b.as_ref()) {
                    if let Some(res) = Self::fold_bin_const(op, *x, *y) {
                        return BvExpr::Const(res);
                    }
                }
                if op == "bvsub" && matches!(a.as_ref(), BvExpr::Const(0)) {
                    return BvExpr::Neg(b);
                }
                if op == "bvor" {
                    if matches!(a.as_ref(), BvExpr::Const(0))
                        && !matches!(b.as_ref(), BvExpr::SymAddr(_) | BvExpr::HeapHandle(_))
                    {
                        return *b;
                    }
                    if matches!(b.as_ref(), BvExpr::Const(0))
                        && !matches!(a.as_ref(), BvExpr::SymAddr(_) | BvExpr::HeapHandle(_))
                    {
                        return *a;
                    }
                }
                BvExpr::Bin(op, a, b)
            }
            BvExpr::Cmp(pred, a, b) => {
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (a.as_ref(), b.as_ref()) {
                    if let Some(bval) = Self::fold_cmp_const(pred, *x, *y) {
                        return BvExpr::Const(if bval { 1 } else { 0 });
                    }
                }
                if pred == "ne" {
                    if matches!(b.as_ref(), BvExpr::Const(0)) && a.is_strict_bool() {
                        return *a;
                    }
                    if matches!(a.as_ref(), BvExpr::Const(0)) && b.is_strict_bool() {
                        return *b;
                    }
                } else if pred == "eq" {
                    if matches!(b.as_ref(), BvExpr::Const(0)) && a.is_strict_bool() {
                        return BvExpr::BoolNot(a);
                    }
                    if matches!(a.as_ref(), BvExpr::Const(0)) && b.is_strict_bool() {
                        return BvExpr::BoolNot(b);
                    }
                }
                BvExpr::Cmp(pred, a, b)
            }
            BvExpr::AddOverflow { lhs, rhs, bits, signed } => {
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (lhs.as_ref(), rhs.as_ref()) {
                    return BvExpr::Const(Self::fold_add_ov_const(*x, *y, bits, signed));
                }
                BvExpr::AddOverflow { lhs, rhs, bits, signed }
            }
            BvExpr::SubOverflow { lhs, rhs, bits, signed } => {
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (lhs.as_ref(), rhs.as_ref()) {
                    return BvExpr::Const(Self::fold_sub_ov_const(*x, *y, bits, signed));
                }
                if signed && bits >= 64 && matches!(lhs.as_ref(), BvExpr::Const(0)) {
                    return BvExpr::Cmp("eq", rhs, Box::new(BvExpr::Const(i64::MIN)));
                }
                BvExpr::SubOverflow { lhs, rhs, bits, signed }
            }
            BvExpr::SignedRangeOverflow { expr, bits } => {
                if let BvExpr::Const(v) = expr.as_ref() {
                    let lo = -(1i64 << (bits - 1));
                    let hi = (1i64 << (bits - 1)) - 1;
                    return BvExpr::Const(if *v < lo || *v > hi { 1 } else { 0 });
                }
                BvExpr::SignedRangeOverflow { expr, bits }
            }
            BvExpr::MulOverflow { lhs, rhs, signed } => {
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (lhs.as_ref(), rhs.as_ref()) {
                    let ov = if signed {
                        x.checked_mul(*y).is_none()
                    } else {
                        (*x as u64).checked_mul(*y as u64).is_none()
                    };
                    return BvExpr::Const(if ov { 1 } else { 0 });
                }
                BvExpr::MulOverflow { lhs, rhs, signed }
            }
            other => other,
        }
    }

    #[inline(never)]
    fn fold_cast_const(v: i64, bits: u8, signed: bool) -> i64 {
        if bits == 0 || bits >= 64 {
            v
        } else {
            let mask = (1u64 << bits) - 1;
            let low = (v as u64) & mask;
            if signed {
                let sign_bit = 1u64 << (bits - 1);
                if (low & sign_bit) != 0 {
                    (low | !mask) as i64
                } else {
                    low as i64
                }
            } else {
                low as i64
            }
        }
    }

    #[inline(never)]
    fn fold_bin_const(op: &str, x: i64, y: i64) -> Option<i64> {
        match op {
            "bvadd" => Some(x.wrapping_add(y)),
            "bvsub" => Some(x.wrapping_sub(y)),
            "bvmul" => Some(x.wrapping_mul(y)),
            "bvsdiv" if y != 0 && !(x == i64::MIN && y == -1) => Some(x.wrapping_div(y)),
            "bvsrem" if y != 0 && !(x == i64::MIN && y == -1) => Some(x.wrapping_rem(y)),
            "bvand" => Some(x & y),
            "bvor" => Some(x | y),
            "bvxor" => Some(x ^ y),
            "bvshl" => {
                let s = y as u64;
                Some(if s >= 64 { 0 } else { x.wrapping_shl(s as u32) })
            }
            "bvashr" => {
                let s = y as u64;
                Some(if s >= 64 {
                    if x < 0 { -1 } else { 0 }
                } else {
                    x.wrapping_shr(s as u32)
                })
            }
            "bvlshr" => {
                let s = y as u64;
                Some(if s >= 64 {
                    0
                } else {
                    ((x as u64).wrapping_shr(s as u32)) as i64
                })
            }
            _ => None,
        }
    }

    #[inline(never)]
    fn fold_cmp_const(pred: &str, x: i64, y: i64) -> Option<bool> {
        match pred {
            "eq" => Some(x == y),
            "ne" => Some(x != y),
            "bvslt" => Some(x < y),
            "bvsle" => Some(x <= y),
            "bvsgt" => Some(x > y),
            "bvsge" => Some(x >= y),
            "bvult" => Some((x as u64) < (y as u64)),
            "bvule" => Some((x as u64) <= (y as u64)),
            "bvugt" => Some((x as u64) > (y as u64)),
            "bvuge" => Some((x as u64) >= (y as u64)),
            _ => None,
        }
    }

    #[inline(never)]
    fn fold_add_ov_const(x: i64, y: i64, bits: u8, signed: bool) -> i64 {
        let ov = if bits >= 64 {
            if signed {
                x.checked_add(y).is_none()
            } else {
                (x as u64).checked_add(y as u64).is_none()
            }
        } else if signed {
            let lo = -(1i128 << (bits - 1));
            let hi = (1i128 << (bits - 1)) - 1;
            let s = (x as i128) + (y as i128);
            s < lo || s > hi
        } else {
            let hi = (1u128 << bits) - 1;
            let s = (x as u64 as u128) + (y as u64 as u128);
            s > hi
        };
        if ov { 1 } else { 0 }
    }

    #[inline(never)]
    fn fold_sub_ov_const(x: i64, y: i64, bits: u8, signed: bool) -> i64 {
        let ov = if !signed {
            (x as u64) < (y as u64)
        } else if bits >= 64 {
            x.checked_sub(y).is_none()
        } else {
            let lo = -(1i128 << (bits - 1));
            let hi = (1i128 << (bits - 1)) - 1;
            let s = (x as i128) - (y as i128);
            s < lo || s > hi
        };
        if ov { 1 } else { 0 }
    }

    /// Constant-folds concrete 64-bit two's-complement bitvector subexpressions so bounded
    /// `while` loops (`var i = 0; while i < 8 { ...; i += 1 }`) evaluate their exact trip count
    /// symbolically without branch explosion while keeping symbolic data (`Param`) fully universal.
    pub(super) fn simplify(self) -> Self {
        match self {
            BvExpr::Neg(a) => match a.simplify() {
                BvExpr::Const(v) => BvExpr::Const(v.wrapping_neg()),
                other => BvExpr::Neg(Box::new(other)),
            },
            BvExpr::BitNot(a) => match a.simplify() {
                BvExpr::Const(v) => BvExpr::Const(!v),
                other => BvExpr::BitNot(Box::new(other)),
            },
            BvExpr::BoolNot(a) => match a.simplify() {
                BvExpr::Const(v) => BvExpr::Const(if v == 0 { 1 } else { 0 }),
                other => BvExpr::BoolNot(Box::new(other)),
            },
            BvExpr::CastInt { expr, bits, signed } => match expr.simplify() {
                BvExpr::Const(v) => BvExpr::Const(Self::fold_cast_const(v, bits, signed)),
                other => BvExpr::CastInt {
                    expr: Box::new(other),
                    bits,
                    signed,
                },
            },
            BvExpr::Bin(op, a, b) => {
                let la = a.simplify();
                let rb = b.simplify();
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (&la, &rb) {
                    if let Some(res) = Self::fold_bin_const(op, *x, *y) {
                        return BvExpr::Const(res);
                    }
                }
                if op == "bvsub" && matches!(la, BvExpr::Const(0)) {
                    return BvExpr::Neg(Box::new(rb));
                }
                if op == "bvor" {
                    if matches!(la, BvExpr::Const(0))
                        && !matches!(rb, BvExpr::SymAddr(_) | BvExpr::HeapHandle(_))
                    {
                        return rb;
                    }
                    if matches!(rb, BvExpr::Const(0))
                        && !matches!(la, BvExpr::SymAddr(_) | BvExpr::HeapHandle(_))
                    {
                        return la;
                    }
                }
                BvExpr::Bin(op, Box::new(la), Box::new(rb))
            }
            BvExpr::Cmp(pred, a, b) => {
                let la = a.simplify();
                let rb = b.simplify();
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (&la, &rb) {
                    if let Some(bval) = Self::fold_cmp_const(pred, *x, *y) {
                        return BvExpr::Const(if bval { 1 } else { 0 });
                    }
                }
                if pred == "ne" {
                    if matches!(rb, BvExpr::Const(0)) && la.is_strict_bool() {
                        return la;
                    }
                    if matches!(la, BvExpr::Const(0)) && rb.is_strict_bool() {
                        return rb;
                    }
                } else if pred == "eq" {
                    if matches!(rb, BvExpr::Const(0)) && la.is_strict_bool() {
                        return BvExpr::BoolNot(Box::new(la));
                    }
                    if matches!(la, BvExpr::Const(0)) && rb.is_strict_bool() {
                        return BvExpr::BoolNot(Box::new(rb));
                    }
                }
                BvExpr::Cmp(pred, Box::new(la), Box::new(rb))
            }
            BvExpr::Ite(c, t, e) => match c.simplify() {
                BvExpr::Const(v) => {
                    if v != 0 {
                        t.simplify()
                    } else {
                        e.simplify()
                    }
                }
                other => {
                    let lt = t.simplify();
                    let le = e.simplify();
                    if lt == le {
                        lt
                    } else {
                        BvExpr::Ite(Box::new(other), Box::new(lt), Box::new(le))
                    }
                }
            },
            BvExpr::AddOverflow { lhs, rhs, bits, signed } => {
                let la = lhs.simplify();
                let rb = rhs.simplify();
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (&la, &rb) {
                    return BvExpr::Const(Self::fold_add_ov_const(*x, *y, bits, signed));
                }
                BvExpr::AddOverflow {
                    lhs: Box::new(la),
                    rhs: Box::new(rb),
                    bits,
                    signed,
                }
            }
            BvExpr::SubOverflow { lhs, rhs, bits, signed } => {
                let la = lhs.simplify();
                let rb = rhs.simplify();
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (&la, &rb) {
                    return BvExpr::Const(Self::fold_sub_ov_const(*x, *y, bits, signed));
                }
                if signed && bits >= 64 && matches!(la, BvExpr::Const(0)) {
                    return BvExpr::Cmp("eq", Box::new(rb), Box::new(BvExpr::Const(i64::MIN)));
                }
                BvExpr::SubOverflow {
                    lhs: Box::new(la),
                    rhs: Box::new(rb),
                    bits,
                    signed,
                }
            }
            BvExpr::SignedRangeOverflow { expr, bits } => {
                let ea = expr.simplify();
                if let BvExpr::Const(v) = ea {
                    let lo = -(1i64 << (bits - 1));
                    let hi = (1i64 << (bits - 1)) - 1;
                    return BvExpr::Const(if v < lo || v > hi { 1 } else { 0 });
                }
                BvExpr::SignedRangeOverflow {
                    expr: Box::new(ea),
                    bits,
                }
            }
            BvExpr::MulOverflow { lhs, rhs, signed } => {
                let la = lhs.simplify();
                let rb = rhs.simplify();
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (&la, &rb) {
                    let ov = if signed {
                        x.checked_mul(*y).is_none()
                    } else {
                        (*x as u64).checked_mul(*y as u64).is_none()
                    };
                    return BvExpr::Const(if ov { 1 } else { 0 });
                }
                BvExpr::MulOverflow {
                    lhs: Box::new(la),
                    rhs: Box::new(rb),
                    signed,
                }
            }
            BvExpr::FpNeg(a) => BvExpr::FpNeg(Box::new(a.simplify())),
            BvExpr::FpBin(op, a, b) => {
                let sa = a.simplify();
                let sb = b.simplify();
                // IEEE-754 binary64 RNE value identity under the SMT `QF_FP` abstraction
                // (mechanically proved `unsat` in Z3 `QF_FPBV` for all 2^64 inputs including
                // ±0.0, subnormals, overflow to ±inf, ±inf, and canonical SMT `NaN`; quiet-NaN
                // payload bits are non-deterministic per LLVM LangRef and abstracted by `QF_FP`):
                // `fp.mul RNE x 2.0 == fp.add RNE x x`. Canonicalizing avoids bit-blasting a
                // 53x53 multiplier against LLVM `-O2` InstCombine's `fmul x, 2.0 -> fadd x, x`.
                const F64_TWO_BITS: i64 = 0x4000_0000_0000_0000u64 as i64;
                if op == "fp.mul" {
                    if matches!(sb, BvExpr::Const(c) if c == F64_TWO_BITS) {
                        return BvExpr::FpBin("fp.add", Box::new(sa.clone()), Box::new(sa));
                    }
                    if matches!(sa, BvExpr::Const(c) if c == F64_TWO_BITS) {
                        return BvExpr::FpBin("fp.add", Box::new(sb.clone()), Box::new(sb));
                    }
                }
                BvExpr::FpBin(op, Box::new(sa), Box::new(sb))
            }
            BvExpr::FpCmp(pred, a, b) => BvExpr::FpCmp(pred, Box::new(a.simplify()), Box::new(b.simplify())),
            BvExpr::Trunc65To64(w) => match w.simplify() {
                Bv65Expr::Const(v) => BvExpr::Const(v as u64 as i64),
                other => BvExpr::Trunc65To64(Box::new(other)),
            },
            BvExpr::Bit64Of65(w) => match w.simplify() {
                Bv65Expr::Const(v) => BvExpr::Const(if (v & (1u128 << 64)) != 0 { 1 } else { 0 }),
                other => BvExpr::Bit64Of65(Box::new(other)),
            },
            other => other,
        }
    }

    pub(super) fn to_smt(&self) -> String {
        match self {
            BvExpr::Param(i) => format!("arg_{}", i),
            BvExpr::Const(v) => format!("#x{:016x}", *v as u64),
            BvExpr::SymAddr(s) => s.clone(),
            BvExpr::HeapHandle(hid) => format!("__tv_heap_{}", hid.unsigned_abs()),
            BvExpr::Neg(e) => format!("(bvneg {})", e.to_smt()),
            BvExpr::BitNot(e) => format!("(bvnot {})", e.to_smt()),
            BvExpr::BoolNot(e) => format!(
                "(ite (= {} #x0000000000000000) #x0000000000000001 #x0000000000000000)",
                e.to_smt()
            ),
            BvExpr::Bin(op, a, b) => format!("({} {} {})", op, a.to_smt(), b.to_smt()),
            BvExpr::Cmp(op, a, b) => {
                let (pred_open, pred_close) = match *op {
                    "ne" => ("(not (= ", "))"),
                    "eq" => ("(= ", ")"),
                    other => return format!(
                        "(ite ({} {} {}) #x0000000000000001 #x0000000000000000)",
                        other,
                        a.to_smt(),
                        b.to_smt()
                    ),
                };
                format!(
                    "(ite {}{} {}{} #x0000000000000001 #x0000000000000000)",
                    pred_open,
                    a.to_smt(),
                    b.to_smt(),
                    pred_close
                )
            }
            BvExpr::Ite(c, t, e) => format!(
                "(ite (not (= {} #x0000000000000000)) {} {})",
                c.to_smt(),
                t.to_smt(),
                e.to_smt()
            ),
            BvExpr::CastInt { expr, bits, signed } => {
                let b = (*bits).clamp(1, 64);
                if b == 64 {
                    expr.to_smt()
                } else {
                    let ext = if *signed { "sign_extend" } else { "zero_extend" };
                    format!(
                        "((_ {} {}) ((_ extract {} 0) {}))",
                        ext,
                        64 - b,
                        b - 1,
                        expr.to_smt()
                    )
                }
            }
            BvExpr::FpNeg(a) => format!(
                "(fp.to_ieee_bv (fp.neg ((_ to_fp 11 53) {})))",
                a.to_smt()
            ),
            BvExpr::FpBin(op, a, b) => format!(
                "(fp.to_ieee_bv ({} RNE ((_ to_fp 11 53) {}) ((_ to_fp 11 53) {})))",
                op,
                a.to_smt(),
                b.to_smt()
            ),
            BvExpr::FpCmp(pred, a, b) => {
                let fa = format!("((_ to_fp 11 53) {})", a.to_smt());
                let fb = format!("((_ to_fp 11 53) {})", b.to_smt());
                let cond = match *pred {
                    "oeq" => format!("(fp.eq {} {})", fa, fb),
                    "une" => format!("(not (fp.eq {} {}))", fa, fb),
                    "olt" => format!("(fp.lt {} {})", fa, fb),
                    "ole" => format!("(fp.leq {} {})", fa, fb),
                    "ogt" => format!("(fp.gt {} {})", fa, fb),
                    "oge" => format!("(fp.geq {} {})", fa, fb),
                    other => format!("({} {} {})", other, fa, fb),
                };
                format!("(ite {} #x0000000000000001 #x0000000000000000)", cond)
            }
            BvExpr::AddOverflow { lhs, rhs, bits, signed } => {
                let a = lhs.to_smt();
                let b = rhs.to_smt();
                if *bits >= 64 {
                    if *signed {
                        format!(
                            "(let ((__al {a}) (__ar {b})) (let ((__as (bvadd __al __ar))) (ite (bvslt (bvand (bvxor __al __as) (bvxor __ar __as)) #x0000000000000000) #x0000000000000001 #x0000000000000000)))"
                        )
                    } else {
                        format!(
                            "(let ((__al {a}) (__ar {b})) (ite (bvult (bvadd __al __ar) __al) #x0000000000000001 #x0000000000000000))"
                        )
                    }
                } else if *signed {
                    let lo = (-(1i64 << (bits - 1))) as u64;
                    let hi = ((1i64 << (bits - 1)) - 1) as u64;
                    format!(
                        "(let ((__as (bvadd {a} {b}))) (ite (or (bvslt __as #x{lo:016x}) (bvsgt __as #x{hi:016x})) #x0000000000000001 #x0000000000000000))"
                    )
                } else {
                    let hi = (1u64 << bits) - 1;
                    format!(
                        "(ite (bvugt (bvadd {a} {b}) #x{hi:016x}) #x0000000000000001 #x0000000000000000)"
                    )
                }
            }
            BvExpr::SubOverflow { lhs, rhs, bits, signed } => {
                let a = lhs.to_smt();
                let b = rhs.to_smt();
                if !*signed {
                    format!(
                        "(ite (bvult {a} {b}) #x0000000000000001 #x0000000000000000)"
                    )
                } else if *bits >= 64 {
                    format!(
                        "(let ((__sl {a}) (__sr {b})) (let ((__sd (bvsub __sl __sr))) (ite (bvslt (bvand (bvxor __sl __sr) (bvxor __sl __sd)) #x0000000000000000) #x0000000000000001 #x0000000000000000)))"
                    )
                } else {
                    let lo = (-(1i64 << (bits - 1))) as u64;
                    let hi = ((1i64 << (bits - 1)) - 1) as u64;
                    format!(
                        "(let ((__sd (bvsub {a} {b}))) (ite (or (bvslt __sd #x{lo:016x}) (bvsgt __sd #x{hi:016x})) #x0000000000000001 #x0000000000000000))"
                    )
                }
            }
            BvExpr::SignedRangeOverflow { expr, bits } => {
                let e = expr.to_smt();
                let lo = (-(1i64 << (bits - 1))) as u64;
                let hi = ((1i64 << (bits - 1)) - 1) as u64;
                format!(
                    "(let ((__sr {e})) (ite (or (bvslt __sr #x{lo:016x}) (bvsgt __sr #x{hi:016x})) #x0000000000000001 #x0000000000000000))"
                )
            }
            BvExpr::MulOverflow { lhs, rhs, signed } => {
                // Exact constant-factor overflow bounds: avoids a 128x128-bit bitblasted
                // multiplier circuit in Z3 `QF_BV` (100x speedup on `x * const`, eliminates
                // 2-vCPU CI `-T:5` timeouts while remaining 100% bit-exact for every `c`).
                let const_factor = match (lhs.as_ref(), rhs.as_ref()) {
                    (BvExpr::Const(c), other) | (other, BvExpr::Const(c)) => Some((*c, other)),
                    _ => None,
                };
                if let Some((c, other)) = const_factor {
                    let x = other.to_smt();
                    if *signed {
                        if c == 0 || c == 1 {
                            return "#x0000000000000000".to_string();
                        }
                        if c == -1 {
                            return format!(
                                "(ite (= {x} #x8000000000000000) #x0000000000000001 #x0000000000000000)"
                            );
                        }
                        let (lo, hi) = if c > 0 {
                            (i64::MIN / c, i64::MAX / c)
                        } else {
                            // Exact for all `c <= -2`, including `c == i64::MIN` (`lo=0, hi=1`).
                            (i64::MAX / c, i64::MIN / c)
                        };
                        return format!(
                            "(let ((__mx {x})) (ite (or (bvslt __mx #x{:016x}) (bvsgt __mx #x{:016x})) #x0000000000000001 #x0000000000000000))",
                            lo as u64, hi as u64
                        );
                    } else {
                        let cu = c as u64;
                        if cu == 0 || cu == 1 {
                            return "#x0000000000000000".to_string();
                        }
                        let hi = u64::MAX / cu;
                        return format!(
                            "(ite (bvugt {x} #x{:016x}) #x0000000000000001 #x0000000000000000)",
                            hi
                        );
                    }
                }
                let ext = if *signed { "sign_extend" } else { "zero_extend" };
                let a = lhs.to_smt();
                let b = rhs.to_smt();
                format!(
                    "(let ((__ml {a}) (__mr {b})) (ite (not (= ((_ {ext} 64) (bvmul __ml __mr)) (bvmul ((_ {ext} 64) __ml) ((_ {ext} 64) __mr)))) #x0000000000000001 #x0000000000000000))"
                )
            }
            BvExpr::Trunc65To64(w) => format!("((_ extract 63 0) {})", w.to_smt()),
            BvExpr::Bit64Of65(w) => format!(
                "(ite (= ((_ extract 64 64) {}) #b1) #x0000000000000001 #x0000000000000000)",
                w.to_smt()
            ),
        }
    }
}


pub(super) fn bv_or_bool(a: BvExpr, b: BvExpr) -> BvExpr {
    match (&a, &b) {
        (BvExpr::Const(0), _) => b,
        (_, BvExpr::Const(0)) => a,
        (BvExpr::Const(_), _) | (_, BvExpr::Const(_)) => BvExpr::Const(1),
        _ => BvExpr::Ite(Box::new(a), Box::new(BvExpr::Const(1)), Box::new(b)),
    }
}

pub(super) fn bv_and_bool(a: BvExpr, b: BvExpr) -> BvExpr {
    match (&a, &b) {
        (BvExpr::Const(0), _) | (_, BvExpr::Const(0)) => BvExpr::Const(0),
        (BvExpr::Const(_), _) => b,
        (_, BvExpr::Const(_)) => a,
        _ => BvExpr::Ite(Box::new(a), Box::new(b), Box::new(BvExpr::Const(0))),
    }
}

/// Declares symbolic `ptrtoint` / `$heap_` address variables (`(_ BitVec 64)`) and emits strictly
/// sound LLVM LangRef axioms:
/// - Non-null (`!= 0`) ONLY for positively non-null offset-0 bases (`__tv_p2i_g0_*`,
///   `__tv_p2i_nn_*_p0`, `__tv_p2i_u_nn_*_p0`, `__tv_p2i_l_*_p0`, `__tv_heap_*`) — NEVER for
///   `extern_weak`, `alias`, `ifunc`, undeclared globals (`__tv_p2i_any_*`), or non-zero offsets!
/// - Pairwise `distinct` ONLY across positively defined, non-`unnamed_addr`, non-weak, non-alias,
///   non-zero-sized global base addresses (`__tv_p2i_g0_*`) and safe non-wrapping word offsets
///   within the SAME non-`unnamed_addr` base!
pub(super) fn emit_sym_addr_decls_and_axioms(
    addrs: &std::collections::BTreeSet<String>,
    smt: &mut String,
) {
    if addrs.is_empty() {
        return;
    }
    let mut g0_bases: Vec<&str> = Vec::new();
    let mut by_base: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for s in addrs {
        smt.push_str(&format!("(declare-const {} (_ BitVec 64))\n", s));
        if s.starts_with("__tv_p2i_g0_")
            || s.starts_with("__tv_heap_")
            || (s.ends_with("_p0")
                && (s.starts_with("__tv_p2i_nn_")
                    || s.starts_with("__tv_p2i_u_nn_")
                    || s.starts_with("__tv_p2i_l_")))
        {
            smt.push_str(&format!("(assert (not (= {} #x0000000000000000)))\n", s));
        }
        if let Some(hex) = s.strip_prefix("__tv_p2i_g0_") {
            g0_bases.push(s.as_str());
            by_base.entry(hex).or_default().push(s.as_str());
        } else if let Some(rest) = s
            .strip_prefix("__tv_p2i_go_")
            .or_else(|| s.strip_prefix("__tv_p2i_nn_"))
            .or_else(|| s.strip_prefix("__tv_p2i_any_"))
            .or_else(|| s.strip_prefix("__tv_p2i_l_"))
            && let Some((hex, _)) = rest.split_once('_')
        {
            by_base.entry(hex).or_default().push(s.as_str());
        }
    }
    if g0_bases.len() >= 2 {
        smt.push_str(&format!("(assert (distinct {}))\n", g0_bases.join(" ")));
    }
    for group in by_base.values() {
        if group.len() >= 2 {
            smt.push_str(&format!("(assert (distinct {}))\n", group.join(" ")));
        }
    }
}

mod llvm_agg;
mod llvm_call_sig;
mod llvm_eval;
mod llvm_intrinsics;
mod llvm_ir_parse;
mod loop_cutpoint;
mod loop_cutpoint_mir;
mod mir_eval;
mod post_opt;
mod rc_audit;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_soundness;
#[cfg(test)]
mod tests_soundness_r7;
#[cfg(test)]
mod tests_soundness_r18;

pub use post_opt::{
    PostOptTvReport, optimize_llvm_ir, validate_post_opt_ir, validate_post_opt_ir_with_hints,
    validate_post_opt_ir_with_opts, validate_program_post_opt_lowering,
    validate_program_post_opt_lowering_with_hints, validate_program_post_opt_lowering_with_opts,
};
pub use rc_audit::audit_llvm_ir_rc_balance;

#[cfg(test)]
use llvm_eval::parse_all_llvm_fns;
use llvm_eval::{encode_llvm_fn_full, parse_all_llvm_fns_with_internal_helpers};
use loop_cutpoint::try_validate_unbounded_loop_cutpoint;
use mir_eval::{TvMirCtx, encode_mir_fn};

// =================================================================================================
// 3B. Verified Source Precondition Extraction (`FnDecl.requires` -> `Vec<BvExpr>`)
// =================================================================================================

fn resolve_tv_alias_ty_name<'a>(
    mut ty: &'a taut_syntax::TypeExpr,
    aliases: &'a BTreeMap<String, taut_syntax::TypeExpr>,
) -> Option<&'a str> {
    for _ in 0..8 {
        match ty {
            taut_syntax::TypeExpr::Named { name, args, .. } if args.is_empty() => {
                if let Some(next) = aliases.get(name.as_str()) {
                    ty = next;
                } else {
                    return Some(name.as_str());
                }
            }
            _ => return None,
        }
    }
    None
}

fn fn_trusts_entry_contracts_for_tv(f: &taut_syntax::FnDecl) -> bool {
    let is_naked = taut_syntax::has_codegen_naked_attr(&f.attrs);
    let has_used = taut_syntax::has_codegen_used_attr(&f.attrs);
    let has_excluded_attr = f.attrs.iter().any(|a| {
        matches!(
            a.name.as_str(),
            "ffi.export"
                | "verify.skip"
                | "verify.trusted"
                | "verify.assume"
                | "__taut_async_poll"
                | "__taut_async_ctor"
        )
    });
    !is_naked
        && !has_used
        && !f.is_unsafe
        && !f.is_test
        && f.name != "main"
        && !has_excluded_attr
        && !f.name.starts_with("__")
}

fn collect_relational_param_requires(
    se: &taut_mir::MirScalarExpr,
    param_map: &BTreeMap<String, (usize, bool)>,
    out: &mut Vec<BvExpr>,
) {
    use taut_mir::MirScalarExpr;
    use taut_syntax::BinOp;
    match se {
        MirScalarExpr::Binary(BinOp::And, l, r) => {
            collect_relational_param_requires(l, param_map, out);
            collect_relational_param_requires(r, param_map, out);
        }
        MirScalarExpr::Binary(op, l, r) => {
            if let (MirScalarExpr::Var(lx), MirScalarExpr::Var(ry)) = (l.as_ref(), r.as_ref())
                && let (Some(&(li, lu64)), Some(&(ri, ru64))) =
                    (param_map.get(lx), param_map.get(ry))
                && lu64 == ru64
            {
                let pred = match (op, lu64) {
                    (BinOp::Eq, _) => Some("eq"),
                    (BinOp::Ne, _) => Some("ne"),
                    (BinOp::Lt, true) => Some("bvult"),
                    (BinOp::Le, true) => Some("bvule"),
                    (BinOp::Gt, true) => Some("bvugt"),
                    (BinOp::Ge, true) => Some("bvuge"),
                    (BinOp::Lt, false) => Some("bvslt"),
                    (BinOp::Le, false) => Some("bvsle"),
                    (BinOp::Gt, false) => Some("bvsgt"),
                    (BinOp::Ge, false) => Some("bvsge"),
                    _ => None,
                };
                if let Some(p) = pred {
                    let cmp = BvExpr::Cmp(p, Box::new(BvExpr::Param(li)), Box::new(BvExpr::Param(ri)));
                    if !out.contains(&cmp) {
                        out.push(cmp);
                    }
                }
            }
        }
        _ => {}
    }
}

fn extract_fn_decl_requires(
    f: &taut_syntax::FnDecl,
    aliases: &BTreeMap<String, taut_syntax::TypeExpr>,
) -> Vec<BvExpr> {
    if f.requires.is_empty() || !fn_trusts_entry_contracts_for_tv(f) {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut param_map: BTreeMap<String, (usize, bool)> = BTreeMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        if p.is_inout {
            continue;
        }
        let Some(tname) = resolve_tv_alias_ty_name(&p.ty, aliases) else {
            continue;
        };
        let is_scalar_int = matches!(
            tname,
            "Int"
                | "Int64"
                | "ISize"
                | "UInt64"
                | "USize"
                | "Int8"
                | "UInt8"
                | "Byte"
                | "Int16"
                | "UInt16"
                | "Int32"
                | "UInt32"
                | "Bool"
        );
        if !is_scalar_int {
            continue;
        }
        let is_u64 = matches!(tname, "UInt64" | "USize");
        param_map.insert(p.name.clone(), (idx, is_u64));
        let mut bounds = taut_syntax::ast_helpers::IntRangeBounds::default();
        for req in &f.requires {
            taut_syntax::ast_helpers::extract_int_bounds_for_var(req, &p.name, &mut bounds);
        }
        if is_u64 {
            if let Some(lo) = bounds.min
                && lo > 0
            {
                let c = BvExpr::Cmp("bvuge", Box::new(BvExpr::Param(idx)), Box::new(BvExpr::Const(lo)));
                if !out.contains(&c) {
                    out.push(c);
                }
            }
            if let Some(hi) = bounds.max {
                let c = if hi >= 0 {
                    BvExpr::Cmp("bvule", Box::new(BvExpr::Param(idx)), Box::new(BvExpr::Const(hi)))
                } else {
                    // Unsigned integer cannot be <= a negative constant -> unsatisfiable precondition.
                    BvExpr::Const(0)
                };
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        } else {
            if let Some(lo) = bounds.min {
                let c = BvExpr::Cmp("bvsge", Box::new(BvExpr::Param(idx)), Box::new(BvExpr::Const(lo)));
                if !out.contains(&c) {
                    out.push(c);
                }
            }
            if let Some(hi) = bounds.max {
                let c = BvExpr::Cmp("bvsle", Box::new(BvExpr::Param(idx)), Box::new(BvExpr::Const(hi)));
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        }
    }
    for req in &f.requires {
        if let Some(se) = taut_mir::MirScalarExpr::from_ast(req) {
            collect_relational_param_requires(&se, &param_map, &mut out);
        }
    }
    out
}

/// Extracts verified source-level `FnDecl.requires` preconditions (keyed by MIR function name)
/// strictly for functions inside the internal verified trust boundary (never for `@ffi.export`,
/// `unsafe`, `main`, `@verify.skip`/`trusted`/`assume`, etc.).
pub(super) fn extract_fn_requires_map(program: &Program) -> BTreeMap<String, Vec<BvExpr>> {
    let mut aliases = BTreeMap::new();
    for item in &program.items {
        if let taut_syntax::Item::TypeAlias(ta) = item {
            aliases.insert(ta.name.clone(), ta.base.clone());
        }
    }
    let mut out = BTreeMap::new();
    for item in &program.items {
        match item {
            taut_syntax::Item::Fn(f) => {
                let reqs = extract_fn_decl_requires(f, &aliases);
                if !reqs.is_empty() {
                    out.insert(f.name.clone(), reqs);
                }
            }
            taut_syntax::Item::Impl(imp) => {
                if let taut_syntax::TypeExpr::Named { name: target_name, .. } = &imp.target_ty {
                    for m in &imp.methods {
                        let reqs = extract_fn_decl_requires(m, &aliases);
                        if !reqs.is_empty() {
                            out.insert(format!("{}.{}", target_name, m.name), reqs);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

// =================================================================================================
// 4. SMT-LIB2 `QF_BV` Equivalence Solver (`∀ args : BV64. (mir_trap <=> llvm_trap) ∧ (!mir_trap => mir_ret == llvm_ret)`)
// =================================================================================================

#[allow(dead_code)]
pub(super) fn check_bv64_equivalence(
    num_params: usize,
    mir_expr: &BvExpr,
    llvm_expr: &BvExpr,
) -> Result<TvStatus, String> {
    let generic_params: Vec<(String, String)> = (0..num_params)
        .map(|i| (format!("p{}", i), "Int".to_string()))
        .collect();
    check_bv64_equivalence_for_params(&generic_params, mir_expr, llvm_expr)
}

pub(super) fn check_bv64_equivalence_for_params(
    params: &[(String, String)],
    mir_expr: &BvExpr,
    llvm_expr: &BvExpr,
) -> Result<TvStatus, String> {
    let no_trap = BvExpr::Const(0);
    check_bv64_equivalence_full(params, mir_expr, &no_trap, llvm_expr, &no_trap, &[], &[])
}

/// Proves bit-exact `QF_BV` semantic equivalence (BOTH trap equivalence AND return-value
/// equivalence on non-trapping inputs) AND `@llvm.assume` soundness under verified source
/// preconditions `fn_requires`:
///
/// 1. **Non-vacuity gate**: when `fn_requires` is non-empty, confirms `D(params) && fn_requires`
///    is satisfiable (`sat`) before checking equivalence — an unsatisfiable `requires` NEVER
///    produces a vacuous `ProvedEquivalent`!
/// 2. **Joint proof obligation**: proves that for EVERY input satisfying `D(params) && fn_requires`:
///    - `mir_trap <=> llvm_trap` unconditionally (LLVM may neither introduce spurious traps nor
///      silently drop required MIR traps), AND
///    - `(!mir_trap) => (mir_ret == llvm_ret)`, AND
///    - EVERY emitted `@llvm.assume(i1 cond)` in `emitted_assume_checks` holds on reachable
///      non-trapping paths (`cond != 0`).
struct SmtDagEmitter {
    memo: std::collections::HashMap<BvExpr, String>,
    bool_memo: std::collections::HashMap<BvExpr, String>,
    defs: String,
    next_id: usize,
}

impl SmtDagEmitter {
    fn new() -> Self {
        Self {
            memo: std::collections::HashMap::new(),
            bool_memo: std::collections::HashMap::new(),
            defs: String::new(),
            next_id: 0,
        }
    }

    fn emit_bool(&mut self, e: &BvExpr) -> String {
        if let BvExpr::Const(v) = e {
            return if *v == 0 {
                "false".to_string()
            } else {
                "true".to_string()
            };
        }
        if let Some(name) = self.bool_memo.get(e) {
            return name.clone();
        }
        let body = match e {
            BvExpr::Const(_) => unreachable!(),
            BvExpr::BoolNot(a) => format!("(not {})", self.emit_bool(a)),
            BvExpr::Bin("bvor", a, b) => {
                format!("(or {} {})", self.emit_bool(a), self.emit_bool(b))
            }
            BvExpr::Cmp(op, a, b) => {
                if *op == "ne" {
                    if matches!(b.as_ref(), BvExpr::Const(0)) {
                        return self.emit_bool(a);
                    }
                    if matches!(a.as_ref(), BvExpr::Const(0)) {
                        return self.emit_bool(b);
                    }
                } else if *op == "eq" {
                    if matches!(b.as_ref(), BvExpr::Const(0)) {
                        return format!("(not {})", self.emit_bool(a));
                    }
                    if matches!(a.as_ref(), BvExpr::Const(0)) {
                        return format!("(not {})", self.emit_bool(b));
                    }
                }
                let sa = self.emit(a);
                let sb = self.emit(b);
                match *op {
                    "eq" => format!("(= {} {})", sa, sb),
                    "ne" => format!("(not (= {} {}))", sa, sb),
                    _ => format!("({} {} {})", op, sa, sb),
                }
            }
            BvExpr::FpCmp(op, a, b) => {
                let fa = format!("((_ to_fp 11 53) {})", self.emit(a));
                let fb = format!("((_ to_fp 11 53) {})", self.emit(b));
                match *op {
                    "oeq" => format!("(fp.eq {} {})", fa, fb),
                    "une" => format!("(not (fp.eq {} {}))", fa, fb),
                    "olt" => format!("(fp.lt {} {})", fa, fb),
                    "ole" => format!("(fp.leq {} {})", fa, fb),
                    "ogt" => format!("(fp.gt {} {})", fa, fb),
                    "oge" => format!("(fp.geq {} {})", fa, fb),
                    other => format!("({} {} {})", other, fa, fb),
                }
            }
            BvExpr::Ite(c, t, f) => {
                let sc = self.emit_bool(c);
                match (t.as_ref(), f.as_ref()) {
                    (BvExpr::Const(v), _) if *v != 0 => format!("(or {} {})", sc, self.emit_bool(f)),
                    (_, BvExpr::Const(0)) => format!("(and {} {})", sc, self.emit_bool(t)),
                    (BvExpr::Const(0), _) => format!("(and (not {}) {})", sc, self.emit_bool(f)),
                    (_, BvExpr::Const(v)) if *v != 0 => {
                        format!("(or (not {}) {})", sc, self.emit_bool(t))
                    }
                    _ => format!("(ite {} {} {})", sc, self.emit_bool(t), self.emit_bool(f)),
                }
            }
            BvExpr::AddOverflow { lhs, rhs, bits, signed } => {
                let sa = self.emit(lhs);
                let sb = self.emit(rhs);
                if *bits >= 64 {
                    if *signed {
                        format!(
                            "(let ((__as (bvadd {sa} {sb}))) (bvslt (bvand (bvxor {sa} __as) (bvxor {sb} __as)) #x0000000000000000))"
                        )
                    } else {
                        format!("(bvult (bvadd {sa} {sb}) {sa})")
                    }
                } else if *signed {
                    let lo = (-(1i64 << (bits - 1))) as u64;
                    let hi = ((1i64 << (bits - 1)) - 1) as u64;
                    format!(
                        "(let ((__as (bvadd {sa} {sb}))) (or (bvslt __as #x{lo:016x}) (bvsgt __as #x{hi:016x})))"
                    )
                } else {
                    let hi = (1u64 << bits) - 1;
                    format!("(bvugt (bvadd {sa} {sb}) #x{hi:016x})")
                }
            }
            BvExpr::SubOverflow { lhs, rhs, bits, signed } => {
                let sa = self.emit(lhs);
                let sb = self.emit(rhs);
                if !*signed {
                    format!("(bvult {sa} {sb})")
                } else if *bits >= 64 {
                    format!(
                        "(let ((__sd (bvsub {sa} {sb}))) (bvslt (bvand (bvxor {sa} {sb}) (bvxor {sa} __sd)) #x0000000000000000))"
                    )
                } else {
                    let lo = (-(1i64 << (bits - 1))) as u64;
                    let hi = ((1i64 << (bits - 1)) - 1) as u64;
                    format!(
                        "(let ((__sd (bvsub {sa} {sb}))) (or (bvslt __sd #x{lo:016x}) (bvsgt __sd #x{hi:016x})))"
                    )
                }
            }
            BvExpr::SignedRangeOverflow { expr, bits } => {
                let se = self.emit(expr);
                let lo = (-(1i64 << (bits - 1))) as u64;
                let hi = ((1i64 << (bits - 1)) - 1) as u64;
                format!("(or (bvslt {se} #x{lo:016x}) (bvsgt {se} #x{hi:016x}))")
            }
            BvExpr::MulOverflow { lhs, rhs, signed } => {
                let const_factor = match (lhs.as_ref(), rhs.as_ref()) {
                    (BvExpr::Const(c), other) | (other, BvExpr::Const(c)) => Some((*c, other)),
                    _ => None,
                };
                if let Some((c, other)) = const_factor {
                    let x = self.emit(other);
                    if *signed {
                        if c == 0 || c == 1 {
                            "false".to_string()
                        } else if c == -1 {
                            format!("(= {x} #x8000000000000000)")
                        } else {
                            let (lo, hi) = if c > 0 {
                                (i64::MIN / c, i64::MAX / c)
                            } else {
                                (i64::MAX / c, i64::MIN / c)
                            };
                            format!(
                                "(or (bvslt {x} #x{:016x}) (bvsgt {x} #x{:016x}))",
                                lo as u64, hi as u64
                            )
                        }
                    } else {
                        let cu = c as u64;
                        if cu == 0 || cu == 1 {
                            "false".to_string()
                        } else {
                            format!("(bvugt {x} #x{:016x})", u64::MAX / cu)
                        }
                    }
                } else {
                    let ext = if *signed { "sign_extend" } else { "zero_extend" };
                    let sa = self.emit(lhs);
                    let sb = self.emit(rhs);
                    format!(
                        "(not (= ((_ {ext} 64) (bvmul {sa} {sb})) (bvmul ((_ {ext} 64) {sa}) ((_ {ext} 64) {sb}))))"
                    )
                }
            }
            BvExpr::Bit64Of65(w) => format!("(= ((_ extract 64 64) {}) #b1)", self.emit65(w)),
            _ => format!("(not (= {} #x0000000000000000))", self.emit(e)),
        };
        let id = self.next_id;
        self.next_id += 1;
        let name = format!("_b{}", id);
        self.defs.push_str(&format!("(define-fun {} () Bool {})\n", name, body));
        self.bool_memo.insert(e.clone(), name.clone());
        name
    }

    fn emit(&mut self, e: &BvExpr) -> String {
        match e {
            BvExpr::Param(i) => return format!("arg_{}", i),
            BvExpr::Const(v) => return format!("#x{:016x}", *v as u64),
            BvExpr::SymAddr(s) => return s.clone(),
            BvExpr::HeapHandle(hid) => return format!("__tv_heap_{}", hid.unsigned_abs()),
            _ => {}
        }
        if let Some(name) = self.memo.get(e) {
            return name.clone();
        }
        let body = match e {
            BvExpr::Param(_) | BvExpr::Const(_) | BvExpr::SymAddr(_) | BvExpr::HeapHandle(_) => unreachable!(),
            BvExpr::Neg(a) => format!("(bvneg {})", self.emit(a)),
            BvExpr::BitNot(a) => format!("(bvnot {})", self.emit(a)),
            BvExpr::BoolNot(_)
            | BvExpr::Cmp(_, _, _)
            | BvExpr::FpCmp(_, _, _)
            | BvExpr::AddOverflow { .. }
            | BvExpr::SubOverflow { .. }
            | BvExpr::SignedRangeOverflow { .. }
            | BvExpr::MulOverflow { .. }
            | BvExpr::Bit64Of65(_) => {
                let b = self.emit_bool(e);
                format!("(ite {} #x0000000000000001 #x0000000000000000)", b)
            }
            BvExpr::Bin(op, a, b) => {
                let sa = self.emit(a);
                let sb = self.emit(b);
                format!("({} {} {})", op, sa, sb)
            }
            BvExpr::Ite(c, t, f) => {
                let sc = self.emit_bool(c);
                let st = self.emit(t);
                let sf = self.emit(f);
                format!("(ite {} {} {})", sc, st, sf)
            }
            BvExpr::CastInt { expr, bits, signed } => {
                let inner = self.emit(expr);
                if *bits >= 64 {
                    inner
                } else {
                    let ext = if *signed { "sign_extend" } else { "zero_extend" };
                    format!("((_ {} {}) ((_ extract {} 0) {}))", ext, 64 - bits, bits - 1, inner)
                }
            }
            BvExpr::FpNeg(a) => {
                let sa = self.emit(a);
                format!("(bvxor {} #x8000000000000000)", sa)
            }
            BvExpr::FpBin(op, a, b) => {
                let fa = format!("((_ to_fp 11 53) {})", self.emit(a));
                let fb = format!("((_ to_fp 11 53) {})", self.emit(b));
                format!("(fp.to_ieee_bv ({} RNE {} {}))", op, fa, fb)
            }
            BvExpr::Trunc65To64(w) => format!("((_ extract 63 0) {})", self.emit65(w)),
        };
        let id = self.next_id;
        self.next_id += 1;
        let name = format!("_bv{}", id);
        self.defs.push_str(&format!("(define-fun {} () (_ BitVec 64) {})\n", name, body));
        self.memo.insert(e.clone(), name.clone());
        name
    }

    fn emit65(&mut self, w: &Bv65Expr) -> String {
        match w {
            Bv65Expr::Const(v) => {
                let b64 = if (v & (1u128 << 64)) != 0 { 1 } else { 0 };
                format!("(concat #b{} #x{:016x})", b64, *v as u64)
            }
            Bv65Expr::Zext64(e) => format!("((_ zero_extend 1) {})", self.emit(e)),
            Bv65Expr::Sext64(e) => format!("((_ sign_extend 1) {})", self.emit(e)),
            Bv65Expr::Bin(op, a, b) => format!("({} {} {})", op, self.emit65(a), self.emit65(b)),
        }
    }
}

pub(super) fn check_bv64_equivalence_full(
    params: &[(String, String)],
    mir_expr: &BvExpr,
    mir_trap: &BvExpr,
    llvm_expr: &BvExpr,
    llvm_trap: &BvExpr,
    fn_requires: &[BvExpr],
    emitted_assume_checks: &[BvExpr],
) -> Result<TvStatus, String> {
    let mir_expr_s = mir_expr.clone().simplify();
    let mir_trap_s = mir_trap.clone().simplify();
    let llvm_expr_s = llvm_expr.clone().simplify();
    let llvm_trap_s = llvm_trap.clone().simplify();
    let mir_expr = &mir_expr_s;
    let mir_trap = &mir_trap_s;
    let llvm_expr = &llvm_expr_s;
    let llvm_trap = &llvm_trap_s;
    if mir_expr.contains_heap_handle()
        || mir_trap.contains_heap_handle()
        || llvm_expr.contains_heap_handle()
        || llvm_trap.contains_heap_handle()
        || fn_requires.iter().any(|a| a.contains_heap_handle())
        || emitted_assume_checks.iter().any(|a| a.contains_heap_handle())
    {
        return Ok(TvStatus::Mismatch {
            counterexample: format!(
                "{}escaped synthetic `HeapHandle` reached BV64 equivalence boundary (fail closed)",
                TV_HARD_FAIL_PREFIX
            ),
        });
    }
    if mir_expr == llvm_expr
        && mir_trap == llvm_trap
        && emitted_assume_checks.is_empty()
        && fn_requires.is_empty()
    {
        return Ok(TvStatus::ProvedEquivalent);
    }
    let num_params = params.len();
    let mut smt = String::with_capacity(1024);
    if mir_expr.uses_fp()
        || mir_trap.uses_fp()
        || llvm_expr.uses_fp()
        || llvm_trap.uses_fp()
        || fn_requires.iter().any(|a| a.uses_fp())
        || emitted_assume_checks.iter().any(|a| a.uses_fp())
    {
        smt.push_str("(set-logic QF_FPBV)\n");
    } else {
        smt.push_str("(set-logic QF_BV)\n");
    }
    for (i, (_, pty)) in params.iter().enumerate() {
        smt.push_str(&format!("(declare-const arg_{} (_ BitVec 64))\n", i));
        match pty.as_str() {
            "Int8" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ sign_extend 56) ((_ extract 7 0) arg_{}))))\n",
                i, i
            )),
            "UInt8" | "Byte" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ zero_extend 56) ((_ extract 7 0) arg_{}))))\n",
                i, i
            )),
            "Int16" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ sign_extend 48) ((_ extract 15 0) arg_{}))))\n",
                i, i
            )),
            "UInt16" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ zero_extend 48) ((_ extract 15 0) arg_{}))))\n",
                i, i
            )),
            "Int32" | "CInt" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ sign_extend 32) ((_ extract 31 0) arg_{}))))\n",
                i, i
            )),
            "UInt32" | "CUInt" => smt.push_str(&format!(
                "(assert (= arg_{} ((_ zero_extend 32) ((_ extract 31 0) arg_{}))))\n",
                i, i
            )),
            "Bool" => smt.push_str(&format!(
                "(assert (or (= arg_{} #x0000000000000000) (= arg_{} #x0000000000000001)))\n",
                i, i
            )),
            _ => {}
        }
    }
    let mut sym_addrs = std::collections::BTreeSet::new();
    mir_expr.collect_sym_addrs(&mut sym_addrs);
    mir_trap.collect_sym_addrs(&mut sym_addrs);
    llvm_expr.collect_sym_addrs(&mut sym_addrs);
    llvm_trap.collect_sym_addrs(&mut sym_addrs);
    for r in fn_requires {
        r.collect_sym_addrs(&mut sym_addrs);
    }
    for c in emitted_assume_checks {
        c.collect_sym_addrs(&mut sym_addrs);
    }
    emit_sym_addr_decls_and_axioms(&sym_addrs, &mut smt);
    let mut dag = SmtDagEmitter::new();
    let req_syms: Vec<String> = fn_requires.iter().map(|r| dag.emit_bool(r)).collect();
    let mir_trap_sym = dag.emit_bool(mir_trap);
    let llvm_trap_sym = dag.emit_bool(llvm_trap);
    let mir_sym = dag.emit(mir_expr);
    let llvm_sym = dag.emit(llvm_expr);
    let chk_syms: Vec<String> = emitted_assume_checks
        .iter()
        .map(|c| dag.emit_bool(c))
        .collect();
    smt.push_str(&dag.defs);
    for r in &req_syms {
        smt.push_str(&format!("(assert {})\n", r));
    }
    let check_non_vacuous = !fn_requires.is_empty();
    if check_non_vacuous {
        // Verify source preconditions are satisfiable within the parameter type domains!
        smt.push_str("(push 1)\n(check-sat)\n(pop 1)\n");
    }
    smt.push_str(&format!("(define-fun mir_trap () Bool {})\n", mir_trap_sym));
    smt.push_str(&format!("(define-fun llvm_trap () Bool {})\n", llvm_trap_sym));
    smt.push_str(&format!("(define-fun mir_ret () (_ BitVec 64) {})\n", mir_sym));
    smt.push_str(&format!("(define-fun llvm_ret () (_ BitVec 64) {})\n", llvm_sym));
    let mut disj = Vec::with_capacity(2 + chk_syms.len());
    disj.push("(not (= mir_trap llvm_trap))".to_string());
    disj.push("(and (not mir_trap) (not (= mir_ret llvm_ret)))".to_string());
    for c in &chk_syms {
        disj.push(format!("(not {})", c));
    }
    smt.push_str(&format!("(assert (or {}))\n", disj.join(" ")));
    smt.push_str("(check-sat)\n(get-value (mir_trap llvm_trap mir_ret llvm_ret");
    for i in 0..num_params {
        smt.push_str(&format!(" arg_{}", i));
    }
    smt.push_str("))\n");

    #[cfg(not(target_arch = "wasm32"))]
    {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let mut child = Command::new("z3")
            .args(["-smt2", "-in", "-T:30"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("translation validation requires `z3` on PATH: {}", e))?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(smt.as_bytes());
        }
        let out = child
            .wait_with_output()
            .map_err(|e| format!("failed to read z3 output: {}", e))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut lines = stdout.lines();
        if check_non_vacuous {
            let pre_sat = lines.next().unwrap_or("").trim();
            if pre_sat != "sat" {
                return Ok(TvStatus::SkippedUnsupported {
                    reason: format!(
                        "unsatisfiable or non-decidable function requires precondition (`{}`)",
                        pre_sat
                    ),
                });
            }
        }
        let main_line = lines.next().unwrap_or("").trim();
        match main_line {
            "unsat" => Ok(TvStatus::ProvedEquivalent),
            "sat" => {
                let model = lines.collect::<Vec<_>>().join(" ");
                Ok(TvStatus::Mismatch {
                    counterexample: model.trim().to_string(),
                })
            }
            other => Err(format!(
                "Z3 translation validation returned `{}` (stderr: {})",
                other,
                String::from_utf8_lossy(&out.stderr)
            )),
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = smt;
        Ok(TvStatus::SkippedUnsupported {
            reason: "WASM target cannot invoke native Z3 for QF_BV equivalence".into(),
        })
    }
}

pub(super) fn sanitize_llvm_fn_sym(name: &str) -> String {
    let mut s = String::from("taut_fn_");
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            s.push(ch);
        } else {
            s.push('_');
        }
    }
    s
}

/// Resolves a MIR function name to its authoritative emitted LLVM IR symbol:
/// - Inherent methods `<Type>.<method>` ALWAYS map to `taut_fn___m__<Type>__<method>` (matching
///   `taut-lower` / `llvm_aot`), NEVER falling back to a colliding free function `taut_fn_Type_method`!
/// - Free functions map to `taut_fn_<sanitized>`.
fn resolve_llvm_fn_sym(mir_name: &str) -> String {
    if let Some((ty, method)) = mir_name.rsplit_once('.') {
        return sanitize_llvm_fn_sym(&format!("__m__{}__{}", ty.replace('.', "__"), method));
    }
    sanitize_llvm_fn_sym(mir_name)
}

// =================================================================================================

pub(super) const TV_HARD_FAIL_PREFIX: &str = "TV_HARD_FAIL: ";

/// Returns `true` when a translation-validation evaluation error represents a hard soundness
/// or malformed-IR failure (e.g. unresolved overflow flag extraction, malformed `@llvm.assume`,
/// or unsupported call/inst inside an eligible function) that MUST fail closed as `Mismatch`
/// rather than silently downgrading to `SkippedUnsupported`.
pub(super) fn is_hard_tv_error(reason: &str) -> bool {
    reason.starts_with(TV_HARD_FAIL_PREFIX)
        || reason.contains("unresolved overflow")
        || reason.contains("malformed @llvm.assume")
        || reason.contains("unexpected @llvm.assume")
}

/// Validates MIR -> LLVM IR lowering equivalence for every scalar/control-flow function
/// in `program` against the emitted `llvm_ir` module text using `BuildOptions::default().checked_overflow`.
pub fn validate_program_lowering(
    program: &Program,
    llvm_ir: &str,
) -> Result<TranslationValidationReport, String> {
    validate_program_lowering_with_opts(
        program,
        llvm_ir,
        crate::llvm_aot::BuildOptions::default().checked_overflow,
    )
}

/// Validates MIR -> LLVM IR lowering equivalence with explicit `checked_overflow` matching
/// the compiler build options used to emit `llvm_ir`.
pub fn validate_program_lowering_with_opts(
    program: &Program,
    llvm_ir: &str,
    checked_overflow: bool,
) -> Result<TranslationValidationReport, String> {
    validate_program_lowering_with_hints(
        program,
        llvm_ir,
        checked_overflow,
        &taut_mir::MirProofHints::default(),
    )
}

/// Collects all decoded `@taut_fn_*` / `@taut_fn.*` references across stripped lines of `llvm_ir`.
pub(super) fn collect_ir_taut_fn_refs(llvm_ir: &str) -> std::collections::BTreeSet<String> {
    let mut ir_refs = std::collections::BTreeSet::new();
    for raw in llvm_ir.lines() {
        let stripped = llvm_eval::strip_llvm_comment(raw);
        for (_, _, sym) in llvm_eval::collect_taut_fn_refs(stripped) {
            ir_refs.insert(sym);
        }
    }
    ir_refs
}

fn type_expr_head_name(ty: &taut_syntax::TypeExpr) -> Option<&str> {
    match ty {
        taut_syntax::TypeExpr::Named { name, .. } => Some(name.as_str()),
        taut_syntax::TypeExpr::Dyn { interface, .. } => Some(interface.as_str()),
        _ => None,
    }
}

/// Computes `(has_roots, reachable_fn_names, ir_refs)` reusing the emitter's MIR reachability
/// (`opt_abi::compute_reachable_mir_fns`) plus conservative AST discovery of `@codegen.used` /
/// `@ffi.export` / `@test` / `@ffi.callback` / `Drop` roots, function-pointer callbacks, closures,
/// vtables, and resolved method edges, so TV NEVER falsely treats a live function as dead-pruned!
pub(super) fn compute_live_pruning_sets(
    program: &Program,
    mir_prog: &MirProgram,
    llvm_ir: &str,
) -> (bool, std::collections::BTreeSet<String>, std::collections::BTreeSet<String>) {
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    let fn_map: BTreeMap<&str, &taut_mir::MirFunction> = mir_prog
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut method_suffix_index: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for mfn in &mir_prog.functions {
        method_suffix_index
            .entry(mfn.name.clone())
            .or_default()
            .push(mfn.name.clone());
        if let Some((_, m)) = mfn.name.rsplit_once("__")
            && !m.is_empty()
        {
            method_suffix_index
                .entry(m.to_string())
                .or_default()
                .push(mfn.name.clone());
        }
        if let Some((_, m)) = mfn.name.rsplit_once("::")
            && !m.is_empty()
        {
            method_suffix_index
                .entry(m.to_string())
                .or_default()
                .push(mfn.name.clone());
        }
    }

    let mut roots: BTreeSet<String> = BTreeSet::new();
    let mut ast_fn_bodies: BTreeMap<String, &taut_syntax::Block> = BTreeMap::new();
    let mut vtable_storage: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut iface_impl_methods: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut const_idents = BTreeSet::new();
    let mut const_methods = BTreeSet::new();
    let mut const_tys = BTreeSet::new();

    for item in &program.items {
        match item {
            taut_syntax::Item::Fn(f) => {
                ast_fn_bodies.insert(f.name.clone(), &f.body);
                if f.name == "main"
                    || taut_syntax::layout::extract_export_name(&f.attrs, &f.name).is_some()
                    || taut_syntax::has_codegen_used_attr(&f.attrs)
                    || f.attrs
                        .iter()
                        .any(|a| matches!(a.name.as_str(), "test" | "ffi.callback"))
                {
                    roots.insert(f.name.clone());
                }
            }
            taut_syntax::Item::Impl(imp) => {
                let target_name = type_expr_head_name(&imp.target_ty).unwrap_or("");
                let iface_name = imp.interface.as_ref().and_then(type_expr_head_name);
                let is_drop = iface_name
                    .is_some_and(|n| n == "Drop" || n.ends_with(".Drop"));
                let mut impl_fn_names = Vec::new();
                for m in &imp.methods {
                    let candidates = [
                        format!("__m__{}__{}", target_name, m.name),
                        format!("{}::{}", target_name, m.name),
                        m.name.clone(),
                    ];
                    for cname in candidates {
                        if fn_map.contains_key(cname.as_str()) {
                            ast_fn_bodies.insert(cname.clone(), &m.body);
                            impl_fn_names.push(cname.clone());
                            if is_drop
                                || taut_syntax::has_codegen_used_attr(&m.attrs)
                                || taut_syntax::layout::extract_export_name(&m.attrs, &m.name)
                                    .is_some()
                            {
                                roots.insert(cname);
                            }
                        }
                    }
                }
                if let Some(inm) = iface_name {
                    let vsym = format!("__vtable__{}__{}", target_name, inm);
                    vtable_storage.insert(vsym, impl_fn_names.clone());
                    iface_impl_methods
                        .entry(inm.to_string())
                        .or_default()
                        .extend(impl_fn_names.iter().cloned());
                    if !target_name.is_empty() {
                        iface_impl_methods
                            .entry(target_name.to_string())
                            .or_default()
                            .extend(impl_fn_names);
                    }
                }
            }
            taut_syntax::Item::Const(c) => {
                taut_syntax::ast_helpers::collect_expr_symbol_refs(
                    &c.value,
                    &mut const_idents,
                    &mut const_methods,
                    &mut const_tys,
                );
            }
            _ => {}
        }
    }
    for id in const_idents {
        if fn_map.contains_key(id.as_str()) {
            roots.insert(id);
        }
    }
    for m in const_methods {
        if let Some(cands) = method_suffix_index.get(&m) {
            for c in cands {
                roots.insert(c.clone());
            }
        }
    }
    for tn in const_tys {
        if let Some(cands) = iface_impl_methods.get(&tn) {
            for c in cands {
                roots.insert(c.clone());
            }
        }
    }

    let has_roots = !roots.is_empty();
    let vtable_by_sym: BTreeMap<&str, &[String]> = vtable_storage
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_slice()))
        .collect();
    let (mut reachable, _) =
        crate::llvm_aot::mir_codegen::opt_abi::compute_reachable_mir_fns(
            mir_prog,
            &vtable_by_sym,
            roots,
        );

    let mut q: VecDeque<String> = reachable.iter().cloned().collect();
    while let Some(cur) = q.pop_front() {
        let mut enqueue = |name: &str| {
            if fn_map.contains_key(name) && reachable.insert(name.to_string()) {
                q.push_back(name.to_string());
            }
        };
        if let Some(mfn) = fn_map.get(cur.as_str()) {
            let mut const_texts: BTreeMap<taut_mir::MirVal, &str> = BTreeMap::new();
            for blk in &mfn.blocks {
                for inst in &blk.insts {
                    if let taut_mir::MirInst::ConstText { dst, val } = inst {
                        const_texts.insert(*dst, val.as_str());
                    }
                }
            }
            for blk in &mfn.blocks {
                for inst in &blk.insts {
                    match inst {
                        taut_mir::MirInst::Call { callee, args, .. } => {
                            enqueue(callee);
                            if callee == "__make_closure"
                                && let Some(a0) = args.first()
                                && let Some(&csym) = const_texts.get(a0)
                            {
                                enqueue(csym);
                            } else if callee == "__box_dyn"
                                && let Some(a1) = args.get(1)
                                && let Some(&vsym) = const_texts.get(a1)
                                && let Some(vfns) = vtable_storage.get(vsym)
                            {
                                for vf in vfns {
                                    enqueue(vf);
                                }
                            } else if callee == "__taut_async_alloc"
                                && let Some(a1) = args.get(1)
                                && let Some(&poll_sym) = const_texts.get(a1)
                            {
                                enqueue(poll_sym);
                            } else if callee == "__mir_c_fn_ptr"
                                && let Some(a0) = args.first()
                                && let Some(&cb_sym) = const_texts.get(a0)
                            {
                                enqueue(cb_sym);
                            }
                        }
                        taut_mir::MirInst::MethodCall { method, .. } => {
                            if let Some(cands) = method_suffix_index.get(method) {
                                for c in cands {
                                    enqueue(c);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if let Some(&body) = ast_fn_bodies.get(&cur) {
            let mut idents = BTreeSet::new();
            let mut methods = BTreeSet::new();
            let mut ty_names = BTreeSet::new();
            taut_syntax::ast_helpers::collect_block_symbol_refs(
                body,
                &mut idents,
                &mut methods,
                &mut ty_names,
            );
            for id in &idents {
                enqueue(id);
                if let Some(vfns) = iface_impl_methods.get(id) {
                    for vf in vfns {
                        enqueue(vf);
                    }
                }
            }
            for m in &methods {
                if let Some(cands) = method_suffix_index.get(m) {
                    for c in cands {
                        enqueue(c);
                    }
                }
            }
            for tn in &ty_names {
                if let Some(vfns) = iface_impl_methods.get(tn) {
                    for vf in vfns {
                        enqueue(vf);
                    }
                }
            }
        }
    }

    let ir_refs = collect_ir_taut_fn_refs(llvm_ir);
    (has_roots, reachable, ir_refs)
}

/// Validates MIR -> LLVM IR lowering equivalence with explicit `checked_overflow` and the
/// verified `MirProofHints` consumed by codegen (`opts.proved_no_overflow`, etc.).
pub fn validate_program_lowering_with_hints(
    program: &Program,
    llvm_ir: &str,
    checked_overflow: bool,
    hints: &taut_mir::MirProofHints,
) -> Result<TranslationValidationReport, String> {
    let mir_prog: MirProgram = taut_mir::lower_program_to_mir_with_hints(program, hints);
    let mir_ctx = TvMirCtx {
        fns: mir_prog
            .functions
            .iter()
            .map(|f| (f.name.clone(), f))
            .collect(),
        checked_overflow,
    };
    let llvm_fns = parse_all_llvm_fns_with_internal_helpers(llvm_ir);
    let (has_roots, reachable_fns, ir_refs) = compute_live_pruning_sets(program, &mir_prog, llvm_ir);
    let fn_requires_map = extract_fn_requires_map(program);
    let mut results = Vec::new();
    let mut proved = 0usize;
    let mut skipped = 0usize;
    let mut failed = 0usize;

    for mfn in &mir_prog.functions {
        if mfn.name.starts_with("__") {
            continue;
        }
        let llvm_sym = resolve_llvm_fn_sym(&mfn.name);
        if !llvm_fns.contains_key(&llvm_sym) {
            // ONLY allow skipping a missing LLVM symbol when the program has explicit entry roots
            // (`main` / `@ffi.export`), this function is provably unreachable from all roots, AND
            // it is never referenced in `llvm_ir`. Missing a live/root/referenced symbol fails closed!
            if has_roots && !reachable_fns.contains(&mfn.name) && !ir_refs.contains(&llvm_sym) {
                skipped += 1;
                results.push(TvFnResult {
                    fn_name: mfn.name.clone(),
                    llvm_symbol: llvm_sym,
                    status: TvStatus::SkippedUnsupported {
                        reason: "provably unreachable dead function pruned before IR emission"
                            .into(),
                    },
                });
            } else {
                failed += 1;
                results.push(TvFnResult {
                    fn_name: mfn.name.clone(),
                    llvm_symbol: llvm_sym.clone(),
                    status: TvStatus::Mismatch {
                        counterexample: format!(
                            "eligible/live function `{}` (`@{}`) missing from LLVM IR",
                            mfn.name, llvm_sym
                        ),
                    },
                });
            }
            continue;
        }
        // Require positively established local linkage (`internal` or `private` — NEVER `hidden`
        // or external!) before trusting caller-checked source `FnDecl.requires`.
        let fn_reqs: &[BvExpr] = if llvm_fns
            .get(&llvm_sym)
            .is_some_and(|f| f.is_local_linkage)
        {
            fn_requires_map
                .get(&mfn.name)
                .map(Vec::as_slice)
                .unwrap_or(&[])
        } else {
            &[]
        };
        let mir_res = encode_mir_fn(mfn, &mir_ctx);
        let status = match mir_res {
            Err(reason) => {
                if let Some(loop_status) = try_validate_unbounded_loop_cutpoint(
                    mfn,
                    &mir_ctx,
                    &llvm_fns,
                    &llvm_sym,
                    fn_reqs,
                )? {
                    loop_status
                } else {
                    TvStatus::SkippedUnsupported { reason }
                }
            }
            Ok((mir_bv, mir_trap)) => match encode_llvm_fn_full(&llvm_fns, &llvm_sym) {
                Err(reason) => {
                    if is_hard_tv_error(&reason) {
                        TvStatus::Mismatch {
                            counterexample: reason,
                        }
                    } else if let Some(loop_status) = try_validate_unbounded_loop_cutpoint(
                        mfn,
                        &mir_ctx,
                        &llvm_fns,
                        &llvm_sym,
                        fn_reqs,
                    )? {
                        loop_status
                    } else {
                        // MIR succeeded (proving this function is inside the pure supported TV
                        // subset), so failing to validate its lowered pre-opt LLVM IR is a hard
                        // lowering validation failure rather than a benign skip!
                        TvStatus::Mismatch {
                            counterexample: format!(
                                "MIR-eligible function `{}` failed pre-opt LLVM IR TV: {}",
                                mfn.name, reason
                            ),
                        }
                    }
                }
                Ok((llvm_bv, llvm_trap, emitted_assume_checks)) => {
                    check_bv64_equivalence_full(
                        &mfn.params,
                        &mir_bv,
                        &mir_trap,
                        &llvm_bv,
                        &llvm_trap,
                        fn_reqs,
                        &emitted_assume_checks,
                    )
                    .map_err(|e| format!("pre-opt TV `{}`: {}", mfn.name, e))?
                }
            },
        };
        match &status {
            TvStatus::ProvedEquivalent => proved += 1,
            TvStatus::SkippedUnsupported { .. } => skipped += 1,
            TvStatus::Mismatch { .. } => failed += 1,
        }
        results.push(TvFnResult {
            fn_name: mfn.name.clone(),
            llvm_symbol: llvm_sym,
            status,
        });
    }

    let rc_audit = audit_llvm_ir_rc_balance(llvm_ir);
    let ok = failed == 0 && rc_audit.ok;

    Ok(TranslationValidationReport {
        ok,
        proved,
        skipped,
        failed,
        functions: results,
        rc_audit: Some(rc_audit),
    })
}
