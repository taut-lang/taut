//! Shared Zero-Z3 Symbolic 64-Bit `QF_BV` / `QF_FPBV` AST & MIR Checked-Trap Semantics.
//!
//! Single canonical source of truth consumed by BOTH `taut-llvm::translation_validation`
//! (pre-`O2` & post-`O2` LLVM IR TV) and `taut-kova::translation_validation` (Kova KIR TV),
//! with zero external solver dependencies.

use crate::{MirFunction, MirType, MirVal};
use std::collections::BTreeSet;

/// SMT-LIB2 floating-point bit-conversion formatting mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BvSmtFpMode {
    /// Standard SMT-LIB2 `fp.to_ieee_bv` and `(fp.to_ieee_bv (fp.neg ...))` (LLVM TV).
    IeeeBv,
    /// Helper-function `fp_to_bv64`/`fp_to_bv32` and `(bvxor x #x8000000000000000)` for `FpNeg` (Kova TV).
    HelperFpToBv,
}

/// Exact 65-bit bitvector expression used for LLVM `-O2` SCEV closed-form loop collapse.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Bv65Expr {
    Const(u128),
    Zext64(Box<BvExpr>),
    Sext64(Box<BvExpr>),
    Bin(&'static str, Box<Bv65Expr>, Box<Bv65Expr>),
}

pub const BV65_MASK: u128 = (1u128 << 65) - 1;

impl Bv65Expr {
    pub fn uses_fp(&self) -> bool {
        match self {
            Bv65Expr::Const(_) => false,
            Bv65Expr::Zext64(e) | Bv65Expr::Sext64(e) => e.uses_fp(),
            Bv65Expr::Bin(_, a, b) => a.uses_fp() || b.uses_fp(),
        }
    }

    pub fn contains_heap_handle(&self) -> bool {
        match self {
            Bv65Expr::Const(_) => false,
            Bv65Expr::Zext64(e) | Bv65Expr::Sext64(e) => e.contains_heap_handle(),
            Bv65Expr::Bin(_, a, b) => a.contains_heap_handle() || b.contains_heap_handle(),
        }
    }

    pub fn collect_sym_addrs(&self, out: &mut BTreeSet<String>) {
        match self {
            Bv65Expr::Const(_) => {}
            Bv65Expr::Zext64(e) | Bv65Expr::Sext64(e) => e.collect_sym_addrs(out),
            Bv65Expr::Bin(_, a, b) => {
                a.collect_sym_addrs(out);
                b.collect_sym_addrs(out);
            }
        }
    }

    pub fn simplify(self) -> Self {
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
                let (la, rb) = (a.simplify(), b.simplify());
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

    pub fn to_smt(&self) -> String {
        self.to_smt_with_fp_mode(BvSmtFpMode::IeeeBv)
    }

    pub fn to_smt_with_fp_mode(&self, fp_mode: BvSmtFpMode) -> String {
        match self {
            Bv65Expr::Const(v) => {
                let b64 = if (v & (1u128 << 64)) != 0 { 1 } else { 0 };
                format!("(concat #b{} #x{:016x})", b64, *v as u64)
            }
            Bv65Expr::Zext64(e) => {
                format!("((_ zero_extend 1) {})", e.to_smt_with_fp_mode(fp_mode))
            }
            Bv65Expr::Sext64(e) => {
                format!("((_ sign_extend 1) {})", e.to_smt_with_fp_mode(fp_mode))
            }
            Bv65Expr::Bin(op, a, b) => format!(
                "({} {} {})",
                op,
                a.to_smt_with_fp_mode(fp_mode),
                b.to_smt_with_fp_mode(fp_mode)
            ),
        }
    }

    pub fn subst_param(&self, target_idx: usize, rep: &BvExpr) -> Bv65Expr {
        match self {
            Bv65Expr::Const(v) => Bv65Expr::Const(*v),
            Bv65Expr::Zext64(e) => Bv65Expr::Zext64(Box::new(e.subst_param(target_idx, rep))),
            Bv65Expr::Sext64(e) => Bv65Expr::Sext64(Box::new(e.subst_param(target_idx, rep))),
            Bv65Expr::Bin(op, a, b) => Bv65Expr::Bin(
                op,
                Box::new(a.subst_param(target_idx, rep)),
                Box::new(b.subst_param(target_idx, rep)),
            ),
        }
    }
}

/// Symbolic 64-bit BitVec + IEEE-754 Float expression AST shared across MIR <-> LLVM & Kova TV.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum BvExpr {
    Param(usize),
    Const(i64),
    SymAddr(String),
    HeapHandle(i64),
    Neg(Box<BvExpr>),
    BitNot(Box<BvExpr>),
    BoolNot(Box<BvExpr>),
    Bin(&'static str, Box<BvExpr>, Box<BvExpr>),
    Cmp(&'static str, Box<BvExpr>, Box<BvExpr>),
    Ite(Box<BvExpr>, Box<BvExpr>, Box<BvExpr>),
    CastInt { expr: Box<BvExpr>, bits: u8, signed: bool },
    FpNeg(Box<BvExpr>),
    FpBin(&'static str, Box<BvExpr>, Box<BvExpr>),
    FpCmp(&'static str, Box<BvExpr>, Box<BvExpr>),
    AddOverflow { lhs: Box<BvExpr>, rhs: Box<BvExpr>, bits: u8, signed: bool },
    SubOverflow { lhs: Box<BvExpr>, rhs: Box<BvExpr>, bits: u8, signed: bool },
    MulOverflow { lhs: Box<BvExpr>, rhs: Box<BvExpr>, signed: bool },
    SignedRangeOverflow { expr: Box<BvExpr>, bits: u8 },
    Trunc65To64(Box<Bv65Expr>),
    Bit64Of65(Box<Bv65Expr>),
    Sitofp(Box<BvExpr>),
    Uitofp(Box<BvExpr>),
    Fptosi(Box<BvExpr>),
    Fptoui(Box<BvExpr>),
    F64ToF32Bits(Box<BvExpr>),
    F32BitsToF64(Box<BvExpr>),
    Fp32Bin(&'static str, Box<BvExpr>, Box<BvExpr>),
    Umulh(Box<BvExpr>, Box<BvExpr>),
}

impl BvExpr {
    pub fn uses_fp(&self) -> bool {
        match self {
            BvExpr::FpNeg(_) | BvExpr::FpBin(_, _, _) | BvExpr::FpCmp(_, _, _)
            | BvExpr::Sitofp(_) | BvExpr::Uitofp(_) | BvExpr::Fptosi(_) | BvExpr::Fptoui(_)
            | BvExpr::F64ToF32Bits(_) | BvExpr::F32BitsToF64(_) | BvExpr::Fp32Bin(_, _, _) => true,
            BvExpr::Neg(a) | BvExpr::BitNot(a) | BvExpr::BoolNot(a)
            | BvExpr::CastInt { expr: a, .. } | BvExpr::SignedRangeOverflow { expr: a, .. } => {
                a.uses_fp()
            }
            BvExpr::Bin(_, a, b) | BvExpr::Cmp(_, a, b) | BvExpr::Umulh(a, b)
            | BvExpr::AddOverflow { lhs: a, rhs: b, .. }
            | BvExpr::SubOverflow { lhs: a, rhs: b, .. }
            | BvExpr::MulOverflow { lhs: a, rhs: b, .. } => a.uses_fp() || b.uses_fp(),
            BvExpr::Ite(c, t, e) => c.uses_fp() || t.uses_fp() || e.uses_fp(),
            BvExpr::Trunc65To64(w) | BvExpr::Bit64Of65(w) => w.uses_fp(),
            BvExpr::Param(_) | BvExpr::Const(_) | BvExpr::SymAddr(_) | BvExpr::HeapHandle(_) => {
                false
            }
        }
    }

    pub fn contains_heap_handle(&self) -> bool {
        match self {
            BvExpr::HeapHandle(_) => true,
            BvExpr::Param(_) | BvExpr::Const(_) | BvExpr::SymAddr(_) => false,
            BvExpr::Neg(a) | BvExpr::BitNot(a) | BvExpr::BoolNot(a)
            | BvExpr::CastInt { expr: a, .. } | BvExpr::FpNeg(a)
            | BvExpr::SignedRangeOverflow { expr: a, .. } | BvExpr::Sitofp(a)
            | BvExpr::Uitofp(a) | BvExpr::Fptosi(a) | BvExpr::Fptoui(a)
            | BvExpr::F64ToF32Bits(a) | BvExpr::F32BitsToF64(a) => a.contains_heap_handle(),
            BvExpr::Bin(_, a, b) | BvExpr::Cmp(_, a, b) | BvExpr::FpBin(_, a, b)
            | BvExpr::FpCmp(_, a, b) | BvExpr::Fp32Bin(_, a, b) | BvExpr::Umulh(a, b)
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

    pub fn collect_sym_addrs(&self, out: &mut BTreeSet<String>) {
        match self {
            BvExpr::SymAddr(s) => {
                out.insert(s.clone());
            }
            BvExpr::HeapHandle(hid) => {
                out.insert(format!("__tv_heap_{}", hid.unsigned_abs()));
            }
            BvExpr::Param(_) | BvExpr::Const(_) => {}
            BvExpr::Neg(a) | BvExpr::BitNot(a) | BvExpr::BoolNot(a)
            | BvExpr::CastInt { expr: a, .. } | BvExpr::FpNeg(a)
            | BvExpr::SignedRangeOverflow { expr: a, .. } | BvExpr::Sitofp(a)
            | BvExpr::Uitofp(a) | BvExpr::Fptosi(a) | BvExpr::Fptoui(a)
            | BvExpr::F64ToF32Bits(a) | BvExpr::F32BitsToF64(a) => a.collect_sym_addrs(out),
            BvExpr::Bin(_, a, b) | BvExpr::Cmp(_, a, b) | BvExpr::FpBin(_, a, b)
            | BvExpr::FpCmp(_, a, b) | BvExpr::Fp32Bin(_, a, b) | BvExpr::Umulh(a, b)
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
    pub fn is_strict_bool(&self) -> bool {
        match self {
            BvExpr::Const(0 | 1) | BvExpr::BoolNot(_) | BvExpr::Cmp(_, _, _)
            | BvExpr::FpCmp(_, _, _) | BvExpr::AddOverflow { .. } | BvExpr::SubOverflow { .. }
            | BvExpr::SignedRangeOverflow { .. } | BvExpr::MulOverflow { .. }
            | BvExpr::Bit64Of65(_) => true,
            BvExpr::Ite(_, t, f) => t.is_strict_bool() && f.is_strict_bool(),
            BvExpr::Bin("bvor" | "bvand" | "bvxor", a, b) => {
                a.is_strict_bool() && b.is_strict_bool()
            }
            _ => false,
        }
    }

    #[inline(never)]
    pub fn fold_cast_const(v: i64, bits: u8, signed: bool) -> i64 {
        if bits == 0 || bits >= 64 {
            return v;
        }
        let mask = (1u64 << bits) - 1;
        let low = (v as u64) & mask;
        if signed && (low & (1u64 << (bits - 1))) != 0 {
            (low | !mask) as i64
        } else {
            low as i64
        }
    }

    #[inline(never)]
    pub fn fold_bin_const(op: &str, x: i64, y: i64) -> Option<i64> {
        let s = y as u64;
        match op {
            "bvadd" => Some(x.wrapping_add(y)),
            "bvsub" => Some(x.wrapping_sub(y)),
            "bvmul" => Some(x.wrapping_mul(y)),
            "bvsdiv" if y != 0 && !(x == i64::MIN && y == -1) => Some(x.wrapping_div(y)),
            "bvudiv" if y != 0 => Some(((x as u64) / (y as u64)) as i64),
            "bvsrem" if y != 0 && !(x == i64::MIN && y == -1) => Some(x.wrapping_rem(y)),
            "bvurem" if y != 0 => Some(((x as u64) % (y as u64)) as i64),
            "bvand" => Some(x & y),
            "bvor" => Some(x | y),
            "bvxor" => Some(x ^ y),
            "bvshl" => Some(if s >= 64 { 0 } else { x.wrapping_shl(s as u32) }),
            "bvashr" => Some(if s >= 64 { if x < 0 { -1 } else { 0 } } else { x.wrapping_shr(s as u32) }),
            "bvlshr" => Some(if s >= 64 { 0 } else { ((x as u64).wrapping_shr(s as u32)) as i64 }),
            _ => None,
        }
    }

    #[inline(never)]
    pub fn fold_cmp_const(pred: &str, x: i64, y: i64) -> Option<bool> {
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
    pub fn fold_add_ov_const(x: i64, y: i64, bits: u8, signed: bool) -> i64 {
        let ov = if bits >= 64 {
            if signed { x.checked_add(y).is_none() } else { (x as u64).checked_add(y as u64).is_none() }
        } else if signed {
            let s = (x as i128) + (y as i128);
            s < -(1i128 << (bits - 1)) || s > (1i128 << (bits - 1)) - 1
        } else {
            (x as u64 as u128) + (y as u64 as u128) > (1u128 << bits) - 1
        };
        if ov { 1 } else { 0 }
    }

    #[inline(never)]
    pub fn fold_sub_ov_const(x: i64, y: i64, bits: u8, signed: bool) -> i64 {
        let ov = if !signed {
            (x as u64) < (y as u64)
        } else if bits >= 64 {
            x.checked_sub(y).is_none()
        } else {
            let s = (x as i128) - (y as i128);
            s < -(1i128 << (bits - 1)) || s > (1i128 << (bits - 1)) - 1
        };
        if ov { 1 } else { 0 }
    }

    /// Non-recursive single-level constant folding (O(1) stack, never re-walks already-built children).
    pub fn simplify_shallow(self) -> Self {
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
            BvExpr::CastInt { expr, bits, signed } => match *expr {
                BvExpr::Const(v) => BvExpr::Const(Self::fold_cast_const(v, bits, signed)),
                BvExpr::CastInt { expr: inner, bits: inner_bits, signed: inner_signed }
                    if (bits == inner_bits && signed == inner_signed)
                        || (bits > 0 && bits <= inner_bits) =>
                {
                    BvExpr::CastInt { expr: inner, bits, signed }
                }
                BvExpr::F64ToF32Bits(inner) if bits == 32 && !signed => BvExpr::F64ToF32Bits(inner),
                other if bits == 0 || bits >= 64 => other,
                other => BvExpr::CastInt { expr: Box::new(other), bits, signed },
            },
            BvExpr::Bin(op, a, b) => {
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (a.as_ref(), b.as_ref())
                    && let Some(res) = Self::fold_bin_const(op, *x, *y)
                {
                    return BvExpr::Const(res);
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
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (a.as_ref(), b.as_ref())
                    && let Some(bval) = Self::fold_cmp_const(pred, *x, *y)
                {
                    return BvExpr::Const(if bval { 1 } else { 0 });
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
            BvExpr::Umulh(a, b) => {
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (a.as_ref(), b.as_ref()) {
                    let prod = ((*x as u64) as u128) * ((*y as u64) as u128);
                    return BvExpr::Const((prod >> 64) as i64);
                }
                BvExpr::Umulh(a, b)
            }
            other => other,
        }
    }

    /// Recursive constant-folding and algebraic identity simplification.
    pub fn simplify(self) -> Self {
        match self {
            BvExpr::Neg(a) => BvExpr::Neg(Box::new(a.simplify())).simplify_shallow(),
            BvExpr::BitNot(a) => BvExpr::BitNot(Box::new(a.simplify())).simplify_shallow(),
            BvExpr::BoolNot(a) => BvExpr::BoolNot(Box::new(a.simplify())).simplify_shallow(),
            BvExpr::CastInt { expr, bits, signed } => {
                BvExpr::CastInt { expr: Box::new(expr.simplify()), bits, signed }.simplify_shallow()
            }
            BvExpr::Bin(op, a, b) => {
                BvExpr::Bin(op, Box::new(a.simplify()), Box::new(b.simplify())).simplify_shallow()
            }
            BvExpr::Cmp(pred, a, b) => {
                BvExpr::Cmp(pred, Box::new(a.simplify()), Box::new(b.simplify())).simplify_shallow()
            }
            BvExpr::Ite(c, t, e) => match c.simplify() {
                BvExpr::Const(v) => if v != 0 { t.simplify() } else { e.simplify() },
                other => {
                    let (lt, le) = (t.simplify(), e.simplify());
                    if lt == le { lt } else { BvExpr::Ite(Box::new(other), Box::new(lt), Box::new(le)) }
                }
            },
            BvExpr::AddOverflow { lhs, rhs, bits, signed } => BvExpr::AddOverflow {
                lhs: Box::new(lhs.simplify()),
                rhs: Box::new(rhs.simplify()),
                bits,
                signed,
            }
            .simplify_shallow(),
            BvExpr::SubOverflow { lhs, rhs, bits, signed } => BvExpr::SubOverflow {
                lhs: Box::new(lhs.simplify()),
                rhs: Box::new(rhs.simplify()),
                bits,
                signed,
            }
            .simplify_shallow(),
            BvExpr::SignedRangeOverflow { expr, bits } => {
                BvExpr::SignedRangeOverflow { expr: Box::new(expr.simplify()), bits }.simplify_shallow()
            }
            BvExpr::MulOverflow { lhs, rhs, signed } => BvExpr::MulOverflow {
                lhs: Box::new(lhs.simplify()),
                rhs: Box::new(rhs.simplify()),
                signed,
            }
            .simplify_shallow(),
            BvExpr::FpNeg(a) => BvExpr::FpNeg(Box::new(a.simplify())),
            BvExpr::FpBin(op, a, b) => {
                let (sa, sb) = (a.simplify(), b.simplify());
                // IEEE-754 binary64 RNE value identity: `fp.mul RNE x 2.0 == fp.add RNE x x`.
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
            BvExpr::FpCmp(pred, a, b) => {
                BvExpr::FpCmp(pred, Box::new(a.simplify()), Box::new(b.simplify()))
            }
            BvExpr::Trunc65To64(w) => match w.simplify() {
                Bv65Expr::Const(v) => BvExpr::Const(v as u64 as i64),
                other => BvExpr::Trunc65To64(Box::new(other)),
            },
            BvExpr::Bit64Of65(w) => match w.simplify() {
                Bv65Expr::Const(v) => BvExpr::Const(if (v & (1u128 << 64)) != 0 { 1 } else { 0 }),
                other => BvExpr::Bit64Of65(Box::new(other)),
            },
            BvExpr::Umulh(a, b) => {
                BvExpr::Umulh(Box::new(a.simplify()), Box::new(b.simplify())).simplify_shallow()
            }
            other => other,
        }
    }

    pub fn to_smt(&self) -> String {
        self.to_smt_with_fp_mode(BvSmtFpMode::IeeeBv)
    }

    pub fn to_smt_kova(&self) -> String {
        self.to_smt_with_fp_mode(BvSmtFpMode::HelperFpToBv)
    }

    pub fn to_smt_with_fp_mode(&self, fp_mode: BvSmtFpMode) -> String {
        let s = |e: &BvExpr| e.to_smt_with_fp_mode(fp_mode);
        let (bv64_wrap, bv32_wrap) = match fp_mode {
            BvSmtFpMode::IeeeBv => ("fp.to_ieee_bv", "fp.to_ieee_bv"),
            BvSmtFpMode::HelperFpToBv => ("fp_to_bv64", "fp_to_bv32"),
        };
        match self {
            BvExpr::Param(i) => format!("arg_{}", i),
            BvExpr::Const(v) => format!("#x{:016x}", *v as u64),
            BvExpr::SymAddr(name) => name.clone(),
            BvExpr::HeapHandle(hid) => format!("__tv_heap_{}", hid.unsigned_abs()),
            BvExpr::Neg(e) => format!("(bvneg {})", s(e)),
            BvExpr::BitNot(e) => format!("(bvnot {})", s(e)),
            BvExpr::BoolNot(e) => format!(
                "(ite (= {} #x0000000000000000) #x0000000000000001 #x0000000000000000)",
                s(e)
            ),
            BvExpr::Bin(op, a, b) => format!("({} {} {})", op, s(a), s(b)),
            BvExpr::Cmp(op, a, b) => {
                let pred = match *op {
                    "eq" => format!("(= {} {})", s(a), s(b)),
                    "ne" => format!("(not (= {} {}))", s(a), s(b)),
                    other => format!("({} {} {})", other, s(a), s(b)),
                };
                format!("(ite {} #x0000000000000001 #x0000000000000000)", pred)
            }
            BvExpr::Ite(c, t, e) => format!(
                "(ite (not (= {} #x0000000000000000)) {} {})",
                s(c), s(t), s(e)
            ),
            BvExpr::CastInt { expr, bits, signed } => {
                if *bits == 0 || *bits >= 64 {
                    s(expr)
                } else {
                    let ext = if *signed { "sign_extend" } else { "zero_extend" };
                    format!("((_ {} {}) ((_ extract {} 0) {}))", ext, 64 - bits, bits - 1, s(expr))
                }
            }
            BvExpr::FpNeg(a) => match fp_mode {
                BvSmtFpMode::IeeeBv => format!("(fp.to_ieee_bv (fp.neg ((_ to_fp 11 53) {})))", s(a)),
                BvSmtFpMode::HelperFpToBv => format!("(bvxor {} #x8000000000000000)", s(a)),
            },
            BvExpr::FpBin(op, a, b) => format!(
                "({} ({} RNE ((_ to_fp 11 53) {}) ((_ to_fp 11 53) {})))",
                bv64_wrap, op, s(a), s(b)
            ),
            BvExpr::FpCmp(pred, a, b) => {
                let (fa, fb) = (format!("((_ to_fp 11 53) {})", s(a)), format!("((_ to_fp 11 53) {})", s(b)));
                let cond = match *pred {
                    "oeq" => format!("(fp.eq {} {})", fa, fb),
                    "one" => format!("(and (not (fp.isNaN {})) (not (fp.isNaN {})) (not (fp.eq {} {})))", fa, fb, fa, fb),
                    "une" => format!("(not (fp.eq {} {}))", fa, fb),
                    "olt" => format!("(fp.lt {} {})", fa, fb),
                    "ole" => format!("(fp.leq {} {})", fa, fb),
                    "ogt" => format!("(fp.gt {} {})", fa, fb),
                    "oge" => format!("(fp.geq {} {})", fa, fb),
                    "ord" => format!("(and (not (fp.isNaN {})) (not (fp.isNaN {})))", fa, fb),
                    "uno" => format!("(or (fp.isNaN {}) (fp.isNaN {}))", fa, fb),
                    other => format!("(fp.{} {} {})", other, fa, fb),
                };
                format!("(ite {} #x0000000000000001 #x0000000000000000)", cond)
            }
            BvExpr::AddOverflow { lhs, rhs, bits, signed } => {
                let (a, b) = (s(lhs), s(rhs));
                if *bits >= 64 {
                    if *signed {
                        format!("(let ((__al {a}) (__ar {b})) (let ((__as (bvadd __al __ar))) (ite (bvslt (bvand (bvxor __al __as) (bvxor __ar __as)) #x0000000000000000) #x0000000000000001 #x0000000000000000)))")
                    } else {
                        format!("(let ((__al {a}) (__ar {b})) (ite (bvult (bvadd __al __ar) __al) #x0000000000000001 #x0000000000000000))")
                    }
                } else if *signed {
                    let (lo, hi) = ((-(1i64 << (bits - 1))) as u64, ((1i64 << (bits - 1)) - 1) as u64);
                    format!("(let ((__as (bvadd {a} {b}))) (ite (or (bvslt __as #x{lo:016x}) (bvsgt __as #x{hi:016x})) #x0000000000000001 #x0000000000000000))")
                } else {
                    let hi = (1u64 << bits) - 1;
                    format!("(ite (bvugt (bvadd {a} {b}) #x{hi:016x}) #x0000000000000001 #x0000000000000000)")
                }
            }
            BvExpr::SubOverflow { lhs, rhs, bits, signed } => {
                let (a, b) = (s(lhs), s(rhs));
                if !*signed {
                    format!("(ite (bvult {a} {b}) #x0000000000000001 #x0000000000000000)")
                } else if *bits >= 64 {
                    format!("(let ((__sl {a}) (__sr {b})) (let ((__sd (bvsub __sl __sr))) (ite (bvslt (bvand (bvxor __sl __sr) (bvxor __sl __sd)) #x0000000000000000) #x0000000000000001 #x0000000000000000)))")
                } else {
                    let (lo, hi) = ((-(1i64 << (bits - 1))) as u64, ((1i64 << (bits - 1)) - 1) as u64);
                    format!("(let ((__sd (bvsub {a} {b}))) (ite (or (bvslt __sd #x{lo:016x}) (bvsgt __sd #x{hi:016x})) #x0000000000000001 #x0000000000000000))")
                }
            }
            BvExpr::SignedRangeOverflow { expr, bits } => {
                let e = s(expr);
                let (lo, hi) = ((-(1i64 << (bits - 1))) as u64, ((1i64 << (bits - 1)) - 1) as u64);
                format!("(let ((__sr {e})) (ite (or (bvslt __sr #x{lo:016x}) (bvsgt __sr #x{hi:016x})) #x0000000000000001 #x0000000000000000))")
            }
            BvExpr::MulOverflow { lhs, rhs, signed } => {
                let const_factor = match (lhs.as_ref(), rhs.as_ref()) {
                    (BvExpr::Const(c), other) | (other, BvExpr::Const(c)) => Some((*c, other)),
                    _ => None,
                };
                if let Some((c, other)) = const_factor {
                    let x = s(other);
                    if *signed {
                        if c == 0 || c == 1 {
                            return "#x0000000000000000".to_string();
                        }
                        if c == -1 {
                            return format!("(ite (= {x} #x8000000000000000) #x0000000000000001 #x0000000000000000)");
                        }
                        let (lo, hi) = if c > 0 { (i64::MIN / c, i64::MAX / c) } else { (i64::MAX / c, i64::MIN / c) };
                        return format!("(let ((__mx {x})) (ite (or (bvslt __mx #x{:016x}) (bvsgt __mx #x{:016x})) #x0000000000000001 #x0000000000000000))", lo as u64, hi as u64);
                    } else {
                        let cu = c as u64;
                        if cu == 0 || cu == 1 {
                            return "#x0000000000000000".to_string();
                        }
                        return format!("(ite (bvugt {x} #x{:016x}) #x0000000000000001 #x0000000000000000)", u64::MAX / cu);
                    }
                }
                let ext = if *signed { "sign_extend" } else { "zero_extend" };
                let (a, b) = (s(lhs), s(rhs));
                format!("(let ((__ml {a}) (__mr {b})) (ite (not (= ((_ {ext} 64) (bvmul __ml __mr)) (bvmul ((_ {ext} 64) __ml) ((_ {ext} 64) __mr)))) #x0000000000000001 #x0000000000000000))")
            }
            BvExpr::Trunc65To64(w) => format!("((_ extract 63 0) {})", w.to_smt_with_fp_mode(fp_mode)),
            BvExpr::Bit64Of65(w) => format!(
                "(ite (= ((_ extract 64 64) {}) #b1) #x0000000000000001 #x0000000000000000)",
                w.to_smt_with_fp_mode(fp_mode)
            ),
            BvExpr::Sitofp(a) => format!("({} ((_ to_fp 11 53) RNE {}))", bv64_wrap, s(a)),
            BvExpr::Uitofp(a) => format!("({} ((_ to_fp_unsigned 11 53) RNE {}))", bv64_wrap, s(a)),
            BvExpr::Fptosi(a) => format!("((_ fp.to_sbv 64) RTZ ((_ to_fp 11 53) {}))", s(a)),
            BvExpr::Fptoui(a) => format!("((_ fp.to_ubv 64) RTZ ((_ to_fp 11 53) {}))", s(a)),
            BvExpr::F64ToF32Bits(a) => format!(
                "((_ zero_extend 32) ({} ((_ to_fp 8 24) RNE ((_ to_fp 11 53) {}))))",
                bv32_wrap, s(a)
            ),
            BvExpr::F32BitsToF64(a) => format!(
                "({} ((_ to_fp 11 53) RNE ((_ to_fp 8 24) ((_ extract 31 0) {}))))",
                bv64_wrap, s(a)
            ),
            BvExpr::Fp32Bin(op, a, b) => format!(
                "((_ zero_extend 32) ({} ({} RNE ((_ to_fp 8 24) ((_ extract 31 0) {})) ((_ to_fp 8 24) ((_ extract 31 0) {})))))",
                bv32_wrap, op, s(a), s(b)
            ),
            BvExpr::Umulh(a, b) => format!(
                "((_ extract 127 64) (bvmul ((_ zero_extend 64) {}) ((_ zero_extend 64) {})))",
                s(a), s(b)
            ),
        }
    }

    pub fn subst_param(&self, target_idx: usize, rep: &BvExpr) -> BvExpr {
        let sub = |e: &BvExpr| Box::new(e.subst_param(target_idx, rep));
        match self {
            BvExpr::Param(i) if *i == target_idx => rep.clone(),
            BvExpr::Param(i) => BvExpr::Param(*i),
            BvExpr::Const(c) => BvExpr::Const(*c),
            BvExpr::SymAddr(s) => BvExpr::SymAddr(s.clone()),
            BvExpr::HeapHandle(h) => BvExpr::HeapHandle(*h),
            BvExpr::Neg(a) => BvExpr::Neg(sub(a)),
            BvExpr::BitNot(a) => BvExpr::BitNot(sub(a)),
            BvExpr::BoolNot(a) => BvExpr::BoolNot(sub(a)),
            BvExpr::Bin(op, a, b) => BvExpr::Bin(op, sub(a), sub(b)),
            BvExpr::Cmp(op, a, b) => BvExpr::Cmp(op, sub(a), sub(b)),
            BvExpr::Ite(c, t, e) => BvExpr::Ite(sub(c), sub(t), sub(e)),
            BvExpr::CastInt { expr, bits, signed } => {
                BvExpr::CastInt { expr: sub(expr), bits: *bits, signed: *signed }
            }
            BvExpr::FpNeg(a) => BvExpr::FpNeg(sub(a)),
            BvExpr::FpBin(op, a, b) => BvExpr::FpBin(op, sub(a), sub(b)),
            BvExpr::FpCmp(op, a, b) => BvExpr::FpCmp(op, sub(a), sub(b)),
            BvExpr::AddOverflow { lhs, rhs, bits, signed } => {
                BvExpr::AddOverflow { lhs: sub(lhs), rhs: sub(rhs), bits: *bits, signed: *signed }
            }
            BvExpr::SubOverflow { lhs, rhs, bits, signed } => {
                BvExpr::SubOverflow { lhs: sub(lhs), rhs: sub(rhs), bits: *bits, signed: *signed }
            }
            BvExpr::MulOverflow { lhs, rhs, signed } => {
                BvExpr::MulOverflow { lhs: sub(lhs), rhs: sub(rhs), signed: *signed }
            }
            BvExpr::SignedRangeOverflow { expr, bits } => {
                BvExpr::SignedRangeOverflow { expr: sub(expr), bits: *bits }
            }
            BvExpr::Trunc65To64(w) => BvExpr::Trunc65To64(Box::new(w.subst_param(target_idx, rep))),
            BvExpr::Bit64Of65(w) => BvExpr::Bit64Of65(Box::new(w.subst_param(target_idx, rep))),
            BvExpr::Sitofp(a) => BvExpr::Sitofp(sub(a)),
            BvExpr::Uitofp(a) => BvExpr::Uitofp(sub(a)),
            BvExpr::Fptosi(a) => BvExpr::Fptosi(sub(a)),
            BvExpr::Fptoui(a) => BvExpr::Fptoui(sub(a)),
            BvExpr::F64ToF32Bits(a) => BvExpr::F64ToF32Bits(sub(a)),
            BvExpr::F32BitsToF64(a) => BvExpr::F32BitsToF64(sub(a)),
            BvExpr::Fp32Bin(op, a, b) => BvExpr::Fp32Bin(op, sub(a), sub(b)),
            BvExpr::Umulh(a, b) => BvExpr::Umulh(sub(a), sub(b)),
        }
    }
}

/// Symbolic execution outcome for a scalar path: a 64-bit value paired with a 0/1 trap predicate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymOutcome {
    pub val: BvExpr,
    pub trap: BvExpr,
}

impl SymOutcome {
    pub fn with_trap(val: BvExpr, trap: BvExpr) -> Self {
        Self { val: val.simplify(), trap: bv_bool(trap) }
    }

    pub fn trapped() -> Self {
        Self { val: BvExpr::Const(0), trap: BvExpr::Const(1) }
    }

    pub fn uses_fp(&self) -> bool {
        self.val.uses_fp() || self.trap.uses_fp()
    }

    pub fn ite(cond: BvExpr, then_o: SymOutcome, else_o: SymOutcome) -> Self {
        let sc = cond.simplify();
        if let BvExpr::Const(k) = sc {
            return if k != 0 { then_o } else { else_o };
        }
        let val = BvExpr::Ite(Box::new(sc.clone()), Box::new(then_o.val), Box::new(else_o.val)).simplify();
        let trap = bv_bool(BvExpr::Ite(Box::new(sc), Box::new(then_o.trap), Box::new(else_o.trap)).simplify());
        Self { val, trap }
    }
}

pub fn canonical_param_bv(idx: usize, ty: MirType) -> BvExpr {
    let p = BvExpr::Param(idx);
    if ty == MirType::Bool {
        BvExpr::CastInt { expr: Box::new(p), bits: 1, signed: false }
    } else if let Some((bits @ (8 | 16 | 32), signed)) = ty.int_spec() {
        BvExpr::CastInt { expr: Box::new(p), bits, signed }
    } else {
        p
    }
}

pub fn bv_bool(e: BvExpr) -> BvExpr {
    let s = e.simplify();
    match &s {
        BvExpr::Const(0) => BvExpr::Const(0),
        BvExpr::Const(_) => BvExpr::Const(1),
        _ if s.is_strict_bool() => s,
        _ => BvExpr::Cmp("ne", Box::new(s), Box::new(BvExpr::Const(0))).simplify(),
    }
}

pub fn bv_or(a: BvExpr, b: BvExpr) -> BvExpr {
    let (sa, sb) = (bv_bool(a), bv_bool(b));
    match (&sa, &sb) {
        (BvExpr::Const(0), _) => sb,
        (_, BvExpr::Const(0)) => sa,
        (BvExpr::Const(_), _) | (_, BvExpr::Const(_)) => BvExpr::Const(1),
        _ if sa == sb => sa,
        _ => BvExpr::Ite(Box::new(sa), Box::new(BvExpr::Const(1)), Box::new(sb)).simplify(),
    }
}

pub fn bv_and(a: BvExpr, b: BvExpr) -> BvExpr {
    let (sa, sb) = (bv_bool(a), bv_bool(b));
    match (&sa, &sb) {
        (BvExpr::Const(0), _) | (_, BvExpr::Const(0)) => BvExpr::Const(0),
        (BvExpr::Const(_), _) => sb,
        (_, BvExpr::Const(_)) => sa,
        _ if sa == sb => sa,
        _ => BvExpr::Ite(Box::new(sa), Box::new(sb), Box::new(BvExpr::Const(0))).simplify(),
    }
}

pub fn bv_or_bool(a: BvExpr, b: BvExpr) -> BvExpr {
    match (&a, &b) {
        (BvExpr::Const(0), _) => b,
        (_, BvExpr::Const(0)) => a,
        (BvExpr::Const(_), _) | (_, BvExpr::Const(_)) => BvExpr::Const(1),
        _ => BvExpr::Ite(Box::new(a), Box::new(BvExpr::Const(1)), Box::new(b)),
    }
}

pub fn bv_and_bool(a: BvExpr, b: BvExpr) -> BvExpr {
    match (&a, &b) {
        (BvExpr::Const(0), _) | (_, BvExpr::Const(0)) => BvExpr::Const(0),
        (BvExpr::Const(_), _) => b,
        (_, BvExpr::Const(_)) => a,
        _ => BvExpr::Ite(Box::new(a), Box::new(b), Box::new(BvExpr::Const(0))),
    }
}

pub fn sadd64_ovf(a: &BvExpr, b: &BvExpr) -> BvExpr {
    BvExpr::AddOverflow { lhs: Box::new(a.clone()), rhs: Box::new(b.clone()), bits: 64, signed: true }.simplify()
}

pub fn ssub64_ovf(a: &BvExpr, b: &BvExpr) -> BvExpr {
    BvExpr::SubOverflow { lhs: Box::new(a.clone()), rhs: Box::new(b.clone()), bits: 64, signed: true }.simplify()
}

pub fn smul64_ovf(a: &BvExpr, b: &BvExpr) -> BvExpr {
    BvExpr::MulOverflow { lhs: Box::new(a.clone()), rhs: Box::new(b.clone()), signed: true }.simplify()
}

pub fn sneg64_ovf(a: &BvExpr) -> BvExpr {
    BvExpr::Cmp("eq", Box::new(a.clone()), Box::new(BvExpr::Const(i64::MIN))).simplify()
}

pub fn mir_arith_trap(op: &str, l: &BvExpr, r: &BvExpr, res: &BvExpr, width: Option<(u8, bool)>) -> BvExpr {
    let (bits, signed) = width.unwrap_or((64, true));
    match op {
        "Add" | "+" => BvExpr::AddOverflow { lhs: Box::new(l.clone()), rhs: Box::new(r.clone()), bits, signed }.simplify(),
        "Sub" | "-" => BvExpr::SubOverflow { lhs: Box::new(l.clone()), rhs: Box::new(r.clone()), bits, signed }.simplify(),
        _ => match width {
            Some((64, false)) => BvExpr::MulOverflow { lhs: Box::new(l.clone()), rhs: Box::new(r.clone()), signed: false }.simplify(),
            Some((b @ (8 | 16 | 32), true)) => BvExpr::SignedRangeOverflow { expr: Box::new(res.clone()), bits: b }.simplify(),
            Some((b @ (8 | 16 | 32), false)) => {
                BvExpr::Cmp("bvugt", Box::new(res.clone()), Box::new(BvExpr::Const(((1u64 << b) - 1) as i64))).simplify()
            }
            _ => smul64_ovf(l, r),
        },
    }
}

pub fn mir_neg_checked(v: &BvExpr, width: Option<(u8, bool)>) -> (BvExpr, BvExpr) {
    match width {
        Some((_, false)) => (BvExpr::Const(0), BvExpr::Cmp("ne", Box::new(v.clone()), Box::new(BvExpr::Const(0))).simplify()),
        Some((bits @ (8 | 16 | 32), true)) => {
            let ov = BvExpr::Cmp("eq", Box::new(v.clone()), Box::new(BvExpr::Const(-(1i64 << (bits - 1))))).simplify();
            (BvExpr::Neg(Box::new(v.clone())).simplify(), ov)
        }
        _ => (BvExpr::Neg(Box::new(v.clone())).simplify(), sneg64_ovf(v)),
    }
}

pub fn mir_div_trap(
    l: &BvExpr,
    r: &BvExpr,
    is_unsigned: bool,
    width: Option<(u8, bool)>,
    need_div0: bool,
    need_min_m1: bool,
) -> BvExpr {
    let mut trap = BvExpr::Const(0);
    if need_div0 {
        trap = bv_or(trap, BvExpr::Cmp("eq", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify());
    }
    if need_min_m1 && !is_unsigned {
        let min_v = match width {
            Some((bits @ (8 | 16 | 32), true)) => -(1i64 << (bits - 1)),
            _ => i64::MIN,
        };
        let is_min = BvExpr::Cmp("eq", Box::new(l.clone()), Box::new(BvExpr::Const(min_v))).simplify();
        let is_m1 = BvExpr::Cmp("eq", Box::new(r.clone()), Box::new(BvExpr::Const(-1))).simplify();
        trap = bv_or(trap, bv_and(is_min, is_m1));
    }
    trap
}

pub fn mir_shift_trap(r: &BvExpr, width: Option<(u8, bool)>) -> BvExpr {
    let shift_bits = width.map(|(b, _)| b as i64).unwrap_or(64);
    BvExpr::Cmp("bvuge", Box::new(r.clone()), Box::new(BvExpr::Const(shift_bits))).simplify()
}

/// Compact MIR unary trap predicate for LLVM TV (O(1) `simplify_shallow`).
#[inline(never)]
pub fn compute_mir_unary_trap(
    f: &MirFunction,
    dst: MirVal,
    op: &str,
    v: &BvExpr,
    is_fp: bool,
    checked_overflow: bool,
) -> Option<BvExpr> {
    if !is_fp && matches!(op, "-" | "Neg") && checked_overflow && !f.proved_no_overflow_vals.contains(&dst) {
        let min_v = match f.val_int_widths.get(&dst).copied() {
            Some((bits @ (8 | 16 | 32), true)) => -(1i64 << (bits - 1)),
            _ => i64::MIN,
        };
        return Some(BvExpr::Cmp("eq", Box::new(v.clone()), Box::new(BvExpr::Const(min_v))).simplify_shallow());
    }
    None
}

/// Compact MIR binary trap predicate for LLVM TV (O(1) `simplify_shallow`).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub fn compute_mir_binop_trap(
    f: &MirFunction,
    dst: MirVal,
    op: &str,
    l: &BvExpr,
    r: &BvExpr,
    is_fp: bool,
    checked_overflow: bool,
    proved_no_overflow: bool,
    proved_nonzero_div: bool,
) -> Option<BvExpr> {
    if is_fp || !checked_overflow {
        return None;
    }
    let width = f.val_int_widths.get(&dst).copied();
    let (bits, signed) = width.unwrap_or((64, true));
    match op {
        "+" | "Add" if !proved_no_overflow => {
            Some(BvExpr::AddOverflow { lhs: Box::new(l.clone()), rhs: Box::new(r.clone()), bits, signed }.simplify_shallow())
        }
        "-" | "Sub" if !proved_no_overflow => {
            Some(BvExpr::SubOverflow { lhs: Box::new(l.clone()), rhs: Box::new(r.clone()), bits, signed }.simplify_shallow())
        }
        "*" | "Mul" if !proved_no_overflow => {
            let trap_c = match width {
                Some((64, false)) => BvExpr::MulOverflow { lhs: Box::new(l.clone()), rhs: Box::new(r.clone()), signed: false },
                Some((b @ (8 | 16 | 32), true)) => {
                    let raw = BvExpr::Bin("bvmul", Box::new(l.clone()), Box::new(r.clone())).simplify_shallow();
                    BvExpr::SignedRangeOverflow { expr: Box::new(raw), bits: b }
                }
                Some((b @ (8 | 16 | 32), false)) => {
                    let raw = BvExpr::Bin("bvmul", Box::new(l.clone()), Box::new(r.clone())).simplify_shallow();
                    BvExpr::Cmp("bvugt", Box::new(raw), Box::new(BvExpr::Const(((1u64 << b) - 1) as i64)))
                }
                _ => BvExpr::MulOverflow { lhs: Box::new(l.clone()), rhs: Box::new(r.clone()), signed: true },
            };
            Some(trap_c.simplify_shallow())
        }
        "/" | "Div" | "%" | "Mod" => {
            let mut acc = BvExpr::Const(0);
            if !proved_nonzero_div {
                acc = bv_or_bool(acc, BvExpr::Cmp("eq", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify_shallow());
            }
            if !proved_no_overflow && signed {
                let min_v = if matches!(bits, 8 | 16 | 32) { -(1i64 << (bits - 1)) } else { i64::MIN };
                let is_min = BvExpr::Cmp("eq", Box::new(l.clone()), Box::new(BvExpr::Const(min_v))).simplify_shallow();
                let is_m1 = BvExpr::Cmp("eq", Box::new(r.clone()), Box::new(BvExpr::Const(-1))).simplify_shallow();
                acc = bv_or_bool(acc, bv_and_bool(is_min, is_m1));
            }
            (acc != BvExpr::Const(0)).then_some(acc)
        }
        "UDiv" | "UMod" if !proved_nonzero_div => {
            Some(BvExpr::Cmp("eq", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify_shallow())
        }
        "<<" | "Shl" | ">>" | "Shr" | "UShr" if !proved_no_overflow => {
            Some(BvExpr::Cmp("bvuge", Box::new(r.clone()), Box::new(BvExpr::Const(bits as i64))).simplify_shallow())
        }
        _ => None,
    }
}

pub fn encode_mir_fp_binop(op: &str, l: BvExpr, r: BvExpr, is_f32: bool) -> Result<BvExpr, String> {
    let f32_wrap = |smt_op: &'static str, l: BvExpr, r: BvExpr| {
        BvExpr::F32BitsToF64(Box::new(BvExpr::Fp32Bin(
            smt_op,
            Box::new(BvExpr::F64ToF32Bits(Box::new(l))),
            Box::new(BvExpr::F64ToF32Bits(Box::new(r))),
        )))
    };
    match op {
        "Add" | "+" if is_f32 => Ok(f32_wrap("fp.add", l, r)),
        "Sub" | "-" if is_f32 => Ok(f32_wrap("fp.sub", l, r)),
        "Mul" | "*" if is_f32 => Ok(f32_wrap("fp.mul", l, r)),
        "Div" | "/" if is_f32 => Ok(f32_wrap("fp.div", l, r)),
        "Add" | "+" => Ok(BvExpr::FpBin("fp.add", Box::new(l), Box::new(r))),
        "Sub" | "-" => Ok(BvExpr::FpBin("fp.sub", Box::new(l), Box::new(r))),
        "Mul" | "*" => Ok(BvExpr::FpBin("fp.mul", Box::new(l), Box::new(r))),
        "Div" | "/" => Ok(BvExpr::FpBin("fp.div", Box::new(l), Box::new(r))),
        "Eq" | "==" => Ok(BvExpr::FpCmp("oeq", Box::new(l), Box::new(r))),
        "Ne" | "!=" => Ok(BvExpr::FpCmp("une", Box::new(l), Box::new(r))),
        "Lt" | "<" => Ok(BvExpr::FpCmp("olt", Box::new(l), Box::new(r))),
        "Le" | "<=" => Ok(BvExpr::FpCmp("ole", Box::new(l), Box::new(r))),
        "Gt" | ">" => Ok(BvExpr::FpCmp("ogt", Box::new(l), Box::new(r))),
        "Ge" | ">=" => Ok(BvExpr::FpCmp("oge", Box::new(l), Box::new(r))),
        other => Err(format!("unsupported MIR float binop `{}`", other)),
    }
}

pub fn encode_mir_pure_int_binop(op: &str, l: BvExpr, r: BvExpr) -> Option<BvExpr> {
    Some(match op {
        "BitAnd" | "&" => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
        "BitOr" | "|" => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
        "BitXor" | "^" => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
        "Eq" | "==" => BvExpr::Cmp("eq", Box::new(l), Box::new(r)),
        "Ne" | "!=" => BvExpr::Cmp("ne", Box::new(l), Box::new(r)),
        "Lt" | "<" => BvExpr::Cmp("bvslt", Box::new(l), Box::new(r)),
        "Le" | "<=" => BvExpr::Cmp("bvsle", Box::new(l), Box::new(r)),
        "Gt" | ">" => BvExpr::Cmp("bvsgt", Box::new(l), Box::new(r)),
        "Ge" | ">=" => BvExpr::Cmp("bvsge", Box::new(l), Box::new(r)),
        "ULt" => BvExpr::Cmp("bvult", Box::new(l), Box::new(r)),
        "ULe" => BvExpr::Cmp("bvule", Box::new(l), Box::new(r)),
        "UGt" => BvExpr::Cmp("bvugt", Box::new(l), Box::new(r)),
        "UGe" => BvExpr::Cmp("bvuge", Box::new(l), Box::new(r)),
        "And" | "&&" => BvExpr::Ite(
            Box::new(l),
            Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
            Box::new(BvExpr::Const(0)),
        ),
        "Or" | "||" => BvExpr::Ite(
            Box::new(l),
            Box::new(BvExpr::Const(1)),
            Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
        ),
        _ => return None,
    })
}

pub fn mir_rot_op(is_left: bool, x: &BvExpr, n: &BvExpr, width: Option<(u8, bool)>) -> BvExpr {
    let (bits, signed) = width.unwrap_or((64, true));
    let narrow = matches!(bits, 8 | 16 | 32);
    let w = if narrow { bits as i64 } else { 64 };
    let mask = w - 1;
    let base = if narrow {
        BvExpr::CastInt { expr: Box::new(x.clone()), bits, signed: false }.simplify()
    } else {
        x.clone()
    };
    let k = BvExpr::Bin("bvand", Box::new(n.clone()), Box::new(BvExpr::Const(mask))).simplify();
    let inv = BvExpr::Bin(
        "bvand",
        Box::new(BvExpr::Bin("bvsub", Box::new(BvExpr::Const(w)), Box::new(k.clone()))),
        Box::new(BvExpr::Const(mask)),
    )
    .simplify();
    let (op1, op2) = if is_left { ("bvshl", "bvlshr") } else { ("bvlshr", "bvshl") };
    let raw = BvExpr::Bin(
        "bvor",
        Box::new(BvExpr::Bin(op1, Box::new(base.clone()), Box::new(k))),
        Box::new(BvExpr::Bin(op2, Box::new(base), Box::new(inv))),
    )
    .simplify();
    if narrow {
        BvExpr::CastInt { expr: Box::new(raw), bits, signed }.simplify()
    } else {
        raw
    }
}

pub fn mir_saturating_op(op: &str, l: &BvExpr, r: &BvExpr, width: Option<(u8, bool)>) -> BvExpr {
    let (bits, signed) = width.unwrap_or((64, true));
    let smt_op = match op {
        "saturating_add" => "bvadd",
        "saturating_sub" => "bvsub",
        _ => "bvmul",
    };
    let raw = BvExpr::Bin(smt_op, Box::new(l.clone()), Box::new(r.clone())).simplify();
    if matches!(bits, 8 | 16 | 32) {
        if signed {
            let (lo, hi) = (BvExpr::Const(-(1i64 << (bits - 1))), BvExpr::Const((1i64 << (bits - 1)) - 1));
            let c1 = BvExpr::Ite(
                Box::new(BvExpr::Cmp("bvslt", Box::new(raw.clone()), Box::new(lo.clone())).simplify()),
                Box::new(lo),
                Box::new(raw),
            ).simplify();
            return BvExpr::Ite(
                Box::new(BvExpr::Cmp("bvsgt", Box::new(c1.clone()), Box::new(hi.clone())).simplify()),
                Box::new(hi),
                Box::new(c1),
            ).simplify();
        }
        if op == "saturating_sub" {
            let under = BvExpr::Cmp("bvult", Box::new(l.clone()), Box::new(r.clone())).simplify();
            return BvExpr::Ite(Box::new(under), Box::new(BvExpr::Const(0)), Box::new(raw)).simplify();
        }
        let hi = BvExpr::Const(((1u64 << bits) - 1) as i64);
        let over = BvExpr::Cmp("bvugt", Box::new(raw.clone()), Box::new(hi.clone())).simplify();
        return BvExpr::Ite(Box::new(over), Box::new(hi), Box::new(raw)).simplify();
    }
    if !signed {
        let (cond, bound) = match op {
            "saturating_add" => (BvExpr::Cmp("bvult", Box::new(raw.clone()), Box::new(l.clone())).simplify(), -1),
            "saturating_sub" => (BvExpr::Cmp("bvult", Box::new(l.clone()), Box::new(r.clone())).simplify(), 0),
            _ => (BvExpr::Cmp("ne", Box::new(BvExpr::Umulh(Box::new(l.clone()), Box::new(r.clone())).simplify()), Box::new(BvExpr::Const(0))).simplify(), -1),
        };
        return BvExpr::Ite(Box::new(cond), Box::new(BvExpr::Const(bound)), Box::new(raw)).simplify();
    }
    let (imin, imax) = (BvExpr::Const(i64::MIN), BvExpr::Const(i64::MAX));
    match op {
        "saturating_add" => {
            let b_neg = BvExpr::Cmp("bvslt", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify();
            let sat = BvExpr::Ite(Box::new(b_neg), Box::new(imin), Box::new(imax)).simplify();
            BvExpr::Ite(Box::new(sadd64_ovf(l, r)), Box::new(sat), Box::new(raw)).simplify()
        }
        "saturating_sub" => {
            let b_neg = BvExpr::Cmp("bvslt", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify();
            let sat = BvExpr::Ite(Box::new(b_neg), Box::new(imax), Box::new(imin)).simplify();
            BvExpr::Ite(Box::new(ssub64_ovf(l, r)), Box::new(sat), Box::new(raw)).simplify()
        }
        _ => {
            // Keep `Umulh`-based signed high-word identity (`smulh(l, r) != (l*r) >>a 63`) so Z3
            // matches Kova's `intrin.umulh.i64` lowering algebraically without 2^128 bit-blasting.
            let c63 = BvExpr::Const(63);
            let uhi = BvExpr::Umulh(Box::new(l.clone()), Box::new(r.clone())).simplify();
            let sa = BvExpr::Bin("bvashr", Box::new(l.clone()), Box::new(c63.clone())).simplify();
            let sb = BvExpr::Bin("bvashr", Box::new(r.clone()), Box::new(c63.clone())).simplify();
            let ab = BvExpr::Bin("bvand", Box::new(sa), Box::new(r.clone())).simplify();
            let ba = BvExpr::Bin("bvand", Box::new(sb), Box::new(l.clone())).simplify();
            let t1 = BvExpr::Bin("bvsub", Box::new(uhi), Box::new(ab)).simplify();
            let shi = BvExpr::Bin("bvsub", Box::new(t1), Box::new(ba)).simplify();
            let lo_sign = BvExpr::Bin("bvashr", Box::new(raw.clone()), Box::new(c63)).simplify();
            let ov = BvExpr::Cmp("ne", Box::new(shi), Box::new(lo_sign)).simplify();
            let xsign = BvExpr::Bin("bvxor", Box::new(l.clone()), Box::new(r.clone())).simplify();
            let neg = BvExpr::Cmp("bvslt", Box::new(xsign), Box::new(BvExpr::Const(0))).simplify();
            let sat = BvExpr::Ite(Box::new(neg), Box::new(imin), Box::new(imax)).simplify();
            BvExpr::Ite(Box::new(ov), Box::new(sat), Box::new(raw)).simplify()
        }
    }
}
