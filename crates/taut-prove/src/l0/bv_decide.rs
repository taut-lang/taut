//! In-Process `bv_decide` Lite Bitvector Decision Engine for `L0Fast` (`S3`).
//!
//! Discharges fixed-width / non-negative bit-manipulation obligations in microseconds without
//! spawning Z3:
//! - Exact bit-level known-bits `(must_1, poss_1)` propagation including exact carry-interval addition
//! - Disjoint bitmask proofs `(a & b) == 0` emitting verified `KernelRule::BvBoundsUnsat`
//! - Mask containment `(x & m) <= m` (`m >= 0`), OR monotonicity `(x | y) >= x` (`x, y >= 0`)
//! - Shift-alignment proofs `((x >> k) << k) <= x` (`x >= 0`)
//! - Known-bit conflict disproofs/disequalities (`(x | 1) != 0`, `(x & mask) != c`)
//! - Small-domain (`<= 256` values) single-variable exact bitvector exhaustive decision

use super::*;
use crate::proof_kernel::{FarkasLinearLe, KernelBvOp, KernelRule, verify_kernel_rule};

/// Exact known-bits addition for two non-negative signed 64-bit integers `a` and `b`
/// satisfying `(a & a_must) == a_must`, `(a & !a_poss) == 0` (and similarly for `b`).
///
/// Returns `Some((out_must, out_poss))` with `out_poss <= i64::MAX as u64` if `a + b` is
/// guaranteed not to overflow bit 62 (non-negative signed 64-bit), or `None` otherwise.
pub fn known_bits_add(
    a_must: u64,
    a_poss: u64,
    b_must: u64,
    b_poss: u64,
) -> Option<(u64, u64)> {
    if (a_must & !a_poss) != 0
        || (b_must & !b_poss) != 0
        || a_poss > i64::MAX as u64
        || b_poss > i64::MAX as u64
    {
        return None;
    }
    let mut out_must = 0u64;
    let mut out_poss = 0u64;
    let mut c_min = 0u32;
    let mut c_max = 0u32;
    for bit in 0..63u32 {
        let a_min = ((a_must >> bit) & 1) as u32;
        let a_max = ((a_poss >> bit) & 1) as u32;
        let b_min = ((b_must >> bit) & 1) as u32;
        let b_max = ((b_poss >> bit) & 1) as u32;
        let s_min = a_min + b_min + c_min;
        let s_max = a_max + b_max + c_max;
        if s_min == s_max {
            if (s_min & 1) == 1 {
                out_must |= 1u64 << bit;
                out_poss |= 1u64 << bit;
            }
        } else {
            out_poss |= 1u64 << bit;
        }
        c_min = s_min >> 1;
        c_max = s_max >> 1;
    }
    if c_max > 0 {
        return None;
    }
    Some((out_must, out_poss))
}

fn bv_farkas_cmp(
    op: BinOp,
    lm: u64,
    lp: u64,
    rm: u64,
    rp: u64,
) -> Option<KernelRule> {
    let lm_i = i64::try_from(lm).ok()?;
    let lp_i = i64::try_from(lp).ok()?;
    let rm_i = i64::try_from(rm).ok()?;
    let rp_i = i64::try_from(rp).ok()?;
    let rule = match op {
        BinOp::Lt if lp_i < rm_i => KernelRule::FarkasUnsat {
            constraints: vec![
                FarkasLinearLe { terms: vec![("bv_l".into(), 1)], rhs: lp_i },
                FarkasLinearLe { terms: vec![("bv_r".into(), -1)], rhs: -rm_i },
                FarkasLinearLe { terms: vec![("bv_l".into(), -1), ("bv_r".into(), 1)], rhs: 0 },
            ],
            multipliers: vec![1, 1, 1],
        },
        BinOp::Le if lp_i <= rm_i => KernelRule::FarkasUnsat {
            constraints: vec![
                FarkasLinearLe { terms: vec![("bv_l".into(), 1)], rhs: lp_i },
                FarkasLinearLe { terms: vec![("bv_r".into(), -1)], rhs: -rm_i },
                FarkasLinearLe { terms: vec![("bv_l".into(), -1), ("bv_r".into(), 1)], rhs: -1 },
            ],
            multipliers: vec![1, 1, 1],
        },
        BinOp::Gt if lm_i > rp_i => KernelRule::FarkasUnsat {
            constraints: vec![
                FarkasLinearLe { terms: vec![("bv_l".into(), -1)], rhs: -lm_i },
                FarkasLinearLe { terms: vec![("bv_r".into(), 1)], rhs: rp_i },
                FarkasLinearLe { terms: vec![("bv_l".into(), 1), ("bv_r".into(), -1)], rhs: 0 },
            ],
            multipliers: vec![1, 1, 1],
        },
        BinOp::Ge if lm_i >= rp_i => KernelRule::FarkasUnsat {
            constraints: vec![
                FarkasLinearLe { terms: vec![("bv_l".into(), -1)], rhs: -lm_i },
                FarkasLinearLe { terms: vec![("bv_r".into(), 1)], rhs: rp_i },
                FarkasLinearLe { terms: vec![("bv_l".into(), 1), ("bv_r".into(), -1)], rhs: -1 },
            ],
            multipliers: vec![1, 1, 1],
        },
        BinOp::Ne if lp_i < rm_i => KernelRule::FarkasUnsat {
            constraints: vec![
                FarkasLinearLe { terms: vec![("bv_l".into(), 1)], rhs: lp_i },
                FarkasLinearLe { terms: vec![("bv_r".into(), -1)], rhs: -rm_i },
                FarkasLinearLe { terms: vec![("bv_l".into(), -1), ("bv_r".into(), 1)], rhs: 0 },
            ],
            multipliers: vec![1, 1, 1],
        },
        BinOp::Ne if lm_i > rp_i => KernelRule::FarkasUnsat {
            constraints: vec![
                FarkasLinearLe { terms: vec![("bv_l".into(), -1)], rhs: -lm_i },
                FarkasLinearLe { terms: vec![("bv_r".into(), 1)], rhs: rp_i },
                FarkasLinearLe { terms: vec![("bv_l".into(), 1), ("bv_r".into(), -1)], rhs: 0 },
            ],
            multipliers: vec![1, 1, 1],
        },
        _ => return None,
    };
    verify_kernel_rule(&rule, None).ok().map(|()| rule)
}

impl L0Env {
    /// Extended known-bits evaluation adding exact carry-interval propagation for `BinOp::Add`.
    pub fn eval_bit_mask_extended(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
    ) -> Option<(u64, u64)> {
        if let ExprKind::Binary {
            op: BinOp::Add,
            left,
            right,
        } = &expr.kind
        {
            if let (Some((am, ap)), Some((bm, bp))) = (
                self.eval_bit_mask_extended(left, self_var),
                self.eval_bit_mask_extended(right, self_var),
            ) {
                if let Some(res) = known_bits_add(am, ap, bm, bp) {
                    return Some(res);
                }
            }
        }
        self.eval_bit_mask(expr, self_var)
    }

    /// In-process `bv_decide` comparison engine returning `(L0Result, Option<KernelRule>)`.
    /// Returns `None` if bit-level reasoning cannot decide the comparison.
    pub fn bv_decide_cmp(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) -> Option<(L0Result, Option<KernelRule>)> {
        if self.expr_is_float(left, self_var) || self.expr_is_float(right, self_var) {
            return None;
        }

        // 1. Disjoint bitmask AND-zero `(a & b) == 0` / `0 == (a & b)` -> verified `BvBoundsUnsat`
        if op == BinOp::Eq {
            let pair = match (&left.kind, &right.kind) {
                (ExprKind::Binary { op: BinOp::BitAnd, left: a, right: b }, _)
                    if self.eval_const_int(right, self_var) == Some(0) =>
                {
                    Some((a.as_ref(), b.as_ref()))
                }
                (_, ExprKind::Binary { op: BinOp::BitAnd, left: a, right: b })
                    if self.eval_const_int(left, self_var) == Some(0) =>
                {
                    Some((a.as_ref(), b.as_ref()))
                }
                _ => None,
            };
            if let Some((a, b)) = pair
                && let (Some((_, ap)), Some((_, bp))) = (
                    self.eval_bit_mask_extended(a, self_var),
                    self.eval_bit_mask_extended(b, self_var),
                )
                && (ap & bp) == 0
            {
                let a_iv = self.eval_abs_int(a, self_var).interval;
                let b_iv = self.eval_abs_int(b, self_var).interval;
                let a_lo = a_iv.min.max(0);
                let a_hi = a_iv.max.min(i128::from(ap));
                let b_lo = b_iv.min.max(0);
                let b_hi = b_iv.max.min(i128::from(bp));
                let rule = if a_lo <= a_hi && b_lo <= b_hi {
                    let cand = KernelRule::BvBoundsUnsat {
                        bits: 64,
                        signed: true,
                        op: KernelBvOp::BitAnd,
                        a_lo,
                        a_hi,
                        b_lo,
                        b_hi,
                        out_lo: 0,
                        out_hi: 0,
                        require_no_wrap: true,
                        forbid_lo: Some(1),
                        forbid_hi: Some(i64::MAX as i128),
                        a_mask: Some(ap),
                        b_mask: Some(bp),
                    };
                    verify_kernel_rule(&cand, None).ok().map(|()| cand)
                } else {
                    None
                };
                return Some((L0Result::Proved, rule));
            }
        }

        // 2. Symbolic mask containment `(x & m) <= m` (for any `m >= 0`) and `(x & m) >= 0`
        if matches!(op, BinOp::Le | BinOp::Ge) {
            let (and_side, bound_side) = if op == BinOp::Le {
                (left, right)
            } else {
                (right, left)
            };
            if let ExprKind::Binary {
                op: BinOp::BitAnd,
                left: a,
                right: b,
            } = &and_side.kind
            {
                let matched_pair = if super::simp::expr_struct_eq(b, bound_side)
                    && self.eval_abs_int(b, self_var).interval.min >= 0
                {
                    Some((a.as_ref(), b.as_ref()))
                } else if super::simp::expr_struct_eq(a, bound_side)
                    && self.eval_abs_int(a, self_var).interval.min >= 0
                {
                    Some((b.as_ref(), a.as_ref()))
                } else {
                    None
                };
                if let Some((other_side, mask_side)) = matched_pair {
                    let other_iv = self.eval_abs_int(other_side, self_var).interval;
                    let mask_iv = self.eval_abs_int(mask_side, self_var).interval;
                    // ONLY attach `BvBoundsUnsat` when `mask_side` is a constant singleton
                    // (`min == max`), using the actual operands `(other_side, mask_side)` so
                    // `out_hi == mask_const` matches pointwise `(x & m) <= m` exactly!
                    let rule = if mask_iv.min == mask_iv.max
                        && mask_iv.min >= 0
                        && mask_iv.max <= i64::MAX as i128
                        && other_iv.min >= 0
                        && other_iv.max <= i64::MAX as i128
                    {
                        let cand = KernelRule::BvBoundsUnsat {
                            bits: 64,
                            signed: true,
                            op: KernelBvOp::BitAnd,
                            a_lo: other_iv.min,
                            a_hi: other_iv.max,
                            b_lo: mask_iv.min,
                            b_hi: mask_iv.max,
                            out_lo: 0,
                            out_hi: mask_iv.max,
                            require_no_wrap: true,
                            forbid_lo: None,
                            forbid_hi: None,
                            a_mask: None,
                            b_mask: None,
                        };
                        verify_kernel_rule(&cand, None).ok().map(|()| cand)
                    } else {
                        None
                    };
                    return Some((L0Result::Proved, rule));
                }
            }
            // Shift-roundtrip alignment `((x >> k) << k) <= x` for `x >= 0`, `0 <= k <= 62`
            if let ExprKind::Binary {
                op: BinOp::Shl,
                left: inner_shr,
                right: k1,
            } = &and_side.kind
                && let ExprKind::Binary {
                    op: BinOp::Shr,
                    left: base_x,
                    right: k2,
                } = &inner_shr.kind
                && super::simp::expr_struct_eq(base_x, bound_side)
                && self.eval_abs_int(base_x, self_var).interval.min >= 0
                && let (Some(c1), Some(c2)) = (
                    self.eval_const_int(k1, self_var),
                    self.eval_const_int(k2, self_var),
                )
                && c1 == c2
                && (0..=62).contains(&c1)
            {
                return Some((L0Result::Proved, None));
            }
        }

        // 3. Known-bits conflict & known-bits interval bounds
        if let (Some((lm, lp)), Some((rm, rp))) = (
            self.eval_bit_mask_extended(left, self_var),
            self.eval_bit_mask_extended(right, self_var),
        ) {
            let bit_conflict = (lm & !rp) != 0 || (rm & !lp) != 0;
            if bit_conflict {
                match op {
                    BinOp::Ne => {
                        let rule = bv_farkas_cmp(BinOp::Ne, lm, lp, rm, rp).or_else(|| {
                            // Try `BvBoundsUnsat(BitOr)` when comparing `(a | b) != 0`
                            let or_side = if rm == 0 && rp == 0 {
                                Some(left)
                            } else if lm == 0 && lp == 0 {
                                Some(right)
                            } else {
                                None
                            };
                            if let Some(Expr {
                                kind: ExprKind::Binary { op: BinOp::BitOr, left: a, right: b },
                                ..
                            }) = or_side
                            {
                                let (am, ap) = self.eval_bit_mask_extended(a, self_var)?;
                                let (bm, bp) = self.eval_bit_mask_extended(b, self_var)?;
                                let lo = am.max(bm);
                                if lo >= 1 {
                                    let cand = KernelRule::BvBoundsUnsat {
                                        bits: 64,
                                        signed: true,
                                        op: KernelBvOp::BitOr,
                                        a_lo: i128::from(am),
                                        a_hi: i128::from(ap),
                                        b_lo: i128::from(bm),
                                        b_hi: i128::from(bp),
                                        out_lo: i128::from(lo),
                                        out_hi: i128::from(ap | bp),
                                        require_no_wrap: true,
                                        forbid_lo: Some(0),
                                        forbid_hi: Some(0),
                                        a_mask: Some(ap),
                                        b_mask: Some(bp),
                                    };
                                    return verify_kernel_rule(&cand, None).ok().map(|()| cand);
                                }
                            }
                            None
                        });
                        return Some((L0Result::Proved, rule));
                    }
                    BinOp::Eq => {
                        return Some((
                            L0Result::Disproved(format!(
                                "bitmask conflict: lhs=(0x{:x}..0x{:x}) != rhs=(0x{:x}..0x{:x})",
                                lm, lp, rm, rp
                            )),
                            None,
                        ));
                    }
                    _ => {}
                }
            }
            if let Some(rule) = bv_farkas_cmp(op, lm, lp, rm, rp) {
                return Some((L0Result::Proved, Some(rule)));
            }
            if op == BinOp::Eq && lm == lp && rm == rp && lm == rm {
                if let Ok(v) = i64::try_from(lm) {
                    let rule = KernelRule::IntervalContains {
                        lo: v,
                        hi: v,
                        req_lo: Some(v),
                        req_hi: Some(v),
                    };
                    let cert = verify_kernel_rule(&rule, None).ok().map(|()| rule);
                    return Some((L0Result::Proved, cert));
                }
                return Some((L0Result::Proved, None));
            }
        }

        // 4. Small-domain (`<= 256` values) single-variable exact exhaustive bitvector decision
        if let Some(res) = self.bv_decide_small_domain_cmp(op, left, right, self_var) {
            return Some((res, None));
        }

        None
    }

    fn collect_single_bv_var(
        expr: &Expr,
        self_var: Option<&str>,
        found: &mut Option<String>,
        depth: usize,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        match &expr.kind {
            ExprKind::Int(_) => true,
            ExprKind::Ident(n) => {
                let k = resolve_self(n, self_var);
                match found {
                    None => {
                        *found = Some(k);
                        true
                    }
                    Some(prev) => prev == &k,
                }
            }
            ExprKind::Binary { op, left, right }
                if matches!(
                    op,
                    BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::Shl
                        | BinOp::Shr
                        | BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Mod
                ) =>
            {
                Self::collect_single_bv_var(left, self_var, found, depth + 1)
                    && Self::collect_single_bv_var(right, self_var, found, depth + 1)
            }
            ExprKind::Cast { expr: inner, ty, .. } => {
                matches!(ty, TypeExpr::Named { name, .. } if ScalarKind::from_name(name).is_some_and(|s| s.is_int()))
                    && Self::collect_single_bv_var(inner, self_var, found, depth + 1)
            }
            ExprKind::Block(b) if b.stmts.is_empty() => b
                .tail
                .as_deref()
                .is_some_and(|t| Self::collect_single_bv_var(t, self_var, found, depth + 1)),
            _ => false,
        }
    }

    fn bv_scalar_bits_signed(sk: ScalarKind) -> Option<(u32, bool)> {
        match sk {
            ScalarKind::I8 => Some((8, true)),
            ScalarKind::I16 => Some((16, true)),
            ScalarKind::I32 => Some((32, true)),
            ScalarKind::I64 => Some((64, true)),
            ScalarKind::U8 => Some((8, false)),
            ScalarKind::U16 => Some((16, false)),
            ScalarKind::U32 => Some((32, false)),
            ScalarKind::U64 => Some((64, false)),
            _ => None,
        }
    }

    fn bv_fits_in_kind(v: i128, sk: ScalarKind) -> bool {
        match sk {
            ScalarKind::I8 => (i8::MIN as i128..=i8::MAX as i128).contains(&v),
            ScalarKind::I16 => (i16::MIN as i128..=i16::MAX as i128).contains(&v),
            ScalarKind::I32 => (i32::MIN as i128..=i32::MAX as i128).contains(&v),
            ScalarKind::I64 => (i64::MIN as i128..=i64::MAX as i128).contains(&v),
            ScalarKind::U8 => (0..=u8::MAX as i128).contains(&v),
            ScalarKind::U16 => (0..=u16::MAX as i128).contains(&v),
            ScalarKind::U32 => (0..=u32::MAX as i128).contains(&v),
            ScalarKind::U64 => (0..=u64::MAX as i128).contains(&v),
            _ => false,
        }
    }

    fn bv_truncate_to_kind(v: i128, sk: ScalarKind) -> Option<i128> {
        match sk {
            ScalarKind::I8 => Some((v as i8) as i128),
            ScalarKind::I16 => Some((v as i16) as i128),
            ScalarKind::I32 => Some((v as i32) as i128),
            ScalarKind::I64 => Some((v as i64) as i128),
            ScalarKind::U8 => Some((v as u8) as i128),
            ScalarKind::U16 => Some((v as u16) as i128),
            ScalarKind::U32 => Some((v as u32) as i128),
            ScalarKind::U64 => Some((v as u64) as i128),
            _ => None,
        }
    }

    /// Evaluates a concrete single-variable BV expression tracking the exact `(val, ScalarKind)`
    /// of every subexpression so narrowing casts (`x.wrapping_as(UInt8) << 1`) execute subsequent
    /// shifts/bitops/arithmetic at the cast target's exact bit-width and signedness, and fail
    /// closed (`None`) whenever an unchecked cast, shift, or arithmetic op could trap.
    fn eval_concrete_bv_expr(
        expr: &Expr,
        self_var: Option<&str>,
        var: &str,
        val: i128,
        var_kind: ScalarKind,
    ) -> Option<(i128, Option<ScalarKind>)> {
        match &expr.kind {
            ExprKind::Int(n) => Some((i128::from(*n), None)),
            ExprKind::Ident(n) => {
                let k = resolve_self(n, self_var);
                if k == var {
                    Some((val, Some(var_kind)))
                } else {
                    None
                }
            }
            ExprKind::Cast {
                expr: inner,
                ty,
                mode,
            } => {
                let (v, _) = Self::eval_concrete_bv_expr(inner, self_var, var, val, var_kind)?;
                let TypeExpr::Named { name, .. } = ty else {
                    return None;
                };
                let sk = ScalarKind::from_name(name)?;
                Self::bv_scalar_bits_signed(sk)?;
                match mode {
                    CastMode::Wrapping => Some((Self::bv_truncate_to_kind(v, sk)?, Some(sk))),
                    CastMode::Proved | CastMode::CheckedTrap | CastMode::LegacyInfix => {
                        if Self::bv_fits_in_kind(v, sk) {
                            Some((v, Some(sk)))
                        } else {
                            None
                        }
                    }
                }
            }
            ExprKind::Binary { op, left, right } => {
                let (l, lk) = Self::eval_concrete_bv_expr(left, self_var, var, val, var_kind)?;
                let (r, rk) = Self::eval_concrete_bv_expr(right, self_var, var, val, var_kind)?;
                let sk = match (lk, rk) {
                    (Some(a), Some(b)) if a == b => a,
                    (Some(_), Some(_)) => return None,
                    (Some(a), None) => {
                        if !matches!(op, BinOp::Shl | BinOp::Shr) && !Self::bv_fits_in_kind(r, a) {
                            return None;
                        }
                        a
                    }
                    (None, Some(b)) => {
                        if !Self::bv_fits_in_kind(l, b) {
                            return None;
                        }
                        b
                    }
                    (None, None) => {
                        if !Self::bv_fits_in_kind(l, ScalarKind::I64)
                            || !Self::bv_fits_in_kind(r, ScalarKind::I64)
                        {
                            return None;
                        }
                        ScalarKind::I64
                    }
                };
                let (bits, signed) = Self::bv_scalar_bits_signed(sk)?;
                match op {
                    BinOp::BitAnd => {
                        let raw = ((l as u64) & (r as u64)) as i128;
                        Some((Self::bv_truncate_to_kind(raw, sk)?, Some(sk)))
                    }
                    BinOp::BitOr => {
                        let raw = ((l as u64) | (r as u64)) as i128;
                        Some((Self::bv_truncate_to_kind(raw, sk)?, Some(sk)))
                    }
                    BinOp::BitXor => {
                        let raw = ((l as u64) ^ (r as u64)) as i128;
                        Some((Self::bv_truncate_to_kind(raw, sk)?, Some(sk)))
                    }
                    BinOp::Shl => {
                        if r < 0 || r >= bits as i128 {
                            return None;
                        }
                        let sh = r as u32;
                        if signed {
                            // Fail closed on signed shift sign-bit/overflow edge cases.
                            if l < 0 || sh >= bits - 1 || ((l as u64) >> (bits - 1 - sh)) != 0 {
                                return None;
                            }
                            let shifted = (l as u64).wrapping_shl(sh) as i128;
                            Some((Self::bv_truncate_to_kind(shifted, sk)?, Some(sk)))
                        } else {
                            // Exact unsigned fixed-width `bvshl` semantics: truncate to `bits`.
                            let shifted = (l as u64).wrapping_shl(sh) as i128;
                            Some((Self::bv_truncate_to_kind(shifted, sk)?, Some(sk)))
                        }
                    }
                    BinOp::Shr => {
                        if r < 0 || r >= bits as i128 {
                            return None;
                        }
                        let sh = r as u32;
                        if signed {
                            let out = (l as i64).wrapping_shr(sh) as i128;
                            Some((Self::bv_truncate_to_kind(out, sk)?, Some(sk)))
                        } else {
                            let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
                            let out = (((l as u64) & mask).wrapping_shr(sh)) as i128;
                            Some((out, Some(sk)))
                        }
                    }
                    BinOp::Add => {
                        let res = l.checked_add(r)?;
                        if !Self::bv_fits_in_kind(res, sk) {
                            return None;
                        }
                        Some((res, Some(sk)))
                    }
                    BinOp::Sub => {
                        let res = l.checked_sub(r)?;
                        if !Self::bv_fits_in_kind(res, sk) {
                            return None;
                        }
                        Some((res, Some(sk)))
                    }
                    BinOp::Mul => {
                        let res = l.checked_mul(r)?;
                        if !Self::bv_fits_in_kind(res, sk) {
                            return None;
                        }
                        Some((res, Some(sk)))
                    }
                    BinOp::Div => {
                        if r == 0 {
                            return None;
                        }
                        let res = l.checked_div(r)?;
                        if !Self::bv_fits_in_kind(res, sk) {
                            return None;
                        }
                        Some((res, Some(sk)))
                    }
                    BinOp::Mod => {
                        if r == 0 {
                            return None;
                        }
                        let res = l.checked_rem(r)?;
                        if !Self::bv_fits_in_kind(res, sk) {
                            return None;
                        }
                        Some((res, Some(sk)))
                    }
                    _ => None,
                }
            }
            ExprKind::Block(b) if b.stmts.is_empty() => {
                Self::eval_concrete_bv_expr(b.tail.as_deref()?, self_var, var, val, var_kind)
            }
            _ => None,
        }
    }

    fn bv_decide_small_domain_cmp(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) -> Option<L0Result> {
        let mut var = None;
        if !Self::collect_single_bv_var(left, self_var, &mut var, 0)
            || !Self::collect_single_bv_var(right, self_var, &mut var, 0)
        {
            return None;
        }
        let var = var?;
        // Only engage when at least one side actually uses a bitwise operator.
        let has_bv_op = |e: &Expr| -> bool {
            fn walk(e: &Expr, d: usize) -> bool {
                if d > 12 {
                    return false;
                }
                match &e.kind {
                    ExprKind::Binary { op, left, right } => {
                        matches!(
                            op,
                            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
                        ) || walk(left, d + 1)
                            || walk(right, d + 1)
                    }
                    ExprKind::Cast { expr, .. } => walk(expr, d + 1),
                    ExprKind::Block(b) if b.stmts.is_empty() => {
                        b.tail.as_deref().is_some_and(|t| walk(t, d + 1))
                    }
                    _ => false,
                }
            }
            walk(e, 0)
        };
        if !has_bv_op(left) && !has_bv_op(right) {
            return None;
        }
        let iv = self.get_int(&var).interval;
        if iv.min > iv.max || iv.max.checked_sub(iv.min)? > 255 {
            return None;
        }
        let var_kind = self.int_kinds.get(&var).copied().unwrap_or(ScalarKind::I64);
        Self::bv_scalar_bits_signed(var_kind)?;
        if !Self::bv_fits_in_kind(iv.min, var_kind) || !Self::bv_fits_in_kind(iv.max, var_kind) {
            return None;
        }
        let mut all_true = true;
        let mut all_false = true;
        for x in iv.min..=iv.max {
            let (lv, lk) = Self::eval_concrete_bv_expr(left, self_var, &var, x, var_kind)?;
            let (rv, rk) = Self::eval_concrete_bv_expr(right, self_var, &var, x, var_kind)?;
            if let (Some(a), Some(b)) = (lk, rk)
                && a != b
            {
                return None;
            }
            let ok = match op {
                BinOp::Eq => lv == rv,
                BinOp::Ne => lv != rv,
                BinOp::Lt => lv < rv,
                BinOp::Le => lv <= rv,
                BinOp::Gt => lv > rv,
                BinOp::Ge => lv >= rv,
                _ => return None,
            };
            if ok {
                all_false = false;
            } else {
                all_true = false;
            }
            if !all_true && !all_false {
                return None;
            }
        }
        if all_true {
            Some(L0Result::Proved)
        } else if all_false {
            Some(L0Result::Disproved(format!(
                "exhaustive small-width BV check over `{}` in [{}..={}] refuted comparison",
                var, iv.min, iv.max
            )))
        } else {
            None
        }
    }
}

#[cfg(test)]
mod bv_decide_tests {
    use super::*;

    fn parse_expr_str(s: &str) -> Expr {
        let src = format!("pub pure fn _t() Bool {{ {} }}", s);
        let prog = taut_syntax::parse(&src).expect("parse expr");
        match &prog.items[0] {
            Item::Fn(f) => f.body.tail.as_deref().expect("tail").clone(),
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn known_bits_add_is_sound_and_exact_exhaustively_over_4bit() {
        // Test ALL valid 4-bit known-bits abstractions `(am, ap)` and `(bm, bp)`!
        let mut valid = Vec::new();
        for m in 0u64..16 {
            for p in 0u64..16 {
                if (m & !p) == 0 {
                    valid.push((m, p));
                }
            }
        }
        assert_eq!(valid.len(), 81); // 3^4
        for &(am, ap) in &valid {
            for &(bm, bp) in &valid {
                let (om, op) = known_bits_add(am, ap, bm, bp).expect("4-bit add never overflows i63");
                let mut exact_must = u64::MAX;
                let mut exact_poss = 0u64;
                for a in 0u64..16 {
                    if (a & am) != am || (a & !ap) != 0 {
                        continue;
                    }
                    for b in 0u64..16 {
                        if (b & bm) != bm || (b & !bp) != 0 {
                            continue;
                        }
                        let s = a + b;
                        exact_must &= s;
                        exact_poss |= s;
                    }
                }
                // Soundness: every concrete sum satisfies `(s & om) == om` and `(s & !op) == 0`
                assert_eq!(om & !exact_must, 0, "unsound must-1 bit for ({am:x},{ap:x})+({bm:x},{bp:x})");
                assert_eq!(exact_poss & !op, 0, "unsound poss-1 bit for ({am:x},{ap:x})+({bm:x},{bp:x})");
                // Optimality: matches exact bit-hull on 4-bit inputs!
                assert_eq!(om, exact_must);
                assert_eq!(op, exact_poss);
            }
        }
    }

    #[test]
    fn bv_decide_proves_disjoint_mask_or_nonzero_and_small_width_identity() {
        let mut env = L0Env::default();
        env.set_int("x", AbsInt::from_interval(Interval { min: 0, max: 255 }));
        env.int_kinds.insert("x".into(), ScalarKind::U8);

        // 1. Disjoint bitfield AND-zero with verified BvBoundsUnsat certificate
        let g1 = parse_expr_str("((x & 240) & (x & 15)) == 0");
        let ExprKind::Binary { op, left, right } = &g1.kind else { panic!() };
        let (res, cert) = env.bv_decide_cmp(*op, left, right, None).expect("bv_decide");
        assert_eq!(res, L0Result::Proved);
        assert!(cert.is_some());

        // 2. `(x | 1) != 0` with verified BvBoundsUnsat certificate
        let g2 = parse_expr_str("(x | 1) != 0");
        let ExprKind::Binary { op, left, right } = &g2.kind else { panic!() };
        let (res, cert) = env.bv_decide_cmp(*op, left, right, None).expect("bv_decide");
        assert_eq!(res, L0Result::Proved);
        assert!(cert.is_some());

        // 3. Small-width byte identity: `((x & 15) | ((x >> 4) << 4)) == x`
        let g3 = parse_expr_str("((x & 15) | ((x >> 4) << 4)) == x");
        let ExprKind::Binary { op, left, right } = &g3.kind else { panic!() };
        let (res, _) = env.bv_decide_cmp(*op, left, right, None).expect("bv_decide");
        assert_eq!(res, L0Result::Proved);

        // 4. Negative control: `(x & 1) == 0` is NOT always true for `x in 0..=255`
        let bad = parse_expr_str("(x & 1) == 0");
        let ExprKind::Binary { op, left, right } = &bad.kind else { panic!() };
        assert!(env.bv_decide_cmp(*op, left, right, None).is_none());
    }

    #[test]
    fn r1_p0_3_narrowing_wrapping_cast_uses_target_width_in_shift() {
        let mut env = L0Env::default();
        env.set_int("x", AbsInt::from_interval(Interval { min: 128, max: 128 }));
        env.int_kinds.insert("x".into(), ScalarKind::I64);

        // Counterexample: for `x: I64 = 128`, `(x.wrapping_as(UInt8)) << 1` is 8-bit `0`, NOT `256`!
        let bad = parse_expr_str("(x.wrapping_as(UInt8) << 1) == 256");
        let ExprKind::Binary { op, left, right } = &bad.kind else { panic!() };
        let res = env.bv_decide_cmp(*op, left, right, None);
        assert!(
            !matches!(res, Some((L0Result::Proved, _))),
            "MUST NOT falsely prove 8-bit wrapping shift == 256, got: {:?}",
            res
        );

        let good = parse_expr_str("(x.wrapping_as(UInt8) << 1) == 0");
        let ExprKind::Binary { op, left, right } = &good.kind else { panic!() };
        assert!(matches!(
            env.bv_decide_cmp(*op, left, right, None),
            Some((L0Result::Proved, _))
        ));

        // Out-of-range non-wrapping cast fails closed (`None`).
        env.set_int("x", AbsInt::from_interval(Interval { min: 300, max: 300 }));
        let trap_cast = parse_expr_str("(x.as(UInt8) << 1) == 88");
        let ExprKind::Binary { op, left, right } = &trap_cast.kind else { panic!() };
        assert!(env.bv_decide_cmp(*op, left, right, None).is_none());
    }

    #[test]
    fn r1_p1_6_symbolic_mask_containment_never_fabricates_bv_bounds_cert() {
        let mut env = L0Env::default();
        env.set_int("x", AbsInt::from_interval(Interval { min: 0, max: 100 }));
        env.set_int("m", AbsInt::from_interval(Interval { min: 0, max: 15 }));

        // Symbolic `m` (`min != max`): pointwise `(x & m) <= m` is proved, but MUST NOT emit a
        // mismatched `BvBoundsUnsat` cert proving only `(x & m) <= 15`!
        let sym_goal = parse_expr_str("(x & m) <= m");
        let ExprKind::Binary { op, left, right } = &sym_goal.kind else { panic!() };
        let (res, cert) = env.bv_decide_cmp(*op, left, right, None).expect("proved");
        assert_eq!(res, L0Result::Proved);
        assert!(cert.is_none(), "symbolic mask must not attach BvBoundsUnsat cert");

        // Constant mask `7`: emits exact `BvBoundsUnsat` over actual operands `x in [0, 100]` and `7 in [7, 7]`!
        let const_goal = parse_expr_str("(x & 7) <= 7");
        let ExprKind::Binary { op, left, right } = &const_goal.kind else { panic!() };
        let (res, cert) = env.bv_decide_cmp(*op, left, right, None).expect("proved");
        assert_eq!(res, L0Result::Proved);
        let Some(KernelRule::BvBoundsUnsat {
            a_lo,
            a_hi,
            b_lo,
            b_hi,
            out_hi,
            ..
        }) = cert
        else {
            panic!("expected BvBoundsUnsat for constant mask");
        };
        assert_eq!((a_lo, a_hi, b_lo, b_hi, out_hi), (0, 100, 7, 7, 7));
    }
}
