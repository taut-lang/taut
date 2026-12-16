//! Exact 64-Bit `QF_BV` Overflow & Trap Semantics for MIR <-> Kova KIR Translation Validation.
//!
//! Tracks path-sensitive symbolic trap predicates (`SymOutcome { val, trap }`) alongside 64-bit
//! return values across BOTH `taut-mir` and emitted Kova KIR so Z3 proves:
//!   `forall args. mir_traps(args) == kir_traps(args)
//!              /\ (!mir_traps(args) => mir_ret(args) == kir_ret(args))`
//!
//! Catches silent checked-overflow elision (`add.ovf.i64` -> `add.i64`), corrupted unsigned/narrow
//! overflow guards (`uov_trap`, `intrin.umulh.i64`), and missing division-by-zero / `MIN / -1`
//! trap checks fail-closed with concrete Z3 counterexamples.

/// Symbolic 64-bit BitVec + IEEE-754 Float64 Expression AST shared across MIR <-> KIR TV.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum BvExpr {
    Param(usize),
    Const(i64),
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
    Sitofp(Box<BvExpr>),
    Uitofp(Box<BvExpr>),
    Fptosi(Box<BvExpr>),
    Fptoui(Box<BvExpr>),
    F64ToF32Bits(Box<BvExpr>),
    F32BitsToF64(Box<BvExpr>),
    Fp32Bin(&'static str, Box<BvExpr>, Box<BvExpr>),
    /// High 64 bits of unsigned 64x64 multiplication (`intrin.umulh.i64`).
    Umulh(Box<BvExpr>, Box<BvExpr>),
    /// 0/1 predicate: true iff signed 64x64 multiplication overflows `i64`.
    SmulOvf(Box<BvExpr>, Box<BvExpr>),
}

impl BvExpr {
    pub(crate) fn uses_fp(&self) -> bool {
        match self {
            BvExpr::FpNeg(_)
            | BvExpr::FpBin(_, _, _)
            | BvExpr::FpCmp(_, _, _)
            | BvExpr::Sitofp(_)
            | BvExpr::Uitofp(_)
            | BvExpr::Fptosi(_)
            | BvExpr::Fptoui(_)
            | BvExpr::F64ToF32Bits(_)
            | BvExpr::F32BitsToF64(_)
            | BvExpr::Fp32Bin(_, _, _) => true,
            BvExpr::Neg(a)
            | BvExpr::BitNot(a)
            | BvExpr::BoolNot(a)
            | BvExpr::CastInt { expr: a, .. } => a.uses_fp(),
            BvExpr::Bin(_, a, b)
            | BvExpr::Cmp(_, a, b)
            | BvExpr::Umulh(a, b)
            | BvExpr::SmulOvf(a, b) => a.uses_fp() || b.uses_fp(),
            BvExpr::Ite(c, t, e) => c.uses_fp() || t.uses_fp() || e.uses_fp(),
            BvExpr::Param(_) | BvExpr::Const(_) => false,
        }
    }

    pub(crate) fn simplify(self) -> Self {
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
                BvExpr::Const(v) => {
                    if bits == 0 || bits >= 64 {
                        BvExpr::Const(v)
                    } else {
                        let mask = (1u64 << bits) - 1;
                        let low = (v as u64) & mask;
                        if signed {
                            let sign = 1u64 << (bits - 1);
                            BvExpr::Const(if (low & sign) != 0 { (low | !mask) as i64 } else { low as i64 })
                        } else {
                            BvExpr::Const(low as i64)
                        }
                    }
                }
                BvExpr::CastInt {
                    expr: inner,
                    bits: inner_bits,
                    signed: inner_signed,
                } if bits == inner_bits && signed == inner_signed => BvExpr::CastInt {
                    expr: inner,
                    bits,
                    signed,
                },
                BvExpr::CastInt {
                    expr: inner,
                    bits: inner_bits,
                    ..
                } if bits > 0 && bits <= inner_bits => BvExpr::CastInt {
                    expr: inner,
                    bits,
                    signed,
                },
                BvExpr::F64ToF32Bits(inner) if bits == 32 && !signed => {
                    BvExpr::F64ToF32Bits(inner)
                }
                other if bits == 0 || bits >= 64 => other,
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
                    let folded = match op {
                        "bvadd" => Some(x.wrapping_add(*y)),
                        "bvsub" => Some(x.wrapping_sub(*y)),
                        "bvmul" => Some(x.wrapping_mul(*y)),
                        "bvsdiv" if *y != 0 && !(*x == i64::MIN && *y == -1) => Some(x.wrapping_div(*y)),
                        "bvudiv" if *y != 0 => Some(((*x as u64) / (*y as u64)) as i64),
                        "bvsrem" if *y != 0 && !(*x == i64::MIN && *y == -1) => Some(x.wrapping_rem(*y)),
                        "bvurem" if *y != 0 => Some(((*x as u64) % (*y as u64)) as i64),
                        "bvand" => Some(x & y),
                        "bvor" => Some(x | y),
                        "bvxor" => Some(x ^ y),
                        "bvshl" => Some(x.wrapping_shl((*y as u64 & 63) as u32)),
                        "bvashr" => Some(x.wrapping_shr((*y as u64 & 63) as u32)),
                        "bvlshr" => Some(((*x as u64).wrapping_shr((*y as u64 & 63) as u32)) as i64),
                        _ => None,
                    };
                    if let Some(res) = folded {
                        return BvExpr::Const(res);
                    }
                }
                BvExpr::Bin(op, Box::new(la), Box::new(rb))
            }
            BvExpr::Cmp(op, a, b) => {
                let la = a.simplify();
                let rb = b.simplify();
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (&la, &rb) {
                    let bres = match op {
                        "eq" => x == y,
                        "ne" => x != y,
                        "bvslt" => x < y,
                        "bvsle" => x <= y,
                        "bvsgt" => x > y,
                        "bvsge" => x >= y,
                        "bvult" => (*x as u64) < (*y as u64),
                        "bvule" => (*x as u64) <= (*y as u64),
                        "bvugt" => (*x as u64) > (*y as u64),
                        "bvuge" => (*x as u64) >= (*y as u64),
                        _ => return BvExpr::Cmp(op, Box::new(la), Box::new(rb)),
                    };
                    return BvExpr::Const(if bres { 1 } else { 0 });
                }
                BvExpr::Cmp(op, Box::new(la), Box::new(rb))
            }
            BvExpr::Ite(c, t, e) => {
                let sc = c.simplify();
                let st = t.simplify();
                let se = e.simplify();
                if let BvExpr::Const(cv) = sc {
                    return if cv != 0 { st } else { se };
                }
                if st == se {
                    return st;
                }
                BvExpr::Ite(Box::new(sc), Box::new(st), Box::new(se))
            }
            BvExpr::Umulh(a, b) => {
                let la = a.simplify();
                let rb = b.simplify();
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (&la, &rb) {
                    let prod = ((*x as u64) as u128) * ((*y as u64) as u128);
                    return BvExpr::Const((prod >> 64) as i64);
                }
                BvExpr::Umulh(Box::new(la), Box::new(rb))
            }
            BvExpr::SmulOvf(a, b) => {
                let la = a.simplify();
                let rb = b.simplify();
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (&la, &rb) {
                    return BvExpr::Const(if x.checked_mul(*y).is_none() { 1 } else { 0 });
                }
                BvExpr::SmulOvf(Box::new(la), Box::new(rb))
            }
            other => other,
        }
    }

    pub(crate) fn to_smt(&self) -> String {
        match self {
            BvExpr::Param(i) => format!("arg_{}", i),
            BvExpr::Const(v) => format!("#x{:016x}", *v as u64),
            BvExpr::Neg(a) => format!("(bvneg {})", a.to_smt()),
            BvExpr::BitNot(a) => format!("(bvnot {})", a.to_smt()),
            BvExpr::BoolNot(a) => format!(
                "(ite (= {} #x0000000000000000) #x0000000000000001 #x0000000000000000)",
                a.to_smt()
            ),
            BvExpr::Bin(op, a, b) => format!("({} {} {})", op, a.to_smt(), b.to_smt()),
            BvExpr::Cmp(op, a, b) => {
                let pred = match *op {
                    "eq" => format!("(= {} {})", a.to_smt(), b.to_smt()),
                    "ne" => format!("(not (= {} {}))", a.to_smt(), b.to_smt()),
                    other => format!("({} {} {})", other, a.to_smt(), b.to_smt()),
                };
                format!("(ite {} #x0000000000000001 #x0000000000000000)", pred)
            }
            BvExpr::Ite(c, t, e) => format!(
                "(ite (not (= {} #x0000000000000000)) {} {})",
                c.to_smt(),
                t.to_smt(),
                e.to_smt()
            ),
            BvExpr::CastInt { expr, bits, signed } => {
                if *bits == 0 || *bits >= 64 {
                    expr.to_smt()
                } else {
                    let hi = bits - 1;
                    let pad = 64 - bits;
                    let ext = if *signed { "sign_extend" } else { "zero_extend" };
                    format!("((_ {} {}) ((_ extract {} 0) {}))", ext, pad, hi, expr.to_smt())
                }
            }
            BvExpr::FpNeg(a) => format!("(bvxor {} #x8000000000000000)", a.to_smt()),
            BvExpr::FpBin(op, a, b) => format!(
                "(fp_to_bv64 ({} RNE ((_ to_fp 11 53) {}) ((_ to_fp 11 53) {})))",
                op,
                a.to_smt(),
                b.to_smt()
            ),
            BvExpr::FpCmp(op, a, b) => {
                let fa = format!("((_ to_fp 11 53) {})", a.to_smt());
                let fb = format!("((_ to_fp 11 53) {})", b.to_smt());
                let pred = match *op {
                    "oeq" => format!("(fp.eq {} {})", fa, fb),
                    "one" => format!(
                        "(and (not (fp.isNaN {})) (not (fp.isNaN {})) (not (fp.eq {} {})))",
                        fa, fb, fa, fb
                    ),
                    "une" => format!("(not (fp.eq {} {}))", fa, fb),
                    "olt" => format!("(fp.lt {} {})", fa, fb),
                    "ole" => format!("(fp.leq {} {})", fa, fb),
                    "ogt" => format!("(fp.gt {} {})", fa, fb),
                    "oge" => format!("(fp.geq {} {})", fa, fb),
                    "ord" => format!("(and (not (fp.isNaN {})) (not (fp.isNaN {})))", fa, fb),
                    "uno" => format!("(or (fp.isNaN {}) (fp.isNaN {}))", fa, fb),
                    other => format!("(fp.{} {} {})", other, fa, fb),
                };
                format!("(ite {} #x0000000000000001 #x0000000000000000)", pred)
            }
            BvExpr::Sitofp(a) => format!("(fp_to_bv64 ((_ to_fp 11 53) RNE {}))", a.to_smt()),
            BvExpr::Uitofp(a) => {
                format!("(fp_to_bv64 ((_ to_fp_unsigned 11 53) RNE {}))", a.to_smt())
            }
            BvExpr::Fptosi(a) => format!("((_ fp.to_sbv 64) RTZ ((_ to_fp 11 53) {}))", a.to_smt()),
            BvExpr::Fptoui(a) => format!("((_ fp.to_ubv 64) RTZ ((_ to_fp 11 53) {}))", a.to_smt()),
            BvExpr::F64ToF32Bits(a) => format!(
                "((_ zero_extend 32) (fp_to_bv32 ((_ to_fp 8 24) RNE ((_ to_fp 11 53) {}))))",
                a.to_smt()
            ),
            BvExpr::F32BitsToF64(a) => format!(
                "(fp_to_bv64 ((_ to_fp 11 53) RNE ((_ to_fp 8 24) ((_ extract 31 0) {}))))",
                a.to_smt()
            ),
            BvExpr::Fp32Bin(op, a, b) => format!(
                "((_ zero_extend 32) (fp_to_bv32 ({} RNE ((_ to_fp 8 24) ((_ extract 31 0) {})) ((_ to_fp 8 24) ((_ extract 31 0) {})))))",
                op,
                a.to_smt(),
                b.to_smt()
            ),
            BvExpr::Umulh(a, b) => format!(
                "((_ extract 127 64) (bvmul ((_ zero_extend 64) {}) ((_ zero_extend 64) {})))",
                a.to_smt(),
                b.to_smt()
            ),
            BvExpr::SmulOvf(a, b) => {
                let sa = a.to_smt();
                let sb = b.to_smt();
                format!(
                    "(ite (= ((_ sign_extend 64) (bvmul {} {})) (bvmul ((_ sign_extend 64) {}) ((_ sign_extend 64) {}))) #x0000000000000000 #x0000000000000001)",
                    sa, sb, sa, sb
                )
            }
        }
    }
}

/// Options controlling MIR <-> KIR `QF_BV` translation validation semantics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KirTvOptions {
    /// Whether the KIR module was emitted with runtime overflow/div-by-zero traps enabled
    /// (matches `KirEmitOptions::checked_overflow` / `KovaBuildOptions::checked_overflow`).
    pub checked_overflow: bool,
}

impl Default for KirTvOptions {
    fn default() -> Self {
        Self {
            checked_overflow: true,
        }
    }
}

/// Symbolic execution outcome for a scalar path: a 64-bit value paired with a 0/1 trap predicate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SymOutcome {
    pub(crate) val: BvExpr,
    pub(crate) trap: BvExpr,
}

impl SymOutcome {
    pub(crate) fn with_trap(val: BvExpr, trap: BvExpr) -> Self {
        Self {
            val: val.simplify(),
            trap: bv_bool(trap),
        }
    }

    pub(crate) fn trapped() -> Self {
        Self {
            val: BvExpr::Const(0),
            trap: BvExpr::Const(1),
        }
    }

    pub(crate) fn uses_fp(&self) -> bool {
        self.val.uses_fp() || self.trap.uses_fp()
    }

    pub(crate) fn ite(cond: BvExpr, then_o: SymOutcome, else_o: SymOutcome) -> Self {
        let sc = cond.simplify();
        if let BvExpr::Const(k) = sc {
            return if k != 0 { then_o } else { else_o };
        }
        let val = BvExpr::Ite(Box::new(sc.clone()), Box::new(then_o.val), Box::new(else_o.val))
            .simplify();
        let trap = bv_bool(
            BvExpr::Ite(Box::new(sc), Box::new(then_o.trap), Box::new(else_o.trap)).simplify(),
        );
        Self { val, trap }
    }
}

/// Normalizes a 64-bit condition into a canonical `0`/`1` `BvExpr`.
pub(crate) fn bv_bool(e: BvExpr) -> BvExpr {
    let s = e.simplify();
    match &s {
        BvExpr::Const(0) => BvExpr::Const(0),
        BvExpr::Const(_) => BvExpr::Const(1),
        BvExpr::Cmp(_, _, _) | BvExpr::FpCmp(_, _, _) | BvExpr::BoolNot(_) | BvExpr::SmulOvf(_, _) => {
            s
        }
        BvExpr::Ite(_, t, f) if is_canonical_bool(t) && is_canonical_bool(f) => s,
        _ => BvExpr::Cmp("ne", Box::new(s), Box::new(BvExpr::Const(0))).simplify(),
    }
}

fn is_canonical_bool(e: &BvExpr) -> bool {
    match e {
        BvExpr::Const(0 | 1)
        | BvExpr::Cmp(_, _, _)
        | BvExpr::FpCmp(_, _, _)
        | BvExpr::BoolNot(_)
        | BvExpr::SmulOvf(_, _) => true,
        BvExpr::Ite(_, t, f) => is_canonical_bool(t) && is_canonical_bool(f),
        _ => false,
    }
}

/// Logical OR of two 0/1 trap predicates with constant-folding.
pub(crate) fn bv_or(a: BvExpr, b: BvExpr) -> BvExpr {
    let sa = bv_bool(a);
    let sb = bv_bool(b);
    match (&sa, &sb) {
        (BvExpr::Const(0), _) => sb,
        (_, BvExpr::Const(0)) => sa,
        (BvExpr::Const(_), _) | (_, BvExpr::Const(_)) => BvExpr::Const(1),
        _ if sa == sb => sa,
        _ => BvExpr::Ite(Box::new(sa), Box::new(BvExpr::Const(1)), Box::new(sb)).simplify(),
    }
}

/// Logical AND of two 0/1 predicates with constant-folding.
pub(crate) fn bv_and(a: BvExpr, b: BvExpr) -> BvExpr {
    let sa = bv_bool(a);
    let sb = bv_bool(b);
    match (&sa, &sb) {
        (BvExpr::Const(0), _) | (_, BvExpr::Const(0)) => BvExpr::Const(0),
        (BvExpr::Const(_), _) => sb,
        (_, BvExpr::Const(_)) => sa,
        _ if sa == sb => sa,
        _ => BvExpr::Ite(Box::new(sa), Box::new(sb), Box::new(BvExpr::Const(0))).simplify(),
    }
}

/// Exact 64-bit signed addition overflow predicate: `((a ^ sum) & (b ^ sum)) <s 0`.
pub(crate) fn sadd64_ovf(a: &BvExpr, b: &BvExpr) -> BvExpr {
    let sum = BvExpr::Bin("bvadd", Box::new(a.clone()), Box::new(b.clone())).simplify();
    let xa = BvExpr::Bin("bvxor", Box::new(a.clone()), Box::new(sum.clone())).simplify();
    let xb = BvExpr::Bin("bvxor", Box::new(b.clone()), Box::new(sum)).simplify();
    let both = BvExpr::Bin("bvand", Box::new(xa), Box::new(xb)).simplify();
    BvExpr::Cmp("bvslt", Box::new(both), Box::new(BvExpr::Const(0))).simplify()
}

/// Exact 64-bit signed subtraction overflow predicate: `((a ^ b) & (a ^ diff)) <s 0`.
pub(crate) fn ssub64_ovf(a: &BvExpr, b: &BvExpr) -> BvExpr {
    let diff = BvExpr::Bin("bvsub", Box::new(a.clone()), Box::new(b.clone())).simplify();
    let xab = BvExpr::Bin("bvxor", Box::new(a.clone()), Box::new(b.clone())).simplify();
    let xad = BvExpr::Bin("bvxor", Box::new(a.clone()), Box::new(diff)).simplify();
    let both = BvExpr::Bin("bvand", Box::new(xab), Box::new(xad)).simplify();
    BvExpr::Cmp("bvslt", Box::new(both), Box::new(BvExpr::Const(0))).simplify()
}

/// Exact 64-bit signed multiplication overflow predicate (128-bit exact product check).
pub(crate) fn smul64_ovf(a: &BvExpr, b: &BvExpr) -> BvExpr {
    BvExpr::SmulOvf(Box::new(a.clone()), Box::new(b.clone())).simplify()
}

/// Exact 64-bit signed negation overflow predicate: `a == i64::MIN`.
pub(crate) fn sneg64_ovf(a: &BvExpr) -> BvExpr {
    BvExpr::Cmp("eq", Box::new(a.clone()), Box::new(BvExpr::Const(i64::MIN))).simplify()
}

/// Computes the exact MIR checked-overflow trap predicate for integer `Add`/`Sub`/`Mul`
/// matching `crates/taut-kova/src/lower_ops.rs` across signed/unsigned 8/16/32/64-bit widths.
pub(crate) fn mir_arith_trap(
    op: &str,
    l: &BvExpr,
    r: &BvExpr,
    res: &BvExpr,
    width: Option<(u8, bool)>,
) -> BvExpr {
    match width {
        Some((64, false)) => match op {
            "Add" | "+" => BvExpr::Cmp("bvult", Box::new(res.clone()), Box::new(l.clone())).simplify(),
            "Sub" | "-" => BvExpr::Cmp("bvult", Box::new(l.clone()), Box::new(r.clone())).simplify(),
            _ => {
                let hi = BvExpr::Umulh(Box::new(l.clone()), Box::new(r.clone())).simplify();
                BvExpr::Cmp("ne", Box::new(hi), Box::new(BvExpr::Const(0))).simplify()
            }
        },
        Some((bits @ (8 | 16 | 32), false)) => {
            if matches!(op, "Sub" | "-") {
                BvExpr::Cmp("bvult", Box::new(l.clone()), Box::new(r.clone())).simplify()
            } else {
                let max_v = ((1u64 << bits) - 1) as i64;
                BvExpr::Cmp("bvugt", Box::new(res.clone()), Box::new(BvExpr::Const(max_v))).simplify()
            }
        }
        Some((bits @ (8 | 16 | 32), true)) => {
            let lo_v = -(1i64 << (bits - 1));
            let hi_v = (1i64 << (bits - 1)) - 1;
            let under = BvExpr::Cmp("bvslt", Box::new(res.clone()), Box::new(BvExpr::Const(lo_v))).simplify();
            let over = BvExpr::Cmp("bvsgt", Box::new(res.clone()), Box::new(BvExpr::Const(hi_v))).simplify();
            bv_or(under, over)
        }
        _ => match op {
            "Add" | "+" => sadd64_ovf(l, r),
            "Sub" | "-" => ssub64_ovf(l, r),
            _ => smul64_ovf(l, r),
        },
    }
}

/// Computes the exact MIR checked negation trap predicate and result value.
pub(crate) fn mir_neg_checked(v: &BvExpr, width: Option<(u8, bool)>) -> (BvExpr, BvExpr) {
    match width {
        Some((_, false)) => {
            let ov = BvExpr::Cmp("ne", Box::new(v.clone()), Box::new(BvExpr::Const(0))).simplify();
            (BvExpr::Const(0), ov)
        }
        Some((bits @ (8 | 16 | 32), true)) => {
            let lo_v = -(1i64 << (bits - 1));
            let ov = BvExpr::Cmp("eq", Box::new(v.clone()), Box::new(BvExpr::Const(lo_v))).simplify();
            (BvExpr::Neg(Box::new(v.clone())).simplify(), ov)
        }
        _ => (BvExpr::Neg(Box::new(v.clone())).simplify(), sneg64_ovf(v)),
    }
}

/// Computes the exact MIR division/remainder trap predicate (`div0` and/or signed `MIN / -1`).
pub(crate) fn mir_div_trap(
    l: &BvExpr,
    r: &BvExpr,
    is_unsigned: bool,
    width: Option<(u8, bool)>,
    need_div0: bool,
    need_min_m1: bool,
) -> BvExpr {
    let mut trap = BvExpr::Const(0);
    if need_div0 {
        let is_z = BvExpr::Cmp("eq", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify();
        trap = bv_or(trap, is_z);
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

/// Computes the exact MIR checked shift-count trap predicate (`unsigned(r) >= operand_width`),
/// matching MIR / Cranelift / LLVM (`Int8..UInt64`, trapping on negative or `>= width` counts).
pub(crate) fn mir_shift_trap(r: &BvExpr, width: Option<(u8, bool)>) -> BvExpr {
    let shift_bits = width.map(|(b, _)| b as i64).unwrap_or(64);
    BvExpr::Cmp("bvuge", Box::new(r.clone()), Box::new(BvExpr::Const(shift_bits))).simplify()
}

/// Exact `QF_BV` specification for width-preserving integer bit-rotation (`.rotl` / `.rotr`)
/// matching `taut-mir/src/eval_builtins.rs` across `Int8..UInt64`.
pub(crate) fn mir_rot_op(
    is_left: bool,
    x: &BvExpr,
    n: &BvExpr,
    width: Option<(u8, bool)>,
) -> BvExpr {
    let (bits, signed) = width.unwrap_or((64, true));
    let w = if matches!(bits, 8 | 16 | 32) { bits as i64 } else { 64 };
    let mask = w - 1;
    let base = if matches!(bits, 8 | 16 | 32) {
        BvExpr::CastInt {
            expr: Box::new(x.clone()),
            bits,
            signed: false,
        }
        .simplify()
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
    let raw = if is_left {
        BvExpr::Bin(
            "bvor",
            Box::new(BvExpr::Bin("bvshl", Box::new(base.clone()), Box::new(k))),
            Box::new(BvExpr::Bin("bvlshr", Box::new(base), Box::new(inv))),
        )
    } else {
        BvExpr::Bin(
            "bvor",
            Box::new(BvExpr::Bin("bvlshr", Box::new(base.clone()), Box::new(k))),
            Box::new(BvExpr::Bin("bvshl", Box::new(base), Box::new(inv))),
        )
    }
    .simplify();
    if matches!(bits, 8 | 16 | 32) {
        BvExpr::CastInt {
            expr: Box::new(raw),
            bits,
            signed,
        }
        .simplify()
    } else {
        raw
    }
}

/// Exact `QF_BV` specification for width- and signedness-preserving saturating integer arithmetic
/// (`saturating_add` / `saturating_sub` / `saturating_mul`) across `Int8..UInt64`.
pub(crate) fn mir_saturating_op(
    op: &str,
    l: &BvExpr,
    r: &BvExpr,
    width: Option<(u8, bool)>,
) -> BvExpr {
    let (bits, signed) = width.unwrap_or((64, true));
    let smt_op = match op {
        "saturating_add" => "bvadd",
        "saturating_sub" => "bvsub",
        _ => "bvmul",
    };
    let raw = BvExpr::Bin(smt_op, Box::new(l.clone()), Box::new(r.clone())).simplify();
    if matches!(bits, 8 | 16 | 32) {
        if signed {
            let lo = BvExpr::Const(-(1i64 << (bits - 1)));
            let hi = BvExpr::Const((1i64 << (bits - 1)) - 1);
            let is_lo = BvExpr::Cmp("bvslt", Box::new(raw.clone()), Box::new(lo.clone())).simplify();
            let c1 = BvExpr::Ite(Box::new(is_lo), Box::new(lo), Box::new(raw)).simplify();
            let is_hi = BvExpr::Cmp("bvsgt", Box::new(c1.clone()), Box::new(hi.clone())).simplify();
            BvExpr::Ite(Box::new(is_hi), Box::new(hi), Box::new(c1)).simplify()
        } else if op == "saturating_sub" {
            let under = BvExpr::Cmp("bvult", Box::new(l.clone()), Box::new(r.clone())).simplify();
            BvExpr::Ite(Box::new(under), Box::new(BvExpr::Const(0)), Box::new(raw)).simplify()
        } else {
            let hi = BvExpr::Const(((1u64 << bits) - 1) as i64);
            let over = BvExpr::Cmp("bvugt", Box::new(raw.clone()), Box::new(hi.clone())).simplify();
            BvExpr::Ite(Box::new(over), Box::new(hi), Box::new(raw)).simplify()
        }
    } else if !signed {
        match op {
            "saturating_add" => {
                let ov = BvExpr::Cmp("bvult", Box::new(raw.clone()), Box::new(l.clone())).simplify();
                BvExpr::Ite(Box::new(ov), Box::new(BvExpr::Const(-1)), Box::new(raw)).simplify()
            }
            "saturating_sub" => {
                let under = BvExpr::Cmp("bvult", Box::new(l.clone()), Box::new(r.clone())).simplify();
                BvExpr::Ite(Box::new(under), Box::new(BvExpr::Const(0)), Box::new(raw)).simplify()
            }
            _ => {
                let hi = BvExpr::Umulh(Box::new(l.clone()), Box::new(r.clone())).simplify();
                let ov = BvExpr::Cmp("ne", Box::new(hi), Box::new(BvExpr::Const(0))).simplify();
                BvExpr::Ite(Box::new(ov), Box::new(BvExpr::Const(-1)), Box::new(raw)).simplify()
            }
        }
    } else {
        let imin = BvExpr::Const(i64::MIN);
        let imax = BvExpr::Const(i64::MAX);
        match op {
            "saturating_add" => {
                let ov = sadd64_ovf(l, r);
                let b_neg = BvExpr::Cmp("bvslt", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify();
                let sat = BvExpr::Ite(Box::new(b_neg), Box::new(imin), Box::new(imax)).simplify();
                BvExpr::Ite(Box::new(ov), Box::new(sat), Box::new(raw)).simplify()
            }
            "saturating_sub" => {
                let ov = ssub64_ovf(l, r);
                let b_neg = BvExpr::Cmp("bvslt", Box::new(r.clone()), Box::new(BvExpr::Const(0))).simplify();
                let sat = BvExpr::Ite(Box::new(b_neg), Box::new(imax), Box::new(imin)).simplify();
                BvExpr::Ite(Box::new(ov), Box::new(sat), Box::new(raw)).simplify()
            }
            _ => {
                // Exact 64x64 signed overflow predicate using `Umulh` (Hacker's Delight §8-3):
                // `smulh(a, b) = umulh(a, b) - ((a >>s 63) & b) - ((b >>s 63) & a)`.
                // Sharing the `Umulh` term with KIR keeps Z3 `QF_BV` equivalence instant (<5ms)
                // while still symbolically executing every instruction of `@kova_taut_saturating_mul_i64`.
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
}
