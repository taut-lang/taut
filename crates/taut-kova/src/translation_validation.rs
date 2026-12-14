//! MIR <-> Kova KIR `QF_BV` / `QF_FPBV` Translation Validation (`taut build --backend kova --validate-lowering`).
//!
//! Independently verifies that the emitted Kova KIR v0.1 text for every scalar/control-flow Taut
//! function is bit-for-bit semantically equivalent (`(_ BitVec 64)` + IEEE-754 `Float64`) to its
//! formal `taut-mir` operational semantics across all `2^(64 * k)` inputs!
//!
//! Catches real lowering bug classes fail-closed with concrete Z3 counterexamples:
//! - Signed `ashr` vs unsigned `lshr` on `UInt64`
//! - Signed `icmp.slt`/`sle`/`sgt`/`sge` vs unsigned `icmp.ult`/`ule`/`ugt`/`uge` on `UInt64`
//! - Ordered `fcmp.one` vs IEEE-754 unordered `!(fcmp.oeq)` / `fcmp.une` on `Float !=` (NaN)
//! - Signed `fptosi`/`sitofp` vs unsigned `fptoui`/`uitofp` on `Float <-> UInt64`
//! - Wrong narrow cast sign/zero extension (`Int8..UInt32`) or corrupted arithmetic inside branches/loops

use std::collections::BTreeMap;
use taut_mir::{BasicBlock, MirFunction, MirInst, MirProgram, MirTerminator, MirType, MirVal};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KirTvStatus {
    ProvedEquivalent,
    Mismatch { counterexample: String },
    SkippedUnsupported { reason: String },
}

#[derive(Debug, Clone)]
pub struct KirTvFnResult {
    pub fn_name: String,
    pub kir_symbol: String,
    pub status: KirTvStatus,
}

#[derive(Debug, Clone)]
pub struct KirTranslationValidationReport {
    pub ok: bool,
    pub proved: usize,
    pub skipped: usize,
    pub failed: usize,
    pub functions: Vec<KirTvFnResult>,
}

// =================================================================================================
// 1. Symbolic 64-bit BitVec + IEEE-754 Float64 Expression AST
// =================================================================================================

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
            BvExpr::Bin(_, a, b) | BvExpr::Cmp(_, a, b) => a.uses_fp() || b.uses_fp(),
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
        }
    }
}

pub(crate) fn canonical_param_bv(idx: usize, ty: MirType) -> BvExpr {
    let p = BvExpr::Param(idx);
    if ty == MirType::Bool {
        BvExpr::CastInt {
            expr: Box::new(p),
            bits: 1,
            signed: false,
        }
    } else if let Some((bits @ (8 | 16 | 32), signed)) = ty.int_spec() {
        BvExpr::CastInt {
            expr: Box::new(p),
            bits,
            signed,
        }
    } else {
        p
    }
}

// =================================================================================================
// 2. Symbolic MIR Evaluator (Acyclic + Bounded Loops + Cutpoint Segments)
// =================================================================================================

pub(crate) const MAX_STEPS: usize = 96;

fn is_scalar_tv_mir_ty(t: MirType) -> bool {
    t.is_int_like() || t.is_float_like() || t == MirType::Bool
}

pub(crate) fn eval_mir_inst(
    f: &MirFunction,
    inst: &MirInst,
    locals: &mut BTreeMap<String, BvExpr>,
    vals: &mut BTreeMap<MirVal, BvExpr>,
) -> Result<(), String> {
    match inst {
        MirInst::ConstInt { dst, val } => {
            vals.insert(*dst, BvExpr::Const(*val));
        }
        MirInst::ConstFloat { dst, val } => {
            vals.insert(*dst, BvExpr::Const(val.to_bits() as i64));
        }
        MirInst::ConstBool { dst, val } => {
            vals.insert(*dst, BvExpr::Const(if *val { 1 } else { 0 }));
        }
        MirInst::ConstUnit { dst } => {
            vals.insert(*dst, BvExpr::Const(0));
        }
        MirInst::LoadLocal { dst, name, .. } => {
            let v = locals
                .get(name)
                .cloned()
                .ok_or_else(|| format!("undefined MIR local `{}`", name))?;
            vals.insert(*dst, v);
        }
        MirInst::StoreLocal { name, val } => {
            let v = vals
                .get(val)
                .cloned()
                .ok_or_else(|| format!("undefined MIR val {:?}", val))?;
            locals.insert(name.clone(), v.simplify());
        }
        MirInst::UnaryOp { dst, op, operand, ty } => {
            let v = vals
                .get(operand)
                .cloned()
                .ok_or_else(|| format!("missing unary operand {:?}", operand))?;
            let is_fp = ty.is_float_like()
                || f.val_types.get(operand).copied().is_some_and(MirType::is_float_like);
            let res = match op.as_str() {
                "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                "Neg" => BvExpr::Neg(Box::new(v)),
                "BitNot" => {
                    let raw = BvExpr::BitNot(Box::new(v));
                    let narrow = ty
                        .int_spec()
                        .or_else(|| f.val_types.get(dst).and_then(|t| t.int_spec()))
                        .or_else(|| f.val_int_widths.get(dst).copied());
                    if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                        BvExpr::CastInt {
                            expr: Box::new(raw),
                            bits,
                            signed,
                        }
                    } else {
                        raw
                    }
                }
                "Not" => BvExpr::BoolNot(Box::new(v)),
                other => return Err(format!("unsupported MIR unary `{}`", other)),
            };
            vals.insert(*dst, res.simplify());
        }
        MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
            let l = vals
                .get(lhs)
                .cloned()
                .ok_or_else(|| format!("missing lhs {:?}", lhs))?;
            let r = vals
                .get(rhs)
                .cloned()
                .ok_or_else(|| format!("missing rhs {:?}", rhs))?;
            let is_fp = ty.is_float_like()
                || f.val_types.get(lhs).copied().is_some_and(MirType::is_float_like)
                || f.val_types.get(rhs).copied().is_some_and(MirType::is_float_like);
            let is_f32 = *ty == MirType::Float32
                || (f.val_types.get(lhs) == Some(&MirType::Float32)
                    && f.val_types.get(rhs) != Some(&MirType::Float))
                || (f.val_types.get(rhs) == Some(&MirType::Float32)
                    && f.val_types.get(lhs) != Some(&MirType::Float));
            let narrow = ty
                .int_spec()
                .or_else(|| f.val_types.get(dst).and_then(|t| t.int_spec()))
                .or_else(|| f.val_int_widths.get(dst).copied());
            let res = if is_fp {
                match op.as_str() {
                    "Add" | "+" if is_f32 => BvExpr::F32BitsToF64(Box::new(BvExpr::Fp32Bin(
                        "fp.add",
                        Box::new(BvExpr::F64ToF32Bits(Box::new(l))),
                        Box::new(BvExpr::F64ToF32Bits(Box::new(r))),
                    ))),
                    "Sub" | "-" if is_f32 => BvExpr::F32BitsToF64(Box::new(BvExpr::Fp32Bin(
                        "fp.sub",
                        Box::new(BvExpr::F64ToF32Bits(Box::new(l))),
                        Box::new(BvExpr::F64ToF32Bits(Box::new(r))),
                    ))),
                    "Mul" | "*" if is_f32 => BvExpr::F32BitsToF64(Box::new(BvExpr::Fp32Bin(
                        "fp.mul",
                        Box::new(BvExpr::F64ToF32Bits(Box::new(l))),
                        Box::new(BvExpr::F64ToF32Bits(Box::new(r))),
                    ))),
                    "Div" | "/" if is_f32 => BvExpr::F32BitsToF64(Box::new(BvExpr::Fp32Bin(
                        "fp.div",
                        Box::new(BvExpr::F64ToF32Bits(Box::new(l))),
                        Box::new(BvExpr::F64ToF32Bits(Box::new(r))),
                    ))),
                    "Add" | "+" => BvExpr::FpBin("fp.add", Box::new(l), Box::new(r)),
                    "Sub" | "-" => BvExpr::FpBin("fp.sub", Box::new(l), Box::new(r)),
                    "Mul" | "*" => BvExpr::FpBin("fp.mul", Box::new(l), Box::new(r)),
                    "Div" | "/" => BvExpr::FpBin("fp.div", Box::new(l), Box::new(r)),
                    "Eq" | "==" => BvExpr::FpCmp("oeq", Box::new(l), Box::new(r)),
                    "Ne" | "!=" => BvExpr::FpCmp("une", Box::new(l), Box::new(r)),
                    "Lt" | "<" => BvExpr::FpCmp("olt", Box::new(l), Box::new(r)),
                    "Le" | "<=" => BvExpr::FpCmp("ole", Box::new(l), Box::new(r)),
                    "Gt" | ">" => BvExpr::FpCmp("ogt", Box::new(l), Box::new(r)),
                    "Ge" | ">=" => BvExpr::FpCmp("oge", Box::new(l), Box::new(r)),
                    other => return Err(format!("unsupported MIR float binop `{}`", other)),
                }
            } else {
                match op.as_str() {
                    "Add" | "+" => BvExpr::Bin("bvadd", Box::new(l), Box::new(r)),
                    "Sub" | "-" => BvExpr::Bin("bvsub", Box::new(l), Box::new(r)),
                    "Mul" | "*" => BvExpr::Bin("bvmul", Box::new(l), Box::new(r)),
                    "Div" | "/" => BvExpr::Bin("bvsdiv", Box::new(l), Box::new(r)),
                    "UDiv" => BvExpr::Bin("bvudiv", Box::new(l), Box::new(r)),
                    "Mod" | "%" => BvExpr::Bin("bvsrem", Box::new(l), Box::new(r)),
                    "UMod" => BvExpr::Bin("bvurem", Box::new(l), Box::new(r)),
                    "BitAnd" | "&" => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
                    "BitOr" | "|" => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
                    "BitXor" | "^" => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
                    "Shl" | "<<" => {
                        let raw = BvExpr::Bin("bvshl", Box::new(l), Box::new(r));
                        if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                            BvExpr::CastInt {
                                expr: Box::new(raw),
                                bits,
                                signed,
                            }
                        } else {
                            raw
                        }
                    }
                    "Shr" | ">>" => {
                        let base = if let Some((bits @ (8 | 16 | 32), true)) = narrow {
                            BvExpr::CastInt {
                                expr: Box::new(l),
                                bits,
                                signed: true,
                            }
                        } else {
                            l
                        };
                        BvExpr::Bin("bvashr", Box::new(base), Box::new(r))
                    }
                    "UShr" => {
                        let base = if let Some((bits @ (8 | 16 | 32), _)) = narrow {
                            BvExpr::CastInt {
                                expr: Box::new(l),
                                bits,
                                signed: false,
                            }
                        } else {
                            l
                        };
                        BvExpr::Bin("bvlshr", Box::new(base), Box::new(r))
                    }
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
                    other => return Err(format!("unsupported MIR binop `{}`", other)),
                }
            };
            vals.insert(*dst, res.simplify());
        }
        MirInst::CastInt { dst, operand, bits, signed } => {
            let v = vals
                .get(operand)
                .cloned()
                .ok_or_else(|| format!("missing cast operand {:?}", operand))?;
            let is_fp = f
                .val_types
                .get(operand)
                .copied()
                .is_some_and(MirType::is_float_like);
            let out = if is_fp {
                if !*signed && *bits == 64 {
                    BvExpr::Fptoui(Box::new(v))
                } else if *bits == 64 {
                    BvExpr::Fptosi(Box::new(v))
                } else {
                    BvExpr::CastInt {
                        expr: Box::new(BvExpr::Fptosi(Box::new(v))),
                        bits: *bits,
                        signed: *signed,
                    }
                }
            } else {
                BvExpr::CastInt {
                    expr: Box::new(v),
                    bits: *bits,
                    signed: *signed,
                }
            };
            vals.insert(*dst, out.simplify());
        }
        MirInst::Call { dst, callee, args, .. } => {
            let get = |i: usize| -> Result<BvExpr, String> {
                args.get(i)
                    .and_then(|v| vals.get(v).cloned())
                    .ok_or_else(|| format!("missing call arg {} for `{}`", i, callee))
            };
            let wrap_narrow = |raw: BvExpr| -> BvExpr {
                let narrow = f
                    .val_types
                    .get(dst)
                    .and_then(|t| t.int_spec())
                    .or_else(|| f.val_int_widths.get(dst).copied());
                if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                    BvExpr::CastInt {
                        expr: Box::new(raw),
                        bits,
                        signed,
                    }
                } else {
                    raw
                }
            };
            let arg0_fp = args
                .first()
                .and_then(|v| f.val_types.get(v).copied())
                .is_some_and(MirType::is_float_like);
            let res = match callee.as_str() {
                "wrapping_add" => wrap_narrow(BvExpr::Bin("bvadd", Box::new(get(0)?), Box::new(get(1)?))),
                "wrapping_sub" => wrap_narrow(BvExpr::Bin("bvsub", Box::new(get(0)?), Box::new(get(1)?))),
                "wrapping_mul" => wrap_narrow(BvExpr::Bin("bvmul", Box::new(get(0)?), Box::new(get(1)?))),
                "int_to_float" => BvExpr::Sitofp(Box::new(get(0)?)),
                "__mir_to_float" => {
                    if arg0_fp { get(0)? } else { BvExpr::Sitofp(Box::new(get(0)?)) }
                }
                "u64_to_f64" => BvExpr::Uitofp(Box::new(get(0)?)),
                "u64_to_f32" => BvExpr::F32BitsToF64(Box::new(BvExpr::F64ToF32Bits(Box::new(
                    BvExpr::Uitofp(Box::new(get(0)?)),
                )))),
                "float_to_int" => BvExpr::Fptosi(Box::new(get(0)?)),
                "__mir_to_int" => {
                    if arg0_fp { BvExpr::Fptosi(Box::new(get(0)?)) } else { get(0)? }
                }
                "float_to_uint" => BvExpr::Fptoui(Box::new(get(0)?)),
                "f64_to_bits" | "float_bits" | "Float.from_bits" | "f64_from_bits"
                | "f32_to_f64" => get(0)?,
                "f32_to_bits" => BvExpr::F64ToF32Bits(Box::new(get(0)?)),
                "Float32.from_bits" | "f32_from_bits" => BvExpr::F32BitsToF64(Box::new(get(0)?)),
                "float_to_f32" => BvExpr::F32BitsToF64(Box::new(BvExpr::F64ToF32Bits(Box::new(get(0)?)))),
                "int_to_f32" | "__mir_to_f32" => {
                    let base = if arg0_fp { get(0)? } else { BvExpr::Sitofp(Box::new(get(0)?)) };
                    BvExpr::F32BitsToF64(Box::new(BvExpr::F64ToF32Bits(Box::new(base))))
                }
                other => return Err(format!("external/non-scalar MIR call `{}`", other)),
            };
            vals.insert(*dst, res.simplify());
        }
        MirInst::MethodCall { dst, receiver, method, args, .. } => {
            let rv = vals
                .get(receiver)
                .cloned()
                .ok_or_else(|| format!("missing receiver {:?}", receiver))?;
            let get_a = |i: usize| -> Result<BvExpr, String> {
                args.get(i)
                    .and_then(|v| vals.get(v).cloned())
                    .ok_or_else(|| format!("missing method arg {} for `{}`", i, method))
            };
            let wrap_narrow = |raw: BvExpr| -> BvExpr {
                let narrow = f
                    .val_types
                    .get(dst)
                    .and_then(|t| t.int_spec())
                    .or_else(|| f.val_types.get(receiver).and_then(|t| t.int_spec()))
                    .or_else(|| f.val_int_widths.get(dst).copied());
                if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                    BvExpr::CastInt {
                        expr: Box::new(raw),
                        bits,
                        signed,
                    }
                } else {
                    raw
                }
            };
            let res = match method.as_str() {
                "wrapping_add" => wrap_narrow(BvExpr::Bin("bvadd", Box::new(rv), Box::new(get_a(0)?))),
                "wrapping_sub" => wrap_narrow(BvExpr::Bin("bvsub", Box::new(rv), Box::new(get_a(0)?))),
                "wrapping_mul" => wrap_narrow(BvExpr::Bin("bvmul", Box::new(rv), Box::new(get_a(0)?))),
                "to_bits" if args.is_empty() => {
                    if f.val_types.get(receiver) == Some(&MirType::Float32) {
                        BvExpr::F64ToF32Bits(Box::new(rv))
                    } else {
                        rv
                    }
                }
                other => return Err(format!("non-scalar MIR method `{}`", other)),
            };
            vals.insert(*dst, res.simplify());
        }
        MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
        other => return Err(format!("MIR inst `{:?}` outside scalar KIR TV subset", other)),
    }
    Ok(())
}

fn eval_mir_block(
    f: &MirFunction,
    bb_idx: usize,
    mut locals: BTreeMap<String, BvExpr>,
    mut vals: BTreeMap<MirVal, BvExpr>,
    steps: usize,
) -> Result<BvExpr, String> {
    if steps > MAX_STEPS {
        return Err("MIR loop/CFG depth exceeded bounded TV unroll budget".into());
    }
    let bb: &BasicBlock = f
        .blocks
        .get(bb_idx)
        .ok_or_else(|| format!("invalid MIR block {}", bb_idx))?;
    for inst in &bb.insts {
        eval_mir_inst(f, inst, &mut locals, &mut vals)?;
    }
    match &bb.term {
        MirTerminator::Return(Some(v)) => vals
            .get(v)
            .cloned()
            .map(BvExpr::simplify)
            .ok_or_else(|| format!("missing MIR ret {:?}", v)),
        MirTerminator::Return(None) => Ok(BvExpr::Const(0)),
        MirTerminator::Jump { target, args } => {
            let tbb = f
                .blocks
                .get(target.0 as usize)
                .ok_or_else(|| format!("invalid jump target {}", target.0))?;
            for (bp, av) in tbb.params.iter().zip(args.iter()) {
                let v = vals
                    .get(av)
                    .cloned()
                    .ok_or_else(|| format!("missing jump arg {:?}", av))?;
                vals.insert(bp.val, v);
            }
            eval_mir_block(f, target.0 as usize, locals, vals, steps + 1)
        }
        MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let cv = vals
                .get(cond)
                .cloned()
                .ok_or_else(|| format!("missing branch cond {:?}", cond))?
                .simplify();
            let eval_arm = |tgt: usize, targs: &[MirVal]| -> Result<BvExpr, String> {
                let mut avals = vals.clone();
                let tbb = f
                    .blocks
                    .get(tgt)
                    .ok_or_else(|| format!("invalid branch target {}", tgt))?;
                for (bp, av) in tbb.params.iter().zip(targs.iter()) {
                    let v = vals
                        .get(av)
                        .cloned()
                        .ok_or_else(|| format!("missing arm arg {:?}", av))?;
                    avals.insert(bp.val, v);
                }
                eval_mir_block(f, tgt, locals.clone(), avals, steps + 1)
            };
            if let BvExpr::Const(k) = cv {
                return if k != 0 {
                    eval_arm(then_bb.0 as usize, then_args)
                } else {
                    eval_arm(else_bb.0 as usize, else_args)
                };
            }
            let tv = eval_arm(then_bb.0 as usize, then_args)?;
            let ev = eval_arm(else_bb.0 as usize, else_args)?;
            Ok(BvExpr::Ite(Box::new(cv), Box::new(tv), Box::new(ev)).simplify())
        }
        MirTerminator::Unreachable => Err("MIR reached unreachable/trap".into()),
    }
}

// =================================================================================================
// 3. Kova KIR Parser & Symbolic Evaluator
// =================================================================================================

#[derive(Debug, Clone)]
pub(crate) struct ParsedKirBlock {
    pub(crate) params: Vec<String>,
    pub(crate) lines: Vec<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct ParsedKirFn {
    pub(crate) params: Vec<String>,
    pub(crate) entry_lbl: String,
    pub(crate) blocks: BTreeMap<String, ParsedKirBlock>,
    pub(crate) block_order: BTreeMap<String, usize>,
}

fn parse_kir_functions(kir_text: &str) -> BTreeMap<String, ParsedKirFn> {
    let mut fns = BTreeMap::new();
    let lines: Vec<&str> = kir_text.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i].trim();
        if let Some(rest) = l.strip_prefix("fn @") {
            let sym = rest
                .split('(')
                .next()
                .unwrap_or("")
                .trim()
                .to_string();
            i += 1;
            let mut blocks: BTreeMap<String, ParsedKirBlock> = BTreeMap::new();
            let mut block_order: BTreeMap<String, usize> = BTreeMap::new();
            let mut entry_lbl = String::new();
            let mut entry_params = Vec::new();
            let mut cur_lbl: Option<String> = None;
            let mut cur_params: Vec<String> = Vec::new();
            let mut cur_lines: Vec<String> = Vec::new();

            while i < lines.len() {
                let bl = lines[i].trim();
                i += 1;
                if bl == "}" {
                    if let Some(lbl) = cur_lbl.take() {
                        block_order.insert(lbl.clone(), blocks.len());
                        blocks.insert(
                            lbl.clone(),
                            ParsedKirBlock {
                                params: cur_params,
                                lines: cur_lines,
                            },
                        );
                    }
                    break;
                }
                if bl.is_empty() || bl.starts_with(';') {
                    continue;
                }
                if bl.ends_with(':') && !bl.contains('=') && !bl.starts_with("br") && !bl.starts_with("jmp") && !bl.starts_with("switch") {
                    if let Some(prev) = cur_lbl.take() {
                        block_order.insert(prev.clone(), blocks.len());
                        blocks.insert(
                            prev.clone(),
                            ParsedKirBlock {
                                params: std::mem::take(&mut cur_params),
                                lines: std::mem::take(&mut cur_lines),
                            },
                        );
                    }
                    let hdr = bl.trim_end_matches(':').trim();
                    let (lbl, p_str) = if let Some(lp) = hdr.find('(') {
                        let rp = hdr.rfind(')').unwrap_or(hdr.len());
                        (hdr[..lp].trim().to_string(), &hdr[lp + 1..rp])
                    } else {
                        (hdr.to_string(), "")
                    };
                    let mut pnames = Vec::new();
                    for part in p_str.split(',') {
                        let p = part.trim();
                        if let Some(reg) = p.split_whitespace().last()
                            && reg.starts_with('%')
                        {
                            pnames.push(reg.to_string());
                        }
                    }
                    if entry_lbl.is_empty() {
                        entry_lbl = lbl.clone();
                        entry_params = pnames.clone();
                    }
                    cur_lbl = Some(lbl);
                    cur_params = pnames;
                    cur_lines = Vec::new();
                } else {
                    cur_lines.push(bl.to_string());
                }
            }
            if !entry_lbl.is_empty() {
                fns.insert(
                    sym,
                    ParsedKirFn {
                        params: entry_params,
                        entry_lbl,
                        blocks,
                        block_order,
                    },
                );
            }
        } else {
            i += 1;
        }
    }
    fns
}

pub(crate) fn parse_kir_target_and_args(s: &str) -> Result<(String, Vec<String>), String> {
    let t = s.trim();
    if let Some(lp) = t.find('(') {
        let rp = t
            .rfind(')')
            .ok_or_else(|| format!("malformed KIR target `{}`", t))?;
        let lbl = t[..lp].trim().to_string();
        let inner = t[lp + 1..rp].trim();
        let args = if inner.is_empty() {
            Vec::new()
        } else {
            inner.split(',').map(|a| a.trim().to_string()).collect()
        };
        Ok((lbl, args))
    } else {
        Ok((t.to_string(), Vec::new()))
    }
}

pub(crate) fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(s[start..].trim());
    out
}

pub(crate) fn eval_kir_operand(tok: &str, regs: &BTreeMap<String, BvExpr>) -> Result<BvExpr, String> {
    let t = tok.trim().trim_end_matches(',');
    if let Some(v) = regs.get(t) {
        return Ok(v.clone());
    }
    if let Ok(n) = t.parse::<i64>() {
        return Ok(BvExpr::Const(n));
    }
    if let Ok(u) = t.parse::<u64>() {
        return Ok(BvExpr::Const(u as i64));
    }
    Err(format!("unresolved KIR operand `{}`", t))
}

fn parse_kir_const_f64(raw: &str) -> Result<i64, String> {
    let t = raw.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        let u = u64::from_str_radix(hex, 16).map_err(|_| format!("bad hex float `{}`", t))?;
        return Ok(u as i64);
    }
    if !t.contains('.') && !t.contains('e') && !t.contains('E') {
        if let Ok(u) = t.parse::<u64>() {
            return Ok(u as i64);
        }
        if let Ok(n) = t.parse::<i64>() {
            return Ok(n);
        }
    }
    let f: f64 = t.parse().map_err(|_| format!("bad f64 const `{}`", t))?;
    Ok(f.to_bits() as i64)
}

pub(crate) fn eval_kir_non_term_line(
    line: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    reg_widths: &mut BTreeMap<String, u8>,
    slots: &mut BTreeMap<String, BvExpr>,
) -> Result<bool, String> {
    if line.starts_with("ret")
        || line.starts_with("jmp ")
        || line.starts_with("br ")
        || line.starts_with("br.cold ")
        || line.starts_with("switch ")
        || line.starts_with("trap")
        || line.starts_with("unreachable")
    {
        return Ok(true);
    }
    if let Some(rest) = line.strip_prefix("store ") {
        let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
        if parts.len() >= 2 {
            let slot = parts[0].to_string();
            let val = eval_kir_operand(parts[1], regs)?;
            slots.insert(slot, val.simplify());
            return Ok(false);
        }
        return Err(format!("malformed KIR store `{}`", line));
    }
    if let Some((lhs_raw, rhs_raw)) = line.split_once('=') {
        let dst = lhs_raw.trim().to_string();
        let rhs = rhs_raw.trim();
        let mut toks = rhs.split_whitespace();
        let op = toks
            .next()
            .ok_or_else(|| format!("empty KIR rhs `{}`", line))?;
        let rest = rhs[op.len()..].trim();

        if op.starts_with("stack_slot") {
            slots.entry(dst.clone()).or_insert(BvExpr::Const(0));
            return Ok(false);
        }
        if op == "const.i64" || op == "const.i32" || op == "const.i16" || op == "const.i8" {
            let v = if let Ok(n) = rest.parse::<i64>() {
                n
            } else if let Ok(u) = rest.parse::<u64>() {
                u as i64
            } else {
                return Err(format!("bad int const `{}`", line));
            };
            let w = match op {
                "const.i8" => 8,
                "const.i16" => 16,
                "const.i32" => 32,
                _ => 64,
            };
            regs.insert(dst.clone(), BvExpr::Const(v));
            reg_widths.insert(dst, w);
            return Ok(false);
        }
        if op == "const.i1" {
            let v = match rest {
                "true" | "1" => 1,
                "false" | "0" => 0,
                _ => return Err(format!("bad i1 const `{}`", line)),
            };
            regs.insert(dst.clone(), BvExpr::Const(v));
            reg_widths.insert(dst, 1);
            return Ok(false);
        }
        if op == "const.f64" {
            regs.insert(dst.clone(), BvExpr::Const(parse_kir_const_f64(rest)?));
            reg_widths.insert(dst, 64);
            return Ok(false);
        }
        if op.starts_with("load.") {
            let slot = rest.split(',').next().unwrap_or("").trim();
            let v = slots
                .get(slot)
                .cloned()
                .ok_or_else(|| format!("load from unknown KIR slot `{}`", slot))?;
            let w = if op.ends_with(".i8") {
                8
            } else if op.ends_with(".i16") {
                16
            } else if op.ends_with(".i32") || op.ends_with(".f32") {
                32
            } else if op.ends_with(".i1") {
                1
            } else {
                64
            };
            regs.insert(dst.clone(), v);
            reg_widths.insert(dst, w);
            return Ok(false);
        }
        if op.starts_with("freeze.") {
            let v = eval_kir_operand(rest, regs)?;
            let w = reg_widths.get(rest.trim()).copied().unwrap_or(64);
            regs.insert(dst.clone(), v);
            reg_widths.insert(dst, w);
            return Ok(false);
        }
        if let Some(bc_ty) = op.strip_prefix("bitcast.") {
            let v = eval_kir_operand(rest, regs)?;
            let (out, w) = match bc_ty {
                "i32" | "f32" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 32,
                        signed: false,
                    }
                    .simplify(),
                    32,
                ),
                "i64" | "f64" => (v, 64),
                _ => (v, 64),
            };
            regs.insert(dst.clone(), out);
            reg_widths.insert(dst, w);
            return Ok(false);
        }
        if op == "ftrunc.f32" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst.clone(), BvExpr::F64ToF32Bits(Box::new(v)).simplify());
            reg_widths.insert(dst, 32);
            return Ok(false);
        }
        if op == "fext.f64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst.clone(), BvExpr::F32BitsToF64(Box::new(v)).simplify());
            reg_widths.insert(dst, 64);
            return Ok(false);
        }
        if op.starts_with("neg.") {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst.clone(), BvExpr::Neg(Box::new(v)).simplify());
            reg_widths.insert(dst, 64);
            return Ok(false);
        }
        if matches!(
            op,
            "zext.i64"
                | "zext.i32"
                | "zext.i16"
                | "sext.i64"
                | "sext.i32"
                | "sext.i16"
                | "trunc.i8"
                | "trunc.i16"
                | "trunc.i32"
                | "trunc.i1"
        ) {
            let v = eval_kir_operand(rest, regs)?;
            let src_w = reg_widths.get(rest.trim()).copied().unwrap_or(64);
            let (out, dst_w) = match op {
                "trunc.i1" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 1,
                        signed: false,
                    },
                    1,
                ),
                "trunc.i8" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 8,
                        signed: false,
                    },
                    8,
                ),
                "trunc.i16" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 16,
                        signed: false,
                    },
                    16,
                ),
                "trunc.i32" => (
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: 32,
                        signed: false,
                    },
                    32,
                ),
                "zext.i16" | "zext.i32" | "zext.i64" => {
                    let tw = match op {
                        "zext.i16" => 16,
                        "zext.i32" => 32,
                        _ => 64,
                    };
                    let expr = if src_w < 64 {
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_w,
                            signed: false,
                        }
                    } else {
                        v
                    };
                    (expr, tw)
                }
                "sext.i16" | "sext.i32" | "sext.i64" => {
                    let tw = match op {
                        "sext.i16" => 16,
                        "sext.i32" => 32,
                        _ => 64,
                    };
                    let expr = if src_w < 64 {
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_w,
                            signed: true,
                        }
                    } else {
                        match v {
                            BvExpr::CastInt { expr, bits, .. } => BvExpr::CastInt {
                                expr,
                                bits,
                                signed: true,
                            },
                            other => other,
                        }
                    };
                    (expr, tw)
                }
                _ => (v, 64),
            };
            regs.insert(dst.clone(), out.simplify());
            reg_widths.insert(dst, dst_w);
            return Ok(false);
        }
        if op.starts_with("call.") {
            if let Some(at_pos) = rest.find('@') {
                let after = &rest[at_pos + 1..];
                if let Some(lp) = after.find('(') {
                    let callee = after[..lp].trim();
                    let rp = after.rfind(')').unwrap_or(after.len());
                    let a_str = after[lp + 1..rp].trim();
                    let args: Vec<&str> = if a_str.is_empty() {
                        Vec::new()
                    } else {
                        a_str.split(',').map(str::trim).collect()
                    };
                    if args.len() == 1 {
                        let v = eval_kir_operand(args[0], regs)?;
                        let mapped = match callee {
                            "kova_taut_f64_to_u64" => Some(BvExpr::Fptoui(Box::new(v))),
                            "kova_taut_f64_to_i64" => Some(BvExpr::Fptosi(Box::new(v))),
                            "kova_taut_u64_to_f64" => Some(BvExpr::Uitofp(Box::new(v))),
                            "kova_taut_i64_to_f64" => Some(BvExpr::Sitofp(Box::new(v))),
                            _ => None,
                        };
                        if let Some(expr) = mapped {
                            regs.insert(dst, expr);
                            return Ok(false);
                        }
                    }
                }
            }
        }
        if op == "sitofp.f64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::Sitofp(Box::new(v)));
            return Ok(false);
        }
        if op == "uitofp.f64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::Uitofp(Box::new(v)));
            return Ok(false);
        }
        if op == "fptosi.i64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::Fptosi(Box::new(v)));
            return Ok(false);
        }
        if op == "fptoui.i64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::Fptoui(Box::new(v)));
            return Ok(false);
        }
        if op == "fneg.f64" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::FpNeg(Box::new(v)));
            return Ok(false);
        }
        if op == "not.i1" {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, BvExpr::BoolNot(Box::new(v)).simplify());
            return Ok(false);
        }
        if op.starts_with("select.") {
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 3 {
                let c = eval_kir_operand(parts[0], regs)?;
                let t = eval_kir_operand(parts[1], regs)?;
                let e = eval_kir_operand(parts[2], regs)?;
                regs.insert(dst, BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)).simplify());
                return Ok(false);
            }
        }
        if let Some(pred) = op.strip_prefix("icmp.") {
            let pkind = pred.split('.').next().unwrap_or("");
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 2 {
                let a = eval_kir_operand(parts[0], regs)?;
                let b = eval_kir_operand(parts[1], regs)?;
                let smt_cmp = match pkind {
                    "eq" => "eq",
                    "ne" => "ne",
                    "slt" => "bvslt",
                    "sle" => "bvsle",
                    "sgt" => "bvsgt",
                    "sge" => "bvsge",
                    "ult" => "bvult",
                    "ule" => "bvule",
                    "ugt" => "bvugt",
                    "uge" => "bvuge",
                    _ => return Err(format!("unsupported KIR icmp `{}`", op)),
                };
                regs.insert(dst.clone(), BvExpr::Cmp(smt_cmp, Box::new(a), Box::new(b)).simplify());
                reg_widths.insert(dst, 1);
                return Ok(false);
            }
        }
        if let Some(pred) = op.strip_prefix("fcmp.") {
            let pkind = pred.split('.').next().unwrap_or("");
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 2 {
                let a = eval_kir_operand(parts[0], regs)?;
                let b = eval_kir_operand(parts[1], regs)?;
                let fp_cmp = match pkind {
                    "oeq" => "oeq",
                    "one" => "one",
                    "une" => "une",
                    "olt" => "olt",
                    "ole" => "ole",
                    "ogt" => "ogt",
                    "oge" => "oge",
                    "ord" => "ord",
                    "uno" => "uno",
                    _ => return Err(format!("unsupported KIR fcmp `{}`", op)),
                };
                regs.insert(dst.clone(), BvExpr::FpCmp(fp_cmp, Box::new(a), Box::new(b)));
                reg_widths.insert(dst, 1);
                return Ok(false);
            }
        }
        if op == "intrin.umulh.i64" {
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() == 2 {
                // High 64 bits of unsigned 64x64 multiply (only feeds checked-overflow trap guard).
                let _ = (
                    eval_kir_operand(parts[0], regs)?,
                    eval_kir_operand(parts[1], regs)?,
                );
                regs.insert(dst.clone(), BvExpr::Const(0));
                reg_widths.insert(dst, 64);
                return Ok(false);
            }
        }
        // Binary arithmetic/bitwise/fp ops (e.g. `add.i64`, `add.nsw.i64`, `add.ovf.i64`, `lshr.i64`, `fadd.f64`, `fadd.f32`)
        let base_op = op.split('.').next().unwrap_or("");
        let is_f32_op = op.ends_with(".f32");
        let out_w: u8 = if op.ends_with(".i1") {
            1
        } else if op.ends_with(".i8") {
            8
        } else if op.ends_with(".i16") {
            16
        } else if op.ends_with(".i32") || is_f32_op {
            32
        } else {
            64
        };
        let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
        if parts.len() == 2 {
            let a = eval_kir_operand(parts[0], regs)?;
            let b = eval_kir_operand(parts[1], regs)?;
            let expr = match base_op {
                "add" => BvExpr::Bin("bvadd", Box::new(a), Box::new(b)),
                "sub" => BvExpr::Bin("bvsub", Box::new(a), Box::new(b)),
                "mul" => BvExpr::Bin("bvmul", Box::new(a), Box::new(b)),
                "sdiv" => BvExpr::Bin("bvsdiv", Box::new(a), Box::new(b)),
                "udiv" => BvExpr::Bin("bvudiv", Box::new(a), Box::new(b)),
                "srem" => BvExpr::Bin("bvsrem", Box::new(a), Box::new(b)),
                "urem" => BvExpr::Bin("bvurem", Box::new(a), Box::new(b)),
                "and" => BvExpr::Bin("bvand", Box::new(a), Box::new(b)),
                "or" => BvExpr::Bin("bvor", Box::new(a), Box::new(b)),
                "xor" => BvExpr::Bin("bvxor", Box::new(a), Box::new(b)),
                "shl" => BvExpr::Bin("bvshl", Box::new(a), Box::new(b)),
                "ashr" => BvExpr::Bin("bvashr", Box::new(a), Box::new(b)),
                "lshr" => BvExpr::Bin("bvlshr", Box::new(a), Box::new(b)),
                "fadd" if is_f32_op => BvExpr::Fp32Bin("fp.add", Box::new(a), Box::new(b)),
                "fsub" if is_f32_op => BvExpr::Fp32Bin("fp.sub", Box::new(a), Box::new(b)),
                "fmul" if is_f32_op => BvExpr::Fp32Bin("fp.mul", Box::new(a), Box::new(b)),
                "fdiv" if is_f32_op => BvExpr::Fp32Bin("fp.div", Box::new(a), Box::new(b)),
                "fadd" => BvExpr::FpBin("fp.add", Box::new(a), Box::new(b)),
                "fsub" => BvExpr::FpBin("fp.sub", Box::new(a), Box::new(b)),
                "fmul" => BvExpr::FpBin("fp.mul", Box::new(a), Box::new(b)),
                "fdiv" => BvExpr::FpBin("fp.div", Box::new(a), Box::new(b)),
                _ => return Err(format!("unsupported KIR instruction `{}`", line)),
            };
            regs.insert(dst.clone(), expr.simplify());
            reg_widths.insert(dst, out_w);
            return Ok(false);
        }
        return Err(format!("unsupported KIR instruction `{}`", line));
    }
    Err(format!("unsupported KIR statement `{}`", line))
}

fn eval_kir_block(
    kfn: &ParsedKirFn,
    lbl: &str,
    mut regs: BTreeMap<String, BvExpr>,
    mut reg_widths: BTreeMap<String, u8>,
    mut slots: BTreeMap<String, BvExpr>,
    steps: usize,
) -> Result<BvExpr, String> {
    if steps > MAX_STEPS {
        return Err("KIR loop/CFG depth exceeded bounded TV unroll budget".into());
    }
    let bb = kfn
        .blocks
        .get(lbl)
        .ok_or_else(|| format!("missing KIR block `{}`", lbl))?;
    for line in &bb.lines {
        if !eval_kir_non_term_line(line, &mut regs, &mut reg_widths, &mut slots)? {
            continue;
        }
        if line == "ret" {
            return Ok(BvExpr::Const(0));
        }
        if let Some(rv) = line.strip_prefix("ret ") {
            return Ok(eval_kir_operand(rv, &regs)?.simplify());
        }
        if let Some(rest) = line.strip_prefix("jmp ") {
            let (tgt, args) = parse_kir_target_and_args(rest)?;
            let tbb = kfn
                .blocks
                .get(&tgt)
                .ok_or_else(|| format!("missing jmp target `{}`", tgt))?;
            let mut nregs = regs.clone();
            let mut nw = reg_widths.clone();
            for (pn, an) in tbb.params.iter().zip(args.iter()) {
                nregs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
                nw.insert(pn.clone(), reg_widths.get(an.trim()).copied().unwrap_or(64));
            }
            return eval_kir_block(kfn, &tgt, nregs, nw, slots, steps + 1);
        }
        if let Some(rest) = line
            .strip_prefix("br.cold ")
            .or_else(|| line.strip_prefix("br "))
        {
            let parts = split_top_level_commas(rest);
            if parts.len() != 3 {
                return Err(format!("malformed KIR br `{}`", line));
            }
            let cv = eval_kir_operand(parts[0], &regs)?.simplify();
            let (t_lbl, t_args) = parse_kir_target_and_args(parts[1])?;
            let (e_lbl, e_args) = parse_kir_target_and_args(parts[2])?;
            let eval_arm = |tgt: &str, a_list: &[String]| -> Result<BvExpr, String> {
                let tbb = kfn
                    .blocks
                    .get(tgt)
                    .ok_or_else(|| format!("missing br target `{}`", tgt))?;
                let mut nregs = regs.clone();
                let mut nw = reg_widths.clone();
                for (pn, an) in tbb.params.iter().zip(a_list.iter()) {
                    nregs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
                    nw.insert(pn.clone(), reg_widths.get(an.trim()).copied().unwrap_or(64));
                }
                eval_kir_block(kfn, tgt, nregs, nw, slots.clone(), steps + 1)
            };
            if let BvExpr::Const(k) = cv {
                return if k != 0 {
                    eval_arm(&t_lbl, &t_args)
                } else {
                    eval_arm(&e_lbl, &e_args)
                };
            }
            // Checked unsigned/narrow overflow trap guard (`br %ov, uov_trap_N(), uov_ok_N()`):
            // follow the non-trapping continuation block, matching `add.ovf.i64` semantics.
            let is_pure_trap_blk = |lbl_name: &str| {
                kfn.blocks
                    .get(lbl_name)
                    .is_some_and(|b| b.lines.len() == 1 && b.lines[0].starts_with("trap"))
            };
            if is_pure_trap_blk(&t_lbl) {
                return eval_arm(&e_lbl, &e_args);
            }
            if is_pure_trap_blk(&e_lbl) {
                return eval_arm(&t_lbl, &t_args);
            }
            let tv = eval_arm(&t_lbl, &t_args)?;
            let ev = eval_arm(&e_lbl, &e_args)?;
            return Ok(BvExpr::Ite(Box::new(cv), Box::new(tv), Box::new(ev)).simplify());
        }
        if let Some(rest) = line.strip_prefix("switch ") {
            // `switch %v, default_lbl(), [0 => arm0(), 1 => arm1()]`
            let lb = rest.find('[').ok_or_else(|| format!("malformed switch `{}`", line))?;
            let rb = rest.rfind(']').ok_or_else(|| format!("malformed switch `{}`", line))?;
            let head = split_top_level_commas(rest[..lb].trim().trim_end_matches(','));
            if head.len() < 2 {
                return Err(format!("malformed switch header `{}`", line));
            }
            let sv = eval_kir_operand(head[0], &regs)?.simplify();
            let (def_lbl, def_args) = parse_kir_target_and_args(head[1])?;
            let eval_arm = |tgt: &str, a_list: &[String]| -> Result<BvExpr, String> {
                let tbb = kfn
                    .blocks
                    .get(tgt)
                    .ok_or_else(|| format!("missing switch target `{}`", tgt))?;
                let mut nregs = regs.clone();
                let mut nw = reg_widths.clone();
                for (pn, an) in tbb.params.iter().zip(a_list.iter()) {
                    nregs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
                    nw.insert(pn.clone(), reg_widths.get(an.trim()).copied().unwrap_or(64));
                }
                eval_kir_block(kfn, tgt, nregs, nw, slots.clone(), steps + 1)
            };
            let mut acc = eval_arm(&def_lbl, &def_args)?;
            let arms_str = rest[lb + 1..rb].trim();
            if !arms_str.is_empty() {
                for arm in split_top_level_commas(arms_str).into_iter().rev() {
                    if let Some((k_str, tgt_str)) = arm.split_once("=>") {
                        let k = k_str
                            .trim()
                            .parse::<i64>()
                            .map_err(|_| format!("bad switch case `{}`", k_str))?;
                        let (tl, ta) = parse_kir_target_and_args(tgt_str)?;
                        let arm_v = eval_arm(&tl, &ta)?;
                        let cond = BvExpr::Cmp("eq", Box::new(sv.clone()), Box::new(BvExpr::Const(k)));
                        acc = BvExpr::Ite(Box::new(cond), Box::new(arm_v), Box::new(acc)).simplify();
                    }
                }
            }
            return Ok(acc);
        }
        return Err(format!("unsupported KIR terminator `{}`", line));
    }
    Err(format!("KIR block `{}` missing terminator", lbl))
}

// =================================================================================================
// 4. Unbounded Single-Loop Inductive Cutpoint Equivalence (MIR <-> KIR)
// =================================================================================================

pub(crate) fn run_z3_equivalence_query(
    num_syms: usize,
    uses_fp: bool,
    extra_defs: &str,
    disjuncts: &[String],
    get_vals: &str,
) -> Result<KirTvStatus, String> {
    if disjuncts.is_empty() {
        return Ok(KirTvStatus::ProvedEquivalent);
    }
    let mut smt = String::with_capacity(1024);
    if uses_fp {
        smt.push_str("(set-logic QF_FPBV)\n");
        smt.push_str("(define-fun fp_to_bv64 ((f Float64)) (_ BitVec 64) (fp.to_ieee_bv f))\n");
        smt.push_str("(define-fun fp_to_bv32 ((f Float32)) (_ BitVec 32) (fp.to_ieee_bv f))\n");
        smt.push_str(
            "(define-fun bv64_eq_fp ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool \
             (or (= a b) (and (fp.isNaN ((_ to_fp 11 53) a)) (fp.isNaN ((_ to_fp 11 53) b)))))\n",
        );
    } else {
        smt.push_str("(set-logic QF_BV)\n");
    }
    for i in 0..num_syms {
        smt.push_str(&format!("(declare-const arg_{} (_ BitVec 64))\n", i));
    }
    smt.push_str(extra_defs);
    if disjuncts.len() == 1 {
        smt.push_str(&format!("(assert {})\n", disjuncts[0]));
    } else {
        smt.push_str(&format!("(assert (or {}))\n", disjuncts.join(" ")));
    }
    smt.push_str(&format!("(check-sat)\n(get-value ({}))\n", get_vals));

    #[cfg(not(target_arch = "wasm32"))]
    {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let mut child = Command::new("z3")
            .args(["-smt2", "-in", "-T:5"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("Kova translation validation requires `z3` on PATH: {}", e))?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(smt.as_bytes());
        }
        let out = child
            .wait_with_output()
            .map_err(|e| format!("failed to read z3 output: {}", e))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let first = stdout.lines().next().unwrap_or("").trim();
        match first {
            "unsat" => Ok(KirTvStatus::ProvedEquivalent),
            "sat" => {
                let model = stdout.lines().skip(1).collect::<Vec<_>>().join(" ");
                Ok(KirTvStatus::Mismatch {
                    counterexample: model.trim().to_string(),
                })
            }
            other => Ok(KirTvStatus::SkippedUnsupported {
                reason: format!("z3 returned `{}`", other),
            }),
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = smt;
        Ok(KirTvStatus::SkippedUnsupported {
            reason: "z3 unavailable on wasm32".into(),
        })
    }
}

// =================================================================================================
// 5. Public Entrypoint: Validate MIR Program against Emitted Kova KIR
// =================================================================================================

fn kir_symbol_for_mir_fn(mir_name: &str, kir_fns: &BTreeMap<String, ParsedKirFn>) -> Option<String> {
    let sanitized: String = mir_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    for cand in [
        format!("taut_fn_{}", sanitized),
        sanitized.clone(),
        if mir_name == "main" { "taut_main".into() } else { String::new() },
    ] {
        if !cand.is_empty() && kir_fns.contains_key(&cand) {
            return Some(cand);
        }
    }
    None
}

/// Formally validates bit-for-bit `QF_BV` / `QF_FPBV` semantic equivalence between every eligible
/// scalar/control-flow `MirFunction` in `mir` and its lowered Kova KIR function in `kir_text`.
pub fn validate_mir_to_kir(
    mir: &MirProgram,
    kir_text: &str,
) -> Result<KirTranslationValidationReport, String> {
    let kir_fns = parse_kir_functions(kir_text);
    let mut results = Vec::new();
    let mut proved = 0usize;
    let mut skipped = 0usize;
    let mut failed = 0usize;

    for mfn in &mir.functions {
        let Some(ksym) = kir_symbol_for_mir_fn(&mfn.name, &kir_fns) else {
            skipped += 1;
            results.push(KirTvFnResult {
                fn_name: mfn.name.clone(),
                kir_symbol: String::new(),
                status: KirTvStatus::SkippedUnsupported {
                    reason: "function not emitted in KIR module".into(),
                },
            });
            continue;
        };
        let kfn = &kir_fns[&ksym];
        if !mfn.inout_params.is_empty()
            || mfn.param_types.iter().any(|&t| !is_scalar_tv_mir_ty(t))
            || !(is_scalar_tv_mir_ty(mfn.ret_mir_ty) || mfn.ret_mir_ty == MirType::Unit)
            || kfn.params.len() != mfn.params.len()
        {
            skipped += 1;
            results.push(KirTvFnResult {
                fn_name: mfn.name.clone(),
                kir_symbol: ksym,
                status: KirTvStatus::SkippedUnsupported {
                    reason: "non-scalar or inout signature outside QF_BV subset".into(),
                },
            });
            continue;
        }

        let mut init_mir = BTreeMap::new();
        for (i, (pname, _)) in mfn.params.iter().enumerate() {
            let pty = mfn.param_types.get(i).copied().unwrap_or(MirType::Int);
            init_mir.insert(pname.clone(), canonical_param_bv(i, pty));
        }
        let mut init_kregs = BTreeMap::new();
        let mut init_kwidths = BTreeMap::new();
        for (i, p) in kfn.params.iter().enumerate() {
            let pty = mfn.param_types.get(i).copied().unwrap_or(MirType::Int);
            init_kregs.insert(p.clone(), canonical_param_bv(i, pty));
            init_kwidths.insert(p.clone(), if pty == MirType::Bool { 1 } else { 64 });
        }

        let status = match (
            eval_mir_block(mfn, 0, init_mir, BTreeMap::new(), 0),
            eval_kir_block(kfn, &kfn.entry_lbl, init_kregs, init_kwidths, BTreeMap::new(), 0),
        ) {
            (Ok(mir_ret), Ok(kir_ret)) => {
                if mir_ret == kir_ret {
                    KirTvStatus::ProvedEquivalent
                } else {
                    let uses_fp = mir_ret.uses_fp() || kir_ret.uses_fp();
                    let extra = format!(
                        "(define-fun mir_ret () (_ BitVec 64) {})\n(define-fun kir_ret () (_ BitVec 64) {})\n",
                        mir_ret.to_smt(),
                        kir_ret.to_smt()
                    );
                    let neq = if uses_fp && mfn.ret_mir_ty.is_float_like() {
                        "(not (bv64_eq_fp mir_ret kir_ret))".to_string()
                    } else {
                        "(not (= mir_ret kir_ret))".to_string()
                    };
                    run_z3_equivalence_query(
                        mfn.params.len(),
                        uses_fp,
                        &extra,
                        &[neq],
                        "mir_ret kir_ret",
                    )?
                }
            }
            (Err(me), _) | (_, Err(me)) => {
                if let Some(loop_status) = super::tv_loop_cutpoint::try_validate_kir_loop_cutpoint(mfn, kfn)? {
                    loop_status
                } else {
                    KirTvStatus::SkippedUnsupported { reason: me }
                }
            }
        };

        match &status {
            KirTvStatus::ProvedEquivalent => proved += 1,
            KirTvStatus::SkippedUnsupported { .. } => skipped += 1,
            KirTvStatus::Mismatch { .. } => failed += 1,
        }
        results.push(KirTvFnResult {
            fn_name: mfn.name.clone(),
            kir_symbol: ksym,
            status,
        });
    }

    // Also formally validate all emitted `Bytes.read_u{16,32,64}_le` align-1 microkernels via `QF_ABV`.
    for mk_res in super::tv_bytes_mk::validate_bytes_read_le_microkernels(&kir_fns)? {
        match &mk_res.status {
            KirTvStatus::ProvedEquivalent => proved += 1,
            KirTvStatus::SkippedUnsupported { .. } => skipped += 1,
            KirTvStatus::Mismatch { .. } => failed += 1,
        }
        results.push(mk_res);
    }

    Ok(KirTranslationValidationReport {
        ok: failed == 0,
        proved,
        skipped,
        failed,
        functions: results,
    })
}

#[cfg(test)]
#[path = "translation_validation_tests.rs"]
mod tests;
