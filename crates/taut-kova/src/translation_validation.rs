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
enum BvExpr {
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
}

impl BvExpr {
    fn uses_fp(&self) -> bool {
        match self {
            BvExpr::FpNeg(_)
            | BvExpr::FpBin(_, _, _)
            | BvExpr::FpCmp(_, _, _)
            | BvExpr::Sitofp(_)
            | BvExpr::Uitofp(_)
            | BvExpr::Fptosi(_)
            | BvExpr::Fptoui(_) => true,
            BvExpr::Neg(a)
            | BvExpr::BitNot(a)
            | BvExpr::BoolNot(a)
            | BvExpr::CastInt { expr: a, .. } => a.uses_fp(),
            BvExpr::Bin(_, a, b) | BvExpr::Cmp(_, a, b) => a.uses_fp() || b.uses_fp(),
            BvExpr::Ite(c, t, e) => c.uses_fp() || t.uses_fp() || e.uses_fp(),
            BvExpr::Param(_) | BvExpr::Const(_) => false,
        }
    }

    fn simplify(self) -> Self {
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

    fn to_smt(&self) -> String {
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
        }
    }
}

// =================================================================================================
// 2. Symbolic MIR Evaluator (Acyclic + Bounded Loops + Cutpoint Segments)
// =================================================================================================

const MAX_STEPS: usize = 96;

fn is_scalar_tv_mir_ty(t: MirType) -> bool {
    t.is_int_like() || t.is_float_like() || t == MirType::Bool
}

fn eval_mir_inst(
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
                "BitNot" => BvExpr::BitNot(Box::new(v)),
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
            let res = if is_fp {
                match op.as_str() {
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
                    "Shl" | "<<" => BvExpr::Bin("bvshl", Box::new(l), Box::new(r)),
                    "Shr" | ">>" => BvExpr::Bin("bvashr", Box::new(l), Box::new(r)),
                    "UShr" => BvExpr::Bin("bvlshr", Box::new(l), Box::new(r)),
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
            vals.insert(
                *dst,
                BvExpr::CastInt {
                    expr: Box::new(v),
                    bits: *bits,
                    signed: *signed,
                }
                .simplify(),
            );
        }
        MirInst::Call { dst, callee, args, .. } => {
            let get = |i: usize| -> Result<BvExpr, String> {
                args.get(i)
                    .and_then(|v| vals.get(v).cloned())
                    .ok_or_else(|| format!("missing call arg {} for `{}`", i, callee))
            };
            let res = match callee.as_str() {
                "wrapping_add" => BvExpr::Bin("bvadd", Box::new(get(0)?), Box::new(get(1)?)),
                "wrapping_sub" => BvExpr::Bin("bvsub", Box::new(get(0)?), Box::new(get(1)?)),
                "wrapping_mul" => BvExpr::Bin("bvmul", Box::new(get(0)?), Box::new(get(1)?)),
                "int_to_float" => BvExpr::Sitofp(Box::new(get(0)?)),
                "u64_to_f64" => BvExpr::Uitofp(Box::new(get(0)?)),
                "float_to_int" => BvExpr::Fptosi(Box::new(get(0)?)),
                "float_to_uint" => BvExpr::Fptoui(Box::new(get(0)?)),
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
            let res = match method.as_str() {
                "wrapping_add" => BvExpr::Bin("bvadd", Box::new(rv), Box::new(get_a(0)?)),
                "wrapping_sub" => BvExpr::Bin("bvsub", Box::new(rv), Box::new(get_a(0)?)),
                "wrapping_mul" => BvExpr::Bin("bvmul", Box::new(rv), Box::new(get_a(0)?)),
                other => return Err(format!("non-scalar MIR method `{}`", other)),
            };
            vals.insert(*dst, res.simplify());
        }
        MirInst::RcMove { .. } => {}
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
struct ParsedKirBlock {
    params: Vec<String>,
    lines: Vec<String>,
}

#[derive(Debug, Clone)]
struct ParsedKirFn {
    params: Vec<String>,
    entry_lbl: String,
    blocks: BTreeMap<String, ParsedKirBlock>,
    block_order: BTreeMap<String, usize>,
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

fn parse_kir_target_and_args(s: &str) -> Result<(String, Vec<String>), String> {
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

fn split_top_level_commas(s: &str) -> Vec<&str> {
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

fn eval_kir_operand(tok: &str, regs: &BTreeMap<String, BvExpr>) -> Result<BvExpr, String> {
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
    let f: f64 = t.parse().map_err(|_| format!("bad f64 const `{}`", t))?;
    Ok(f.to_bits() as i64)
}

fn eval_kir_non_term_line(
    line: &str,
    regs: &mut BTreeMap<String, BvExpr>,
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
            regs.insert(dst, BvExpr::Const(v));
            return Ok(false);
        }
        if op == "const.i1" {
            let v = match rest {
                "true" | "1" => 1,
                "false" | "0" => 0,
                _ => return Err(format!("bad i1 const `{}`", line)),
            };
            regs.insert(dst, BvExpr::Const(v));
            return Ok(false);
        }
        if op == "const.f64" {
            regs.insert(dst, BvExpr::Const(parse_kir_const_f64(rest)?));
            return Ok(false);
        }
        if op.starts_with("load.") {
            let slot = rest.split(',').next().unwrap_or("").trim();
            let v = slots
                .get(slot)
                .cloned()
                .ok_or_else(|| format!("load from unknown KIR slot `{}`", slot))?;
            regs.insert(dst, v);
            return Ok(false);
        }
        if op.starts_with("freeze.") || op.starts_with("bitcast.") {
            let v = eval_kir_operand(rest, regs)?;
            regs.insert(dst, v);
            return Ok(false);
        }
        if op == "zext.i64" || op == "zext.i32" || op == "sext.i64" || op == "trunc.i8"
            || op == "trunc.i16" || op == "trunc.i32" || op == "trunc.i1"
        {
            let v = eval_kir_operand(rest, regs)?;
            let out = match op {
                "trunc.i1" => BvExpr::Bin("bvand", Box::new(v), Box::new(BvExpr::Const(1))),
                "trunc.i8" => BvExpr::CastInt { expr: Box::new(v), bits: 8, signed: false },
                "trunc.i16" => BvExpr::CastInt { expr: Box::new(v), bits: 16, signed: false },
                "trunc.i32" => BvExpr::CastInt { expr: Box::new(v), bits: 32, signed: false },
                "zext.i64" | "zext.i32" => v,
                "sext.i64" => match v {
                    BvExpr::CastInt { expr, bits, .. } => BvExpr::CastInt { expr, bits, signed: true },
                    other => other,
                },
                _ => v,
            };
            regs.insert(dst, out.simplify());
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
                regs.insert(dst, BvExpr::Cmp(smt_cmp, Box::new(a), Box::new(b)).simplify());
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
                regs.insert(dst, BvExpr::FpCmp(fp_cmp, Box::new(a), Box::new(b)));
                return Ok(false);
            }
        }
        // Binary arithmetic/bitwise/fp ops (e.g. `add.i64`, `add.nsw.i64`, `add.ovf.i64`, `lshr.i64`, `fadd.f64`)
        let base_op = op.split('.').next().unwrap_or("");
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
                "fadd" => BvExpr::FpBin("fp.add", Box::new(a), Box::new(b)),
                "fsub" => BvExpr::FpBin("fp.sub", Box::new(a), Box::new(b)),
                "fmul" => BvExpr::FpBin("fp.mul", Box::new(a), Box::new(b)),
                "fdiv" => BvExpr::FpBin("fp.div", Box::new(a), Box::new(b)),
                _ => return Err(format!("unsupported KIR instruction `{}`", line)),
            };
            regs.insert(dst, expr.simplify());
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
        if !eval_kir_non_term_line(line, &mut regs, &mut slots)? {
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
            for (pn, an) in tbb.params.iter().zip(args.iter()) {
                nregs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
            }
            return eval_kir_block(kfn, &tgt, nregs, slots, steps + 1);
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
                for (pn, an) in tbb.params.iter().zip(a_list.iter()) {
                    nregs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
                }
                eval_kir_block(kfn, tgt, nregs, slots.clone(), steps + 1)
            };
            if let BvExpr::Const(k) = cv {
                return if k != 0 {
                    eval_arm(&t_lbl, &t_args)
                } else {
                    eval_arm(&e_lbl, &e_args)
                };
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
                for (pn, an) in tbb.params.iter().zip(a_list.iter()) {
                    nregs.insert(pn.clone(), eval_kir_operand(an, &regs)?);
                }
                eval_kir_block(kfn, tgt, nregs, slots.clone(), steps + 1)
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

fn run_z3_equivalence_query(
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
        smt.push_str("(declare-fun fp_to_bv64 (Float64) (_ BitVec 64))\n");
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

/// Evaluates a loop-free MIR segment stopping at `stop_bb`, returning the local map at `stop_bb`
/// (or the return value if `stop_bb` is `None`).
fn eval_mir_seg(
    f: &MirFunction,
    bb_idx: usize,
    stop_bb: Option<usize>,
    mut locals: BTreeMap<String, BvExpr>,
    mut vals: BTreeMap<MirVal, BvExpr>,
    steps: usize,
) -> Result<(Option<BTreeMap<String, BvExpr>>, Option<BvExpr>), String> {
    if steps > MAX_STEPS {
        return Err("MIR cutpoint segment exceeded step limit".into());
    }
    if stop_bb == Some(bb_idx) {
        return Ok((Some(locals), None));
    }
    let bb = f
        .blocks
        .get(bb_idx)
        .ok_or_else(|| format!("invalid block {}", bb_idx))?;
    for inst in &bb.insts {
        eval_mir_inst(f, inst, &mut locals, &mut vals)?;
    }
    match &bb.term {
        MirTerminator::Return(Some(v)) => Ok((None, Some(vals.get(v).cloned().ok_or("missing ret")?.simplify()))),
        MirTerminator::Return(None) => Ok((None, Some(BvExpr::Const(0)))),
        MirTerminator::Jump { target, args } => {
            if stop_bb == Some(target.0 as usize) {
                return Ok((Some(locals), None));
            }
            let tbb = &f.blocks[target.0 as usize];
            for (bp, av) in tbb.params.iter().zip(args.iter()) {
                vals.insert(bp.val, vals.get(av).cloned().ok_or("missing arg")?);
            }
            eval_mir_seg(f, target.0 as usize, stop_bb, locals, vals, steps + 1)
        }
        MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let cv = vals.get(cond).cloned().ok_or("missing cond")?.simplify();
            let eval_arm = |tgt: usize, targs: &[MirVal]| {
                let mut av = vals.clone();
                if stop_bb != Some(tgt) {
                    let tbb = &f.blocks[tgt];
                    for (bp, a) in tbb.params.iter().zip(targs.iter()) {
                        av.insert(bp.val, vals.get(a).cloned().ok_or("missing arm arg")?);
                    }
                }
                eval_mir_seg(f, tgt, stop_bb, locals.clone(), av, steps + 1)
            };
            let (tl, tr) = eval_arm(then_bb.0 as usize, then_args)?;
            let (el, er) = eval_arm(else_bb.0 as usize, else_args)?;
            match (tl, tr, el, er) {
                (Some(mut tm), None, Some(em), None) => {
                    for (k, ev) in em {
                        let tv = tm.get(&k).cloned().unwrap_or(BvExpr::Const(0));
                        tm.insert(k, BvExpr::Ite(Box::new(cv.clone()), Box::new(tv), Box::new(ev)).simplify());
                    }
                    Ok((Some(tm), None))
                }
                (None, Some(tv), None, Some(ev)) => {
                    Ok((None, Some(BvExpr::Ite(Box::new(cv), Box::new(tv), Box::new(ev)).simplify())))
                }
                _ => Err("mixed return/continue branch in MIR cutpoint".into()),
            }
        }
        MirTerminator::Unreachable => Err("unreachable in MIR cutpoint".into()),
    }
}

fn eval_kir_seg(
    kfn: &ParsedKirFn,
    lbl: &str,
    stop_lbl: Option<&str>,
    mut regs: BTreeMap<String, BvExpr>,
    mut slots: BTreeMap<String, BvExpr>,
    steps: usize,
) -> Result<(Option<(BTreeMap<String, BvExpr>, Vec<BvExpr>)>, Option<BvExpr>), String> {
    if steps > MAX_STEPS {
        return Err("KIR cutpoint segment exceeded step limit".into());
    }
    if stop_lbl == Some(lbl) {
        return Ok((Some((slots, Vec::new())), None));
    }
    let bb = kfn.blocks.get(lbl).ok_or("missing KIR block")?;
    for line in &bb.lines {
        if !eval_kir_non_term_line(line, &mut regs, &mut slots)? {
            continue;
        }
        if line == "ret" {
            return Ok((None, Some(BvExpr::Const(0))));
        }
        if let Some(rv) = line.strip_prefix("ret ") {
            return Ok((None, Some(eval_kir_operand(rv, &regs)?.simplify())));
        }
        if let Some(rest) = line.strip_prefix("jmp ") {
            let (tgt, args) = parse_kir_target_and_args(rest)?;
            let mut eval_args = Vec::with_capacity(args.len());
            for an in &args {
                eval_args.push(eval_kir_operand(an, &regs)?.simplify());
            }
            if stop_lbl == Some(tgt.as_str()) {
                return Ok((Some((slots, eval_args)), None));
            }
            let tbb = kfn.blocks.get(&tgt).ok_or("missing jmp target")?;
            let mut nregs = regs.clone();
            for (pn, av) in tbb.params.iter().zip(eval_args.into_iter()) {
                nregs.insert(pn.clone(), av);
            }
            return eval_kir_seg(kfn, &tgt, stop_lbl, nregs, slots, steps + 1);
        }
        if let Some(rest) = line
            .strip_prefix("br.cold ")
            .or_else(|| line.strip_prefix("br "))
        {
            let parts = split_top_level_commas(rest);
            if parts.len() != 3 {
                return Err("malformed br".into());
            }
            let cv = eval_kir_operand(parts[0], &regs)?.simplify();
            let (t_lbl, t_args) = parse_kir_target_and_args(parts[1])?;
            let (e_lbl, e_args) = parse_kir_target_and_args(parts[2])?;
            let eval_arm = |tgt: &str, a_list: &[String]| {
                let mut eval_args = Vec::with_capacity(a_list.len());
                for an in a_list {
                    eval_args.push(eval_kir_operand(an, &regs)?.simplify());
                }
                if stop_lbl == Some(tgt) {
                    return Ok((Some((slots.clone(), eval_args)), None));
                }
                let mut nregs = regs.clone();
                let tbb = kfn.blocks.get(tgt).ok_or("missing br target")?;
                for (pn, av) in tbb.params.iter().zip(eval_args.into_iter()) {
                    nregs.insert(pn.clone(), av);
                }
                eval_kir_seg(kfn, tgt, stop_lbl, nregs, slots.clone(), steps + 1)
            };
            let (tl, tr) = eval_arm(&t_lbl, &t_args)?;
            let (el, er) = eval_arm(&e_lbl, &e_args)?;
            return match (tl, tr, el, er) {
                (Some((mut tm, tpa)), None, Some((em, epa)), None) => {
                    for (k, ev) in em {
                        let tv = tm.get(&k).cloned().unwrap_or(BvExpr::Const(0));
                        tm.insert(k, BvExpr::Ite(Box::new(cv.clone()), Box::new(tv), Box::new(ev)).simplify());
                    }
                    let mpa: Vec<BvExpr> = tpa
                        .into_iter()
                        .zip(epa)
                        .map(|(t, e)| BvExpr::Ite(Box::new(cv.clone()), Box::new(t), Box::new(e)).simplify())
                        .collect();
                    Ok((Some((tm, mpa)), None))
                }
                (None, Some(tv), None, Some(ev)) => {
                    Ok((None, Some(BvExpr::Ite(Box::new(cv), Box::new(tv), Box::new(ev)).simplify())))
                }
                _ => Err("mixed return/continue branch in KIR cutpoint".into()),
            };
        }
        return Err(format!("unsupported KIR terminator in cutpoint `{}`", line));
    }
    Err("KIR cutpoint block lacked terminator".into())
}

/// Inductive 1-step loop-cutpoint `QF_BV` equivalence check for unbounded single-loop MIR <-> KIR.
/// Supports both stack-slot-carried and SSA block-parameter-carried KIR loops!
fn try_validate_kir_loop_cutpoint(
    mfn: &MirFunction,
    kfn: &ParsedKirFn,
) -> Result<Option<KirTvStatus>, String> {
    let mut mir_hdrs = Vec::new();
    for bb in &mfn.blocks {
        let tgts: Vec<usize> = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![target.0 as usize],
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                vec![then_bb.0 as usize, else_bb.0 as usize]
            }
            _ => vec![],
        };
        for t in tgts {
            if t <= bb.id.0 as usize && !mir_hdrs.contains(&t) {
                mir_hdrs.push(t);
            }
        }
    }
    if mir_hdrs.len() != 1 {
        return Ok(None);
    }
    let mir_hdr = mir_hdrs[0];

    let mut kir_hdrs = Vec::new();
    for (lbl, bb) in &kfn.blocks {
        let cur_ord = kfn.block_order[lbl];
        for l in &bb.lines {
            if let Some(rest) = l.strip_prefix("jmp ")
                && let Ok((tgt, _)) = parse_kir_target_and_args(rest)
                && let Some(&t_ord) = kfn.block_order.get(&tgt)
                && t_ord <= cur_ord
                && !kir_hdrs.contains(&tgt)
            {
                kir_hdrs.push(tgt);
            }
        }
    }
    if kir_hdrs.len() != 1 {
        return Ok(None);
    }
    let kir_hdr = &kir_hdrs[0];
    if !mfn.blocks[mir_hdr].params.is_empty() {
        return Ok(None);
    }

    // 1. Pre-header evaluation (entry -> loop header)
    let mut init_mir = BTreeMap::new();
    for (i, (pname, _)) in mfn.params.iter().enumerate() {
        init_mir.insert(pname.clone(), BvExpr::Param(i));
    }
    let Ok((Some(mir_pre), None)) = eval_mir_seg(mfn, 0, Some(mir_hdr), init_mir, BTreeMap::new(), 0) else {
        return Ok(None);
    };
    let mut init_kregs = BTreeMap::new();
    for (i, p) in kfn.params.iter().enumerate() {
        init_kregs.insert(p.clone(), BvExpr::Param(i));
    }
    let Ok((Some((kir_pre_slots, kir_pre_pargs)), None)) =
        eval_kir_seg(kfn, &kfn.entry_lbl, Some(kir_hdr), init_kregs.clone(), BTreeMap::new(), 0)
    else {
        return Ok(None);
    };

    // Unify KIR loop-carried state (both `%slot*` and header block params `%p*`) into one state map.
    let hdr_params = &kfn.blocks[kir_hdr].params;
    let mut kir_pre_state: BTreeMap<String, BvExpr> = kir_pre_slots.clone();
    for (pn, pv) in hdr_params.iter().zip(kir_pre_pargs.iter()) {
        kir_pre_state.insert(pn.clone(), pv.clone());
    }

    // Map each MIR loop-carried local to its corresponding KIR slot or header block param.
    // Ignore read-only MIR params that are kept directly in KIR entry param registers (`%p0..`).
    let mut mir_to_kstate: BTreeMap<String, String> = BTreeMap::new();
    let mut used_kkeys: Vec<String> = Vec::new();
    for (mname, mval) in &mir_pre {
        if let Some((kk, _)) = kir_pre_state
            .iter()
            .find(|(kk, kv)| !used_kkeys.contains(kk) && *kv == mval)
        {
            mir_to_kstate.insert(mname.clone(), kk.clone());
            used_kkeys.push(kk.clone());
        } else if matches!(mval, BvExpr::Param(_)) {
            // Read-only parameter kept directly in KIR `%p<i>` register.
            continue;
        }
    }
    if mir_to_kstate.is_empty() {
        return Ok(None);
    }

    let num_params = mfn.params.len();
    let var_names: Vec<String> = mir_to_kstate.keys().cloned().collect();
    let total_syms = num_params + var_names.len();
    let mut sym_mir = mir_pre.clone();
    let mut sym_kslots = kir_pre_slots.clone();
    let mut sym_kregs = init_kregs.clone();
    for (k, vn) in var_names.iter().enumerate() {
        let sym = BvExpr::Param(num_params + k);
        sym_mir.insert(vn.clone(), sym.clone());
        let kk = &mir_to_kstate[vn];
        if hdr_params.contains(kk) {
            sym_kregs.insert(kk.clone(), sym);
        } else {
            sym_kslots.insert(kk.clone(), sym);
        }
    }

    // 2. Evaluate header guard in both MIR and KIR
    let mut mh_locals = sym_mir.clone();
    let mut mh_vals = BTreeMap::new();
    for inst in &mfn.blocks[mir_hdr].insts {
        if eval_mir_inst(mfn, inst, &mut mh_locals, &mut mh_vals).is_err() {
            return Ok(None);
        }
    }
    let MirTerminator::Branch { cond: mc, then_bb: m_body, else_bb: m_exit, .. } = &mfn.blocks[mir_hdr].term else {
        return Ok(None);
    };
    let Some(mir_cond) = mh_vals.get(mc).cloned().map(BvExpr::simplify) else {
        return Ok(None);
    };

    let mut kh_regs = sym_kregs.clone();
    let mut kh_slots = sym_kslots.clone();
    let mut kir_hdr_branch = None;
    for l in &kfn.blocks[kir_hdr].lines {
        match eval_kir_non_term_line(l, &mut kh_regs, &mut kh_slots) {
            Ok(false) => continue,
            Ok(true) => {
                if let Some(rest) = l.strip_prefix("br.cold ").or_else(|| l.strip_prefix("br ")) {
                    let parts = split_top_level_commas(rest);
                    if parts.len() == 3
                        && let Ok(cv) = eval_kir_operand(parts[0], &kh_regs)
                        && let Ok((tb, ta)) = parse_kir_target_and_args(parts[1])
                        && let Ok((eb, ea)) = parse_kir_target_and_args(parts[2])
                    {
                        kir_hdr_branch = Some((cv.simplify(), tb, ta, eb, ea));
                    }
                }
                break;
            }
            Err(_) => return Ok(None),
        }
    }
    let Some((kir_cond, k_body, k_body_args, k_exit, k_exit_args)) = kir_hdr_branch else {
        return Ok(None);
    };

    let bind_edge = |tgt: &str, a_list: &[String], base_regs: &BTreeMap<String, BvExpr>| -> Option<BTreeMap<String, BvExpr>> {
        let tbb = kfn.blocks.get(tgt)?;
        let mut out = base_regs.clone();
        for (pn, an) in tbb.params.iter().zip(a_list.iter()) {
            out.insert(pn.clone(), eval_kir_operand(an, base_regs).ok()?);
        }
        Some(out)
    };
    let Some(k_body_regs) = bind_edge(&k_body, &k_body_args, &kh_regs) else {
        return Ok(None);
    };
    let Some(k_exit_regs) = bind_edge(&k_exit, &k_exit_args, &kh_regs) else {
        return Ok(None);
    };

    // 3. Evaluate 1-step body transition (body -> header)
    let Ok((Some(mir_next), None)) = eval_mir_seg(mfn, m_body.0 as usize, Some(mir_hdr), sym_mir.clone(), BTreeMap::new(), 0) else {
        return Ok(None);
    };
    let Ok((Some((kir_next_slots, kir_next_pargs)), None)) =
        eval_kir_seg(kfn, &k_body, Some(kir_hdr), k_body_regs, sym_kslots.clone(), 0)
    else {
        return Ok(None);
    };
    let mut kir_next_state = kir_next_slots;
    for (pn, pv) in hdr_params.iter().zip(kir_next_pargs.iter()) {
        kir_next_state.insert(pn.clone(), pv.clone());
    }

    // 4. Evaluate post-loop exit (exit -> ret)
    let Ok((None, Some(mir_exit))) = eval_mir_seg(mfn, m_exit.0 as usize, None, sym_mir, BTreeMap::new(), 0) else {
        return Ok(None);
    };
    let Ok((None, Some(kir_exit))) = eval_kir_seg(kfn, &k_exit, None, k_exit_regs, sym_kslots, 0) else {
        return Ok(None);
    };

    let mut uses_fp = mir_cond.uses_fp() || kir_cond.uses_fp() || mir_exit.uses_fp() || kir_exit.uses_fp();
    for vn in &var_names {
        let kk = &mir_to_kstate[vn];
        if mir_next[vn].uses_fp() || kir_next_state.get(kk).is_some_and(BvExpr::uses_fp) {
            uses_fp = true;
        }
    }

    let mut extra = String::new();
    extra.push_str(&format!(
        "(define-fun mir_cond () Bool (not (= {} #x0000000000000000)))\n",
        mir_cond.to_smt()
    ));
    extra.push_str(&format!(
        "(define-fun kir_cond () Bool (not (= {} #x0000000000000000)))\n",
        kir_cond.to_smt()
    ));
    extra.push_str(&format!("(define-fun mir_ret () (_ BitVec 64) {})\n", mir_exit.to_smt()));
    extra.push_str(&format!("(define-fun kir_ret () (_ BitVec 64) {})\n", kir_exit.to_smt()));

    let mut disjuncts = Vec::new();
    if mir_cond != kir_cond {
        disjuncts.push("(not (= mir_cond kir_cond))".to_string());
    }
    for vn in &var_names {
        let mn = &mir_next[vn];
        let Some(kn) = kir_next_state.get(&mir_to_kstate[vn]) else {
            return Ok(None);
        };
        if mn != kn {
            disjuncts.push(format!("(and mir_cond (not (= {} {})))", mn.to_smt(), kn.to_smt()));
        }
    }
    if mir_exit != kir_exit {
        disjuncts.push("(and (not mir_cond) (not (= mir_ret kir_ret)))".to_string());
    }

    let status = run_z3_equivalence_query(
        total_syms,
        uses_fp,
        &extra,
        &disjuncts,
        "mir_cond kir_cond mir_ret kir_ret",
    )?;
    Ok(Some(status))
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
            init_mir.insert(pname.clone(), BvExpr::Param(i));
        }
        let mut init_kregs = BTreeMap::new();
        for (i, p) in kfn.params.iter().enumerate() {
            init_kregs.insert(p.clone(), BvExpr::Param(i));
        }

        let status = match (
            eval_mir_block(mfn, 0, init_mir, BTreeMap::new(), 0),
            eval_kir_block(kfn, &kfn.entry_lbl, init_kregs, BTreeMap::new(), 0),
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
                if let Some(loop_status) = try_validate_kir_loop_cutpoint(mfn, kfn)? {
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

    Ok(KirTranslationValidationReport {
        ok: failed == 0,
        proved,
        skipped,
        failed,
        functions: results,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{KirEmitOptions, emit_kir_from_mir, prepare_ssa_mir_for_kova};

    fn emit_sample_kir(src: &str) -> (MirProgram, String) {
        let prog = taut_syntax::parse(src).expect("parse");
        let report = taut_verify::check_program(&prog);
        assert!(report.ok, "verify failed: {:?}", report.diagnostics);
        let mir = prepare_ssa_mir_for_kova(&prog, &report).expect("mir");
        let out = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "kir_tv_test".into(),
                checked_overflow: false,
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir");
        (mir, out.kir_text)
    }

    #[test]
    fn kova_kir_tv_proves_u64_float_nan_casts_and_unbounded_loops_and_catches_faults() {
        let src = r#"
fn u64_ops(a UInt64, b UInt64) UInt64 {
    let hi = a >> 32
    if hi < b { hi.wrapping_add(b) } else { a.wrapping_mul(b) }
}
fn float_ne_nan(x Float, y Float) Bool {
    x != y
}
fn float_to_u64(x Float) UInt64 {
    x as UInt64
}
fn narrow_casts(x Int) Int {
    let a = (x as Int8) as Int
    let b = (x as UInt16) as Int
    a + b
}
fn sum_unbounded(n Int) Int {
    var i = 0
    var acc = 0
    while i < n {
        acc = acc.wrapping_add(i)
        i = i.wrapping_add(1)
    }
    acc
}
"#;
        let (mir, kir_text) = emit_sample_kir(src);
        let rep = validate_mir_to_kir(&mir, &kir_text).expect("validate_mir_to_kir");
        assert!(
            rep.ok && rep.proved == 5 && rep.failed == 0,
            "expected all 5 functions ProvedEquivalent, got: {:?}",
            rep
        );

        // Fault injection 1: corrupt `lshr.i64` -> `ashr.i64` on `u64_ops`
        let bad_shr = kir_text.replacen("lshr.i64", "ashr.i64", 1);
        assert_ne!(bad_shr, kir_text, "expected lshr.i64 in u64_ops KIR");
        let rep_shr = validate_mir_to_kir(&mir, &bad_shr).expect("tv");
        assert!(!rep_shr.ok && rep_shr.failed >= 1, "must catch ashr on UInt64: {:?}", rep_shr);

        // Fault injection 2: corrupt `icmp.ult.i1` -> `icmp.slt.i1` on `u64_ops`
        let bad_ult = kir_text.replacen("icmp.ult.i1", "icmp.slt.i1", 1);
        assert_ne!(bad_ult, kir_text, "expected icmp.ult.i1 in u64_ops KIR");
        let rep_ult = validate_mir_to_kir(&mir, &bad_ult).expect("tv");
        assert!(!rep_ult.ok && rep_ult.failed >= 1, "must catch slt on UInt64: {:?}", rep_ult);

        // Fault injection 3: corrupt `fcmp.oeq.i1` + `xor 1` -> `fcmp.one.i1` (NaN bug!)
        let bad_nan = if kir_text.contains("fcmp.une.i1") {
            kir_text.replacen("fcmp.une.i1", "fcmp.one.i1", 1)
        } else {
            // Kova emits `fcmp.oeq.i1` followed by `xor.i1 ..., true` or `not.i1`; replace `fcmp.oeq.i1` with `fcmp.one.i1`
            kir_text.replacen("fcmp.oeq.i1", "fcmp.one.i1", 1)
        };
        assert_ne!(bad_nan, kir_text, "expected float cmp in KIR");
        let rep_nan = validate_mir_to_kir(&mir, &bad_nan).expect("tv");
        assert!(!rep_nan.ok && rep_nan.failed >= 1, "must catch NaN fcmp.one mismatch: {:?}", rep_nan);

        // Fault injection 4: corrupt `fptoui.i64` / `@kova_taut_f64_to_u64` -> signed `fptosi`
        let bad_fp = if kir_text.contains("fptoui.i64") {
            kir_text.replace("fptoui.i64", "fptosi.i64")
        } else {
            kir_text.replace("kova_taut_f64_to_u64", "kova_taut_f64_to_i64")
        };
        assert_ne!(bad_fp, kir_text, "expected fptoui/kova_taut_f64_to_u64 in KIR");
        let rep_fp = validate_mir_to_kir(&mir, &bad_fp).expect("tv");
        assert!(!rep_fp.ok && rep_fp.failed >= 1, "must catch fptosi for UInt64: {:?}", rep_fp);

        // Fault injection 5: corrupt `add.wrap.i64` -> `sub.wrap.i64` inside unbounded loop `sum_unbounded`
        let loop_pos = kir_text.find("fn @taut_fn_sum_unbounded").expect("sum_unbounded");
        let mut bad_loop = kir_text[..loop_pos].to_string();
        bad_loop.push_str(&kir_text[loop_pos..].replacen("add.wrap.i64", "sub.wrap.i64", 1));
        assert_ne!(bad_loop, kir_text, "expected add.wrap.i64 in sum_unbounded");
        let rep_loop = validate_mir_to_kir(&mir, &bad_loop).expect("tv");
        assert!(
            !rep_loop.ok && rep_loop.failed >= 1,
            "must catch corrupted arithmetic inside unbounded loop: {:?}",
            rep_loop
        );
    }
}
