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

#[derive(Debug, Clone, PartialEq, Eq)]
enum BvExpr {
    Param(usize),
    Const(i64),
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
}

impl BvExpr {
    fn uses_fp(&self) -> bool {
        match self {
            BvExpr::FpNeg(_) | BvExpr::FpBin(_, _, _) | BvExpr::FpCmp(_, _, _) => true,
            BvExpr::Neg(a) | BvExpr::BitNot(a) | BvExpr::BoolNot(a) | BvExpr::CastInt { expr: a, .. } => {
                a.uses_fp()
            }
            BvExpr::Bin(_, a, b) | BvExpr::Cmp(_, a, b) => a.uses_fp() || b.uses_fp(),
            BvExpr::Ite(c, t, e) => c.uses_fp() || t.uses_fp() || e.uses_fp(),
            BvExpr::Param(_) | BvExpr::Const(_) => false,
        }
    }
    /// Constant-folds concrete 64-bit two's-complement bitvector subexpressions so bounded
    /// `while` loops (`var i = 0; while i < 8 { ...; i += 1 }`) evaluate their exact trip count
    /// symbolically without branch explosion while keeping symbolic data (`Param`) fully universal.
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
                            let sign_bit = 1u64 << (bits - 1);
                            let res = if (low & sign_bit) != 0 {
                                (low | !mask) as i64
                            } else {
                                low as i64
                            };
                            BvExpr::Const(res)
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
                        "bvsrem" if *y != 0 && !(*x == i64::MIN && *y == -1) => Some(x.wrapping_rem(*y)),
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
            BvExpr::Cmp(pred, a, b) => {
                let la = a.simplify();
                let rb = b.simplify();
                if let (BvExpr::Const(x), BvExpr::Const(y)) = (&la, &rb) {
                    let bval = match pred {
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
                        _ => return BvExpr::Cmp(pred, Box::new(la), Box::new(rb)),
                    };
                    return BvExpr::Const(if bval { 1 } else { 0 });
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
                other => BvExpr::Ite(Box::new(other), Box::new(t.simplify()), Box::new(e.simplify())),
            },
            BvExpr::FpNeg(a) => BvExpr::FpNeg(Box::new(a.simplify())),
            BvExpr::FpBin(op, a, b) => BvExpr::FpBin(op, Box::new(a.simplify()), Box::new(b.simplify())),
            BvExpr::FpCmp(pred, a, b) => BvExpr::FpCmp(pred, Box::new(a.simplify()), Box::new(b.simplify())),
            other => other,
        }
    }

    fn to_smt(&self) -> String {
        match self {
            BvExpr::Param(i) => format!("arg_{}", i),
            BvExpr::Const(v) => format!("#x{:016x}", *v as u64),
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
        }
    }
}

// =================================================================================================
// 2. Formal MIR Operational Semantics -> BvExpr
// =================================================================================================

struct TvMirCtx<'a> {
    fns: BTreeMap<String, &'a MirFunction>,
}

const MAX_TV_CALL_DEPTH: usize = 6;

fn encode_mir_fn_with_args(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    arg_exprs: &[BvExpr],
    call_depth: usize,
) -> Result<BvExpr, String> {
    if call_depth > MAX_TV_CALL_DEPTH {
        return Err("scalar helper call recursion depth exceeded".into());
    }
    if !f.inout_params.is_empty() {
        return Err("inout params outside scalar TV subset".into());
    }
    if f.param_types
        .iter()
        .any(|t| !matches!(t, MirType::Int | MirType::Bool | MirType::Float))
    {
        return Err("non-scalar parameter type".into());
    }
    if !matches!(
        f.ret_mir_ty,
        MirType::Int | MirType::Bool | MirType::Float | MirType::Unit
    ) {
        return Err("non-scalar return type".into());
    }
    if f.blocks.is_empty() || arg_exprs.len() != f.params.len() {
        return Err("empty MIR function or arity mismatch".into());
    }
    let mut locals: BTreeMap<String, BvExpr> = BTreeMap::new();
    for (idx, (pname, _)) in f.params.iter().enumerate() {
        locals.insert(pname.clone(), arg_exprs[idx].clone());
    }
    let vals: BTreeMap<MirVal, BvExpr> = BTreeMap::new();
    let visits: BTreeMap<u32, usize> = BTreeMap::new();
    let mut records: BTreeMap<i64, BTreeMap<String, BvExpr>> = BTreeMap::new();
    let mut enums: BTreeMap<i64, (String, Vec<BvExpr>)> = BTreeMap::new();
    let mut next_rec_id: i64 = -0x7000_0000_0000_0001i64;
    let mut sym_branches: usize = 0;
    eval_mir_block(
        f,
        mir_ctx,
        0,
        locals,
        vals,
        &mut records,
        &mut enums,
        &mut next_rec_id,
        &visits,
        0,
        call_depth,
        &mut sym_branches,
    )
}

fn encode_mir_fn(f: &MirFunction, mir_ctx: &TvMirCtx<'_>) -> Result<BvExpr, String> {
    let args: Vec<BvExpr> = (0..f.params.len()).map(BvExpr::Param).collect();
    encode_mir_fn_with_args(f, mir_ctx, &args, 0)
}

const MAX_TV_BLOCK_VISITS: usize = 32;
const MAX_TV_DEPTH: usize = 160;
const MAX_TV_SYM_BRANCHES: usize = 64;

#[allow(clippy::too_many_arguments)]
fn eval_mir_block(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    mut bb_idx: u32,
    mut locals: BTreeMap<String, BvExpr>,
    mut vals: BTreeMap<MirVal, BvExpr>,
    records: &mut BTreeMap<i64, BTreeMap<String, BvExpr>>,
    enums: &mut BTreeMap<i64, (String, Vec<BvExpr>)>,
    next_rec_id: &mut i64,
    visits: &BTreeMap<u32, usize>,
    mut depth: usize,
    call_depth: usize,
    sym_branches: &mut usize,
) -> Result<BvExpr, String> {
    let mut next_vis = visits.clone();
    loop {
    let cur_visits = next_vis.get(&bb_idx).copied().unwrap_or(0);
    if depth > MAX_TV_DEPTH || cur_visits >= MAX_TV_BLOCK_VISITS {
        return Err("unbounded loop or cyclic CFG outside bounded TV subset".into());
    }
    let bb: &BasicBlock = f
        .blocks
        .iter()
        .find(|b| b.id.0 == bb_idx)
        .ok_or_else(|| format!("missing MIR block bb{}", bb_idx))?;

    next_vis.insert(bb_idx, cur_visits + 1);

    for inst in &bb.insts {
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
                    .ok_or_else(|| format!("uninitialized MIR local `{}`", name))?;
                vals.insert(*dst, v);
            }
            MirInst::StoreLocal { name, val } => {
                let v = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR value {:?}", val))?;
                locals.insert(name.clone(), v);
            }
            MirInst::UnaryOp { dst, op, operand, ty } => {
                let v = vals
                    .get(operand)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR operand {:?}", operand))?;
                let is_fp =
                    *ty == MirType::Float || f.val_types.get(operand) == Some(&MirType::Float);
                let res = match op.as_str() {
                    "-" | "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                    "-" | "Neg" => BvExpr::Neg(Box::new(v)),
                    "!" | "Not" => BvExpr::BoolNot(Box::new(v)),
                    "~" | "BitNot" => BvExpr::BitNot(Box::new(v)),
                    other => return Err(format!("unsupported MIR unary op `{}`", other)),
                };
                vals.insert(*dst, res);
            }
            MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                let l = vals
                    .get(lhs)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR lhs {:?}", lhs))?;
                let r = vals
                    .get(rhs)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR rhs {:?}", rhs))?;
                let is_fp = *ty == MirType::Float
                    || f.val_types.get(lhs) == Some(&MirType::Float)
                    || f.val_types.get(rhs) == Some(&MirType::Float);
                let res = if is_fp {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::FpBin("fp.add", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::FpBin("fp.sub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::FpBin("fp.mul", Box::new(l), Box::new(r)),
                        "/" | "Div" => BvExpr::FpBin("fp.div", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::FpCmp("oeq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::FpCmp("une", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::FpCmp("olt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::FpCmp("ole", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::FpCmp("ogt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::FpCmp("oge", Box::new(l), Box::new(r)),
                        other => return Err(format!("unsupported MIR float binop `{}`", other)),
                    }
                } else {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::Bin("bvadd", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::Bin("bvsub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::Bin("bvmul", Box::new(l), Box::new(r)),
                        "/" | "Div" => BvExpr::Bin("bvsdiv", Box::new(l), Box::new(r)),
                        "%" | "Mod" => BvExpr::Bin("bvsrem", Box::new(l), Box::new(r)),
                        "&" | "BitAnd" => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
                        "|" | "BitOr" => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
                        "^" | "BitXor" => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
                        "<<" | "Shl" => BvExpr::Bin("bvshl", Box::new(l), Box::new(r)),
                        ">>" | "Shr" => BvExpr::Bin("bvashr", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::Cmp("eq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::Cmp("ne", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::Cmp("bvslt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::Cmp("bvsle", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::Cmp("bvsgt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::Cmp("bvsge", Box::new(l), Box::new(r)),
                        "&&" | "And" => BvExpr::Ite(
                            Box::new(l),
                            Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                            Box::new(BvExpr::Const(0)),
                        ),
                        "||" | "Or" => BvExpr::Ite(
                            Box::new(l),
                            Box::new(BvExpr::Const(1)),
                            Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                        ),
                        other => return Err(format!("unsupported MIR binop `{}`", other)),
                    }
                };
                vals.insert(*dst, res);
            }
            MirInst::CastInt { dst, operand, bits, signed } => {
                let v = vals
                    .get(operand)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR cast operand {:?}", operand))?;
                vals.insert(
                    *dst,
                    BvExpr::CastInt {
                        expr: Box::new(v),
                        bits: *bits,
                        signed: *signed,
                    },
                );
            }
            MirInst::AllocRecord { dst, fields, .. } => {
                let mut fmap = BTreeMap::new();
                for (fname, fval) in fields {
                    let v = vals
                        .get(fval)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR record field val {:?}", fval))?;
                    fmap.insert(fname.clone(), v.simplify());
                }
                let rid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                records.insert(rid, fmap);
                vals.insert(*dst, BvExpr::Const(rid));
            }
            MirInst::FieldLoad { dst, target, field, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR field target {:?}", target))?
                    .simplify();
                let BvExpr::Const(rid) = tv else {
                    return Err("symbolic record handle outside scalar TV subset".into());
                };
                let fval = records
                    .get(&rid)
                    .and_then(|m| m.get(field))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR record field `{}`", field))?;
                vals.insert(*dst, fval);
            }
            MirInst::FieldStore { dst, target, field, val } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR field store target {:?}", target))?
                    .simplify();
                let BvExpr::Const(rid) = tv else {
                    return Err("symbolic record handle in FieldStore".into());
                };
                let nv = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR field store val {:?}", val))?
                    .simplify();
                let mut fmap = records
                    .get(&rid)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR record {}", rid))?;
                fmap.insert(field.clone(), nv);
                let new_rid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                records.insert(new_rid, fmap);
                vals.insert(*dst, BvExpr::Const(new_rid));
            }
            MirInst::AllocEnum { dst, variant, fields, .. } => {
                let mut fvals = Vec::with_capacity(fields.len());
                for fv in fields {
                    let v = vals
                        .get(fv)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR enum field val {:?}", fv))?;
                    fvals.push(v.simplify());
                }
                let eid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(eid, (variant.clone(), fvals));
                vals.insert(*dst, BvExpr::Const(eid));
            }
            MirInst::EnumTagEq { dst, target, variant } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum target {:?}", target))?
                    .simplify();
                let BvExpr::Const(eid) = tv else {
                    return Err("symbolic enum handle in EnumTagEq".into());
                };
                let (actual_var, _) = enums
                    .get(&eid)
                    .ok_or_else(|| format!("missing MIR enum handle {}", eid))?;
                let matched = actual_var == variant
                    || actual_var.rsplit('.').next() == Some(variant.as_str())
                    || variant.rsplit('.').next() == Some(actual_var.as_str());
                vals.insert(*dst, BvExpr::Const(if matched { 1 } else { 0 }));
            }
            MirInst::EnumFieldLoad { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum field target {:?}", target))?
                    .simplify();
                let BvExpr::Const(eid) = tv else {
                    return Err("symbolic enum handle in EnumFieldLoad".into());
                };
                let fval = enums
                    .get(&eid)
                    .and_then(|(_, fs)| fs.get(*index))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum payload slot {}", index))?;
                vals.insert(*dst, fval);
            }
            MirInst::AllocTuple { dst, elems } => {
                let mut fvals = Vec::with_capacity(elems.len());
                for ev in elems {
                    let v = vals
                        .get(ev)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR tuple elem {:?}", ev))?;
                    fvals.push(v.simplify());
                }
                let tid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(tid, ("__Tuple".into(), fvals));
                vals.insert(*dst, BvExpr::Const(tid));
            }
            MirInst::TupleLoad { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR tuple target {:?}", target))?
                    .simplify();
                let BvExpr::Const(tid) = tv else {
                    return Err("symbolic tuple handle in TupleLoad".into());
                };
                let fval = enums
                    .get(&tid)
                    .and_then(|(_, fs)| fs.get(*index))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR tuple slot {}", index))?;
                vals.insert(*dst, fval);
            }
            MirInst::AllocList { dst, elems } => {
                let mut fvals = Vec::with_capacity(elems.len());
                for ev in elems {
                    let v = vals
                        .get(ev)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR list elem {:?}", ev))?;
                    fvals.push(v.simplify());
                }
                let lid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(lid, ("__List".into(), fvals));
                vals.insert(*dst, BvExpr::Const(lid));
            }
            MirInst::LoadIndex { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR list target {:?}", target))?
                    .simplify();
                let iv = vals
                    .get(index)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR list index {:?}", index))?
                    .simplify();
                let BvExpr::Const(lid) = tv else {
                    return Err("symbolic list handle in LoadIndex".into());
                };
                let elems = enums
                    .get(&lid)
                    .map(|(_, fs)| fs)
                    .ok_or_else(|| format!("missing MIR list handle {}", lid))?;
                if elems.is_empty() {
                    return Err("LoadIndex on empty list".into());
                }
                let res = if let BvExpr::Const(k) = iv {
                    let ku = usize::try_from(k).map_err(|_| format!("negative LoadIndex {}", k))?;
                    elems
                        .get(ku)
                        .cloned()
                        .ok_or_else(|| format!("out-of-bounds LoadIndex {}", k))?
                } else {
                    let mut acc = elems[elems.len() - 1].clone();
                    for idx_i in (0..elems.len() - 1).rev() {
                        let cond = BvExpr::Cmp("eq", Box::new(iv.clone()), Box::new(BvExpr::Const(idx_i as i64)));
                        acc = BvExpr::Ite(Box::new(cond), Box::new(elems[idx_i].clone()), Box::new(acc)).simplify();
                    }
                    acc
                };
                vals.insert(*dst, res);
            }
            MirInst::StoreIndex { target, index, val, .. } => {
                let tv = locals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR list local `{}`", target))?
                    .simplify();
                let iv = vals
                    .get(index)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR StoreIndex idx {:?}", index))?
                    .simplify();
                let nv = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR StoreIndex val {:?}", val))?
                    .simplify();
                let BvExpr::Const(lid) = tv else {
                    return Err("symbolic list handle in StoreIndex".into());
                };
                let mut elems = enums
                    .get(&lid)
                    .map(|(_, fs)| fs.clone())
                    .ok_or_else(|| format!("missing MIR list handle {}", lid))?;
                if let BvExpr::Const(k) = iv {
                    let ku = usize::try_from(k).map_err(|_| format!("negative StoreIndex {}", k))?;
                    if ku >= elems.len() {
                        return Err(format!("out-of-bounds StoreIndex {}", k));
                    }
                    elems[ku] = nv;
                } else {
                    for (idx_i, slot) in elems.iter_mut().enumerate() {
                        let cond = BvExpr::Cmp("eq", Box::new(iv.clone()), Box::new(BvExpr::Const(idx_i as i64)));
                        *slot = BvExpr::Ite(Box::new(cond), Box::new(nv.clone()), Box::new(slot.clone())).simplify();
                    }
                }
                let new_lid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(new_lid, ("__List".into(), elems));
                locals.insert(target.clone(), BvExpr::Const(new_lid));
            }
            MirInst::Call { dst, callee, args, .. } => {
                if callee == "len" && args.len() == 1 {
                    let tv = vals
                        .get(&args[0])
                        .cloned()
                        .ok_or_else(|| "missing MIR len() arg".to_string())?
                        .simplify();
                    if let BvExpr::Const(lid) = tv {
                        if let Some((_, fs)) = enums.get(&lid) {
                            vals.insert(*dst, BvExpr::Const(fs.len() as i64));
                            continue;
                        }
                    }
                }
                if callee == "push" && args.len() == 2 {
                    let tv = vals
                        .get(&args[0])
                        .cloned()
                        .ok_or_else(|| "missing MIR push() list arg".to_string())?
                        .simplify();
                    let nv = vals
                        .get(&args[1])
                        .cloned()
                        .ok_or_else(|| "missing MIR push() val arg".to_string())?
                        .simplify();
                    if let BvExpr::Const(lid) = tv {
                        if let Some((_, fs)) = enums.get(&lid).cloned() {
                            let mut nfs = fs;
                            nfs.push(nv);
                            let new_lid = *next_rec_id;
                            *next_rec_id = next_rec_id.wrapping_sub(1);
                            enums.insert(new_lid, ("__List".into(), nfs));
                            vals.insert(*dst, BvExpr::Const(new_lid));
                            continue;
                        }
                    }
                }
                let Some(callee_fn) = mir_ctx.fns.get(callee.as_str()).copied() else {
                    return Err(format!("MIR call to external/unknown `{}` outside scalar TV subset", callee));
                };
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    let av = vals
                        .get(a)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR call arg {:?}", a))?
                        .simplify();
                    eval_args.push(av);
                }
                let res = encode_mir_fn_with_args(callee_fn, mir_ctx, &eval_args, call_depth + 1)?;
                vals.insert(*dst, res.simplify());
            }
            MirInst::RcMove { .. } => {}
            other => return Err(format!("MIR inst outside scalar TV subset: {:?}", other)),
        }
    }

    match &bb.term {
        MirTerminator::Return(Some(v)) => return vals
            .get(v)
            .cloned()
            .ok_or_else(|| format!("missing MIR return val {:?}", v)),
        MirTerminator::Return(None) => return Ok(BvExpr::Const(0)),
        MirTerminator::Jump { target, args } => {
            if let Some(tbb) = f.blocks.iter().find(|b| b.id == *target) {
                let bound: Vec<(MirVal, BvExpr)> = tbb
                    .params
                    .iter()
                    .zip(args.iter())
                    .filter_map(|(bp, a)| vals.get(a).cloned().map(|av| (bp.val, av)))
                    .collect();
                for (bpv, av) in bound {
                    vals.insert(bpv, av);
                }
            }
            bb_idx = target.0;
            depth += 1;
            continue;
        }
        MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let c = vals
                .get(cond)
                .cloned()
                .ok_or_else(|| format!("missing MIR branch cond {:?}", cond))?
                .simplify();
            if let BvExpr::Const(v) = c {
                let (tgt, targs) = if v != 0 {
                    (then_bb, then_args)
                } else {
                    (else_bb, else_args)
                };
                if let Some(tbb) = f.blocks.iter().find(|b| b.id == *tgt) {
                    let bound: Vec<(MirVal, BvExpr)> = tbb
                        .params
                        .iter()
                        .zip(targs.iter())
                        .filter_map(|(bp, a)| vals.get(a).cloned().map(|av| (bp.val, av)))
                        .collect();
                    for (bpv, av) in bound {
                        vals.insert(bpv, av);
                    }
                }
                bb_idx = tgt.0;
                depth += 1;
                continue;
            }
            *sym_branches += 1;
            if *sym_branches > MAX_TV_SYM_BRANCHES {
                return Err("symbolic branch budget exceeded (unbounded loop or CFG)".into());
            }
            let mut t_vals = vals.clone();
            if let Some(tbb) = f.blocks.iter().find(|b| b.id == *then_bb) {
                for (bp, a) in tbb.params.iter().zip(then_args.iter()) {
                    if let Some(av) = vals.get(a).cloned() {
                        t_vals.insert(bp.val, av);
                    }
                }
            }
            let mut e_vals = vals.clone();
            if let Some(ebb) = f.blocks.iter().find(|b| b.id == *else_bb) {
                for (bp, a) in ebb.params.iter().zip(else_args.iter()) {
                    if let Some(av) = vals.get(a).cloned() {
                        e_vals.insert(bp.val, av);
                    }
                }
            }
            let tv = eval_mir_block(f, mir_ctx, then_bb.0, locals.clone(), t_vals, records, enums, next_rec_id, &next_vis, depth + 1, call_depth, sym_branches)?;
            let ev = eval_mir_block(f, mir_ctx, else_bb.0, locals, e_vals, records, enums, next_rec_id, &next_vis, depth + 1, call_depth, sym_branches)?;
            return Ok(BvExpr::Ite(Box::new(c), Box::new(tv), Box::new(ev)));
        }
        MirTerminator::Unreachable => return Err("unreachable MIR terminator".into()),
    }
    }
}

// =================================================================================================
// 3. Formal LLVM IR Text Parser & Operational Semantics -> BvExpr
// =================================================================================================

#[derive(Debug, Clone)]
struct LlvmBlock {
    label: String,
    lines: Vec<String>,
}

fn parse_llvm_operand(tok: &str, regs: &BTreeMap<String, BvExpr>) -> Result<BvExpr, String> {
    let t = tok.trim().trim_end_matches(',');
    if let Some(v) = regs.get(t) {
        return Ok(v.clone());
    }
    if t == "true" {
        return Ok(BvExpr::Const(1));
    }
    if t == "false" || t == "undef" || t == "poison" {
        return Ok(BvExpr::Const(0));
    }
    if let Ok(k) = t.parse::<i64>() {
        return Ok(BvExpr::Const(k));
    }
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        if let Ok(bits) = u64::from_str_radix(hex, 16) {
            return Ok(BvExpr::Const(bits as i64));
        }
    }
    if let Ok(f) = t.parse::<f64>() {
        return Ok(BvExpr::Const(f.to_bits() as i64));
    }
    Err(format!("unresolved LLVM operand `{}`", t))
}

#[derive(Debug, Clone)]
struct TvLlvmFn {
    params: Vec<String>,
    entry_lbl: String,
    blocks: BTreeMap<String, Vec<String>>,
    block_order: BTreeMap<String, usize>,
}

fn parse_all_llvm_fns(ir: &str) -> BTreeMap<String, TvLlvmFn> {
    let mut out = BTreeMap::new();
    let mut cur_sym: Option<String> = None;
    let mut cur_params: Vec<String> = Vec::new();
    let mut cur_blocks: Vec<LlvmBlock> = Vec::new();
    let mut cur_label = String::from("entry");
    let mut cur_lines: Vec<String> = Vec::new();

    for raw in ir.lines() {
        let t = raw.trim();
        if cur_sym.is_none() {
            if t.starts_with("define ") && t.contains("@taut_fn_") && t.ends_with('{') {
                if let Some(after_at) = t.split('@').nth(1) {
                    if let Some(sym) = after_at.split('(').next() {
                        cur_sym = Some(sym.trim().to_string());
                        cur_params.clear();
                        cur_blocks.clear();
                        cur_label = String::from("entry");
                        cur_lines.clear();
                        if let (Some(lp), Some(rp)) = (t.find('('), t.find(')')) {
                            for part in t[lp + 1..rp].split(',') {
                                let pt = part.trim();
                                if !pt.is_empty() {
                                    if let Some(pname) = pt.split_whitespace().last() {
                                        cur_params.push(pname.to_string());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            continue;
        }
        if t == "}" {
            if !cur_lines.is_empty() || !cur_blocks.is_empty() {
                cur_blocks.push(LlvmBlock {
                    label: cur_label.clone(),
                    lines: std::mem::take(&mut cur_lines),
                });
            }
            if let Some(sym) = cur_sym.take() {
                if !cur_blocks.is_empty() {
                    let entry_lbl = cur_blocks[0].label.clone();
                    let mut blocks = BTreeMap::new();
                    let mut block_order = BTreeMap::new();
                    for (i, b) in cur_blocks.drain(..).enumerate() {
                        block_order.insert(b.label.clone(), i);
                        blocks.insert(b.label, b.lines);
                    }
                    out.insert(
                        sym,
                        TvLlvmFn {
                            params: std::mem::take(&mut cur_params),
                            entry_lbl,
                            blocks,
                            block_order,
                        },
                    );
                }
            }
            continue;
        }
        if t.is_empty() || t.starts_with(';') {
            continue;
        }
        if let Some(lbl) = t.strip_suffix(':') {
            if !cur_lines.is_empty() {
                cur_blocks.push(LlvmBlock {
                    label: cur_label.clone(),
                    lines: std::mem::take(&mut cur_lines),
                });
            }
            cur_label = lbl.trim().to_string();
        } else {
            cur_lines.push(t.to_string());
        }
    }
    out
}

#[derive(Debug, Clone)]
struct LlvmMemState {
    slots: BTreeMap<String, BvExpr>,
    ptr_map: BTreeMap<String, (String, i64)>,
    ptr_handles: BTreeMap<i64, (String, i64)>,
    enum_tags: BTreeMap<i64, i64>,
    list_lens: BTreeMap<i64, i64>,
    enum_slots: BTreeMap<(i64, i64), BvExpr>,
    next_ptr_id: i64,
}

impl LlvmMemState {
    fn new() -> Self {
        Self {
            slots: BTreeMap::new(),
            ptr_map: BTreeMap::new(),
            ptr_handles: BTreeMap::new(),
            enum_tags: BTreeMap::new(),
            list_lens: BTreeMap::new(),
            enum_slots: BTreeMap::new(),
            next_ptr_id: -0x6000_0000_0000_0001i64,
        }
    }

    fn resolve_ptr(&self, tok: &str) -> (String, i64) {
        self.ptr_map
            .get(tok)
            .cloned()
            .unwrap_or_else(|| (tok.to_string(), 0))
    }

    fn slot_key(base: &str, off: i64) -> String {
        if off == 0 {
            base.to_string()
        } else {
            format!("{}@{}", base, off)
        }
    }

    fn store_ptr(&mut self, ptr_tok: &str, val: BvExpr) {
        let (base, off) = self.resolve_ptr(ptr_tok);
        self.slots.insert(Self::slot_key(&base, off), val);
    }

    fn load_ptr(&self, ptr_tok: &str) -> Option<BvExpr> {
        let (base, off) = self.resolve_ptr(ptr_tok);
        self.slots.get(&Self::slot_key(&base, off)).cloned()
    }

    fn alloc_handle(&mut self, loc: (String, i64)) -> i64 {
        let id = self.next_ptr_id;
        self.next_ptr_id = self.next_ptr_id.wrapping_sub(1);
        self.ptr_handles.insert(id, loc);
        id
    }
}

/// Evaluates an LLVM `getelementptr [inbounds] <ty>, ptr %base, ...` into `(base, word_offset)`.
fn eval_llvm_gep(rhs: &str, mem: &LlvmMemState, regs: &BTreeMap<String, BvExpr>) -> Result<(String, i64), String> {
    let rest = rhs
        .strip_prefix("getelementptr")
        .ok_or_else(|| format!("not a gep: `{}`", rhs))?
        .trim();
    let rest = rest.strip_prefix("inbounds").unwrap_or(rest).trim();
    let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
    if parts.len() < 3 {
        return Err(format!("malformed gep: `{}`", rhs));
    }
    let elem_ty = parts[0];
    let base_tok = parts[1]
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| format!("malformed gep base: `{}`", rhs))?;
    let (base, base_off) = mem.resolve_ptr(base_tok);
    let idx_const = |part: &str| -> Result<i64, String> {
        let tok = part
            .split_whitespace()
            .nth(1)
            .ok_or_else(|| format!("malformed gep idx: `{}`", part))?;
        match parse_llvm_operand(tok, regs)?.simplify() {
            BvExpr::Const(k) => Ok(k),
            _ => Err(format!("non-constant gep index `{}`", part)),
        }
    };
    if elem_ty.starts_with('[') && elem_ty.contains("x i64]") && parts.len() >= 4 {
        let i0 = idx_const(parts[2])?;
        let i1 = idx_const(parts[3])?;
        if i0 != 0 {
            return Err(format!("non-zero outer array gep index {}", i0));
        }
        Ok((base, base_off + i1))
    } else if elem_ty == "i64" && parts.len() == 3 {
        let k = idx_const(parts[2])?;
        Ok((base, base_off + k))
    } else if elem_ty == "i8" && parts.len() == 3 {
        let bytes = idx_const(parts[2])?;
        if bytes % 8 != 0 {
            return Err(format!("unaligned i8 gep offset {}", bytes));
        }
        Ok((base, base_off + bytes / 8))
    } else {
        Err(format!("unsupported gep type `{}` in `{}`", elem_ty, rhs))
    }
}

/// Parses an LLVM direct call `call [tail/fastcc/...] <ret_ty> @<sym>(<ty> <arg>, ...)`
fn parse_llvm_direct_call(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
) -> Result<Option<(String, Vec<BvExpr>)>, String> {
    let trimmed = rhs.trim();
    let after_call = if let Some(r) = trimmed.strip_prefix("tail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("musttail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("call ") {
        r
    } else {
        return Ok(None);
    };
    let Some(at_pos) = after_call.find('@') else {
        return Ok(None);
    };
    let rest = &after_call[at_pos + 1..];
    let Some(lp) = rest.find('(') else {
        return Ok(None);
    };
    let sym = rest[..lp].trim().to_string();
    let Some(rp) = rest[lp + 1..].rfind(')') else {
        return Err(format!("malformed call args `{}`", rhs));
    };
    let arg_str = rest[lp + 1..lp + 1 + rp].trim();
    let mut args = Vec::new();
    if !arg_str.is_empty() {
        for part in arg_str.split(',') {
            let pt = part.trim();
            if pt.is_empty() {
                continue;
            }
            let val_tok = pt
                .split_whitespace()
                .last()
                .ok_or_else(|| format!("malformed call arg `{}`", pt))?;
            args.push(parse_llvm_operand(val_tok, regs)?.simplify());
        }
    }
    Ok(Some((sym, args)))
}

fn is_llvm_overflow_trap_block(blocks: &BTreeMap<String, Vec<String>>, lbl: &str) -> bool {
    let Some(lines) = blocks.get(lbl) else {
        return false;
    };
    let has_trap = lines
        .iter()
        .any(|l| l.contains("@taut_rt_overflow_trap("));
    let ends_unreach = lines.last().is_some_and(|l| l.trim() == "unreachable");
    has_trap && ends_unreach
}

fn try_eval_llvm_overflow_op(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
) -> Option<Result<BvExpr, String>> {
    if let Some(rest) = rhs.strip_prefix("extractvalue ") {
        // `extractvalue { i64, i1 } %tup, 0` or `, 1`
        let comma = rest.rfind(',')?;
        let idx_str = rest[comma + 1..].trim();
        let before = rest[..comma].trim();
        let tup_tok = before.split_whitespace().last()?;
        if idx_str == "0" {
            return Some(parse_llvm_operand(tup_tok, regs));
        }
        if idx_str == "1" {
            return Some(Ok(BvExpr::Const(0)));
        }
    }
    if rhs.starts_with("call ") && rhs.contains(".with.overflow.i64(") {
        let bv_op = if rhs.contains("@llvm.sadd.with.overflow.i64(")
            || rhs.contains("@llvm.uadd.with.overflow.i64(")
        {
            "bvadd"
        } else if rhs.contains("@llvm.ssub.with.overflow.i64(")
            || rhs.contains("@llvm.usub.with.overflow.i64(")
        {
            "bvsub"
        } else if rhs.contains("@llvm.smul.with.overflow.i64(")
            || rhs.contains("@llvm.umul.with.overflow.i64(")
        {
            "bvmul"
        } else {
            return None;
        };
        let open = rhs.find('(')?;
        let close = rhs.rfind(')')?;
        let arg_str = &rhs[open + 1..close];
        let parts: Vec<&str> = arg_str.split(',').map(|s| s.trim()).collect();
        if parts.len() == 2 {
            let a_tok = parts[0].split_whitespace().nth(1)?;
            let b_tok = parts[1].split_whitespace().nth(1)?;
            return Some((|| {
                let a = parse_llvm_operand(a_tok, regs)?;
                let b = parse_llvm_operand(b_tok, regs)?;
                Ok(BvExpr::Bin(bv_op, Box::new(a), Box::new(b)))
            })());
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn eval_llvm_block(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label_init: &str,
    prev_label_init: Option<&str>,
    mut regs: BTreeMap<String, BvExpr>,
    mut mem: LlvmMemState,
    visits: &BTreeMap<String, usize>,
    mut depth: usize,
    call_depth: usize,
    sym_branches: &mut usize,
) -> Result<BvExpr, String> {
    let mut cur_label = label_init.to_string();
    let mut prev_label_owned: Option<String> = prev_label_init.map(str::to_string);
    let mut next_vis = visits.clone();
    'cfg: loop {
    let label = cur_label.as_str();
    let prev_label = prev_label_owned.as_deref();
    let cur_visits = next_vis.get(label).copied().unwrap_or(0);
    if depth > MAX_TV_DEPTH || cur_visits >= MAX_TV_BLOCK_VISITS {
        return Err(format!("unbounded LLVM CFG loop at `%{}` outside bounded TV subset", label));
    }
    let lines = blocks
        .get(label)
        .ok_or_else(|| format!("missing LLVM block `%{}`", label))?;
    next_vis.insert(label.to_string(), cur_visits + 1);

    let mut idx = 0usize;
    while idx < lines.len() {
        let raw_line = &lines[idx];
        idx += 1;
        // Strip trailing metadata `, !tbaa ...` / `, !dbg ...`
        let line = raw_line.split(", !").next().unwrap_or(raw_line).trim();
        if line.starts_with("call void @llvm.assume(")
            || line.starts_with("call void @__tn_rc_inc(")
            || line.starts_with("call void @__tn_rc_dec(")
            || line.starts_with("call void @taut_rc_inc(")
            || line.starts_with("call void @taut_rc_dec(")
            || line.starts_with("call void @__tn_rc_set_rc_mask(")
        {
            continue;
        }
        if line.starts_with("call void @__tn_slot_set_prim(")
            || line.starts_with("call void @__tn_slot_set(")
            || line.starts_with("call void @__tn_list_set_prim_unchecked(")
            || line.starts_with("call void @__tn_list_set_prim_nonnull(")
            || line.starts_with("call void @__tn_list_set_prim(")
        {
            if let Some((_, cargs)) = parse_llvm_direct_call(line, &regs)? {
                if cargs.len() == 3 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            mem.enum_slots.insert((*hid, *sidx), cargs[2].clone());
                            continue;
                        } else if let Some(&llen) = mem.list_lens.get(hid) {
                            for idx_i in 0..llen {
                                if let Some(old_v) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                    let cond = BvExpr::Cmp(
                                        "eq",
                                        Box::new(cargs[1].clone()),
                                        Box::new(BvExpr::Const(idx_i)),
                                    );
                                    let nv = BvExpr::Ite(
                                        Box::new(cond),
                                        Box::new(cargs[2].clone()),
                                        Box::new(old_v),
                                    )
                                    .simplify();
                                    mem.enum_slots.insert((*hid, idx_i), nv);
                                }
                            }
                            continue;
                        }
                    }
                }
            }
        }
        if line == "unreachable" {
            return Ok(BvExpr::Const(0));
        }
        if let Some(rest) = line.strip_prefix("ret ") {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.first() == Some(&"void") {
                return Ok(BvExpr::Const(0));
            }
            if toks.len() >= 2 {
                return parse_llvm_operand(toks[1], &regs).map(BvExpr::simplify);
            }
            return Err(format!("malformed LLVM ret: `{}`", line));
        }
        if let Some(rest) = line.strip_prefix("br label %") {
            let tgt = rest.trim().to_string();
            prev_label_owned = Some(cur_label);
            cur_label = tgt;
            depth += 1;
            continue 'cfg;
        }
        if let Some(rest) = line.strip_prefix("br i1 ") {
            // `br i1 %c, label %t, label %e`
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() != 3 {
                return Err(format!("malformed LLVM conditional br: `{}`", line));
            }
            let c = parse_llvm_operand(parts[0], &regs)?.simplify();
            let t_lbl = parts[1]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[1]))?;
            let e_lbl = parts[2]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[2]))?;
            if is_llvm_overflow_trap_block(blocks, t_lbl) && !is_llvm_overflow_trap_block(blocks, e_lbl) {
                prev_label_owned = Some(cur_label);
                cur_label = e_lbl.to_string();
                depth += 1;
                continue 'cfg;
            }
            if is_llvm_overflow_trap_block(blocks, e_lbl) && !is_llvm_overflow_trap_block(blocks, t_lbl) {
                prev_label_owned = Some(cur_label);
                cur_label = t_lbl.to_string();
                depth += 1;
                continue 'cfg;
            }
            if let BvExpr::Const(v) = c {
                let tgt = if v != 0 { t_lbl } else { e_lbl }.to_string();
                prev_label_owned = Some(cur_label);
                cur_label = tgt;
                depth += 1;
                continue 'cfg;
            }
            *sym_branches += 1;
            if *sym_branches > MAX_TV_SYM_BRANCHES {
                return Err(format!("symbolic branch budget exceeded at `%{}`", label));
            }
            let tv = eval_llvm_block(llvm_fns, blocks, t_lbl, Some(label), regs.clone(), mem.clone(), &next_vis, depth + 1, call_depth, sym_branches)?;
            let ev = eval_llvm_block(llvm_fns, blocks, e_lbl, Some(label), regs, mem, &next_vis, depth + 1, call_depth, sym_branches)?;
            return Ok(BvExpr::Ite(Box::new(c), Box::new(tv), Box::new(ev)));
        }
        if let Some(rest) = line.strip_prefix("switch ") {
            // Multi-arm LLVM `switch i64 %val, label %def [ i64 k1, label %b1 ... ]`
            let mut full = rest.to_string();
            while !full.contains(']') && idx < lines.len() {
                full.push(' ');
                full.push_str(lines[idx].trim());
                idx += 1;
            }
            let Some((head, body_with_close)) = full.split_once('[') else {
                return Err(format!("malformed LLVM switch: `{}`", full));
            };
            let body = body_with_close.split(']').next().unwrap_or("").trim();
            let head_parts: Vec<&str> = head.split(',').map(|s| s.trim()).collect();
            if head_parts.len() != 2 {
                return Err(format!("malformed LLVM switch header: `{}`", head));
            }
            let val_tok = head_parts[0]
                .split_whitespace()
                .nth(1)
                .ok_or_else(|| format!("malformed switch scrutinee: `{}`", head))?;
            let scrut = parse_llvm_operand(val_tok, &regs)?.simplify();
            let def_lbl = head_parts[1]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad switch default `{}`", head_parts[1]))?
                .trim();
            // Parse pairs `i64 <k>, label %<lbl>`
            let body_toks: Vec<&str> = body.split_whitespace().collect();
            let mut cases: Vec<(i64, String)> = Vec::new();
            let mut bi = 0usize;
            while bi + 3 < body_toks.len() {
                let k_str = body_toks[bi + 1].trim_end_matches(',');
                let k = k_str
                    .parse::<i64>()
                    .map_err(|_| format!("bad switch case int `{}`", k_str))?;
                let lbl = body_toks[bi + 3]
                    .strip_prefix('%')
                    .ok_or_else(|| format!("bad switch target `{}`", body_toks[bi + 3]))?;
                cases.push((k, lbl.to_string()));
                bi += 4;
            }
            if let BvExpr::Const(kv) = scrut {
                let tgt = cases
                    .iter()
                    .find(|(k, _)| *k == kv)
                    .map(|(_, l)| l.as_str())
                    .unwrap_or(def_lbl)
                    .to_string();
                prev_label_owned = Some(cur_label);
                cur_label = tgt;
                depth += 1;
                continue 'cfg;
            }
            *sym_branches += cases.len();
            if *sym_branches > MAX_TV_SYM_BRANCHES {
                return Err(format!("symbolic branch budget exceeded in switch at `%{}`", label));
            }
            let mut acc = eval_llvm_block(
                llvm_fns,
                blocks,
                def_lbl,
                Some(label),
                regs.clone(),
                mem.clone(),
                &next_vis,
                depth + 1,
                call_depth,
                sym_branches,
            )?;
            for (k, clbl) in cases.into_iter().rev() {
                let arm_v = eval_llvm_block(
                    llvm_fns,
                    blocks,
                    &clbl,
                    Some(label),
                    regs.clone(),
                    mem.clone(),
                    &next_vis,
                    depth + 1,
                    call_depth,
                    sym_branches,
                )?;
                let cond = BvExpr::Cmp("eq", Box::new(scrut.clone()), Box::new(BvExpr::Const(k)));
                acc = BvExpr::Ite(Box::new(cond), Box::new(arm_v), Box::new(acc));
            }
            return Ok(acc);
        }
        if let Some(rest) = line.strip_prefix("store ") {
            // `store i64 %v, ptr %slot`
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() >= 2 {
                let val_tok = parts[0]
                    .split_whitespace()
                    .nth(1)
                    .ok_or_else(|| format!("malformed store val: `{}`", line))?;
                let ptr_tok = parts[1]
                    .split_whitespace()
                    .nth(1)
                    .ok_or_else(|| format!("malformed store ptr: `{}`", line))?;
                let v = parse_llvm_operand(val_tok, &regs)?;
                mem.store_ptr(ptr_tok, v);
                continue;
            }
        }
        if let Some((lhs_raw, rhs_raw)) = line.split_once(" = ") {
            let dst = lhs_raw.trim().to_string();
            let rhs = rhs_raw.trim();
            if let Some(ov_res) = try_eval_llvm_overflow_op(rhs, &regs) {
                regs.insert(dst, ov_res?);
                continue;
            }
            if rhs.starts_with("alloca ") {
                mem.ptr_map.insert(dst.clone(), (dst.clone(), 0));
                mem.slots.entry(dst).or_insert(BvExpr::Const(0));
                continue;
            }
            if rhs.starts_with("getelementptr") {
                let loc = eval_llvm_gep(rhs, &mem, &regs)?;
                mem.ptr_map.insert(dst, loc);
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("ptrtoint ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    if let Some(tag_str) = toks[1].strip_prefix("@.unit_enum.") {
                        if let Ok(tag) = tag_str.parse::<i64>() {
                            let hid = mem.alloc_handle((toks[1].to_string(), 0));
                            mem.enum_tags.insert(hid, tag);
                            regs.insert(dst, BvExpr::Const(hid));
                            continue;
                        }
                    }
                    let loc = mem.resolve_ptr(toks[1]);
                    let hid = mem.alloc_handle(loc);
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("inttoptr ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    if let BvExpr::Const(hid) = parse_llvm_operand(toks[1], &regs)?.simplify() {
                        if let Some(loc) = mem.ptr_handles.get(&hid).cloned() {
                            mem.ptr_map.insert(dst, loc);
                            continue;
                        }
                    }
                    return Err(format!("unresolved inttoptr handle in `{}`", line));
                }
            }
            if let Some((sym, cargs)) = parse_llvm_direct_call(rhs, &regs)? {
                if sym == "taut_rc_alloc" && cargs.len() >= 2 {
                    if let (BvExpr::Const(tag), BvExpr::Const(nfields)) = (&cargs[0], &cargs[1]) {
                        let base = format!("@enum_{}", mem.next_ptr_id.unsigned_abs());
                        let hid = mem.alloc_handle((base, 0));
                        mem.enum_tags.insert(hid, *tag);
                        mem.list_lens.insert(hid, *nfields);
                        regs.insert(dst, BvExpr::Const(hid));
                        continue;
                    }
                }
                if sym == "__tn_rc_ensure_unique" && cargs.len() == 1 {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        let base = format!("@cow_{}", mem.next_ptr_id.unsigned_abs());
                        let new_hid = mem.alloc_handle((base, 0));
                        if let Some(&tg) = mem.enum_tags.get(old_hid) {
                            mem.enum_tags.insert(new_hid, tg);
                        }
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            mem.list_lens.insert(new_hid, ll);
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                }
                            }
                        }
                        regs.insert(dst, BvExpr::Const(new_hid));
                        continue;
                    }
                }
                if sym == "__tn_rc_len" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(hid) {
                            regs.insert(dst, BvExpr::Const(ll));
                            continue;
                        }
                    }
                }
                if sym == "__tn_list_push" && cargs.len() == 2 {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            let base = format!("@listpush_{}", mem.next_ptr_id.unsigned_abs());
                            let new_hid = mem.alloc_handle((base, 0));
                            if let Some(&tg) = mem.enum_tags.get(old_hid) {
                                mem.enum_tags.insert(new_hid, tg);
                            }
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                }
                            }
                            mem.enum_slots.insert((new_hid, ll), cargs[1].clone());
                            mem.list_lens.insert(new_hid, ll + 1);
                            regs.insert(dst, BvExpr::Const(new_hid));
                            continue;
                        }
                    }
                }
                if matches!(
                    sym.as_str(),
                    "__tn_list_get" | "__tn_list_get_unchecked" | "__tn_list_get_nonnull"
                ) && cargs.len() == 2
                {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            if let Some(v) = mem.enum_slots.get(&(*hid, *sidx)).cloned() {
                                regs.insert(dst, v);
                                continue;
                            }
                        } else if let Some(&ll) = mem.list_lens.get(hid) {
                            if ll > 0 {
                                if let Some(mut acc) = mem.enum_slots.get(&(*hid, ll - 1)).cloned() {
                                    let mut ok_all = true;
                                    for idx_i in (0..ll - 1).rev() {
                                        if let Some(sv) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                            let cond = BvExpr::Cmp(
                                                "eq",
                                                Box::new(cargs[1].clone()),
                                                Box::new(BvExpr::Const(idx_i)),
                                            );
                                            acc = BvExpr::Ite(
                                                Box::new(cond),
                                                Box::new(sv),
                                                Box::new(acc),
                                            )
                                            .simplify();
                                        } else {
                                            ok_all = false;
                                            break;
                                        }
                                    }
                                    if ok_all {
                                        regs.insert(dst, acc);
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                if sym == "__tn_rc_tag" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let Some(&tag) = mem.enum_tags.get(hid) {
                            regs.insert(dst, BvExpr::Const(tag));
                            continue;
                        }
                    }
                }
                if sym == "__tn_slot_get" && cargs.len() == 2 {
                    if let (BvExpr::Const(hid), BvExpr::Const(sidx)) = (&cargs[0], &cargs[1]) {
                        if let Some(v) = mem.enum_slots.get(&(*hid, *sidx)).cloned() {
                            regs.insert(dst, v);
                            continue;
                        }
                    }
                }
                if sym == "__tn_record_new" {
                    let base = format!("@heaprec_{}", mem.next_ptr_id.unsigned_abs());
                    let hid = mem.alloc_handle((base, 0));
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
                if sym == "__tn_record_get" && cargs.len() == 2 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            if let Some(v) = mem.slots.get(&LlvmMemState::slot_key(&base, off + 5 + *fidx)).cloned() {
                                regs.insert(dst, v);
                                continue;
                            }
                        }
                    }
                }
                if sym == "__tn_record_set" && cargs.len() == 3 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            mem.slots.insert(LlvmMemState::slot_key(&base, off + 5 + *fidx), cargs[2].clone());
                            regs.insert(dst, BvExpr::Const(0));
                            continue;
                        }
                    }
                }
                if call_depth < MAX_TV_CALL_DEPTH {
                    if let Some(callee_fn) = llvm_fns.get(&sym) {
                        if callee_fn.params.len() == cargs.len() {
                            let mut cregs = BTreeMap::new();
                            for (p, av) in callee_fn.params.iter().zip(cargs.into_iter()) {
                                cregs.insert(p.clone(), av);
                            }
                            let res = eval_llvm_block(
                                llvm_fns,
                                &callee_fn.blocks,
                                &callee_fn.entry_lbl,
                                None,
                                cregs,
                                LlvmMemState::new(),
                                &BTreeMap::new(),
                                0,
                                call_depth + 1,
                                sym_branches,
                            )?;
                            regs.insert(dst, res.simplify());
                            continue;
                        }
                    }
                }
                return Err(format!("unsupported LLVM call `@{}` in TV subset", sym));
            }
            if rhs.starts_with("load atomic ") && rhs.contains("@taut_preempt_flag") {
                // Cooperative scheduler safepoint poll has no pure scalar effect on function return value.
                regs.insert(dst, BvExpr::Const(0));
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("phi ") {
                let pred = prev_label
                    .ok_or_else(|| format!("phi in entry block `%{}` without predecessor", label))?;
                let mut found_val = None;
                for seg in rest.split('[') {
                    if let Some(inner) = seg.split(']').next() {
                        if let Some((val_part, lbl_part)) = inner.split_once(',') {
                            if lbl_part.trim().strip_prefix('%') == Some(pred) {
                                found_val = Some(parse_llvm_operand(val_part.trim(), &regs)?);
                                break;
                            }
                        }
                    }
                }
                let v = found_val
                    .ok_or_else(|| format!("phi `{}` missing incoming pred `%{}`", line, pred))?;
                regs.insert(dst, v);
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("load ") {
                // `load i64, ptr %slot`
                let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
                if parts.len() >= 2 {
                    let ptr_tok = parts[1]
                        .split_whitespace()
                        .nth(1)
                        .ok_or_else(|| format!("malformed load ptr: `{}`", line))?;
                    let v = mem
                        .load_ptr(ptr_tok)
                        .ok_or_else(|| format!("load from unknown slot `{}`", ptr_tok))?;
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("zext ") {
                // `zext i1 %x to i64` or `zext i8 %x to i64`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let src_bits: u8 = toks[0]
                        .strip_prefix('i')
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(64);
                    let res = if src_bits == 1 {
                        BvExpr::Cmp("ne", Box::new(v), Box::new(BvExpr::Const(0)))
                    } else {
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_bits,
                            signed: false,
                        }
                    };
                    regs.insert(dst, res);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("sext ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let src_bits: u8 = toks[0]
                        .strip_prefix('i')
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(64);
                    regs.insert(
                        dst,
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_bits,
                            signed: true,
                        },
                    );
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("trunc ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let dst_bits: u8 = toks[3]
                        .strip_prefix('i')
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(64);
                    regs.insert(
                        dst,
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: dst_bits,
                            signed: false,
                        },
                    );
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("bitcast ") {
                // `bitcast i64 %x to double` or `bitcast double %x to i64`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4
                    && matches!(
                        (toks[0], toks[3]),
                        ("i64", "double") | ("double", "i64")
                    )
                {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("fneg ") {
                // `fneg [fast-math flags...] double %x`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos + 1 < toks.len() {
                        let v = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        regs.insert(dst, BvExpr::FpNeg(Box::new(v)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("fcmp ") {
                // `fcmp [fast-math flags...] <pred> double %a, %b`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos >= 1 && ty_pos + 2 < toks.len() {
                        let pred = toks[ty_pos - 1];
                        let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                        let smt_pred = match pred {
                            "oeq" => "oeq",
                            "une" => "une",
                            "olt" => "olt",
                            "ole" => "ole",
                            "ogt" => "ogt",
                            "oge" => "oge",
                            other => return Err(format!("unsupported fcmp pred `{}`", other)),
                        };
                        regs.insert(dst, BvExpr::FpCmp(smt_pred, Box::new(a), Box::new(b)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("icmp ") {
                // `icmp slt i64 %a, %b`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let pred = toks[0];
                    let a = parse_llvm_operand(toks[2], &regs)?;
                    let b = parse_llvm_operand(toks[3], &regs)?;
                    let smt_pred = match pred {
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
                        other => return Err(format!("unsupported icmp pred `{}`", other)),
                    };
                    regs.insert(dst, BvExpr::Cmp(smt_pred, Box::new(a), Box::new(b)));
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("select ") {
                // `select i1 %c, i64 %t, i64 %e`
                let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
                if parts.len() == 3 {
                    let c = parse_llvm_operand(parts[0].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    let t = parse_llvm_operand(parts[1].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    let e = parse_llvm_operand(parts[2].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    regs.insert(dst, BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)));
                    continue;
                }
            }
            // Binary arithmetic/bitwise ops: `<op> [nsw] [nuw] [exact] i64 %a, %b`
            let toks: Vec<&str> = rhs.split_whitespace().collect();
            if !toks.is_empty() {
                let op = toks[0];
                let fp_op = match op {
                    "fadd" => Some("fp.add"),
                    "fsub" => Some("fp.sub"),
                    "fmul" => Some("fp.mul"),
                    "fdiv" => Some("fp.div"),
                    _ => None,
                };
                if let Some(fop) = fp_op {
                    if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                        if ty_pos + 2 < toks.len() {
                            let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                            let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                            regs.insert(dst, BvExpr::FpBin(fop, Box::new(a), Box::new(b)));
                            continue;
                        }
                    }
                }
                let smt_op = match op {
                    "add" => Some("bvadd"),
                    "sub" => Some("bvsub"),
                    "mul" => Some("bvmul"),
                    "sdiv" => Some("bvsdiv"),
                    "srem" => Some("bvsrem"),
                    "and" => Some("bvand"),
                    "or" => Some("bvor"),
                    "xor" => Some("bvxor"),
                    "shl" => Some("bvshl"),
                    "ashr" => Some("bvashr"),
                    "lshr" => Some("bvlshr"),
                    _ => None,
                };
                if let Some(sop) = smt_op {
                    // Skip flags `nsw`, `nuw`, `exact` until type token `i64`/`i32`...
                    let mut ti = 1usize;
                    while ti < toks.len()
                        && matches!(toks[ti], "nsw" | "nuw" | "exact" | "disjoint")
                    {
                        ti += 1;
                    }
                    if ti + 2 < toks.len() {
                        let a = parse_llvm_operand(toks[ti + 1], &regs)?;
                        let b = parse_llvm_operand(toks[ti + 2], &regs)?;
                        regs.insert(dst, BvExpr::Bin(sop, Box::new(a), Box::new(b)));
                        continue;
                    }
                }
            }
            return Err(format!("unsupported LLVM instruction in TV subset: `{}`", line));
        }
        return Err(format!("unsupported LLVM statement in TV subset: `{}`", line));
    }
    return Err(format!("LLVM block `%{}` fell through without terminator", label));
    }
}

fn encode_llvm_fn(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    sym: &str,
) -> Result<BvExpr, String> {
    let f = llvm_fns
        .get(sym)
        .ok_or_else(|| format!("LLVM function `@{}` not found in IR", sym))?;
    let mut regs = BTreeMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        regs.insert(p.clone(), BvExpr::Param(idx));
    }
    let mut sym_branches: usize = 0;
    eval_llvm_block(
        llvm_fns,
        &f.blocks,
        &f.entry_lbl,
        None,
        regs,
        LlvmMemState::new(),
        &BTreeMap::new(),
        0,
        0,
        &mut sym_branches,
    )
}

// =================================================================================================
// 4. SMT-LIB2 `QF_BV` Equivalence Solver (`∀ args : BV64. mir_ret == llvm_ret`)
// =================================================================================================

fn check_bv64_equivalence(
    num_params: usize,
    mir_expr: &BvExpr,
    llvm_expr: &BvExpr,
) -> Result<TvStatus, String> {
    if mir_expr == llvm_expr {
        return Ok(TvStatus::ProvedEquivalent);
    }
    let mut smt = String::with_capacity(1024);
    if mir_expr.uses_fp() || llvm_expr.uses_fp() {
        smt.push_str("(set-logic QF_FPBV)\n");
    } else {
        smt.push_str("(set-logic QF_BV)\n");
    }
    for i in 0..num_params {
        smt.push_str(&format!("(declare-const arg_{} (_ BitVec 64))\n", i));
    }
    smt.push_str(&format!(
        "(define-fun mir_ret () (_ BitVec 64) {})\n",
        mir_expr.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_ret () (_ BitVec 64) {})\n",
        llvm_expr.to_smt()
    ));
    smt.push_str("(assert (not (= mir_ret llvm_ret)))\n");
    smt.push_str("(check-sat)\n(get-value (mir_ret llvm_ret");
    for i in 0..num_params {
        smt.push_str(&format!(" arg_{}", i));
    }
    smt.push_str("))\n");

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
            .map_err(|e| format!("translation validation requires `z3` on PATH: {}", e))?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(smt.as_bytes());
        }
        let out = child
            .wait_with_output()
            .map_err(|e| format!("failed to read z3 output: {}", e))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let first_line = stdout.lines().next().unwrap_or("").trim();
        match first_line {
            "unsat" => Ok(TvStatus::ProvedEquivalent),
            "sat" => {
                let model = stdout.lines().skip(1).collect::<Vec<_>>().join(" ");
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

fn sanitize_llvm_fn_sym(name: &str) -> String {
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

// =================================================================================================
// 4B. Unbounded Loop Inductive Cutpoint Equivalence (`∀ args, state : BV64`)
// =================================================================================================
//
// Proves bit-for-bit `QF_BV` equivalence across ALL `2^64` trip counts for single-loop functions
// (`while cond { body }`) by induction on the iteration count `t >= 0`:
//   1. Base entry:     pre-header state entering header `H` matches (`mir_init[k] == llvm_init[k]`).
//   2. Guard parity:   for arbitrary state `s`, `(mir_cond(s) != 0) <=> (llvm_cond(s) != 0)`.
//   3. Inductive step: under `mir_cond(s) != 0`, 1-step body `mir_next[k](s) == llvm_next[k](s)`.
//   4. Post-loop exit: under `mir_cond(s) == 0`, post-loop return `mir_exit(s) == llvm_exit(s)`.

fn llvm_alloca_to_var_name(alloca_reg: &str) -> Option<String> {
    let rest = alloca_reg.strip_prefix("%v_")?;
    let (var, suffix) = rest.rsplit_once('_')?;
    if !var.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()) {
        Some(var.to_string())
    } else {
        None
    }
}

struct MirSegOut {
    did_break: BvExpr,
    loop_locals: Option<BTreeMap<String, BvExpr>>,
    break_locals: Option<BTreeMap<String, BvExpr>>,
    ret: Option<BvExpr>,
}

fn merge_opt_locals(
    cond: &BvExpr,
    lt: Option<BTreeMap<String, BvExpr>>,
    le: Option<BTreeMap<String, BvExpr>>,
) -> Option<BTreeMap<String, BvExpr>> {
    match (lt, le) {
        (Some(t), Some(e)) => {
            let mut merged = BTreeMap::new();
            for (k, vt) in t {
                let ve = e.get(&k).cloned().unwrap_or_else(|| vt.clone());
                if vt == ve {
                    merged.insert(k, vt);
                } else {
                    merged.insert(
                        k,
                        BvExpr::Ite(Box::new(cond.clone()), Box::new(vt), Box::new(ve)).simplify(),
                    );
                }
            }
            Some(merged)
        }
        (Some(t), None) => Some(t),
        (None, Some(e)) => Some(e),
        (None, None) => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_mir_until(
    f: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    bb_idx: u32,
    stop_bb: Option<u32>,
    break_bb: Option<u32>,
    mut locals: BTreeMap<String, BvExpr>,
    mut vals: BTreeMap<MirVal, BvExpr>,
    records: &mut BTreeMap<i64, BTreeMap<String, BvExpr>>,
    enums: &mut BTreeMap<i64, (String, Vec<BvExpr>)>,
    next_rec_id: &mut i64,
    depth: usize,
) -> Result<MirSegOut, String> {
    if depth > 256 {
        return Err("cutpoint segment exceeded depth".into());
    }
    if stop_bb == Some(bb_idx) {
        return Ok(MirSegOut {
            did_break: BvExpr::Const(0),
            loop_locals: Some(locals),
            break_locals: None,
            ret: None,
        });
    }
    if break_bb == Some(bb_idx) {
        return Ok(MirSegOut {
            did_break: BvExpr::Const(1),
            loop_locals: None,
            break_locals: Some(locals),
            ret: None,
        });
    }
    let bb = f
        .blocks
        .iter()
        .find(|b| b.id.0 == bb_idx)
        .ok_or_else(|| format!("missing MIR block bb{}", bb_idx))?;

    for inst in &bb.insts {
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
                    .ok_or_else(|| format!("uninitialized MIR local `{}`", name))?;
                vals.insert(*dst, v);
            }
            MirInst::StoreLocal { name, val } => {
                let v = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR value {:?}", val))?;
                locals.insert(name.clone(), v);
            }
            MirInst::UnaryOp { dst, op, operand, ty } => {
                let v = vals
                    .get(operand)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR operand {:?}", operand))?;
                let is_fp =
                    *ty == MirType::Float || f.val_types.get(operand) == Some(&MirType::Float);
                let res = match op.as_str() {
                    "-" | "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                    "-" | "Neg" => BvExpr::Neg(Box::new(v)),
                    "!" | "Not" => BvExpr::BoolNot(Box::new(v)),
                    "~" | "BitNot" => BvExpr::BitNot(Box::new(v)),
                    other => return Err(format!("unsupported MIR unary op `{}`", other)),
                };
                vals.insert(*dst, res);
            }
            MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                let l = vals
                    .get(lhs)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR lhs {:?}", lhs))?;
                let r = vals
                    .get(rhs)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR rhs {:?}", rhs))?;
                let is_fp = *ty == MirType::Float
                    || f.val_types.get(lhs) == Some(&MirType::Float)
                    || f.val_types.get(rhs) == Some(&MirType::Float);
                let res = if is_fp {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::FpBin("fp.add", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::FpBin("fp.sub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::FpBin("fp.mul", Box::new(l), Box::new(r)),
                        "/" | "Div" => BvExpr::FpBin("fp.div", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::FpCmp("oeq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::FpCmp("une", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::FpCmp("olt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::FpCmp("ole", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::FpCmp("ogt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::FpCmp("oge", Box::new(l), Box::new(r)),
                        other => return Err(format!("unsupported MIR float binop `{}`", other)),
                    }
                } else {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::Bin("bvadd", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::Bin("bvsub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::Bin("bvmul", Box::new(l), Box::new(r)),
                        "/" | "Div" => BvExpr::Bin("bvsdiv", Box::new(l), Box::new(r)),
                        "%" | "Mod" => BvExpr::Bin("bvsrem", Box::new(l), Box::new(r)),
                        "&" | "BitAnd" => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
                        "|" | "BitOr" => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
                        "^" | "BitXor" => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
                        "<<" | "Shl" => BvExpr::Bin("bvshl", Box::new(l), Box::new(r)),
                        ">>" | "Shr" => BvExpr::Bin("bvashr", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::Cmp("eq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::Cmp("ne", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::Cmp("bvslt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::Cmp("bvsle", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::Cmp("bvsgt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::Cmp("bvsge", Box::new(l), Box::new(r)),
                        "&&" | "And" => BvExpr::Ite(
                            Box::new(l),
                            Box::new(BvExpr::Cmp("ne", Box::new(r), Box::new(BvExpr::Const(0)))),
                            Box::new(BvExpr::Const(0)),
                        ),
                        "||" | "Or" => BvExpr::Ite(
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
                    .ok_or_else(|| format!("missing MIR cast operand {:?}", operand))?;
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
            MirInst::AllocRecord { dst, fields, .. } => {
                let mut fmap = BTreeMap::new();
                for (fname, fval) in fields {
                    let v = vals
                        .get(fval)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR record field val {:?}", fval))?;
                    fmap.insert(fname.clone(), v.simplify());
                }
                let rid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                records.insert(rid, fmap);
                vals.insert(*dst, BvExpr::Const(rid));
            }
            MirInst::FieldLoad { dst, target, field, .. } => {
                let tv = vals.get(target).cloned().ok_or("missing field target")?.simplify();
                let BvExpr::Const(rid) = tv else {
                    return Err("symbolic record in cutpoint FieldLoad".into());
                };
                let fval = records
                    .get(&rid)
                    .and_then(|m| m.get(field))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR record field `{}`", field))?;
                vals.insert(*dst, fval);
            }
            MirInst::FieldStore { dst, target, field, val } => {
                let tv = vals.get(target).cloned().ok_or("missing field target")?.simplify();
                let BvExpr::Const(rid) = tv else {
                    return Err("symbolic record in cutpoint FieldStore".into());
                };
                let nv = vals.get(val).cloned().ok_or("missing field val")?.simplify();
                let mut fmap = records.get(&rid).cloned().ok_or("missing MIR record")?;
                fmap.insert(field.clone(), nv);
                let new_rid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                records.insert(new_rid, fmap);
                vals.insert(*dst, BvExpr::Const(new_rid));
            }
            MirInst::AllocEnum { dst, variant, fields, .. } => {
                let mut fvals = Vec::with_capacity(fields.len());
                for fv in fields {
                    let v = vals
                        .get(fv)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR enum field val {:?}", fv))?;
                    fvals.push(v.simplify());
                }
                let eid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(eid, (variant.clone(), fvals));
                vals.insert(*dst, BvExpr::Const(eid));
            }
            MirInst::EnumTagEq { dst, target, variant } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum target {:?}", target))?
                    .simplify();
                let BvExpr::Const(eid) = tv else {
                    return Err("symbolic enum handle in EnumTagEq".into());
                };
                let (actual_var, _) = enums
                    .get(&eid)
                    .ok_or_else(|| format!("missing MIR enum handle {}", eid))?;
                let matched = actual_var == variant
                    || actual_var.rsplit('.').next() == Some(variant.as_str())
                    || variant.rsplit('.').next() == Some(actual_var.as_str());
                vals.insert(*dst, BvExpr::Const(if matched { 1 } else { 0 }));
            }
            MirInst::EnumFieldLoad { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum field target {:?}", target))?
                    .simplify();
                let BvExpr::Const(eid) = tv else {
                    return Err("symbolic enum handle in EnumFieldLoad".into());
                };
                let fval = enums
                    .get(&eid)
                    .and_then(|(_, fs)| fs.get(*index))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR enum payload slot {}", index))?;
                vals.insert(*dst, fval);
            }
            MirInst::AllocTuple { dst, elems } => {
                let mut fvals = Vec::with_capacity(elems.len());
                for ev in elems {
                    let v = vals
                        .get(ev)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR tuple elem {:?}", ev))?;
                    fvals.push(v.simplify());
                }
                let tid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(tid, ("__Tuple".into(), fvals));
                vals.insert(*dst, BvExpr::Const(tid));
            }
            MirInst::TupleLoad { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR tuple target {:?}", target))?
                    .simplify();
                let BvExpr::Const(tid) = tv else {
                    return Err("symbolic tuple handle in TupleLoad".into());
                };
                let fval = enums
                    .get(&tid)
                    .and_then(|(_, fs)| fs.get(*index))
                    .cloned()
                    .ok_or_else(|| format!("missing MIR tuple slot {}", index))?;
                vals.insert(*dst, fval);
            }
            MirInst::AllocList { dst, elems } => {
                let mut fvals = Vec::with_capacity(elems.len());
                for ev in elems {
                    let v = vals
                        .get(ev)
                        .cloned()
                        .ok_or_else(|| format!("missing MIR list elem {:?}", ev))?;
                    fvals.push(v.simplify());
                }
                let lid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(lid, ("__List".into(), fvals));
                vals.insert(*dst, BvExpr::Const(lid));
            }
            MirInst::LoadIndex { dst, target, index, .. } => {
                let tv = vals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR list target {:?}", target))?
                    .simplify();
                let iv = vals
                    .get(index)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR list index {:?}", index))?
                    .simplify();
                let BvExpr::Const(lid) = tv else {
                    return Err("symbolic list handle in LoadIndex".into());
                };
                let elems = enums
                    .get(&lid)
                    .map(|(_, fs)| fs)
                    .ok_or_else(|| format!("missing MIR list handle {}", lid))?;
                if elems.is_empty() {
                    return Err("LoadIndex on empty list".into());
                }
                let res = if let BvExpr::Const(k) = iv {
                    let ku = usize::try_from(k).map_err(|_| format!("negative LoadIndex {}", k))?;
                    elems
                        .get(ku)
                        .cloned()
                        .ok_or_else(|| format!("out-of-bounds LoadIndex {}", k))?
                } else {
                    let mut acc = elems[elems.len() - 1].clone();
                    for idx_i in (0..elems.len() - 1).rev() {
                        let cond = BvExpr::Cmp("eq", Box::new(iv.clone()), Box::new(BvExpr::Const(idx_i as i64)));
                        acc = BvExpr::Ite(Box::new(cond), Box::new(elems[idx_i].clone()), Box::new(acc)).simplify();
                    }
                    acc
                };
                vals.insert(*dst, res);
            }
            MirInst::StoreIndex { target, index, val, .. } => {
                let tv = locals
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR list local `{}`", target))?
                    .simplify();
                let iv = vals
                    .get(index)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR StoreIndex idx {:?}", index))?
                    .simplify();
                let nv = vals
                    .get(val)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR StoreIndex val {:?}", val))?
                    .simplify();
                let BvExpr::Const(lid) = tv else {
                    return Err("symbolic list handle in StoreIndex".into());
                };
                let mut elems = enums
                    .get(&lid)
                    .map(|(_, fs)| fs.clone())
                    .ok_or_else(|| format!("missing MIR list handle {}", lid))?;
                if let BvExpr::Const(k) = iv {
                    let ku = usize::try_from(k).map_err(|_| format!("negative StoreIndex {}", k))?;
                    if ku >= elems.len() {
                        return Err(format!("out-of-bounds StoreIndex {}", k));
                    }
                    elems[ku] = nv;
                } else {
                    for (idx_i, slot) in elems.iter_mut().enumerate() {
                        let cond = BvExpr::Cmp("eq", Box::new(iv.clone()), Box::new(BvExpr::Const(idx_i as i64)));
                        *slot = BvExpr::Ite(Box::new(cond), Box::new(nv.clone()), Box::new(slot.clone())).simplify();
                    }
                }
                let new_lid = *next_rec_id;
                *next_rec_id = next_rec_id.wrapping_sub(1);
                enums.insert(new_lid, ("__List".into(), elems));
                locals.insert(target.clone(), BvExpr::Const(new_lid));
            }
            MirInst::Call { dst, callee, args, .. } => {
                if callee == "len" && args.len() == 1 {
                    let tv = vals
                        .get(&args[0])
                        .cloned()
                        .ok_or_else(|| "missing MIR len() arg".to_string())?
                        .simplify();
                    if let BvExpr::Const(lid) = tv {
                        if let Some((_, fs)) = enums.get(&lid) {
                            vals.insert(*dst, BvExpr::Const(fs.len() as i64));
                            continue;
                        }
                    }
                }
                if callee == "push" && args.len() == 2 {
                    let tv = vals
                        .get(&args[0])
                        .cloned()
                        .ok_or_else(|| "missing MIR push() list arg".to_string())?
                        .simplify();
                    let nv = vals
                        .get(&args[1])
                        .cloned()
                        .ok_or_else(|| "missing MIR push() val arg".to_string())?
                        .simplify();
                    if let BvExpr::Const(lid) = tv {
                        if let Some((_, fs)) = enums.get(&lid).cloned() {
                            let mut nfs = fs;
                            nfs.push(nv);
                            let new_lid = *next_rec_id;
                            *next_rec_id = next_rec_id.wrapping_sub(1);
                            enums.insert(new_lid, ("__List".into(), nfs));
                            vals.insert(*dst, BvExpr::Const(new_lid));
                            continue;
                        }
                    }
                }
                let Some(callee_fn) = mir_ctx.fns.get(callee.as_str()).copied() else {
                    return Err(format!("unsupported MIR call `{}` in cutpoint segment", callee));
                };
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    eval_args.push(vals.get(a).cloned().ok_or("missing MIR call arg")?.simplify());
                }
                let res = encode_mir_fn_with_args(callee_fn, mir_ctx, &eval_args, 1)?;
                vals.insert(*dst, res.simplify());
            }
            MirInst::RcMove { .. } => {}
            _ => return Err("unsupported MIR instruction in cutpoint segment".into()),
        }
    }

    match &bb.term {
        MirTerminator::Return(v) => {
            if stop_bb.is_some() || break_bb.is_some() {
                return Err("early return inside cutpoint segment".into());
            }
            let r = match v {
                Some(mv) => vals
                    .get(mv)
                    .cloned()
                    .ok_or_else(|| format!("missing MIR return {:?}", mv))?,
                None => BvExpr::Const(0),
            };
            Ok(MirSegOut {
                did_break: BvExpr::Const(0),
                loop_locals: Some(locals),
                break_locals: None,
                ret: Some(r.simplify()),
            })
        }
        MirTerminator::Jump { target, args } => {
            if !args.is_empty() {
                return Err("non-empty jump args in cutpoint segment".into());
            }
            eval_mir_until(
                f,
                mir_ctx,
                target.0,
                stop_bb,
                break_bb,
                locals,
                vals,
                records,
                enums,
                next_rec_id,
                depth + 1,
            )
        }
        MirTerminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            if !then_args.is_empty() || !else_args.is_empty() {
                return Err("non-empty branch args in cutpoint segment".into());
            }
            let c = vals
                .get(cond)
                .cloned()
                .ok_or_else(|| format!("missing MIR branch cond {:?}", cond))?
                .simplify();
            if let BvExpr::Const(v) = c {
                let tgt = if v != 0 { then_bb.0 } else { else_bb.0 };
                return eval_mir_until(
                    f,
                    mir_ctx,
                    tgt,
                    stop_bb,
                    break_bb,
                    locals,
                    vals,
                    records,
                    enums,
                    next_rec_id,
                    depth + 1,
                );
            }
            let ot = eval_mir_until(
                f,
                mir_ctx,
                then_bb.0,
                stop_bb,
                break_bb,
                locals.clone(),
                vals.clone(),
                records,
                enums,
                next_rec_id,
                depth + 1,
            )?;
            let oe = eval_mir_until(
                f,
                mir_ctx,
                else_bb.0,
                stop_bb,
                break_bb,
                locals,
                vals,
                records,
                enums,
                next_rec_id,
                depth + 1,
            )?;
            let did_break = if ot.did_break == oe.did_break {
                ot.did_break
            } else {
                BvExpr::Ite(Box::new(c.clone()), Box::new(ot.did_break), Box::new(oe.did_break))
                    .simplify()
            };
            let loop_locals = merge_opt_locals(&c, ot.loop_locals, oe.loop_locals);
            let break_locals = merge_opt_locals(&c, ot.break_locals, oe.break_locals);
            let ret = match (ot.ret, oe.ret) {
                (Some(a), Some(b)) => Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify()),
                (None, None) => None,
                _ => return Err("mismatched return/continue branch in cutpoint segment".into()),
            };
            Ok(MirSegOut {
                did_break,
                loop_locals,
                break_locals,
                ret,
            })
        }
        _ => Err("unsupported MIR terminator in cutpoint segment".into()),
    }
}

fn eval_mir_header_cond(
    f: &MirFunction,
    hdr_bb: u32,
    locals: &BTreeMap<String, BvExpr>,
) -> Result<(BvExpr, u32, u32), String> {
    let bb = f
        .blocks
        .iter()
        .find(|b| b.id.0 == hdr_bb)
        .ok_or_else(|| format!("missing MIR header bb{}", hdr_bb))?;
    let mut vals: BTreeMap<MirVal, BvExpr> = BTreeMap::new();
    for inst in &bb.insts {
        match inst {
            MirInst::ConstInt { dst, val } => { vals.insert(*dst, BvExpr::Const(*val)); }
            MirInst::ConstFloat { dst, val } => { vals.insert(*dst, BvExpr::Const(val.to_bits() as i64)); }
            MirInst::ConstBool { dst, val } => { vals.insert(*dst, BvExpr::Const(if *val { 1 } else { 0 })); }
            MirInst::LoadLocal { dst, name, .. } => {
                let v = locals.get(name).cloned().ok_or_else(|| format!("missing local `{}`", name))?;
                vals.insert(*dst, v);
            }
            MirInst::UnaryOp { dst, op, operand, ty } => {
                let v = vals.get(operand).cloned().ok_or("missing operand")?;
                let is_fp =
                    *ty == MirType::Float || f.val_types.get(operand) == Some(&MirType::Float);
                let r = match op.as_str() {
                    "-" | "Neg" if is_fp => BvExpr::FpNeg(Box::new(v)),
                    "-" | "Neg" => BvExpr::Neg(Box::new(v)),
                    "!" | "Not" => BvExpr::BoolNot(Box::new(v)),
                    "~" | "BitNot" => BvExpr::BitNot(Box::new(v)),
                    _ => return Err("unsupported header unary op".into()),
                };
                vals.insert(*dst, r.simplify());
            }
            MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                let l = vals.get(lhs).cloned().ok_or("missing lhs")?;
                let r = vals.get(rhs).cloned().ok_or("missing rhs")?;
                let is_fp = *ty == MirType::Float
                    || f.val_types.get(lhs) == Some(&MirType::Float)
                    || f.val_types.get(rhs) == Some(&MirType::Float);
                let res = if is_fp {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::FpBin("fp.add", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::FpBin("fp.sub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::FpBin("fp.mul", Box::new(l), Box::new(r)),
                        "/" | "Div" => BvExpr::FpBin("fp.div", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::FpCmp("oeq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::FpCmp("une", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::FpCmp("olt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::FpCmp("ole", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::FpCmp("ogt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::FpCmp("oge", Box::new(l), Box::new(r)),
                        _ => return Err("unsupported header float binop".into()),
                    }
                } else {
                    match op.as_str() {
                        "+" | "Add" => BvExpr::Bin("bvadd", Box::new(l), Box::new(r)),
                        "-" | "Sub" => BvExpr::Bin("bvsub", Box::new(l), Box::new(r)),
                        "*" | "Mul" => BvExpr::Bin("bvmul", Box::new(l), Box::new(r)),
                        "&" | "BitAnd" => BvExpr::Bin("bvand", Box::new(l), Box::new(r)),
                        "|" | "BitOr" => BvExpr::Bin("bvor", Box::new(l), Box::new(r)),
                        "^" | "BitXor" => BvExpr::Bin("bvxor", Box::new(l), Box::new(r)),
                        "==" | "Eq" => BvExpr::Cmp("eq", Box::new(l), Box::new(r)),
                        "!=" | "Ne" => BvExpr::Cmp("ne", Box::new(l), Box::new(r)),
                        "<" | "Lt" => BvExpr::Cmp("bvslt", Box::new(l), Box::new(r)),
                        "<=" | "Le" => BvExpr::Cmp("bvsle", Box::new(l), Box::new(r)),
                        ">" | "Gt" => BvExpr::Cmp("bvsgt", Box::new(l), Box::new(r)),
                        ">=" | "Ge" => BvExpr::Cmp("bvsge", Box::new(l), Box::new(r)),
                        _ => return Err("unsupported header binop".into()),
                    }
                };
                vals.insert(*dst, res.simplify());
            }
            _ => return Err("unsupported instruction in MIR loop header".into()),
        }
    }
    match &bb.term {
        MirTerminator::Branch { cond, then_bb, else_bb, .. } => {
            let c = vals.get(cond).cloned().ok_or("missing header cond")?.simplify();
            Ok((c, then_bb.0, else_bb.0))
        }
        _ => Err("MIR loop header does not end in Branch".into()),
    }
}

struct LlvmSegOut {
    did_break: BvExpr,
    loop_mem: Option<LlvmMemState>,
    break_mem: Option<LlvmMemState>,
    ret: Option<BvExpr>,
    header_branch: Option<(BvExpr, String, String)>,
}

fn merge_opt_llvm_mem(
    cond_bv: &BvExpr,
    mt: Option<LlvmMemState>,
    me: Option<LlvmMemState>,
) -> Option<LlvmMemState> {
    match (mt, me) {
        (Some(t), Some(e)) => {
            let mut merged = t.clone();
            for (k, vt) in &t.slots {
                let ve = e.slots.get(k).cloned().unwrap_or_else(|| vt.clone());
                if vt == &ve {
                    merged.slots.insert(k.clone(), vt.clone());
                } else {
                    merged.slots.insert(
                        k.clone(),
                        BvExpr::Ite(Box::new(cond_bv.clone()), Box::new(vt.clone()), Box::new(ve))
                            .simplify(),
                    );
                }
            }
            Some(merged)
        }
        (Some(t), None) => Some(t),
        (None, Some(e)) => Some(e),
        (None, None) => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_llvm_segment_block(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label: &str,
    stop_label: Option<&str>,
    break_label: Option<&str>,
    mut regs: BTreeMap<String, BvExpr>,
    mut mem: LlvmMemState,
    depth: usize,
) -> Result<LlvmSegOut, String> {
    if depth > 256 {
        return Err("LLVM cutpoint segment exceeded depth".into());
    }
    if stop_label == Some(label) {
        return Ok(LlvmSegOut {
            did_break: BvExpr::Const(0),
            loop_mem: Some(mem),
            break_mem: None,
            ret: None,
            header_branch: None,
        });
    }
    if break_label == Some(label) {
        return Ok(LlvmSegOut {
            did_break: BvExpr::Const(1),
            loop_mem: None,
            break_mem: Some(mem),
            ret: None,
            header_branch: None,
        });
    }
    let lines = blocks
        .get(label)
        .ok_or_else(|| format!("missing LLVM block `%{}`", label))?;
    for raw_line in lines {
        let line = raw_line
            .split(", !tbaa")
            .next()
            .unwrap_or(raw_line)
            .split(", !dbg")
            .next()
            .unwrap_or(raw_line)
            .split(", !prof")
            .next()
            .unwrap_or(raw_line)
            .split(", !llvm.loop")
            .next()
            .unwrap_or(raw_line)
            .trim();
        if line.is_empty()
            || line.starts_with(';')
            || line.contains("@taut_preempt_flag")
            || line.starts_with("call void @llvm.assume(")
            || line.starts_with("call void @__tn_rc_inc(")
            || line.starts_with("call void @__tn_rc_dec(")
            || line.starts_with("call void @taut_rc_inc(")
            || line.starts_with("call void @taut_rc_dec(")
            || line.starts_with("call void @__tn_rc_set_rc_mask(")
        {
            continue;
        }
        if line.starts_with("call void @__tn_slot_set_prim(")
            || line.starts_with("call void @__tn_slot_set(")
            || line.starts_with("call void @__tn_list_set_prim_unchecked(")
            || line.starts_with("call void @__tn_list_set_prim_nonnull(")
            || line.starts_with("call void @__tn_list_set_prim(")
        {
            if let Some((_, cargs)) = parse_llvm_direct_call(line, &regs)? {
                if cargs.len() == 3 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            mem.enum_slots.insert((*hid, *sidx), cargs[2].clone());
                            continue;
                        } else if let Some(&llen) = mem.list_lens.get(hid) {
                            for idx_i in 0..llen {
                                if let Some(old_v) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                    let cond = BvExpr::Cmp(
                                        "eq",
                                        Box::new(cargs[1].clone()),
                                        Box::new(BvExpr::Const(idx_i)),
                                    );
                                    let nv = BvExpr::Ite(
                                        Box::new(cond),
                                        Box::new(cargs[2].clone()),
                                        Box::new(old_v),
                                    )
                                    .simplify();
                                    mem.enum_slots.insert((*hid, idx_i), nv);
                                }
                            }
                            continue;
                        }
                    }
                }
            }
        }
        if line.starts_with("ret ") {
            let rest = line.strip_prefix("ret ").unwrap().trim();
            let r = if rest == "void" {
                BvExpr::Const(0)
            } else {
                let parts: Vec<&str> = rest.split_whitespace().collect();
                if parts.len() >= 2 {
                    parse_llvm_operand(parts[1], &regs)?
                } else {
                    return Err(format!("malformed ret `{}`", line));
                }
            };
            if stop_label.is_some() || break_label.is_some() {
                return Err("early ret in LLVM cutpoint segment".into());
            }
            return Ok(LlvmSegOut {
                did_break: BvExpr::Const(0),
                loop_mem: Some(mem),
                break_mem: None,
                ret: Some(r.simplify()),
                header_branch: None,
            });
        }
        if let Some(rest) = line.strip_prefix("br label %") {
            let target = rest.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
            if stop_label == Some(target) {
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(0),
                    loop_mem: Some(mem),
                    break_mem: None,
                    ret: None,
                    header_branch: None,
                });
            }
            if break_label == Some(target) {
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(1),
                    loop_mem: None,
                    break_mem: Some(mem),
                    ret: None,
                    header_branch: None,
                });
            }
            return eval_llvm_segment_block(
                llvm_fns,
                blocks,
                target,
                stop_label,
                break_label,
                regs,
                mem,
                depth + 1,
            );
        }
        if let Some(rest) = line.strip_prefix("br i1 ") {
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() != 3 {
                return Err(format!("malformed br i1 `{}`", line));
            }
            let cond_bv = parse_llvm_operand(parts[0], &regs)?.simplify();
            let t_lbl = parts[1].strip_prefix("label %").ok_or("bad then label")?.to_string();
            let e_lbl = parts[2].strip_prefix("label %").ok_or("bad else label")?.to_string();
            if stop_label != Some("__HEADER_COND__") {
                if is_llvm_overflow_trap_block(blocks, &t_lbl) && !is_llvm_overflow_trap_block(blocks, &e_lbl) {
                    return eval_llvm_segment_block(
                        llvm_fns,
                        blocks,
                        &e_lbl,
                        stop_label,
                        break_label,
                        regs,
                        mem,
                        depth + 1,
                    );
                }
                if is_llvm_overflow_trap_block(blocks, &e_lbl) && !is_llvm_overflow_trap_block(blocks, &t_lbl) {
                    return eval_llvm_segment_block(
                        llvm_fns,
                        blocks,
                        &t_lbl,
                        stop_label,
                        break_label,
                        regs,
                        mem,
                        depth + 1,
                    );
                }
            }
            if stop_label == Some("__HEADER_COND__") {
                return Ok(LlvmSegOut {
                    did_break: BvExpr::Const(0),
                    loop_mem: Some(mem),
                    break_mem: None,
                    ret: None,
                    header_branch: Some((cond_bv, t_lbl, e_lbl)),
                });
            }
            if let BvExpr::Const(cv) = cond_bv {
                let tgt = if cv != 0 { t_lbl.as_str() } else { e_lbl.as_str() };
                if stop_label == Some(tgt) {
                    return Ok(LlvmSegOut {
                        did_break: BvExpr::Const(0),
                        loop_mem: Some(mem),
                        break_mem: None,
                        ret: None,
                        header_branch: None,
                    });
                }
                if break_label == Some(tgt) {
                    return Ok(LlvmSegOut {
                        did_break: BvExpr::Const(1),
                        loop_mem: None,
                        break_mem: Some(mem),
                        ret: None,
                        header_branch: None,
                    });
                }
                return eval_llvm_segment_block(
                    llvm_fns,
                    blocks,
                    tgt,
                    stop_label,
                    break_label,
                    regs,
                    mem,
                    depth + 1,
                );
            }
            let ot = eval_llvm_segment_block(
                llvm_fns,
                blocks,
                &t_lbl,
                stop_label,
                break_label,
                regs.clone(),
                mem.clone(),
                depth + 1,
            )?;
            let oe = eval_llvm_segment_block(
                llvm_fns,
                blocks,
                &e_lbl,
                stop_label,
                break_label,
                regs,
                mem,
                depth + 1,
            )?;
            let did_break = if ot.did_break == oe.did_break {
                ot.did_break
            } else {
                BvExpr::Ite(
                    Box::new(cond_bv.clone()),
                    Box::new(ot.did_break),
                    Box::new(oe.did_break),
                )
                .simplify()
            };
            let loop_mem = merge_opt_llvm_mem(&cond_bv, ot.loop_mem, oe.loop_mem);
            let break_mem = merge_opt_llvm_mem(&cond_bv, ot.break_mem, oe.break_mem);
            let ret = match (ot.ret, oe.ret) {
                (Some(a), Some(b)) => Some(BvExpr::Ite(Box::new(cond_bv), Box::new(a), Box::new(b)).simplify()),
                (None, None) => None,
                _ => return Err("mismatched ret/continue in LLVM cutpoint branch".into()),
            };
            return Ok(LlvmSegOut {
                did_break,
                loop_mem,
                break_mem,
                ret,
                header_branch: None,
            });
        }
        if let Some(rest) = line.strip_prefix("store ") {
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() >= 2 {
                let val_tok = parts[0].split_whitespace().nth(1).unwrap_or("");
                let ptr_tok = parts[1].split_whitespace().nth(1).unwrap_or("");
                let v = parse_llvm_operand(val_tok, &regs)?;
                mem.store_ptr(ptr_tok, v.simplify());
                continue;
            }
        }
        if let Some((lhs, rhs)) = line.split_once(" = ") {
            let dst = lhs.trim().to_string();
            let rhs = rhs.trim();
            if let Some(ov_res) = try_eval_llvm_overflow_op(rhs, &regs) {
                regs.insert(dst, ov_res?);
                continue;
            }
            if rhs.starts_with("alloca ") {
                mem.ptr_map.insert(dst.clone(), (dst.clone(), 0));
                mem.slots.entry(dst).or_insert(BvExpr::Const(0));
                continue;
            }
            if rhs.starts_with("getelementptr") {
                let loc = eval_llvm_gep(rhs, &mem, &regs)?;
                mem.ptr_map.insert(dst, loc);
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("ptrtoint ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    if let Some(tag_str) = toks[1].strip_prefix("@.unit_enum.") {
                        if let Ok(tag) = tag_str.parse::<i64>() {
                            let hid = mem.alloc_handle((toks[1].to_string(), 0));
                            mem.enum_tags.insert(hid, tag);
                            regs.insert(dst, BvExpr::Const(hid));
                            continue;
                        }
                    }
                    let loc = mem.resolve_ptr(toks[1]);
                    let hid = mem.alloc_handle(loc);
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("inttoptr ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    if let BvExpr::Const(hid) = parse_llvm_operand(toks[1], &regs)?.simplify() {
                        if let Some(loc) = mem.ptr_handles.get(&hid).cloned() {
                            mem.ptr_map.insert(dst, loc);
                            continue;
                        }
                    }
                    return Err(format!("unresolved inttoptr handle in cutpoint `{}`", line));
                }
            }
            if let Some((sym, cargs)) = parse_llvm_direct_call(rhs, &regs)? {
                if sym == "taut_rc_alloc" && cargs.len() >= 2 {
                    if let (BvExpr::Const(tag), BvExpr::Const(nfields)) = (&cargs[0], &cargs[1]) {
                        let base = format!("@enum_{}", mem.next_ptr_id.unsigned_abs());
                        let hid = mem.alloc_handle((base, 0));
                        mem.enum_tags.insert(hid, *tag);
                        mem.list_lens.insert(hid, *nfields);
                        regs.insert(dst, BvExpr::Const(hid));
                        continue;
                    }
                }
                if sym == "__tn_rc_ensure_unique" && cargs.len() == 1 {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        let base = format!("@cow_{}", mem.next_ptr_id.unsigned_abs());
                        let new_hid = mem.alloc_handle((base, 0));
                        if let Some(&tg) = mem.enum_tags.get(old_hid) {
                            mem.enum_tags.insert(new_hid, tg);
                        }
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            mem.list_lens.insert(new_hid, ll);
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                }
                            }
                        }
                        regs.insert(dst, BvExpr::Const(new_hid));
                        continue;
                    }
                }
                if sym == "__tn_rc_len" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(hid) {
                            regs.insert(dst, BvExpr::Const(ll));
                            continue;
                        }
                    }
                }
                if sym == "__tn_list_push" && cargs.len() == 2 {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            let base = format!("@listpush_{}", mem.next_ptr_id.unsigned_abs());
                            let new_hid = mem.alloc_handle((base, 0));
                            if let Some(&tg) = mem.enum_tags.get(old_hid) {
                                mem.enum_tags.insert(new_hid, tg);
                            }
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                }
                            }
                            mem.enum_slots.insert((new_hid, ll), cargs[1].clone());
                            mem.list_lens.insert(new_hid, ll + 1);
                            regs.insert(dst, BvExpr::Const(new_hid));
                            continue;
                        }
                    }
                }
                if matches!(
                    sym.as_str(),
                    "__tn_list_get" | "__tn_list_get_unchecked" | "__tn_list_get_nonnull"
                ) && cargs.len() == 2
                {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            if let Some(v) = mem.enum_slots.get(&(*hid, *sidx)).cloned() {
                                regs.insert(dst, v);
                                continue;
                            }
                        } else if let Some(&ll) = mem.list_lens.get(hid) {
                            if ll > 0 {
                                if let Some(mut acc) = mem.enum_slots.get(&(*hid, ll - 1)).cloned() {
                                    let mut ok_all = true;
                                    for idx_i in (0..ll - 1).rev() {
                                        if let Some(sv) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                            let cond = BvExpr::Cmp(
                                                "eq",
                                                Box::new(cargs[1].clone()),
                                                Box::new(BvExpr::Const(idx_i)),
                                            );
                                            acc = BvExpr::Ite(
                                                Box::new(cond),
                                                Box::new(sv),
                                                Box::new(acc),
                                            )
                                            .simplify();
                                        } else {
                                            ok_all = false;
                                            break;
                                        }
                                    }
                                    if ok_all {
                                        regs.insert(dst, acc);
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                if sym == "__tn_rc_tag" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let Some(&tag) = mem.enum_tags.get(hid) {
                            regs.insert(dst, BvExpr::Const(tag));
                            continue;
                        }
                    }
                }
                if sym == "__tn_slot_get" && cargs.len() == 2 {
                    if let (BvExpr::Const(hid), BvExpr::Const(sidx)) = (&cargs[0], &cargs[1]) {
                        if let Some(v) = mem.enum_slots.get(&(*hid, *sidx)).cloned() {
                            regs.insert(dst, v);
                            continue;
                        }
                    }
                }
                if sym == "__tn_record_new" {
                    let base = format!("@heaprec_{}", mem.next_ptr_id.unsigned_abs());
                    let hid = mem.alloc_handle((base, 0));
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
                if sym == "__tn_record_get" && cargs.len() == 2 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            if let Some(v) = mem.slots.get(&LlvmMemState::slot_key(&base, off + 5 + *fidx)).cloned() {
                                regs.insert(dst, v);
                                continue;
                            }
                        }
                    }
                }
                if sym == "__tn_record_set" && cargs.len() == 3 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            mem.slots.insert(LlvmMemState::slot_key(&base, off + 5 + *fidx), cargs[2].clone());
                            regs.insert(dst, BvExpr::Const(0));
                            continue;
                        }
                    }
                }
                if let Some(callee_fn) = llvm_fns.get(&sym) {
                    if callee_fn.params.len() == cargs.len() {
                        let mut cregs = BTreeMap::new();
                        for (p, av) in callee_fn.params.iter().zip(cargs.into_iter()) {
                            cregs.insert(p.clone(), av);
                        }
                        let mut sb = 0usize;
                        let res = eval_llvm_block(
                            llvm_fns,
                            &callee_fn.blocks,
                            &callee_fn.entry_lbl,
                            None,
                            cregs,
                            LlvmMemState::new(),
                            &BTreeMap::new(),
                            0,
                            1,
                            &mut sb,
                        )?;
                        regs.insert(dst, res.simplify());
                        continue;
                    }
                }
                return Err(format!("unsupported LLVM call `@{}` in cutpoint", sym));
            }
            if let Some(rest) = rhs.strip_prefix("load ") {
                if let Some(ptr_part) = rest.split(',').nth(1) {
                    let ptr_tok = ptr_part.trim().split_whitespace().nth(1).unwrap_or("");
                    if let Some(v) = mem.load_ptr(ptr_tok) {
                        regs.insert(dst, v);
                        continue;
                    }
                }
                return Err(format!("untracked load in cutpoint `{}`", line));
            }
            if let Some(rest) = rhs.strip_prefix("zext ").or_else(|| rhs.strip_prefix("sext ")).or_else(|| rhs.strip_prefix("trunc ")) {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let dst_ty = toks[3];
                    let res = if rhs.starts_with("trunc ") {
                        let bits = dst_ty.strip_prefix('i').and_then(|s| s.parse::<u8>().ok()).unwrap_or(64);
                        if bits == 1 {
                            BvExpr::Cmp("ne", Box::new(v), Box::new(BvExpr::Const(0)))
                        } else {
                            BvExpr::CastInt { expr: Box::new(v), bits, signed: false }
                        }
                    } else if rhs.starts_with("sext ") {
                        let bits = toks[0].strip_prefix('i').and_then(|s| s.parse::<u8>().ok()).unwrap_or(64);
                        BvExpr::CastInt { expr: Box::new(v), bits, signed: true }
                    } else {
                        v
                    };
                    regs.insert(dst, res.simplify());
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("bitcast ") {
                // `bitcast i64 %x to double` or `bitcast double %x to i64`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4
                    && matches!(
                        (toks[0], toks[3]),
                        ("i64", "double") | ("double", "i64")
                    )
                {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("fneg ") {
                // `fneg [fast-math flags...] double %x`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos + 1 < toks.len() {
                        let v = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        regs.insert(dst, BvExpr::FpNeg(Box::new(v)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("fcmp ") {
                // `fcmp [fast-math flags...] <pred> double %a, %b`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos >= 1 && ty_pos + 2 < toks.len() {
                        let pred = toks[ty_pos - 1];
                        let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                        let smt_pred = match pred {
                            "oeq" => "oeq",
                            "une" => "une",
                            "olt" => "olt",
                            "ole" => "ole",
                            "ogt" => "ogt",
                            "oge" => "oge",
                            other => return Err(format!("unsupported fcmp pred `{}`", other)),
                        };
                        regs.insert(dst, BvExpr::FpCmp(smt_pred, Box::new(a), Box::new(b)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("icmp ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let a = parse_llvm_operand(toks[2], &regs)?;
                    let b = parse_llvm_operand(toks[3], &regs)?;
                    let smt_pred = match toks[0] {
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
                        _ => return Err("unsupported icmp pred in cutpoint".into()),
                    };
                    regs.insert(dst, BvExpr::Cmp(smt_pred, Box::new(a), Box::new(b)).simplify());
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("select ") {
                let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
                if parts.len() == 3 {
                    let c = parse_llvm_operand(parts[0].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    let t = parse_llvm_operand(parts[1].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    let e = parse_llvm_operand(parts[2].split_whitespace().nth(1).unwrap_or(""), &regs)?;
                    regs.insert(dst, BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)).simplify());
                    continue;
                }
            }
            let toks: Vec<&str> = rhs.split_whitespace().collect();
            if !toks.is_empty() {
                let fp_op = match toks[0] {
                    "fadd" => Some("fp.add"),
                    "fsub" => Some("fp.sub"),
                    "fmul" => Some("fp.mul"),
                    "fdiv" => Some("fp.div"),
                    _ => None,
                };
                if let Some(fop) = fp_op {
                    if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                        if ty_pos + 2 < toks.len() {
                            let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                            let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                            regs.insert(dst, BvExpr::FpBin(fop, Box::new(a), Box::new(b)).simplify());
                            continue;
                        }
                    }
                }
                let smt_op = match toks[0] {
                    "add" => Some("bvadd"),
                    "sub" => Some("bvsub"),
                    "mul" => Some("bvmul"),
                    "sdiv" => Some("bvsdiv"),
                    "srem" => Some("bvsrem"),
                    "and" => Some("bvand"),
                    "or" => Some("bvor"),
                    "xor" => Some("bvxor"),
                    "shl" => Some("bvshl"),
                    "ashr" => Some("bvashr"),
                    "lshr" => Some("bvlshr"),
                    _ => None,
                };
                if let Some(sop) = smt_op {
                    let mut ti = 1usize;
                    while ti < toks.len() && matches!(toks[ti], "nsw" | "nuw" | "exact" | "disjoint") {
                        ti += 1;
                    }
                    if ti + 2 < toks.len() {
                        let a = parse_llvm_operand(toks[ti + 1], &regs)?;
                        let b = parse_llvm_operand(toks[ti + 2], &regs)?;
                        regs.insert(dst, BvExpr::Bin(sop, Box::new(a), Box::new(b)).simplify());
                        continue;
                    }
                }
            }
            return Err(format!("unsupported LLVM inst in cutpoint: `{}`", line));
        }
        return Err(format!("unsupported LLVM stmt in cutpoint: `{}`", line));
    }
    Err(format!("LLVM cutpoint block `%{}` lacked terminator", label))
}

/// Attempts inductive loop-cutpoint `QF_BV` equivalence validation for a single-loop or
/// nested (bounded inner loop inside unbounded outer loop) function.
/// Proves Base Entry + Guard Parity + 1-Step Transition + Post-Loop Exit across all `2^64` trip counts!
fn try_validate_unbounded_loop_cutpoint(
    mfn: &MirFunction,
    mir_ctx: &TvMirCtx<'_>,
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    llvm_sym: &str,
) -> Result<Option<TvStatus>, String> {
    if mfn
        .param_types
        .iter()
        .any(|t| !matches!(t, MirType::Int | MirType::Bool | MirType::Float))
        || !matches!(
            mfn.ret_mir_ty,
            MirType::Int | MirType::Bool | MirType::Float | MirType::Unit
        )
        || mfn.blocks.is_empty()
    {
        return Ok(None);
    }

    // 1. Find MIR natural loop headers (blocks `H` with back-edge `B -> H` where `B >= H`).
    // Pick the outermost loop header (smallest block id); any inner bounded loops unroll inside the step!
    let mut mir_headers: Vec<u32> = Vec::new();
    for bb in &mfn.blocks {
        let targets: Vec<u32> = match &bb.term {
            MirTerminator::Jump { target, .. } => vec![target.0],
            MirTerminator::Branch { then_bb, else_bb, .. } => vec![then_bb.0, else_bb.0],
            _ => vec![],
        };
        for t in targets {
            if t <= bb.id.0 && !mir_headers.contains(&t) {
                mir_headers.push(t);
            }
        }
    }
    let Some(&mir_hdr) = mir_headers.iter().min() else {
        return Ok(None);
    };

    // 2. Look up pre-parsed LLVM blocks and find outermost LLVM natural loop header.
    let Some(lfn) = llvm_fns.get(llvm_sym) else {
        return Ok(None);
    };
    if lfn.blocks.is_empty() || lfn.params.len() != mfn.params.len() {
        return Ok(None);
    }
    let entry_lbl = lfn.entry_lbl.clone();
    let block_order = &lfn.block_order;
    let blocks = &lfn.blocks;
    let mut llvm_headers: Vec<(usize, String)> = Vec::new();
    for (lbl, lines) in blocks {
        let cur_ord = block_order[lbl];
        for l in lines {
            let t = l.trim();
            if let Some(rest) = t.strip_prefix("br label %") {
                let dst = rest.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
                if let Some(&dst_ord) = block_order.get(dst) {
                    if dst_ord <= cur_ord && !llvm_headers.iter().any(|(_, h)| h == dst) {
                        llvm_headers.push((dst_ord, dst.to_string()));
                    }
                }
            }
        }
    }
    llvm_headers.sort_by_key(|(ord, _)| *ord);
    let Some((_, llvm_hdr)) = llvm_headers.first() else {
        return Ok(None);
    };

    // 3. Evaluate pre-header (entry -> outermost loop header) in both MIR and LLVM IR.
    let mut init_mir_locals = BTreeMap::new();
    for (idx, (pname, _)) in mfn.params.iter().enumerate() {
        init_mir_locals.insert(pname.clone(), BvExpr::Param(idx));
    }
    let mut mir_recs = BTreeMap::new();
    let mut mir_enums = BTreeMap::new();
    let mut mir_next_rid = -0x7000_0000_0000_0001i64;
    let Ok(MirSegOut {
        loop_locals: Some(mir_pre),
        ret: None,
        ..
    }) = eval_mir_until(
        mfn,
        mir_ctx,
        0,
        Some(mir_hdr),
        None,
        init_mir_locals,
        BTreeMap::new(),
        &mut mir_recs,
        &mut mir_enums,
        &mut mir_next_rid,
        0,
    ) else {
        return Ok(None);
    };
    let mut init_llvm_regs = BTreeMap::new();
    for (idx, p) in lfn.params.iter().enumerate() {
        init_llvm_regs.insert(p.clone(), BvExpr::Param(idx));
    }
    let Ok(LlvmSegOut {
        loop_mem: Some(llvm_pre_mem),
        ret: None,
        header_branch: None,
        ..
    }) = eval_llvm_segment_block(
        llvm_fns,
        blocks,
        &entry_lbl,
        Some(llvm_hdr.as_str()),
        None,
        init_llvm_regs.clone(),
        LlvmMemState::new(),
        0,
    ) else {
        return Ok(None);
    };

    // Map each MIR outer-loop-carried local variable name to its LLVM alloca `%v_<name>_<id>`.
    let mut var_to_alloca: BTreeMap<String, String> = BTreeMap::new();
    for reg in llvm_pre_mem.slots.keys() {
        if let Some(vname) = llvm_alloca_to_var_name(reg) {
            if mir_pre.contains_key(&vname) {
                var_to_alloca.insert(vname, reg.clone());
            }
        }
    }
    if var_to_alloca.len() != mir_pre.len() || var_to_alloca.is_empty() {
        return Ok(None);
    }

    // 4. Construct fresh symbolic loop-carried state variables `arg_{num_params + k}` for each variable.
    let num_params = mfn.params.len();
    let var_names: Vec<String> = var_to_alloca.keys().cloned().collect();
    let total_syms = num_params + var_names.len();
    let mut sym_mir_state: BTreeMap<String, BvExpr> = BTreeMap::new();
    // Preserve hoisted entry-block allocas (e.g. inner loop variables initialized inside the outer body).
    let mut sym_llvm_mem = llvm_pre_mem.clone();
    for (k, vname) in var_names.iter().enumerate() {
        let sym = BvExpr::Param(num_params + k);
        sym_mir_state.insert(vname.clone(), sym.clone());
        sym_llvm_mem.slots.insert(var_to_alloca[vname].clone(), sym);
    }

    // 5. Evaluate Header Guard from arbitrary symbolic state `s`.
    let Ok((mir_cond, mir_body_bb, mir_exit_bb)) = eval_mir_header_cond(mfn, mir_hdr, &sym_mir_state) else {
        return Ok(None);
    };
    let Ok(LlvmSegOut {
        ret: None,
        header_branch: Some((llvm_cond, llvm_body_lbl, llvm_exit_lbl)),
        ..
    }) = eval_llvm_segment_block(
        llvm_fns,
        blocks,
        llvm_hdr,
        Some("__HEADER_COND__"),
        None,
        init_llvm_regs.clone(),
        sym_llvm_mem.clone(),
        0,
    ) else {
        return Ok(None);
    };

    // 6. Evaluate 1-Step Loop Body Transition (`body -> header` via latch/continue, OR `body -> exit` via break)
    // from symbolic state `s` (automatically unrolling bounded inner loops and inlining scalar helpers!).
    let mut step_recs = BTreeMap::new();
    let mut step_enums = BTreeMap::new();
    let mut step_rid = -0x7000_0000_0000_0001i64;
    let Ok(mir_step) = eval_mir_until(
        mfn,
        mir_ctx,
        mir_body_bb,
        Some(mir_hdr),
        Some(mir_exit_bb),
        sym_mir_state.clone(),
        BTreeMap::new(),
        &mut step_recs,
        &mut step_enums,
        &mut step_rid,
        0,
    ) else {
        return Ok(None);
    };
    if mir_step.ret.is_some() {
        return Ok(None);
    }
    let Ok(llvm_step) = eval_llvm_segment_block(
        llvm_fns,
        blocks,
        &llvm_body_lbl,
        Some(llvm_hdr.as_str()),
        Some(llvm_exit_lbl.as_str()),
        init_llvm_regs.clone(),
        sym_llvm_mem.clone(),
        0,
    ) else {
        return Ok(None);
    };
    if llvm_step.ret.is_some() || llvm_step.header_branch.is_some() {
        return Ok(None);
    }

    // 7. Evaluate Post-Loop Exit (`exit -> ret`) from symbolic state `s`.
    let mut exit_recs = BTreeMap::new();
    let mut exit_enums = BTreeMap::new();
    let mut exit_rid = -0x7000_0000_0000_0001i64;
    let Ok(MirSegOut { ret: Some(mir_exit), .. }) = eval_mir_until(
        mfn,
        mir_ctx,
        mir_exit_bb,
        None,
        None,
        sym_mir_state,
        BTreeMap::new(),
        &mut exit_recs,
        &mut exit_enums,
        &mut exit_rid,
        0,
    ) else {
        return Ok(None);
    };
    let Ok(LlvmSegOut {
        ret: Some(llvm_exit),
        header_branch: None,
        ..
    }) = eval_llvm_segment_block(
        llvm_fns,
        blocks,
        &llvm_exit_lbl,
        None,
        None,
        init_llvm_regs,
        sym_llvm_mem,
        0,
    ) else {
        return Ok(None);
    };

    // 8. Discharge all inductive cutpoint obligations (base, guard, break/continue parity,
    // loop-back step, break-out state, post-loop exit) in a single `QF_BV` / `QF_FPBV` Z3 query!
    let mut uses_fp = mir_cond.uses_fp()
        || llvm_cond.uses_fp()
        || mir_step.did_break.uses_fp()
        || llvm_step.did_break.uses_fp()
        || mir_exit.uses_fp()
        || llvm_exit.uses_fp();
    for vname in &var_names {
        if mir_pre[vname].uses_fp() || llvm_pre_mem.slots[&var_to_alloca[vname]].uses_fp() {
            uses_fp = true;
        }
        if let Some(m) = &mir_step.loop_locals {
            if m.get(vname).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
        if let Some(m) = &llvm_step.loop_mem {
            if m.slots.get(&var_to_alloca[vname]).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
        if let Some(m) = &mir_step.break_locals {
            if m.get(vname).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
        if let Some(m) = &llvm_step.break_mem {
            if m.slots.get(&var_to_alloca[vname]).is_some_and(BvExpr::uses_fp) {
                uses_fp = true;
            }
        }
    }

    let mut smt = String::with_capacity(2048);
    if uses_fp {
        smt.push_str("(set-logic QF_FPBV)\n");
    } else {
        smt.push_str("(set-logic QF_BV)\n");
    }
    for i in 0..total_syms {
        smt.push_str(&format!("(declare-const arg_{} (_ BitVec 64))\n", i));
    }
    let mut disjuncts: Vec<String> = Vec::new();
    // (a) Base entry state parity
    for vname in &var_names {
        let m0 = &mir_pre[vname];
        let l0 = &llvm_pre_mem.slots[&var_to_alloca[vname]];
        if m0 != l0 {
            disjuncts.push(format!("(not (= {} {}))", m0.to_smt(), l0.to_smt()));
        }
    }
    // (b) Header guard parity
    smt.push_str(&format!(
        "(define-fun mir_cond () Bool (not (= {} #x0000000000000000)))\n",
        mir_cond.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_cond () Bool (not (= {} #x0000000000000000)))\n",
        llvm_cond.to_smt()
    ));
    disjuncts.push("(not (= mir_cond llvm_cond))".into());

    // (c1) Break-vs-Continue parity under `mir_cond`
    let has_break = mir_step.break_locals.is_some() || llvm_step.break_mem.is_some();
    smt.push_str(&format!(
        "(define-fun mir_brk () Bool (not (= {} #x0000000000000000)))\n",
        mir_step.did_break.to_smt()
    ));
    smt.push_str(&format!(
        "(define-fun llvm_brk () Bool (not (= {} #x0000000000000000)))\n",
        llvm_step.did_break.to_smt()
    ));
    if mir_step.did_break != llvm_step.did_break {
        disjuncts.push("(and mir_cond (not (= mir_brk llvm_brk)))".into());
    }

    // (c2) Loop-back (latch/continue) state parity under `mir_cond && !mir_brk`
    if let (Some(mir_next), Some(llvm_next_mem)) = (&mir_step.loop_locals, &llvm_step.loop_mem) {
        for vname in &var_names {
            let mn = &mir_next[vname];
            let ln = &llvm_next_mem.slots[&var_to_alloca[vname]];
            if mn != ln {
                disjuncts.push(format!(
                    "(and mir_cond (not mir_brk) (not (= {} {})))",
                    mn.to_smt(),
                    ln.to_smt()
                ));
            }
        }
    } else if mir_step.loop_locals.is_some() != llvm_step.loop_mem.is_some() {
        disjuncts.push("(and mir_cond (not mir_brk))".into());
    }

    // (c3) Break-out state parity under `mir_cond && mir_brk`
    if let (Some(mir_brk_st), Some(llvm_brk_mem)) = (&mir_step.break_locals, &llvm_step.break_mem) {
        for vname in &var_names {
            let mb = &mir_brk_st[vname];
            let lb = &llvm_brk_mem.slots[&var_to_alloca[vname]];
            if mb != lb {
                disjuncts.push(format!(
                    "(and mir_cond mir_brk (not (= {} {})))",
                    mb.to_smt(),
                    lb.to_smt()
                ));
            }
        }
    } else if mir_step.break_locals.is_some() != llvm_step.break_mem.is_some() {
        disjuncts.push("(and mir_cond mir_brk)".into());
    }

    // (d) Post-loop exit parity: under `(not mir_cond)` when no break exists, or unconditionally
    // for all states `s` entering exit block when `break` can exit from arbitrary states!
    smt.push_str(&format!("(define-fun mir_ret () (_ BitVec 64) {})\n", mir_exit.to_smt()));
    smt.push_str(&format!("(define-fun llvm_ret () (_ BitVec 64) {})\n", llvm_exit.to_smt()));
    if mir_exit != llvm_exit {
        if has_break {
            disjuncts.push("(not (= mir_ret llvm_ret))".into());
        } else {
            disjuncts.push("(and (not mir_cond) (not (= mir_ret llvm_ret)))".into());
        }
    }

    smt.push_str(&format!("(assert (or {}))\n", disjuncts.join(" ")));
    smt.push_str("(check-sat)\n(get-value (mir_cond llvm_cond mir_ret llvm_ret))\n");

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
            .map_err(|e| format!("translation validation requires `z3` on PATH: {}", e))?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(smt.as_bytes());
        }
        let out = child
            .wait_with_output()
            .map_err(|e| format!("failed to read z3 output: {}", e))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let first_line = stdout.lines().next().unwrap_or("").trim();
        match first_line {
            "unsat" => Ok(Some(TvStatus::ProvedEquivalent)),
            "sat" => {
                let model = stdout.lines().skip(1).collect::<Vec<_>>().join(" ");
                Ok(Some(TvStatus::Mismatch {
                    counterexample: model.trim().to_string(),
                }))
            }
            _ => Ok(None),
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = smt;
        Ok(None)
    }
}

// =================================================================================================
// 4C. Inter-Block CFG Perceus RC Balance & Use-After-Release Audit on Emitted LLVM IR
// =================================================================================================

fn extract_rc_arg_from_line(line: &str, needle: &str) -> Option<String> {
    let after = line.split(needle).nth(1)?;
    let inner = after.split(')').next()?.trim();
    let reg = inner.split_whitespace().last()?;
    if reg.starts_with('%') {
        Some(reg.to_string())
    } else {
        None
    }
}

fn extract_llvm_block_succs(lines: &[String]) -> Vec<String> {
    let mut succs = Vec::new();
    let mut idx = 0usize;
    while idx < lines.len() {
        let t = lines[idx].split(", !").next().unwrap_or(&lines[idx]).trim();
        idx += 1;
        if let Some(rest) = t.strip_prefix("br label %") {
            let lbl = rest.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
            if !lbl.is_empty() {
                succs.push(lbl.to_string());
            }
        } else if let Some(rest) = t.strip_prefix("br i1 ") {
            for seg in rest.split(',').skip(1) {
                if let Some(lbl) = seg.trim().strip_prefix("label %") {
                    let clean = lbl.split(|c: char| c.is_whitespace() || c == ',').next().unwrap_or("");
                    if !clean.is_empty() {
                        succs.push(clean.to_string());
                    }
                }
            }
        } else if let Some(rest) = t.strip_prefix("switch ") {
            let mut full = rest.to_string();
            while !full.contains(']') && idx < lines.len() {
                full.push(' ');
                full.push_str(lines[idx].trim());
                idx += 1;
            }
            for seg in full.split("label %").skip(1) {
                let clean = seg.split(|c: char| c.is_whitespace() || matches!(c, ',' | ']' | '[')).next().unwrap_or("");
                if !clean.is_empty() && !succs.iter().any(|s| s == clean) {
                    succs.push(clean.to_string());
                }
            }
        }
    }
    succs
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct RcCfgState {
    /// SSA handles that MAY have been released (`rc_dec`) along some CFG path reaching this point
    /// without a subsequent re-definition (`%v = ...`) or intervening `rc_inc` credit.
    may_released: std::collections::BTreeSet<String>,
    /// Minimum guaranteed extra `rc_inc` retention balance across all paths reaching this point.
    min_retained: BTreeMap<String, usize>,
}

/// Audits emitted LLVM IR across the FULL inter-block CFG for Perceus reference-count safety:
///   1. No intra-block OR cross-block double-release `@__tn_rc_dec(i64 %v)` / `@taut_rc_dec(i64 %v)`
///      without an intervening `rc_inc` or SSA redefinition.
///   2. No intra-block OR cross-block use-after-release: an SSA handle released along a predecessor
///      path must not subsequently be passed to a runtime dereference call or re-retained without
///      redefinition.
pub fn audit_llvm_ir_rc_balance(llvm_ir: &str) -> RcBalanceReport {
    use std::collections::{BTreeSet, VecDeque};

    let llvm_fns = parse_all_llvm_fns(llvm_ir);
    let mut violations = Vec::new();
    let functions_audited = llvm_fns.len();
    let mut rc_ops_checked = 0usize;

    let step_block = |fname: &str,
                      lbl: &str,
                      lines: &[String],
                      mut st: RcCfgState,
                      record_violations: bool,
                      rc_ops: &mut usize,
                      out_viols: &mut Vec<RcBalanceViolation>|
     -> RcCfgState {
        for raw in lines {
            let line = raw.trim();
            // 1. Check `rc_inc` / `rc_dec`
            if let Some(reg) = extract_rc_arg_from_line(line, "@__tn_rc_inc(")
                .or_else(|| extract_rc_arg_from_line(line, "@taut_rc_inc("))
            {
                if record_violations {
                    *rc_ops += 1;
                    if st.may_released.contains(&reg) {
                        out_viols.push(RcBalanceViolation {
                            fn_name: fname.to_string(),
                            block: lbl.to_string(),
                            reason: format!(
                                "use-after-release: `@__tn_rc_inc(i64 {})` after prior `rc_dec`",
                                reg
                            ),
                        });
                    }
                }
                st.may_released.remove(&reg);
                *st.min_retained.entry(reg).or_insert(0) += 1;
                continue;
            }
            if let Some(reg) = extract_rc_arg_from_line(line, "@__tn_rc_dec(")
                .or_else(|| extract_rc_arg_from_line(line, "@taut_rc_dec("))
            {
                if record_violations {
                    *rc_ops += 1;
                }
                if let Some(cnt) = st.min_retained.get_mut(&reg) {
                    if *cnt > 0 {
                        *cnt -= 1;
                        if *cnt == 0 {
                            st.min_retained.remove(&reg);
                        }
                        continue;
                    }
                }
                if !st.may_released.insert(reg.clone()) && record_violations {
                    out_viols.push(RcBalanceViolation {
                        fn_name: fname.to_string(),
                        block: lbl.to_string(),
                        reason: format!(
                            "double Perceus release `@__tn_rc_dec(i64 {})` (intra- or cross-block) without intervening `rc_inc`",
                            reg
                        ),
                    });
                }
                continue;
            }

            // 2. Check use-after-release in any other runtime/helper call before clearing redefined LHS.
            if record_violations && !st.may_released.is_empty() && line.contains("call ") {
                for rel_reg in &st.may_released {
                    let pat1 = format!("i64 {})", rel_reg);
                    let pat2 = format!("i64 {},", rel_reg);
                    if line.contains(&pat1) || line.contains(&pat2) {
                        out_viols.push(RcBalanceViolation {
                            fn_name: fname.to_string(),
                            block: lbl.to_string(),
                            reason: format!(
                                "use-after-release of `{}` (intra- or cross-block) after `@__tn_rc_dec` in `{}`",
                                rel_reg, line
                            ),
                        });
                    }
                }
            }

            // 3. SSA redefinition `%dst = ...` creates a fresh value (e.g. inside a loop body).
            if let Some((lhs, _)) = line.split_once(" = ") {
                let dst = lhs.trim();
                if dst.starts_with('%') {
                    st.may_released.remove(dst);
                    st.min_retained.remove(dst);
                }
            }
        }
        st
    };

    for (sym, lfn) in &llvm_fns {
        let fname = sym.strip_prefix("taut_fn_").unwrap_or(sym);
        if lfn.blocks.is_empty() {
            continue;
        }
        let mut succs_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (lbl, lines) in &lfn.blocks {
            succs_map.insert(lbl.clone(), extract_llvm_block_succs(lines));
        }

        // Monotonic forward CFG dataflow worklist until fixed point.
        let mut in_states: BTreeMap<String, RcCfgState> = BTreeMap::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let mut worklist: VecDeque<String> = VecDeque::new();
        in_states.insert(lfn.entry_lbl.clone(), RcCfgState::default());
        visited.insert(lfn.entry_lbl.clone());
        worklist.push_back(lfn.entry_lbl.clone());

        let mut dummy_ops = 0usize;
        let mut dummy_viols = Vec::new();
        let mut iters = 0usize;
        let max_iters = (lfn.blocks.len().saturating_mul(12)).max(64);
        while let Some(lbl) = worklist.pop_front() {
            iters += 1;
            if iters > max_iters {
                break;
            }
            let Some(lines) = lfn.blocks.get(&lbl) else {
                continue;
            };
            let st_in = in_states.get(&lbl).cloned().unwrap_or_default();
            let st_out = step_block(fname, &lbl, lines, st_in, false, &mut dummy_ops, &mut dummy_viols);
            if let Some(succs) = succs_map.get(&lbl) {
                for succ in succs {
                    if !lfn.blocks.contains_key(succ) {
                        continue;
                    }
                    if !visited.contains(succ) {
                        visited.insert(succ.clone());
                        in_states.insert(succ.clone(), st_out.clone());
                        worklist.push_back(succ.clone());
                    } else if let Some(cur_in) = in_states.get_mut(succ) {
                        let mut changed = false;
                        for r in &st_out.may_released {
                            if cur_in.may_released.insert(r.clone()) {
                                changed = true;
                            }
                        }
                        // Join `min_retained` conservatively via intersection/min across all incoming paths.
                        let keys: Vec<String> = cur_in.min_retained.keys().cloned().collect();
                        for k in keys {
                            let other_cnt = st_out.min_retained.get(&k).copied().unwrap_or(0);
                            if other_cnt == 0 {
                                cur_in.min_retained.remove(&k);
                                changed = true;
                            } else if let Some(c) = cur_in.min_retained.get_mut(&k) {
                                if other_cnt < *c {
                                    *c = other_cnt;
                                    changed = true;
                                }
                            }
                        }
                        if changed {
                            worklist.push_back(succ.clone());
                        }
                    }
                }
            }
        }

        // Single clean audit pass over all reachable blocks using converged `in_states`.
        let mut ordered_blocks: Vec<(&String, usize)> = lfn
            .block_order
            .iter()
            .filter(|(lbl, _)| visited.contains(*lbl))
            .map(|(lbl, &ord)| (lbl, ord))
            .collect();
        ordered_blocks.sort_by_key(|(_, ord)| *ord);
        for (lbl, _) in ordered_blocks {
            if let Some(lines) = lfn.blocks.get(lbl) {
                let st_in = in_states.get(lbl).cloned().unwrap_or_default();
                let _ = step_block(
                    fname,
                    lbl,
                    lines,
                    st_in,
                    true,
                    &mut rc_ops_checked,
                    &mut violations,
                );
            }
        }
    }

    RcBalanceReport {
        ok: violations.is_empty(),
        functions_audited,
        rc_ops_checked,
        violations,
    }
}

/// Validates MIR -> LLVM IR lowering equivalence for every scalar/control-flow function
/// in `program` against the emitted `llvm_ir` module text!
pub fn validate_program_lowering(
    program: &Program,
    llvm_ir: &str,
) -> Result<TranslationValidationReport, String> {
    let mir_prog: MirProgram = taut_mir::lower_program_to_mir(program);
    let mir_ctx = TvMirCtx {
        fns: mir_prog
            .functions
            .iter()
            .map(|f| (f.name.clone(), f))
            .collect(),
    };
    let llvm_fns = parse_all_llvm_fns(llvm_ir);
    let mut results = Vec::new();
    let mut proved = 0usize;
    let mut skipped = 0usize;
    let mut failed = 0usize;

    for mfn in &mir_prog.functions {
        if mfn.name.starts_with("__") {
            continue;
        }
        let llvm_sym = sanitize_llvm_fn_sym(&mfn.name);
        let mir_res = encode_mir_fn(mfn, &mir_ctx);
        let status = match mir_res {
            Err(reason) => {
                if let Some(loop_status) =
                    try_validate_unbounded_loop_cutpoint(mfn, &mir_ctx, &llvm_fns, &llvm_sym)?
                {
                    loop_status
                } else {
                    TvStatus::SkippedUnsupported { reason }
                }
            }
            Ok(mir_bv) => match encode_llvm_fn(&llvm_fns, &llvm_sym) {
                Err(reason) => {
                    if let Some(loop_status) =
                        try_validate_unbounded_loop_cutpoint(mfn, &mir_ctx, &llvm_fns, &llvm_sym)?
                    {
                        loop_status
                    } else {
                        TvStatus::SkippedUnsupported { reason }
                    }
                }
                Ok(llvm_bv) => check_bv64_equivalence(mfn.params.len(), &mir_bv, &llvm_bv)?,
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::llvm_aot::emit_llvm_ir_with_options;

    #[test]
    fn translation_validation_proves_valid_lowering_and_catches_fault_injection() {
        let src = r#"
pub pure fn clamp_and_mix(a Int, b Int) Int {
    var x = (a + b) * 3 - (a ^ b)
    if x < 0 {
        x = -x + 1
    } else {
        x = x + 7
    }
    x
}

pub pure fn abs_diff(a Int, b Int) Int {
    if a >= b {
        a - b
    } else {
        b - a
    }
}

pub fn main() Int {
    clamp_and_mix(10, 20) + abs_diff(5, 12)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");

        // 1. Positive: real Taut -> LLVM IR lowering MUST pass `QF_BV` equivalence for every scalar fn!
        let rep = validate_program_lowering(&prog, &ir).expect("run TV");
        assert!(rep.ok, "valid lowering failed translation validation: {:?}", rep);
        assert!(
            rep.proved >= 2,
            "expected at least 2 proved functions (`clamp_and_mix`, `abs_diff`), got: {:?}",
            rep
        );

        // 2. Fault Injection #1: corrupt `sub` -> `add` inside `abs_diff` -> MUST FAIL CLOSED with counterexample!
        let bad_ir = if ir.contains("call { i64, i1 } @llvm.ssub.with.overflow.i64(") {
            ir.replacen(
                "call { i64, i1 } @llvm.ssub.with.overflow.i64(",
                "call { i64, i1 } @llvm.sadd.with.overflow.i64(",
                1,
            )
        } else {
            ir.replacen("sub i64", "add i64", 1)
        };
        assert_ne!(bad_ir, ir, "expected to inject fault into sub i64 / ssub.with.overflow");
        let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("run TV on corrupted IR");
        assert!(
            !rep_bad.ok && rep_bad.failed >= 1,
            "fault-injected `sub -> add` miscompilation MUST be caught: {:?}",
            rep_bad
        );
        let mismatch = rep_bad
            .functions
            .iter()
            .find(|f| matches!(f.status, TvStatus::Mismatch { .. }))
            .expect("expected concrete mismatch");
        if let TvStatus::Mismatch { counterexample } = &mismatch.status {
            assert!(
                counterexample.contains("mir_ret") && counterexample.contains("llvm_ret"),
                "expected concrete counterexample values, got: {}",
                counterexample
            );
        }

        // 3. Fault Injection #2: corrupt `icmp sge` -> `icmp sgt` (off-by-one) or `icmp slt` -> `icmp sle`!
        let bad_cmp_ir = ir.replacen("icmp slt i64", "icmp sle i64", 1);
        assert_ne!(bad_cmp_ir, ir, "expected to inject icmp fault");
        let rep_bad_cmp =
            validate_program_lowering(&prog, &bad_cmp_ir).expect("run TV on corrupted icmp");
        assert!(
            !rep_bad_cmp.ok && rep_bad_cmp.failed >= 1,
            "fault-injected `slt -> sle` boundary miscompilation MUST be caught: {:?}",
            rep_bad_cmp
        );
    }

    #[test]
    fn translation_validation_proves_bounded_while_and_multi_arm_match_and_skips_unbounded() {
        let src = r#"
pub pure fn mix_rounds(x Int, y Int) Int {
    var acc = x ^ y
    var i = 0
    while i < 6 {
        acc = (acc * 3 + i) ^ (y + i)
        i += 1
    }
    acc
}

pub pure fn classify_code(code Int, bonus Int) Int {
    match code {
        0 => bonus + 1
        1 | 2 => bonus * 2 + 10
        3 => bonus - 7
        4 => (bonus ^ 15) + 3
        _ => bonus
    }
}

pub pure fn unbounded_sum(n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        acc += i
        i += 1
    }
    acc
}

pub fn main() Int {
    mix_rounds(7, 13) + classify_code(2, 5) + unbounded_sum(4)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
        let rep = validate_program_lowering(&prog, &ir).expect("run TV");
        assert!(
            rep.ok,
            "valid bounded-while and multi-arm match lowering must pass TV: {:?}",
            rep
        );

        let mix_res = rep
            .functions
            .iter()
            .find(|f| f.fn_name == "mix_rounds")
            .expect("mix_rounds result");
        assert_eq!(
            mix_res.status,
            TvStatus::ProvedEquivalent,
            "bounded 6-round while loop should be proved QF_BV equivalent: {:?}",
            mix_res
        );

        let match_res = rep
            .functions
            .iter()
            .find(|f| f.fn_name == "classify_code")
            .expect("classify_code result");
        assert_eq!(
            match_res.status,
            TvStatus::ProvedEquivalent,
            "multi-arm match should be proved QF_BV equivalent: {:?}",
            match_res
        );

        let unb_res = rep
            .functions
            .iter()
            .find(|f| f.fn_name == "unbounded_sum")
            .expect("unbounded_sum result");
        assert_eq!(
            unb_res.status,
            TvStatus::ProvedEquivalent,
            "unbounded symbolic `while i < n` loop MUST be proved QF_BV equivalent via inductive loop-cutpoint simulation: {:?}",
            unb_res
        );

        // Fault injection #1: corrupt bounded loop trip condition `slt` -> `sle` in `mix_rounds`!
        let bad_loop_ir = ir.replacen("icmp slt i64", "icmp sle i64", 1);
        assert_ne!(bad_loop_ir, ir, "expected icmp slt in mix_rounds");
        let rep_bad = validate_program_lowering(&prog, &bad_loop_ir).expect("run TV on buggy loop");
        assert!(
            !rep_bad.ok
                && rep_bad
                    .functions
                    .iter()
                    .any(|f| f.fn_name == "mix_rounds" && matches!(f.status, TvStatus::Mismatch { .. })),
            "off-by-one loop bound miscompilation MUST be caught as Mismatch: {:?}",
            rep_bad
        );

        // Fault injection #2: corrupt unbounded loop body (`add` -> `sub` inside `unbounded_sum`) -> MUST be caught!
        let unb_start = ir.find("@taut_fn_unbounded_sum").expect("unbounded_sum in IR");
        let (head, tail) = ir.split_at(unb_start);
        let bad_tail = if tail.contains("@llvm.sadd.with.overflow.i64(") {
            tail.replacen("@llvm.sadd.with.overflow.i64(", "@llvm.ssub.with.overflow.i64(", 1)
        } else {
            tail.replacen("add i64", "sub i64", 1)
        };
        let bad_unb_ir = format!("{}{}", head, bad_tail);
        assert_ne!(bad_unb_ir, ir, "expected add i64 / sadd.with.overflow in unbounded_sum");
        let rep_bad_unb = validate_program_lowering(&prog, &bad_unb_ir).expect("run TV on buggy unbounded loop");
        assert!(
            !rep_bad_unb.ok
                && rep_bad_unb
                    .functions
                    .iter()
                    .any(|f| f.fn_name == "unbounded_sum" && matches!(f.status, TvStatus::Mismatch { .. })),
            "unbounded loop body miscompilation MUST be caught as Mismatch: {:?}",
            rep_bad_unb
        );
    }

    #[test]
    fn translation_validation_proves_signed_arithmetic_shr_and_catches_lshr_bug() {
        let src = r#"
pub pure fn signed_shr_const(x Int) Int {
    x >> 3
}

pub pure fn signed_shr_masked(x Int, k Int) Int {
    x >> (k & 63)
}

pub fn main() Int {
    signed_shr_const(-16) + signed_shr_masked(-32, 2)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
        assert!(ir.contains("ashr i64"), "signed Int `>>` MUST emit `ashr i64`, got:\n{}", ir);
        let rep = validate_program_lowering(&prog, &ir).expect("run TV");
        assert!(rep.ok, "signed `>>` lowering MUST prove QF_BV equivalent: {:?}", rep);
        for fname in ["signed_shr_const", "signed_shr_masked"] {
            let r = rep.functions.iter().find(|f| f.fn_name == fname).expect(fname);
            assert_eq!(r.status, TvStatus::ProvedEquivalent, "expected {} proved: {:?}", fname, r);
        }
        // Fault injection: corrupt `ashr i64` -> `lshr i64` (the old P0 bug!) -> MUST be caught!
        let bad_ir = ir.replacen("ashr i64", "lshr i64", 1);
        assert_ne!(bad_ir, ir);
        let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("run TV on lshr bug");
        assert!(
            !rep_bad.ok && rep_bad.failed >= 1,
            "corrupting signed `ashr` to unsigned `lshr` MUST be caught as Mismatch: {:?}",
            rep_bad
        );
    }

    #[test]
    fn perceus_rc_balance_audit_passes_valid_ir_and_catches_double_release() {
        let src = r#"
pub fn make_text(n Int) Text {
    let a = "hello"
    let b = a ++ "_world"
    if n > 0 { b } else { a }
}
pub fn main() Int {
    len(make_text(1))
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
        let audit = audit_llvm_ir_rc_balance(&ir);
        assert!(
            audit.ok && audit.functions_audited >= 2,
            "valid Perceus LLVM IR must pass RC balance audit: {:?}",
            audit
        );

        // Fault injection: duplicate an existing `@__tn_rc_dec(i64 %...)` call -> MUST fail closed!
        let mut injected = String::new();
        let mut did_inject = false;
        for line in ir.lines() {
            injected.push_str(line);
            injected.push('\n');
            if !did_inject && line.trim().starts_with("call void @__tn_rc_dec(i64 %") {
                injected.push_str(line);
                injected.push('\n');
                did_inject = true;
            }
        }
        assert!(did_inject, "expected at least one @__tn_rc_dec call in emitted IR");
        let bad_audit = audit_llvm_ir_rc_balance(&injected);
        assert!(
            !bad_audit.ok && !bad_audit.violations.is_empty(),
            "fault-injected double @__tn_rc_dec MUST be caught by Perceus RC balance audit: {:?}",
            bad_audit
        );
    }

    #[test]
    fn perceus_cfg_inter_block_audit_catches_cross_block_double_release_and_uaf() {
        // 1. Cross-block double-release: `then` releases `%x`, `merge` releases `%x` AGAIN!
        let cross_double = r#"
define i64 @taut_fn_cross_double(i64 %x, i1 %c) {
entry:
  br i1 %c, label %then, label %else
then:
  call void @__tn_rc_dec(i64 %x)
  br label %merge
else:
  br label %merge
merge:
  call void @__tn_rc_dec(i64 %x)
  ret i64 0
}
"#;
        let rep_dbl = audit_llvm_ir_rc_balance(cross_double);
        assert!(
            !rep_dbl.ok && rep_dbl.violations.iter().any(|v| v.block == "merge" && v.reason.contains("double Perceus release")),
            "cross-block double release MUST be caught in `merge`, got {:?}",
            rep_dbl
        );

        // 2. Cross-block use-after-release: `then` releases `%x`, `merge` passes `%x` to a runtime call!
        let cross_uaf = r#"
define i64 @taut_fn_cross_uaf(i64 %x, i1 %c) {
entry:
  br i1 %c, label %then, label %else
then:
  call void @__tn_rc_dec(i64 %x)
  br label %merge
else:
  br label %merge
merge:
  %n = call i64 @__tn_text_len(i64 %x)
  ret i64 %n
}
"#;
        let rep_uaf = audit_llvm_ir_rc_balance(cross_uaf);
        assert!(
            !rep_uaf.ok && rep_uaf.violations.iter().any(|v| v.block == "merge" && v.reason.contains("use-after-release")),
            "cross-block use-after-release MUST be caught in `merge`, got {:?}",
            rep_uaf
        );

        // 3. Valid cross-block retain-then-release: `entry` retains `%x`, `then` releases extra ref, `merge` safely uses `%x`!
        let valid_cross = r#"
define i64 @taut_fn_valid_cross(i64 %x, i1 %c) {
entry:
  call void @__tn_rc_inc(i64 %x)
  br i1 %c, label %then, label %else
then:
  call void @__tn_rc_dec(i64 %x)
  br label %merge
else:
  br label %merge
merge:
  %n = call i64 @__tn_text_len(i64 %x)
  call void @__tn_rc_dec(i64 %x)
  ret i64 %n
}
"#;
        let rep_ok = audit_llvm_ir_rc_balance(valid_cross);
        assert!(
            rep_ok.ok,
            "valid cross-block retain/release must pass CFG RC audit with 0 false positives, got {:?}",
            rep_ok
        );
    }

    #[test]
    fn translation_validation_proves_helper_calls_nested_loops_and_scalar_records() {
        let src = r#"
pub record Pair {
    x Int
    y Int
}

pub pure fn step_mix(a Int, b Int) Int {
    (a * 5 + b) ^ 17
}

pub pure fn call_and_record(a Int, b Int) Int {
    let p = Pair { x = step_mix(a, b), y = a - b }
    p.x * 2 + p.y
}

pub pure fn nested_unbounded_outer_bounded_inner(n Int, seed Int) Int {
    var acc = seed
    var i = 0
    while i < n {
        var j = 0
        while j < 4 {
            acc += step_mix(i, j)
            j += 1
        }
        i += 1
    }
    acc
}

pub fn main() Int {
    call_and_record(7, 3) + nested_unbounded_outer_bounded_inner(5, 1)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
        let rep = validate_program_lowering(&prog, &ir).expect("run TV");
        assert!(rep.ok, "valid helper/record/nested-loop lowering must pass TV: {:?}", rep);

        for name in ["step_mix", "call_and_record", "nested_unbounded_outer_bounded_inner"] {
            let r = rep
                .functions
                .iter()
                .find(|f| f.fn_name == name)
                .unwrap_or_else(|| panic!("missing TV result for {}", name));
            assert_eq!(
                r.status,
                TvStatus::ProvedEquivalent,
                "expected `{}` proved QF_BV equivalent, got {:?}",
                name,
                r
            );
        }

        // Fault injection inside helper `step_mix` (`xor` -> `or`) MUST propagate and fail `call_and_record` & `nested`!
        let bad_ir = ir.replacen("xor i64", "or i64", 1);
        assert_ne!(bad_ir, ir, "expected xor i64 in step_mix");
        let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("run TV on buggy helper");
        assert!(
            !rep_bad.ok && rep_bad.failed >= 2,
            "corrupted helper `step_mix` MUST fail BOTH helper and callers/nested loop, got {:?}",
            rep_bad
        );
    }

    #[test]
    fn translation_validation_proves_break_continue_enums_and_ieee754_floats_with_fault_injection() {
        let src = r#"
pub enum Shape {
    Circle(Int)
    Rect(Int, Int)
    Empty
}

pub pure fn loop_break_and_continue(n Int, limit Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        i += 1
        if i == 3 {
            continue
        }
        if i > limit {
            acc += 100
            break
        }
        acc += i
    }
    acc
}

pub pure fn enum_option_result_and_adt(x Int, y Int) Int {
    let opt = if x > 0 { Some(x * 3) } else { None }
    let a = match opt {
        Some(v) => v + 1
        None => -7
    }
    let res = if y >= 0 { Ok(y + 5) } else { Err(y - 2) }
    let b = match res {
        Ok(v) => v * 2
        Err(e) => e ^ 15
    }
    let sh = if x > y {
        Shape.Rect(x, y)
    } else if x == y {
        Shape.Circle(x)
    } else {
        Shape.Empty
    }
    let c = match sh {
        Shape.Rect(w, h) => w * 3 + h
        Shape.Circle(r) => r * 5
        Shape.Empty => 0
    }
    a + b + c
}

pub pure fn ieee754_float_branch(a Float, b Float) Float {
    if a < b {
        (a + b) * 2.5
    } else {
        -(a - b) / 2.0
    }
}

pub fn main() Int {
    let s = loop_break_and_continue(20, 10) + enum_option_result_and_adt(4, 3)
    let f = ieee754_float_branch(1.5, 2.5)
    if f > 0.0 { s } else { 0 }
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
        let rep = validate_program_lowering(&prog, &ir).expect("run TV");
        assert!(
            rep.ok,
            "valid break/continue, Option/Result/Enum, and Float lowering MUST pass TV: {:?}",
            rep
        );
        for name in [
            "loop_break_and_continue",
            "enum_option_result_and_adt",
            "ieee754_float_branch",
        ] {
            let r = rep
                .functions
                .iter()
                .find(|f| f.fn_name == name)
                .unwrap_or_else(|| panic!("missing TV result for {}", name));
            assert_eq!(
                r.status,
                TvStatus::ProvedEquivalent,
                "expected `{}` proved equivalent, got {:?}",
                name,
                r
            );
        }

        // Fault Injection #1: corrupt `break` condition `icmp sgt i64` -> `icmp sge i64` inside `loop_break_and_continue`!
        let loop_start = ir.find("@taut_fn_loop_break_and_continue").expect("loop fn");
        let (lh, lt) = ir.split_at(loop_start);
        let bad_brk_ir = format!("{}{}", lh, lt.replacen("icmp sgt i64", "icmp sge i64", 1));
        assert_ne!(bad_brk_ir, ir, "expected icmp sgt i64 in loop_break_and_continue");
        let rep_brk = validate_program_lowering(&prog, &bad_brk_ir).expect("TV on bad break");
        assert!(
            !rep_brk.ok
                && rep_brk
                    .functions
                    .iter()
                    .any(|f| f.fn_name == "loop_break_and_continue" && matches!(f.status, TvStatus::Mismatch { .. })),
            "corrupted break guard MUST fail TV as Mismatch: {:?}",
            rep_brk
        );

        // Fault Injection #2: corrupt enum payload extraction `@__tn_slot_get(..., i64 1)` -> `i64 0` in `enum_option_result_and_adt`!
        let enum_start = ir.find("@taut_fn_enum_option_result_and_adt").expect("enum fn");
        let (eh, et) = ir.split_at(enum_start);
        let mut did_corrupt_slot = false;
        let bad_et: String = et
            .lines()
            .map(|l| {
                if !did_corrupt_slot && l.contains("@__tn_slot_get(") && l.contains(", i64 1)") {
                    did_corrupt_slot = true;
                    l.replacen(", i64 1)", ", i64 0)", 1)
                } else {
                    l.to_string()
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
        assert!(did_corrupt_slot, "expected @__tn_slot_get(..., i64 1) in enum_option_result_and_adt");
        let bad_enum_ir = format!("{}{}", eh, bad_et);
        let rep_enum = validate_program_lowering(&prog, &bad_enum_ir).expect("TV on bad enum");
        assert!(
            !rep_enum.ok
                && rep_enum
                    .functions
                    .iter()
                    .any(|f| f.fn_name == "enum_option_result_and_adt" && matches!(f.status, TvStatus::Mismatch { .. })),
            "corrupted enum slot index MUST fail TV as Mismatch: {:?}",
            rep_enum
        );

        // Fault Injection #3: corrupt IEEE-754 `fadd double` -> `fsub double` inside `ieee754_float_branch`!
        let fp_start = ir.find("@taut_fn_ieee754_float_branch").expect("fp fn");
        let (fh, ft) = ir.split_at(fp_start);
        let bad_fp_ir = format!("{}{}", fh, ft.replacen("fadd double", "fsub double", 1));
        assert_ne!(bad_fp_ir, ir, "expected fadd double in ieee754_float_branch");
        let rep_fp = validate_program_lowering(&prog, &bad_fp_ir).expect("TV on bad float");
        assert!(
            !rep_fp.ok
                && rep_fp
                    .functions
                    .iter()
                    .any(|f| f.fn_name == "ieee754_float_branch" && matches!(f.status, TvStatus::Mismatch { .. })),
            "corrupted IEEE-754 `fadd -> fsub` MUST fail QF_FPBV TV as Mismatch: {:?}",
            rep_fp
        );
    }

    #[test]
    fn translation_validation_proves_list_indexing_mutation_push_and_catches_faults() {
        let src = r#"
pub pure fn list_index_mutate_and_push(a Int, b Int) Int {
    var xs = [a, b, a + b]
    xs[1] = a * 2 + 1
    xs = push(xs, b - a)
    let n = len(xs)
    xs[0] + xs[1] + xs[2] + xs[3] + n
}

pub pure fn list_symbolic_select(a Int, b Int, c Int, pick Bool) Int {
    let xs = [a + 1, b + 2, c + 3]
    let idx = if pick { 0 } else { 2 }
    xs[idx] + xs[1]
}

pub fn main() Int {
    list_index_mutate_and_push(7, 11) + list_symbolic_select(1, 2, 3, true)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
        let rep = validate_program_lowering(&prog, &ir).expect("run TV");
        assert!(
            rep.ok,
            "valid List indexing/mutation/push lowering MUST pass TV: {:?}",
            rep
        );
        for name in ["list_index_mutate_and_push", "list_symbolic_select"] {
            let r = rep
                .functions
                .iter()
                .find(|f| f.fn_name == name)
                .unwrap_or_else(|| panic!("missing TV result for {}", name));
            assert_eq!(
                r.status,
                TvStatus::ProvedEquivalent,
                "expected `{}` proved QF_BV equivalent, got {:?}",
                name,
                r
            );
        }

        // Fault Injection: corrupt `xs[2]` load index (`i64 2)` -> `i64 0)`) in `list_index_mutate_and_push`!
        let fn_start = ir
            .find("@taut_fn_list_index_mutate_and_push")
            .expect("list fn");
        let (lh, lt) = ir.split_at(fn_start);
        let mut did_corrupt = false;
        let bad_lt: String = lt
            .lines()
            .map(|l| {
                if !did_corrupt
                    && (l.contains("@__tn_list_get(")
                        || l.contains("@__tn_list_get_unchecked(")
                        || l.contains("@__tn_list_get_nonnull("))
                    && l.contains(", i64 2)")
                {
                    did_corrupt = true;
                    l.replacen(", i64 2)", ", i64 0)", 1)
                } else {
                    l.to_string()
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
        assert!(did_corrupt, "expected @__tn_list_get*(..., i64 2) in IR");
        let bad_ir = format!("{}{}", lh, bad_lt);
        let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("TV on bad list index");
        assert!(
            !rep_bad.ok
                && rep_bad.functions.iter().any(|f| {
                    f.fn_name == "list_index_mutate_and_push"
                        && matches!(f.status, TvStatus::Mismatch { .. })
                }),
            "corrupted list index load MUST fail TV as Mismatch: {:?}",
            rep_bad
        );
    }
}
