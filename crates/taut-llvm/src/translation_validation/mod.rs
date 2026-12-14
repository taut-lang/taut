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

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum BvExpr {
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
    /// Exact 64-bit signed or unsigned multiplication overflow predicate lifted to 64-bit `0`/`1`.
    MulOverflow { lhs: Box<BvExpr>, rhs: Box<BvExpr>, signed: bool },
}

impl BvExpr {
    pub(super) fn uses_fp(&self) -> bool {
        match self {
            BvExpr::FpNeg(_) | BvExpr::FpBin(_, _, _) | BvExpr::FpCmp(_, _, _) => true,
            BvExpr::Neg(a) | BvExpr::BitNot(a) | BvExpr::BoolNot(a) | BvExpr::CastInt { expr: a, .. } => {
                a.uses_fp()
            }
            BvExpr::Bin(_, a, b)
            | BvExpr::Cmp(_, a, b)
            | BvExpr::MulOverflow { lhs: a, rhs: b, .. } => a.uses_fp() || b.uses_fp(),
            BvExpr::Ite(c, t, e) => c.uses_fp() || t.uses_fp() || e.uses_fp(),
            BvExpr::Param(_) | BvExpr::Const(_) => false,
        }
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
            BvExpr::FpBin(op, a, b) => BvExpr::FpBin(op, Box::new(a.simplify()), Box::new(b.simplify())),
            BvExpr::FpCmp(pred, a, b) => BvExpr::FpCmp(pred, Box::new(a.simplify()), Box::new(b.simplify())),
            other => other,
        }
    }

    pub(super) fn to_smt(&self) -> String {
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
        }
    }
}


mod llvm_eval;
mod loop_cutpoint;
mod mir_eval;
mod post_opt;
mod rc_audit;

#[cfg(test)]
mod tests;

pub use post_opt::{
    PostOptTvReport, optimize_llvm_ir, validate_post_opt_ir, validate_program_post_opt_lowering,
};
pub use rc_audit::audit_llvm_ir_rc_balance;

use llvm_eval::{encode_llvm_fn_full, parse_all_llvm_fns};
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

/// Returns true iff `llvm_ir` defines `@<llvm_sym>` with non-internal/non-private external linkage
/// (e.g. `--lib` exported `pub fn`), in which case external callers are NOT constrained by `requires`.
pub(super) fn llvm_fn_has_external_linkage(llvm_ir: &str, llvm_sym: &str) -> bool {
    let needle = format!("@{}(", llvm_sym);
    for raw in llvm_ir.lines() {
        let t = raw.trim_start();
        if t.starts_with("define ") && t.contains(&needle) {
            return !t.starts_with("define internal ")
                && !t.starts_with("define private ")
                && !t.starts_with("define hidden ");
        }
    }
    false
}

// =================================================================================================
// 4. SMT-LIB2 `QF_BV` Equivalence Solver (`∀ args : BV64. mir_ret == llvm_ret`)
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
    check_bv64_equivalence_full(params, mir_expr, llvm_expr, &[], &[], &[])
}

#[allow(dead_code)]
pub(super) fn check_bv64_equivalence_with_assumes(
    params: &[(String, String)],
    mir_expr: &BvExpr,
    llvm_expr: &BvExpr,
    no_trap_assumes: &[BvExpr],
) -> Result<TvStatus, String> {
    check_bv64_equivalence_full(params, mir_expr, llvm_expr, &[], no_trap_assumes, &[])
}

/// Proves bit-exact `QF_BV` equivalence AND `@llvm.assume` soundness under verified source
/// preconditions `fn_requires` + non-trapping path guards `no_trap_assumes`:
///
/// 1. **Non-vacuity gate**: when `fn_requires` is non-empty, confirms `D(params) && fn_requires`
///    is satisfiable (`sat`) before checking equivalence — an unsatisfiable `requires` NEVER
///    produces a vacuous `ProvedEquivalent`!
/// 2. **Joint proof obligation**: proves that for EVERY input satisfying
///    `D(params) && fn_requires && no_trap_assumes`:
///    - `mir_ret == llvm_ret`, AND
///    - EVERY emitted `@llvm.assume(i1 cond)` in `emitted_assume_checks` holds (`cond != 0`).
struct SmtDagEmitter {
    memo: std::collections::HashMap<BvExpr, String>,
    defs: String,
    next_id: usize,
}

impl SmtDagEmitter {
    fn new() -> Self {
        Self {
            memo: std::collections::HashMap::new(),
            defs: String::new(),
            next_id: 0,
        }
    }

    fn emit(&mut self, e: &BvExpr) -> String {
        match e {
            BvExpr::Param(i) => return format!("arg_{}", i),
            BvExpr::Const(v) => return format!("#x{:016x}", *v as u64),
            _ => {}
        }
        if let Some(name) = self.memo.get(e) {
            return name.clone();
        }
        let body = match e {
            BvExpr::Param(_) | BvExpr::Const(_) => unreachable!(),
            BvExpr::Neg(a) => format!("(bvneg {})", self.emit(a)),
            BvExpr::BitNot(a) => format!("(bvnot {})", self.emit(a)),
            BvExpr::BoolNot(a) => format!(
                "(ite (= {} #x0000000000000000) #x0000000000000001 #x0000000000000000)",
                self.emit(a)
            ),
            BvExpr::Bin(op, a, b) => {
                let sa = self.emit(a);
                let sb = self.emit(b);
                format!("({} {} {})", op, sa, sb)
            }
            BvExpr::Cmp(op, a, b) => {
                let sa = self.emit(a);
                let sb = self.emit(b);
                let cond = match *op {
                    "eq" => format!("(= {} {})", sa, sb),
                    "ne" => format!("(not (= {} {}))", sa, sb),
                    _ => format!("({} {} {})", op, sa, sb),
                };
                format!("(ite {} #x0000000000000001 #x0000000000000000)", cond)
            }
            BvExpr::Ite(c, t, f) => {
                let sc = self.emit(c);
                let st = self.emit(t);
                let sf = self.emit(f);
                format!("(ite (not (= {} #x0000000000000000)) {} {})", sc, st, sf)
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
            BvExpr::FpCmp(op, a, b) => {
                let fa = format!("((_ to_fp 11 53) {})", self.emit(a));
                let fb = format!("((_ to_fp 11 53) {})", self.emit(b));
                let cond = match *op {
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
            BvExpr::MulOverflow { lhs, rhs, signed } => {
                let const_factor = match (lhs.as_ref(), rhs.as_ref()) {
                    (BvExpr::Const(c), other) | (other, BvExpr::Const(c)) => Some((*c, other)),
                    _ => None,
                };
                if let Some((c, other)) = const_factor {
                    let x = self.emit(other);
                    if *signed {
                        if c == 0 || c == 1 {
                            "#x0000000000000000".to_string()
                        } else if c == -1 {
                            format!(
                                "(ite (= {x} #x8000000000000000) #x0000000000000001 #x0000000000000000)"
                            )
                        } else {
                            let (lo, hi) = if c > 0 {
                                (i64::MIN / c, i64::MAX / c)
                            } else {
                                (i64::MAX / c, i64::MIN / c)
                            };
                            format!(
                                "(ite (or (bvslt {x} #x{:016x}) (bvsgt {x} #x{:016x})) #x0000000000000001 #x0000000000000000)",
                                lo as u64, hi as u64
                            )
                        }
                    } else {
                        let cu = c as u64;
                        if cu == 0 || cu == 1 {
                            "#x0000000000000000".to_string()
                        } else {
                            format!(
                                "(ite (bvugt {x} #x{:016x}) #x0000000000000001 #x0000000000000000)",
                                u64::MAX / cu
                            )
                        }
                    }
                } else {
                    let ext = if *signed { "sign_extend" } else { "zero_extend" };
                    let sa = self.emit(lhs);
                    let sb = self.emit(rhs);
                    format!(
                        "(ite (not (= ((_ {ext} 64) (bvmul {sa} {sb})) (bvmul ((_ {ext} 64) {sa}) ((_ {ext} 64) {sb})))) #x0000000000000001 #x0000000000000000)"
                    )
                }
            }
        };
        let id = self.next_id;
        self.next_id += 1;
        let name = format!("_bv{}", id);
        self.defs.push_str(&format!("(define-fun {} () (_ BitVec 64) {})\n", name, body));
        self.memo.insert(e.clone(), name.clone());
        name
    }
}

pub(super) fn check_bv64_equivalence_full(
    params: &[(String, String)],
    mir_expr: &BvExpr,
    llvm_expr: &BvExpr,
    fn_requires: &[BvExpr],
    no_trap_assumes: &[BvExpr],
    emitted_assume_checks: &[BvExpr],
) -> Result<TvStatus, String> {
    if mir_expr == llvm_expr && emitted_assume_checks.is_empty() && fn_requires.is_empty() {
        return Ok(TvStatus::ProvedEquivalent);
    }
    let num_params = params.len();
    let mut smt = String::with_capacity(1024);
    if mir_expr.uses_fp()
        || llvm_expr.uses_fp()
        || fn_requires.iter().any(|a| a.uses_fp())
        || no_trap_assumes.iter().any(|a| a.uses_fp())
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
    let mut dag = SmtDagEmitter::new();
    let req_syms: Vec<String> = fn_requires.iter().map(|r| dag.emit(r)).collect();
    let assume_syms: Vec<String> = no_trap_assumes.iter().map(|a| dag.emit(a)).collect();
    let mir_sym = dag.emit(mir_expr);
    let llvm_sym = dag.emit(llvm_expr);
    let chk_syms: Vec<String> = emitted_assume_checks.iter().map(|c| dag.emit(c)).collect();
    smt.push_str(&dag.defs);
    for r in &req_syms {
        smt.push_str(&format!("(assert (not (= {} #x0000000000000000)))\n", r));
    }
    let check_non_vacuous = !fn_requires.is_empty();
    if check_non_vacuous {
        // Verify source preconditions are satisfiable within the parameter type domains!
        smt.push_str("(push 1)\n(check-sat)\n(pop 1)\n");
    }
    for a in &assume_syms {
        smt.push_str(&format!("(assert (not (= {} #x0000000000000000)))\n", a));
    }
    smt.push_str(&format!("(define-fun mir_ret () (_ BitVec 64) {})\n", mir_sym));
    smt.push_str(&format!("(define-fun llvm_ret () (_ BitVec 64) {})\n", llvm_sym));
    if chk_syms.is_empty() {
        smt.push_str("(assert (not (= mir_ret llvm_ret)))\n");
    } else {
        let mut disj = Vec::with_capacity(1 + chk_syms.len());
        disj.push("(not (= mir_ret llvm_ret))".to_string());
        for c in &chk_syms {
            disj.push(format!("(= {} #x0000000000000000)", c));
        }
        smt.push_str(&format!("(assert (or {}))\n", disj.join(" ")));
    }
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

// =================================================================================================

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
    let fn_requires_map = extract_fn_requires_map(program);
    let mut results = Vec::new();
    let mut proved = 0usize;
    let mut skipped = 0usize;
    let mut failed = 0usize;

    for mfn in &mir_prog.functions {
        if mfn.name.starts_with("__") {
            continue;
        }
        let llvm_sym = sanitize_llvm_fn_sym(&mfn.name);
        let fn_reqs: &[BvExpr] = if llvm_fn_has_external_linkage(llvm_ir, &llvm_sym) {
            &[]
        } else {
            fn_requires_map
                .get(&mfn.name)
                .map(Vec::as_slice)
                .unwrap_or(&[])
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
            Ok(mir_bv) => match encode_llvm_fn_full(&llvm_fns, &llvm_sym) {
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
                Ok((llvm_bv, no_trap_assumes, emitted_assume_checks)) => {
                    check_bv64_equivalence_full(
                        &mfn.params,
                        &mir_bv,
                        &llvm_bv,
                        fn_reqs,
                        &no_trap_assumes,
                        &emitted_assume_checks,
                    )?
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
