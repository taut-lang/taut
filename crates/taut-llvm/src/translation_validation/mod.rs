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
}

impl BvExpr {
    pub(super) fn uses_fp(&self) -> bool {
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
                other => BvExpr::Ite(Box::new(other), Box::new(t.simplify()), Box::new(e.simplify())),
            },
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

use llvm_eval::{encode_llvm_fn_with_assumes, parse_all_llvm_fns};
use loop_cutpoint::try_validate_unbounded_loop_cutpoint;
use mir_eval::{TvMirCtx, encode_mir_fn};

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
    check_bv64_equivalence_with_assumes(params, mir_expr, llvm_expr, &[])
}

pub(super) fn check_bv64_equivalence_with_assumes(
    params: &[(String, String)],
    mir_expr: &BvExpr,
    llvm_expr: &BvExpr,
    no_trap_assumes: &[BvExpr],
) -> Result<TvStatus, String> {
    if mir_expr == llvm_expr {
        return Ok(TvStatus::ProvedEquivalent);
    }
    let num_params = params.len();
    let mut smt = String::with_capacity(1024);
    if mir_expr.uses_fp()
        || llvm_expr.uses_fp()
        || no_trap_assumes.iter().any(|a| a.uses_fp())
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
    for assume in no_trap_assumes {
        smt.push_str(&format!(
            "(assert (not (= {} #x0000000000000000)))\n",
            assume.to_smt()
        ));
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
            Ok(mir_bv) => match encode_llvm_fn_with_assumes(&llvm_fns, &llvm_sym) {
                Err(reason) => {
                    if let Some(loop_status) =
                        try_validate_unbounded_loop_cutpoint(mfn, &mir_ctx, &llvm_fns, &llvm_sym)?
                    {
                        loop_status
                    } else {
                        TvStatus::SkippedUnsupported { reason }
                    }
                }
                Ok((llvm_bv, assumes)) => {
                    check_bv64_equivalence_with_assumes(&mfn.params, &mir_bv, &llvm_bv, &assumes)?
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
