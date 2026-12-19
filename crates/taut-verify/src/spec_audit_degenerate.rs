//! Opt-in Degenerate-Implementation Probing (`--audit-specs --probe-degenerate`).
//!
//! For each eligible pure non-`@test` function `f(x₁, ..., xₙ) -> R` with explicit `ensures Q(x, result)`:
//! 1. **Non-Vacuous Precondition Proof**: prove `∃x, P(x)` is SAT via Z3 (skip if UNSAT; fail closed on Unknown).
//! 2. **Curated Degenerate Candidates `m`**: generate type-compatible candidates (`id`, `swap`, `const`, `proj`, `empty_seq`).
//! 3. **Universal Satisfaction Check**: query Z3 for `∃x, P(x) ∧ ¬(R(m(x)) ∧ Q(x, m(x)))`.
//!    - `UNSAT` (`SmtOutcome::Proved`) proves `∀x, P(x) → R(m(x)) ∧ Q(x, m(x))` (`degenerate_allowed`).
//!    - `SAT` (`SmtOutcome::Counterexample`) proves `Q` rejects `m`.
//!    - `Unknown` is recorded fail-closed (fails `--strict`).
//! 4. **Optional Distinguishing Witness**: when `f`'s body is SMT-encodable, search for a concrete valid
//!    input `x*` with `P(x*) ∧ f_body(x*) != m(x*)` and surface both `impl(x*)` and `m(x*)`.

use crate::checker::{CheckReport, CheckerCtx};
use crate::l0::L0Env;
use crate::smt::{SmtOutcome, SmtQuery, smt_ident};
use crate::spec_audit::format_source_file;
use crate::spec_audit_smt::{
    ContractEnvSetup, LeafSlot, SmtStateSnapshot, ValueSlotLayout, collect_value_layout,
    leaf_var_name,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::{Block, Expr, ExprKind, FnDecl, Program, ScalarKind, Stmt, TypeExpr};

const DEG_RES: &str = "__deg_res";
const IMPL_RES: &str = "__impl_res";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DegenerateDistinguishingWitness {
    pub inputs: BTreeMap<String, String>,
    pub impl_output: String,
    pub degenerate_output: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DegenerateImplFinding {
    pub fn_name: String,
    pub file: String,
    pub line: usize,
    pub col: usize,
    /// Candidate family: `"identity"`, `"swap"`, `"constant"`, `"projection"`, or `"empty_seq"`.
    pub candidate_kind: String,
    /// Human-readable candidate label, e.g. `"id(a, b)"`, `"swap(b, a)"`, `"const(0)"`, `"proj(a, a)"`, `"id(xs)"`, `"empty_seq"`.
    pub candidate: String,
    /// Neutral diagnostic message (never falsely claims a relational spec is wrong).
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub distinguishing_witness: Option<DegenerateDistinguishingWitness>,
}

pub(crate) struct DegenerateProbeOutcome {
    pub(crate) allowed: Vec<DegenerateImplFinding>,
    pub(crate) unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone)]
enum CandidateImpl {
    /// Leaf-level value bindings `[(suffix, smt_rhs)]` for scalar/bool/tuple/record returns.
    ValueLeaves {
        kind: &'static str,
        label: String,
        /// Maps each leaf suffix (e.g. `""`, `".0"`, `".1"`, `".lo"`) to its SMT-LIB term.
        bindings: Vec<(String, String)>,
    },
    /// Identity on a `List[T]` / `Bytes` / `Span[T]` / `GhostSeq[T]` parameter via direct `result -> param`.
    IdentitySeq {
        label: String,
        param_name: String,
        is_ghost_seq: bool,
    },
    /// Empty sequence (`len(result) == 0` for `List[T]`/`Bytes`/`Span[T]`, or `seq.empty` for `GhostSeq[T]`).
    EmptySeq {
        label: String,
        is_ghost_seq: bool,
    },
}

impl CandidateImpl {
    fn kind_str(&self) -> &'static str {
        match self {
            Self::ValueLeaves { kind, .. } => kind,
            Self::IdentitySeq { .. } => "identity",
            Self::EmptySeq { .. } => "empty_seq",
        }
    }

    fn label(&self) -> &str {
        match self {
            Self::ValueLeaves { label, .. }
            | Self::IdentitySeq { label, .. }
            | Self::EmptySeq { label, .. } => label,
        }
    }
}

enum PrecondSatVerdict {
    Sat,
    Unsat,
    Unknown(String),
}

enum CandidateVerdict {
    Allowed,
    Rejected,
    Unknown(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SimpleScalarKind {
    Int,
    Bool,
}

fn classify_simple_scalar(ctx: &CheckerCtx, ty: &TypeExpr) -> Option<SimpleScalarKind> {
    let repr = ctx.resolve_repr_type(ty);
    if let TypeExpr::Named { name, args, .. } = &repr
        && args.is_empty()
    {
        if name == "Bool" {
            return Some(SimpleScalarKind::Bool);
        }
        if ScalarKind::from_name(name).is_some_and(|sk| sk.is_int()) {
            return Some(SimpleScalarKind::Int);
        }
    }
    None
}

fn is_seq_container_ty(ctx: &CheckerCtx, ty: &TypeExpr) -> Option<bool> {
    let base = ctx.resolve_base_type(ty);
    if let TypeExpr::Named { name, args, .. } = &base {
        if (name == "List" && args.len() == 1)
            || (matches!(name.as_str(), "Span" | "MutSpan") && args.len() == 1)
            || (matches!(name.as_str(), "Bytes" | "BytesSlice") && args.is_empty())
        {
            return Some(false);
        }
        if name == "GhostSeq" && args.len() == 1 {
            return Some(true);
        }
    }
    None
}

fn same_base_type(ctx: &CheckerCtx, a: &TypeExpr, b: &TypeExpr) -> bool {
    ctx.resolve_base_type(a).display_name() == ctx.resolve_base_type(b).display_name()
}

fn build_candidates(ctx: &CheckerCtx, f: &FnDecl, ret_ty: &TypeExpr) -> Vec<CandidateImpl> {
    let mut out = Vec::new();
    let ret_base = ctx.resolve_base_type(ret_ty);

    // 1. Sequence / collection return (`List[T]`, `Bytes`, `Span[T]`, `GhostSeq[T]`).
    if let Some(is_ghost_seq) = is_seq_container_ty(ctx, &ret_base) {
        for p in &f.params {
            let pty = p.effective_type();
            if same_base_type(ctx, &pty, ret_ty) {
                out.push(CandidateImpl::IdentitySeq {
                    label: format!("id({})", p.name),
                    param_name: p.name.clone(),
                    is_ghost_seq,
                });
            }
        }
        out.push(CandidateImpl::EmptySeq {
            label: "empty_seq".into(),
            is_ghost_seq,
        });
        return out;
    }

    // 2. Scalar (`Int*`, `UInt*`, `Bool`, or nominal wrapper around one).
    if let Some(sk) = classify_simple_scalar(ctx, ret_ty) {
        let multi_param = f.params.len() > 1;
        for p in &f.params {
            let pty = p.effective_type();
            if same_base_type(ctx, &pty, ret_ty) {
                let (kind, label) = if multi_param {
                    ("projection", format!("proj({})", p.name))
                } else {
                    ("identity", format!("id({})", p.name))
                };
                out.push(CandidateImpl::ValueLeaves {
                    kind,
                    label,
                    bindings: vec![(String::new(), smt_ident(&p.name))],
                });
            }
        }
        match sk {
            SimpleScalarKind::Int => {
                out.push(CandidateImpl::ValueLeaves {
                    kind: "constant",
                    label: "const(0)".into(),
                    bindings: vec![(String::new(), "0".into())],
                });
                out.push(CandidateImpl::ValueLeaves {
                    kind: "constant",
                    label: "const(1)".into(),
                    bindings: vec![(String::new(), "1".into())],
                });
            }
            SimpleScalarKind::Bool => {
                out.push(CandidateImpl::ValueLeaves {
                    kind: "constant",
                    label: "const(true)".into(),
                    bindings: vec![(String::new(), "true".into())],
                });
                out.push(CandidateImpl::ValueLeaves {
                    kind: "constant",
                    label: "const(false)".into(),
                    bindings: vec![(String::new(), "false".into())],
                });
            }
        }
        return out;
    }

    // 3. 2-element tuple return `(T0, T1)` (e.g., Bend 2 symmetric `sort2(a, b) -> (Int, Int)`).
    if let TypeExpr::Tuple(elems, _) = &ret_base
        && elems.len() == 2
        && let (Some(sk0), Some(sk1)) = (
            classify_simple_scalar(ctx, &elems[0]),
            classify_simple_scalar(ctx, &elems[1]),
        )
    {
        // Direct tuple parameter identity `id(p)`.
        for p in &f.params {
            let pty = p.effective_type();
            if same_base_type(ctx, &pty, ret_ty) {
                out.push(CandidateImpl::ValueLeaves {
                    kind: "identity",
                    label: format!("id({})", p.name),
                    bindings: vec![
                        (".0".into(), smt_ident(&format!("{}.0", p.name))),
                        (".1".into(), smt_ident(&format!("{}.1", p.name))),
                    ],
                });
            }
        }
        // Pair of scalar parameters `(p0, p1)` matching `(T0, T1)`.
        let matching_0: Vec<&str> = f
            .params
            .iter()
            .filter(|p| same_base_type(ctx, &p.effective_type(), &elems[0]))
            .map(|p| p.name.as_str())
            .collect();
        let matching_1: Vec<&str> = f
            .params
            .iter()
            .filter(|p| same_base_type(ctx, &p.effective_type(), &elems[1]))
            .map(|p| p.name.as_str())
            .collect();
        let same_elem_ty = same_base_type(ctx, &elems[0], &elems[1]);

        if let Some((p0, p1)) = find_first_distinct_pair(&matching_0, &matching_1) {
            out.push(CandidateImpl::ValueLeaves {
                kind: "identity",
                label: format!("id({}, {})", p0, p1),
                bindings: vec![
                    (".0".into(), smt_ident(p0)),
                    (".1".into(), smt_ident(p1)),
                ],
            });
            if same_elem_ty {
                out.push(CandidateImpl::ValueLeaves {
                    kind: "swap",
                    label: format!("swap({}, {})", p1, p0),
                    bindings: vec![
                        (".0".into(), smt_ident(p1)),
                        (".1".into(), smt_ident(p0)),
                    ],
                });
                out.push(CandidateImpl::ValueLeaves {
                    kind: "projection",
                    label: format!("proj({}, {})", p0, p0),
                    bindings: vec![
                        (".0".into(), smt_ident(p0)),
                        (".1".into(), smt_ident(p0)),
                    ],
                });
                out.push(CandidateImpl::ValueLeaves {
                    kind: "projection",
                    label: format!("proj({}, {})", p1, p1),
                    bindings: vec![
                        (".0".into(), smt_ident(p1)),
                        (".1".into(), smt_ident(p1)),
                    ],
                });
            }
        } else if same_elem_ty
            && let Some(&p0) = matching_0.first()
        {
            out.push(CandidateImpl::ValueLeaves {
                kind: "projection",
                label: format!("proj({}, {})", p0, p0),
                bindings: vec![
                    (".0".into(), smt_ident(p0)),
                    (".1".into(), smt_ident(p0)),
                ],
            });
        }

        // Constant tuple candidate (`const((0, 0))` / `const((false, false))` / mixed).
        let (c0_s, c0_smt) = match sk0 {
            SimpleScalarKind::Int => ("0", "0"),
            SimpleScalarKind::Bool => ("false", "false"),
        };
        let (c1_s, c1_smt) = match sk1 {
            SimpleScalarKind::Int => ("0", "0"),
            SimpleScalarKind::Bool => ("false", "false"),
        };
        out.push(CandidateImpl::ValueLeaves {
            kind: "constant",
            label: format!("const(({}, {}))", c0_s, c1_s),
            bindings: vec![
                (".0".into(), c0_smt.into()),
                (".1".into(), c1_smt.into()),
            ],
        });
        return out;
    }

    // 4. General value-layout return (records / n-tuples): parameter identity `id(p)`.
    if let ValueSlotLayout::Leaves(leaves) = collect_value_layout(ctx, ret_ty, "", 0) {
        for p in &f.params {
            let pty = p.effective_type();
            if same_base_type(ctx, &pty, ret_ty) {
                let bindings = leaves
                    .iter()
                    .map(|lf| {
                        (
                            lf.suffix.clone(),
                            smt_ident(&leaf_var_name(&p.name, &lf.suffix)),
                        )
                    })
                    .collect();
                out.push(CandidateImpl::ValueLeaves {
                    kind: "identity",
                    label: format!("id({})", p.name),
                    bindings,
                });
            }
        }
    }

    out
}

fn find_first_distinct_pair<'a>(a: &[&'a str], b: &[&'a str]) -> Option<(&'a str, &'a str)> {
    for &x in a {
        for &y in b {
            if x != y {
                return Some((x, y));
            }
        }
    }
    None
}

/// Step 1: Verify `∃x, P(x)` is SAT via Z3 before probing any degenerate candidate.
fn check_preconditions_non_vacuous(ctx: &CheckerCtx, setup: &ContractEnvSetup) -> PrecondSatVerdict {
    if setup.preconditions_unsat {
        return PrecondSatVerdict::Unsat;
    }
    if setup.full_premises.is_empty() {
        return PrecondSatVerdict::Sat;
    }
    let mut q = ctx.new_smt_query();
    q.speculative = false;
    q.need_model = false;
    q.allow_concrete_probe = false;
    q.rlimit = 150_000;
    ctx.declare_query_vars(&mut q, &setup.smt_int_vars);
    let mut dropped = false;
    for (p, s) in &setup.full_premises {
        if q.add_premise_expr(p, s).is_err() {
            dropped = true;
        }
    }
    if q.dropped_premise {
        dropped = true;
    }
    if dropped {
        return PrecondSatVerdict::Unknown(
            "precondition contains clauses outside the SMT fragment; cannot verify non-vacuity"
                .into(),
        );
    }
    // `q.solve()` checks `premises ∧ ¬goal`; with `goal = false`, `Counterexample` proves `∃x, P(x)` SAT!
    q.goal = "false".into();
    q.clear_raw_goal();
    match q.solve() {
        SmtOutcome::Counterexample(_) => PrecondSatVerdict::Sat,
        SmtOutcome::Proved => PrecondSatVerdict::Unsat,
        SmtOutcome::Unknown(reason) => PrecondSatVerdict::Unknown(reason),
    }
}

/// Step 3: Check `∀x, P(x) → (R(m(x)) ∧ Q(x, m(x)))` via Z3 (`∃x, P(x) ∧ ¬(R(m(x)) ∧ Q(x, m(x)))`).
fn check_candidate_allowed(
    ctx: &mut CheckerCtx,
    f: &FnDecl,
    ret_ty: &TypeExpr,
    setup: &ContractEnvSetup,
    cand: &CandidateImpl,
) -> CandidateVerdict {
    let snap = SmtStateSnapshot::capture(ctx);
    let mut work_env = L0Env::default();
    let mut work_vars = setup.smt_int_vars.clone();
    let mut out_type_prems: Vec<(Expr, BTreeMap<String, String>)> = Vec::new();
    let mut ens_subst: BTreeMap<String, String> = BTreeMap::new();
    let mut cand_smt_prems: Vec<String> = Vec::new();

    match cand {
        CandidateImpl::ValueLeaves { bindings, .. } => {
            ctx.assume_type_facts(DEG_RES, ret_ty, &mut work_env, &mut work_vars, &mut out_type_prems);
            ens_subst.insert("result".into(), DEG_RES.into());
            for (suffix, rhs_smt) in bindings {
                let lhs_smt = smt_ident(&leaf_var_name(DEG_RES, suffix));
                cand_smt_prems.push(format!("(= {} {})", lhs_smt, rhs_smt));
            }
        }
        CandidateImpl::IdentitySeq { param_name, is_ghost_seq, .. } => {
            if *is_ghost_seq {
                ctx.assume_type_facts(DEG_RES, ret_ty, &mut work_env, &mut work_vars, &mut out_type_prems);
                ens_subst.insert("result".into(), DEG_RES.into());
                cand_smt_prems.push(format!("(= {} {})", smt_ident(DEG_RES), smt_ident(param_name)));
            } else {
                // Direct substitution `result -> param_name` preserves `len(result)`, `result[i]`,
                // `result.is_empty()`, and pure helper calls on `result`.
                ctx.assume_type_facts(param_name, ret_ty, &mut work_env, &mut work_vars, &mut out_type_prems);
                ens_subst.insert("result".into(), param_name.clone());
            }
        }
        CandidateImpl::EmptySeq { is_ghost_seq, .. } => {
            ctx.assume_type_facts(DEG_RES, ret_ty, &mut work_env, &mut work_vars, &mut out_type_prems);
            ens_subst.insert("result".into(), DEG_RES.into());
            if *is_ghost_seq {
                cand_smt_prems.push(format!("(= {} (as seq.empty (Seq Int)))", smt_ident(DEG_RES)));
            } else {
                cand_smt_prems.push(format!("(= __len__{} 0)", smt_ident(DEG_RES)));
            }
        }
    }

    let mut q = ctx.new_smt_query();
    q.speculative = false;
    q.need_model = false;
    q.allow_concrete_probe = false;
    q.rlimit = 200_000;
    ctx.declare_query_vars(&mut q, &work_vars);

    let mut dropped_prem = false;
    for (p, s) in &setup.full_premises {
        if q.add_premise_expr(p, s).is_err() {
            dropped_prem = true;
        }
    }
    if q.dropped_premise {
        dropped_prem = true;
    }
    for cp in cand_smt_prems {
        q.premises.push(cp);
    }

    let mut goal_terms: Vec<String> = Vec::new();
    let mut dropped_goal = false;
    for (tp, ts) in &out_type_prems {
        if q.is_expr_declared(tp, ts)
            && let Ok(enc) = q.encode_expr(tp, ts)
        {
            goal_terms.push(enc);
        } else {
            dropped_goal = true;
        }
    }
    for ens in &f.ensures {
        let folded = ctx.fold_comptime_type_exprs_for_proof(ens, &setup.var_types);
        if q.is_expr_declared(&folded, &ens_subst)
            && let Ok(enc) = q.encode_expr(&folded, &ens_subst)
        {
            goal_terms.push(enc);
        } else {
            dropped_goal = true;
        }
    }

    if dropped_prem || dropped_goal || goal_terms.is_empty() {
        snap.restore(ctx);
        return CandidateVerdict::Unknown(format!(
            "candidate `{}` could not be checked: contract clauses outside SMT fragment",
            cand.label()
        ));
    }

    q.goal = if goal_terms.len() == 1 {
        goal_terms[0].clone()
    } else {
        format!("(and {})", goal_terms.join(" "))
    };
    q.clear_raw_goal();

    let outcome = q.solve();
    snap.restore(ctx);
    match outcome {
        SmtOutcome::Proved => CandidateVerdict::Allowed,
        SmtOutcome::Counterexample(_) => CandidateVerdict::Rejected,
        SmtOutcome::Unknown(reason) => CandidateVerdict::Unknown(format!(
            "candidate `{}` undetermined by SMT: {}",
            cand.label(),
            reason
        )),
    }
}

/// Checks if `expr` references `fn_name` as a direct callee (avoid encoding recursive bodies).
fn expr_calls_name(expr: &Expr, fn_name: &str) -> bool {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            let calls_here = matches!(&callee.kind, ExprKind::Ident(n) if n == fn_name);
            calls_here
                || expr_calls_name(callee, fn_name)
                || args.iter().any(|a| expr_calls_name(&a.value, fn_name))
        }
        ExprKind::Binary { left, right, .. } => {
            expr_calls_name(left, fn_name) || expr_calls_name(right, fn_name)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => expr_calls_name(e, fn_name),
        ExprKind::Tuple(es) | ExprKind::List(es) => es.iter().any(|e| expr_calls_name(e, fn_name)),
        ExprKind::RecordLit { fields, .. } => fields.iter().any(|(_, e)| expr_calls_name(e, fn_name)),
        ExprKind::Block(b) | ExprKind::Wrapping(b) => block_calls_name(b, fn_name),
        ExprKind::If { cond, then_block, else_branch } => {
            expr_calls_name(cond, fn_name)
                || block_calls_name(then_block, fn_name)
                || else_branch.as_deref().is_some_and(|e| expr_calls_name(e, fn_name))
        }
        _ => false,
    }
}

fn block_calls_name(blk: &Block, fn_name: &str) -> bool {
    let stmt_calls = blk.stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } => expr_calls_name(value, fn_name),
        Stmt::Return { value: Some(v), .. } => expr_calls_name(v, fn_name),
        _ => true,
    });
    stmt_calls || blk.tail.as_deref().is_some_and(|e| expr_calls_name(e, fn_name))
}

/// Encodes a pure expression/block body for a specific value leaf suffix (`""`, `".0"`, `".1"`, `".field"`).
fn encode_block_slot(q: &SmtQuery, blk: &Block, suffix: &str) -> Result<String, String> {
    if blk.stmts.is_empty() {
        let tail = blk.tail.as_ref().ok_or("empty block")?;
        return encode_expr_slot(q, tail, suffix);
    }
    // Support trailing `return expr` as single statement.
    if blk.stmts.len() == 1
        && blk.tail.is_none()
        && let Stmt::Return { value: Some(v), .. } = &blk.stmts[0]
    {
        return encode_expr_slot(q, v, suffix);
    }
    // Support single early-return `if cond { return e1 }; tail_or_return_e2`.
    if blk.stmts.len() == 1
        && let Stmt::Expr { expr: if_expr, .. } = &blk.stmts[0]
        && let ExprKind::If { cond, then_block, else_branch: None } = &if_expr.kind
        && then_block.stmts.len() == 1
        && then_block.tail.is_none()
        && let Stmt::Return { value: Some(then_val), .. } = &then_block.stmts[0]
        && let Some(else_val) = blk.tail.as_ref()
    {
        let empty = BTreeMap::new();
        if !q.is_expr_declared(cond, &empty) {
            return Err("if cond not declared".into());
        }
        let c_s = q.encode_expr(cond, &empty)?;
        let t_s = encode_expr_slot(q, then_val, suffix)?;
        let e_s = encode_expr_slot(q, else_val, suffix)?;
        return Ok(format!("(ite {} {} {})", c_s, t_s, e_s));
    }
    Err("complex statement block".into())
}

fn encode_expr_slot(q: &SmtQuery, expr: &Expr, suffix: &str) -> Result<String, String> {
    let empty = BTreeMap::new();
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Wrapping(b) => encode_block_slot(q, b, suffix),
        ExprKind::If { cond, then_block, else_branch: Some(else_e) } => {
            if !q.is_expr_declared(cond, &empty) {
                return Err("if cond not declared".into());
            }
            let c_s = q.encode_expr(cond, &empty)?;
            let t_s = encode_block_slot(q, then_block, suffix)?;
            let e_s = encode_expr_slot(q, else_e, suffix)?;
            Ok(format!("(ite {} {} {})", c_s, t_s, e_s))
        }
        ExprKind::Tuple(elems) if !suffix.is_empty() => {
            let trimmed = suffix.strip_prefix('.').unwrap_or(suffix);
            let (head, rest) = match trimmed.split_once('.') {
                Some((h, r)) => (h, format!(".{}", r)),
                None => (trimmed, String::new()),
            };
            let idx: usize = head.parse().map_err(|_| "non-index tuple suffix")?;
            let elem = elems.get(idx).ok_or("tuple index out of range")?;
            encode_expr_slot(q, elem, &rest)
        }
        ExprKind::RecordLit { fields, .. } if !suffix.is_empty() => {
            let trimmed = suffix.strip_prefix('.').unwrap_or(suffix);
            let (head, rest) = match trimmed.split_once('.') {
                Some((h, r)) => (h, format!(".{}", r)),
                None => (trimmed, String::new()),
            };
            let (_, fexpr) = fields
                .iter()
                .find(|(fnm, _)| fnm == head)
                .ok_or("record field missing")?;
            encode_expr_slot(q, fexpr, &rest)
        }
        ExprKind::Ident(v) if !suffix.is_empty() => {
            let full = leaf_var_name(v, suffix);
            if q.vars.contains_key(&full) || q.vars.contains_key(&smt_ident(&full)) {
                Ok(smt_ident(&full))
            } else {
                Err("undeclared leaf ident".into())
            }
        }
        _ if suffix.is_empty() => {
            if !q.is_expr_declared(expr, &empty) {
                return Err("body expr not declared in SMT".into());
            }
            q.encode_expr(expr, &empty)
        }
        _ => Err("unsupported body expr for composite suffix".into()),
    }
}

fn format_model_value_for_root(
    raw_model: &BTreeMap<String, String>,
    root: &str,
    leaves: &[LeafSlot],
) -> Option<String> {
    if leaves.len() == 1 && leaves[0].suffix.is_empty() {
        return raw_model
            .get(&smt_ident(root))
            .or_else(|| raw_model.get(root))
            .cloned();
    }
    let mut vals = Vec::with_capacity(leaves.len());
    for lf in leaves {
        let key_flat = smt_ident(&leaf_var_name(root, &lf.suffix));
        let key_dot = leaf_var_name(root, &lf.suffix);
        let v = raw_model.get(&key_flat).or_else(|| raw_model.get(&key_dot))?;
        vals.push((lf.suffix.as_str(), v.clone()));
    }
    let all_tuple = vals
        .iter()
        .all(|(s, _)| s.strip_prefix('.').is_some_and(|n| n.parse::<usize>().is_ok()));
    if all_tuple {
        let inner: Vec<&str> = vals.iter().map(|(_, v)| v.as_str()).collect();
        Some(format!("({})", inner.join(", ")))
    } else {
        let inner: Vec<String> = vals
            .iter()
            .map(|(s, v)| format!("{} = {}", s.trim_start_matches('.'), v))
            .collect();
        Some(format!("{{ {} }}", inner.join(", ")))
    }
}

/// Step 4: Find a concrete valid input `x*` where `P(x*) ∧ f_body(x*) != m(x*)` (when SMT-encodable).
fn find_distinguishing_witness(
    ctx: &mut CheckerCtx,
    f: &FnDecl,
    ret_ty: &TypeExpr,
    setup: &ContractEnvSetup,
    cand: &CandidateImpl,
) -> Option<DegenerateDistinguishingWitness> {
    let CandidateImpl::ValueLeaves { bindings, .. } = cand else {
        return None;
    };
    let has_body = !f.body.stmts.is_empty() || f.body.tail.is_some();
    if !has_body
        || f.attrs.iter().any(|a| a.name == "verify.opaque")
        || block_calls_name(&f.body, &f.name)
    {
        return None;
    }
    let ValueSlotLayout::Leaves(leaves) = collect_value_layout(ctx, ret_ty, "", 0) else {
        return None;
    };

    let snap = SmtStateSnapshot::capture(ctx);
    let mut work_env = L0Env::default();
    let mut work_vars = setup.smt_int_vars.clone();
    let mut dummy_prems: Vec<(Expr, BTreeMap<String, String>)> = Vec::new();
    ctx.assume_type_facts(IMPL_RES, ret_ty, &mut work_env, &mut work_vars, &mut dummy_prems);
    ctx.assume_type_facts(DEG_RES, ret_ty, &mut work_env, &mut work_vars, &mut dummy_prems);

    let mut q = ctx.new_smt_query();
    q.speculative = false;
    q.need_model = true;
    q.allow_concrete_probe = false;
    q.rlimit = 150_000;
    ctx.declare_query_vars(&mut q, &work_vars);

    for (p, s) in &setup.full_premises {
        if q.add_premise_expr(p, s).is_err() {
            snap.restore(ctx);
            return None;
        }
    }
    if q.dropped_premise {
        snap.restore(ctx);
        return None;
    }

    let mut eq_terms = Vec::with_capacity(leaves.len());
    for lf in &leaves {
        let Ok(body_smt) = encode_block_slot(&q, &f.body, &lf.suffix) else {
            snap.restore(ctx);
            return None;
        };
        let impl_sym = smt_ident(&leaf_var_name(IMPL_RES, &lf.suffix));
        let deg_sym = smt_ident(&leaf_var_name(DEG_RES, &lf.suffix));
        q.premises.push(format!("(= {} {})", impl_sym, body_smt));
        let deg_rhs = bindings
            .iter()
            .find(|(suf, _)| suf == &lf.suffix)
            .map(|(_, rhs)| rhs.as_str())?;
        q.premises.push(format!("(= {} {})", deg_sym, deg_rhs));
        let eq_op = if lf.is_float { "fp.eq" } else { "=" };
        eq_terms.push(format!("({} {} {})", eq_op, impl_sym, deg_sym));
    }

    q.goal = if eq_terms.len() == 1 {
        eq_terms[0].clone()
    } else {
        format!("(and {})", eq_terms.join(" "))
    };
    q.clear_raw_goal();

    let outcome = q.solve();
    snap.restore(ctx);

    let SmtOutcome::Counterexample(raw_model) = outcome else {
        return None;
    };
    let impl_output = format_model_value_for_root(&raw_model, IMPL_RES, &leaves)?;
    let degenerate_output = format_model_value_for_root(&raw_model, DEG_RES, &leaves)?;
    if impl_output == degenerate_output {
        return None;
    }

    let mut inputs = BTreeMap::new();
    for p in &f.params {
        let pty = p.effective_type();
        if let ValueSlotLayout::Leaves(pleaves) = collect_value_layout(ctx, &pty, "", 0)
            && let Some(val) = format_model_value_for_root(&raw_model, &p.name, &pleaves)
        {
            inputs.insert(p.name.clone(), val);
        } else if let Some(val) = raw_model
            .get(&smt_ident(&p.name))
            .or_else(|| raw_model.get(&p.name))
        {
            inputs.insert(p.name.clone(), val.clone());
        }
    }

    Some(DegenerateDistinguishingWitness {
        inputs,
        impl_output,
        degenerate_output,
    })
}

/// Runs opt-in Degenerate-Implementation Probing on a single function `f`.
pub(crate) fn probe_degenerate_impls(
    program: &Program,
    ctx: &mut CheckerCtx,
    f: &FnDecl,
    setup: &ContractEnvSetup,
    report: Option<&CheckReport>,
) -> DegenerateProbeOutcome {
    let mut out = DegenerateProbeOutcome {
        allowed: Vec::new(),
        unknown_reasons: Vec::new(),
    };

    // Eligible: pure, non-test, no `inout`, explicit `ensures`, non-`Unit` return type.
    let is_test = f.is_test || f.attrs.iter().any(|a| a.name == "test");
    let is_pure = f.is_pure
        || report.is_some_and(|r| {
            r.mir
                .fn_summaries
                .get(&f.name)
                .is_some_and(|s| s.is_pure)
        });
    let has_inout = f.params.iter().any(|p| p.is_inout);
    let Some(ret_ty) = f.ret_ty.as_ref() else {
        return out;
    };
    if is_test || !is_pure || has_inout || f.ensures.is_empty() || ret_ty.display_name() == "Unit" {
        return out;
    }

    // Step 1: Non-vacuous precondition proof (`∃x, P(x)` SAT via Z3).
    match check_preconditions_non_vacuous(ctx, setup) {
        PrecondSatVerdict::Sat => {}
        PrecondSatVerdict::Unsat => return out,
        PrecondSatVerdict::Unknown(reason) => {
            out.unknown_reasons.push(reason);
            return out;
        }
    }

    // Step 2: Generate curated type-compatible degenerate candidates.
    let candidates = build_candidates(ctx, f, ret_ty);
    if candidates.is_empty() {
        return out;
    }

    let span = f.ensures.first().map(|e| e.span).unwrap_or(f.span);
    let file = format_source_file(program, span.file_id);
    let mut seen_labels: BTreeSet<String> = BTreeSet::new();

    // Step 3 & Step 4: Universal satisfaction check + optional distinguishing witness.
    for cand in &candidates {
        if !seen_labels.insert(cand.label().to_string()) {
            continue;
        }
        match check_candidate_allowed(ctx, f, ret_ty, setup, cand) {
            CandidateVerdict::Allowed => {
                let witness = find_distinguishing_witness(ctx, f, ret_ty, setup, cand);
                let message = format!(
                    "contract also allows degenerate implementation `{}` (domain author judgment required for relational/multi-solution specs)",
                    cand.label()
                );
                out.allowed.push(DegenerateImplFinding {
                    fn_name: f.name.clone(),
                    file: file.clone(),
                    line: span.line,
                    col: span.col,
                    candidate_kind: cand.kind_str().into(),
                    candidate: cand.label().into(),
                    message,
                    distinguishing_witness: witness,
                });
            }
            CandidateVerdict::Rejected => {}
            CandidateVerdict::Unknown(reason) => {
                out.unknown_reasons.push(reason);
            }
        }
    }

    out
}

#[cfg(test)]
mod tests {
    use crate::{CheckConfig, SpecAuditOptions, check_program_with_config, run_spec_audit};
    use taut_syntax::parse;

    fn probe_src(src: &str) -> crate::SpecAuditReport {
        let prog = parse(src).expect("parse");
        let mut cfg = CheckConfig::default();
        cfg.bypass_fn_cache = true;
        let rep = check_program_with_config(&prog, cfg);
        run_spec_audit(
            &prog,
            Some(&rep),
            &SpecAuditOptions {
                target: "unit.taut".into(),
                probe_degenerate: true,
                ..Default::default()
            },
        )
    }

    #[test]
    fn unit_probe_bend2_sort2_weak_and_strong() {
        let weak = probe_src(
            r#"
pub pure fn sort2(a Int, b Int) (Int, Int)
    requires 0 <= a && a <= 100 && 0 <= b && b <= 100
    ensures result.0 + result.1 == a + b
{
    if a <= b { (a, b) } else { (b, a) }
}
"#,
        );
        assert_eq!(weak.summary.unknown, 0);
        let cands: Vec<&str> = weak
            .degenerate_allowed
            .iter()
            .map(|d| d.candidate.as_str())
            .collect();
        assert!(cands.contains(&"id(a, b)"), "got: {:?}", cands);
        assert!(cands.contains(&"swap(b, a)"), "got: {:?}", cands);
        assert!(!cands.contains(&"const((0, 0))"));
        assert!(!cands.contains(&"proj(a, a)"));
        let id = weak
            .degenerate_allowed
            .iter()
            .find(|d| d.candidate == "id(a, b)")
            .unwrap();
        let w = id.distinguishing_witness.as_ref().expect("witness");
        assert_ne!(w.impl_output, w.degenerate_output);

        let strong = probe_src(
            r#"
pub pure fn sort2(a Int, b Int) (Int, Int)
    requires 0 <= a && a <= 100 && 0 <= b && b <= 100
    ensures result.0 <= result.1
    ensures (result.0 == a && result.1 == b) || (result.0 == b && result.1 == a)
{
    if a <= b { (a, b) } else { (b, a) }
}
"#,
        );
        assert_eq!(strong.summary.degenerate_allowed, 0, "got: {:?}", strong.degenerate_allowed);
        assert_eq!(strong.summary.unknown, 0);
    }

    #[test]
    fn unit_probe_tuple_projection_and_bool_constant() {
        // Ordering-only without permutation allows `proj(a, a)`, `proj(b, b)`, and `const((0, 0))`!
        let ord_only = probe_src(
            r#"
pub pure fn ordered_only(a Int, b Int) (Int, Int)
    requires 0 <= a && a <= 100 && 0 <= b && b <= 100
    ensures result.0 <= result.1
{
    if a <= b { (a, b) } else { (b, a) }
}
"#,
        );
        let cands: Vec<&str> = ord_only
            .degenerate_allowed
            .iter()
            .map(|d| d.candidate.as_str())
            .collect();
        assert!(cands.contains(&"proj(a, a)"), "got: {:?}", cands);
        assert!(cands.contains(&"proj(b, b)"), "got: {:?}", cands);
        assert!(cands.contains(&"const((0, 0))"), "got: {:?}", cands);
        assert!(!cands.contains(&"id(a, b)"));
        assert!(!cands.contains(&"swap(b, a)"));

        // Weak Bool contract `ensures result || !flag` allows `const(true)`.
        let bool_weak = probe_src(
            r#"
pub pure fn weak_bool(flag Bool) Bool
    ensures result || !flag
{
    flag
}
"#,
        );
        let bcands: Vec<&str> = bool_weak
            .degenerate_allowed
            .iter()
            .map(|d| d.candidate.as_str())
            .collect();
        assert!(bcands.contains(&"const(true)"), "got: {:?}", bcands);
        assert!(bcands.contains(&"id(flag)"), "got: {:?}", bcands);
        assert!(!bcands.contains(&"const(false)"));
    }

    #[test]
    fn unit_probe_vacuous_precondition_skipped() {
        let vac = probe_src(
            r#"
pub pure fn vacuous(x Int) Int
    requires x > 0 && x < 0
    ensures result == x + 1
{
    0
}
"#,
        );
        assert_eq!(vac.summary.unsat_preconditions, 1);
        assert_eq!(vac.summary.degenerate_allowed, 0);
        assert!(vac.degenerate_allowed.is_empty());
    }
}
