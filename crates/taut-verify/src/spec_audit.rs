//! Phase 3B.1 · Spec Sufficiency Auditor (`--audit-specs`) & `@verify.unique_result`.
//!
//! Turns Taut's L0 + Z3 SMT solver into an automated **contract design-defect detector** that
//! operates directly on function specifications (even without reading implementations):
//!
//! 1. **Contradictory Preconditions (`unsat_preconditions`, `E0460`/`W0460`)**
//! 2. **Unreachable Branches (`unreachable_branches`, `W0463`)** — `checker/redundant_check.rs` hook
//! 3. **Postcondition Realizability (`unrealizable_postconditions`, `W0464`)** — `spec_audit_smt.rs`
//! 4. **Redundant Clauses (`redundant_clauses`, `W0465`)** — `spec_audit_smt.rs`
//! 5. **Unique Result Enforcement (`@verify.unique_result`, `E0461`/`E0462`)** — always enforced
//!    during `taut check` and reported in `--audit-specs`.

use crate::checker::{
    CheckReport, CheckerCtx, Diagnostic, ProofTier, rename_ident_in_premises,
    subst_fn_self, type_head_name,
};
use crate::db::canonical_std_rel_path;
use crate::l0::L0Env;
use crate::smt::SmtOutcome;
use crate::spec_audit_degenerate::{probe_degenerate_impls};
pub use crate::spec_audit_degenerate::{DegenerateDistinguishingWitness, DegenerateImplFinding};
use crate::spec_audit_smt::{
    ContractEnvSetup, RealizabilityVerdict, SmtStateSnapshot, UniqueResultVerdict,
    build_standalone_contract_env, check_postcondition_realizability, check_unique_result_in_ctx,
    collect_and_conjuncts, is_old_eq_binding,
};
use crate::spec_audit_witness::compute_non_witness_fns;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast_helpers::expr_brief;
use taut_syntax::{
    Attr, Block, Expr, ExprKind, FnDecl, InterfaceDecl, InterfaceMethodDecl, Item, Program,
    TypeExpr,
};

pub const SPEC_AUDIT_FORMAT: &str = "taut-spec-audit-v1";
pub const SPEC_AUDIT_SCHEMA_VERSION: u32 = 1;

#[derive(Debug, Clone, Default)]
pub struct SpecAuditOptions {
    pub target: String,
    pub include_std: bool,
    pub include_tests: bool,
    /// Opt-in Phase 4.1a Spec Sufficiency Hard Pre-Gate (`--require-unique-or-spec`):
    /// automatically runs the Z3 uniqueness check on every pure non-`@test` function with explicit
    /// `ensures` clauses lacking `@verify.unique_result` and reports non-unique specs under
    /// `under_specified_results` with concrete counterexamples (`x, result_a != result_b`).
    pub require_unique_or_spec: bool,
    /// Opt-in Phase 4.3 Degenerate-Implementation Probing (`--audit-specs --probe-degenerate`):
    /// checks whether curated degenerate implementations (`id`, `swap`, `const`, `proj`, `empty_seq`)
    /// universally satisfy `∀x, P(x) → Q(x, m(x))` on non-vacuous preconditions, surfacing optional
    /// distinguishing inputs against the actual body.
    pub probe_degenerate: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SpecAuditKind {
    UnsatPrecondition,
    UnrealizablePostcondition,
    NonUniqueResult,
    UnderSpecifiedResult,
    DegenerateAllowed,
    RedundantClause,
    UnreachableBranch,
    Unknown,
}

impl SpecAuditKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::UnsatPrecondition => "unsat_precondition",
            Self::UnrealizablePostcondition => "unrealizable_postcondition",
            Self::NonUniqueResult => "non_unique_result",
            Self::UnderSpecifiedResult => "under_specified_result",
            Self::DegenerateAllowed => "degenerate_allowed",
            Self::RedundantClause => "redundant_clause",
            Self::UnreachableBranch => "unreachable_branch",
            Self::Unknown => "unknown",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecAuditFinding {
    pub kind: SpecAuditKind,
    pub code: String,
    pub fn_name: String,
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub counterexample: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecAuditSummary {
    pub audited_functions: usize,
    pub unique_result_proved: usize,
    pub unsat_preconditions: usize,
    pub unrealizable_postconditions: usize,
    pub non_unique_results: usize,
    #[serde(default)]
    pub under_specified_results: usize,
    #[serde(default)]
    pub degenerate_allowed: usize,
    pub redundant_clauses: usize,
    pub unreachable_branches: usize,
    pub unknown: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecAuditReport {
    pub format: String,
    pub schema_version: u32,
    pub target: String,
    pub summary: SpecAuditSummary,
    /// Functions whose `ensures` uniqueness (`P(x) ∧ Q(x, a) ∧ Q(x, b) => a == b`) was proved
    /// by Z3 during this audit (either via `@verify.unique_result` or `--require-unique-or-spec`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proved_unique_fns: Vec<String>,
    /// Opt-in `--probe-degenerate` findings: curated degenerate implementations provably allowed
    /// by a function's contract on non-vacuous preconditions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub degenerate_allowed: Vec<DegenerateImplFinding>,
    pub findings: Vec<SpecAuditFinding>,
}

impl SpecAuditReport {
    pub fn total_issues(&self) -> usize {
        self.summary.unsat_preconditions
            + self.summary.unrealizable_postconditions
            + self.summary.non_unique_results
            + self.summary.under_specified_results
            + self.summary.degenerate_allowed
            + self.summary.redundant_clauses
            + self.summary.unreachable_branches
            + self.summary.unknown
    }

    pub fn render_table(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("=== Spec Sufficiency Audit (`{}`) ===\n", self.target));
        out.push_str(&format!("  Audited functions            : {}\n", self.summary.audited_functions));
        out.push_str(&format!("  unique_result proved         : {}\n", self.summary.unique_result_proved));
        out.push_str(&format!("  unsat_preconditions          : {}\n", self.summary.unsat_preconditions));
        out.push_str(&format!("  unrealizable_postconditions  : {}\n", self.summary.unrealizable_postconditions));
        out.push_str(&format!("  non_unique_results           : {}\n", self.summary.non_unique_results));
        out.push_str(&format!("  under_specified_results      : {}\n", self.summary.under_specified_results));
        out.push_str(&format!("  degenerate_allowed           : {}\n", self.summary.degenerate_allowed));
        out.push_str(&format!("  redundant_clauses            : {}\n", self.summary.redundant_clauses));
        out.push_str(&format!("  unreachable_branches         : {}\n", self.summary.unreachable_branches));
        out.push_str(&format!("  unknown                      : {}\n", self.summary.unknown));
        if self.findings.is_empty() {
            out.push_str("  Verdict: CLEAN (0 spec-sufficiency issues found)\n");
        } else {
            out.push_str("  Findings:\n");
            for f in &self.findings {
                out.push_str(&format!(
                    "    [{} | {}] {} ({}:{}): {}\n",
                    f.code,
                    f.kind.as_str(),
                    f.fn_name,
                    f.file,
                    f.line,
                    f.message
                ));
                if let Some(ref d) = f.detail {
                    out.push_str(&format!("      note: {}\n", d));
                }
                if !f.counterexample.is_empty() {
                    let pairs: Vec<String> = f.counterexample.iter().map(|(k, v)| format!("{} = {}", k, v)).collect();
                    out.push_str(&format!("      counterexample: {}\n", pairs.join(", ")));
                }
            }
        }
        out
    }
}

pub fn has_unique_result_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "verify.unique_result")
}

pub(crate) fn format_source_file(program: &Program, file_id: u32) -> String {
    program
        .source_files
        .get(file_id as usize)
        .cloned()
        .unwrap_or_else(|| "<input>".to_string())
}

fn is_std_file(program: &Program, file_id: u32) -> bool {
    program
        .source_files
        .get(file_id as usize)
        .is_some_and(|p| canonical_std_rel_path(p).is_some())
}

fn is_test_file(program: &Program, file_id: u32) -> bool {
    program.source_files.get(file_id as usize).is_some_and(|p| {
        let norm = p.replace('\\', "/");
        let fname = norm.rsplit('/').next().unwrap_or(&norm);
        fname.ends_with("_test.taut") || fname.ends_with("_test.taut.md")
    })
}

/// Enforces `@verify.unique_result` inside `CheckerCtx::check_fn` during normal `taut check`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn enforce_unique_result_in_check_fn(
    ctx: &mut CheckerCtx,
    orig_fn: &FnDecl,
    f_canon: &FnDecl,
    canon_map: &BTreeMap<String, String>,
    pre_smt_vars: &BTreeSet<String>,
    pre_premises: &[(Expr, BTreeMap<String, String>)],
    pre_var_types: &BTreeMap<String, TypeExpr>,
) {
    let Some(attr) = orig_fn.attrs.iter().find(|a| a.name == "verify.unique_result") else {
        return;
    };
    let span = orig_fn.ensures.first().map(|e| e.span).unwrap_or(attr.span);
    match check_unique_result_in_ctx(ctx, f_canon, canon_map, pre_smt_vars, pre_premises, pre_var_types) {
        UniqueResultVerdict::Proved => {
            ctx.push_proof_for_fn(
                orig_fn.name.clone(),
                crate::ObligationKind::FunctionalContract,
                crate::ObligationCategory::Postcondition,
                ProofTier::L1Smt,
                attr.span,
                format!("@verify.unique_result uniqueness proof for `{}`", orig_fn.name),
            );
        }
        UniqueResultVerdict::NonUnique(ce) => {
            ctx.acc.diagnostics.push(Diagnostic {
                code: "E0461".into(),
                message: format!(
                    "`@verify.unique_result` failed on `{}`: postcondition does not uniquely determine `result` (two distinct outputs satisfy `ensures` for the same valid input)",
                    orig_fn.name
                ),
                span,
                notes: vec![
                    "strengthen `ensures` so every valid input uniquely pins `result`, or remove `@verify.unique_result` if multiple outputs are intentionally permitted".into(),
                ],
                counterexample: ce, counterexample_kind: None,
            });
        }
        UniqueResultVerdict::Unknown(reason) => {
            ctx.acc.diagnostics.push(Diagnostic {
                code: "E0462".into(),
                message: format!("`@verify.unique_result` on `{}` is undetermined (Fail-Closed): {}", orig_fn.name, reason),
                span,
                notes: vec![
                    "solver could not prove `∀x, a, b. P(x) ∧ Q(x, a) ∧ Q(x, b) ⇒ a = b`; simplify the contract into the decidable SMT fragment".into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }
}

fn interface_method_to_fn(iface: &InterfaceDecl, m: &InterfaceMethodDecl) -> FnDecl {
    FnDecl {
        attrs: m.attrs.clone(),
        is_pub: iface.is_pub,
        is_pub_pkg: iface.is_pub_pkg,
        is_pure: m.is_pure,
        is_async: m.is_async,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: format!("{}::{}", iface.name, m.name),
        type_params: m.type_params.clone(),
        type_param_bounds: m.type_param_bounds.clone(),
        type_param_where: m.type_param_where.clone(),
        params: m.params.clone(),
        ret_ty: m.ret_ty.clone(),
        effects: Vec::new(),
        requires: m.requires.clone(),
        ensures: m.ensures.clone(),
        decreases: Vec::new(),
        body: m.default_body.clone().unwrap_or(Block { stmts: Vec::new(), tail: None, span: m.span }),
        span: m.span,
    }
}

/// Enforces `@verify.unique_result` on abstract `trait` method declarations during `taut check`.
pub(crate) fn enforce_interface_unique_result(ctx: &mut CheckerCtx, iface: &InterfaceDecl) {
    for m in &iface.methods {
        if !has_unique_result_attr(&m.attrs) {
            continue;
        }
        let synth = interface_method_to_fn(iface, m);
        let snap = SmtStateSnapshot::capture(ctx);
        let setup = build_standalone_contract_env(ctx, &synth);
        if !setup.preconditions_unsat {
            enforce_unique_result_in_check_fn(
                ctx,
                &synth,
                &synth,
                &BTreeMap::new(),
                &setup.smt_int_vars,
                &setup.full_premises,
                &setup.var_types,
            );
        }
        snap.restore(ctx);
    }
}

fn has_allow_redundant_clause(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg| {
                let name = match &arg.value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                };
                matches!(name, Some("redundant_clause" | "W0465" | "w0465" | "all" | "warnings"))
            })
    })
}

fn check_clause_implied(
    ctx: &CheckerCtx,
    smt_int_vars: &BTreeSet<String>,
    premises: &[(Expr, BTreeMap<String, String>)],
    goal: &Expr,
    goal_subst: &BTreeMap<String, String>,
) -> bool {
    let mut q = ctx.new_smt_query();
    q.speculative = true;
    q.need_model = false;
    q.allow_concrete_probe = false;
    q.rlimit = 100_000;
    ctx.declare_query_vars(&mut q, smt_int_vars);
    for (p, s) in premises {
        let _ = q.add_premise_expr(p, s);
    }
    q.is_expr_declared(goal, goal_subst)
        && q.set_goal_expr(goal, goal_subst).is_ok()
        && q.solve() == SmtOutcome::Proved
}

fn check_redundant_clauses(
    program: &Program,
    ctx: &mut CheckerCtx,
    f: &FnDecl,
    impl_attrs: &[Attr],
    setup: &ContractEnvSetup,
    post_unrealizable: bool,
    findings: &mut Vec<SpecAuditFinding>,
) {
    if setup.preconditions_unsat || has_allow_redundant_clause(&f.attrs) || has_allow_redundant_clause(impl_attrs) {
        return;
    }

    let mut prior_req_prems = setup.base_premises.clone();
    let mut saw_earlier_req = false;
    for req in &f.requires {
        let folded = ctx.fold_comptime_type_exprs_for_proof(req, &setup.var_types);
        let mut conjs = Vec::new();
        collect_and_conjuncts(&folded, &mut conjs);
        for c in conjs {
            let reason = if check_clause_implied(ctx, &setup.smt_int_vars, &setup.base_premises, &c, &BTreeMap::new()) {
                Some("already implied by parameter types/refinements")
            } else if saw_earlier_req
                && check_clause_implied(ctx, &setup.smt_int_vars, &prior_req_prems, &c, &BTreeMap::new())
            {
                Some("already implied by earlier `requires` clauses")
            } else {
                None
            };
            if let Some(why) = reason {
                findings.push(SpecAuditFinding {
                    kind: SpecAuditKind::RedundantClause,
                    code: "W0465".into(),
                    fn_name: f.name.clone(),
                    file: format_source_file(program, c.span.file_id),
                    line: c.span.line,
                    col: c.span.col,
                    message: format!("redundant `requires` clause `{}` on `{}`: {}", expr_brief(&c), f.name, why),
                    detail: Some("remove the redundant precondition or silence with `@allow(redundant_clause)`".into()),
                    counterexample: BTreeMap::new(),
                });
                continue;
            }
            prior_req_prems.push((c, BTreeMap::new()));
            saw_earlier_req = true;
        }
    }

    if f.ensures.is_empty() || post_unrealizable {
        return;
    }
    let snap = SmtStateSnapshot::capture(ctx);
    let mut work_env = L0Env::default();
    let mut ens_vars = setup.smt_int_vars.clone();
    let mut base_ens_prems = setup.full_premises.clone();
    let res_sym = if setup.var_types.contains_key("result") { "__red_res" } else { "result" };
    let mut ens_subst = BTreeMap::new();
    if res_sym != "result" {
        ens_subst.insert("result".into(), res_sym.into());
    }
    for p in f.params.iter().filter(|p| p.is_inout) {
        let old_name = format!("old__{}", p.name);
        base_ens_prems.retain(|(e, s)| !is_old_eq_binding(e, s, &old_name, &p.name));
        rename_ident_in_premises(&mut base_ens_prems, &p.name, &old_name);
        let out_p = format!("__red_out__{}", p.name);
        let pty = p.effective_type();
        ctx.assume_type_facts(&out_p, &pty, &mut work_env, &mut ens_vars, &mut base_ens_prems);
        ens_subst.insert(p.name.clone(), out_p);
    }
    if let Some(ret_ty) = &f.ret_ty {
        ctx.assume_type_facts(res_sym, ret_ty, &mut work_env, &mut ens_vars, &mut base_ens_prems);
    }

    let mut prior_ens_prems = base_ens_prems.clone();
    let mut saw_earlier_ens = false;
    for ens in &f.ensures {
        let folded = ctx.fold_comptime_type_exprs_for_proof(ens, &setup.var_types);
        let mut conjs = Vec::new();
        collect_and_conjuncts(&folded, &mut conjs);
        for c in conjs {
            if saw_earlier_ens {
                let mut check_sat = ctx.new_smt_query();
                ctx.declare_query_vars(&mut check_sat, &ens_vars);
                for (p, s) in &prior_ens_prems {
                    let _ = check_sat.add_premise_expr(p, s);
                }
                if check_sat.check_premises_unsat() {
                    break;
                }
            }
            let reason = if check_clause_implied(ctx, &ens_vars, &base_ens_prems, &c, &ens_subst) {
                Some("already implied by preconditions and return type")
            } else if saw_earlier_ens
                && check_clause_implied(ctx, &ens_vars, &prior_ens_prems, &c, &ens_subst)
            {
                Some("already implied by preconditions and earlier `ensures` clauses")
            } else {
                None
            };
            if let Some(why) = reason {
                findings.push(SpecAuditFinding {
                    kind: SpecAuditKind::RedundantClause,
                    code: "W0465".into(),
                    fn_name: f.name.clone(),
                    file: format_source_file(program, c.span.file_id),
                    line: c.span.line,
                    col: c.span.col,
                    message: format!("redundant `ensures` clause `{}` on `{}`: {}", expr_brief(&c), f.name, why),
                    detail: Some("remove the redundant postcondition or silence with `@allow(redundant_clause)`".into()),
                    counterexample: BTreeMap::new(),
                });
                continue;
            }
            prior_ens_prems.push((c, ens_subst.clone()));
            saw_earlier_ens = true;
        }
    }
    snap.restore(ctx);
}

fn should_skip_fn(program: &Program, f: &FnDecl, opts: &SpecAuditOptions) -> bool {
    if f.is_ghost
        || f.is_comptime
        || f.is_evolution_lens_fn()
        || f.attrs.iter().any(|a| matches!(a.name.as_str(), "proof.fn" | "verify.model_check"))
        || crate::checker::purity_ghost::body_is_pure_tactic_proof(&f.body)
    {
        return true;
    }
    if !opts.include_std && is_std_file(program, f.span.file_id) {
        return true;
    }
    if !opts.include_tests
        && (f.is_test || f.attrs.iter().any(|a| a.name == "test") || is_test_file(program, f.span.file_id))
    {
        return true;
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn audit_single_fn(
    program: &Program,
    ctx: &mut CheckerCtx,
    f: &FnDecl,
    impl_attrs: &[Attr],
    non_witness_fns: &BTreeSet<String>,
    report: Option<&CheckReport>,
    opts: &SpecAuditOptions,
    summary: &mut SpecAuditSummary,
    proved_unique_fns: &mut BTreeSet<String>,
    degenerate_allowed: &mut Vec<DegenerateImplFinding>,
    findings: &mut Vec<SpecAuditFinding>,
) {
    let has_contracts = !f.requires.is_empty()
        || !f.ensures.is_empty()
        || f.params.iter().any(|p| p.predicate.is_some())
        || has_unique_result_attr(&f.attrs);
    let has_body = !f.body.stmts.is_empty() || f.body.tail.is_some();
    if !has_contracts && !has_body {
        return;
    }

    summary.audited_functions += 1;
    let snap = SmtStateSnapshot::capture(ctx);
    let prev_fn_name = ctx.fn_state.cur_fn_name.replace(f.name.clone());
    let prev_fn_span = ctx.fn_state.cur_fn_span.replace(f.span);
    let prev_file_id = ctx.fn_state.cur_file_id;
    if f.span.file_id != 0 {
        ctx.fn_state.cur_file_id = f.span.file_id;
    }

    let setup = build_standalone_contract_env(ctx, f);

    // Check 1: Contradictory / vacuous preconditions (`∃x. P(x)` is UNSAT).
    if setup.preconditions_unsat {
        let span = f
            .requires
            .first()
            .map(|r| r.span)
            .or_else(|| f.params.iter().find_map(|p| p.predicate.as_ref().map(|e| e.span)))
            .unwrap_or(f.span);
        let code = if !f.ensures.is_empty() || f.attrs.iter().any(|a| a.name == "verify.checkfree") {
            "E0460"
        } else {
            "W0460"
        };
        summary.unsat_preconditions += 1;
        findings.push(SpecAuditFinding {
            kind: SpecAuditKind::UnsatPrecondition,
            code: code.into(),
            fn_name: f.name.clone(),
            file: format_source_file(program, span.file_id),
            line: span.line,
            col: span.col,
            message: format!(
                "contradictory preconditions on `{}`: `requires` + parameter `where` predicates are unsatisfiable (UNSAT)",
                f.name
            ),
            detail: setup.unsat_reason.clone(),
            counterexample: BTreeMap::new(),
        });
        ctx.fn_state.cur_fn_name = prev_fn_name;
        ctx.fn_state.cur_fn_span = prev_fn_span;
        ctx.fn_state.cur_file_id = prev_file_id;
        snap.restore(ctx);
        return;
    }

    // Check 2: Provably unreachable `if` / `else` / `match` branches (reusing `CheckerCtx`).
    let branch_findings = ctx.audit_fn_unreachable_branches(f, impl_attrs);
    summary.unreachable_branches += branch_findings.len();
    findings.extend(branch_findings);

    // Check 3: Postcondition realizability (`∀x. P(x) ⇒ ∃y. R(y) ∧ Q(x, y)`).
    let mut post_unrealizable = false;
    if !f.ensures.is_empty() {
        let span = f.ensures.first().map(|e| e.span).unwrap_or(f.span);
        match check_postcondition_realizability(ctx, f, &setup, non_witness_fns, report) {
            RealizabilityVerdict::Realizable => {}
            RealizabilityVerdict::Unrealizable(ce) => {
                post_unrealizable = true;
                summary.unrealizable_postconditions += 1;
                findings.push(SpecAuditFinding {
                    kind: SpecAuditKind::UnrealizablePostcondition,
                    code: "W0464".into(),
                    fn_name: f.name.clone(),
                    file: format_source_file(program, span.file_id),
                    line: span.line,
                    col: span.col,
                    message: format!(
                        "unrealizable postcondition on `{}`: no valid output satisfies `ensures` for some valid input",
                        f.name
                    ),
                    detail: Some("strengthen `requires` to exclude the witness input or fix contradictory `ensures` clauses".into()),
                    counterexample: ce,
                });
            }
            RealizabilityVerdict::Unknown(reason) => {
                summary.unknown += 1;
                findings.push(SpecAuditFinding {
                    kind: SpecAuditKind::Unknown,
                    code: "W0464".into(),
                    fn_name: f.name.clone(),
                    file: format_source_file(program, span.file_id),
                    line: span.line,
                    col: span.col,
                    message: format!("postcondition realizability on `{}` is undetermined (Fail-Closed)", f.name),
                    detail: Some(reason),
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    // Check 4: Redundant `requires` / `ensures` clauses.
    let before_red = findings.len();
    check_redundant_clauses(program, ctx, f, impl_attrs, &setup, post_unrealizable, findings);
    summary.redundant_clauses += findings.len() - before_red;

    // Check 5: `@verify.unique_result` enforcement (`∀x, a, b. P(x) ∧ Q(x, a) ∧ Q(x, b) ⇒ a = b`).
    if has_unique_result_attr(&f.attrs) && !post_unrealizable {
        let span = f
            .ensures
            .first()
            .map(|e| e.span)
            .or_else(|| f.attrs.iter().find(|a| a.name == "verify.unique_result").map(|a| a.span))
            .unwrap_or(f.span);
        match check_unique_result_in_ctx(ctx, f, &BTreeMap::new(), &setup.smt_int_vars, &setup.full_premises, &setup.var_types) {
            UniqueResultVerdict::Proved => {
                summary.unique_result_proved += 1;
                proved_unique_fns.insert(f.name.clone());
            }
            UniqueResultVerdict::NonUnique(ce) => {
                summary.non_unique_results += 1;
                findings.push(SpecAuditFinding {
                    kind: SpecAuditKind::NonUniqueResult,
                    code: "E0461".into(),
                    fn_name: f.name.clone(),
                    file: format_source_file(program, span.file_id),
                    line: span.line,
                    col: span.col,
                    message: format!("`@verify.unique_result` failed on `{}`: postcondition does not uniquely determine `result`", f.name),
                    detail: Some("two distinct outputs (`result_a != result_b`) both satisfy `ensures` for the same valid input".into()),
                    counterexample: ce,
                });
            }
            UniqueResultVerdict::Unknown(reason) => {
                summary.unknown += 1;
                findings.push(SpecAuditFinding {
                    kind: SpecAuditKind::Unknown,
                    code: "E0462".into(),
                    fn_name: f.name.clone(),
                    file: format_source_file(program, span.file_id),
                    line: span.line,
                    col: span.col,
                    message: format!("`@verify.unique_result` on `{}` is undetermined (Fail-Closed)", f.name),
                    detail: Some(reason),
                    counterexample: BTreeMap::new(),
                });
            }
        }
    } else if opts.require_unique_or_spec && !post_unrealizable && !f.ensures.is_empty() {
        // Check 5b (Phase 4.1a Spec Sufficiency Hard Pre-Gate):
        // For every pure non-`@test` function with explicit `ensures` lacking `@verify.unique_result`,
        // automatically run Z3 uniqueness (`P(x) ∧ Q(x, r1) ∧ Q(x, r2) => r1 == r2`) so under-specified
        // contracts (like `return 1` on `ring_batch_take`) fail S-Gate A with a concrete counterexample!
        let is_test = f.is_test || f.attrs.iter().any(|a| a.name == "test");
        let is_pure = f.is_pure
            || report.is_some_and(|r| {
                r.mir
                    .fn_summaries
                    .get(&f.name)
                    .is_some_and(|s| s.is_pure)
            });
        let has_non_unit_ret = f
            .ret_ty
            .as_ref()
            .is_some_and(|t| t.display_name() != "Unit");
        if !is_test && is_pure && has_non_unit_ret {
            let span = f.ensures.first().map(|e| e.span).unwrap_or(f.span);
            match check_unique_result_in_ctx(
                ctx,
                f,
                &BTreeMap::new(),
                &setup.smt_int_vars,
                &setup.full_premises,
                &setup.var_types,
            ) {
                UniqueResultVerdict::Proved => {
                    summary.unique_result_proved += 1;
                    proved_unique_fns.insert(f.name.clone());
                }
                UniqueResultVerdict::NonUnique(ce) => {
                    summary.under_specified_results += 1;
                    findings.push(SpecAuditFinding {
                        kind: SpecAuditKind::UnderSpecifiedResult,
                        code: "W0466".into(),
                        fn_name: f.name.clone(),
                        file: format_source_file(program, span.file_id),
                        line: span.line,
                        col: span.col,
                        message: format!(
                            "under-specified `ensures` on `{}`: postcondition admits distinct outputs for the same valid input (failed `--require-unique-or-spec` S-Gate A)",
                            f.name
                        ),
                        detail: Some(
                            "two distinct outputs (`result_a != result_b`) satisfy `ensures` for the same valid input; strengthen `ensures` to uniquely pin `result` and add `@verify.unique_result`"
                                .into(),
                        ),
                        counterexample: ce,
                    });
                }
                UniqueResultVerdict::Unknown(reason) => {
                    summary.unknown += 1;
                    findings.push(SpecAuditFinding {
                        kind: SpecAuditKind::Unknown,
                        code: "W0466".into(),
                        fn_name: f.name.clone(),
                        file: format_source_file(program, span.file_id),
                        line: span.line,
                        col: span.col,
                        message: format!(
                            "spec-sufficiency uniqueness check (`--require-unique-or-spec`) on `{}` is undetermined (Fail-Closed)",
                            f.name
                        ),
                        detail: Some(reason),
                        counterexample: BTreeMap::new(),
                    });
                }
            }
        }
    }

    // Check 6 (Opt-in Phase 4.3 `--probe-degenerate`):
    // Probe whether curated degenerate implementations (`id`, `swap`, `const`, `proj`, `empty_seq`)
    // universally satisfy `∀x, P(x) → R(m(x)) ∧ Q(x, m(x))` on non-vacuous preconditions.
    if opts.probe_degenerate && !post_unrealizable && !f.ensures.is_empty() {
        let span = f.ensures.first().map(|e| e.span).unwrap_or(f.span);
        let probe = probe_degenerate_impls(program, ctx, f, &setup, report);
        for d in probe.allowed {
            summary.degenerate_allowed += 1;
            let (detail, counterexample) = if let Some(ref w) = d.distinguishing_witness {
                let inputs_str: Vec<String> =
                    w.inputs.iter().map(|(k, v)| format!("{} = {}", k, v)).collect();
                let mut ce = w.inputs.clone();
                ce.insert("impl_output".into(), w.impl_output.clone());
                ce.insert("degenerate_output".into(), w.degenerate_output.clone());
                (
                    Some(format!(
                        "distinguishing input: {}; impl = {} vs {} = {}",
                        inputs_str.join(", "),
                        w.impl_output,
                        d.candidate,
                        w.degenerate_output
                    )),
                    ce,
                )
            } else {
                (
                    Some(format!(
                        "no SMT distinguishing input vs implementation body found; review whether `{}` is intentionally permitted",
                        d.candidate
                    )),
                    BTreeMap::new(),
                )
            };
            findings.push(SpecAuditFinding {
                kind: SpecAuditKind::DegenerateAllowed,
                code: "W0467".into(),
                fn_name: d.fn_name.clone(),
                file: d.file.clone(),
                line: d.line,
                col: d.col,
                message: d.message.clone(),
                detail,
                counterexample,
            });
            degenerate_allowed.push(d);
        }
        for reason in probe.unknown_reasons {
            summary.unknown += 1;
            findings.push(SpecAuditFinding {
                kind: SpecAuditKind::Unknown,
                code: "W0467".into(),
                fn_name: f.name.clone(),
                file: format_source_file(program, span.file_id),
                line: span.line,
                col: span.col,
                message: format!(
                    "degenerate-implementation probe (`--probe-degenerate`) on `{}` is undetermined (Fail-Closed)",
                    f.name
                ),
                detail: Some(reason),
                counterexample: BTreeMap::new(),
            });
        }
    }

    ctx.fn_state.cur_fn_name = prev_fn_name;
    ctx.fn_state.cur_fn_span = prev_fn_span;
    ctx.fn_state.cur_file_id = prev_file_id;
    snap.restore(ctx);
}

/// Runs the full Phase 3B.1 Spec Sufficiency Audit across all in-scope functions, impl methods,
/// and trait method specifications in `program`.
pub fn run_spec_audit(
    program: &Program,
    report: Option<&CheckReport>,
    opts: &SpecAuditOptions,
) -> SpecAuditReport {
    let mut ctx = CheckerCtx::new(program);
    ctx.smt.audit_desugared_nodes = std::sync::Arc::new(
        program
            .node_provenance
            .iter()
            .filter_map(|(id, p)| p.desugar_origin.as_ref().map(|_| *id))
            .collect(),
    );
    let non_witness_fns = compute_non_witness_fns(program, &ctx, report);
    let mut summary = SpecAuditSummary::default();
    let mut proved_unique_fns = BTreeSet::new();
    let mut degenerate_allowed = Vec::new();
    let mut findings = Vec::new();

    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if !should_skip_fn(program, f, opts) {
                    audit_single_fn(
                        program,
                        &mut ctx,
                        f,
                        &[],
                        &non_witness_fns,
                        report,
                        opts,
                        &mut summary,
                        &mut proved_unique_fns,
                        &mut degenerate_allowed,
                        &mut findings,
                    );
                }
            }
            Item::Impl(imp) => {
                let tname = type_head_name(&imp.target_ty);
                for m in &imp.methods {
                    let mut concrete = subst_fn_self(m, &imp.target_ty);
                    concrete.name = format!("{}::{}", tname, m.name);
                    if !should_skip_fn(program, &concrete, opts) {
                        audit_single_fn(
                            program,
                            &mut ctx,
                            &concrete,
                            &imp.attrs,
                            &non_witness_fns,
                            report,
                            opts,
                            &mut summary,
                            &mut proved_unique_fns,
                            &mut degenerate_allowed,
                            &mut findings,
                        );
                    }
                }
            }
            Item::Interface(iface) => {
                for m in &iface.methods {
                    let synth = interface_method_to_fn(iface, m);
                    if !should_skip_fn(program, &synth, opts) {
                        audit_single_fn(
                            program,
                            &mut ctx,
                            &synth,
                            &iface.attrs,
                            &non_witness_fns,
                            report,
                            opts,
                            &mut summary,
                            &mut proved_unique_fns,
                            &mut degenerate_allowed,
                            &mut findings,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    SpecAuditReport {
        format: SPEC_AUDIT_FORMAT.into(),
        schema_version: SPEC_AUDIT_SCHEMA_VERSION,
        target: opts.target.clone(),
        summary,
        proved_unique_fns: proved_unique_fns.into_iter().collect(),
        degenerate_allowed,
        findings,
    }
}
