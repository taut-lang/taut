//! S5 Foundation · Native Automatic Symbolic Harness Synthesis (`taut check --autoharness`).
//!
//! Inspired by AWS Kani `Autoharness`: automatically synthesizes symbolic verification harnesses
//! for every target-scope `pub fn` (and `pub` method) assuming ONLY its declared parameter types,
//! parameter `where` predicates, and function `requires` clauses, then checks for:
//!   - 0 residual bounds traps (OOB)
//!   - 0 residual overflow traps (signed/unsigned arithmetic, shift, negation)
//!   - 0 residual div-by-zero traps
//!   - 0 residual narrowing-cast traps
//! and produces **concrete shrunk Z3 counterexamples** for each residual trap site.

use crate::checker::{CheckConfig, CheckReport, check_program_with_config};
use crate::db::canonical_std_rel_path;
use crate::trap_report::{ResidualTrapSite, TrapKind, collect_residual_traps};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taut_prove::smt::{SmtOutcome, SmtQuery};
use taut_syntax::{ScalarKind, Span, ast::*};

pub const AUTOHARNESS_FORMAT: &str = "taut-autoharness-v1";

#[derive(Debug, Clone, Default)]
pub struct AutoharnessOptions {
    pub target: String,
    pub include_std: bool,
    pub include_tests: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AutoharnessTrapFinding {
    pub kind: TrapKind,
    pub line: usize,
    pub col: usize,
    pub op: String,
    pub reason: String,
    pub counterexample: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AutoharnessFnResult {
    pub fn_name: String,
    pub file: String,
    pub line: usize,
    pub proved_clean: bool,
    #[serde(default)]
    pub unverified_dep: bool,
    pub residual_traps: Vec<AutoharnessTrapFinding>,
    pub errors: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AutoharnessReport {
    pub format: String,
    pub schema_version: u32,
    pub target: String,
    #[serde(default)]
    pub program_verified_ok: bool,
    pub total_harnesses: usize,
    pub proved_clean: usize,
    pub with_residual_traps: usize,
    #[serde(default)]
    pub with_unverified_deps: usize,
    pub functions: Vec<AutoharnessFnResult>,
}

fn is_std_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files
        .get(file_id as usize)
        .is_some_and(|p| canonical_std_rel_path(p).is_some())
}

fn is_test_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files.get(file_id as usize).is_some_and(|p| {
        let norm = p.replace('\\', "/");
        let name = norm.rsplit('/').next().unwrap_or(&norm);
        name.ends_with("_test.taut") || name.ends_with("_test.taut.md")
    })
}

fn is_harness_candidate(prog: &Program, f: &FnDecl, opts: &AutoharnessOptions) -> bool {
    if !f.is_pub || f.is_ghost || !f.type_params.is_empty() {
        return false;
    }
    if f.name == "main" {
        return false;
    }
    if !opts.include_std && is_std_file(prog, f.span.file_id) {
        return false;
    }
    if !opts.include_tests
        && (is_test_file(prog, f.span.file_id) || f.attrs.iter().any(|a| a.name == "test"))
    {
        return false;
    }
    if f.attrs
        .iter()
        .any(|a| matches!(a.name.as_str(), "verify.trusted" | "verify.model_check"))
    {
        return false;
    }
    true
}

fn find_expr_at_span<'a>(blk: &'a Block, start: usize, end: usize) -> Option<&'a Expr> {
    fn visit_expr<'a>(e: &'a Expr, start: usize, end: usize) -> Option<&'a Expr> {
        if e.span.start == start && e.span.end == end {
            return Some(e);
        }
        match &e.kind {
            ExprKind::Binary { left, right, .. }
            | ExprKind::Range {
                start: left,
                end: right,
            }
            | ExprKind::Index {
                target: left,
                index: right,
            } => visit_expr(left, start, end).or_else(|| visit_expr(right, start, end)),
            ExprKind::Unary { expr: i, .. }
            | ExprKind::Cast { expr: i, .. }
            | ExprKind::TryCast { expr: i, .. }
            | ExprKind::Try(i)
            | ExprKind::Await(i)
            | ExprKind::Field { target: i, .. }
            | ExprKind::TupleIndex { target: i, .. }
            | ExprKind::MatchPred { scrutinee: i, .. } => visit_expr(i, start, end),
            ExprKind::Call { callee, args } => visit_expr(callee, start, end)
                .or_else(|| args.iter().find_map(|a| visit_expr(&a.value, start, end))),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => visit_expr(cond, start, end)
                .or_else(|| find_expr_at_span(then_block, start, end))
                .or_else(|| else_branch.as_deref().and_then(|eb| visit_expr(eb, start, end))),
            ExprKind::Match { scrutinee, arms } => visit_expr(scrutinee, start, end).or_else(|| {
                arms.iter().find_map(|a| {
                    a.guard
                        .as_ref()
                        .and_then(|g| visit_expr(g, start, end))
                        .or_else(|| visit_expr(&a.body, start, end))
                })
            }),
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                find_expr_at_span(b, start, end)
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                es.iter().find_map(|x| visit_expr(x, start, end))
            }
            ExprKind::RecordLit { fields, .. } => {
                fields.iter().find_map(|(_, v)| visit_expr(v, start, end))
            }
            _ => None,
        }
    }
    for s in &blk.stmts {
        let hit = match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. }
            | Stmt::Expr { expr: value, .. } => visit_expr(value, start, end),
            Stmt::Assign { target, value, .. } => {
                visit_expr(target, start, end).or_else(|| visit_expr(value, start, end))
            }
            Stmt::Return { value: Some(v), .. } => visit_expr(v, start, end),
            Stmt::While { cond, body, .. } => {
                visit_expr(cond, start, end).or_else(|| find_expr_at_span(body, start, end))
            }
            Stmt::For { iter, body, .. } => {
                visit_expr(iter, start, end).or_else(|| find_expr_at_span(body, start, end))
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                find_expr_at_span(body, start, end)
            }
            _ => None,
        };
        if hit.is_some() {
            return hit;
        }
    }
    blk.tail
        .as_deref()
        .and_then(|t| visit_expr(t, start, end))
}

fn scalar_kind_for_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeAliasDecl>) -> Option<ScalarKind> {
    let mut cur = ty;
    for _ in 0..8 {
        if let TypeExpr::Named { name, args, .. } = cur {
            if args.is_empty() {
                if let Some(sk) = ScalarKind::from_name(name) {
                    return Some(sk);
                }
                if let Some(a) = aliases.get(name) {
                    cur = &a.base;
                    continue;
                }
            }
        }
        break;
    }
    None
}

fn make_int_lit(v: i64, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Int(v),
        span: sp,
        id: Default::default(),
    }
}

fn make_bin(op: BinOp, left: Expr, right: Expr, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        span: sp,
        id: Default::default(),
    }
}

/// Synthesizes a concrete shrunk Z3 counterexample violating a residual trap site inside `f`
/// under ONLY `f`'s declared parameter types, parameter `where` predicates, and `requires`.
fn synthesize_trap_counterexample(
    prog: &Program,
    f: &FnDecl,
    trap: &ResidualTrapSite,
    aliases: &BTreeMap<String, TypeAliasDecl>,
    records: &BTreeMap<String, RecordDecl>,
) -> BTreeMap<String, String> {
    let Some(site_expr) = find_expr_at_span(&f.body, trap.span_start, trap.span_end) else {
        return BTreeMap::new();
    };
    let mut pure_fns = BTreeMap::new();
    for item in &prog.items {
        if let Item::Fn(pf) = item
            && pf.is_pure
        {
            pure_fns.insert(pf.name.clone(), pf.clone());
        }
    }
    let mut q = SmtQuery::new(pure_fns).with_type_aliases(aliases.clone());
    q.speculative = false; // Enables our 2-step counterexample shrinking!
    q.rlimit = 150_000;
    let mut int_vars = BTreeSet::new();

    for p in &f.params {
        if let Some(sk) = scalar_kind_for_type(&p.ty, aliases)
            && sk.is_int()
        {
            q.declare_int(p.name.clone());
            q.set_int_var_kind(p.name.clone(), sk);
            int_vars.insert(p.name.clone());
            if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                if let Ok(lo64) = i64::try_from(lo) {
                    let _ = q.add_premise_expr(
                        &make_bin(
                            BinOp::Ge,
                            Expr {
                                kind: ExprKind::Ident(p.name.clone()),
                                span: p.span,
                                id: Default::default(),
                            },
                            make_int_lit(lo64, p.span),
                            p.span,
                        ),
                        &BTreeMap::new(),
                    );
                }
                if let Ok(hi64) = i64::try_from(hi) {
                    let _ = q.add_premise_expr(
                        &make_bin(
                            BinOp::Le,
                            Expr {
                                kind: ExprKind::Ident(p.name.clone()),
                                span: p.span,
                                id: Default::default(),
                            },
                            make_int_lit(hi64, p.span),
                            p.span,
                        ),
                        &BTreeMap::new(),
                    );
                }
            }
        } else if let TypeExpr::Named { name, .. } = &p.ty {
            if name == "Bool" {
                q.declare_bool(p.name.clone());
            } else if matches!(name.as_str(), "List" | "Text" | "Bytes" | "BytesSlice" | "Span" | "MutSpan") {
                let lk = format!("__len__{}", p.name);
                q.declare_int(lk.clone());
                int_vars.insert(lk);
            } else if let Some(rec) = records.get(name) {
                for fl in &rec.fields {
                    if let Some(sk) = scalar_kind_for_type(&fl.ty, aliases)
                        && sk.is_int()
                    {
                        let fk = format!("{}.{}", p.name, fl.name);
                        q.declare_int(fk.clone());
                        q.set_int_var_kind(fk.clone(), sk);
                        int_vars.insert(fk);
                    }
                }
            }
        }
        if let TypeExpr::Named { name, .. } = &p.ty
            && let Some(alias) = aliases.get(name)
            && let Some(pred) = &alias.predicate
        {
            let mut s = BTreeMap::new();
            s.insert("self".into(), p.name.clone());
            let _ = q.add_premise_expr(pred, &s);
        }
        if let Some(pred) = &p.predicate {
            let mut s = BTreeMap::new();
            s.insert("self".into(), p.name.clone());
            let _ = q.add_premise_expr(pred, &s);
        }
    }
    for req in &f.requires {
        let _ = q.add_premise_expr(req, &BTreeMap::new());
    }
    // Also add simple leading `let x = expr` bindings occurring strictly before the trap site.
    for st in &f.body.stmts {
        if let Stmt::Let {
            name, value, span, ..
        } = st
        {
            if span.end <= trap.span_start && !int_vars.contains(name) {
                q.declare_int(name.clone());
                if q.add_binding_eq(name, value, &BTreeMap::new()).is_ok() {
                    int_vars.insert(name.clone());
                }
            }
        }
    }

    let sp = site_expr.span;
    let goal: Option<Expr> = match (trap.kind, &site_expr.kind) {
        (TrapKind::BoundsCheck, ExprKind::Index { target, index }) => {
            let len_call = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("len".into()),
                        span: sp,
                        id: Default::default(),
                    }),
                    args: vec![CallArg {
                        name: None,
                        value: (**target).clone(),
                    }],
                },
                span: sp,
                id: Default::default(),
            };
            let ge0 = make_bin(BinOp::Ge, (**index).clone(), make_int_lit(0, sp), sp);
            let lt_len = make_bin(BinOp::Lt, (**index).clone(), len_call, sp);
            Some(make_bin(BinOp::And, ge0, lt_len, sp))
        }
        (
            TrapKind::IntOverflow,
            ExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                ..
            },
        ) => {
            let ge_min = make_bin(BinOp::Ge, site_expr.clone(), make_int_lit(i64::MIN, sp), sp);
            let le_max = make_bin(BinOp::Le, site_expr.clone(), make_int_lit(i64::MAX, sp), sp);
            Some(make_bin(BinOp::And, ge_min, le_max, sp))
        }
        (
            TrapKind::DivByZero,
            ExprKind::Binary {
                op: BinOp::Div | BinOp::Mod,
                right,
                ..
            },
        ) => Some(make_bin(BinOp::Ne, (**right).clone(), make_int_lit(0, sp), sp)),
        (TrapKind::NarrowingCast, ExprKind::Cast { expr: inner, ty, .. }) => {
            scalar_kind_for_type(ty, aliases)
                .and_then(|sk| Some((sk.min_i128()?, sk.max_i128()?)))
                .and_then(|(lo, hi)| {
                    let lo64 = i64::try_from(lo).ok()?;
                    let hi64 = i64::try_from(hi).ok()?;
                    let ge_lo = make_bin(BinOp::Ge, (**inner).clone(), make_int_lit(lo64, sp), sp);
                    let le_hi = make_bin(BinOp::Le, (**inner).clone(), make_int_lit(hi64, sp), sp);
                    Some(make_bin(BinOp::And, ge_lo, le_hi, sp))
                })
        }
        _ => None,
    };

    let Some(g) = goal else {
        return BTreeMap::new();
    };
    if q.set_goal_expr(&g, &BTreeMap::new()).is_err() {
        return BTreeMap::new();
    }
    match q.solve() {
        SmtOutcome::Counterexample(ce) => ce,
        _ => BTreeMap::new(),
    }
}

/// Runs S5 Automatic Symbolic Harness Verification (`--autoharness`) over every target-scope
/// `pub fn` and `pub` method in `prog`.
pub fn run_autoharness(prog: &Program, opts: &AutoharnessOptions) -> AutoharnessReport {
    let mut aug_prog = prog.clone();
    taut_syntax::assign_node_ids(&mut aug_prog);
    let mut targets: Vec<(String, String, usize, u32, usize, usize, FnDecl)> = Vec::new();
    let mut aliases = BTreeMap::new();
    let mut records = BTreeMap::new();
    for item in &aug_prog.items {
        match item {
            Item::TypeAlias(ta) => {
                aliases.insert(ta.name.clone(), ta.clone());
            }
            Item::Record(r) => {
                records.insert(r.name.clone(), r.clone());
            }
            _ => {}
        }
    }

    for item in &aug_prog.items {
        match item {
            Item::Fn(f) if is_harness_candidate(&aug_prog, f, opts) => {
                let file = aug_prog
                    .source_files
                    .get(f.span.file_id as usize)
                    .cloned()
                    .unwrap_or_else(|| opts.target.clone());
                targets.push((
                    f.name.clone(),
                    file,
                    f.span.line,
                    f.span.file_id,
                    f.span.start,
                    f.body.span.end.max(f.span.end),
                    f.clone(),
                ));
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if is_harness_candidate(&aug_prog, m, opts) {
                        let full_name = format!("{}.{}", imp.target_ty.display_name(), m.name);
                        let file = aug_prog
                            .source_files
                            .get(m.span.file_id as usize)
                            .cloned()
                            .unwrap_or_else(|| opts.target.clone());
                        targets.push((
                            full_name,
                            file,
                            m.span.line,
                            m.span.file_id,
                            m.span.start,
                            m.body.span.end.max(m.span.end),
                            m.clone(),
                        ));
                    }
                }
            }
            _ => {}
        }
    }

    let mut cfg = CheckConfig::for_cli();
    cfg.bypass_fn_cache = true;
    let report: CheckReport = check_program_with_config(&aug_prog, cfg);
    let trap_rep = collect_residual_traps(&aug_prog, &report, opts.include_std);

    let mut fn_results = Vec::with_capacity(targets.len());
    let mut proved_clean_count = 0usize;
    let mut with_residual_count = 0usize;
    let mut with_unverified_deps_count = 0usize;
    let program_has_errors = !report.ok;
    let first_program_error = report.diagnostics.iter().find(|d| d.code != "E0622").map(|d| {
        format!("[{}] line {}: {}", d.code, d.span.line, d.message)
    });

    for (fn_name, file, line, fid, f_start, f_end, fdecl) in targets {
        let mut findings = Vec::new();
        for t in &trap_rep.residual_traps {
            let matches_fn = t.file_id == fid
                && ((t.span_start >= f_start && t.span_start <= f_end) || t.function == fn_name);
            if !matches_fn {
                continue;
            }
            // Prefer any existing shrunk counterexample from verifier diagnostics at this span.
            let mut ce = report
                .diagnostics
                .iter()
                .find(|d| {
                    d.span.file_id == fid
                        && d.span.start == t.span_start
                        && !d.counterexample.is_empty()
                })
                .map(|d| d.counterexample.clone())
                .unwrap_or_default();
            if ce.is_empty() {
                ce = synthesize_trap_counterexample(prog, &fdecl, t, &aliases, &records);
            }
            findings.push(AutoharnessTrapFinding {
                kind: t.kind,
                line: t.line,
                col: t.col,
                op: t.op.clone(),
                reason: t.reason.clone(),
                counterexample: ce,
            });
        }

        // Capture non-E0622 verifier errors on this function (e.g. E0430 div0, V1004 ensures, E0460 vacuous).
        let mut errs = Vec::new();
        for d in &report.diagnostics {
            if d.code == "E0622" {
                continue;
            }
            if d.span.file_id == fid && d.span.start >= f_start && d.span.start <= f_end {
                let mut msg = format!("[{}] line {}: {}", d.code, d.span.line, d.message);
                if !d.counterexample.is_empty() {
                    let ce_str: Vec<String> = d
                        .counterexample
                        .iter()
                        .map(|(k, v)| format!("{} = {}", k, v))
                        .collect();
                    msg.push_str(&format!(" (counterexample: {})", ce_str.join(", ")));
                }
                errs.push(msg);
            }
        }

        // Fail-Closed Soundness: NEVER certify `[PROVED_CLEAN]` if overall program verification
        // failed (e.g. a private helper's `ensures` failed, making callers' assumptions unsound!).
        let unverified_dep = findings.is_empty() && errs.is_empty() && program_has_errors;
        if unverified_dep {
            let detail = first_program_error
                .as_deref()
                .unwrap_or("program verification failed");
            errs.push(format!(
                "unverified dependency/program error prevents certifying `proved_clean` (fail-closed): {}",
                detail
            ));
        }

        let clean = findings.is_empty() && errs.is_empty() && !program_has_errors;
        if clean {
            proved_clean_count += 1;
        } else if unverified_dep {
            with_unverified_deps_count += 1;
        } else {
            with_residual_count += 1;
        }
        fn_results.push(AutoharnessFnResult {
            fn_name,
            file,
            line,
            proved_clean: clean,
            unverified_dep,
            residual_traps: findings,
            errors: errs,
        });
    }

    AutoharnessReport {
        format: AUTOHARNESS_FORMAT.to_string(),
        schema_version: 1,
        target: opts.target.clone(),
        program_verified_ok: report.ok,
        total_harnesses: fn_results.len(),
        proved_clean: proved_clean_count,
        with_residual_traps: with_residual_count,
        with_unverified_deps: with_unverified_deps_count,
        functions: fn_results,
    }
}

impl AutoharnessReport {
    pub fn render_table(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "=== S5 Autoharness Verification Summary (`--autoharness`) — {} ===\n",
            self.target
        ));
        if self.with_unverified_deps > 0 {
            out.push_str(&format!(
                "Harnesses: {} total | proved_clean: {} | residual_traps: {} | unverified_dep: {}\n",
                self.total_harnesses,
                self.proved_clean,
                self.with_residual_traps,
                self.with_unverified_deps
            ));
        } else {
            out.push_str(&format!(
                "Harnesses: {} total | proved_clean: {} | residual_traps: {}\n",
                self.total_harnesses, self.proved_clean, self.with_residual_traps
            ));
        }
        if self.functions.is_empty() {
            out.push_str("  (no concrete `pub fn` harnesses found)\n");
            return out;
        }
        for f in &self.functions {
            if f.proved_clean {
                out.push_str(&format!(
                    "  [PROVED_CLEAN]    {:<32} ({}:{})  0 residual traps\n",
                    f.fn_name, f.file, f.line
                ));
            } else if f.unverified_dep {
                out.push_str(&format!(
                    "  [UNVERIFIED_DEP]  {:<32} ({}:{})  blocked by unverified program/callee error(s)\n",
                    f.fn_name, f.file, f.line
                ));
                for e in &f.errors {
                    out.push_str(&format!("      {}\n", e));
                }
            } else {
                out.push_str(&format!(
                    "  [RESIDUAL_TRAPS]  {:<32} ({}:{})  {} trap(s), {} error(s)\n",
                    f.fn_name,
                    f.file,
                    f.line,
                    f.residual_traps.len(),
                    f.errors.len()
                ));
                for t in &f.residual_traps {
                    let ce_suffix = if t.counterexample.is_empty() {
                        String::new()
                    } else {
                        let pairs: Vec<String> = t
                            .counterexample
                            .iter()
                            .map(|(k, v)| format!("{} = {}", k, v))
                            .collect();
                        format!(" | counterexample: {}", pairs.join(", "))
                    };
                    out.push_str(&format!(
                        "      line {}:{} [{}] `{}` — {}{}\n",
                        t.line,
                        t.col,
                        t.kind.label(),
                        t.op,
                        t.reason,
                        ce_suffix
                    ));
                }
                for e in &f.errors {
                    out.push_str(&format!("      {}\n", e));
                }
            }
        }
        out
    }

    pub fn to_json_pretty(&self) -> String {
        serde_json::to_string_pretty(self).unwrap_or_else(|_| "{}".to_string())
    }
}
