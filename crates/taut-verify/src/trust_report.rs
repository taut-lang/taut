//! 3D Trust-Cone Health Receipt raw metric extraction (`taut check --trust-report`).
//!
//! Collects raw counts across the 3 orthogonal formal health dimensions:
//!   1. Residual Trap Density (bounds / overflow / div-zero / narrowing-cast / unwrap per KLOC)
//!   2. Trust-Cone Surface Ratio (proved clean functions vs unsafe / extern / @verify.trusted / assumptions)
//!   3. Proof Engine Breakdown (`D-53` strictly non-conflating: L0-fast, L1-SMT, Proof-Kernel re-checked, Lean 4 pinned)
//!
//! `taut check --trust-report` feeds `TrustConeRawInput` JSON into Pure-Taut
//! `packages/taut-kernel/trust_report.taut` (`D-75`) for canonical aggregation & rendering.

use crate::checker::{CheckReport, ProofTier};
use crate::db::canonical_std_rel_path;
use crate::formal_coverage::{FormalCoverageOptions, build_formal_coverage_report};
use crate::trap_report::collect_residual_traps;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use taut_prove::{ObligationClassCounts, ObligationKind};
use taut_syntax::{Attr, Span, ast::*};

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrustConeRawInput {
    pub target: String,
    pub verified_ok: bool,
    pub loc: usize,
    pub bounds_eliminated: usize,
    pub bounds_residual: usize,
    pub overflow_eliminated: usize,
    pub overflow_residual: usize,
    pub div_zero_eliminated: usize,
    pub div_zero_residual: usize,
    pub cast_eliminated: usize,
    pub cast_residual: usize,
    pub unwrap_eliminated: usize,
    pub unwrap_residual: usize,
    pub total_fns: usize,
    pub proved_fns: usize,
    pub unsafe_fns: usize,
    pub extern_decls: usize,
    pub trusted_fns: usize,
    pub assumed_sites: usize,
    pub unproved_fns: usize,
    pub l0_fast_count: usize,
    pub l1_smt_count: usize,
    pub kernel_rechecked: usize,
    /// Legacy compatibility count equal to `domain_theorem_pinned_fns` (no longer conflated with `lean4_certified_contracts`).
    pub lean4_pinned_count: usize,
    /// Actual local `ensures` obligations discharged via Lean 4 kernel receipts during `taut check`.
    #[serde(default)]
    pub lean4_certified_contracts: usize,
    /// Honest coverage: functions checked for runtime safety only (0 `ensures`, 0 `requires`).
    #[serde(default)]
    pub safety_only_fns: usize,
    /// Honest coverage: functions with `requires` / type constraints only (0 `ensures`).
    #[serde(default)]
    pub precondition_only_fns: usize,
    /// Honest coverage: functions with >= 1 `ensures` (or record `where` preservation) proved.
    #[serde(default)]
    pub postcondition_proved_fns: usize,
    /// Orthogonal count: functions anchored to independent Lean domain theorem(s) via `@verify.pin` / `@verify.lean`.
    #[serde(default)]
    pub domain_theorem_pinned_fns: usize,
    /// Canonical 5-class obligation taxonomy counts (`Safety`, `FunctionalContract`, `StateTransition`, `DomainTheorem`, `TranslationValidation`).
    #[serde(default)]
    pub obligation_classes: ObligationClassCounts,
}

#[derive(Debug, Clone, Default)]
pub struct TrustReportOptions {
    pub target: String,
    pub include_std: bool,
    pub include_tests: bool,
    /// Optional MIR <-> LLVM/Kova `--validate-lowering` obligation count to include in `obligation_classes`.
    pub translation_validation_count: usize,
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

fn is_in_scope(prog: &Program, file_id: u32, opts: &TrustReportOptions) -> bool {
    if !opts.include_std && is_std_file(prog, file_id) {
        return false;
    }
    if !opts.include_tests && is_test_file(prog, file_id) {
        return false;
    }
    true
}

fn count_unwrap_expr(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            let mut n = match &callee.kind {
                ExprKind::Field { target, field } => {
                    let hit = usize::from(matches!(field.as_str(), "unwrap" | "expect"));
                    hit + count_unwrap_expr(target)
                }
                ExprKind::Ident(name) => usize::from(matches!(name.as_str(), "unwrap" | "expect")),
                _ => count_unwrap_expr(callee),
            };
            for a in args {
                n += count_unwrap_expr(&a.value);
            }
            n
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range {
            start: left,
            end: right,
        }
        | ExprKind::Index {
            target: left,
            index: right,
        } => count_unwrap_expr(left) + count_unwrap_expr(right),
        ExprKind::Unary { expr: i, .. }
        | ExprKind::Try(i)
        | ExprKind::Await(i)
        | ExprKind::Cast { expr: i, .. }
        | ExprKind::TryCast { expr: i, .. }
        | ExprKind::Field { target: i, .. }
        | ExprKind::TupleIndex { target: i, .. }
        | ExprKind::GenericInst { expr: i, .. }
        | ExprKind::Old(i) => count_unwrap_expr(i),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            count_unwrap_expr(cond)
                + count_unwrap_block(then_block)
                + else_branch.as_deref().map_or(0, count_unwrap_expr)
        }
        ExprKind::Match { scrutinee, arms } => {
            let mut n = count_unwrap_expr(scrutinee);
            for a in arms {
                if let Some(g) = &a.guard {
                    n += count_unwrap_expr(g);
                }
                n += count_unwrap_expr(&a.body);
            }
            n
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b) => count_unwrap_block(b),
        ExprKind::Tuple(es) | ExprKind::List(es) => es.iter().map(count_unwrap_expr).sum(),
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().map(|(_, v)| count_unwrap_expr(v)).sum()
        }
        ExprKind::Lambda { body, .. } => count_unwrap_expr(body),
        _ => 0,
    }
}

fn count_unwrap_block(b: &Block) -> usize {
    let mut n = 0usize;
    for s in &b.stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => n += count_unwrap_expr(value),
            Stmt::Assign { target, value, .. } => {
                n += count_unwrap_expr(target) + count_unwrap_expr(value);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Expr { expr: v, .. } => {
                n += count_unwrap_expr(v);
            }
            Stmt::While { cond, body, .. } => {
                n += count_unwrap_expr(cond) + count_unwrap_block(body);
            }
            Stmt::For { iter, body, .. } => {
                n += count_unwrap_expr(iter) + count_unwrap_block(body);
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                n += count_unwrap_block(body);
            }
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        n += count_unwrap_expr(t);
    }
    n
}

fn fn_has_attr(attrs: &[Attr], target: &str) -> bool {
    let short = target.rsplit('.').next().unwrap_or(target);
    attrs.iter().any(|a| {
        a.name == target || a.name == short || a.name.ends_with(&format!(".{}", short))
    })
}

fn count_target_loc(prog: &Program, opts: &TrustReportOptions) -> usize {
    let mut active_fids: BTreeSet<u32> = BTreeSet::new();
    let mut fallback_max_line: usize = 0;
    for item in &prog.items {
        let sp = match item {
            Item::Fn(f) => f.span,
            Item::Impl(imp) => imp.span,
            Item::Record(r) => r.span,
            Item::Enum(e) => e.span,
            Item::Const(c) => c.span,
            Item::TypeAlias(t) => t.span,
            Item::Interface(i) => i.span,
            Item::ExternFn(ex) => ex.span,
            _ => Span::default(),
        };
        if is_in_scope(prog, sp.file_id, opts) {
            active_fids.insert(sp.file_id);
            fallback_max_line = fallback_max_line.max(sp.line);
            if let Item::Fn(f) = item {
                fallback_max_line = fallback_max_line.max(f.body.span.line);
            }
        }
    }
    let mut loc = 0usize;
    for fid in &active_fids {
        if let Some(path) = prog.source_files.get(*fid as usize)
            && let Ok(src) = std::fs::read_to_string(path)
        {
            for line in src.lines() {
                let t = line.trim();
                if !t.is_empty() && !t.starts_with("//") {
                    loc += 1;
                }
            }
        }
    }
    if loc == 0 {
        fallback_max_line.max(1)
    } else {
        loc
    }
}

/// Computes the canonical 5-class `ObligationClassCounts` (`Safety`, `FunctionalContract`,
/// `StateTransition`, `DomainTheorem`, `TranslationValidation`) shared by `TrustReport` and
/// `VerificationReceipt` without double-counting trap-elimination `ProofSet`s vs `ProofRecord`s.
pub fn compute_obligation_classes(
    prog: &Program,
    report: &CheckReport,
    include_std: bool,
    include_tests: bool,
    model_check_safety: usize,
    domain_theorem_pinned: usize,
    translation_validation_count: usize,
) -> ObligationClassCounts {
    let opts = TrustReportOptions {
        target: String::new(),
        include_std,
        include_tests,
        translation_validation_count,
    };
    let traps = collect_residual_traps(prog, report, include_std);
    let mut counts = ObligationClassCounts::default();
    let mut bounds_recs = 0usize;
    let mut overflow_recs = 0usize;
    let mut div0_recs = 0usize;
    let mut cast_recs = 0usize;
    let mut other_safety_recs = 0usize;

    for p in &report.proofs {
        if !is_in_scope(prog, p.span.file_id, &opts) {
            continue;
        }
        let kind = ObligationKind::classify_proof(&p.obligation, p.tier);
        if kind == ObligationKind::Safety {
            let lower = p.obligation.to_ascii_lowercase();
            if lower.contains("in bounds") || lower.contains("array index") || lower.contains("slice") {
                bounds_recs += 1;
            } else if lower.contains("overflow") || lower.contains("shift count") {
                overflow_recs += 1;
            } else if lower.contains("denominator != 0") || lower.contains("nonzero") {
                div0_recs += 1;
            } else if lower.contains("fits in") || lower.contains("cast") {
                cast_recs += 1;
            } else {
                other_safety_recs += 1;
            }
        } else {
            counts.increment(kind);
        }
    }

    counts.safety = bounds_recs.max(traps.summary.bounds_eliminated)
        + overflow_recs.max(traps.summary.overflow_eliminated)
        + div0_recs.max(traps.summary.div_zero_eliminated)
        + cast_recs.max(traps.summary.cast_eliminated)
        + other_safety_recs;
    counts.state_transition += model_check_safety;
    counts.domain_theorem += domain_theorem_pinned;
    counts.translation_validation += translation_validation_count;
    counts
}

/// Extracts raw 3D Trust-Cone metrics from a verified `Program` and `CheckReport`.
pub fn extract_trust_cone_raw(
    prog: &Program,
    report: &CheckReport,
    opts: &TrustReportOptions,
) -> TrustConeRawInput {
    let traps = collect_residual_traps(prog, report, opts.include_std);
    let fc = build_formal_coverage_report(
        prog,
        report,
        &FormalCoverageOptions {
            target: opts.target.clone(),
            include_std: opts.include_std,
            include_test_files: opts.include_tests,
        },
    );

    let mut unwrap_residual = 0usize;
    let mut trusted_fns = 0usize;
    let mut pinned_fns = 0usize;
    let mut inspect_fn = |f: &FnDecl| {
        if !is_in_scope(prog, f.span.file_id, opts) {
            return;
        }
        if !opts.include_tests && f.attrs.iter().any(|a| a.name == "test") {
            return;
        }
        if f.is_ghost {
            return;
        }
        unwrap_residual += count_unwrap_block(&f.body);
        if fn_has_attr(&f.attrs, "verify.trusted") {
            trusted_fns += 1;
        }
        if fn_has_attr(&f.attrs, "verify.pin") || fn_has_attr(&f.attrs, "verify.lean") {
            pinned_fns += 1;
        }
    };
    for item in &prog.items {
        match item {
            Item::Fn(f) => inspect_fn(f),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    inspect_fn(m);
                }
            }
            _ => {}
        }
    }

    let mut l0_fast_count = 0usize;
    let mut l1_smt_count = 0usize;
    let mut lean4_certified = 0usize;
    for p in &report.proofs {
        if !is_in_scope(prog, p.span.file_id, opts) {
            continue;
        }
        if p.tier == ProofTier::Lean4Verified || p.obligation.starts_with("Lean4 certified") {
            lean4_certified += 1;
        } else {
            match p.tier {
                ProofTier::L0Fast => l0_fast_count += 1,
                ProofTier::L1Smt => l1_smt_count += 1,
                ProofTier::Lean4Verified => lean4_certified += 1,
            }
        }
    }

    let kernel_rechecked_raw = report
        .summary
        .farkas_kernel_audited
        .max(report.kernel_witnesses.len());
    let kernel_rechecked = if opts.include_std {
        kernel_rechecked_raw
    } else {
        let target_auto = l0_fast_count + l1_smt_count;
        kernel_rechecked_raw.min(target_auto)
    };

    let total_fns = fc.functional_spec_summary.total_functions;
    let unproved_fns = fc.functional_spec_summary.unverified;
    let safety_only_fns = fc.functional_spec_summary.safety_only;
    let precondition_only_fns = fc.functional_spec_summary.precondition_only;
    let postcondition_proved_fns = fc.functional_spec_summary.postcondition_proved;
    let domain_theorem_pinned_fns = fc.functional_spec_summary.domain_theorem_pinned.max(pinned_fns);
    let obligation_classes = compute_obligation_classes(
        prog,
        report,
        opts.include_std,
        opts.include_tests,
        fc.trust_boundary_summary.model_check_safety,
        domain_theorem_pinned_fns,
        opts.translation_validation_count,
    );
    let unsafe_fns = fc.functions.iter().filter(|f| f.has_unsafe).count();
    let extern_decls = fc.trust_boundary_summary.extern_decls;
    let assumed_sites =
        fc.trust_boundary_summary.verify_assume + fc.trust_boundary_summary.verify_opaque;
    let proved_fns = fc
        .functions
        .iter()
        .filter(|f| {
            f.spec_class != crate::formal_coverage::FunctionalSpecClass::Unverified
                && !f.has_unsafe
                && !f.has_extern_call
                && !f.has_assume
                && !f.has_opaque
        })
        .count()
        .saturating_sub(trusted_fns);

    // Phase 3.0 honest separation: keep `domain_theorem_pinned_fns` strictly distinct from
    // `lean4_certified_contracts` (never conflating them via `.max(...)`).
    let lean4_pinned_count = domain_theorem_pinned_fns;

    TrustConeRawInput {
        target: opts.target.clone(),
        verified_ok: report.ok,
        loc: count_target_loc(prog, opts),
        bounds_eliminated: traps.summary.bounds_eliminated,
        bounds_residual: traps.summary.bounds_residual,
        overflow_eliminated: traps.summary.overflow_eliminated,
        overflow_residual: traps.summary.overflow_residual,
        div_zero_eliminated: traps.summary.div_zero_eliminated,
        div_zero_residual: traps.summary.div_zero_residual,
        cast_eliminated: traps.summary.cast_eliminated,
        cast_residual: traps.summary.cast_residual,
        unwrap_eliminated: 0,
        unwrap_residual,
        total_fns,
        proved_fns,
        unsafe_fns,
        extern_decls,
        trusted_fns,
        assumed_sites,
        unproved_fns,
        l0_fast_count,
        l1_smt_count,
        kernel_rechecked,
        lean4_pinned_count,
        lean4_certified_contracts: lean4_certified,
        safety_only_fns,
        precondition_only_fns,
        postcondition_proved_fns,
        domain_theorem_pinned_fns,
        obligation_classes,
    }
}

impl TrustConeRawInput {
    pub fn to_json_string(&self) -> String {
        serde_json::to_string_pretty(self).unwrap_or_else(|_| "{}".to_string())
    }
}
