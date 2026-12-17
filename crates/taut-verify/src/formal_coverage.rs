//! Orthogonal Formal Verification Coverage (`taut check --formal-coverage`, `taut coverage`).
//!
//! Strictly enforces `docs/DECISIONS.md` **D-53**:
//! - Per-layer outcomes (`proved_l0_fast`, `proved_l1_smt`, `proved_lean4`, `unknown`,
//!   `runtime_checked`) are ALWAYS reported separately across every safety category, function,
//!   module, and project summary — heterogeneous proof layers are NEVER summed into a single
//!   conflated total.
//! - Functional specification coverage (`functional_spec_proved`, `safety_only_proved`,
//!   `unverified`) and the Trust Boundary Surface (`unsafe`, `extern`, `@verify.opaque`,
//!   `@verify.assume`, `@verify.model_check`) are tracked orthogonally with exact file:line locations.

use crate::checker::{CheckReport, Diagnostic, ProofTier};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast::*;

pub const FORMAL_COVERAGE_SCHEMA_VERSION: u32 = 1;
pub const FORMAL_COVERAGE_FORMAT: &str = "taut-formal-coverage-v1";

pub const SAFETY_CATEGORIES: &[&str] = &[
    "bounds",
    "overflow",
    "div0",
    "match_exhaustive",
    "linear",
    "assert",
    "precondition",
    "postcondition",
    "invariant",
];

/// Strictly separated per-layer obligation counts (`D-53`: NEVER sums heterogeneous proof layers).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SafetyCategoryCounts {
    pub proved_l0_fast: usize,
    pub proved_l1_smt: usize,
    pub proved_lean4: usize,
    pub unknown: usize,
    pub runtime_checked: usize,
}

impl SafetyCategoryCounts {
    pub fn add_assign(&mut self, other: &Self) {
        self.proved_l0_fast += other.proved_l0_fast;
        self.proved_l1_smt += other.proved_l1_smt;
        self.proved_lean4 += other.proved_lean4;
        self.unknown += other.unknown;
        self.runtime_checked += other.runtime_checked;
    }

    pub fn is_empty(&self) -> bool {
        self.proved_l0_fast == 0
            && self.proved_l1_smt == 0
            && self.proved_lean4 == 0
            && self.unknown == 0
            && self.runtime_checked == 0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FunctionalSpecClass {
    /// Has >= 1 proved `ensures` postcondition (or `record ... where` invariant preservation/establishment).
    FunctionalSpecProved,
    /// Has `requires` / parameter type refinements (or `decreases`) only, with 0 `ensures`.
    PreconditionOnly,
    /// Checked for runtime safety only (0 `ensures`, 0 `requires`, 0 parameter refinements).
    SafetyOnlyProved,
    /// Contains unverified trust boundaries (`unsafe`, `extern`, `@verify.assume`) or unknown/refuted obligations.
    Unverified,
}

impl FunctionalSpecClass {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::FunctionalSpecProved => "functional_spec_proved",
            Self::PreconditionOnly => "precondition_only",
            Self::SafetyOnlyProved => "safety_only_proved",
            Self::Unverified => "unverified",
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionalSpecSummary {
    /// Legacy alias for `postcondition_proved` (now honestly excludes `requires`-only functions).
    pub functional_spec_proved: usize,
    /// Legacy alias for `safety_only` (functions with 0 `ensures` and 0 `requires`).
    pub safety_only_proved: usize,
    pub unverified: usize,
    pub total_functions: usize,
    /// Honest breakdown (Phase 3.0): functions with >= 1 `ensures` (or record `where` preservation) proved.
    #[serde(default)]
    pub postcondition_proved: usize,
    /// Honest breakdown (Phase 3.0): functions with `requires`/type refinements only (0 `ensures`).
    #[serde(default)]
    pub precondition_only: usize,
    /// Honest breakdown (Phase 3.0): functions checked for runtime safety only (0 `ensures`, 0 `requires`).
    #[serde(default)]
    pub safety_only: usize,
    /// Orthogonal count of functions anchored to Lean 4 domain theorem(s) via `@verify.pin` / `@verify.lean`.
    #[serde(default)]
    pub domain_theorem_pinned: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct TrustBoundarySite {
    pub kind: String,
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub symbol: String,
    pub detail: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrustBoundarySummary {
    pub unsafe_blocks: usize,
    pub unsafe_fns: usize,
    pub extern_decls: usize,
    pub extern_calls: usize,
    pub verify_opaque: usize,
    pub verify_assume: usize,
    pub model_check_safety: usize,
    pub model_check_negative_controls: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionFormalCoverage {
    pub symbol: String,
    pub module: String,
    pub file: String,
    pub start_line: usize,
    pub end_line: usize,
    pub is_pub: bool,
    pub is_pure: bool,
    pub has_explicit_spec: bool,
    #[serde(default)]
    pub has_postcondition_spec: bool,
    #[serde(default)]
    pub has_precondition_only: bool,
    #[serde(default)]
    pub has_domain_theorem_pin: bool,
    pub has_lean4_proof: bool,
    pub has_unsafe: bool,
    pub has_extern_call: bool,
    pub has_opaque: bool,
    pub has_assume: bool,
    pub spec_class: FunctionalSpecClass,
    pub safety_by_category: BTreeMap<String, SafetyCategoryCounts>,
    pub unknown_count: usize,
    pub refuted_count: usize,
    pub trust_boundaries: Vec<String>,
    /// Per-line formal badges (`L0`, `Z3`, `Lean`, `Spec`, `Unsafe`, `Unknown`) for dual-gutter UI.
    pub line_badges: BTreeMap<usize, Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleFormalCoverage {
    pub module: String,
    pub file: String,
    pub safety_by_category: BTreeMap<String, SafetyCategoryCounts>,
    pub functional_spec_summary: FunctionalSpecSummary,
    pub trust_boundary_count: usize,
    pub unknown_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FormalCoverageReport {
    pub schema_version: u32,
    pub format: String,
    /// Explicitly affirms `D-53` compliance: heterogeneous proof layers are never summed.
    pub d53_non_conflating: bool,
    pub target: String,
    pub safety_by_category: BTreeMap<String, SafetyCategoryCounts>,
    pub functional_spec_summary: FunctionalSpecSummary,
    pub trust_boundary_summary: TrustBoundarySummary,
    pub trust_boundaries: Vec<TrustBoundarySite>,
    pub modules: Vec<ModuleFormalCoverage>,
    pub functions: Vec<FunctionFormalCoverage>,
    pub total_unknown: usize,
    pub unproved_unsafe_count: usize,
    /// Per-file, per-line formal badges for dual-gutter HTML rendering.
    pub file_line_badges: BTreeMap<String, BTreeMap<usize, Vec<String>>>,
}

#[derive(Debug, Clone, Default)]
pub struct FormalCoverageOptions {
    pub target: String,
    pub include_std: bool,
    pub include_test_files: bool,
}

fn empty_category_map() -> BTreeMap<String, SafetyCategoryCounts> {
    let mut m = BTreeMap::new();
    for &cat in SAFETY_CATEGORIES {
        m.insert(cat.to_string(), SafetyCategoryCounts::default());
    }
    m
}

fn is_std_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files
        .get(file_id as usize)
        .is_some_and(|p| crate::db::canonical_std_rel_path(p).is_some())
}

fn is_test_file_path(path: &str) -> bool {
    let norm = path.replace('\\', "/");
    let fname = norm.rsplit('/').next().unwrap_or(&norm);
    fname.ends_with("_test.taut") || fname.ends_with("_test.taut.md")
}

fn source_file_path(prog: &Program, file_id: u32) -> String {
    prog.source_files
        .get(file_id as usize)
        .cloned()
        .unwrap_or_else(|| "<input>".to_string())
}

fn module_name_for_path(path: &str) -> String {
    if let Some(rel) = crate::db::canonical_std_rel_path(path) {
        return rel.trim_end_matches(".taut").replace('/', ".");
    }
    let norm = path.replace('\\', "/");
    let parts: Vec<&str> = norm.split('/').filter(|s| !s.is_empty()).collect();
    if parts.len() >= 2 {
        format!(
            "{}/{}",
            parts[parts.len() - 2],
            parts[parts.len() - 1]
        )
    } else {
        parts.last().copied().unwrap_or("<input>").to_string()
    }
}

fn is_unknown_diag(d: &Diagnostic) -> bool {
    matches!(d.code.as_str(), "V1005" | "E0411" | "E0441" | "E0443" | "E0462")
        || d.notes.iter().any(|n| n.contains("verdict: undetermined"))
}

fn is_refuted_diag(d: &Diagnostic) -> bool {
    !is_unknown_diag(d)
        && (d.code == "V1004"
            || !d.counterexample.is_empty()
            || d.notes.iter().any(|n| n.contains("verdict: refuted"))
            || matches!(
                d.code.as_str(),
                "E0402"
                    | "E0404"
                    | "E0405"
                    | "E0410"
                    | "E0412"
                    | "E0415"
                    | "E0420"
                    | "E0421"
                    | "E0433"
                    | "E0440"
                    | "E0442"
                    | "E0444"
                    | "E0460"
                    | "E0461"
            ))
}

/// Maps a `ProofRecord` description to one of the 9 canonical safety categories.
pub fn classify_proof_category(obligation: &str) -> &'static str {
    let lower = obligation.to_ascii_lowercase();
    if lower.contains("lean4 certified")
        || lower.contains("ensures")
        || lower.contains("induction")
        || lower.contains("unique_result")
    {
        "postcondition"
    } else if lower.contains("in bounds") || lower.contains("array index") || lower.contains("slice") {
        "bounds"
    } else if lower.contains("overflow")
        || lower.contains("shift count")
        || lower.contains("negation")
        || lower.contains("min / -1")
    {
        "overflow"
    } else if lower.contains("denominator != 0") || lower.contains("nonzero") || lower.contains("div") {
        "div0"
    } else if lower.contains("exhaustive") || lower.contains("match") {
        "match_exhaustive"
    } else if lower.contains("linear") || lower.contains("@mem.fip") || lower.contains("@mem.arena") {
        "linear"
    } else if lower.contains("assert") {
        "assert"
    } else if lower.contains("invariant")
        || lower.contains("mutate(")
        || lower.contains("decreases")
        || lower.contains("where")
    {
        "invariant"
    } else {
        "precondition"
    }
}

fn classify_diag_category(d: &Diagnostic) -> &'static str {
    match d.code.as_str() {
        "E0410" | "E0411" => "bounds",
        "E0415" => "overflow",
        "E0430" => "div0",
        "E0301" => "match_exhaustive",
        "E0821" => "linear",
        "E0402" => "assert",
        "E0401" | "E0404" | "E0412" | "E0416" => "precondition",
        "E0405" | "V1004" | "V1005" => "postcondition",
        "E0420" | "E0421" | "E0433" => "invariant",
        _ => classify_proof_category(&d.message),
    }
}

#[derive(Default)]
struct FnAstScan {
    index_nodes: Vec<taut_syntax::NodeId>,
    arith_nodes: Vec<taut_syntax::NodeId>,
    div_nodes: Vec<taut_syntax::NodeId>,
    try_cast_nodes: Vec<taut_syntax::NodeId>,
    match_count: usize,
    unsafe_block_spans: Vec<taut_syntax::Span>,
    extern_call_sites: Vec<(String, taut_syntax::Span)>,
    max_line: usize,
}

fn scan_block_ast(block: &Block, extern_names: &BTreeSet<String>, out: &mut FnAstScan) {
    out.max_line = out.max_line.max(block.span.line);
    for s in &block.stmts {
        scan_stmt_ast(s, extern_names, out);
    }
    if let Some(tail) = &block.tail {
        scan_expr_ast(tail, extern_names, out);
    }
}

fn scan_stmt_ast(stmt: &Stmt, extern_names: &BTreeSet<String>, out: &mut FnAstScan) {
    match stmt {
        Stmt::Let { value, span, .. }
        | Stmt::LetTuple { value, span, .. }
        | Stmt::LetRecord { value, span, .. } => {
            out.max_line = out.max_line.max(span.line);
            scan_expr_ast(value, extern_names, out);
        }
        Stmt::Assign {
            target,
            value,
            span,
            ..
        } => {
            out.max_line = out.max_line.max(span.line);
            scan_expr_ast(target, extern_names, out);
            scan_expr_ast(value, extern_names, out);
        }
        Stmt::Return { value, span } => {
            out.max_line = out.max_line.max(span.line);
            if let Some(v) = value {
                scan_expr_ast(v, extern_names, out);
            }
        }
        Stmt::Assert { cond, span, .. } => {
            out.max_line = out.max_line.max(span.line);
            scan_expr_ast(cond, extern_names, out);
        }
        Stmt::Phase { body, span, .. }
        | Stmt::Defer { body, span } => {
            out.max_line = out.max_line.max(span.line);
            scan_block_ast(body, extern_names, out);
        }
        Stmt::While {
            cond, body, span, ..
        } => {
            out.max_line = out.max_line.max(span.line);
            scan_expr_ast(cond, extern_names, out);
            scan_block_ast(body, extern_names, out);
        }
        Stmt::For {
            iter,
            step,
            body,
            span,
            ..
        } => {
            out.max_line = out.max_line.max(span.line);
            scan_expr_ast(iter, extern_names, out);
            if let Some(st) = step {
                scan_expr_ast(st, extern_names, out);
            }
            scan_block_ast(body, extern_names, out);
        }
        Stmt::Break { value, span, .. } => {
            out.max_line = out.max_line.max(span.line);
            if let Some(v) = value {
                scan_expr_ast(v, extern_names, out);
            }
        }
        Stmt::Continue { span, .. } => {
            out.max_line = out.max_line.max(span.line);
        }
        Stmt::Ghost { span, .. } => {
            out.max_line = out.max_line.max(span.line);
        }
        Stmt::Expr { expr, span, .. } => {
            out.max_line = out.max_line.max(span.line);
            scan_expr_ast(expr, extern_names, out);
        }
    }
}

fn scan_expr_ast(expr: &Expr, extern_names: &BTreeSet<String>, out: &mut FnAstScan) {
    out.max_line = out.max_line.max(expr.span.line);
    match &expr.kind {
        ExprKind::Index { target, index } => {
            out.index_nodes.push(expr.id);
            scan_expr_ast(target, extern_names, out);
            scan_expr_ast(index, extern_names, out);
        }
        ExprKind::Binary { op, left, right } => {
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                out.arith_nodes.push(expr.id);
            } else if matches!(op, BinOp::Div | BinOp::Mod) {
                out.div_nodes.push(expr.id);
            }
            scan_expr_ast(left, extern_names, out);
            scan_expr_ast(right, extern_names, out);
        }
        ExprKind::TryCast { expr: inner, .. } => {
            out.try_cast_nodes.push(expr.id);
            scan_expr_ast(inner, extern_names, out);
        }
        ExprKind::Unsafe(blk) => {
            out.unsafe_block_spans.push(expr.span);
            scan_block_ast(blk, extern_names, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            out.match_count += 1;
            scan_expr_ast(scrutinee, extern_names, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    scan_expr_ast(g, extern_names, out);
                }
                scan_expr_ast(&a.body, extern_names, out);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            scan_expr_ast(cond, extern_names, out);
            scan_block_ast(then_block, extern_names, out);
            if let Some(eb) = else_branch {
                scan_expr_ast(eb, extern_names, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) => scan_block_ast(b, extern_names, out),
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(cname) = &callee.kind
                && extern_names.contains(cname)
            {
                out.extern_call_sites.push((cname.clone(), expr.span));
            }
            scan_expr_ast(callee, extern_names, out);
            for a in args {
                scan_expr_ast(&a.value, extern_names, out);
            }
        }
        ExprKind::Lambda { body, .. } => scan_expr_ast(body, extern_names, out),
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. } => {
            scan_expr_ast(inner, extern_names, out);
        }
        ExprKind::Range { start, end } => {
            scan_expr_ast(start, extern_names, out);
            scan_expr_ast(end, extern_names, out);
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                scan_expr_ast(v, extern_names, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            scan_expr_ast(base, extern_names, out);
            for (_, v) in fields {
                scan_expr_ast(v, extern_names, out);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                scan_expr_ast(e, extern_names, out);
            }
        }
        _ => {}
    }
}

fn push_line_badge(map: &mut BTreeMap<usize, BTreeSet<String>>, line: usize, badge: &str) {
    if line > 0 {
        map.entry(line).or_default().insert(badge.to_string());
    }
}

fn expr_is_nonempty_dotted_ident(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Ident(s) => !s.is_empty(),
        ExprKind::Field { target, field } => {
            !field.is_empty() && expr_is_nonempty_dotted_ident(target)
        }
        _ => false,
    }
}

fn is_model_check_negative_control(attr: &Attr) -> bool {
    for a in &attr.args {
        if let Some(k) = &a.key {
            match k.as_str() {
                "expect_fail" | "negative_control" => {
                    if matches!(a.value.kind, ExprKind::Bool(true)) {
                        return true;
                    }
                }
                "expect_violation" => match &a.value.kind {
                    ExprKind::Bool(true) => return true,
                    ExprKind::Str(s) if !s.is_empty() => return true,
                    _ if expr_is_nonempty_dotted_ident(&a.value) => return true,
                    _ => {}
                },
                _ => {}
            }
        }
    }
    false
}

/// Computes the orthogonal Formal Verification Coverage report (`D-53` compliant).
pub fn build_formal_coverage_report(
    program: &Program,
    report: &CheckReport,
    opts: &FormalCoverageOptions,
) -> FormalCoverageReport {
    let mut extern_names: BTreeSet<String> = BTreeSet::new();
    let mut record_with_where: BTreeSet<String> = BTreeSet::new();
    let mut trust_sites: BTreeSet<TrustBoundarySite> = BTreeSet::new();
    let mut tb_summary = TrustBoundarySummary::default();

    for item in &program.items {
        match item {
            Item::ExternFn(ef) => {
                extern_names.insert(ef.name.clone());
                let file = source_file_path(program, ef.span.file_id);
                if (opts.include_std || !is_std_file(program, ef.span.file_id))
                    && (opts.include_test_files || !is_test_file_path(&file))
                {
                    tb_summary.extern_decls += 1;
                    trust_sites.insert(TrustBoundarySite {
                        kind: "extern_decl".into(),
                        file,
                        line: ef.span.line,
                        col: ef.span.col,
                        symbol: ef.name.clone(),
                        detail: format!("extern \"{}\" fn `{}`", ef.abi, ef.name),
                    });
                }
            }
            Item::Record(r) => {
                if !r.where_clauses.is_empty() {
                    record_with_where.insert(r.name.clone());
                }
                let file = source_file_path(program, r.span.file_id);
                if (opts.include_std || !is_std_file(program, r.span.file_id))
                    && (opts.include_test_files || !is_test_file_path(&file))
                {
                    for a in &r.attrs {
                        if a.name == "verify.model_check" {
                            let neg = is_model_check_negative_control(a);
                            if neg {
                                tb_summary.model_check_negative_controls += 1;
                            } else {
                                tb_summary.model_check_safety += 1;
                            }
                            trust_sites.insert(TrustBoundarySite {
                                kind: if neg {
                                    "model_check_negative_control".into()
                                } else {
                                    "model_check_safety".into()
                                },
                                file: file.clone(),
                                line: r.span.line,
                                col: r.span.col,
                                symbol: r.name.clone(),
                                detail: format!(
                                    "`@verify.model_check` ({}) on record `{}`",
                                    if neg { "negative_control" } else { "safety" },
                                    r.name
                                ),
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // Collect all non-test functions & methods in deterministic order.
    let mut fn_entries: Vec<(String, &FnDecl, bool)> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if f.is_test || f.is_comptime {
                    continue;
                }
                let file = source_file_path(program, f.span.file_id);
                if (!opts.include_std && is_std_file(program, f.span.file_id))
                    || (!opts.include_test_files && is_test_file_path(&file))
                {
                    continue;
                }
                fn_entries.push((f.name.clone(), f, false));
            }
            Item::Impl(imp) => {
                let owner = imp.target_ty.display_name();
                let owner_base = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.as_str(),
                    _ => owner.split('[').next().unwrap_or(owner.as_str()),
                };
                let owner_short = owner_base.rsplit('.').next().unwrap_or(owner_base);
                let owner_has_where =
                    record_with_where.contains(&owner) || record_with_where.contains(owner_base);
                let matches_owner_direct = |ty: &TypeExpr| -> bool {
                    match ty {
                        TypeExpr::Named { name, .. } => {
                            name == "Self"
                                || name == owner_base
                                || (!name.contains('.') && name == owner_short)
                        }
                        _ => {
                            let d = ty.display_name();
                            let d_base = d.split('[').next().unwrap_or(d.as_str());
                            d == "Self" || d == owner || d_base == owner_base
                        }
                    }
                };
                let returns_owner = |rt: &TypeExpr| -> bool {
                    if matches_owner_direct(rt) {
                        return true;
                    }
                    if let TypeExpr::Named { name, args, .. } = rt {
                        let short = name.rsplit('.').next().unwrap_or(name.as_str());
                        if matches!(short, "Result" | "Option")
                            && let Some(inner) = args.first()
                        {
                            return matches_owner_direct(inner);
                        }
                    }
                    false
                };
                for m in &imp.methods {
                    if m.is_test || m.is_comptime {
                        continue;
                    }
                    let file = source_file_path(program, m.span.file_id);
                    if (!opts.include_std && is_std_file(program, m.span.file_id))
                        || (!opts.include_test_files && is_test_file_path(&file))
                    {
                        continue;
                    }
                    let preserves_where = owner_has_where
                        && (m.params.iter().any(|p| p.is_inout && p.name == "self")
                            || m.ret_ty.as_ref().is_some_and(returns_owner));
                    fn_entries.push((format!("{}.{}", owner, m.name), m, preserves_where));
                }
            }
            _ => {}
        }
    }

    let mut global_safety = empty_category_map();
    let mut func_summary = FunctionalSpecSummary::default();
    let domain_resolver = taut_prove::TypeDomainResolver::from_program(program);
    let mut functions_out: Vec<FunctionFormalCoverage> = Vec::new();
    let mut mod_acc: BTreeMap<
        String,
        (
            String,
            BTreeMap<String, SafetyCategoryCounts>,
            FunctionalSpecSummary,
            usize,
            usize,
        ),
    > = BTreeMap::new();
    let mut file_line_badge_sets: BTreeMap<String, BTreeMap<usize, BTreeSet<String>>> =
        BTreeMap::new();
    let mut total_unknown = 0usize;
    let mut unproved_unsafe_count = 0usize;

    for (sym, f, owner_has_where) in fn_entries {
        let file = source_file_path(program, f.span.file_id);
        let module = module_name_for_path(&file);
        let mut scan = FnAstScan::default();
        scan.max_line = f.span.line;
        scan_block_ast(&f.body, &extern_names, &mut scan);
        let end_line = scan.max_line.max(f.span.line);

        let mut fn_safety = empty_category_map();
        let mut fn_line_badges: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        let mut fn_trust_labels: BTreeSet<String> = BTreeSet::new();
        let mut fn_tb_count = 0usize;

        let has_opaque = f.attrs.iter().any(|a| a.name == "verify.opaque");
        let has_assume = f
            .attrs
            .iter()
            .any(|a| matches!(a.name.as_str(), "verify.assume" | "verify.trusted" | "verify.skip"));
        let has_lean_attr = f
            .attrs
            .iter()
            .any(|a| taut_prove::lean4::is_verify_lean_attr_name(&a.name));
        let has_pin_attr = f
            .attrs
            .iter()
            .any(|a| taut_prove::lean4::is_verify_pin_attr_name(&a.name));

        if f.is_unsafe {
            tb_summary.unsafe_fns += 1;
            fn_tb_count += 1;
            fn_trust_labels.insert("unsafe_fn".into());
            push_line_badge(&mut fn_line_badges, f.span.line, "Unsafe");
            trust_sites.insert(TrustBoundarySite {
                kind: "unsafe_fn".into(),
                file: file.clone(),
                line: f.span.line,
                col: f.span.col,
                symbol: sym.clone(),
                detail: format!("`unsafe fn {}`", sym),
            });
        }
        for usp in &scan.unsafe_block_spans {
            tb_summary.unsafe_blocks += 1;
            fn_tb_count += 1;
            fn_trust_labels.insert("unsafe_block".into());
            push_line_badge(&mut fn_line_badges, usp.line, "Unsafe");
            trust_sites.insert(TrustBoundarySite {
                kind: "unsafe_block".into(),
                file: file.clone(),
                line: usp.line,
                col: usp.col,
                symbol: sym.clone(),
                detail: format!("`unsafe {{ ... }}` block inside `{}`", sym),
            });
        }
        for (callee, csp) in &scan.extern_call_sites {
            tb_summary.extern_calls += 1;
            fn_tb_count += 1;
            fn_trust_labels.insert(format!("extern_call:{}", callee));
            push_line_badge(&mut fn_line_badges, csp.line, "Unsafe");
            trust_sites.insert(TrustBoundarySite {
                kind: "extern_call".into(),
                file: file.clone(),
                line: csp.line,
                col: csp.col,
                symbol: sym.clone(),
                detail: format!("calls `extern` fn `{}` from `{}`", callee, sym),
            });
        }
        if has_opaque {
            tb_summary.verify_opaque += 1;
            fn_tb_count += 1;
            fn_trust_labels.insert("verify.opaque".into());
            trust_sites.insert(TrustBoundarySite {
                kind: "verify_opaque".into(),
                file: file.clone(),
                line: f.span.line,
                col: f.span.col,
                symbol: sym.clone(),
                detail: format!("`@verify.opaque` hides body of `{}`", sym),
            });
        }
        if has_assume {
            tb_summary.verify_assume += 1;
            fn_tb_count += 1;
            fn_trust_labels.insert("verify.assume".into());
            trust_sites.insert(TrustBoundarySite {
                kind: "verify_assume".into(),
                file: file.clone(),
                line: f.span.line,
                col: f.span.col,
                symbol: sym.clone(),
                detail: format!("`@verify.assume`/`skip`/`trusted` on `{}`", sym),
            });
        }
        for a in &f.attrs {
            if a.name == "verify.model_check" {
                let neg = is_model_check_negative_control(a);
                if neg {
                    tb_summary.model_check_negative_controls += 1;
                } else {
                    tb_summary.model_check_safety += 1;
                }
                fn_tb_count += 1;
                fn_trust_labels.insert("verify.model_check".into());
                trust_sites.insert(TrustBoundarySite {
                    kind: if neg {
                        "model_check_negative_control".into()
                    } else {
                        "model_check_safety".into()
                    },
                    file: file.clone(),
                    line: f.span.line,
                    col: f.span.col,
                    symbol: sym.clone(),
                    detail: format!(
                        "`@verify.model_check` ({}) on `{}`",
                        if neg { "negative_control" } else { "safety" },
                        sym
                    ),
                });
            }
        }

        // Attribute ProofRecords strictly by layer (NEVER summing layers!).
        let mut fn_has_lean4 = false;
        let mut fn_proved_div0 = 0usize;
        for p in &report.proofs {
            if p.span.file_id == f.span.file_id
                && p.span.start >= f.span.start
                && p.span.end <= f.span.end
            {
                let cat = classify_proof_category(&p.obligation);
                let bucket = fn_safety
                    .entry(cat.to_string())
                    .or_insert_with(SafetyCategoryCounts::default);
                if p.tier == ProofTier::Lean4Verified || p.obligation.starts_with("Lean4 certified") {
                    bucket.proved_lean4 += 1;
                    fn_has_lean4 = true;
                    push_line_badge(&mut fn_line_badges, p.span.line, "Lean");
                } else if p.tier == ProofTier::L0Fast {
                    bucket.proved_l0_fast += 1;
                    push_line_badge(&mut fn_line_badges, p.span.line, "L0");
                } else {
                    bucket.proved_l1_smt += 1;
                    push_line_badge(&mut fn_line_badges, p.span.line, "Z3");
                }
                if cat == "div0" {
                    fn_proved_div0 += 1;
                }
            }
        }

        // Count statically-unproved runtime checks from AST vs ProofSets.
        let unproved_indices = scan
            .index_nodes
            .iter()
            .filter(|nid| !report.mir.proved_safe_indices.contains_any_inst(**nid))
            .count();
        if unproved_indices > 0 {
            fn_safety.get_mut("bounds").unwrap().runtime_checked += unproved_indices;
        }
        let unproved_arith = scan
            .arith_nodes
            .iter()
            .filter(|nid| !report.mir.proved_no_overflow.contains_any_inst(**nid))
            .count();
        if unproved_arith > 0 {
            fn_safety.get_mut("overflow").unwrap().runtime_checked += unproved_arith;
        }
        let unproved_divs = scan.div_nodes.len().saturating_sub(fn_proved_div0);
        if unproved_divs > 0 {
            fn_safety.get_mut("div0").unwrap().runtime_checked += unproved_divs;
        }
        let unproved_casts = scan
            .try_cast_nodes
            .iter()
            .filter(|nid| !report.infallible_casts.contains_any_inst(**nid))
            .count();
        if unproved_casts > 0 {
            fn_safety.get_mut("precondition").unwrap().runtime_checked += unproved_casts;
        }

        // Attribute diagnostics (unknown vs refuted).
        let mut fn_unknown = 0usize;
        let mut fn_refuted = 0usize;
        for d in &report.diagnostics {
            if d.span.file_id == f.span.file_id
                && d.span.start >= f.span.start
                && d.span.end <= f.span.end
            {
                let cat = classify_diag_category(d);
                if is_unknown_diag(d) {
                    fn_unknown += 1;
                    fn_safety
                        .entry(cat.to_string())
                        .or_default()
                        .unknown += 1;
                    push_line_badge(&mut fn_line_badges, d.span.line, "Unknown");
                } else if is_refuted_diag(d) {
                    fn_refuted += 1;
                    push_line_badge(&mut fn_line_badges, d.span.line, "Unknown");
                }
            }
        }
        total_unknown += fn_unknown;

        let has_unsafe = f.is_unsafe || !scan.unsafe_block_spans.is_empty();
        let has_extern_call = !scan.extern_call_sites.is_empty();
        let has_postcondition_spec = !f.ensures.is_empty() || owner_has_where;
        let has_param_refinement = f.params.iter().any(|p| {
            p.predicate.is_some() || domain_resolver.resolve(&p.ty).has_alias_refinements()
        });
        let has_precondition_only = !has_postcondition_spec
            && (!f.requires.is_empty() || !f.decreases.is_empty() || has_param_refinement);
        let has_domain_theorem_pin = has_lean_attr || has_pin_attr;
        let has_explicit_spec =
            has_postcondition_spec || has_precondition_only || f.is_ghost || has_domain_theorem_pin;
        if has_explicit_spec {
            push_line_badge(&mut fn_line_badges, f.span.line, "Spec");
        }
        if has_unsafe && (!has_explicit_spec || fn_unknown > 0 || fn_refuted > 0) {
            unproved_unsafe_count += 1;
        }

        let spec_class = if fn_unknown > 0 || fn_refuted > 0 || has_unsafe || has_extern_call || has_assume {
            FunctionalSpecClass::Unverified
        } else if has_postcondition_spec {
            FunctionalSpecClass::FunctionalSpecProved
        } else if has_precondition_only {
            FunctionalSpecClass::PreconditionOnly
        } else {
            FunctionalSpecClass::SafetyOnlyProved
        };

        func_summary.total_functions += 1;
        if has_domain_theorem_pin {
            func_summary.domain_theorem_pinned += 1;
        }
        match spec_class {
            FunctionalSpecClass::FunctionalSpecProved => {
                func_summary.functional_spec_proved += 1;
                func_summary.postcondition_proved += 1;
            }
            FunctionalSpecClass::PreconditionOnly => {
                func_summary.precondition_only += 1;
            }
            FunctionalSpecClass::SafetyOnlyProved => {
                func_summary.safety_only_proved += 1;
                func_summary.safety_only += 1;
            }
            FunctionalSpecClass::Unverified => func_summary.unverified += 1,
        }

        for (cat, counts) in &fn_safety {
            global_safety
                .entry(cat.clone())
                .or_default()
                .add_assign(counts);
        }

        let mod_entry = mod_acc.entry(module.clone()).or_insert_with(|| {
            (
                file.clone(),
                empty_category_map(),
                FunctionalSpecSummary::default(),
                0,
                0,
            )
        });
        for (cat, counts) in &fn_safety {
            mod_entry
                .1
                .entry(cat.clone())
                .or_default()
                .add_assign(counts);
        }
        mod_entry.2.total_functions += 1;
        if has_domain_theorem_pin {
            mod_entry.2.domain_theorem_pinned += 1;
        }
        match spec_class {
            FunctionalSpecClass::FunctionalSpecProved => {
                mod_entry.2.functional_spec_proved += 1;
                mod_entry.2.postcondition_proved += 1;
            }
            FunctionalSpecClass::PreconditionOnly => {
                mod_entry.2.precondition_only += 1;
            }
            FunctionalSpecClass::SafetyOnlyProved => {
                mod_entry.2.safety_only_proved += 1;
                mod_entry.2.safety_only += 1;
            }
            FunctionalSpecClass::Unverified => mod_entry.2.unverified += 1,
        }
        mod_entry.3 += fn_tb_count;
        mod_entry.4 += fn_unknown;

        let file_entry = file_line_badge_sets.entry(file.clone()).or_default();
        let mut line_badges_vec: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        for (ln, set) in fn_line_badges {
            let file_ln = file_entry.entry(ln).or_default();
            for b in &set {
                file_ln.insert(b.clone());
            }
            line_badges_vec.insert(ln, set.into_iter().collect());
        }

        functions_out.push(FunctionFormalCoverage {
            symbol: sym,
            module,
            file,
            start_line: f.span.line,
            end_line,
            is_pub: f.is_pub,
            is_pure: f.is_pure,
            has_explicit_spec,
            has_postcondition_spec,
            has_precondition_only,
            has_domain_theorem_pin,
            has_lean4_proof: fn_has_lean4,
            has_unsafe,
            has_extern_call,
            has_opaque,
            has_assume,
            spec_class,
            safety_by_category: fn_safety,
            unknown_count: fn_unknown,
            refuted_count: fn_refuted,
            trust_boundaries: fn_trust_labels.into_iter().collect(),
            line_badges: line_badges_vec,
        });
    }

    functions_out.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.start_line.cmp(&b.start_line))
            .then_with(|| a.symbol.cmp(&b.symbol))
    });

    let modules: Vec<ModuleFormalCoverage> = mod_acc
        .into_iter()
        .map(
            |(module, (file, safety_by_category, functional_spec_summary, trust_boundary_count, unknown_count))| {
                ModuleFormalCoverage {
                    module,
                    file,
                    safety_by_category,
                    functional_spec_summary,
                    trust_boundary_count,
                    unknown_count,
                }
            },
        )
        .collect();

    let file_line_badges: BTreeMap<String, BTreeMap<usize, Vec<String>>> = file_line_badge_sets
        .into_iter()
        .map(|(f, lines)| {
            (
                f,
                lines
                    .into_iter()
                    .map(|(ln, set)| (ln, set.into_iter().collect()))
                    .collect(),
            )
        })
        .collect();

    FormalCoverageReport {
        schema_version: FORMAL_COVERAGE_SCHEMA_VERSION,
        format: FORMAL_COVERAGE_FORMAT.to_string(),
        d53_non_conflating: true,
        target: opts.target.clone(),
        safety_by_category: global_safety,
        functional_spec_summary: func_summary,
        trust_boundary_summary: tb_summary,
        trust_boundaries: trust_sites.into_iter().collect(),
        modules,
        functions: functions_out,
        total_unknown,
        unproved_unsafe_count,
        file_line_badges,
    }
}

impl FormalCoverageReport {
    /// Evaluates fail-closed CI gate thresholds and returns human-readable violation messages.
    pub fn evaluate_gates(
        &self,
        max_unknown: Option<usize>,
        fail_on_unproved_unsafe: bool,
    ) -> Vec<String> {
        let mut violations = Vec::new();
        if let Some(limit) = max_unknown
            && self.total_unknown > limit
        {
            violations.push(format!(
                "formal coverage gate failed: {} unknown obligation(s) exceed --max-unknown {}",
                self.total_unknown, limit
            ));
        }
        if fail_on_unproved_unsafe && self.unproved_unsafe_count > 0 {
            violations.push(format!(
                "formal coverage gate failed: {} function(s) contain unproved `unsafe` (--fail-on-unproved-unsafe)",
                self.unproved_unsafe_count
            ));
        }
        violations
    }

    pub fn to_json_pretty(&self) -> String {
        serde_json::to_string_pretty(self).unwrap_or_else(|_| "{}".to_string())
    }

    pub fn render_summary(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "Formal Verification Coverage (`{}`) [D-53 strict per-layer reporting]\n",
            self.target
        ));
        out.push_str("  Safety Obligations by Category (layers NEVER summed):\n");
        out.push_str(&format!(
            "    {:<18} {:>8} {:>8} {:>8} {:>8} {:>10}\n",
            "Category", "L0Fast", "L1-SMT", "Lean4", "Unknown", "RuntimeChk"
        ));
        for &cat in SAFETY_CATEGORIES {
            let c = self
                .safety_by_category
                .get(cat)
                .cloned()
                .unwrap_or_default();
            out.push_str(&format!(
                "    {:<18} {:>8} {:>8} {:>8} {:>8} {:>10}\n",
                cat, c.proved_l0_fast, c.proved_l1_smt, c.proved_lean4, c.unknown, c.runtime_checked
            ));
        }
        let fs = &self.functional_spec_summary;
        out.push_str(&format!(
            "  Functional Spec Coverage ({} functions): postcondition_proved={} (functional_spec_proved={}), precondition_only={}, safety_only={} (safety_only_proved={}), domain_theorem_pinned={}, unverified={}\n",
            fs.total_functions,
            fs.postcondition_proved,
            fs.functional_spec_proved,
            fs.precondition_only,
            fs.safety_only,
            fs.safety_only_proved,
            fs.domain_theorem_pinned,
            fs.unverified
        ));
        let tb = &self.trust_boundary_summary;
        out.push_str(&format!(
            "  Trust Boundary Surface: unsafe_blocks={}, unsafe_fns={}, extern_decls={}, extern_calls={}, @verify.opaque={}, @verify.assume={}, @verify.model_check=(safety={}, neg_ctrl={})\n",
            tb.unsafe_blocks,
            tb.unsafe_fns,
            tb.extern_decls,
            tb.extern_calls,
            tb.verify_opaque,
            tb.verify_assume,
            tb.model_check_safety,
            tb.model_check_negative_controls
        ));
        out
    }

    pub fn render_markdown(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "## Formal Verification Coverage (`{}`)\n\n",
            self.target
        ));
        out.push_str(
            "> Strictly complies with `D-53`: proof layers (`L0Fast`, `L1-SMT`, `Lean4`, `Unknown`, `Runtime Checked`) are reported separately and never summed across heterogeneous solvers.\n\n",
        );
        out.push_str("### 1. Safety Obligations by Category\n\n");
        out.push_str("| Category | L0Fast | L1-SMT (Z3) | Lean 4 | Unknown | Runtime Checked |\n");
        out.push_str("|---|---:|---:|---:|---:|---:|\n");
        for &cat in SAFETY_CATEGORIES {
            let c = self
                .safety_by_category
                .get(cat)
                .cloned()
                .unwrap_or_default();
            out.push_str(&format!(
                "| `{}` | {} | {} | {} | {} | {} |\n",
                cat, c.proved_l0_fast, c.proved_l1_smt, c.proved_lean4, c.unknown, c.runtime_checked
            ));
        }
        let fs = &self.functional_spec_summary;
        out.push_str("\n### 2. Functional Spec Coverage\n\n");
        out.push_str("| Classification | Functions |\n|---|---:|\n");
        out.push_str(&format!(
            "| `postcondition_proved` (`functional_spec_proved`) | {} |\n| `precondition_only` | {} |\n| `safety_only` (`safety_only_proved`) | {} |\n| `domain_theorem_pinned` (orthogonal `@verify.pin`/`@verify.lean`) | {} |\n| `unverified` | {} |\n| **Total non-test functions** | **{}** |\n",
            fs.postcondition_proved,
            fs.precondition_only,
            fs.safety_only,
            fs.domain_theorem_pinned,
            fs.unverified,
            fs.total_functions
        ));
        let tb = &self.trust_boundary_summary;
        out.push_str("\n### 3. Trust Boundary Surface\n\n");
        out.push_str("| Boundary | Count |\n|---|---:|\n");
        out.push_str(&format!(
            "| `unsafe` blocks | {} |\n| `unsafe fn` | {} |\n| `extern` decls | {} |\n| `extern` calls | {} |\n| `@verify.opaque` | {} |\n| `@verify.assume` | {} |\n| `@verify.model_check` (safety) | {} |\n| `@verify.model_check` (negative controls) | {} |\n",
            tb.unsafe_blocks,
            tb.unsafe_fns,
            tb.extern_decls,
            tb.extern_calls,
            tb.verify_opaque,
            tb.verify_assume,
            tb.model_check_safety,
            tb.model_check_negative_controls
        ));
        if !self.trust_boundaries.is_empty() {
            out.push_str("\n| Kind | Location | Symbol | Detail |\n|---|---|---|---|\n");
            for s in &self.trust_boundaries {
                out.push_str(&format!(
                    "| `{}` | `{}:{}` | `{}` | {} |\n",
                    s.kind, s.file, s.line, s.symbol, s.detail
                ));
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checker::check_program;

    #[test]
    fn formal_coverage_d53_non_conflating_and_trust_boundaries() {
        let src = r#"
extern "C" fn raw_c_helper(x Int) Int

pub pure fn abs_nonneg(x Int) Int
    requires x >= -1000 && x <= 1000
    ensures result >= 0
{
    if x < 0 { 0 - x } else { x }
}

pub fn plain_add(a Int, b Int) Int {
    a + b
}

pub fn raw_bridge(x Int) Int {
    unsafe {
        raw_c_helper(x)
    }
}

@test
fn test_ignored_in_formal_cov() {
    assert abs_nonneg(-3) == 3
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let report = check_program(&prog);
        assert!(report.ok, "diags: {:?}", report.diagnostics);

        let fc = build_formal_coverage_report(
            &prog,
            &report,
            &FormalCoverageOptions {
                target: "sample.taut".into(),
                include_std: false,
                include_test_files: false,
            },
        );
        assert!(fc.d53_non_conflating);
        // `@test` must be excluded from non-test function counts.
        assert_eq!(fc.functional_spec_summary.total_functions, 3);
        assert_eq!(fc.functional_spec_summary.functional_spec_proved, 1); // abs_nonneg
        assert_eq!(fc.functional_spec_summary.safety_only_proved, 1); // plain_add
        assert_eq!(fc.functional_spec_summary.unverified, 1); // raw_bridge (unsafe + extern call)
        assert_eq!(fc.trust_boundary_summary.unsafe_blocks, 1);
        assert_eq!(fc.trust_boundary_summary.extern_decls, 1);
        assert_eq!(fc.trust_boundary_summary.extern_calls, 1);
        assert_eq!(fc.unproved_unsafe_count, 1);

        // Strict D-53 check: JSON MUST NOT contain any conflated `total_proved` field.
        let json = fc.to_json_pretty();
        assert!(!json.contains("\"total_proved\""), "D-53 violated: found conflated total_proved in:\n{}", json);
        assert!(json.contains("\"proved_l0_fast\""));
        assert!(json.contains("\"proved_l1_smt\""));
        assert!(json.contains("\"proved_lean4\""));
        assert!(json.contains("\"runtime_checked\""));

        // Fail-closed gate check for `--fail-on-unproved-unsafe`.
        let gate_errs = fc.evaluate_gates(Some(0), true);
        assert_eq!(gate_errs.len(), 1);
        assert!(gate_errs[0].contains("unproved `unsafe`"));
    }
}
