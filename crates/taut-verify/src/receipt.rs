//! SHA-256-sealed Verification Receipts (`taut-receipt-v1`) for Bounded Two-Surface Human Review.
//!
//! Inspired by adversarial vericoding threat models (e.g. Google Anneal):
//! 1. **Specification Surface**: computes a span/NodeId-invariant `spec_sha256` (direct signature
//!    and contracts) AND a full transitive `spec_cone_sha256` over every helper `fn`, `const`,
//!    `type`, `record`, and `enum` referenced by `requires`, `ensures`, parameter/return types,
//!    and `where` clauses. Editing an implementation body never perturbs `spec_cone_sha256`,
//!    whereas tampering with an upstream helper predicate immediately flips `spec_cone_sha256`.
//! 2. **Transitive Assumptions Ledger**: propagates `unsafe { ... }`, `unsafe fn`, `extern "C"`,
//!    `@ffi.c_src(...)`, `@verify.opaque`, and uncertified Z3-only L1 counts transitively across
//!    the call graph so hidden FFI/unsafe leaves cannot hide inside dependencies.

use crate::checker::{CheckReport, ProofTier};
use crate::formal_coverage::{FormalCoverageOptions, build_formal_coverage_report};
pub use crate::receipt_coverage::{
    AxiomPolicyStatus, CoverageVerdict, DEFAULT_APPROVED_AXIOMS, LayerCoverageEntry,
    LeanFormalMetrics, ProofEndpoint, ReceiptGateOptions, SkippedObligationEntry,
    build_kova_tv_coverage, build_lean4_export_coverage, build_lean4_export_failed_coverage,
    collect_tv_fn_metadata, compute_layer_coverage_sha256, evaluate_axiom_policy,
    evaluate_receipt_gates,
};
use crate::receipt_coverage::{
    build_frontend_smt_coverage, collect_unspec_pub_fns, verify_layer_coverage_integrity,
};
use crate::trust_report::compute_obligation_classes;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_prove::ObligationClassCounts;
use taut_syntax::ast::*;
use taut_syntax::{AstVisitor, walk_expr, walk_stmt, walk_type_expr};

pub const RECEIPT_SCHEMA_VERSION: u32 = 1;
pub const RECEIPT_FORMAT: &str = "taut-receipt-v1";

pub const TCB_MODULES: &[&str] = &[
    "crates/taut-prove/src/proof_kernel.rs",
    "crates/taut-prove/src/alethe.rs",
    "crates/taut-prove/src/dep_kernel.rs",
    "crates/taut-mir/src/lib.rs",
    "crates/taut-mir/src/cfg_audit.rs",
    "crates/taut-mir/src/eval.rs",
    "crates/taut-mir/src/eval_builtins.rs",
    "crates/taut-verify/src/receipt.rs",
    "crates/taut-verify/src/resolve.rs",
    "scripts/audit_proof_kernel_independent.py",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum ReceiptVerdict {
    ProvedClean,
    ProvedWithAssumptions,
    Tainted,
    Failed,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecSurfaceEntry {
    pub symbol: String,
    pub kind: String,
    pub is_pub: bool,
    pub file: String,
    pub spec_sha256: String,
    pub spec_cone_sha256: String,
    pub spec_cone_deps: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct AssumptionEntry {
    pub kind: String,
    pub symbol: String,
    pub target_symbol: String,
    pub transitive: bool,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ParanoidAuditReceipt {
    pub ok: bool,
    pub kernel_total: usize,
    pub kernel_verified: usize,
    pub dep_total: usize,
    pub dep_verified: usize,
    #[serde(default)]
    pub dep_theorems: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReceiptProofSummary {
    pub l0_fast: usize,
    pub l1_smt: usize,
    #[serde(default)]
    pub lean4_certified: usize,
    #[serde(default)]
    pub dep_kernel_certs: usize,
    #[serde(default)]
    pub dep_kernel_theorems: usize,
    pub total_proofs: usize,
    pub diagnostics_count: usize,
    pub disk_cache_hit: bool,
    pub mir_verify_enabled: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct FunctionVerificationBreakdown {
    pub symbol: String,
    pub file: String,
    pub is_pub: bool,
    pub applicable: usize,
    pub proved_lean4: usize,
    pub proved_z3_l0: usize,
    pub unknown: usize,
    pub skipped: usize,
    pub refuted: usize,
    pub trust_boundaries: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ModuleVerificationBreakdown {
    pub module: String,
    pub applicable: usize,
    pub proved_lean4: usize,
    pub proved_z3_l0: usize,
    pub unknown: usize,
    pub skipped: usize,
    pub refuted: usize,
    pub trust_boundaries: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ReceiptFunctionCoverage {
    /// Checked for runtime safety only (0 `ensures`, 0 `requires`).
    pub safety_only: usize,
    /// Has `requires` / parameter type refinements only (0 `ensures`).
    pub precondition_only: usize,
    /// Has >= 1 `ensures` (or record `where` invariant preservation) proved.
    pub postcondition_proved: usize,
    /// Anchored to independent Lean domain theorem(s) via `@verify.lean`.
    pub domain_theorem_pinned: usize,
    /// Contains unverified trust boundaries (`unsafe`, `extern`, `@verify.opaque`) or unknown/refuted obligations.
    pub unverified: usize,
    /// Local `ensures` obligations discharged via Lean 4 kernel receipts consumed during `taut check`.
    pub lean4_certified_contracts: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerificationReceipt {
    pub schema_version: u32,
    pub format: String,
    pub compiler_version: String,
    pub target: String,
    pub verdict: ReceiptVerdict,
    pub taint_reasons: Vec<String>,
    pub spec_surface_sha256: String,
    pub assumptions_sha256: String,
    pub proof_summary: ReceiptProofSummary,
    /// Optional dual-kernel `--paranoid` replay audit totals (Rust + Pure-Taut `taut-kernel`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub paranoid_audit: Option<ParanoidAuditReceipt>,
    /// Canonical 5-class obligation counts (`Safety`, `FunctionalContract`, `StateTransition`, `DomainTheorem`, `TranslationValidation`).
    #[serde(default)]
    pub obligation_classes: ObligationClassCounts,
    /// Honest per-function coverage breakdown separating `safety_only`, `precondition_only`,
    /// `postcondition_proved`, `domain_theorem_pinned`, and `lean4_certified_contracts`.
    #[serde(default)]
    pub function_coverage: ReceiptFunctionCoverage,
    /// Honest Lean 4 receipt state totals across in-scope functions (`Phase 3A.2`).
    #[serde(default)]
    pub lean4_receipt_states: taut_prove::LeanReceiptStateCounts,
    /// Per-function honest Lean 4 receipt details for `@verify.lean` functions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lean4_functions: Vec<taut_prove::LeanFunctionReceiptStatus>,
    #[serde(default)]
    pub module_breakdown: Vec<ModuleVerificationBreakdown>,
    #[serde(default)]
    pub function_breakdown: Vec<FunctionVerificationBreakdown>,
    #[serde(default)]
    pub trust_boundaries: Vec<String>,
    pub tcb_modules: Vec<String>,
    pub spec_surface: Vec<SpecSurfaceEntry>,
    pub assumptions: Vec<AssumptionEntry>,
    /// Optional Phase 4.1 read-only optimality audit section (`D-53`: strictly isolated from
    /// correctness `verdict`; omitted when `None` to preserve byte-exact legacy SHA-256 hashes).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub optimality: Option<taut_prove::optimality::OptimalityAuditSection>,
    /// Canonical SHA-256 binding over `layer_coverage` (omitted when empty for legacy compatibility).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub layer_coverage_sha256: String,
    /// Highest proof endpoint established by safety or lowering verification (e.g. `hir`, `mir`, `kir`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub safety_lowering_endpoint: Option<ProofEndpoint>,
    /// Highest proof endpoint established by a `Covered` functional-specification (`ensures`) layer
    /// (strictly separated from `safety_lowering_endpoint`; `None` when 0 functional `ensures` exist).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub functional_spec_endpoint: Option<ProofEndpoint>,
    /// Public non-test/non-ghost functions in scope lacking any functional `ensures` postcondition.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unspec_pub_fns: Vec<String>,
    /// Per-layer proof & endpoint coverage ledger (D-53 non-conflating, fail-closed).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub layer_coverage: Vec<LayerCoverageEntry>,
    /// SHA-256 seal over the canonical JSON of all fields above (with `receipt_sha256` empty).
    pub receipt_sha256: String,
}

impl VerificationReceipt {
    /// Recomputes the highest proof endpoint established by safety or lowering layers.
    pub fn compute_safety_lowering_endpoint(&self) -> Option<ProofEndpoint> {
        if self.verdict == ReceiptVerdict::Failed {
            return None;
        }
        self.layer_coverage
            .iter()
            .filter(|e| e.proves_safety_or_lowering())
            .map(|e| e.endpoint)
            .max()
    }

    /// Recomputes the highest proof endpoint established by a `Covered` functional-specification
    /// (`ensures`) layer — NEVER inflated by `NoObligations` or lowering-only TV layers.
    pub fn compute_functional_spec_endpoint(&self) -> Option<ProofEndpoint> {
        if self.verdict == ReceiptVerdict::Failed {
            return None;
        }
        self.layer_coverage
            .iter()
            .filter(|e| e.proves_functional_spec())
            .map(|e| e.endpoint)
            .max()
    }

    /// Highest proof endpoint established by safety or lowering verification.
    pub fn safety_lowering_endpoint(&self) -> Option<ProofEndpoint> {
        self.safety_lowering_endpoint
            .or_else(|| self.compute_safety_lowering_endpoint())
    }

    /// Highest proof endpoint established by functional specification (`ensures`) verification.
    pub fn functional_spec_endpoint(&self) -> Option<ProofEndpoint> {
        self.functional_spec_endpoint
            .or_else(|| self.compute_functional_spec_endpoint())
    }

    /// Highest proof endpoint achieved by a `Covered` layer (uncovered/no-obligations/budget-exhausted layers never count).
    pub fn achieved_endpoint(&self) -> Option<ProofEndpoint> {
        self.layer_coverage
            .iter()
            .filter(|e| match e.verdict {
                CoverageVerdict::Covered => true,
                CoverageVerdict::NoObligations
                | CoverageVerdict::Uncovered
                | CoverageVerdict::BudgetExhausted
                | CoverageVerdict::Failed => false,
            })
            .map(|e| e.endpoint)
            .max()
    }

    /// Appends a layer coverage entry, updates split endpoints & `layer_coverage_sha256`, and re-seals `receipt_sha256`.
    pub fn append_layer_coverage(&mut self, entry: LayerCoverageEntry) {
        self.layer_coverage.push(entry);
        self.reseal();
    }

    /// Recomputes `safety_lowering_endpoint`, `functional_spec_endpoint`, `layer_coverage_sha256`, and `receipt_sha256`.
    pub fn reseal(&mut self) {
        self.safety_lowering_endpoint = self.compute_safety_lowering_endpoint();
        self.functional_spec_endpoint = self.compute_functional_spec_endpoint();
        self.layer_coverage_sha256 = if self.layer_coverage.is_empty() {
            String::new()
        } else {
            compute_layer_coverage_sha256(&self.layer_coverage)
        };
        self.receipt_sha256 = compute_receipt_sha256(self);
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecConeDelta {
    pub symbol: String,
    pub kind: String,
    pub old_deps: Vec<String>,
    pub new_deps: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReceiptDiff {
    pub review_required: bool,
    pub old_verdict: ReceiptVerdict,
    pub new_verdict: ReceiptVerdict,
    pub added_specs: Vec<String>,
    pub removed_specs: Vec<String>,
    pub direct_spec_changes: Vec<String>,
    /// Signature/contracts unchanged (`spec_sha256` equal), but transitive dependency cone changed!
    pub indirect_spec_changes: Vec<SpecConeDelta>,
    pub added_assumptions: Vec<AssumptionEntry>,
    pub removed_assumptions: Vec<AssumptionEntry>,
    pub added_taints: Vec<String>,
    pub unchanged_specs_count: usize,
}

#[derive(Debug, Clone, Default)]
pub struct ReceiptBuildOptions {
    pub target: String,
    pub compiler_version: String,
    pub disk_cache_hit: bool,
    pub mir_verify_enabled: bool,
    pub include_std: bool,
    pub taint_reasons: Vec<String>,
    /// Optional count of `--validate-lowering` MIR <-> LLVM/Kova translation-validation proofs.
    pub translation_validation_count: usize,
    /// Optional `--paranoid` dual-kernel audit summary (both `kernel_proofs.json` and `dep_kernel_proofs.json`).
    pub paranoid_audit: Option<ParanoidAuditReceipt>,
    /// Optional Phase 4.1 read-only optimality audit section (never alters correctness `verdict`).
    pub optimality: Option<taut_prove::optimality::OptimalityAuditSection>,
    /// Additional per-layer coverage entries (e.g. `lean4_export`, `kova_mir_kir_tv`, `lean4_replay`).
    pub extra_layer_coverage: Vec<LayerCoverageEntry>,
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    format!("{:x}", h.finalize())
}

/// Recursively strips volatile source-location metadata (`span`, `id`) from a serialized AST
/// JSON value so spec hashes are invariant to comments, whitespace, line shifts, and `NodeId`
/// renumbering, while remaining 100% lossless over every semantic AST field.
fn strip_volatile_json(v: &mut serde_json::Value) {
    match v {
        serde_json::Value::Object(map) => {
            map.remove("span");
            map.remove("id");
            for val in map.values_mut() {
                strip_volatile_json(val);
            }
        }
        serde_json::Value::Array(arr) => {
            for item in arr {
                strip_volatile_json(item);
            }
        }
        _ => {}
    }
}

fn canonical_ast_json<T: Serialize>(value: &T) -> String {
    let mut v = serde_json::to_value(value).unwrap_or(serde_json::Value::Null);
    strip_volatile_json(&mut v);
    serde_json::to_string(&v).unwrap_or_default()
}

fn canonical_fn_spec_json(f: &FnDecl) -> String {
    // Strip `body` (implementation) so pure implementation edits NEVER perturb `spec_sha256`
    // unless this function is transitively referenced inside another item's specification cone.
    let mut clone = f.clone();
    clone.body = Block {
        stmts: Vec::new(),
        tail: None,
        span: clone.body.span,
    };
    canonical_ast_json(&clone)
}

fn is_std_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files
        .get(file_id as usize)
        .is_some_and(|p| crate::db::canonical_std_rel_path(p).is_some())
}

fn display_file(prog: &Program, file_id: u32) -> String {
    prog.source_files
        .get(file_id as usize)
        .map(|p| {
            if let Some(rel) = crate::db::canonical_std_rel_path(p) {
                rel
            } else {
                std::path::Path::new(p)
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned())
                    .unwrap_or_else(|| p.clone())
            }
        })
        .unwrap_or_else(|| "<memory>".into())
}

struct SymbolRefCollector<'a>(&'a mut BTreeSet<String>);

impl<'ast> AstVisitor<'ast> for SymbolRefCollector<'_> {
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_type_expr(&mut self, ty: &'ast TypeExpr) {
        match ty {
            TypeExpr::Named { name, .. } => {
                self.0.insert(name.clone());
            }
            TypeExpr::Dyn { interface, .. } => {
                self.0.insert(interface.clone());
            }
            TypeExpr::Tuple(_, _) | TypeExpr::Fn { .. } | TypeExpr::Array { .. } => {}
        }
        walk_type_expr(self, ty);
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Ident(s) => {
                self.0.insert(s.clone());
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(root) = &target.kind {
                    self.0.insert(format!("{}.{}", root, field));
                    self.0.insert(format!("{}::{}", root, field));
                }
            }
            ExprKind::RecordLit { name, .. } => {
                self.0.insert(name.clone());
            }
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Binary { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Call { .. }
            | ExprKind::GenericInst { .. }
            | ExprKind::TupleIndex { .. }
            | ExprKind::Index { .. }
            | ExprKind::Try(_)
            | ExprKind::Range { .. }
            | ExprKind::Lambda { .. }
            | ExprKind::RecordUpdate { .. }
            | ExprKind::Tuple(_)
            | ExprKind::List(_)
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::Cast { .. }
            | ExprKind::TryCast { .. }
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_)
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::MatchPred { .. }
            | ExprKind::Block(_)
            | ExprKind::Await(_)
            | ExprKind::Old(_)
            | ExprKind::Quantifier { .. }
            | ExprKind::UnitValue { .. } => {}
        }
        walk_expr(self, expr);
    }
}

fn collect_type_refs(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    SymbolRefCollector(out).visit_type_expr(ty);
}

fn collect_expr_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    SymbolRefCollector(out).visit_expr(expr);
}

fn collect_block_refs(blk: &Block, out: &mut BTreeSet<String>) {
    SymbolRefCollector(out).visit_block(blk);
}

fn block_has_unsafe(blk: &Block) -> bool {
    struct UnsafeFinder(bool);
    impl<'ast> AstVisitor<'ast> for UnsafeFinder {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if self.0 {
                return;
            }
            match stmt {
                Stmt::While { cond, body, .. } => {
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { iter, body, .. } => {
                    self.visit_expr(iter);
                    self.visit_block(body);
                }
                Stmt::Ghost { .. } | Stmt::Continue { .. } => {}
                Stmt::Let { .. }
                | Stmt::LetTuple { .. }
                | Stmt::LetRecord { .. }
                | Stmt::Assign { .. }
                | Stmt::Return { .. }
                | Stmt::Assert { .. }
                | Stmt::Phase { .. }
                | Stmt::Break { .. }
                | Stmt::Defer { .. }
                | Stmt::Expr { .. } => walk_stmt(self, stmt),
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            if matches!(expr.kind, ExprKind::Unsafe(_)) {
                self.0 = true;
                return;
            }
            walk_expr(self, expr);
        }
    }
    let mut v = UnsafeFinder(false);
    v.visit_block(blk);
    v.0
}

fn collect_fn_spec_seed_refs(f: &FnDecl, out: &mut BTreeSet<String>) {
    for p in &f.params {
        collect_type_refs(&p.ty, out);
        if let Some(pr) = &p.predicate {
            collect_expr_refs(pr, out);
        }
    }
    if let Some(rt) = &f.ret_ty {
        collect_type_refs(rt, out);
    }
    for req in &f.requires {
        collect_expr_refs(req, out);
    }
    for ens in &f.ensures {
        collect_expr_refs(ens, out);
    }
    for w in f.type_param_where.values() {
        collect_expr_refs(w, out);
    }
}

/// Computes a span/NodeId-invariant canonical SHA-256 over a full function declaration (including body).
/// Used as the S-Gate C `semantic_equiv:<sha256>` anchor when auditing semantics-preserving rewrites.
pub fn canonical_fn_body_sha256(f: &FnDecl) -> String {
    sha256_hex(canonical_ast_json(f).as_bytes())
}

struct ProgramDefs<'a> {
    fn_defs: BTreeMap<String, Vec<&'a FnDecl>>,
    const_defs: BTreeMap<String, &'a ConstDecl>,
    type_defs: BTreeMap<String, &'a TypeAliasDecl>,
    record_defs: BTreeMap<String, &'a RecordDecl>,
    enum_defs: BTreeMap<String, &'a EnumDecl>,
    extern_defs: BTreeMap<String, &'a ExternFnDecl>,
}

fn collect_program_defs(program: &Program) -> ProgramDefs<'_> {
    let mut defs = ProgramDefs {
        fn_defs: BTreeMap::new(),
        const_defs: BTreeMap::new(),
        type_defs: BTreeMap::new(),
        record_defs: BTreeMap::new(),
        enum_defs: BTreeMap::new(),
        extern_defs: BTreeMap::new(),
    };
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if !f.is_comptime {
                    defs.fn_defs.entry(f.name.clone()).or_default().push(f);
                }
            }
            Item::Impl(imp) => {
                let tn = imp.target_ty.display_name();
                for m in &imp.methods {
                    if !m.is_comptime {
                        defs.fn_defs
                            .entry(format!("{}::{}", tn, m.name))
                            .or_default()
                            .push(m);
                    }
                }
            }
            Item::Const(c) => {
                defs.const_defs.insert(c.name.clone(), c);
            }
            Item::TypeAlias(ta) => {
                defs.type_defs.insert(ta.name.clone(), ta);
            }
            Item::Record(r) => {
                defs.record_defs.insert(r.name.clone(), r);
            }
            Item::Enum(e) => {
                defs.enum_defs.insert(e.name.clone(), e);
            }
            Item::ExternFn(ef) => {
                defs.extern_defs.insert(ef.name.clone(), ef);
            }
            Item::Import { .. }
            | Item::Macro(_)
            | Item::AttrDecl(_)
            | Item::ComptimeBlock(_)
            | Item::MacroCall { .. }
            | Item::Interface(_)
            | Item::Bitfield(_)
            | Item::Union(_) => {}
        }
    }
    defs
}

fn compute_spec_surface(
    program: &Program,
    defs: &ProgramDefs<'_>,
    include_std: bool,
) -> Vec<SpecSurfaceEntry> {
    let compute_cone = |self_sym: &str,
                        direct_spec_json: &str,
                        seeds: BTreeSet<String>|
     -> (String, Vec<String>) {
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let mut queue: VecDeque<String> = seeds.into_iter().collect();
        let mut cone_payloads: BTreeMap<String, String> = BTreeMap::new();
        while let Some(sym) = queue.pop_front() {
            if sym == self_sym || !visited.insert(sym.clone()) {
                continue;
            }
            let mut next_refs = BTreeSet::new();
            let mut matched = false;
            if let Some(fs) = defs.fn_defs.get(&sym) {
                matched = true;
                // A function referenced inside a specification IS part of the spec's meaning:
                // hash its FULL FnDecl (including body!) so mutating helper predicates flips the cone!
                let mut chunks = Vec::with_capacity(fs.len());
                for f in fs {
                    chunks.push(canonical_ast_json(f));
                    collect_fn_spec_seed_refs(f, &mut next_refs);
                    collect_block_refs(&f.body, &mut next_refs);
                }
                cone_payloads.insert(format!("fn:{}", sym), chunks.join("|"));
            }
            if let Some(c) = defs.const_defs.get(&sym) {
                matched = true;
                cone_payloads.insert(format!("const:{}", sym), canonical_ast_json(c));
                collect_type_refs(&c.ty, &mut next_refs);
                collect_expr_refs(&c.value, &mut next_refs);
            }
            if let Some(ta) = defs.type_defs.get(&sym) {
                matched = true;
                cone_payloads.insert(format!("type:{}", sym), canonical_ast_json(ta));
                collect_type_refs(&ta.base, &mut next_refs);
                if let Some(p) = &ta.predicate {
                    collect_expr_refs(p, &mut next_refs);
                }
            }
            if let Some(r) = defs.record_defs.get(&sym) {
                matched = true;
                cone_payloads.insert(format!("record:{}", sym), canonical_ast_json(r));
                for fl in &r.fields {
                    collect_type_refs(&fl.ty, &mut next_refs);
                    if let Some(p) = &fl.predicate {
                        collect_expr_refs(p, &mut next_refs);
                    }
                    if let Some(d) = &fl.default {
                        collect_expr_refs(d, &mut next_refs);
                    }
                }
                for w in &r.where_clauses {
                    collect_expr_refs(w, &mut next_refs);
                }
            }
            if let Some(e) = defs.enum_defs.get(&sym) {
                matched = true;
                cone_payloads.insert(format!("enum:{}", sym), canonical_ast_json(e));
                for v in &e.variants {
                    for fl in &v.fields {
                        collect_type_refs(&fl.ty, &mut next_refs);
                    }
                }
            }
            if let Some(ef) = defs.extern_defs.get(&sym) {
                matched = true;
                cone_payloads.insert(format!("extern:{}", sym), canonical_ast_json(ef));
                for p in &ef.params {
                    collect_type_refs(&p.ty, &mut next_refs);
                }
                if let Some(rt) = &ef.ret_ty {
                    collect_type_refs(rt, &mut next_refs);
                }
            }
            if matched {
                for r in next_refs {
                    if !visited.contains(&r) {
                        queue.push_back(r);
                    }
                }
            }
        }
        let mut buf = String::new();
        buf.push_str("SPEC:");
        buf.push_str(direct_spec_json);
        for (k, v) in &cone_payloads {
            buf.push('\n');
            buf.push_str(k);
            buf.push('=');
            buf.push_str(v);
        }
        let dep_keys: Vec<String> = cone_payloads.keys().cloned().collect();
        (sha256_hex(buf.as_bytes()), dep_keys)
    };

    let mut spec_surface: Vec<SpecSurfaceEntry> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if f.is_comptime || (!include_std && is_std_file(program, f.span.file_id)) {
                    continue;
                }
                let direct = canonical_fn_spec_json(f);
                let mut seeds = BTreeSet::new();
                collect_fn_spec_seed_refs(f, &mut seeds);
                let (cone_hash, deps) = compute_cone(&f.name, &direct, seeds);
                spec_surface.push(SpecSurfaceEntry {
                    symbol: f.name.clone(),
                    kind: if f.is_ghost { "ghost_fn" } else { "fn" }.into(),
                    is_pub: f.is_pub,
                    file: display_file(program, f.span.file_id),
                    spec_sha256: sha256_hex(direct.as_bytes()),
                    spec_cone_sha256: cone_hash,
                    spec_cone_deps: deps,
                });
            }
            Item::Impl(imp) => {
                let tn = imp.target_ty.display_name();
                for m in &imp.methods {
                    if m.is_comptime {
                        continue;
                    }
                    if !include_std && is_std_file(program, m.span.file_id) {
                        continue;
                    }
                    let sym = format!("{}::{}", tn, m.name);
                    let direct = canonical_fn_spec_json(m);
                    let mut seeds = BTreeSet::new();
                    collect_type_refs(&imp.target_ty, &mut seeds);
                    collect_fn_spec_seed_refs(m, &mut seeds);
                    let (cone_hash, deps) = compute_cone(&sym, &direct, seeds);
                    spec_surface.push(SpecSurfaceEntry {
                        symbol: sym,
                        kind: "method".into(),
                        is_pub: m.is_pub,
                        file: display_file(program, m.span.file_id),
                        spec_sha256: sha256_hex(direct.as_bytes()),
                        spec_cone_sha256: cone_hash,
                        spec_cone_deps: deps,
                    });
                }
            }
            Item::Record(r) => {
                if r.where_clauses.is_empty()
                    && !r.fields.iter().any(|fl| fl.predicate.is_some())
                    && !r.is_linear
                {
                    continue;
                }
                if !include_std && is_std_file(program, r.span.file_id) {
                    continue;
                }
                let direct = canonical_ast_json(r);
                let mut seeds = BTreeSet::new();
                for fl in &r.fields {
                    collect_type_refs(&fl.ty, &mut seeds);
                    if let Some(p) = &fl.predicate {
                        collect_expr_refs(p, &mut seeds);
                    }
                }
                for w in &r.where_clauses {
                    collect_expr_refs(w, &mut seeds);
                }
                let (cone_hash, deps) = compute_cone(&r.name, &direct, seeds);
                spec_surface.push(SpecSurfaceEntry {
                    symbol: r.name.clone(),
                    kind: if r.is_linear { "linear_record" } else { "record" }.into(),
                    is_pub: r.is_pub,
                    file: display_file(program, r.span.file_id),
                    spec_sha256: sha256_hex(direct.as_bytes()),
                    spec_cone_sha256: cone_hash,
                    spec_cone_deps: deps,
                });
            }
            Item::TypeAlias(ta) => {
                if ta.predicate.is_none() || (!include_std && is_std_file(program, ta.span.file_id)) {
                    continue;
                }
                let direct = canonical_ast_json(ta);
                let mut seeds = BTreeSet::new();
                collect_type_refs(&ta.base, &mut seeds);
                if let Some(p) = &ta.predicate {
                    collect_expr_refs(p, &mut seeds);
                }
                let (cone_hash, deps) = compute_cone(&ta.name, &direct, seeds);
                spec_surface.push(SpecSurfaceEntry {
                    symbol: ta.name.clone(),
                    kind: "refined_type".into(),
                    is_pub: ta.is_pub,
                    file: display_file(program, ta.span.file_id),
                    spec_sha256: sha256_hex(direct.as_bytes()),
                    spec_cone_sha256: cone_hash,
                    spec_cone_deps: deps,
                });
            }
            Item::Import { .. }
            | Item::Macro(_)
            | Item::AttrDecl(_)
            | Item::ComptimeBlock(_)
            | Item::MacroCall { .. }
            | Item::Enum(_)
            | Item::Interface(_)
            | Item::ExternFn(_)
            | Item::Bitfield(_)
            | Item::Union(_)
            | Item::Const(_) => {}
        }
    }
    spec_surface.sort_by(|a, b| a.symbol.cmp(&b.symbol).then_with(|| a.kind.cmp(&b.kind)));
    spec_surface
}

/// Returns `symbol -> spec_cone_sha256` matching [`VerificationReceipt::spec_surface`].
pub fn collect_spec_cone_ids(program: &Program, include_std: bool) -> BTreeMap<String, String> {
    let defs = collect_program_defs(program);
    compute_spec_surface(program, &defs, include_std)
        .into_iter()
        .map(|e| (e.symbol, e.spec_cone_sha256))
        .collect()
}

/// Computes the canonical `VerificationReceipt` for a checked program.
pub fn build_verification_receipt(
    program: &Program,
    report: &CheckReport,
    opts: &ReceiptBuildOptions,
) -> VerificationReceipt {
    // 1–2. Index definitions and build canonical Spec Surface entries.
    let defs = collect_program_defs(program);
    let spec_surface = compute_spec_surface(program, &defs, opts.include_std);
    let fn_defs = &defs.fn_defs;
    let extern_defs = &defs.extern_defs;

    // 3. Build call graph & propagate unverified assumptions transitively.
    let mut call_graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut direct_risks: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut user_fn_symbols: BTreeSet<String> = BTreeSet::new();
    let mut assumptions_set: BTreeSet<AssumptionEntry> = BTreeSet::new();

    for (ef_name, ef) in extern_defs {
        let mut has_c_src = false;
        let mut c_src_paths = Vec::new();
        for a in &ef.attrs {
            if a.name == "ffi.c_src" {
                has_c_src = true;
                for arg in &a.args {
                    if let ExprKind::Str(s) = &arg.value.kind {
                        c_src_paths.push(s.clone());
                    }
                }
            }
        }
        direct_risks.entry(ef_name.clone()).or_default().push((
            "extern_ffi".into(),
            format!("extern \"{}\" fn `{}` (unverified native boundary)", ef.abi, ef_name),
        ));
        if has_c_src {
            direct_risks.entry(ef_name.clone()).or_default().push((
                "unverified_c_src".into(),
                format!("@ffi.c_src({}) native C companion code", c_src_paths.join(", ")),
            ));
        }
        if opts.include_std || !is_std_file(program, ef.span.file_id) {
            assumptions_set.insert(AssumptionEntry {
                kind: "extern_ffi".into(),
                symbol: ef_name.clone(),
                target_symbol: ef_name.clone(),
                transitive: false,
                detail: format!("extern \"{}\" fn `{}`", ef.abi, ef_name),
            });
            if has_c_src {
                assumptions_set.insert(AssumptionEntry {
                    kind: "unverified_c_src".into(),
                    symbol: ef_name.clone(),
                    target_symbol: ef_name.clone(),
                    transitive: false,
                    detail: format!("@ffi.c_src({})", c_src_paths.join(", ")),
                });
            }
        }
    }

    for (sym, fns) in fn_defs {
        let mut callees = BTreeSet::new();
        for f in fns {
            let is_user = opts.include_std || !is_std_file(program, f.span.file_id);
            if is_user {
                user_fn_symbols.insert(sym.clone());
            }
            collect_block_refs(&f.body, &mut callees);
            if f.is_unsafe {
                direct_risks
                    .entry(sym.clone())
                    .or_default()
                    .push(("unsafe_fn".into(), format!("`unsafe fn {}`", sym)));
                if is_user {
                    assumptions_set.insert(AssumptionEntry {
                        kind: "unsafe_fn".into(),
                        symbol: sym.clone(),
                        target_symbol: sym.clone(),
                        transitive: false,
                        detail: format!("declared `unsafe fn {}`", sym),
                    });
                }
            }
            if block_has_unsafe(&f.body) {
                direct_risks
                    .entry(sym.clone())
                    .or_default()
                    .push(("unsafe_block".into(), format!("`unsafe {{ ... }}` inside `{}`", sym)));
                if is_user {
                    assumptions_set.insert(AssumptionEntry {
                        kind: "unsafe_block".into(),
                        symbol: sym.clone(),
                        target_symbol: sym.clone(),
                        transitive: false,
                        detail: format!("contains `unsafe {{ ... }}` block in `{}`", sym),
                    });
                }
            }
            if f.attrs.iter().any(|a| a.name == "verify.opaque") {
                direct_risks
                    .entry(sym.clone())
                    .or_default()
                    .push(("opaque_spec".into(), format!("`@verify.opaque` hides body of `{}`", sym)));
                if is_user {
                    assumptions_set.insert(AssumptionEntry {
                        kind: "opaque_spec".into(),
                        symbol: sym.clone(),
                        target_symbol: sym.clone(),
                        transitive: false,
                        detail: format!("`@verify.opaque` body hidden from callers of `{}`", sym),
                    });
                }
            }
        }
        call_graph.insert(sym.clone(), callees);
    }

    // Transitive BFS from every user function symbol so hidden unsafe/FFI leaves in callees surface.
    for root in &user_fn_symbols {
        let mut seen = BTreeSet::new();
        let mut q = VecDeque::new();
        if let Some(direct_callees) = call_graph.get(root) {
            for c in direct_callees {
                q.push_back(c.clone());
            }
        }
        while let Some(callee) = q.pop_front() {
            if callee == *root || !seen.insert(callee.clone()) {
                continue;
            }
            if let Some(risks) = direct_risks.get(&callee) {
                for (kind, detail) in risks {
                    // Only surface stdlib unsafe blocks as transitive when they cross into FFI/unsafe_fn
                    // or when the callee is a user function, keeping pure stdlib safe wrappers clean
                    // unless they invoke an explicit `extern_ffi`/`unverified_c_src`/`unsafe_fn`.
                    let is_std_callee = fn_defs
                        .get(&callee)
                        .is_some_and(|fs| fs.iter().all(|f| is_std_file(program, f.span.file_id)));
                    if is_std_callee && kind == "unsafe_block" {
                        continue;
                    }
                    assumptions_set.insert(AssumptionEntry {
                        kind: kind.clone(),
                        symbol: root.clone(),
                        target_symbol: callee.clone(),
                        transitive: true,
                        detail: format!("transitively depends on `{}`: {}", callee, detail),
                    });
                }
            }
            if let Some(nexts) = call_graph.get(&callee) {
                for n in nexts {
                    if !seen.contains(n) {
                        q.push_back(n.clone());
                    }
                }
            }
        }
    }

    let l0_fast = report
        .proofs
        .iter()
        .filter(|p| p.tier == ProofTier::L0Fast)
        .count();
    let lean4_certified = report
        .proofs
        .iter()
        .filter(|p| {
            p.tier == ProofTier::Lean4Verified
                && p.kind != taut_prove::ObligationKind::DomainTheorem
        })
        .count();
    let l1_smt = report
        .proofs
        .iter()
        .filter(|p| p.tier == ProofTier::L1Smt)
        .count();
    if l1_smt > 0 {
        assumptions_set.insert(AssumptionEntry {
            kind: "z3_smt_obligations".into(),
            symbol: "<program>".into(),
            target_symbol: "z3".into(),
            transitive: false,
            detail: format!(
                "{} obligation(s) discharged via L1 SMT solver (re-verify offline via `--emit-proofs` + `taut verify-proofs --solver alethe`)",
                l1_smt
            ),
        });
    }

    let assumptions: Vec<AssumptionEntry> = assumptions_set.into_iter().collect();
    let has_hard_assumptions = assumptions.iter().any(|a| {
        matches!(
            a.kind.as_str(),
            "unsafe_block" | "unsafe_fn" | "extern_ffi" | "unverified_c_src" | "opaque_spec"
        )
    });

    let mut taint_reasons = opts.taint_reasons.clone();
    taint_reasons.sort();
    taint_reasons.dedup();

    let verdict = if !report.ok {
        ReceiptVerdict::Failed
    } else if !taint_reasons.is_empty() {
        ReceiptVerdict::Tainted
    } else if has_hard_assumptions {
        ReceiptVerdict::ProvedWithAssumptions
    } else {
        ReceiptVerdict::ProvedClean
    };

    let spec_surface_sha256 = sha256_hex(
        serde_json::to_string(&spec_surface)
            .unwrap_or_default()
            .as_bytes(),
    );
    let assumptions_sha256 = sha256_hex(
        serde_json::to_string(&assumptions)
            .unwrap_or_default()
            .as_bytes(),
    );

    // 4. Build per-function and per-module tiered verification breakdowns without ever summing
    //    heterogeneous proof layers (`proved_lean4` vs `proved_z3_l0`) together (`D-53`).
    let is_unknown_code =
        |code: &str| matches!(code, "V1005" | "E0411" | "E0441" | "E0443");
    let is_refuted_diag = |d: &crate::checker::Diagnostic| -> bool {
        !is_unknown_code(&d.code)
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
                ))
    };

    let mut fn_assump_kinds: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for a in &assumptions {
        if a.symbol != "<program>" {
            fn_assump_kinds
                .entry(a.symbol.as_str())
                .or_default()
                .insert(a.kind.clone());
        }
    }

    let mut function_breakdown: Vec<FunctionVerificationBreakdown> = Vec::new();
    for (sym, fns) in fn_defs {
        for f in fns {
            if !opts.include_std && is_std_file(program, f.span.file_id) {
                continue;
            }
            let file = display_file(program, f.span.file_id);
            let mut fn_proved_lean4 = 0usize;
            let mut fn_proved_z3_l0 = 0usize;
            let mut fn_has_z3 = false;
            for p in &report.proofs {
                if p.span.file_id == f.span.file_id
                    && p.span.start >= f.span.start
                    && p.span.end <= f.span.end
                {
                    if p.tier == ProofTier::Lean4Verified {
                        fn_proved_lean4 += 1;
                    } else {
                        fn_proved_z3_l0 += 1;
                        if p.tier == ProofTier::L1Smt {
                            fn_has_z3 = true;
                        }
                    }
                }
            }
            let mut fn_unknown = 0usize;
            let mut fn_refuted = 0usize;
            for d in &report.diagnostics {
                if d.span.file_id == f.span.file_id
                    && d.span.start >= f.span.start
                    && d.span.end <= f.span.end
                {
                    if is_unknown_code(&d.code) {
                        fn_unknown += 1;
                    } else if is_refuted_diag(d) {
                        fn_refuted += 1;
                    }
                }
            }
            let mut tb: BTreeSet<String> = fn_assump_kinds
                .get(sym.as_str())
                .cloned()
                .unwrap_or_default();
            if fn_has_z3 {
                tb.insert("z3_smt_solver".into());
            }
            if fn_proved_lean4 > 0 {
                tb.insert("lean4_kernel".into());
            }
            if !opts.mir_verify_enabled {
                tb.insert("mir_verify_disabled".into());
            }
            function_breakdown.push(FunctionVerificationBreakdown {
                symbol: sym.clone(),
                file,
                is_pub: f.is_pub,
                applicable: 1,
                proved_lean4: fn_proved_lean4,
                proved_z3_l0: fn_proved_z3_l0,
                unknown: fn_unknown,
                skipped: 0,
                refuted: fn_refuted,
                trust_boundaries: tb.into_iter().collect(),
            });
        }
    }
    for (ef_name, ef) in extern_defs {
        if !opts.include_std && is_std_file(program, ef.span.file_id) {
            continue;
        }
        let mut tb: BTreeSet<String> = BTreeSet::new();
        tb.insert("extern_ffi".into());
        if ef.attrs.iter().any(|a| a.name == "ffi.c_src") {
            tb.insert("unverified_c_src".into());
        }
        function_breakdown.push(FunctionVerificationBreakdown {
            symbol: ef_name.clone(),
            file: display_file(program, ef.span.file_id),
            is_pub: ef.is_pub,
            applicable: 0,
            proved_lean4: 0,
            proved_z3_l0: 0,
            unknown: 0,
            skipped: 1,
            refuted: 0,
            trust_boundaries: tb.into_iter().collect(),
        });
    }
    function_breakdown.sort_by(|a, b| a.file.cmp(&b.file).then_with(|| a.symbol.cmp(&b.symbol)));

    let mut module_acc: BTreeMap<String, (ModuleVerificationBreakdown, BTreeSet<String>)> =
        BTreeMap::new();
    let mut global_trust: BTreeSet<String> = BTreeSet::new();
    for fb in &function_breakdown {
        let entry = module_acc.entry(fb.file.clone()).or_insert_with(|| {
            (
                ModuleVerificationBreakdown {
                    module: fb.file.clone(),
                    ..Default::default()
                },
                BTreeSet::new(),
            )
        });
        entry.0.applicable += fb.applicable;
        entry.0.proved_lean4 += fb.proved_lean4;
        entry.0.proved_z3_l0 += fb.proved_z3_l0;
        entry.0.unknown += fb.unknown;
        entry.0.skipped += fb.skipped;
        entry.0.refuted += fb.refuted;
        for b in &fb.trust_boundaries {
            entry.1.insert(b.clone());
            global_trust.insert(b.clone());
        }
    }
    if l1_smt > 0 {
        global_trust.insert("z3_smt_solver".into());
    }
    if lean4_certified > 0 {
        global_trust.insert("lean4_kernel".into());
    }
    if !opts.mir_verify_enabled {
        global_trust.insert("mir_verify_disabled".into());
    }
    if opts.disk_cache_hit {
        global_trust.insert("disk_cache_reused".into());
    }
    let module_breakdown: Vec<ModuleVerificationBreakdown> = module_acc
        .into_values()
        .map(|(mut m, tbs)| {
            m.trust_boundaries = tbs.into_iter().collect();
            m
        })
        .collect();
    let trust_boundaries: Vec<String> = global_trust.into_iter().collect();

    let fc = build_formal_coverage_report(
        program,
        report,
        &FormalCoverageOptions {
            target: opts.target.clone(),
            include_std: opts.include_std,
            include_test_files: false,
        },
    );
    let obligation_classes = compute_obligation_classes(
        program,
        report,
        opts.include_std,
        false,
        fc.trust_boundary_summary.model_check_safety,
        fc.functional_spec_summary.domain_theorem_pinned,
        opts.translation_validation_count,
    );

    let function_coverage = ReceiptFunctionCoverage {
        safety_only: fc.functional_spec_summary.safety_only,
        precondition_only: fc.functional_spec_summary.precondition_only,
        postcondition_proved: fc.functional_spec_summary.postcondition_proved,
        domain_theorem_pinned: fc.functional_spec_summary.domain_theorem_pinned,
        unverified: fc.functional_spec_summary.unverified,
        lean4_certified_contracts: lean4_certified,
    };
    let (lean4_receipt_states, lean4_functions) =
        crate::checker::collect_program_lean_receipt_statuses(
            program,
            Some(report),
            opts.include_std,
            false,
        );

    let (dep_kernel_certs, dep_kernel_theorems) = match &report.dep_kernel_bundle {
        Some(bundle) if report.ok => {
            let thms = bundle
                .decls
                .iter()
                .filter(|d| matches!(d, taut_prove::dep_kernel::KernelDecl::Def(def) if def.is_theorem))
                .count();
            (bundle.decls.len(), thms)
        }
        _ => (0, 0),
    };

    let mut layer_coverage = Vec::with_capacity(1 + opts.extra_layer_coverage.len());
    layer_coverage.push(build_frontend_smt_coverage(
        program,
        report,
        opts.include_std,
        opts.mir_verify_enabled,
        &spec_surface_sha256,
    ));
    layer_coverage.extend(opts.extra_layer_coverage.iter().cloned());
    let layer_coverage_sha256 = compute_layer_coverage_sha256(&layer_coverage);
    let unspec_pub_fns = collect_unspec_pub_fns(program, opts.include_std);

    let mut receipt = VerificationReceipt {
        schema_version: RECEIPT_SCHEMA_VERSION,
        format: RECEIPT_FORMAT.into(),
        compiler_version: opts.compiler_version.clone(),
        target: opts.target.clone(),
        verdict,
        taint_reasons,
        spec_surface_sha256,
        assumptions_sha256,
        proof_summary: ReceiptProofSummary {
            l0_fast,
            l1_smt,
            lean4_certified,
            dep_kernel_certs,
            dep_kernel_theorems,
            total_proofs: report.proofs.len(),
            diagnostics_count: report.diagnostics.len(),
            disk_cache_hit: opts.disk_cache_hit,
            mir_verify_enabled: opts.mir_verify_enabled,
        },
        paranoid_audit: opts.paranoid_audit.clone(),
        obligation_classes,
        function_coverage,
        lean4_receipt_states,
        lean4_functions,
        module_breakdown,
        function_breakdown,
        trust_boundaries,
        tcb_modules: TCB_MODULES.iter().map(|s| (*s).to_string()).collect(),
        spec_surface,
        assumptions,
        optimality: opts.optimality.clone(),
        layer_coverage_sha256,
        safety_lowering_endpoint: None,
        functional_spec_endpoint: None,
        unspec_pub_fns,
        layer_coverage,
        receipt_sha256: String::new(),
    };
    receipt.safety_lowering_endpoint = receipt.compute_safety_lowering_endpoint();
    receipt.functional_spec_endpoint = receipt.compute_functional_spec_endpoint();
    receipt.receipt_sha256 = compute_receipt_sha256(&receipt);
    receipt
}

pub fn compute_receipt_sha256(receipt: &VerificationReceipt) -> String {
    let mut clone = receipt.clone();
    clone.receipt_sha256.clear();
    let payload = serde_json::to_string(&clone).unwrap_or_default();
    sha256_hex(payload.as_bytes())
}

/// Fail-closed integrity verification of a serialized `VerificationReceipt`.
pub fn verify_receipt_integrity(receipt: &VerificationReceipt) -> Result<(), String> {
    if receipt.schema_version != RECEIPT_SCHEMA_VERSION || receipt.format != RECEIPT_FORMAT {
        return Err(format!(
            "unsupported receipt schema `{}` v{} (expected `{}` v{})",
            receipt.format, receipt.schema_version, RECEIPT_FORMAT, RECEIPT_SCHEMA_VERSION
        ));
    }
    let expected = compute_receipt_sha256(receipt);
    if receipt.receipt_sha256 != expected {
        return Err(format!(
            "receipt integrity mismatch: recorded SHA-256 `{}` != recomputed `{}` (possible tampering)",
            receipt.receipt_sha256, expected
        ));
    }
    let exp_spec = sha256_hex(
        serde_json::to_string(&receipt.spec_surface)
            .unwrap_or_default()
            .as_bytes(),
    );
    if receipt.spec_surface_sha256 != exp_spec {
        return Err("receipt spec_surface_sha256 does not match spec_surface entries".into());
    }
    let exp_assump = sha256_hex(
        serde_json::to_string(&receipt.assumptions)
            .unwrap_or_default()
            .as_bytes(),
    );
    if receipt.assumptions_sha256 != exp_assump {
        return Err("receipt assumptions_sha256 does not match assumptions entries".into());
    }
    if receipt.verdict == ReceiptVerdict::ProvedClean && !receipt.taint_reasons.is_empty() {
        return Err("invalid receipt: PROVED_CLEAN cannot carry taint_reasons".into());
    }
    if receipt.verdict == ReceiptVerdict::ProvedClean && receipt.proof_summary.diagnostics_count > 0 {
        return Err("invalid receipt: PROVED_CLEAN cannot have non-zero diagnostics".into());
    }
    if let Some(ref pa) = receipt.paranoid_audit {
        if !pa.ok && receipt.verdict == ReceiptVerdict::ProvedClean {
            return Err("invalid receipt: PROVED_CLEAN cannot have failed paranoid_audit".into());
        }
        if pa.ok && (pa.kernel_verified != pa.kernel_total || pa.dep_verified != pa.dep_total) {
            return Err("invalid receipt: paranoid_audit ok=true requires verified == total".into());
        }
        if pa.ok && receipt.proof_summary.dep_kernel_certs > 0 && pa.dep_total == 0 {
            return Err(
                "invalid receipt: paranoid_audit cannot report 0/0 dep certs when dep_kernel_certs > 0"
                    .into(),
            );
        }
    }
    if let Some(ref opt) = receipt.optimality {
        taut_prove::optimality::validate_optimality_section(opt)
            .map_err(|e| format!("invalid optimality section: {}", e))?;
    }
    verify_layer_coverage_integrity(receipt)?;
    Ok(())
}

/// Compares two receipts under Bounded Two-Surface Human Review rules.
pub fn diff_receipts(old: &VerificationReceipt, new: &VerificationReceipt) -> ReceiptDiff {
    let old_specs: BTreeMap<(&str, &str), &SpecSurfaceEntry> = old
        .spec_surface
        .iter()
        .map(|e| ((e.symbol.as_str(), e.kind.as_str()), e))
        .collect();
    let new_specs: BTreeMap<(&str, &str), &SpecSurfaceEntry> = new
        .spec_surface
        .iter()
        .map(|e| ((e.symbol.as_str(), e.kind.as_str()), e))
        .collect();

    let mut added_specs = Vec::new();
    let mut removed_specs = Vec::new();
    let mut direct_spec_changes = Vec::new();
    let mut indirect_spec_changes = Vec::new();
    let mut unchanged_specs_count = 0usize;

    for (&k, &ne) in &new_specs {
        match old_specs.get(&k) {
            None => added_specs.push(format!("{} ({})", ne.symbol, ne.kind)),
            Some(&oe) => {
                if oe.spec_sha256 != ne.spec_sha256 {
                    direct_spec_changes.push(format!("{} ({})", ne.symbol, ne.kind));
                } else if oe.spec_cone_sha256 != ne.spec_cone_sha256 {
                    indirect_spec_changes.push(SpecConeDelta {
                        symbol: ne.symbol.clone(),
                        kind: ne.kind.clone(),
                        old_deps: oe.spec_cone_deps.clone(),
                        new_deps: ne.spec_cone_deps.clone(),
                    });
                } else {
                    unchanged_specs_count += 1;
                }
            }
        }
    }
    for (&k, &oe) in &old_specs {
        if !new_specs.contains_key(&k) {
            removed_specs.push(format!("{} ({})", oe.symbol, oe.kind));
        }
    }

    let old_assumps: BTreeSet<&AssumptionEntry> = old.assumptions.iter().collect();
    let new_assumps: BTreeSet<&AssumptionEntry> = new.assumptions.iter().collect();
    let added_assumptions: Vec<AssumptionEntry> = new_assumps
        .difference(&old_assumps)
        .map(|a| (*a).clone())
        .collect();
    let removed_assumptions: Vec<AssumptionEntry> = old_assumps
        .difference(&new_assumps)
        .map(|a| (*a).clone())
        .collect();

    let old_taints: BTreeSet<&str> = old.taint_reasons.iter().map(|s| s.as_str()).collect();
    let added_taints: Vec<String> = new
        .taint_reasons
        .iter()
        .filter(|t| !old_taints.contains(t.as_str()))
        .cloned()
        .collect();

    let review_required = !added_specs.is_empty()
        || !removed_specs.is_empty()
        || !direct_spec_changes.is_empty()
        || !indirect_spec_changes.is_empty()
        || !added_assumptions.is_empty()
        || !removed_assumptions.is_empty()
        || !added_taints.is_empty()
        || !new.taint_reasons.is_empty()
        || new.verdict == ReceiptVerdict::Failed;

    ReceiptDiff {
        review_required,
        old_verdict: old.verdict,
        new_verdict: new.verdict,
        added_specs,
        removed_specs,
        direct_spec_changes,
        indirect_spec_changes,
        added_assumptions,
        removed_assumptions,
        added_taints,
        unchanged_specs_count,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_syntax::parse;

    fn make_receipt(src: &str) -> VerificationReceipt {
        let prog = parse(src).expect("parse receipt fixture");
        let rep = crate::check_program(&prog);
        build_verification_receipt(
            &prog,
            &rep,
            &ReceiptBuildOptions {
                target: "fixture.taut".into(),
                compiler_version: "0.5.0".into(),
                ..Default::default()
            },
        )
    }

    #[test]
    fn bounded_review_ignores_impl_body_edits_but_catches_indirect_spec_tampering() {
        let v1 = r#"
pub pure fn is_valid_delta(x Int) Bool { x >= 1 && x <= 10 }

pub pure fn apply_delta(a Int, d Int) Int
    requires is_valid_delta(d)
    ensures result > a
{
    a + d
}
"#;
        // Implementation-only edit + extra comments/newlines: `apply_delta` spec & cone unchanged!
        let v2_impl_only = r#"
// reformatted with extra comment
pub pure fn is_valid_delta(x Int) Bool { x >= 1 && x <= 10 }

pub pure fn apply_delta(a Int, d Int) Int
    requires is_valid_delta(d)
    ensures result > a
{
    let step = d
    let out = a + step
    out
}
"#;
        // Adversarial indirect spec tampering: `apply_delta` untouched, `is_valid_delta` weakened!
        let v3_indirect_tamper = r#"
pub pure fn is_valid_delta(x Int) Bool { x >= 2 && x <= 10 }

pub pure fn apply_delta(a Int, d Int) Int
    requires is_valid_delta(d)
    ensures result > a
{
    a + d
}
"#;
        let r1 = make_receipt(v1);
        let r2 = make_receipt(v2_impl_only);
        let r3 = make_receipt(v3_indirect_tamper);

        verify_receipt_integrity(&r1).unwrap();
        verify_receipt_integrity(&r2).unwrap();
        verify_receipt_integrity(&r3).unwrap();
        assert_eq!(r1.verdict, ReceiptVerdict::ProvedClean);

        let d_impl = diff_receipts(&r1, &r2);
        assert!(
            !d_impl.review_required,
            "pure implementation edit must be bounded-review clean: {:?}",
            d_impl
        );

        let d_tamper = diff_receipts(&r1, &r3);
        assert!(d_tamper.review_required, "indirect helper edit MUST trigger review");
        assert!(
            d_tamper
                .indirect_spec_changes
                .iter()
                .any(|c| c.symbol == "apply_delta"),
            "expected `apply_delta` flagged in indirect_spec_changes, got: {:?}",
            d_tamper
        );
    }

    #[test]
    fn receipt_propagates_transitive_unsafe_and_ffi_assumptions_and_rejects_tampering() {
        let src = r#"
extern "C" fn raw_c_helper(x Int) Int

pub fn leaf(x Int) Int {
    unsafe { raw_c_helper(x) }
}

pub fn wrapper(x Int) Int {
    leaf(x)
}
"#;
        let r = make_receipt(src);
        verify_receipt_integrity(&r).unwrap();
        assert_eq!(r.verdict, ReceiptVerdict::ProvedWithAssumptions);
        assert!(
            r.assumptions
                .iter()
                .any(|a| a.symbol == "wrapper" && a.target_symbol == "raw_c_helper" && a.transitive && a.kind == "extern_ffi"),
            "wrapper MUST inherit transitive extern_ffi assumption: {:?}",
            r.assumptions
        );
        assert!(
            r.assumptions
                .iter()
                .any(|a| a.symbol == "wrapper" && a.target_symbol == "leaf" && a.transitive && a.kind == "unsafe_block"),
            "wrapper MUST inherit transitive unsafe_block assumption: {:?}",
            r.assumptions
        );

        // Tampering with the receipt verdict must fail integrity verification!
        let mut forged = r.clone();
        forged.verdict = ReceiptVerdict::ProvedClean;
        assert!(verify_receipt_integrity(&forged).is_err());
    }

    #[test]
    fn receipt_exposes_tiered_per_function_and_module_breakdowns_without_layer_conflation() {
        let src = r#"
extern "C" fn raw_ext(x Int) Int

pub pure fn ok_fn(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 1
{
    x + 1
}

pub pure fn refuted_fn(x Int) Int
    requires x >= 0
    ensures result > x
{
    x
}
"#;
        let prog = parse(src).expect("parse fixture");
        let mut rep = crate::check_program(&prog);
        // Simulate a Lean 4 certified proof record on `ok_fn` to verify strict separation
        // between `proved_lean4` and `proved_z3_l0` (zero heterogeneous summing!).
        let ok_fn_span = prog
            .items
            .iter()
            .find_map(|it| match it {
                Item::Fn(f) => (f.name == "ok_fn").then_some(f.span),
                Item::Import { .. }
                | Item::Macro(_)
                | Item::AttrDecl(_)
                | Item::ComptimeBlock(_)
                | Item::MacroCall { .. }
                | Item::TypeAlias(_)
                | Item::Record(_)
                | Item::Enum(_)
                | Item::Interface(_)
                | Item::Impl(_)
                | Item::ExternFn(_)
                | Item::Bitfield(_)
                | Item::Union(_)
                | Item::Const(_) => None,
            })
            .expect("find ok_fn");
        rep.proofs.push(crate::checker::ProofRecord::new(
            "Lean4 certified: ok_fn",
            ProofTier::Lean4Verified,
            ok_fn_span,
            taut_prove::ObligationKind::FunctionalContract,
            taut_prove::ObligationCategory::Postcondition,
            "ok_fn",
            0,
        ));

        let receipt = build_verification_receipt(
            &prog,
            &rep,
            &ReceiptBuildOptions {
                target: "tiered.taut".into(),
                compiler_version: "0.6.1".into(),
                mir_verify_enabled: false,
                ..Default::default()
            },
        );
        verify_receipt_integrity(&receipt).expect("tiered receipt integrity");

        // Extern function is skipped (`applicable == 0, skipped == 1`) with `extern_ffi` trust boundary.
        let ext_fb = receipt
            .function_breakdown
            .iter()
            .find(|f| f.symbol == "raw_ext")
            .expect("raw_ext breakdown");
        assert_eq!(ext_fb.applicable, 0);
        assert_eq!(ext_fb.skipped, 1);
        assert!(ext_fb.trust_boundaries.contains(&"extern_ffi".to_string()));

        // `ok_fn` keeps Lean 4 and Z3/L0 counts strictly separate and records `lean4_kernel`.
        let ok_fb = receipt
            .function_breakdown
            .iter()
            .find(|f| f.symbol == "ok_fn")
            .expect("ok_fn breakdown");
        assert_eq!(ok_fb.applicable, 1);
        assert_eq!(ok_fb.skipped, 0);
        assert_eq!(ok_fb.proved_lean4, 1);
        assert!(ok_fb.proved_z3_l0 >= 1);
        assert_eq!(ok_fb.refuted, 0);
        assert_eq!(ok_fb.unknown, 0);
        assert!(ok_fb.trust_boundaries.contains(&"lean4_kernel".to_string()));
        assert!(ok_fb.trust_boundaries.contains(&"mir_verify_disabled".to_string()));

        // `refuted_fn` records the refuted `ensures` explicitly.
        let ref_fb = receipt
            .function_breakdown
            .iter()
            .find(|f| f.symbol == "refuted_fn")
            .expect("refuted_fn breakdown");
        assert_eq!(ref_fb.applicable, 1);
        assert_eq!(ref_fb.refuted, 1);

        // Module breakdown aggregates per-layer without summing `proved_lean4 + proved_z3_l0`.
        assert_eq!(receipt.module_breakdown.len(), 1);
        let mb = &receipt.module_breakdown[0];
        assert_eq!(mb.applicable, 2);
        assert_eq!(mb.skipped, 1);
        assert_eq!(mb.proved_lean4, 1);
        assert_eq!(mb.proved_z3_l0, ok_fb.proved_z3_l0 + ref_fb.proved_z3_l0);
        assert_eq!(mb.refuted, 1);
        assert!(mb.trust_boundaries.contains(&"extern_ffi".to_string()));
        assert!(mb.trust_boundaries.contains(&"lean4_kernel".to_string()));

        // JSON must not contain a conflated `proved_total` field in breakdowns and must remain
        // backward-compatible when legacy JSON omits the new additive fields.
        let v = serde_json::to_value(&receipt).expect("serialize receipt");
        let mb0 = &v["module_breakdown"][0];
        assert!(mb0.get("proved_total").is_none());
        assert_eq!(mb0["proved_lean4"].as_u64(), Some(1));

        let mut legacy = v.clone();
        let obj = legacy.as_object_mut().unwrap();
        obj.remove("module_breakdown");
        obj.remove("function_breakdown");
        obj.remove("trust_boundaries");
        let decoded: VerificationReceipt =
            serde_json::from_value(legacy).expect("legacy receipt JSON must deserialize");
        assert!(decoded.module_breakdown.is_empty());
        assert!(decoded.function_breakdown.is_empty());
        assert!(decoded.trust_boundaries.is_empty());

        // Tampering with `function_breakdown` must break SHA-256 integrity!
        let mut tampered = receipt.clone();
        tampered.function_breakdown[0].refuted = 99;
        assert!(verify_receipt_integrity(&tampered).is_err());
    }

    #[test]
    fn phase3_0_honest_coverage_and_five_class_obligation_taxonomy() {
        let src = r#"
import std.verify

pub pure fn only_requires(x Int) Int
    requires x >= 0 && x < 100
{
    x + 1
}

pub pure fn with_postcondition(x Int) Int
    requires x >= 0 && x < 100
    ensures result == x + 1
{
    x + 1
}

pub pure fn bare_safety(a Int, b Int) Int {
    a + b
}

@verify.lean("proofs/lean4/Domain.lean#domain_thm")
pub pure fn pinned_fn(x Int) Int
    requires x >= 0 && x < 100
    ensures result >= 1
{
    x + 1
}

pub record Bounded[T] {
    pub v Int,
    pub tag T,
} where self.v >= 0

impl[T] Bounded[T] {
    pub pure fn try_new(v Int, tag T) Result[Bounded[T], Int] {
        if v >= 0 {
            Ok(Bounded { v = v, tag = tag })
        } else {
            Err(-1)
        }
    }

    pub pure fn maybe_new(v Int, tag T) Option[Bounded[T]] {
        if v >= 0 {
            Some(Bounded { v = v, tag = tag })
        } else {
            None
        }
    }
}
"#;
        let mut prog = parse(src).expect("parse honest coverage fixture");
        taut_syntax::assign_node_ids(&mut prog);
        let rep = crate::check_program(&prog);
        assert!(rep.ok, "unexpected diags: {:?}", rep.diagnostics);

        let receipt = build_verification_receipt(
            &prog,
            &rep,
            &ReceiptBuildOptions {
                target: "honest.taut".into(),
                compiler_version: "0.6.1".into(),
                translation_validation_count: 2,
                ..Default::default()
            },
        );
        verify_receipt_integrity(&receipt).expect("honest receipt integrity");

        // `only_requires` MUST be `precondition_only`, NEVER conflated into `postcondition_proved`!
        // `Bounded[T].try_new` (Result[Bounded[T], _]) and `maybe_new` (Option[Bounded[T]]) enforce
        // record `where` invariants on construction, so they count as `postcondition_proved`.
        assert_eq!(receipt.function_coverage.precondition_only, 1);
        assert_eq!(receipt.function_coverage.postcondition_proved, 4); // with_postcondition + pinned_fn + Bounded.{try_new,maybe_new}
        assert_eq!(receipt.function_coverage.safety_only, 1); // bare_safety
        assert_eq!(receipt.function_coverage.domain_theorem_pinned, 1); // pinned_fn
        assert_eq!(receipt.function_coverage.lean4_certified_contracts, 0); // no Lean receipt consumed!
        assert_eq!(receipt.function_coverage.unverified, 0);

        // 5-class ObligationKind counts are all separated and populated.
        assert!(receipt.obligation_classes.safety >= 1);
        assert!(receipt.obligation_classes.functional_contract >= 2);
        assert_eq!(receipt.obligation_classes.domain_theorem, 1);
        assert_eq!(receipt.obligation_classes.translation_validation, 2);

        // A `DomainTheorem` ProofRecord alongside `domain_theorem_pinned == 1` must NOT double-count.
        let mut rep_with_dt = rep.clone();
        rep_with_dt.proofs.push(taut_prove::ProofRecord::new(
            "@verify.lean theorem `domain_thm` audited",
            taut_prove::ProofTier::Lean4Verified,
            taut_syntax::Span::default(),
            taut_prove::ObligationKind::DomainTheorem,
            taut_prove::ObligationCategory::DomainTheorem,
            "pinned_fn",
            0,
        ));
        let obl_dedup = crate::trust_report::compute_obligation_classes(
            &prog,
            &rep_with_dt,
            false,
            false,
            0,
            1,
            2,
        );
        assert_eq!(obl_dedup.domain_theorem, 1);

        // TrustConeRawInput agrees 100% with VerificationReceipt!
        let raw = crate::extract_trust_cone_raw(
            &prog,
            &rep,
            &crate::TrustReportOptions {
                target: "honest.taut".into(),
                include_std: false,
                include_tests: false,
                translation_validation_count: 2,
            },
        );
        assert_eq!(raw.precondition_only_fns, 1);
        assert_eq!(raw.postcondition_proved_fns, 4);
        assert_eq!(raw.safety_only_fns, 1);
        assert_eq!(raw.domain_theorem_pinned_fns, 1);
        assert_eq!(raw.lean4_certified_contracts, 0);
        assert_eq!(raw.obligation_classes, receipt.obligation_classes);

        // Legacy receipt JSON without `obligation_classes` / `function_coverage` still deserializes cleanly.
        let mut legacy = serde_json::to_value(&receipt).unwrap();
        let obj = legacy.as_object_mut().unwrap();
        obj.remove("obligation_classes");
        obj.remove("function_coverage");
        let decoded: VerificationReceipt =
            serde_json::from_value(legacy).expect("legacy receipt JSON must deserialize");
        assert_eq!(decoded.obligation_classes, ObligationClassCounts::default());
        assert_eq!(decoded.function_coverage, ReceiptFunctionCoverage::default());
    }

    #[test]
    fn receipt_records_dep_kernel_and_rejects_masked_zero_paranoid_dep_counts() {
        let mut r = make_receipt("pub pure fn ok(x Int) Int { x }");
        r.proof_summary.dep_kernel_certs = 36;
        r.proof_summary.dep_kernel_theorems = 26;
        r.paranoid_audit = Some(ParanoidAuditReceipt {
            ok: true,
            kernel_total: 10,
            kernel_verified: 10,
            dep_total: 0,
            dep_verified: 0,
            dep_theorems: 0,
        });
        r.receipt_sha256 = compute_receipt_sha256(&r);
        let err = verify_receipt_integrity(&r)
            .expect_err("receipt masking dep_kernel_certs>0 with 0/0 paranoid dep certs must fail");
        assert!(err.contains("0/0 dep certs"), "unexpected err: {}", err);

        // Accurate matching counts pass integrity verification.
        r.paranoid_audit = Some(ParanoidAuditReceipt {
            ok: true,
            kernel_total: 10,
            kernel_verified: 10,
            dep_total: 36,
            dep_verified: 36,
            dep_theorems: 26,
        });
        r.receipt_sha256 = compute_receipt_sha256(&r);
        verify_receipt_integrity(&r).expect("valid paranoid dep receipt must pass");
    }

    #[test]
    fn optimality_section_seals_in_receipt_preserves_none_hash_and_rejects_anti_theatre() {
        use taut_prove::optimality::*;

        let src = r#"
pub pure fn inc(x Int) Int
    requires x >= 0 && x < 100
    ensures result == x + 1
{
    x + 1
}
"#;
        let prog = parse(src).expect("parse fixture");
        let rep = crate::check_program(&prog);
        let r_none = build_verification_receipt(
            &prog,
            &rep,
            &ReceiptBuildOptions {
                target: "opt_fixture.taut".into(),
                compiler_version: "0.6.1".into(),
                ..Default::default()
            },
        );
        verify_receipt_integrity(&r_none).expect("baseline receipt valid");
        // Backwards compatibility: `optimality: None` MUST be omitted from serialized JSON so
        // pre-Phase-4.1 receipts retain 100% byte-identical SHA-256 hashes!
        let v_none = serde_json::to_value(&r_none).expect("serialize none");
        assert!(v_none.get("optimality").is_none(), "None optimality must not serialize");
        let decoded_none: VerificationReceipt = serde_json::from_value(v_none).unwrap();
        assert_eq!(decoded_none.receipt_sha256, r_none.receipt_sha256);

        let cone_ids = collect_spec_cone_ids(&prog, false);
        let spec_id = cone_ids.get("inc").cloned().expect("inc spec_cone_sha256");

        let make_obl = |state: OptimalityState, spec_gate: &str, c0: u64, u: u64, l: Option<u64>, eq: &str| {
            let mut bc = CostVector::default();
            bc.heap_alloc_count = Some(c0);
            OptimalityObligationReceipt {
                symbol: "inc".into(),
                file: "opt_fixture.taut".into(),
                calibration: CalibrationTuple {
                    spec_id: spec_id.clone(),
                    spec_gate: spec_gate.into(),
                    search_space: "frontend_ir:heap_alloc_v1".into(),
                    cost_model: "cost-v1:heap_alloc_count".into(),
                    target_arch: "aarch64-macos".into(),
                },
                primary_metric: "heap_alloc_count".into(),
                baseline_c0: c0,
                candidate_u: u,
                lower_bound_l: l,
                state,
                baseline_cost: bc,
                candidate_cost: None,
                equiv_proof_engine: eq.into(),
                lower_bound_proof_engine: if l.is_some() {
                    PROOF_ENGINE_L0_KERNEL.into()
                } else {
                    PROOF_ENGINE_NONE.into()
                },
                lean_theorem: None,
                lean_state: taut_prove::LeanReceiptState::NotGenerated,
                unreachable_branches: Some(0),
            }
        };

        // 1. Valid OptimalityAuditSection seals into SHA-256 and NEVER contaminates `verdict` (`D-53`).
        let valid_sec = OptimalityAuditSection::new(
            true,
            vec![make_obl(
                OptimalityState::Unknown {
                    reason: REASON_SPEC_PRE_GATE_FAILED.into(),
                },
                SPEC_GATE_INSUFFICIENT,
                0,
                0,
                None,
                PROOF_ENGINE_NONE,
            )],
        );
        let r_opt = build_verification_receipt(
            &prog,
            &rep,
            &ReceiptBuildOptions {
                target: "opt_fixture.taut".into(),
                compiler_version: "0.6.1".into(),
                optimality: Some(valid_sec),
                ..Default::default()
            },
        );
        verify_receipt_integrity(&r_opt).expect("valid optimality receipt must pass");
        assert_eq!(r_opt.verdict, ReceiptVerdict::ProvedClean, "optimality Unknown must not taint verdict");
        assert_ne!(
            r_opt.receipt_sha256, r_none.receipt_sha256,
            "optimality section must be included in canonical SHA-256 seal"
        );

        // 2. Unre-sealed tampering breaks SHA-256 check.
        let mut raw_tamper = r_opt.clone();
        raw_tamper.optimality.as_mut().unwrap().read_only_audit = false;
        assert!(verify_receipt_integrity(&raw_tamper).is_err());

        // 3. Re-sealed anti-theatre attacks MUST STILL fail closed inside `verify_receipt_integrity`!
        let bad_cases: Vec<(&str, OptimalityAuditSection)> = vec![
            (
                "inverted L > U",
                OptimalityAuditSection::new(
                    true,
                    vec![make_obl(
                        OptimalityState::OptimalWithin { epsilon_abs: 0, epsilon_bps: 0 },
                        SPEC_GATE_UNIQUE_RESULT,
                        10,
                        4,
                        Some(6),
                        PROOF_ENGINE_Z3_QF_BV,
                    )],
                ),
            ),
            (
                "fake OptimalWithin U - L > eps",
                OptimalityAuditSection::new(
                    true,
                    vec![make_obl(
                        OptimalityState::OptimalWithin { epsilon_abs: 1, epsilon_bps: 100 },
                        SPEC_GATE_UNIQUE_RESULT,
                        10,
                        8,
                        Some(4),
                        PROOF_ENGINE_Z3_QF_BV,
                    )],
                ),
            ),
            (
                "ProvenImprovement with equiv_proof_engine=none",
                OptimalityAuditSection::new(
                    true,
                    vec![make_obl(
                        OptimalityState::ProvenImprovement {
                            proven_savings: 3,
                            remaining_gap_upper_bound: 2,
                        },
                        SPEC_GATE_UNIQUE_RESULT,
                        10,
                        7,
                        Some(5),
                        PROOF_ENGINE_NONE,
                    )],
                ),
            ),
            (
                "insufficient spec_gate with non-Unknown state",
                OptimalityAuditSection::new(
                    true,
                    vec![make_obl(
                        OptimalityState::OptimalWithin { epsilon_abs: 0, epsilon_bps: 0 },
                        SPEC_GATE_INSUFFICIENT,
                        0,
                        0,
                        Some(0),
                        PROOF_ENGINE_NONE,
                    )],
                ),
            ),
            (
                "mismatched state_counts",
                {
                    let mut s = OptimalityAuditSection::new(
                        true,
                        vec![make_obl(
                            OptimalityState::Unknown {
                                reason: REASON_SPEC_PRE_GATE_FAILED.into(),
                            },
                            SPEC_GATE_INSUFFICIENT,
                            0,
                            0,
                            None,
                            PROOF_ENGINE_NONE,
                        )],
                    );
                    s.state_counts.optimal_within = 1;
                    s.state_counts.unknown = 0;
                    s
                },
            ),
        ];
        for (label, bad_sec) in bad_cases {
            let mut forged = r_opt.clone();
            forged.optimality = Some(bad_sec);
            forged.receipt_sha256 = compute_receipt_sha256(&forged);
            assert!(
                verify_receipt_integrity(&forged).is_err(),
                "re-sealed forged receipt ({}) MUST fail closed",
                label
            );
        }
    }
}
