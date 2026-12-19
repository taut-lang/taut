mod alpha_rename;
mod audit_stream;
mod builtin_methods;
mod comptime_type;
mod contracts;
mod contracts_collections;
use contracts_collections::{expr_mentions_list_view, fn_uses_list_view, is_list_view_call_expr};
mod contracts_post;
mod contracts_phi;
mod contracts_bounds;
mod contracts_kernel;
mod ctx_init;
mod decls;
mod diag_polish;
mod distinct;
mod ergonomics;
mod exprs;
mod exprs_casts;
mod exprs_overflow_hir;
mod exprs_calls;
mod exprs_calls_inout;
mod exprs_call_dispatch;
mod exprs_call_field;
mod exprs_dispatch;
mod exprs_patterns;
mod exprs_type_check;
mod fn_check;
mod fn_check_assign;
mod fn_check_assign_field;
mod fn_check_effects;
mod fn_check_induction;
mod fn_check_loops;
mod fn_check_pure_summary;
mod fn_check_stmt_loops;
mod fn_check_stmts;
mod fn_check_stmts_destructure;
mod checkfree_chain;
mod fn_type_contracts;
mod helpers;
mod helpers_idents;
mod helpers_loops;
mod helpers_loops_analysis;
mod helpers_loops_houdini;
mod helpers_loops_spacer;
mod layer3;
mod lean_bridge;
mod modifies;
mod overload;
mod parallel_driver;
pub(crate) mod purity_ghost;
mod redundant_check;
mod runtime_primitives;
mod smt_batch;
mod smt_bridge;
mod state;
mod subst;
mod trait_laws;
mod types;
mod visibility_hir;

pub(crate) use state::CheckerCtx;
pub(crate) use helpers::{
    block_always_diverges, block_always_returns, expr_always_diverges, expr_always_returns,
    rename_ident_in_premises, stmts_always_return,
};
pub(crate) use helpers_idents::{expr_simple_path, premise_mentions_target};
pub(crate) use subst::{subst_fn_self, subst_type_expr, type_head_name};
use state::{
    AbstractCalleeInfo, AbstractCalleeReason, FnCheckState, ProofAccumState, SmtConfigState,
    TypeDefsState,
};

use fn_check_induction::push_smt_premise_conjuncts;
use smt_bridge::{
    block_has_unguarded_loop, compute_non_total_fns, compute_recursive_fn_sccs,
};

use fn_check_pure_summary::*;

pub use diag_polish::emit_repro_test_from_diagnostics;
pub use lean_bridge::{
    check_cached_verify_lean_cert, classify_fn_lean_receipt_state,
    collect_program_lean_receipt_statuses,
};
use diag_polish::polish_diagnostics_for_program;
pub(crate) use modifies::{ParamModifies, compute_program_fn_modifies, field_path_is_modified};

use helpers::*;
use helpers_idents::*;
use helpers_idents::{collect_all_idents_block, collect_all_idents_expr};
use helpers_loops_analysis::*;
use subst::*;

use crate::l0::{AbsInt, Interval, L0Env, L0Result};
use crate::mir::{
    MirFnSummary, VerifiedMir, access_paths_overlap, analyze_function_escapes,
    compute_stack_promotable_vars, extract_access_path, is_linear_ty_name, prove_binop_no_overflow,
    type_expr_to_linear_name, unwrap_try_linear_ty, verify_arena_function,
    verify_checkfree_function, verify_fip_function, verify_linear_tokens, verify_no_cow_contract,
};
use crate::smt::{SmtOutcome, SmtQuery};
use crate::sync_solver::{DistributedAppManifest, solve_distributed_manifest};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
use taut_syntax::*;

pub use taut_prove::diag::{
    CastVerdict, CounterexampleKind, Diagnostic, LeanFunctionReceiptStatus, LeanReceiptState,
    LeanReceiptStateCounts, ObligationCategory, ObligationId, ObligationKind, ProofRecord,
    ProofTier, TheoremAxiomAudit,
};

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ScopedVarTypes {
    pub file_id: u32,
    pub start: usize,
    pub end: usize,
    pub vars: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ScopedBindingDef {
    pub file_id: u32,
    pub scope_start: usize,
    pub scope_end: usize,
    pub name: String,
    pub def_span: Span,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SemanticIndex {
    /// Keyed by `((file_id as u64) << 32) | (span.start as u32 as u64)` -> authoritative
    /// compiler-inferred display type for `let`/`var` bindings.
    #[serde(default)]
    pub local_types: BTreeMap<u64, String>,
    /// Lexically scoped variable/parameter type tables (`file_id`, `[start..=end]` byte range ->
    /// `name -> TypeDisplay`) emitted directly by the typechecker for authoritative LSP hover,
    /// go-to-definition, and `.` member completion.
    #[serde(default)]
    pub scopes: Vec<ScopedVarTypes>,
    /// Keyed by `((file_id as u64) << 32) | (expr.span.end as u32 as u64)` -> authoritative
    /// compiler-inferred display type for receiver expressions preceding `.` (enabling chained
    /// hover, go-to-definition, and `.` completion like `wrap(21).describe()` or `a.b().`).
    #[serde(default)]
    pub expr_end_types: BTreeMap<u64, String>,
    /// Lexically scoped local/parameter binding definition spans for scoped LSP go-to-definition,
    /// references, and rename.
    #[serde(default)]
    pub binding_defs: Vec<ScopedBindingDef>,
    /// Authoritative resolved HIR facts (e.g. `Index` / `IndexMut`) available to LSP even on
    /// partial/errored programs (distinct from `CheckReport::verified_hir()` for backends).
    #[serde(default)]
    pub hir: VerifiedHir,
}

impl SemanticIndex {
    #[inline]
    pub fn span_key(file_id: u32, byte_start: usize) -> u64 {
        ((file_id as u64) << 32) | ((byte_start as u32) as u64)
    }

    pub fn insert_local(&mut self, span: Span, ty_display: String) {
        self.local_types
            .insert(Self::span_key(span.file_id, span.start), ty_display);
    }

    pub fn local_type(&self, file_id: u32, byte_start: usize) -> Option<&str> {
        self.local_types
            .get(&Self::span_key(file_id, byte_start))
            .map(|s| s.as_str())
    }

    /// Look up the authoritative compiler-inferred type of `name` at `(file_id, byte_offset)`,
    /// preferring the tightest enclosing lexical scope that binds `name`.
    pub fn lookup_var_type(&self, file_id: u32, byte_offset: usize, name: &str) -> Option<&str> {
        self.scopes
            .iter()
            .filter(|s| {
                s.file_id == file_id
                    && s.start <= byte_offset
                    && byte_offset <= s.end
                    && s.vars.contains_key(name)
            })
            .min_by_key(|s| s.end.saturating_sub(s.start))
            .and_then(|s| s.vars.get(name).map(|ty| ty.as_str()))
    }

    /// Look up the authoritative compiler-inferred type of a receiver expression ending at
    /// `(file_id, byte_end)` (typically immediately before a `.` token).
    pub fn lookup_expr_type_ending_at(&self, file_id: u32, byte_end: usize) -> Option<&str> {
        self.expr_end_types
            .get(&Self::span_key(file_id, byte_end))
            .map(|s| s.as_str())
    }

    /// Look up the tightest enclosing lexical binding definition for `name` at `(file_id, byte_offset)`.
    pub fn lookup_binding_def(
        &self,
        file_id: u32,
        byte_offset: usize,
        name: &str,
    ) -> Option<&ScopedBindingDef> {
        self.binding_defs
            .iter()
            .filter(|d| {
                d.file_id == file_id
                    && d.scope_start <= byte_offset
                    && byte_offset <= d.scope_end
                    && d.name == name
            })
            .min_by_key(|d| d.scope_end.saturating_sub(d.scope_start))
    }
}

pub(super) fn unshadow_semantic_name(name: &str) -> Option<String> {
    if let Some(rest) = name.strip_prefix("__sh_") {
        if let Some((stem, suffix)) = rest.rsplit_once('_') {
            if !stem.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()) {
                return Some(stem.to_string());
            }
        }
        return None;
    }
    if name.is_empty() || name == "_" || name.starts_with("__") {
        return None;
    }
    Some(name.to_string())
}

pub(super) fn semantic_display_type(ty: &TypeExpr) -> Option<String> {
    let disp = ty.display_name();
    if disp.is_empty() || matches!(disp.as_str(), "Unknown" | "?" | "_") {
        None
    } else {
        Some(disp)
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct VerificationSummary {
    /// Total formal obligations recorded in `proofs` (`l0_fast_proofs + l1_smt_proofs + lean4_verified_proofs`).
    pub total_proofs: usize,
    /// Obligations discharged instantaneously by L0 abstract interpretation (0 SMT calls).
    pub l0_fast_proofs: usize,
    /// Obligations discharged by L1 Z3 SMT solver.
    pub l1_smt_proofs: usize,
    /// Obligations cryptographically discharged by the Lean 4 kernel (`ProofTier::Lean4Verified`).
    #[serde(default)]
    pub lean4_verified_proofs: usize,
    /// Automatic safety facts proved on ordinary code with ZERO user annotations
    /// (`bounds_checks_elided + overflow_free_ops + nonzero_divs_proved + infallible_casts`).
    pub zero_annotation_proofs: usize,
    /// Explicit contract/type/invariant/protocol proof obligations discharged.
    pub contract_proofs: usize,
    /// `target[index]` reads & writes statically proved in bounds (`0 <= i < len(target)`).
    pub bounds_checks_elided: usize,
    /// Integer arithmetic ops (`+`, `-`, `*`, `+=`, `-=`, `*=`) statically proved overflow-free (`nsw`).
    pub overflow_free_ops: usize,
    /// Integer divisions/modulos statically proved NonZero denominator.
    pub nonzero_divs_proved: usize,
    /// Refinement casts statically proved infallible.
    pub infallible_casts: usize,
    /// Safety obligations independently audited in-process by the minimal-TCB `FarkasUnsat` kernel
    /// (array/list bounds, `nsw` overflow freedom, and NonZero division denominators).
    pub farkas_kernel_audited: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckReport {
    pub ok: bool,
    pub proofs: Vec<ProofRecord>,
    pub diagnostics: Vec<Diagnostic>,
    /// Suppressible non-fatal warnings (e.g. `W0451` redundant type-invariant check).
    /// Warnings never cause `ok == false` or fail `taut check`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<Diagnostic>,
    pub manifest: Option<DistributedAppManifest>,
    /// Exact `(NodeId, inst)` keys of `target[index]` expressions statically proved in-bounds (`0 <= i < len(target)`).
    #[serde(default)]
    pub proved_safe_indices: ProofSet,
    /// Exact `(NodeId, inst)` keys of `refine_cast[T](x)` / `x as? T` statically proved infallible (`S <: T`).
    #[serde(default)]
    pub infallible_casts: ProofSet,
    /// Resolved display type name for every `refine_cast[T](x)` call (`T` vs `Result[T, Text]`) keyed by `NodeId`.
    #[serde(default)]
    pub refine_cast_types: BTreeMap<NodeId, String>,
    /// Unified verified middle-end IR facts (bounds elision, overflow-free ops, Tier-2 escape analysis, `@mem.fip`, HIR).
    #[serde(default)]
    pub mir: VerifiedMir,
    /// Authoritative compiler-resolved semantic index for LSP inlay hints, hover, and tooling
    /// (populated even when `ok == false` for IDE error-recovery workflows).
    #[serde(default)]
    pub semantic: SemanticIndex,
    /// Structured verification metrics separating zero-annotation automatic proofs from explicit contracts.
    #[serde(default)]
    pub summary: VerificationSummary,
    /// Concrete `FarkasUnsat` / algebraic kernel witnesses captured when proof recording is active (`--emit-proofs`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub kernel_witnesses: Vec<(String, taut_prove::proof_kernel::KernelRule)>,
    /// Zero-Z3 Layer-3 De Bruijn dependent-type certificate bundle (`dep_kernel_proofs.json`)
    /// captured when `proof fn` / `@proof.inductive` declarations are verified cleanly.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dep_kernel_bundle: Option<taut_prove::dep_kernel::DepKernelCertBundle>,
    /// Per-package `.tautmeta` separate-verification hit/miss statistics (`Wave 8C`).
    #[serde(
        default,
        skip_serializing_if = "crate::pkg_meta_plan::PkgMetaCheckStats::is_disabled"
    )]
    pub meta_stats: crate::pkg_meta_plan::PkgMetaCheckStats,
}

impl CheckReport {
    /// Returns the verified Typed HIR ONLY when verification succeeded (`self.ok`).
    /// Backends (`taut-lower`, `taut-mir`, `taut-llvm`, Cranelift JIT) must use this entry point,
    /// while LSP error-recovery tooling reads `self.semantic` even on partial/errored programs.
    pub fn verified_hir(&self) -> Option<&VerifiedHir> {
        self.ok.then_some(&self.mir.hir)
    }
}

use crate::checker_builtins::{
    BUILTIN_SIGS, is_firewalled_std_intrinsic, is_unsafe_builtin, lookup_builtin,
    std_intrinsic_replacement_hint,
};

pub(super) fn is_list_filled_callee(callee: &Expr) -> bool {
    match &callee.kind {
        ExprKind::Ident(fnm) => fnm == "list_filled",
        ExprKind::Field { target, field } if field == "filled" => match &target.kind {
            ExprKind::Ident(tn) => tn == "List",
            ExprKind::GenericInst { expr, .. } => {
                matches!(&expr.kind, ExprKind::Ident(tn) if tn == "List")
            }
            _ => false,
        },
        ExprKind::GenericInst { expr, .. } => match &expr.kind {
            ExprKind::Field { target, field } if field == "filled" => {
                matches!(&target.kind, ExprKind::Ident(tn) if tn == "List")
            }
            _ => false,
        },
        _ => false,
    }
}

pub(super) fn is_bytes_filled_callee(callee: &Expr) -> bool {
    match &callee.kind {
        ExprKind::Ident(fnm) => fnm == "bytes_filled",
        ExprKind::Field { target, field } if field == "filled" => {
            matches!(&target.kind, ExprKind::Ident(tn) if tn == "Bytes")
        }
        _ => false,
    }
}

pub(super) fn is_bytes_new_callee(callee: &Expr) -> bool {
    match &callee.kind {
        ExprKind::Ident(fnm) => fnm == "bytes_new",
        ExprKind::Field { target, field } if field == "new" => {
            matches!(&target.kind, ExprKind::Ident(tn) if tn == "Bytes")
        }
        _ => false,
    }
}

fn named_ty(name: &str) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args: Vec::new(),
        span: Span::default(),
    }
}

fn generic_ty(name: &str, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args,
        span: Span::default(),
    }
}

/// Execution options for [`check_program_with_config`].
#[derive(Debug, Clone, Copy)]
pub struct CheckConfig {
    pub force_serial: bool,
    pub bypass_fn_cache: bool,
    /// `D-67` / `DEF-86b`: fail closed on unwired `@verify.lean("...#thm")` functions even in library mode (0 runtime call sites).
    pub strict_wired: bool,
    /// Populate LSP-only `SemanticIndex` tables (`local_types`, `scopes`, `expr_end_types`,
    /// `binding_defs`, and `semantic.hir` clone). Disabled for CLI/build checks to save RAM & disk JSON.
    pub collect_semantic: bool,
    /// Retain per-function `ItemCheckDelta`s inside the process-global `FN_MEM_CACHE`.
    /// Enabled for LSP/in-process repeated checks; disabled for one-shot CLI checks to bound RSS.
    pub retain_fn_mem_cache: bool,
    /// Enable topological per-package `.tautmeta` separate-verification short-circuiting (`Wave 8C`).
    pub use_meta_cache: bool,
    /// Summary-only CLI mode: omits full codegen `VerifiedHir` materialization for `.tautmeta`-hit packages.
    pub summary_only: bool,
    /// Opt-in warning `W0451` for runtime `if` conditions implied/contradicted by `type`/`alias`
    /// `where` invariants (default `false`; zero-cost MIR dead-branch folding remains active regardless).
    pub warn_redundant_checks: bool,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            force_serial: false,
            bypass_fn_cache: false,
            strict_wired: false,
            collect_semantic: true,
            retain_fn_mem_cache: true,
            use_meta_cache: false,
            summary_only: false,
            warn_redundant_checks: false,
        }
    }
}

impl CheckConfig {
    pub fn for_cli() -> Self {
        Self {
            force_serial: false,
            bypass_fn_cache: false,
            strict_wired: false,
            collect_semantic: false,
            retain_fn_mem_cache: false,
            use_meta_cache: false,
            summary_only: false,
            warn_redundant_checks: false,
        }
    }

    pub fn for_cli_with_meta(use_meta_cache: bool, summary_only: bool) -> Self {
        Self {
            force_serial: false,
            bypass_fn_cache: false,
            strict_wired: false,
            collect_semantic: false,
            retain_fn_mem_cache: false,
            use_meta_cache,
            summary_only,
            warn_redundant_checks: false,
        }
    }
}

pub fn check_program(program: &Program) -> CheckReport {
    check_program_with_config(program, CheckConfig::default())
}

pub fn check_program_for_cli(program: &Program) -> CheckReport {
    check_program_with_config(program, CheckConfig::for_cli())
}

/// CLI `taut check` entrypoint supporting topological per-package `.tautmeta` short-circuiting.
pub fn check_program_cli_with_meta(
    program: &Program,
    use_meta_cache: bool,
    summary_only: bool,
) -> CheckReport {
    check_program_with_config(
        program,
        CheckConfig::for_cli_with_meta(use_meta_cache, summary_only),
    )
}

pub fn check_program_with_options(
    program: &Program,
    force_serial: bool,
    bypass_fn_cache: bool,
) -> CheckReport {
    check_program_with_config(
        program,
        CheckConfig {
            force_serial,
            bypass_fn_cache,
            ..CheckConfig::default()
        },
    )
}

pub fn check_program_with_config(program: &Program, cfg: CheckConfig) -> CheckReport {
    crate::rss_profile::checkpoint("verify:enter");

    // 00. Topological Per-Package `.tautmeta` Separate-Verification Planner (`Wave 8C`):
    //     When enabled (and not disabled by `--no-meta-cache` / `TAUT_NO_*` / proof recording),
    //     probes SHA-256-sealed per-package `.tautmeta` entries across the package DAG.
    //     If every package hits (warm unchanged check) and summary-only mode is active, returns
    //     immediately in single-digit milliseconds without constructing `CheckerCtx`!
    let mut meta_plan = if cfg.use_meta_cache
        && !cfg.bypass_fn_cache
        && !crate::pkg_meta_plan::meta_cache_disabled()
        && !crate::smt::is_proof_recording()
    {
        let plan = crate::pkg_meta_plan::build_pkg_meta_plan(program);
        if plan.can_short_circuit_whole_program(cfg.summary_only) {
            if let Some(mut rep) = plan.try_into_all_hit_report(program) {
                if !cfg.warn_redundant_checks {
                    rep.warnings.retain(|w| w.code != "W0451");
                }
                return rep;
            }
            None
        } else {
            Some(plan)
        }
    } else {
        None
    };
    let empty_skipped = BTreeSet::new();
    let skipped_pkgs_ref: &BTreeSet<u32> = meta_plan
        .as_ref()
        .filter(|_| cfg.summary_only)
        .map(|p| &p.skipped_pkg_ids)
        .unwrap_or(&empty_skipped);

    // 0. Standalone Closed-World Name, Type, Record-Literal & Lexical-Scope Resolution Pass
    //    (zero `"Any"` fallback; catches unknown types, unknown record literals, undefined variables,
    //    and sibling-loop/block scope leaks BEFORE typechecking/SMT!).
    let resolve_rep = crate::resolve::resolve_program_skipping_pkgs(program, skipped_pkgs_ref);
    crate::rss_profile::checkpoint("verify:after_resolve");

    // 0b. Unified Typed SSA MIR CFG Safety Chokepoint (`D-06`):
    //     Run BEFORE `CheckerCtx::new` using target-filtered streaming batches (max 32 fns/batch)
    //     so lowering never clones the entire 70MB+ AST or lowers 1,000+ non-target functions at once.
    //     Diagnostics are still merged ONLY if the full frontend pass emits zero `E01`/`E02` errors.
    let precomputed_cfg_diags = if resolve_rep
        .diagnostics
        .iter()
        .all(|d| !d.code.starts_with("E01") && !d.code.starts_with("E02"))
    {
        let diags = audit_stream::run_streaming_mir_cfg_audit(program, skipped_pkgs_ref);
        crate::rss_profile::checkpoint("verify:after_mir_audit_pre");
        diags
    } else {
        Vec::new()
    };

    let mut ctx = CheckerCtx::new(program);
    crate::rss_profile::checkpoint("verify:after_ctx_new");
    ctx.smt.collect_semantic = cfg.collect_semantic;
    ctx.smt.retain_fn_mem_cache = cfg.retain_fn_mem_cache;

    if let Some(ref mut plan) = meta_plan {
        ctx.smt.collect_pkg_meta = true;
        if cfg.summary_only && !plan.skipped_pkg_ids.is_empty() {
            ctx.acc.skipped_pkg_ids = plan.skipped_pkg_ids.clone();
            crate::db::record_fn_cache_hits(plan.stats.skipped_items);
            // Replay verified cached proofs, counts, `pub_inferred_ensures`, and `pub_fn_summaries`
            // from every `.tautmeta`-hit package so downstream missed packages inherit identical facts!
            let mut hit_pub_ens: BTreeMap<(u32, String), Vec<Expr>> = BTreeMap::new();
            for &pid in &plan.topo_order {
                if let Some((meta, reanchored, reanchored_warnings)) = plan.cached_hits.remove(&pid) {
                    if !meta.public_interface_digest.is_empty() {
                        ctx.acc
                            .skipped_pkg_pub_digests
                            .insert(pid, meta.public_interface_digest.clone());
                    }
                    ctx.acc.proofs.extend(reanchored);
                    ctx.acc.warnings.extend(reanchored_warnings);
                    ctx.acc.meta_replayed_bounds_elided += meta.proof_summary.bounds_checks_elided;
                    ctx.acc.meta_replayed_overflow_free += meta.proof_summary.overflow_free_ops;
                    ctx.acc.meta_replayed_nonzero_divs += meta.proof_summary.nonzero_divs_proved;
                    ctx.acc.meta_replayed_infallible_casts += meta.proof_summary.infallible_casts;
                    ctx.acc.farkas_kernel_audited += meta.proof_summary.farkas_kernel_audited;
                    ctx.acc.fn_summaries.extend(meta.pub_fn_summaries);
                    for (fname, ens) in meta.pub_inferred_ensures {
                        if !ens.is_empty() {
                            hit_pub_ens.insert((pid, fname), ens);
                        }
                    }
                }
            }
            if !hit_pub_ens.is_empty() {
                for item in &program.items {
                    if let Item::Fn(f) = item {
                        let pid = program
                            .file_packages
                            .get(f.span.file_id as usize)
                            .copied()
                            .unwrap_or(0);
                        if let Some(ens) = hit_pub_ens.get(&(pid, f.name.clone())) {
                            ctx.apply_phase1_inferred_ensures(f, ens);
                        }
                    }
                }
            }
        }
    }

    // Run Layer-3 Complete Formal Verification (Iris separation logic + De Bruijn LCF tactics)
    // FIRST so only kernel-verified `proof fn` theorems are eligible for Layer-3 -> Layer-1
    // bridging (strictly Fail-Closed against broken/unverified proofs!).
    let l3_proofs_before = ctx.acc.proofs.len();
    let l3_out = layer3::run_layer3_verification(program, &mut ctx.acc.diagnostics, &mut ctx.acc.proofs);
    if ctx.smt.collect_pkg_meta && ctx.acc.proofs.len() > l3_proofs_before {
        for p in &ctx.acc.proofs[l3_proofs_before..] {
            let pid = program
                .file_packages
                .get(p.span.file_id as usize)
                .copied()
                .unwrap_or(0);
            ctx.acc.per_pkg_acc.entry(pid).or_default().proofs.push(p.clone());
        }
    }
    for (ob, rule) in l3_out.kernel_witnesses {
        ctx.record_farkas_audit(ob, rule);
    }
    let l3_dep_kernel_bundle = l3_out.dep_kernel_bundle;
    ctx.defs.verified_layer3_proof_spans = Arc::new(l3_out.verified_proof_fn_spans);

    ctx.check_all_with_options(program, cfg.force_serial, cfg.bypass_fn_cache);
    crate::rss_profile::checkpoint("verify:after_check_all");
    let gen_proofs_before = ctx.acc.proofs.len();
    ctx.check_generic_instantiation_proofs();
    if ctx.smt.collect_pkg_meta && ctx.acc.proofs.len() > gen_proofs_before {
        for p in &ctx.acc.proofs[gen_proofs_before..] {
            let pid = program
                .file_packages
                .get(p.span.file_id as usize)
                .copied()
                .unwrap_or(0);
            ctx.acc.per_pkg_acc.entry(pid).or_default().proofs.push(p.clone());
        }
    }
    crate::rss_profile::checkpoint("verify:after_generic_insts");

    // Merge standalone resolution diagnostics (deduplicating against identical `(code, file_id, line)`
    // or more specific downstream diagnostics at the same site).
    for rd in resolve_rep.diagnostics {
        let already = ctx.acc.diagnostics.iter().any(|existing| {
            existing.span.file_id == rd.span.file_id
                && existing.span.line == rd.span.line
                && (existing.code == rd.code
                    || matches!(existing.code.as_str(), "E0105" | "E0106" | "E0203" | "E0206" | "E0500"))
        });
        if !already {
            ctx.acc.diagnostics.push(rd);
        }
    }

    // Merge precomputed CFG safety diagnostics (`E0433` totality and `E0821` linear consumption)
    // when frontend emitted zero E01/E02 errors.
    if !precomputed_cfg_diags.is_empty()
        && ctx
            .acc.diagnostics
            .iter()
            .all(|d| !d.code.starts_with("E01") && !d.code.starts_with("E02"))
    {
        for cd in precomputed_cfg_diags {
            let already_reported = ctx.acc.diagnostics.iter().any(|existing| {
                existing.code == cd.code
                    && (existing.span.file_id == cd.span.file_id
                        && existing.span.line.abs_diff(cd.span.line) <= 2)
            });
            if !already_reported && matches!(cd.code.as_str(), "E0433" | "E0821" | "E0862") {
                ctx.acc.diagnostics.push(Diagnostic {
                    code: cd.code,
                    message: cd.message,
                    span: cd.span,
                    notes: cd.notes,
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
    }

    // D-67 / DEF-86b: Wired `@verify.lean("...#thm")` reachability gate (fail closed on 0-call-site dead spec pins).
    for unwired in crate::pins::find_unwired_verify_pins(program, cfg.strict_wired) {
        ctx.acc.diagnostics.push(Diagnostic {
            code: "E0762".into(),
            message: format!(
                "`@{}` function `{}` (pinned to `{}`) has 0 runtime call sites reachable from entrypoints",
                unwired.attr_name, unwired.fn_name, unwired.proof_ref
            ),
            span: unwired.span,
            notes: vec![format!(
                "call `{}` from a live runtime entrypoint (`main`, `@ffi.export`, `@codegen.used`, or `@gpu.kernel`) or remove dead `@{}` theatre (D-67 / DEF-86b)",
                unwired.fn_name, unwired.attr_name
            )],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    // D-72: Anti-mint-and-consume `@linear` theatre (`E0823`) + `@verify.gate` /
    // `@verify.requires_gate(...)` CFG dominance verification (`E0763`).
    let d72_rep = crate::verify_gate::check_d72_linear_and_gates(program, &ctx.acc.hir);
    ctx.acc.diagnostics.extend(d72_rep.diagnostics);
    for p in d72_rep.proofs {
        if ctx.smt.collect_pkg_meta {
            let pid = program
                .file_packages
                .get(p.span.file_id as usize)
                .copied()
                .unwrap_or(0);
            ctx.acc.per_pkg_acc.entry(pid).or_default().proofs.push(p.clone());
        }
        ctx.acc.proofs.push(p);
    }

    // Call-chain `@verify.checkfree` soundness verification (`E0622`): propagate remaining
    // managed runtime checks across synchronous direct calls, combinators, callbacks & recursion.
    checkfree_chain::verify_checkfree_call_chains(&mut ctx, program);

    let mut f64_shader_items = BTreeSet::new();
    for item in &program.items {
        match item {
            Item::Record(r) if taut_syntax::has_gpu_struct(&r.attrs) => {
                if r.fields.iter().any(|f| ctx.kernel_type_uses_scalar(&f.ty, ScalarKind::F64, &mut BTreeSet::new())) {
                    f64_shader_items.insert(r.name.clone());
                }
                if r.fields.iter().any(|f| ctx.kernel_type_uses_scalar(&f.ty, ScalarKind::BF16, &mut BTreeSet::new())) {
                    ctx.acc.bf16_shader_items.insert(r.name.clone());
                }
            }
            Item::Fn(f) if crate::gpu_graph::has_gpu_graph_attr(&f.attrs) => {
                if f.params.iter().map(|p| &p.ty).chain(f.ret_ty.iter()).any(|ty|
                    ctx.kernel_type_uses_scalar(ty, ScalarKind::F64, &mut BTreeSet::new())) {
                    f64_shader_items.insert(f.name.clone());
                }
            }
            _ => {}
        }
    }

    // Release all read-only AST/symbol/SMT tables before ghost analysis, model checking, and report assembly!
    ctx.release_readonly_tables();
    crate::rss_profile::release_allocator_memory();
    crate::rss_profile::checkpoint("verify:after_release_tables");

    // Compile-time ghost field non-interference check (`E0703`):
    // ensures `ghost` record fields cannot influence production branches, loops, non-ghost writes,
    // return values, or side effects before Cranelift/LLVM runtime layout erasure, and attaches
    // the verified erasure plan to `VerifiedHir` so `taut-lower` stays decoupled from `taut-verify`.
    let (ghost_diags, mut ghost_plan) =
        crate::ghost::analyze_ghost_fields_with_hir(program, Some(&ctx.acc.hir));
    crate::rss_profile::checkpoint("verify:after_ghost");
    ghost_plan.erased_spec_fns.extend(l3_out.erased_spec_fns);
    if ghost_diags.is_empty() {
        ctx.acc.hir.ghost_plan = Some(ghost_plan);
    } else {
        ctx.acc.diagnostics.extend(ghost_diags);
    }

    // Surface structured diagnostics emitted during module attribute resolution, deprecation scans
    // (`W0455`), or `@comptime.check` hooks (e.g. `E0216`, `P2010`/`P2014`, `E0953`, or custom user
    // error codes such as `WIRE001`). Only explicitly tagged `cd.is_warning` entries route to
    // `ctx.acc.warnings` (deduped by code+span); all other comptime diagnostics fail closed as errors.
    for cd in &program.comptime_diagnostics {
        let diag = Diagnostic {
            code: cd.code.clone(),
            message: cd.message.clone(),
            span: cd.span,
            notes: cd.notes.clone(),
            counterexample: BTreeMap::new(), counterexample_kind: None,
        };
        if cd.is_warning {
            if !ctx.acc.warnings.iter().any(|w| {
                w.code == diag.code
                    && w.span.file_id == diag.span.file_id
                    && w.span.start == diag.span.start
                    && w.span.end == diag.span.end
            }) {
                ctx.acc.warnings.push(diag);
            }
        } else {
            ctx.acc.diagnostics.push(diag);
        }
    }

    // Read Derived DistributedAppManifest emitted by pure-Taut `std/sync/topology.taut`
    let manifest = match solve_distributed_manifest(program) {
        Ok(m) => m,
        Err(errs) => {
            for e in errs {
                ctx.acc.diagnostics.push(e);
            }
            None
        }
    };

    // Run Protocol / Lock-Lattice / Executable StateMachine Model Checks (Fail-Closed!)
    // Ensures `taut check`, `taut build`, `taut test`, and `taut lsp` NEVER silently exit 0
    // on violated protocol invariants, invalid negative controls, or fail-closed `Unknown` outcomes.
    let has_comptime_lock_diag = program.comptime_diagnostics.iter().any(|d| d.code == "E0953");
    let proto_report = crate::modelcheck::check_program_protocols_with_comptime_props(
        program,
        &ctx.acc.hir.comptime_type_props,
    );
    crate::rss_profile::checkpoint("verify:after_modelcheck");
    for c in &proto_report.cases {
        let span = c.diagnostic_span.unwrap_or(Span::new(0, 0, 1, 1));
        if c.passed {
            ctx.push_proof_for_fn(
                c.protocol.clone(),
                ObligationKind::StateTransition,
                ObligationCategory::StateTransition,
                ProofTier::L1Smt,
                span,
                format!(
                    "modelcheck({:?}, {} states): {} :: {}",
                    c.verdict, c.states_explored, c.protocol, c.case_name
                ),
            );
        } else {
            if c.protocol.starts_with("Lock") && has_comptime_lock_diag {
                continue;
            }
            let (code, headline) = match c.verdict {
                crate::modelcheck::ModelCheckVerdict::Unknown => (
                    "E0951",
                    format!(
                        "model check `{}` :: `{}` returned Unknown (fail-closed): {}",
                        c.protocol,
                        c.case_name,
                        c.reason.as_deref().unwrap_or("exploration incomplete or unsupported construct")
                    ),
                ),
                crate::modelcheck::ModelCheckVerdict::CounterexampleFound if c.protocol.starts_with("Lock") => (
                    "E0953",
                    format!(
                        "lock ordering violation in `{}` :: `{}`: {}",
                        c.protocol,
                        c.case_name,
                        c.reason
                            .as_deref()
                            .or(c.violated_invariant.as_deref())
                            .unwrap_or("lock lattice violated")
                    ),
                ),
                crate::modelcheck::ModelCheckVerdict::CounterexampleFound if c.expect_violation => (
                    "E0952",
                    format!(
                        "negative-control fault `{}` :: `{}` failed validation: {}",
                        c.protocol,
                        c.case_name,
                        c.reason.as_deref().unwrap_or("fault did not trigger expected invariant")
                    ),
                ),
                crate::modelcheck::ModelCheckVerdict::CounterexampleFound => (
                    "E0950",
                    format!(
                        "protocol invariant `{}` violated in `{}` :: `{}` ({} states explored)",
                        c.violated_invariant.as_deref().unwrap_or("<unknown>"),
                        c.protocol,
                        c.case_name,
                        c.states_explored
                    ),
                ),
                _ => (
                    "E0952",
                    format!(
                        "negative-control fault `{}` :: `{}` did not violate any invariant ({} states explored)",
                        c.protocol, c.case_name, c.states_explored
                    ),
                ),
            };
            let mut notes = Vec::new();
            if let Some(r) = &c.reason {
                if !headline.contains(r.as_str()) {
                    notes.push(r.clone());
                }
            }
            if !c.counterexample_trace.is_empty() {
                notes.push(format!(
                    "counterexample trace: {}",
                    c.counterexample_trace.join(" -> ")
                ));
            }
            if let Some(last_state) = c.counterexample_states.last() {
                notes.push(format!("violating state: {}", last_state));
            }
            ctx.acc.diagnostics.push(Diagnostic {
                code: code.into(),
                message: headline,
                span,
                notes,
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }

    // Polish verification diagnostics: sanitize counterexample models to business-level
    // variables (stripping internal SSA/temp symbols & unrelated global constants, formatting
    // flattened fields as `order.qty`) and explicitly classify concrete refutation vs
    // fail-closed undetermined obligations.
    polish_diagnostics_for_program(program, &mut ctx.acc.diagnostics);

    let refine_cast_types: BTreeMap<NodeId, String> = ctx
        .acc.refine_cast_types
        .into_iter()
        .map(|(k, v)| (k, v.display_name()))
        .collect();
    // Retain ONLY `NodeId -> Span` entries for proved/annotated `NodeId`s that CLI `--profile-proofs`
    // and LSP hover/inlay hints actually query (~50x smaller RAM & disk JSON than all AST nodes!).
    let mut needed_node_ids: BTreeSet<NodeId> = BTreeSet::new();
    for pk in &ctx.acc.proved_safe_indices.keys {
        needed_node_ids.insert(pk.node_id);
    }
    for pk in &ctx.acc.proved_no_overflow.keys {
        needed_node_ids.insert(pk.node_id);
    }
    for pk in &ctx.acc.proved_nonzero_divs.keys {
        needed_node_ids.insert(pk.node_id);
    }
    for pk in &ctx.acc.infallible_casts.keys {
        needed_node_ids.insert(pk.node_id);
    }
    for &nid in refine_cast_types.keys() {
        needed_node_ids.insert(nid);
    }
    let node_spans = audit_stream::collect_needed_node_spans(program, &needed_node_ids);
    ctx.acc.hir.canonicalize_type_pool();
    let hir_for_semantic = if cfg.collect_semantic {
        ctx.acc.hir.clone()
    } else {
        VerifiedHir::default()
    };
    crate::rss_profile::checkpoint("verify:after_node_spans_and_hir_clone");
    let mir = VerifiedMir {
        proved_safe_indices: ctx.acc.proved_safe_indices.clone(),
        proved_no_overflow: ctx.acc.proved_no_overflow.clone(),
        proved_nonzero_divs: ctx.acc.proved_nonzero_divs.clone(),
        infallible_casts: ctx.acc.infallible_casts.clone(),
        refine_cast_types: refine_cast_types.clone(),
        node_spans,
        hir: ctx.acc.hir,
        non_escaping_vars: ctx.acc.non_escaping_vars,
        stack_promotable_vars: ctx.acc.stack_promotable_vars,
        fip_verified_fns: ctx.acc.fip_verified_fns,
        arena_verified_fns: ctx.acc.arena_verified_fns,
        no_cow_fns: ctx.acc.no_cow_fns,
        checkfree_verified_fns: ctx.acc.checkfree_verified_fns,
        gpu_graphs: ctx.acc.gpu_graphs,
        kernel_dispatch_contracts: ctx.acc.kernel_dispatch_contracts,
        bf16_shader_items: Some(ctx.acc.bf16_shader_items),
        f64_shader_items,
        fn_summaries: ctx.acc.fn_summaries,
    };

    // Flush batched SMT VC disk cache once at the end of module verification (eliminates O(N^2) writes).
    crate::smt::flush_vc_disk_cache();

    let l0_fast_proofs = ctx.acc.proofs.iter().filter(|p| p.tier == ProofTier::L0Fast).count();
    let lean4_verified_proofs = ctx
        .acc
        .proofs
        .iter()
        .filter(|p| p.tier == ProofTier::Lean4Verified)
        .count();
    let l1_smt_proofs = ctx.acc.proofs.iter().filter(|p| p.tier == ProofTier::L1Smt).count();
    let bounds_checks_elided = ctx.acc.proved_safe_indices.len() + ctx.acc.meta_replayed_bounds_elided;
    let overflow_free_ops = ctx.acc.proved_no_overflow.len() + ctx.acc.meta_replayed_overflow_free;
    let nonzero_divs_proved = ctx.acc.proved_nonzero_divs.len() + ctx.acc.meta_replayed_nonzero_divs;
    let infallible_casts_count = ctx.acc.infallible_casts.len() + ctx.acc.meta_replayed_infallible_casts;
    let contract_proofs = ctx
        .acc
        .proofs
        .iter()
        .filter(|p| !matches!(p.category, ObligationCategory::Bounds | ObligationCategory::DivZero))
        .count();
    let summary = VerificationSummary {
        total_proofs: ctx.acc.proofs.len(),
        l0_fast_proofs,
        l1_smt_proofs,
        lean4_verified_proofs,
        zero_annotation_proofs: bounds_checks_elided
            + overflow_free_ops
            + nonzero_divs_proved
            + infallible_casts_count,
        contract_proofs,
        bounds_checks_elided,
        overflow_free_ops,
        nonzero_divs_proved,
        infallible_casts: infallible_casts_count,
        farkas_kernel_audited: ctx.acc.farkas_kernel_audited,
    };

    let per_pkg_acc = std::mem::take(&mut ctx.acc.per_pkg_acc);
    let meta_stats = meta_plan
        .as_ref()
        .map(|p| p.stats.clone())
        .unwrap_or_default();

    let mut report = CheckReport {
        ok: ctx.acc.diagnostics.is_empty(),
        proofs: ctx.acc.proofs,
        diagnostics: ctx.acc.diagnostics,
        warnings: ctx.acc.warnings,
        manifest,
        proved_safe_indices: ctx.acc.proved_safe_indices,
        infallible_casts: ctx.acc.infallible_casts,
        refine_cast_types,
        mir,
        semantic: SemanticIndex {
            local_types: ctx.acc.semantic_local_types,
            scopes: ctx.acc.semantic_scopes,
            expr_end_types: ctx.acc.semantic_expr_end_types,
            binding_defs: ctx.acc.semantic_binding_defs,
            hir: hir_for_semantic,
        },
        summary,
        kernel_witnesses: ctx.acc.kernel_witnesses,
        dep_kernel_bundle: l3_dep_kernel_bundle,
        meta_stats,
    };
    if let Some(plan) = meta_plan {
        plan.persist_missed_packages(program, &per_pkg_acc, &report);
    }
    if !cfg.warn_redundant_checks {
        report.warnings.retain(|w| w.code != "W0451");
    }
    report
}

/// Standalone refinement subsumption check between two types in `program` (used by `taut-codegen`
/// and `taut lsp` for `refine_cast[T](x)` / `as?` lowering and hover).
pub fn check_type_subsumption(program: &Program, src_ty: &TypeExpr, dst_ty: &TypeExpr) -> CastVerdict {
    let ctx = CheckerCtx::new(program);
    ctx.eval_type_subsumption(src_ty, dst_ty)
}

/// Shared compiler-frontend static type/name/call/method oracle used by `evolve.rs` so
/// evolution verification reuses the exact frontend checker (`E02xx`/`E03xx`/`E05xx`) and
/// expression type inference instead of maintaining a divergent static checker.
pub struct FrontendTypeOracle {
    ctx: CheckerCtx,
}

impl FrontendTypeOracle {
    pub fn new(program: &Program) -> Self {
        let mut expanded = program.clone();
        taut_syntax::expand_derives(&mut expanded);
        let ctx = CheckerCtx::new(&expanded);
        Self { ctx }
    }

    /// Runs the compiler frontend static checker and returns unconditional static
    /// type/name/arity/method/exhaustiveness/interface diagnostics (`E02xx`/`E03xx`/`E05xx`).
    pub fn audit_static_diagnostics(&mut self, program: &Program) -> Vec<Diagnostic> {
        self.ctx.acc.diagnostics.clear();
        self.ctx.check_all(program);
        self.ctx
            .acc.diagnostics
            .iter()
            .filter(|d| {
                d.code.starts_with("E02")
                    || d.code.starts_with("E03")
                    || d.code.starts_with("E05")
            })
            .cloned()
            .collect()
    }

    #[allow(dead_code)]
    pub fn infer_expr_type(
        &self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        self.ctx.infer_expr_type(expr, var_types)
    }
}

#[derive(Debug, Clone)]
struct VariantInfo {
    enum_name: String,
    payload_tys: Vec<TypeExpr>,
    file_id: u32,
}

#[derive(Debug, Clone)]
enum ResolvedVariant<'a> {
    Found(&'a VariantInfo),
    Ambiguous(Vec<&'a VariantInfo>),
    NotFound,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ItemCheckDelta {
    #[serde(default)]
    pub expected_node_count: usize,
    #[serde(default)]
    pub source_file_id: u32,
    #[serde(default)]
    pub source_item_start: usize,
    #[serde(default)]
    pub source_item_end: usize,
    #[serde(default)]
    pub source_item_line: usize,
    #[serde(default)]
    pub source_item_col: usize,
    /// Maps each `file_id` referenced in this cached delta (e.g. an `impl`'s own file plus
    /// sibling `std/` interface contract files) to its canonical path for exact cross-program
    /// `file_id` re-anchoring.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub file_id_paths: BTreeMap<u32, String>,
    pub fip_verified_fns: BTreeSet<String>,
    pub arena_verified_fns: BTreeSet<String>,
    #[serde(default)]
    pub no_cow_fns: BTreeSet<String>,
    pub checkfree_verified_fns: BTreeSet<String>,
    pub proved_safe_indices: ProofSet,
    pub proved_no_overflow: ProofSet,
    pub proved_nonzero_divs: ProofSet,
    #[serde(default)]
    pub farkas_kernel_audited: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub kernel_witnesses: Vec<(String, taut_prove::proof_kernel::KernelRule)>,
    pub infallible_casts: ProofSet,
    pub refine_cast_types: BTreeMap<NodeId, TypeExpr>,
    #[serde(default)]
    pub hir: VerifiedHir,
    #[serde(default)]
    pub pending_generic_insts: BTreeMap<String, (String, BTreeMap<String, TypeExpr>)>,
    #[serde(default)]
    pub semantic_local_types: BTreeMap<u64, String>,
    #[serde(default)]
    pub semantic_scopes: Vec<ScopedVarTypes>,
    #[serde(default)]
    pub semantic_expr_end_types: BTreeMap<u64, String>,
    #[serde(default)]
    pub semantic_binding_defs: Vec<ScopedBindingDef>,
    pub non_escaping_vars: BTreeMap<String, BTreeSet<String>>,
    pub stack_promotable_vars: BTreeMap<String, BTreeSet<String>>,
    pub gpu_graphs: Vec<taut_syntax::GpuGraphPlan>,
    #[serde(default)]
    pub kernel_dispatch_contracts: BTreeMap<String, Result<taut_syntax::GpuDispatchContract, String>>,
    pub bf16_shader_items: BTreeSet<String>,
    pub fn_summaries: BTreeMap<String, MirFnSummary>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inferred_ensures: Vec<Expr>,
    pub proofs: Vec<ProofRecord>,
    pub diagnostics: Vec<Diagnostic>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<Diagnostic>,
    /// Closed-world call-site integer argument interval join for private non-generic functions:
    /// `callee_fn_name -> (unique_call_site_spans, per_param_joined_interval)`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub private_fn_call_bounds:
        BTreeMap<String, (BTreeSet<(u32, usize, usize)>, Vec<Option<(i128, i128)>>)>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub failed_trait_laws: BTreeSet<(String, String)>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub trait_law_deps: BTreeMap<(String, String), Vec<(String, String, Span)>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub generic_bound_uses: Vec<(String, String, Span)>,
}

impl ItemCheckDelta {
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn extend_from(&mut self, d: ItemCheckDelta) {
        self.fip_verified_fns.extend(d.fip_verified_fns);
        self.arena_verified_fns.extend(d.arena_verified_fns);
        self.no_cow_fns.extend(d.no_cow_fns);
        self.checkfree_verified_fns.extend(d.checkfree_verified_fns);
        self.proved_safe_indices.extend_from(d.proved_safe_indices);
        self.proved_no_overflow.extend_from(d.proved_no_overflow);
        self.proved_nonzero_divs.extend_from(d.proved_nonzero_divs);
        self.farkas_kernel_audited += d.farkas_kernel_audited;
        self.kernel_witnesses.extend(d.kernel_witnesses);
        self.infallible_casts.extend_from(d.infallible_casts);
        self.refine_cast_types.extend(d.refine_cast_types);
        self.hir.extend_from(d.hir);
        self.pending_generic_insts.extend(d.pending_generic_insts);
        self.semantic_local_types.extend(d.semantic_local_types);
        self.semantic_scopes.extend(d.semantic_scopes);
        self.semantic_expr_end_types.extend(d.semantic_expr_end_types);
        self.semantic_binding_defs.extend(d.semantic_binding_defs);
        self.non_escaping_vars.extend(d.non_escaping_vars);
        self.stack_promotable_vars.extend(d.stack_promotable_vars);
        self.gpu_graphs.extend(d.gpu_graphs);
        self.kernel_dispatch_contracts.extend(d.kernel_dispatch_contracts);
        self.bf16_shader_items.extend(d.bf16_shader_items);
        self.fn_summaries.extend(d.fn_summaries);
        self.inferred_ensures.extend(d.inferred_ensures);
        self.proofs.extend(d.proofs);
        self.diagnostics.extend(d.diagnostics);
        self.warnings.extend(d.warnings);
        merge_private_fn_call_bounds(&mut self.private_fn_call_bounds, d.private_fn_call_bounds);
        self.failed_trait_laws.extend(d.failed_trait_laws);
        for (k, vs) in d.trait_law_deps {
            self.trait_law_deps.entry(k).or_default().extend(vs);
        }
        self.generic_bound_uses.extend(d.generic_bound_uses);
    }
}

pub(crate) fn merge_private_fn_call_bounds(
    dst: &mut BTreeMap<String, (BTreeSet<(u32, usize, usize)>, Vec<Option<(i128, i128)>>)>,
    src: BTreeMap<String, (BTreeSet<(u32, usize, usize)>, Vec<Option<(i128, i128)>>)>,
) {
    for (fname, (spans, bounds)) in src {
        match dst.get_mut(&fname) {
            None => {
                dst.insert(fname, (spans, bounds));
            }
            Some((dspans, dbounds)) => {
                dspans.extend(spans);
                if dbounds.len() != bounds.len() {
                    for slot in dbounds.iter_mut() {
                        *slot = None;
                    }
                } else {
                    for (d, s) in dbounds.iter_mut().zip(bounds.into_iter()) {
                        *d = match (*d, s) {
                            (Some((dlo, dhi)), Some((slo, shi))) => {
                                Some((dlo.min(slo), dhi.max(shi)))
                            }
                            _ => None,
                        };
                    }
                }
            }
        }
    }
}

fn reanchor_expr_spans(e: &mut Expr, span: Span) {
    e.span = span;
    match &mut e.kind {
        ExprKind::Binary { left, right, .. } => {
            reanchor_expr_spans(left, span);
            reanchor_expr_spans(right, span);
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Try(expr)
        | ExprKind::Old(expr)
        | ExprKind::Await(expr)
        | ExprKind::Cast { expr, .. }
        | ExprKind::TryCast { expr, .. } => {
            reanchor_expr_spans(expr, span);
        }
        ExprKind::Call { callee, args } => {
            reanchor_expr_spans(callee, span);
            for a in args {
                reanchor_expr_spans(&mut a.value, span);
            }
        }
        ExprKind::Field { target, .. } => reanchor_expr_spans(target, span),
        ExprKind::Index { target, index } => {
            reanchor_expr_spans(target, span);
            reanchor_expr_spans(index, span);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            reanchor_expr_spans(cond, span);
            then_block.span = span;
            if let Some(t) = &mut then_block.tail {
                reanchor_expr_spans(t, span);
            }
            if let Some(eb) = else_branch {
                reanchor_expr_spans(eb, span);
            }
        }
        ExprKind::Block(b) => {
            b.span = span;
            if let Some(t) = &mut b.tail {
                reanchor_expr_spans(t, span);
            }
        }
        _ => {}
    }
}

