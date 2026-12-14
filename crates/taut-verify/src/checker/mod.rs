mod audit_stream;
mod builtin_methods;
mod contracts;
mod contracts_post;
mod contracts_phi;
mod contracts_kernel;
mod ctx_init;
mod decls;
mod diag_polish;
mod distinct;
mod exprs;
mod exprs_calls;
mod exprs_call_dispatch;
mod exprs_dispatch;
mod exprs_patterns;
mod exprs_type_check;
mod fn_check;
mod fn_check_assign;
mod fn_check_induction;
mod fn_check_loops;
mod fn_check_stmts;
mod helpers;
mod helpers_idents;
mod helpers_loops;
mod helpers_loops_analysis;
mod helpers_loops_houdini;
mod layer3;
mod lean_bridge;
mod modifies;
mod overload;
mod parallel_driver;
mod purity_ghost;
mod runtime_primitives;
mod smt_bridge;
mod subst;
mod types;

use smt_bridge::{
    block_has_unguarded_loop, compute_non_total_fns, compute_recursive_fn_sccs,
};

use fn_check_loops::*;

pub use diag_polish::emit_repro_test_from_diagnostics;
pub use lean_bridge::check_cached_verify_lean_cert;
use diag_polish::polish_diagnostics_for_program;
pub(crate) use modifies::{ParamModifies, compute_program_fn_modifies};

use helpers::*;
use helpers_idents::*;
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
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use taut_syntax::*;

pub use taut_prove::diag::{CastVerdict, Diagnostic, ProofRecord, ProofTier};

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
    /// Total formal obligations recorded in `proofs` (`l0_fast_proofs + l1_smt_proofs`).
    pub total_proofs: usize,
    /// Obligations discharged instantaneously by L0 abstract interpretation (0 SMT calls).
    pub l0_fast_proofs: usize,
    /// Obligations discharged by L1 Z3 SMT solver.
    pub l1_smt_proofs: usize,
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
    pub strict_overflow: bool,
    /// `D-67` / `DEF-86b`: fail closed on unwired `@verify.pin` functions even in library mode (0 runtime call sites).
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
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            force_serial: false,
            bypass_fn_cache: false,
            strict_overflow: false,
            strict_wired: false,
            collect_semantic: true,
            retain_fn_mem_cache: true,
            use_meta_cache: false,
            summary_only: false,
        }
    }
}

impl CheckConfig {
    pub fn for_cli(strict_overflow: bool) -> Self {
        Self {
            force_serial: false,
            bypass_fn_cache: false,
            strict_overflow,
            strict_wired: false,
            collect_semantic: false,
            retain_fn_mem_cache: false,
            use_meta_cache: false,
            summary_only: false,
        }
    }

    pub fn for_cli_with_meta(
        strict_overflow: bool,
        use_meta_cache: bool,
        summary_only: bool,
    ) -> Self {
        Self {
            force_serial: false,
            bypass_fn_cache: false,
            strict_overflow,
            strict_wired: false,
            collect_semantic: false,
            retain_fn_mem_cache: false,
            use_meta_cache,
            summary_only,
        }
    }
}

pub fn check_program(program: &Program) -> CheckReport {
    check_program_with_config(program, CheckConfig::default())
}

pub fn check_program_for_cli(program: &Program, strict_overflow: bool) -> CheckReport {
    check_program_with_config(program, CheckConfig::for_cli(strict_overflow))
}

/// CLI `taut check` entrypoint supporting topological per-package `.tautmeta` short-circuiting.
pub fn check_program_cli_with_meta(
    program: &Program,
    strict_overflow: bool,
    use_meta_cache: bool,
    summary_only: bool,
) -> CheckReport {
    check_program_with_config(
        program,
        CheckConfig::for_cli_with_meta(strict_overflow, use_meta_cache, summary_only),
    )
}

pub fn check_program_strict_overflow(program: &Program) -> CheckReport {
    check_program_with_config(
        program,
        CheckConfig {
            strict_overflow: true,
            ..CheckConfig::default()
        },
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

pub fn check_program_with_strict_overflow(
    program: &Program,
    force_serial: bool,
    bypass_fn_cache: bool,
    strict_overflow: bool,
) -> CheckReport {
    check_program_with_config(
        program,
        CheckConfig {
            force_serial,
            bypass_fn_cache,
            strict_overflow,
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
        let plan = crate::pkg_meta_plan::build_pkg_meta_plan(program, cfg.strict_overflow);
        if plan.can_short_circuit_whole_program(cfg.summary_only) {
            if let Some(rep) = plan.try_into_all_hit_report(program) {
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
    ctx.strict_overflow = cfg.strict_overflow;
    ctx.collect_semantic = cfg.collect_semantic;
    ctx.retain_fn_mem_cache = cfg.retain_fn_mem_cache;

    if let Some(ref mut plan) = meta_plan {
        ctx.collect_pkg_meta = true;
        if cfg.summary_only && !plan.skipped_pkg_ids.is_empty() {
            ctx.skipped_pkg_ids = plan.skipped_pkg_ids.clone();
            crate::db::record_fn_cache_hits(plan.stats.skipped_items);
            // Replay verified cached proofs, counts, `pub_inferred_ensures`, and `pub_fn_summaries`
            // from every `.tautmeta`-hit package so downstream missed packages inherit identical facts!
            let mut hit_pub_ens: BTreeMap<(u32, String), Vec<Expr>> = BTreeMap::new();
            for &pid in &plan.topo_order {
                if let Some((meta, reanchored)) = plan.cached_hits.remove(&pid) {
                    ctx.proofs.extend(reanchored);
                    ctx.meta_replayed_bounds_elided += meta.proof_summary.bounds_checks_elided;
                    ctx.meta_replayed_overflow_free += meta.proof_summary.overflow_free_ops;
                    ctx.meta_replayed_nonzero_divs += meta.proof_summary.nonzero_divs_proved;
                    ctx.meta_replayed_infallible_casts += meta.proof_summary.infallible_casts;
                    ctx.farkas_kernel_audited += meta.proof_summary.farkas_kernel_audited;
                    ctx.fn_summaries.extend(meta.pub_fn_summaries);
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
    let l3_proofs_before = ctx.proofs.len();
    let l3_out = layer3::run_layer3_verification(program, &mut ctx.diagnostics, &mut ctx.proofs);
    if ctx.collect_pkg_meta && ctx.proofs.len() > l3_proofs_before {
        for p in &ctx.proofs[l3_proofs_before..] {
            let pid = program
                .file_packages
                .get(p.span.file_id as usize)
                .copied()
                .unwrap_or(0);
            ctx.per_pkg_acc.entry(pid).or_default().proofs.push(p.clone());
        }
    }
    for (ob, rule) in l3_out.kernel_witnesses {
        ctx.record_farkas_audit(ob, rule);
    }
    ctx.verified_layer3_proof_fns = Arc::new(l3_out.verified_proof_fns);

    ctx.check_all_with_options(program, cfg.force_serial, cfg.bypass_fn_cache);
    crate::rss_profile::checkpoint("verify:after_check_all");
    let gen_proofs_before = ctx.proofs.len();
    ctx.check_generic_instantiation_proofs();
    if ctx.collect_pkg_meta && ctx.proofs.len() > gen_proofs_before {
        for p in &ctx.proofs[gen_proofs_before..] {
            let pid = program
                .file_packages
                .get(p.span.file_id as usize)
                .copied()
                .unwrap_or(0);
            ctx.per_pkg_acc.entry(pid).or_default().proofs.push(p.clone());
        }
    }
    crate::rss_profile::checkpoint("verify:after_generic_insts");

    // Merge standalone resolution diagnostics (deduplicating against identical `(code, file_id, line)`
    // or more specific downstream diagnostics at the same site).
    for rd in resolve_rep.diagnostics {
        let already = ctx.diagnostics.iter().any(|existing| {
            existing.span.file_id == rd.span.file_id
                && existing.span.line == rd.span.line
                && (existing.code == rd.code
                    || matches!(existing.code.as_str(), "E0105" | "E0106" | "E0203" | "E0206" | "E0500"))
        });
        if !already {
            ctx.diagnostics.push(rd);
        }
    }

    // Merge precomputed CFG safety diagnostics (`E0433` totality and `E0821` linear consumption)
    // when frontend emitted zero E01/E02 errors.
    if !precomputed_cfg_diags.is_empty()
        && ctx
            .diagnostics
            .iter()
            .all(|d| !d.code.starts_with("E01") && !d.code.starts_with("E02"))
    {
        for cd in precomputed_cfg_diags {
            let already_reported = ctx.diagnostics.iter().any(|existing| {
                existing.code == cd.code
                    && (existing.span.file_id == cd.span.file_id
                        && existing.span.line.abs_diff(cd.span.line) <= 2)
            });
            if !already_reported && matches!(cd.code.as_str(), "E0433" | "E0821") {
                ctx.diagnostics.push(Diagnostic {
                    code: cd.code,
                    message: cd.message,
                    span: cd.span,
                    notes: cd.notes,
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    // D-67 / DEF-86b: Wired `@verify.pin` reachability gate (fail closed on 0-call-site dead spec pins).
    for unwired in crate::pins::find_unwired_verify_pins(program, cfg.strict_wired) {
        ctx.diagnostics.push(Diagnostic {
            code: "E0762".into(),
            message: format!(
                "`@verify.pin` function `{}` (pinned to `{}`) has 0 runtime call sites reachable from entrypoints",
                unwired.fn_name, unwired.proof_ref
            ),
            span: unwired.span,
            notes: vec![format!(
                "call `{}` from a live runtime entrypoint (`main`, `@ffi.export`, `@codegen.used`, or `@gpu.kernel`) or remove dead `@verify.pin` theatre (D-67 / DEF-86b)",
                unwired.fn_name
            )],
            counterexample: BTreeMap::new(),
        });
    }

    let mut f64_shader_items = BTreeSet::new();
    for item in &program.items {
        match item {
            Item::Record(r) if taut_syntax::has_gpu_struct(&r.attrs) => {
                if r.fields.iter().any(|f| ctx.kernel_type_uses_scalar(&f.ty, ScalarKind::F64, &mut BTreeSet::new())) {
                    f64_shader_items.insert(r.name.clone());
                }
                if r.fields.iter().any(|f| ctx.kernel_type_uses_scalar(&f.ty, ScalarKind::BF16, &mut BTreeSet::new())) {
                    ctx.bf16_shader_items.insert(r.name.clone());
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
    let (ghost_diags, mut ghost_plan) = crate::ghost::analyze_ghost_fields(program);
    crate::rss_profile::checkpoint("verify:after_ghost");
    ghost_plan.erased_spec_fns.extend(l3_out.erased_spec_fns);
    if ghost_diags.is_empty() {
        ctx.hir.ghost_plan = Some(ghost_plan);
    } else {
        ctx.diagnostics.extend(ghost_diags);
    }

    // Surface structured diagnostics emitted during module attribute resolution or `@comptime.check` hooks
    // (e.g. `E0216` unknown/unimported attribute, `P2010`/`P2014` from `std/sync/topology.taut`,
    // `E0953` from `std/lock/lock.taut`, or custom diagnostics from user domain libraries!).
    for cd in &program.comptime_diagnostics {
        ctx.diagnostics.push(Diagnostic {
            code: cd.code.clone(),
            message: cd.message.clone(),
            span: cd.span,
            notes: cd.notes.clone(),
            counterexample: BTreeMap::new(),
        });
    }

    // Read Derived DistributedAppManifest emitted by pure-Taut `std/sync/topology.taut`
    let manifest = match solve_distributed_manifest(program) {
        Ok(m) => m,
        Err(errs) => {
            for e in errs {
                ctx.diagnostics.push(e);
            }
            None
        }
    };

    // Run Protocol / Lock-Lattice / Executable StateMachine Model Checks (Fail-Closed!)
    // Ensures `taut check`, `taut build`, `taut test`, and `taut lsp` NEVER silently exit 0
    // on violated protocol invariants, invalid negative controls, or fail-closed `Unknown` outcomes.
    let has_comptime_lock_diag = program.comptime_diagnostics.iter().any(|d| d.code == "E0953");
    let proto_report = crate::modelcheck::check_program_protocols(program);
    crate::rss_profile::checkpoint("verify:after_modelcheck");
    for c in &proto_report.cases {
        let span = c.diagnostic_span.unwrap_or(Span::new(0, 0, 1, 1));
        if c.passed {
            ctx.proofs.push(ProofRecord {
                obligation: format!(
                    "modelcheck({:?}, {} states): {} :: {}",
                    c.verdict, c.states_explored, c.protocol, c.case_name
                ),
                tier: ProofTier::L1Smt,
                span,
            });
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
            ctx.diagnostics.push(Diagnostic {
                code: code.into(),
                message: headline,
                span,
                notes,
                counterexample: BTreeMap::new(),
            });
        }
    }

    // Polish verification diagnostics: sanitize counterexample models to business-level
    // variables (stripping internal SSA/temp symbols & unrelated global constants, formatting
    // flattened fields as `order.qty`) and explicitly classify concrete refutation vs
    // fail-closed undetermined obligations.
    polish_diagnostics_for_program(program, &mut ctx.diagnostics);

    let refine_cast_types: BTreeMap<NodeId, String> = ctx
        .refine_cast_types
        .into_iter()
        .map(|(k, v)| (k, v.display_name()))
        .collect();
    // Retain ONLY `NodeId -> Span` entries for proved/annotated `NodeId`s that CLI `--profile-proofs`
    // and LSP hover/inlay hints actually query (~50x smaller RAM & disk JSON than all AST nodes!).
    let mut needed_node_ids: BTreeSet<NodeId> = BTreeSet::new();
    for pk in &ctx.proved_safe_indices.keys {
        needed_node_ids.insert(pk.node_id);
    }
    for pk in &ctx.proved_no_overflow.keys {
        needed_node_ids.insert(pk.node_id);
    }
    for pk in &ctx.proved_nonzero_divs.keys {
        needed_node_ids.insert(pk.node_id);
    }
    for pk in &ctx.infallible_casts.keys {
        needed_node_ids.insert(pk.node_id);
    }
    for &nid in refine_cast_types.keys() {
        needed_node_ids.insert(nid);
    }
    let node_spans = audit_stream::collect_needed_node_spans(program, &needed_node_ids);
    let hir_for_semantic = if cfg.collect_semantic {
        ctx.hir.clone()
    } else {
        VerifiedHir::default()
    };
    crate::rss_profile::checkpoint("verify:after_node_spans_and_hir_clone");
    let mir = VerifiedMir {
        proved_safe_indices: ctx.proved_safe_indices.clone(),
        proved_no_overflow: ctx.proved_no_overflow.clone(),
        proved_nonzero_divs: ctx.proved_nonzero_divs.clone(),
        infallible_casts: ctx.infallible_casts.clone(),
        refine_cast_types: refine_cast_types.clone(),
        node_spans,
        hir: ctx.hir,
        non_escaping_vars: ctx.non_escaping_vars,
        stack_promotable_vars: ctx.stack_promotable_vars,
        fip_verified_fns: ctx.fip_verified_fns,
        arena_verified_fns: ctx.arena_verified_fns,
        no_cow_fns: ctx.no_cow_fns,
        checkfree_verified_fns: ctx.checkfree_verified_fns,
        gpu_graphs: ctx.gpu_graphs,
        kernel_dispatch_contracts: ctx.kernel_dispatch_contracts,
        bf16_shader_items: Some(ctx.bf16_shader_items),
        f64_shader_items,
        fn_summaries: ctx.fn_summaries,
    };

    // Flush batched SMT VC disk cache once at the end of module verification (eliminates O(N^2) writes).
    crate::smt::flush_vc_disk_cache();

    let l0_fast_proofs = ctx.proofs.iter().filter(|p| p.tier == ProofTier::L0Fast).count();
    let l1_smt_proofs = ctx.proofs.iter().filter(|p| p.tier == ProofTier::L1Smt).count();
    let bounds_checks_elided = ctx.proved_safe_indices.len() + ctx.meta_replayed_bounds_elided;
    let overflow_free_ops = ctx.proved_no_overflow.len() + ctx.meta_replayed_overflow_free;
    let nonzero_divs_proved = ctx.proved_nonzero_divs.len() + ctx.meta_replayed_nonzero_divs;
    let infallible_casts_count = ctx.infallible_casts.len() + ctx.meta_replayed_infallible_casts;
    let contract_proofs = ctx
        .proofs
        .iter()
        .filter(|p| {
            !p.obligation.contains("in bounds")
                && !p.obligation.contains("in-bounds")
                && !p.obligation.contains("division denominator")
        })
        .count();
    let summary = VerificationSummary {
        total_proofs: ctx.proofs.len(),
        l0_fast_proofs,
        l1_smt_proofs,
        zero_annotation_proofs: bounds_checks_elided
            + overflow_free_ops
            + nonzero_divs_proved
            + infallible_casts_count,
        contract_proofs,
        bounds_checks_elided,
        overflow_free_ops,
        nonzero_divs_proved,
        infallible_casts: infallible_casts_count,
        farkas_kernel_audited: ctx.farkas_kernel_audited,
    };

    let per_pkg_acc = std::mem::take(&mut ctx.per_pkg_acc);
    let meta_stats = meta_plan
        .as_ref()
        .map(|p| p.stats.clone())
        .unwrap_or_default();

    let report = CheckReport {
        ok: ctx.diagnostics.is_empty(),
        proofs: ctx.proofs,
        diagnostics: ctx.diagnostics,
        manifest,
        proved_safe_indices: ctx.proved_safe_indices,
        infallible_casts: ctx.infallible_casts,
        refine_cast_types,
        mir,
        semantic: SemanticIndex {
            local_types: ctx.semantic_local_types,
            scopes: ctx.semantic_scopes,
            expr_end_types: ctx.semantic_expr_end_types,
            binding_defs: ctx.semantic_binding_defs,
            hir: hir_for_semantic,
        },
        summary,
        kernel_witnesses: ctx.kernel_witnesses,
        meta_stats,
    };
    if let Some(plan) = meta_plan {
        plan.persist_missed_packages(program, &per_pkg_acc, &report);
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
        let mut ctx = CheckerCtx::new(&expanded);
        // Standalone evolution files often implement `Eq` without importing `std/core/ops.taut`;
        // register the standard prelude `Eq` interface if the file did not define one explicitly.
        if !ctx.interfaces.contains_key("Eq") {
            if let Ok(prelude) = taut_syntax::parse("trait Eq { fn eq(self, other Self) Bool }") {
                if let Some(Item::Interface(iface)) = prelude.items.into_iter().next() {
                    Arc::make_mut(&mut ctx.interfaces).insert("Eq".into(), iface);
                }
            }
        }
        Self { ctx }
    }

    /// Runs the compiler frontend static checker and returns unconditional static
    /// type/name/arity/method/exhaustiveness/interface diagnostics (`E02xx`/`E03xx`/`E05xx`).
    pub fn audit_static_diagnostics(&mut self, program: &Program) -> Vec<Diagnostic> {
        self.ctx.diagnostics.clear();
        self.ctx.check_all(program);
        self.ctx
            .diagnostics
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
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(crate) struct ItemCheckDelta {
    #[serde(default)]
    pub expected_node_count: usize,
    #[serde(default)]
    pub source_file_id: u32,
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
    }
}

struct CheckerCtx {
    type_aliases: Arc<BTreeMap<String, TypeAliasDecl>>,
    records: Arc<BTreeMap<String, RecordDecl>>,
    enums: Arc<BTreeMap<String, EnumDecl>>,
    enum_variants: Arc<BTreeMap<String, VariantInfo>>,
    bitfields: Arc<BTreeMap<String, BitfieldDecl>>,
    unions: Arc<BTreeMap<String, UnionDecl>>,
    extern_fns: Arc<BTreeMap<String, ExternFnDecl>>,
    consts: Arc<BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>>,
    layout: Arc<LayoutEngine>,
    interfaces: Arc<BTreeMap<String, InterfaceDecl>>,
    inherent_methods: Arc<BTreeMap<(String, String), Vec<FnDecl>>>,
    interface_impls: Arc<BTreeSet<(String, String)>>,
    /// `(TargetType, SourceType)` pairs with `impl From[SourceType] for TargetType`.
    from_impls: Arc<BTreeSet<(String, String)>>,
    impl_methods: Arc<BTreeMap<(String, String), Vec<(String, FnDecl)>>>,
    /// Associated type bindings: `(TypeName, assoc_name) -> (impl_type_params, raw_assoc_ty)`
    type_assoc_types: Arc<BTreeMap<(String, String), (Vec<String>, TypeExpr)>>,
    pure_fns: Arc<BTreeMap<String, FnDecl>>,
    pure_fn_overloads: Arc<BTreeMap<String, Vec<FnDecl>>>,
    smt_pure_fns: Arc<BTreeMap<String, FnDecl>>,
    smt_pure_overloads: Arc<BTreeMap<String, Vec<String>>>,
    smt_float_fns: Arc<BTreeMap<String, crate::smt::SmtSort>>,
    smt_fn_param_sorts: Arc<BTreeMap<String, Vec<crate::smt::SmtSort>>>,
    smt_const_ints: Arc<BTreeMap<String, i64>>,
    smt_bitfields: Arc<BTreeMap<String, taut_syntax::layout::BitfieldLayout>>,
    adt_registry: Arc<crate::smt::SmtAdtRegistry>,
    /// Strongly connected components of recursive functions (self-recursive or mutually recursive).
    /// Functions in the same SCC share a component id; non-recursive functions are absent.
    recursive_sccs: Arc<BTreeMap<String, usize>>,
    /// User-defined functions/methods that may diverge (contain an unguarded `while` without `decreases`,
    /// an unbounded `loop`, unguarded recursion, or transitively call a non-total function).
    /// Strictly forbidden in erased `ghost` / `assert { ... }` / `assert ... by { ... }` proof contexts (`E0433`).
    non_total_fns: Arc<BTreeSet<String>>,
    cur_fn_name: Option<String>,
    cur_fn_span: Option<Span>,
    /// Active function's explicit `decreases` clauses: `(original_measure_expr, entry_snapshot_var)`.
    cur_fn_decreases: Vec<(Expr, String)>,
    cur_adt_vars: BTreeMap<String, String>,
    /// Strict structural ADT subterm relation within active `match` arms: `subterm_var -> parent_var`.
    cur_adt_subterms: BTreeMap<String, String>,
    no_heap_fns: Arc<BTreeSet<String>>,
    fip_fns: Arc<BTreeSet<String>>,
    fip_verified_fns: BTreeSet<String>,
    arena_verified_fns: BTreeSet<String>,
    no_cow_fns: BTreeSet<String>,
    checkfree_verified_fns: BTreeSet<String>,
    linear_records: Arc<BTreeSet<String>>,
    /// Per-variant linear payload types for enums carrying linear records/values:
    /// `(enum_name, variant_name)` (and `("*", variant_name)` when unambiguous) -> per-slot linear type name.
    linear_enum_payloads: Arc<BTreeMap<(String, String), Vec<Option<String>>>>,
    /// Enums where EVERY variant carries at least one linear payload (e.g. `TxStep`),
    /// so `_ => ...` wildcard arms cannot safely discard a scrutinee of this type.
    all_variants_linear_enums: Arc<BTreeSet<String>>,
    must_use_types: Arc<BTreeMap<String, Option<String>>>,
    all_fns: Arc<BTreeMap<String, FnDecl>>,
    fn_overloads: Arc<BTreeMap<String, Vec<FnDecl>>>,
    /// `(fn_name, (file_id, start, end)) -> canonical lowered symbol` for authoritative `VerifiedHir.generic_calls`.
    fn_lowered_syms: Arc<BTreeMap<(String, (u32, usize, usize)), String>>,
    /// `(target_head, method_name, (file_id, start, end)) -> canonical lowered symbol` for authoritative `VerifiedHir.method_calls` / `op_calls`.
    method_lowered_syms: Arc<BTreeMap<(String, String, (u32, usize, usize)), String>>,
    /// Private module-local functions inferred pure via call-graph fixed-point analysis.
    inferred_pure_fns: Arc<BTreeSet<String>>,
    /// Functions automatically classified as ghost-only (0-byte erased at runtime).
    inferred_ghost_fns: Arc<BTreeSet<String>>,
    /// Layer-3 `proof fn` names whose De Bruijn LCF proof scripts succeeded (eligible for L3->L1 bridging).
    verified_layer3_proof_fns: Arc<BTreeSet<String>>,
    /// Local variables declared inside the current ghost / scoped `assert { ... }` block.
    cur_ghost_local_vars: BTreeSet<String>,
    /// Active unsealed invariant-bearing record variables (`D-65`): mutated via field writes
    /// or `inout` field calls and awaiting automatic `where` restoration on scope exit, early
    /// `return`, or whole-value escape (`E0421` / `E0502`).
    cur_unsealed_records: BTreeMap<String, (RecordDecl, Span, Vec<(Expr, BTreeMap<String, String>)>)>,
    /// Deferred parent-record `where` checks for OOP sequence/Bytes mutations (`apply_oop_seq_mut`).
    cur_defer_field_inv_check: bool,
    pending_inout_field_inv_checks: Vec<(Expr, String)>,
    /// Inferred precise `modifies` frame summaries: `fn_key -> (param_name -> ParamModifies)`.
    /// Computed conservatively (over-approximated) so unmodified fields of `inout` records
    /// automatically preserve L0 and SMT frame equalities across calls with zero annotations.
    fn_modifies: Arc<BTreeMap<String, BTreeMap<String, ParamModifies>>>,
    async_fns: Arc<BTreeSet<String>>,
    cur_type_params: BTreeSet<String>,
    cur_type_param_bounds: BTreeMap<String, Vec<String>>,
    in_unsafe: bool,
    in_ghost: bool,
    in_wrapping: bool,
    strict_overflow: bool,
    collect_semantic: bool,
    retain_fn_mem_cache: bool,
    cur_revealed_fns: BTreeSet<String>,
    cur_ghost_view_sorts: BTreeMap<String, crate::smt::SmtSort>,
    loop_stack: Vec<(Option<String>, bool)>, // (label, is_value_loop)
    in_critical_section: Option<&'static str>,
    cur_io_caps: Option<BTreeSet<String>>,
    active_phases: Vec<String>,
    ssa_counter: usize,
    cur_float_sorts: BTreeMap<String, crate::smt::SmtSort>,
    cur_bool_vars: BTreeSet<String>,
    cur_uint64_vars: BTreeSet<String>,
    cur_shadowed_consts: BTreeSet<String>,
    cur_used_idents: BTreeSet<String>,
    cur_call_ret_syms: BTreeMap<(usize, usize), String>,
    cur_resolved_calls: BTreeMap<(usize, usize), FnDecl>,
    cur_outer_mutable_vars: BTreeSet<String>,
    cur_closure_mutated_vars: BTreeSet<String>,
    cur_file_id: u32,
    file_packages: Arc<Vec<u32>>,
    file_pkg_roots: Arc<Vec<u32>>,
    source_files: Arc<Vec<String>>,
    lean_bridge_program: Option<Arc<Program>>,
    test_file_ids: Arc<BTreeSet<u32>>,
    file_visibility: Arc<Vec<FileVisibility>>,
    proved_safe_indices: ProofSet,
    proved_no_overflow: ProofSet,
    proved_nonzero_divs: ProofSet,
    farkas_kernel_audited: usize,
    record_kernel_witnesses: bool,
    kernel_witnesses: Vec<(String, taut_prove::proof_kernel::KernelRule)>,
    infallible_casts: ProofSet,
    refine_cast_types: BTreeMap<NodeId, TypeExpr>,
    hir: VerifiedHir,
    cur_proof_inst: Option<String>,
    pending_generic_insts: BTreeMap<String, (String, BTreeMap<String, TypeExpr>)>,
    semantic_local_types: BTreeMap<u64, String>,
    semantic_scopes: Vec<ScopedVarTypes>,
    semantic_expr_end_types: BTreeMap<u64, String>,
    semantic_binding_defs: Vec<ScopedBindingDef>,
    non_escaping_vars: BTreeMap<String, BTreeSet<String>>,
    stack_promotable_vars: BTreeMap<String, BTreeSet<String>>,
    gpu_graphs: Vec<taut_syntax::GpuGraphPlan>,
    kernel_dispatch_contracts: BTreeMap<String, Result<taut_syntax::GpuDispatchContract, String>>,
    bf16_shader_items: BTreeSet<String>,
    fn_summaries: BTreeMap<String, MirFnSummary>,
    proofs: Vec<ProofRecord>,
    diagnostics: Vec<Diagnostic>,
    is_worker: bool,
    cur_inferred_ensures: Vec<Expr>,
    collect_pkg_meta: bool,
    skipped_pkg_ids: BTreeSet<u32>,
    per_pkg_acc: BTreeMap<u32, crate::pkg_meta_plan::PkgProofAcc>,
    meta_replayed_bounds_elided: usize,
    meta_replayed_overflow_free: usize,
    meta_replayed_nonzero_divs: usize,
    meta_replayed_infallible_casts: usize,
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

impl CheckerCtx {
    pub(super) fn type_depends_on_active_tparam(&self, ty: &TypeExpr) -> bool {
        if self.cur_type_params.is_empty() {
            return false;
        }
        match ty {
            TypeExpr::Named { name, args, .. } => {
                self.cur_type_params.contains(name)
                    || name
                        .split_once('.')
                        .is_some_and(|(head, _)| self.cur_type_params.contains(head))
                    || args.iter().any(|a| self.type_depends_on_active_tparam(a))
            }
            TypeExpr::Dyn { args, .. } => args.iter().any(|a| self.type_depends_on_active_tparam(a)),
            TypeExpr::Tuple(es, _) => es.iter().any(|e| self.type_depends_on_active_tparam(e)),
            TypeExpr::Fn { params, ret, .. } => {
                params.iter().any(|p| self.type_depends_on_active_tparam(p))
                    || ret
                        .as_deref()
                        .is_some_and(|r| self.type_depends_on_active_tparam(r))
            }
            TypeExpr::Array { elem, .. } => self.type_depends_on_active_tparam(elem),
        }
    }

    pub(super) fn record_proved_safe_index(&mut self, id: NodeId) {
        match &self.cur_proof_inst {
            Some(inst) => {
                self.proved_safe_indices.insert_inst(id, inst.clone());
            }
            None => {
                self.proved_safe_indices.insert_poly(id);
            }
        }
    }

    pub(super) fn record_proved_no_overflow(&mut self, id: NodeId, ty_depends_on_tparam: bool) {
        if ty_depends_on_tparam && self.cur_proof_inst.is_none() {
            return;
        }
        match &self.cur_proof_inst {
            Some(inst) => {
                self.proved_no_overflow.insert_inst(id, inst.clone());
            }
            None => {
                self.proved_no_overflow.insert_poly(id);
            }
        }
    }

    pub(super) fn record_proved_nonzero_div(&mut self, id: NodeId, ty_depends_on_tparam: bool) {
        if ty_depends_on_tparam && self.cur_proof_inst.is_none() {
            return;
        }
        match &self.cur_proof_inst {
            Some(inst) => {
                self.proved_nonzero_divs.insert_inst(id, inst.clone());
            }
            None => {
                self.proved_nonzero_divs.insert_poly(id);
            }
        }
    }

    pub(super) fn record_infallible_cast(&mut self, id: NodeId, ty_depends_on_tparam: bool) {
        if ty_depends_on_tparam && self.cur_proof_inst.is_none() {
            return;
        }
        match &self.cur_proof_inst {
            Some(inst) => {
                self.infallible_casts.insert_inst(id, inst.clone());
            }
            None => {
                self.infallible_casts.insert_poly(id);
            }
        }
    }

    pub(super) fn record_generic_instantiation(
        &mut self,
        fdecl: &FnDecl,
        subst: &BTreeMap<String, TypeExpr>,
    ) {
        if self.cur_proof_inst.is_some() || fdecl.type_params.is_empty() || subst.is_empty() {
            return;
        }
        // Only record completely concrete instantiations (no unresolved type params remaining).
        if !fdecl.type_params.iter().all(|tp| {
            subst
                .get(tp)
                .is_some_and(|t| !self.type_depends_on_active_tparam(t) && t.display_name() != "Any")
        }) {
            return;
        }
        let mono_name = taut_syntax::mangle_mono_fn_name(&fdecl.name, &fdecl.type_params, subst);
        self.pending_generic_insts
            .entry(mono_name)
            .or_insert_with(|| (fdecl.name.clone(), subst.clone()));
    }

    /// Re-verifies concrete generic function instantiations to attribute type-dependent safety
    /// proofs (e.g. `as? T`, `refine_cast[T]`, bit-width overflow `x + 1`) strictly to each
    /// concrete instantiation (`ProofKey::for_inst(node_id, mono_name)`) without leaking across
    /// instantiations that share the same generic template AST.
    fn check_generic_instantiation_proofs(&mut self) {
        let insts = std::mem::take(&mut self.pending_generic_insts);
        if insts.is_empty() {
            return;
        }
        for (mono_name, (tmpl_name, subst)) in insts {
            let Some(tmpl) = self.all_fns.get(&tmpl_name).cloned() else {
                continue;
            };
            let mut spec = tmpl.clone();
            spec.type_params.clear();
            spec.type_param_bounds.clear();
            spec.type_param_where.clear();
            for p in &mut spec.params {
                p.ty = subst_type_expr(&p.ty, &subst);
                if let Some(pred) = &mut p.predicate {
                    *pred = subst_expr_self(pred, &subst);
                }
            }
            if let Some(rt) = &mut spec.ret_ty {
                *rt = subst_type_expr(rt, &subst);
            }
            spec.requires = spec.requires.iter().map(|e| subst_expr_self(e, &subst)).collect();
            spec.ensures = spec.ensures.iter().map(|e| subst_expr_self(e, &subst)).collect();
            spec.body = subst_block_self(&spec.body, &subst);

            let mut worker = self.fork_worker();
            worker.cur_proof_inst = Some(mono_name);
            worker.check_fn(&spec);
            // Merge ONLY instantiation-scoped proofs (avoid duplicating diagnostics/metrics).
            self.proved_safe_indices.extend_from(worker.proved_safe_indices);
            self.proved_no_overflow.extend_from(worker.proved_no_overflow);
            self.proved_nonzero_divs.extend_from(worker.proved_nonzero_divs);
            self.infallible_casts.extend_from(worker.infallible_casts);
        }
    }

    /// Authoritative HIR resolution for `ExprKind::Index { target, index }`.
    pub(super) fn resolve_index_hir_op(
        &self,
        expr: &Expr,
        index: &Expr,
        raw_tty: &TypeExpr,
        tty: &TypeExpr,
    ) -> ResolvedIndexOp {
        if matches!(&index.kind, ExprKind::Range { .. }) {
            match tty {
                TypeExpr::Named { name, .. } if name == "Text" => {
                    return ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: named_ty("Range"),
                        output_ty: named_ty("Text"),
                        kind: IndexTargetKind::TextSlice,
                    };
                }
                TypeExpr::Named { name, .. } if name == "Bytes" => {
                    return ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: named_ty("Range"),
                        output_ty: named_ty("Bytes"),
                        kind: IndexTargetKind::BytesRangeSlice,
                    };
                }
                TypeExpr::Named { name, args, .. } if name == "List" => {
                    let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                    return ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: named_ty("Range"),
                        output_ty: tty.clone(),
                        kind: IndexTargetKind::ListRangeSlice { elem_ty },
                    };
                }
                _ => {}
            }
        }
        match tty {
            TypeExpr::Array { elem, len, .. } => ResolvedIndexOp {
                node_id: expr.id,
                span: expr.span,
                receiver_ty: raw_tty.clone(),
                key_ty: named_ty("Int"),
                output_ty: (**elem).clone(),
                kind: IndexTargetKind::Array {
                    elem_ty: (**elem).clone(),
                    len: *len,
                },
            },
            TypeExpr::Named { name, args, .. } if name == "List" => {
                let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                ResolvedIndexOp {
                    node_id: expr.id,
                    span: expr.span,
                    receiver_ty: raw_tty.clone(),
                    key_ty: named_ty("Int"),
                    output_ty: elem_ty.clone(),
                    kind: IndexTargetKind::List { elem_ty },
                }
            }
            TypeExpr::Named { name, .. } if name == "Bytes" => ResolvedIndexOp {
                node_id: expr.id,
                span: expr.span,
                receiver_ty: raw_tty.clone(),
                key_ty: named_ty("Int"),
                output_ty: named_ty("UInt8"),
                kind: IndexTargetKind::Bytes,
            },
            TypeExpr::Named { name, .. } if name == "BytesSlice" => ResolvedIndexOp {
                node_id: expr.id,
                span: expr.span,
                receiver_ty: raw_tty.clone(),
                key_ty: named_ty("Int"),
                output_ty: named_ty("UInt8"),
                kind: IndexTargetKind::BytesSlice,
            },
            TypeExpr::Named { name, args, .. } if name == "Span" || name == "MutSpan" => {
                let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("UInt8"));
                ResolvedIndexOp {
                    node_id: expr.id,
                    span: expr.span,
                    receiver_ty: raw_tty.clone(),
                    key_ty: named_ty("Int"),
                    output_ty: elem_ty.clone(),
                    kind: IndexTargetKind::Span {
                        elem_ty,
                        proved_safe: false,
                    },
                }
            }
            _ => {
                let is_tparam = self.type_depends_on_active_tparam(raw_tty);
                let (impl_owner, type_args) = match raw_tty {
                    TypeExpr::Named { name, args, .. } => {
                        let owner = if is_tparam && self.cur_type_params.contains(name) {
                            None
                        } else {
                            Some(name.clone())
                        };
                        (owner, args.clone())
                    }
                    _ => match tty {
                        TypeExpr::Named { name, args, .. } => (Some(name.clone()), args.clone()),
                        _ => (None, Vec::new()),
                    },
                };
                if let Some(m) = self.resolve_op_method(raw_tty, "index") {
                    let key_ty = m
                        .params
                        .get(1)
                        .map(|p| p.ty.clone())
                        .unwrap_or_else(|| named_ty("Any"));
                    let output_ty = m.ret_ty.clone().unwrap_or_else(|| named_ty("Any"));
                    ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: key_ty.clone(),
                        output_ty: output_ty.clone(),
                        kind: IndexTargetKind::UserImpl {
                            receiver_ty: raw_tty.clone(),
                            impl_owner,
                            method_name: "index".into(),
                            type_args,
                            key_ty,
                            output_ty,
                            method_def_span: if m.span.line > 0 { Some(m.span) } else { None },
                        },
                    }
                } else {
                    ResolvedIndexOp {
                        node_id: expr.id,
                        span: expr.span,
                        receiver_ty: raw_tty.clone(),
                        key_ty: named_ty("Int"),
                        output_ty: named_ty("Any"),
                        kind: IndexTargetKind::List {
                            elem_ty: named_ty("Any"),
                        },
                    }
                }
            }
        }
    }

    /// Authoritative HIR resolution for `Stmt::Assign` targeting `ExprKind::Index`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_index_assign_hir_op(
        &self,
        stmt_id: NodeId,
        target: &Expr,
        list_expr: &Expr,
        op: AssignOp,
        span: Span,
        raw_list_ty: &TypeExpr,
        list_ty: &TypeExpr,
    ) -> Option<ResolvedIndexAssignOp> {
        let writeback = match &list_expr.kind {
            ExprKind::Ident(_) => IndexWritebackStrategy::DirectPlace,
            ExprKind::Field { target: gp, .. } if matches!(&gp.kind, ExprKind::Ident(_)) => {
                if matches!(list_ty, TypeExpr::Array { .. })
                    || matches!(list_ty, TypeExpr::Named { name, .. } if name == "List")
                {
                    IndexWritebackStrategy::DirectPlace
                } else {
                    IndexWritebackStrategy::ReadModifyWriteBack
                }
            }
            _ => IndexWritebackStrategy::ReadModifyWriteBack,
        };
        match list_ty {
            TypeExpr::Array { elem, len, .. } => Some(ResolvedIndexAssignOp {
                stmt_id,
                target_node_id: target.id,
                span,
                op,
                receiver_ty: raw_list_ty.clone(),
                key_ty: named_ty("Int"),
                value_ty: (**elem).clone(),
                kind: IndexAssignKind::Array {
                    elem_ty: (**elem).clone(),
                    len: *len,
                },
                writeback,
            }),
            TypeExpr::Named { name, args, .. } if name == "List" => {
                let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                Some(ResolvedIndexAssignOp {
                    stmt_id,
                    target_node_id: target.id,
                    span,
                    op,
                    receiver_ty: raw_list_ty.clone(),
                    key_ty: named_ty("Int"),
                    value_ty: elem_ty.clone(),
                    kind: IndexAssignKind::List { elem_ty },
                    writeback,
                })
            }
            TypeExpr::Named { name, .. } if name == "Bytes" => Some(ResolvedIndexAssignOp {
                stmt_id,
                target_node_id: target.id,
                span,
                op,
                receiver_ty: raw_list_ty.clone(),
                key_ty: named_ty("Int"),
                value_ty: named_ty("UInt8"),
                kind: IndexAssignKind::Bytes,
                writeback,
            }),
            _ => {
                let m = self.resolve_op_method(raw_list_ty, "index_set")?;
                let key_ty = m
                    .params
                    .get(1)
                    .map(|p| p.ty.clone())
                    .unwrap_or_else(|| named_ty("Any"));
                let value_ty = m
                    .params
                    .get(2)
                    .map(|p| p.ty.clone())
                    .unwrap_or_else(|| named_ty("Any"));
                let is_tparam = self.type_depends_on_active_tparam(raw_list_ty);
                let (impl_owner, type_args) = match raw_list_ty {
                    TypeExpr::Named { name, args, .. } => {
                        let owner = if is_tparam && self.cur_type_params.contains(name) {
                            None
                        } else {
                            Some(name.clone())
                        };
                        (owner, args.clone())
                    }
                    _ => match list_ty {
                        TypeExpr::Named { name, args, .. } => (Some(name.clone()), args.clone()),
                        _ => (None, Vec::new()),
                    },
                };
                let get_method_name = self.resolve_op_method(raw_list_ty, "index").map(|_| "index".to_string());
                Some(ResolvedIndexAssignOp {
                    stmt_id,
                    target_node_id: target.id,
                    span,
                    op,
                    receiver_ty: raw_list_ty.clone(),
                    key_ty: key_ty.clone(),
                    value_ty: value_ty.clone(),
                    kind: IndexAssignKind::UserImpl {
                        receiver_ty: raw_list_ty.clone(),
                        impl_owner,
                        set_method_name: "index_set".into(),
                        get_method_name,
                        type_args,
                        key_ty,
                        value_ty,
                        set_method_def_span: if m.span.line > 0 { Some(m.span) } else { None },
                    },
                    writeback,
                })
            }
        }
    }

    pub(super) fn push_semantic_scope(&mut self, span: Span, vars: BTreeMap<String, String>) {
        if !self.collect_semantic {
            return;
        }
        if span.end > span.start && !vars.is_empty() {
            self.semantic_scopes.push(ScopedVarTypes {
                file_id: span.file_id,
                start: span.start,
                end: span.end,
                vars,
            });
        }
    }

    pub(super) fn push_semantic_binding_def(&mut self, scope_span: Span, name: String, def_span: Span) {
        if !self.collect_semantic {
            return;
        }
        if scope_span.end > scope_span.start && def_span.line > 0 {
            self.semantic_binding_defs.push(ScopedBindingDef {
                file_id: scope_span.file_id,
                scope_start: scope_span.start,
                scope_end: scope_span.end,
                name,
                def_span,
            });
        }
    }

    pub(super) fn record_semantic_expr_end_type(&mut self, span: Span, ty: &TypeExpr) {
        if !self.collect_semantic {
            return;
        }
        if span.end > 0 {
            if let Some(disp) = semantic_display_type(ty) {
                self.semantic_expr_end_types
                    .insert(SemanticIndex::span_key(span.file_id, span.end), disp);
            }
        }
    }

    fn same_package(&self, file_a: u32, file_b: u32) -> bool {
        if file_a == 0 || file_b == 0 || file_a == file_b {
            return true;
        }
        let pa = self.file_packages.get(file_a as usize).copied().unwrap_or(0);
        let pb = self.file_packages.get(file_b as usize).copied().unwrap_or(0);
        pa != 0 && pa == pb
    }

    fn same_pkg_root(&self, file_a: u32, file_b: u32) -> bool {
        if file_a == 0 || file_b == 0 || file_a == file_b {
            return true;
        }
        let ra = self.file_pkg_roots.get(file_a as usize).copied().unwrap_or(0);
        let rb = self.file_pkg_roots.get(file_b as usize).copied().unwrap_or(0);
        ra != 0 && ra == rb
    }

    /// `D-63`: Enforce default package-private visibility on `pub record` fields.
    /// Same-package access (and single-file programs) may access all fields; cross-package
    /// read/write/construction/destructuring of any non-`pub` field fails closed with `E0235`.
    pub(super) fn check_record_field_visible(
        &mut self,
        rec: &RecordDecl,
        fdecl: &taut_syntax::FieldDecl,
        span: Span,
    ) {
        if !fdecl.is_pub && !self.same_package(self.cur_file_id, rec.span.file_id) {
            self.diagnostics.push(Diagnostic {
                code: "E0235".into(),
                message: format!(
                    "field `{}` of record `{}` is package-private; construct via a public method or mark the field `pub`",
                    fdecl.name, rec.name
                ),
                span,
                notes: vec![format!(
                    "mark `pub {} {}` on `record {}` to allow direct cross-package access (D-63)",
                    fdecl.name,
                    fdecl.ty.display_name(),
                    rec.name
                )],
                counterexample: BTreeMap::new(),
            });
        }
    }

    /// Recursively enforces `D-63` field visibility inside top-level `const` initializers.
    pub(super) fn check_const_field_visibility(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::RecordLit { name, fields, .. } => {
                if let Some(rec) = self.records.get(name).cloned() {
                    let provided: BTreeSet<&str> = fields.iter().map(|(n, _)| n.as_str()).collect();
                    for (fname, fval) in fields {
                        if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *fname) {
                            self.check_record_field_visible(&rec, fdecl, fval.span);
                        }
                        self.check_const_field_visibility(fval);
                    }
                    for fdecl in &rec.fields {
                        if !provided.contains(fdecl.name.as_str()) && fdecl.default.is_some() {
                            self.check_record_field_visible(&rec, fdecl, expr.span);
                        }
                    }
                } else {
                    for (_, fval) in fields {
                        self.check_const_field_visibility(fval);
                    }
                }
            }
            ExprKind::Field { target, field } => {
                self.check_const_field_visibility(target);
                let vt = BTreeMap::new();
                let tty = self.resolve_base_type(&self.infer_expr_type(target, &vt));
                if let TypeExpr::Named { name: rname, .. } = tty {
                    if let Some(rec) = self.records.get(&rname).cloned() {
                        if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *field) {
                            self.check_record_field_visible(&rec, fdecl, expr.span);
                        }
                    }
                }
            }
            ExprKind::Call { callee, args } => {
                self.check_const_field_visibility(callee);
                for a in args {
                    self.check_const_field_visibility(&a.value);
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.check_const_field_visibility(left);
                self.check_const_field_visibility(right);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Try(inner) => {
                self.check_const_field_visibility(inner);
            }
            ExprKind::List(elems) | ExprKind::Tuple(elems) => {
                for e in elems {
                    self.check_const_field_visibility(e);
                }
            }
            ExprKind::If { cond, then_block, else_branch } => {
                self.check_const_field_visibility(cond);
                if let Some(t) = &then_block.tail {
                    self.check_const_field_visibility(t);
                }
                if let Some(e) = else_branch {
                    self.check_const_field_visibility(e);
                }
            }
            _ => {}
        }
    }

    fn lookup_type_def_file_id(&self, name: &str) -> Option<u32> {
        if let Some(r) = self.records.get(name) {
            return Some(r.span.file_id);
        }
        if let Some(e) = self.enums.get(name) {
            return Some(e.span.file_id);
        }
        if let Some(u) = self.unions.get(name) {
            return Some(u.span.file_id);
        }
        if let Some(b) = self.bitfields.get(name) {
            return Some(b.span.file_id);
        }
        if let Some(t) = self.type_aliases.get(name) {
            return Some(t.span.file_id);
        }
        if let Some(i) = self.interfaces.get(name) {
            return Some(i.span.file_id);
        }
        None
    }

    fn is_symbol_visible_quiet(&self, sym_name: &str, def_file_id: u32, use_span: Span) -> bool {
        if self.file_visibility.is_empty() {
            return true;
        }
        let use_file_id = if use_span.file_id != 0 {
            use_span.file_id
        } else {
            self.cur_file_id
        };
        if use_file_id == 0 || def_file_id == 0 {
            return true;
        }
        let Some(vis) = self.file_visibility.get(use_file_id as usize) else {
            return true;
        };
        let def_pkg = self
            .file_packages
            .get(def_file_id as usize)
            .copied()
            .unwrap_or(0);
        if def_pkg == 0 {
            return true;
        }
        // Explicit qualified namespace access (e.g. `types.Positive`, `math.min`):
        // strictly scoped to the qualified namespace's defining package(s)!
        if let Some(qpkgs) = vis.qualified_spans.get(&(use_span.start, use_span.end)) {
            return qpkgs.contains(&def_pkg);
        }
        if self.same_package(use_file_id, def_file_id) {
            return true;
        }
        if vis.glob_pkgs.contains(&def_pkg) {
            return true;
        }
        if vis
            .direct_items
            .get(sym_name)
            .is_some_and(|pkgs| pkgs.contains(&def_pkg))
        {
            return true;
        }
        false
    }

    fn check_symbol_visible(&mut self, sym_name: &str, def_file_id: u32, use_span: Span) -> bool {
        if self.is_symbol_visible_quiet(sym_name, def_file_id, use_span) {
            return true;
        }
        let use_file_id = if use_span.file_id != 0 {
            use_span.file_id
        } else {
            self.cur_file_id
        };
        let def_pkg = self
            .file_packages
            .get(def_file_id as usize)
            .copied()
            .unwrap_or(0);
        let ns_hint = self
            .file_visibility
            .get(use_file_id as usize)
            .and_then(|vis| {
                vis.imported_namespaces
                    .iter()
                    .find(|(_, (pkgs, _))| pkgs.contains(&def_pkg))
                    .map(|(ns, (_, imp_path))| (ns.clone(), imp_path.clone()))
            });
        let (msg, note) = if let Some((ns, imp_path)) = ns_hint {
            (
                format!(
                    "symbol `{}` from `{}` must be qualified as `{}.{}`",
                    sym_name, imp_path, ns, sym_name
                ),
                format!(
                    "use `{}.{}`, or explicitly import it with `import {}.{{{}}}` or `import {}.*`",
                    ns, sym_name, imp_path, sym_name, imp_path
                ),
            )
        } else {
            (
                format!("symbol `{}` is not imported into this file's scope", sym_name),
                format!(
                    "import its module (e.g. `import <pkg>`) and qualify it, or use `import <pkg>.{{{}}}` / `import <pkg>.*`",
                    sym_name
                ),
            )
        };
        self.diagnostics.push(Diagnostic {
            code: "E0108".into(),
            message: msg,
            span: use_span,
            notes: vec![note],
            counterexample: BTreeMap::new(),
        });
        false
    }

    fn validate_attr_list(
        &mut self,
        attrs: &[Attr],
        attr_decls: &BTreeMap<String, AttrDecl>,
        already_reported_spans: &BTreeSet<(u32, usize, usize)>,
    ) {
        let empty_vars = BTreeMap::new();
        for attr in attrs {
            if attr.source_name.is_some() {
                if let Some(decl) = attr_decls.get(&attr.name) {
                    let is_variadic = decl.params.iter().any(|p| p.is_variadic);
                    if is_variadic {
                        continue;
                    }
                    if attr.args.len() != decl.params.len() {
                        self.diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "attribute `@{}` expects {} argument(s), found {}",
                                attr.display_name(),
                                decl.params.len(),
                                attr.args.len()
                            ),
                            span: attr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    } else {
                        for (p, a) in decl.params.iter().zip(attr.args.iter()) {
                            let aty =
                                self.infer_expr_type_expected(&a.value, Some(&p.ty), &empty_vars);
                            if !self.types_compatible(&p.ty, &aty) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "attribute `@{}` parameter `{}` expects `{}`, found `{}`",
                                        attr.display_name(),
                                        p.name,
                                        p.ty.display_name(),
                                        aty.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                }
            } else if attr.name != "proof.fn" && !taut_syntax::is_builtin_attr_name(&attr.name) {
                let span_key = (attr.span.file_id, attr.span.start, attr.span.end);
                if already_reported_spans.contains(&span_key) {
                    continue;
                }
                let hint = if attr.name.starts_with("proof.") {
                    "add `import std.proof` to bring `@proof.*` Layer-3 formal attributes into scope".to_string()
                } else if attr.name.starts_with("gpu.") {
                    "add `import taut_nn.gpu` (or `import taut_gpu.attr as gpu`) to bring `@gpu.*` into scope".to_string()
                } else if attr.name.starts_with("mem.") {
                    "add `import std.mem` to bring `@mem.no_heap` / `@mem.arena` / `@mem.fip` / `@mem.no_cow` into scope".to_string()
                } else if attr.name.starts_with("ffi.") {
                    "add `import std.ffi` to bring `@ffi.*` into scope".to_string()
                } else if attr.name.starts_with("verify.") {
                    "add `import std.verify` to bring `@verify.*` into scope".to_string()
                } else if attr.name.starts_with("evolve.") {
                    "add `import taut_evolve.evolve` to bring `@evolve.*` into scope".to_string()
                } else if attr.name.starts_with("lock.") {
                    "add `import std.lock` to bring `@lock.lattice` / `@lock.acquires` into scope".to_string()
                } else if attr.name.starts_with("sync.") {
                    "add `import std.sync as sync` (or `import std.sync`) to bring `@sync.*` into scope".to_string()
                } else if attr.name.starts_with("web.") {
                    "add `import taut_web as web` to bring `@web.*` route attributes into scope".to_string()
                } else if attr.name.starts_with("db.") {
                    "add `import taut_db.ddl as db` to bring `@db.*` schema attributes into scope".to_string()
                } else {
                    "declare the attribute with `pub attr ...` or `import` the module that exports it".to_string()
                };
                self.diagnostics.push(Diagnostic {
                    code: "E0216".into(),
                    message: format!("unknown or unimported attribute `@{}`", attr.display_name()),
                    span: attr.span,
                    notes: vec![hint],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

}
