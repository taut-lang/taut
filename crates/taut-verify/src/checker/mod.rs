mod builtin_methods;
mod contracts;
mod contracts_kernel;
mod decls;
mod diag_polish;
mod exprs;
mod exprs_calls;
mod exprs_dispatch;
mod exprs_patterns;
mod fn_check;
mod fn_check_assign;
mod fn_check_induction;
mod fn_check_loops;
mod fn_check_stmts;
mod helpers;
mod helpers_loops;
mod layer3;
mod modifies;
mod overload;
mod purity_ghost;
mod smt_bridge;
mod types;

use smt_bridge::{
    block_has_unguarded_loop, compute_non_total_fns, compute_recursive_fn_sccs,
};

use fn_check_loops::*;

pub use diag_polish::emit_repro_test_from_diagnostics;
use diag_polish::polish_diagnostics_for_program;
pub(crate) use modifies::{ParamModifies, compute_program_fn_modifies};

use helpers::*;
use helpers_loops::*;

use crate::l0::{AbsInt, Interval, L0Env, L0Result};
use crate::mir::{
    MirFnSummary, VerifiedMir, access_paths_overlap, analyze_function_escapes,
    compute_stack_promotable_vars, extract_access_path, is_linear_ty_name, prove_binop_no_overflow,
    type_expr_to_linear_name, unwrap_try_linear_ty, verify_arena_function,
    verify_checkfree_function, verify_fip_function, verify_linear_tokens,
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

pub fn check_program(program: &Program) -> CheckReport {
    check_program_with_options(program, false, false)
}

pub fn check_program_strict_overflow(program: &Program) -> CheckReport {
    check_program_with_strict_overflow(program, false, false, true)
}

pub fn check_program_with_options(
    program: &Program,
    force_serial: bool,
    bypass_fn_cache: bool,
) -> CheckReport {
    check_program_with_strict_overflow(program, force_serial, bypass_fn_cache, false)
}

pub fn check_program_with_strict_overflow(
    program: &Program,
    force_serial: bool,
    bypass_fn_cache: bool,
    strict_overflow: bool,
) -> CheckReport {
    let mut ctx = CheckerCtx::new(program);
    ctx.strict_overflow = strict_overflow;
    // Run Layer-3 Complete Formal Verification (Iris separation logic + De Bruijn LCF tactics)
    // FIRST so only kernel-verified `proof fn` theorems are eligible for Layer-3 -> Layer-1
    // bridging (strictly Fail-Closed against broken/unverified proofs!).
    let l3_out = layer3::run_layer3_verification(program, &mut ctx.diagnostics, &mut ctx.proofs);
    for (ob, rule) in l3_out.kernel_witnesses {
        ctx.record_farkas_audit(ob, rule);
    }
    ctx.verified_layer3_proof_fns = Arc::new(l3_out.verified_proof_fns);

    ctx.check_all_with_options(program, force_serial, bypass_fn_cache);
    ctx.check_generic_instantiation_proofs();

    // Unified Typed SSA MIR CFG Safety Chokepoint (`D-06`):
    // Runs path-sensitive CFG totality (`E0433`), linear consumption (`E0821`), and unsealed
    // `record ... where` escape (`E0412`) audits over lowered MIR CFGs and merges any findings
    // not already reported by the frontend pass (deduplicated by `(code, line)`).
    if ctx.diagnostics.iter().all(|d| !d.code.starts_with("E01") && !d.code.starts_with("E02")) {
        let cfg_spec = taut_mir::CfgAuditSpec::from_program(program);
        let has_cfg_targets = !cfg_spec.total_fns.is_empty()
            || !cfg_spec.linear_records.is_empty()
            || !cfg_spec.linear_enums.is_empty()
            || (!cfg_spec.invariant_records.is_empty() && !cfg_spec.mutate_windows.is_empty());
        if has_cfg_targets {
            let mir_audit_prog = taut_mir::lower_program_to_mir_for_audit(program);
            let cfg_diags = taut_mir::audit_program_cfg(&mir_audit_prog, &cfg_spec);
            for cd in cfg_diags {
                // Merge pure CFG safety diagnostics (`E0433` totality and `E0821` linear resource
                // consumption) when not already emitted at the same site. Note: `E0412` unsealed-
                // escape sites are semantic (allowed if the `where` invariant was already restored
                // before the escape point, which L0/L1 checks directly on every escape sink).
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
    }

    // Compile-time ghost field non-interference check (`E0703`):
    // ensures `ghost` record fields cannot influence production branches, loops, non-ghost writes,
    // return values, or side effects before Cranelift/LLVM runtime layout erasure, and attaches
    // the verified erasure plan to `VerifiedHir` so `taut-lower` stays decoupled from `taut-verify`.
    let (ghost_diags, mut ghost_plan) = crate::ghost::analyze_ghost_fields(program);
    ghost_plan.erased_spec_fns.extend(l3_out.erased_spec_fns);
    if ghost_diags.is_empty() {
        ctx.hir.ghost_plan = Some(ghost_plan);
    } else {
        ctx.diagnostics.extend(ghost_diags);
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
    let node_spans = taut_syntax::collect_program_node_spans(program);
    let hir_for_semantic = ctx.hir.clone();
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
    let bounds_checks_elided = ctx.proved_safe_indices.len();
    let overflow_free_ops = ctx.proved_no_overflow.len();
    let nonzero_divs_proved = ctx.proved_nonzero_divs.len();
    let infallible_casts_count = ctx.infallible_casts.len();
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

    CheckReport {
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
    }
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
            if let Ok(prelude) = taut_syntax::parse("interface Eq { fn eq(self, other Self) Bool }") {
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
    pub fip_verified_fns: BTreeSet<String>,
    pub arena_verified_fns: BTreeSet<String>,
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
    pub proofs: Vec<ProofRecord>,
    pub diagnostics: Vec<Diagnostic>,
}

impl ItemCheckDelta {
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    pub(crate) fn extend_from(&mut self, d: ItemCheckDelta) {
        self.fip_verified_fns.extend(d.fip_verified_fns);
        self.arena_verified_fns.extend(d.arena_verified_fns);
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
    interface_impls: Arc<BTreeMap<(String, String), ImplDecl>>,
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
    /// Private module-local functions inferred pure via call-graph fixed-point analysis.
    inferred_pure_fns: Arc<BTreeSet<String>>,
    /// Functions automatically classified as ghost-only (0-byte erased at runtime).
    inferred_ghost_fns: Arc<BTreeSet<String>>,
    /// Layer-3 `proof fn` names whose De Bruijn LCF proof scripts succeeded (eligible for L3->L1 bridging).
    verified_layer3_proof_fns: Arc<BTreeSet<String>>,
    /// Local variables declared inside the current ghost / scoped `assert { ... }` block.
    cur_ghost_local_vars: BTreeSet<String>,
    /// Active auto-`mutate` target (`inout self` on an invariant-bearing record inside `impl T`).
    cur_auto_mutate_self: Option<(RecordDecl, Vec<(Expr, BTreeMap<String, String>)>)>,
    /// Inferred precise `modifies` frame summaries: `fn_key -> (param_name -> ParamModifies)`.
    /// Computed conservatively (over-approximated) so unmodified fields of `inout` records
    /// automatically preserve L0 and SMT frame equalities across calls with zero annotations.
    fn_modifies: Arc<BTreeMap<String, BTreeMap<String, ParamModifies>>>,
    async_fns: Arc<BTreeSet<String>>,
    cur_type_params: BTreeSet<String>,
    cur_type_param_bounds: BTreeMap<String, Vec<String>>,
    in_unsafe: bool,
    in_ghost: bool,
    strict_overflow: bool,
    cur_revealed_fns: BTreeSet<String>,
    cur_ghost_view_sorts: BTreeMap<String, crate::smt::SmtSort>,
    loop_stack: Vec<(Option<String>, bool)>, // (label, is_value_loop)
    in_critical_section: Option<&'static str>,
    cur_io_caps: Option<BTreeSet<String>>,
    active_phases: Vec<String>,
    ssa_counter: usize,
    cur_float_sorts: BTreeMap<String, crate::smt::SmtSort>,
    cur_bool_vars: BTreeSet<String>,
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
}

fn is_lock_acquire_expr(expr: &Expr) -> bool {
    if let ExprKind::Call { callee, .. } = &expr.kind {
        match &callee.kind {
            ExprKind::Ident(n) => n == "mutex_lock",
            ExprKind::Field { field, .. } => field == "lock",
            _ => false,
        }
    } else {
        false
    }
}

fn is_lock_release_expr(expr: &Expr) -> bool {
    if let ExprKind::Call { callee, .. } = &expr.kind {
        match &callee.kind {
            ExprKind::Ident(n) => n == "mutex_unlock",
            ExprKind::Field { field, .. } => field == "unlock",
            _ => false,
        }
    } else {
        false
    }
}

fn type_head_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, .. } => name.clone(),
        TypeExpr::Dyn { interface, .. } => format!("dyn {}", interface),
        TypeExpr::Tuple(_, _) => "Tuple".into(),
        TypeExpr::Fn { .. } => "Fn".into(),
        TypeExpr::Array { .. } => "Array".into(),
    }
}

fn subst_type_expr(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    match ty {
        TypeExpr::Named {
            name,
            version,
            args,
            span,
        } => {
            if args.is_empty() {
                if let Some(rep) = subst.get(name) {
                    return rep.clone();
                }
                if let Some((head, assoc)) = name.split_once('.') {
                    if let Some(TypeExpr::Named {
                        name: hname,
                        args: hargs,
                        ..
                    }) = subst.get(head)
                    {
                        if hargs.is_empty() {
                            return TypeExpr::Named {
                                name: format!("{hname}.{assoc}"),
                                version: None,
                                args: Vec::new(),
                                span: *span,
                            };
                        }
                    }
                }
            }
            TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: args.iter().map(|a| subst_type_expr(a, subst)).collect(),
                span: *span,
            }
        }
        TypeExpr::Dyn {
            interface,
            args,
            span,
        } => TypeExpr::Dyn {
            interface: interface.clone(),
            args: args.iter().map(|a| subst_type_expr(a, subst)).collect(),
            span: *span,
        },
        TypeExpr::Tuple(es, span) => TypeExpr::Tuple(
            es.iter().map(|e| subst_type_expr(e, subst)).collect(),
            *span,
        ),
        TypeExpr::Fn { params, ret, effects, span } => TypeExpr::Fn {
            params: params.iter().map(|p| subst_type_expr(p, subst)).collect(),
            ret: ret.as_ref().map(|r| Box::new(subst_type_expr(r, subst))),
            effects: effects.clone(),
            span: *span,
        },
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(subst_type_expr(elem, subst)),
            len: *len,
            span: *span,
        },
    }
}

fn subst_expr_self(expr: &Expr, subst: &BTreeMap<String, TypeExpr>) -> Expr {
    let sp = expr.span;
    let kind = match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(rep) = subst.get(s) {
                ExprKind::Ident(type_head_name(rep))
            } else {
                ExprKind::Ident(s.clone())
            }
        }
        ExprKind::RecordLit { name, version, fields } => {
            let new_name = subst
                .get(name)
                .map(type_head_name)
                .unwrap_or_else(|| name.clone());
            ExprKind::RecordLit {
                name: new_name,
                version: version.clone(),
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), subst_expr_self(v, subst)))
                    .collect(),
            }
        }
        ExprKind::RecordUpdate { name, base, fields, version } => {
            let new_name = subst
                .get(name)
                .map(type_head_name)
                .unwrap_or_else(|| name.clone());
            ExprKind::RecordUpdate {
                name: new_name,
                base: Box::new(subst_expr_self(base, subst)),
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), subst_expr_self(v, subst)))
                    .collect(),
                version: version.clone(),
            }
        }
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(subst_expr_self(target, subst)),
            field: field.clone(),
        },
        ExprKind::GenericInst { expr: inner, type_args } => ExprKind::GenericInst {
            expr: Box::new(subst_expr_self(inner, subst)),
            type_args: type_args.iter().map(|t| subst_type_expr(t, subst)).collect(),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(subst_expr_self(callee, subst)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_expr_self(&a.value, subst),
                })
                .collect(),
        },
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(subst_expr_self(left, subst)),
            right: Box::new(subst_expr_self(right, subst)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(subst_expr_self(inner, subst)),
        },
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(subst_expr_self(target, subst)),
            index: Box::new(subst_expr_self(index, subst)),
        },
        ExprKind::Tuple(es) => ExprKind::Tuple(es.iter().map(|e| subst_expr_self(e, subst)).collect()),
        ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
            target: Box::new(subst_expr_self(target, subst)),
            index: *index,
        },
        ExprKind::List(es) => ExprKind::List(es.iter().map(|e| subst_expr_self(e, subst)).collect()),
        ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
            value: Box::new(subst_expr_self(value, subst)),
            len: *len,
        },
        ExprKind::Cast { expr: inner, ty } => ExprKind::Cast {
            expr: Box::new(subst_expr_self(inner, subst)),
            ty: subst_type_expr(ty, subst),
        },
        ExprKind::TryCast { expr: inner, ty } => ExprKind::TryCast {
            expr: Box::new(subst_expr_self(inner, subst)),
            ty: subst_type_expr(ty, subst),
        },
        ExprKind::Try(inner) => ExprKind::Try(Box::new(subst_expr_self(inner, subst))),
        ExprKind::Range { start, end } => ExprKind::Range {
            start: Box::new(subst_expr_self(start, subst)),
            end: Box::new(subst_expr_self(end, subst)),
        },
        ExprKind::Lambda { params, ret_ty, body } => ExprKind::Lambda {
            params: params
                .iter()
                .map(|p| LambdaParam {
                    name: p.name.clone(),
                    ty: p.ty.as_ref().map(|t| subst_type_expr(t, subst)),
                    span: p.span,
                })
                .collect(),
            ret_ty: ret_ty.as_ref().map(|t| subst_type_expr(t, subst)),
            body: Box::new(subst_expr_self(body, subst)),
        },
        ExprKind::If { cond, then_block, else_branch } => ExprKind::If {
            cond: Box::new(subst_expr_self(cond, subst)),
            then_block: subst_block_self(then_block, subst),
            else_branch: else_branch.as_deref().map(|e| Box::new(subst_expr_self(e, subst))),
        },
        ExprKind::Match { scrutinee, arms } => ExprKind::Match {
            scrutinee: Box::new(subst_expr_self(scrutinee, subst)),
            arms: arms
                .iter()
                .map(|a| MatchArm {
                    patterns: a.patterns.clone(),
                    guard: a.guard.as_ref().map(|g| subst_expr_self(g, subst)),
                    body: subst_expr_self(&a.body, subst),
                    span: a.span,
                })
                .collect(),
        },
        ExprKind::Block(b) => ExprKind::Block(subst_block_self(b, subst)),
        ExprKind::Unsafe(b) => ExprKind::Unsafe(subst_block_self(b, subst)),
        ExprKind::Await(inner) => ExprKind::Await(Box::new(subst_expr_self(inner, subst))),
        ExprKind::Old(inner) => ExprKind::Old(Box::new(subst_expr_self(inner, subst))),
        other => other.clone(),
    };
    Expr { kind, span: sp, id: expr.id }
}

fn subst_block_self(blk: &Block, subst: &BTreeMap<String, TypeExpr>) -> Block {
    let stmts = blk
        .stmts
        .iter()
        .map(|s| match s {
            Stmt::Let { name, ty, value, is_mut, span } => Stmt::Let {
                name: name.clone(),
                ty: ty.as_ref().map(|t| subst_type_expr(t, subst)),
                value: subst_expr_self(value, subst),
                is_mut: *is_mut,
                span: *span,
            },
            Stmt::LetTuple { names, ty, value, is_mut, span } => Stmt::LetTuple {
                names: names.clone(),
                ty: ty.as_ref().map(|t| subst_type_expr(t, subst)),
                value: subst_expr_self(value, subst),
                is_mut: *is_mut,
                span: *span,
            },
            Stmt::Assign { id, target, op, value, span } => Stmt::Assign {
                id: *id,
                target: subst_expr_self(target, subst),
                op: *op,
                value: subst_expr_self(value, subst),
                span: *span,
            },
            Stmt::Return { value, span } => Stmt::Return {
                value: value.as_ref().map(|e| subst_expr_self(e, subst)),
                span: *span,
            },
            Stmt::Assert { cond, proof, span } => Stmt::Assert {
                cond: subst_expr_self(cond, subst),
                proof: proof.as_ref().map(|b| subst_block_self(b, subst)),
                span: *span,
            },
            Stmt::Mutate { target, body, span } => Stmt::Mutate {
                target: target.clone(),
                body: subst_block_self(body, subst),
                span: *span,
            },
            Stmt::Phase { target, body, span } => Stmt::Phase {
                target: target.clone(),
                body: subst_block_self(body, subst),
                span: *span,
            },
            Stmt::While { label, cond, invariants, decreases, body, span } => Stmt::While {
                label: label.clone(),
                cond: subst_expr_self(cond, subst),
                invariants: invariants.iter().map(|e| subst_expr_self(e, subst)).collect(),
                decreases: decreases
                    .as_deref()
                    .map(|e| Box::new(subst_expr_self(e, subst))),
                body: subst_block_self(body, subst),
                span: *span,
            },
            Stmt::For { label, binding, iter, step, invariants, decreases, body, span } => Stmt::For {
                label: label.clone(),
                binding: binding.clone(),
                iter: subst_expr_self(iter, subst),
                step: step.as_deref().map(|e| Box::new(subst_expr_self(e, subst))),
                invariants: invariants.iter().map(|e| subst_expr_self(e, subst)).collect(),
                decreases: decreases
                    .as_deref()
                    .map(|e| Box::new(subst_expr_self(e, subst))),
                body: subst_block_self(body, subst),
                span: *span,
            },
            Stmt::Break { label, value, span } => Stmt::Break {
                label: label.clone(),
                value: value.as_deref().map(|e| Box::new(subst_expr_self(e, subst))),
                span: *span,
            },
            Stmt::Continue { label, span } => Stmt::Continue {
                label: label.clone(),
                span: *span,
            },
            Stmt::Defer { body, span } => Stmt::Defer {
                body: subst_block_self(body, subst),
                span: *span,
            },
            Stmt::Ghost { body, proof_steps, span } => Stmt::Ghost {
                body: subst_block_self(body, subst),
                proof_steps: proof_steps.clone(),
                span: *span,
            },
            Stmt::Expr { expr, is_discard, span } => Stmt::Expr {
                expr: subst_expr_self(expr, subst),
                is_discard: *is_discard,
                span: *span,
            },
        })
        .collect();
    Block {
        stmts,
        tail: blk.tail.as_deref().map(|t| Box::new(subst_expr_self(t, subst))),
        span: blk.span,
    }
}

fn subst_fn_with_assoc(
    f: &FnDecl,
    self_ty: &TypeExpr,
    assoc_bindings: &[(String, TypeExpr)],
) -> FnDecl {
    let mut subst = BTreeMap::new();
    subst.insert("Self".into(), self_ty.clone());
    let tname = type_head_name(self_ty);
    for (aname, aty) in assoc_bindings {
        subst.insert(format!("Self.{aname}"), aty.clone());
        subst.insert(format!("{tname}.{aname}"), aty.clone());
    }
    let mut out = f.clone();
    for p in &mut out.params {
        p.ty = subst_type_expr(&p.ty, &subst);
    }
    if let Some(rt) = &out.ret_ty {
        out.ret_ty = Some(subst_type_expr(rt, &subst));
    }
    out.body = subst_block_self(&out.body, &subst);
    out
}

fn subst_fn_self(f: &FnDecl, self_ty: &TypeExpr) -> FnDecl {
    subst_fn_with_assoc(f, self_ty, &[])
}

fn iface_method_to_fn_decl_with_assoc(
    m: &InterfaceMethodDecl,
    self_ty: &TypeExpr,
    assoc_bindings: &[(String, TypeExpr)],
) -> FnDecl {
    let f = FnDecl {
        attrs: m.attrs.clone(),
        is_pub: true,
        is_pub_pkg: false,
        is_pure: m.is_pure,
        is_async: m.is_async,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: m.name.clone(),
        type_params: m.type_params.clone(),
        type_param_bounds: m.type_param_bounds.clone(),
        type_param_where: m.type_param_where.clone(),
        params: m.params.clone(),
        ret_ty: m.ret_ty.clone(),
        effects: Vec::new(),
        requires: m.requires.clone(),
        ensures: m.ensures.clone(),
        decreases: Vec::new(),
        body: m.default_body.clone().unwrap_or(Block {
            stmts: vec![],
            tail: None,
            span: m.span,
        }),
        span: m.span,
    };
    subst_fn_with_assoc(&f, self_ty, assoc_bindings)
}

fn iface_method_to_fn_decl(m: &InterfaceMethodDecl, self_ty: &TypeExpr) -> FnDecl {
    iface_method_to_fn_decl_with_assoc(m, self_ty, &[])
}

fn extract_must_use_attr(attrs: &[Attr]) -> Option<Option<String>> {
    let a = attrs.iter().find(|a| a.name == "must_use")?;
    let msg = a.args.iter().find_map(|arg| match &arg.value.kind {
        ExprKind::Str(s) => Some(s.clone()),
        _ => None,
    });
    Some(msg)
}

impl CheckerCtx {
    fn new(program: &Program) -> Self {
        let mut type_aliases = BTreeMap::new();
        let mut records = BTreeMap::new();
        let mut enums = BTreeMap::new();
        let mut enum_variants = BTreeMap::new();
        let mut bitfields = BTreeMap::new();
        let mut unions = BTreeMap::new();
        let mut extern_fns = BTreeMap::new();
        let mut raw_consts = Vec::new();
        let layout = LayoutEngine::from_program(program);
        let mut interfaces = BTreeMap::new();
        let mut inherent_methods: BTreeMap<(String, String), Vec<FnDecl>> = BTreeMap::new();
        let mut interface_impls = BTreeMap::new();
        let mut from_impls: BTreeSet<(String, String)> = BTreeSet::new();
        let mut impl_methods: BTreeMap<(String, String), Vec<(String, FnDecl)>> = BTreeMap::new();
        let mut type_assoc_types: BTreeMap<(String, String), (Vec<String>, TypeExpr)> =
            BTreeMap::new();
        let mut pure_fns = BTreeMap::new();
        let mut pure_fn_overloads: BTreeMap<String, Vec<FnDecl>> = BTreeMap::new();
        let mut no_heap_fns = BTreeSet::new();
        let mut fip_fns = BTreeSet::new();
        let mut linear_records = BTreeSet::new();
        let mut must_use_types: BTreeMap<String, Option<String>> = BTreeMap::new();
        must_use_types.insert(
            "Result".into(),
            Some("`Result` may contain an error and must be handled".into()),
        );
        let mut all_fns = BTreeMap::new();
        let mut fn_overloads: BTreeMap<String, Vec<FnDecl>> = BTreeMap::new();
        let mut async_fns = BTreeSet::new();
        let mut init_diagnostics: Vec<Diagnostic> = Vec::new();
        async_fns.insert("yield_val".into());

        for item in &program.items {
            match item {
                Item::TypeAlias(t) => {
                    if let Some(reason) = extract_must_use_attr(&t.attrs) {
                        must_use_types.insert(t.name.clone(), reason);
                    }
                    type_aliases.insert(t.name.clone(), t.clone());
                }
                Item::Record(r) => {
                    if r.is_linear || r.attrs.iter().any(|a| a.name == "linear") {
                        linear_records.insert(r.name.clone());
                    }
                    if let Some(reason) = extract_must_use_attr(&r.attrs) {
                        must_use_types.insert(r.name.clone(), reason);
                    }
                    records.insert(r.name.clone(), r.clone());
                }
                Item::Enum(e) => {
                    if let Some(reason) = extract_must_use_attr(&e.attrs) {
                        must_use_types.insert(e.name.clone(), reason);
                    }
                    enums.insert(e.name.clone(), e.clone());
                    for v in &e.variants {
                        let payload_tys: Vec<TypeExpr> =
                            v.fields.iter().map(|f| f.ty.clone()).collect();
                        let info = VariantInfo {
                            enum_name: e.name.clone(),
                            payload_tys,
                        };
                        enum_variants.insert(v.name.clone(), info.clone());
                        enum_variants.insert(format!("{}.{}", e.name, v.name), info);
                    }
                }
                Item::Bitfield(bf) => {
                    bitfields.insert(bf.name.clone(), bf.clone());
                }
                Item::Union(u) => {
                    unions.insert(u.name.clone(), u.clone());
                }
                Item::ExternFn(ef) => {
                    extern_fns.insert(ef.name.clone(), ef.clone());
                }
                Item::Const(c) => {
                    raw_consts.push(c.clone());
                }
                Item::Interface(iface) => {
                    interfaces.insert(iface.name.clone(), iface.clone());
                }
                Item::Impl(_) => {}
                Item::Fn(f) => {
                    if f.is_pure {
                        pure_fns.entry(f.name.clone()).or_insert_with(|| f.clone());
                        pure_fn_overloads.entry(f.name.clone()).or_default().push(f.clone());
                    }
                    if f.attrs.iter().any(|a| a.name == "mem.no_heap") {
                        no_heap_fns.insert(f.name.clone());
                    }
                    if f.attrs.iter().any(|a| a.name == "mem.fip") {
                        fip_fns.insert(f.name.clone());
                    }
                    if f.is_async {
                        async_fns.insert(f.name.clone());
                    }
                    all_fns.entry(f.name.clone()).or_insert_with(|| f.clone());
                    fn_overloads.entry(f.name.clone()).or_default().push(f.clone());
                }
                _ => {}
            }
        }

        // Register standard prelude `StateMachine` interface if not explicitly defined/imported,
        // so standalone executable `@verify.model_check` files and doctests work without boilerplate.
        if !interfaces.contains_key("StateMachine") {
            if let Ok(prelude) = taut_syntax::parse(
                "pub interface StateMachine { type Event\n type Rejection\n pure fn step(self, event Self.Event) Result[Self, Self.Rejection] }",
            ) {
                if let Some(Item::Interface(iface)) = prelude.items.into_iter().next() {
                    interfaces.insert("StateMachine".into(), iface);
                }
            }
        }

        // Validate that overloaded top-level functions have distinct erased parameter signatures.
        for (fname, cands) in &fn_overloads {
            if cands.len() > 1 {
                let mut seen: BTreeMap<String, Span> = BTreeMap::new();
                for f in cands {
                    let sig = overload_sig_key(&f.params, &f.type_params, &type_aliases);
                    if seen.contains_key(&sig) {
                        init_diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "duplicate function overload `{}` with identical parameter signature `{}`",
                                fname,
                                format_overload_param_sig(&f.params)
                            ),
                            span: f.span,
                            notes: vec![
                                "overloaded functions must differ in parameter count or erased base parameter types".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    } else {
                        seen.insert(sig, f.span);
                    }
                }
            }
        }

        // Second pass: pre-collect associated type bindings across all `impl` blocks
        // so supertrait impls (e.g. `impl IndexMut` inheriting `Self.Key`/`Self.Output` from `Index`)
        // resolve regardless of declaration order.
        for item in &program.items {
            if let Item::Impl(imp) = item {
                let tname = type_head_name(&imp.target_ty);
                for (aname, aty) in &imp.assoc_bindings {
                    type_assoc_types.insert(
                        (tname.clone(), aname.clone()),
                        (imp.type_params.clone(), aty.clone()),
                    );
                }
            }
        }
        let mut seen_interface_impls: BTreeMap<(String, String), Span> = BTreeMap::new();
        for item in &program.items {
            if let Item::Impl(imp) = item {
                let tname = type_head_name(&imp.target_ty);
                let mut eff_assoc: BTreeMap<String, TypeExpr> = BTreeMap::new();
                for ((tn, an), (_, aty)) in &type_assoc_types {
                    if tn == &tname {
                        eff_assoc.insert(an.clone(), aty.clone());
                    }
                }
                for (aname, aty) in &imp.assoc_bindings {
                    eff_assoc.insert(aname.clone(), aty.clone());
                }
                let eff_assoc_vec: Vec<(String, TypeExpr)> = eff_assoc.into_iter().collect();
                if let Some(iface_ty) = &imp.interface {
                    let iname = type_head_name(iface_ty);
                    let dup_key = (iface_ty.display_name(), imp.target_ty.display_name());
                    if seen_interface_impls.contains_key(&dup_key) {
                        init_diagnostics.push(Diagnostic {
                            code: "E0507".into(),
                            message: format!(
                                "duplicate implementation of interface `{}` for `{}`",
                                dup_key.0, dup_key.1
                            ),
                            span: imp.span,
                            notes: vec![
                                "each `(Interface, Target)` pair may have at most one implementation in scope".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    } else {
                        seen_interface_impls.insert(dup_key, imp.span);
                    }
                    interface_impls.insert((iname.clone(), tname.clone()), imp.clone());
                    if iname == "From" {
                        if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                            if let Some(src_ty) = iargs.first() {
                                from_impls.insert((imp.target_ty.display_name(), src_ty.display_name()));
                                from_impls.insert((tname.clone(), type_head_name(src_ty)));
                            }
                        }
                    }
                    let mut provided = BTreeSet::new();
                    for m in &imp.methods {
                        provided.insert(m.name.clone());
                        let mut sub = subst_fn_with_assoc(m, &imp.target_ty, &eff_assoc_vec);
                        let mut combined_tps = Vec::new();
                        for tp in &imp.type_params {
                            if !combined_tps.contains(tp) {
                                combined_tps.push(tp.clone());
                            }
                        }
                        for tp in &sub.type_params {
                            if !combined_tps.contains(tp) {
                                combined_tps.push(tp.clone());
                            }
                        }
                        sub.type_params = combined_tps;
                        for (tp, bs) in &imp.type_param_bounds {
                            sub.type_param_bounds
                                .entry(tp.clone())
                                .or_default()
                                .extend(bs.iter().cloned());
                        }
                        if !sub.attrs.iter().any(|a| a.name == "must_use") {
                            if let Some(idecl) = interfaces.get(&iname) {
                                if let Some(im) = idecl.methods.iter().find(|im| im.name == m.name) {
                                    if let Some(mu_attr) = im.attrs.iter().find(|a| a.name == "must_use") {
                                        sub.attrs.push(mu_attr.clone());
                                    }
                                }
                            }
                        }
                        impl_methods
                            .entry((tname.clone(), m.name.clone()))
                            .or_default()
                            .push((iname.clone(), sub));
                    }
                    // Inherit any default methods from the interface not overridden by this impl
                    if let Some(idecl) = interfaces.get(&iname) {
                        for im in &idecl.methods {
                            if !provided.contains(&im.name) && im.default_body.is_some() {
                                let mut sub = iface_method_to_fn_decl_with_assoc(
                                    im,
                                    &imp.target_ty,
                                    &imp.assoc_bindings,
                                );
                                let mut combined_tps = Vec::new();
                                for tp in &imp.type_params {
                                    if !combined_tps.contains(tp) {
                                        combined_tps.push(tp.clone());
                                    }
                                }
                                for tp in &sub.type_params {
                                    if !combined_tps.contains(tp) {
                                        combined_tps.push(tp.clone());
                                    }
                                }
                                sub.type_params = combined_tps;
                                for (tp, bs) in &imp.type_param_bounds {
                                    sub.type_param_bounds
                                        .entry(tp.clone())
                                        .or_default()
                                        .extend(bs.iter().cloned());
                                }
                                impl_methods
                                    .entry((tname.clone(), im.name.clone()))
                                    .or_default()
                                    .push((iname.clone(), sub));
                            }
                        }
                    }
                } else {
                    for m in &imp.methods {
                        let mut sub = subst_fn_self(m, &imp.target_ty);
                        // Prepend impl-level type params (e.g. `T` on `impl[T] List[T]`) before method-level type params (e.g. `U` on `fn map[U]`)
                        let mut combined_tps = Vec::new();
                        for tp in &imp.type_params {
                            if !combined_tps.contains(tp) {
                                combined_tps.push(tp.clone());
                            }
                        }
                        for tp in &sub.type_params {
                            if !combined_tps.contains(tp) {
                                combined_tps.push(tp.clone());
                            }
                        }
                        sub.type_params = combined_tps;
                        for (tp, bs) in &imp.type_param_bounds {
                            sub.type_param_bounds
                                .entry(tp.clone())
                                .or_default()
                                .extend(bs.iter().cloned());
                        }
                        inherent_methods
                            .entry((tname.clone(), m.name.clone()))
                            .or_default()
                            .push(sub);
                    }
                }
            }
        }

        // Validate that overloaded inherent methods on the same type have distinct erased parameter signatures.
        for ((tname, mname), cands) in &inherent_methods {
            if cands.len() > 1 {
                let mut seen: BTreeMap<String, Span> = BTreeMap::new();
                for m in cands {
                    let sig = overload_sig_key(&m.params, &m.type_params, &type_aliases);
                    if seen.contains_key(&sig) {
                        init_diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "duplicate method overload `{}.{}` with identical parameter signature `{}`",
                                tname,
                                mname,
                                format_overload_param_sig(&m.params)
                            ),
                            span: m.span,
                            notes: vec![
                                "overloaded methods must differ in receiver kind, parameter count, or erased base parameter types".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    } else {
                        seen.insert(sig, m.span);
                    }
                }
            }
        }

        // Transitive linear container closure (Milestone M2):
        // Any `record` holding a linear field or `enum` with a variant carrying a linear payload
        // (e.g. `enum TxStep { Ok(Tx), Fail(FailedTx, DbErr) }`) is transitively linear so it
        // cannot be silently dropped, ignored, or wildcard-discarded (`E0821`).
        if !linear_records.is_empty() {
            loop {
                let mut changed = false;
                for (rname, r) in &records {
                    if linear_records.contains(rname) {
                        continue;
                    }
                    if r.fields.iter().any(|f| {
                        type_expr_to_linear_name(&f.ty, &linear_records)
                            .is_some_and(|s| is_linear_ty_name(&s, &linear_records))
                    }) {
                        linear_records.insert(rname.clone());
                        changed = true;
                    }
                }
                for (ename, e) in &enums {
                    if linear_records.contains(ename) {
                        continue;
                    }
                    if e.variants.iter().any(|v| {
                        v.fields.iter().any(|f| {
                            type_expr_to_linear_name(&f.ty, &linear_records)
                                .is_some_and(|s| is_linear_ty_name(&s, &linear_records))
                        })
                    }) {
                        linear_records.insert(ename.clone());
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        let mut linear_enum_payloads: BTreeMap<(String, String), Vec<Option<String>>> =
            BTreeMap::new();
        let mut all_variants_linear_enums: BTreeSet<String> = BTreeSet::new();
        let mut short_variant_counts: BTreeMap<String, usize> = BTreeMap::new();
        for (ename, e) in &enums {
            if !linear_records.contains(ename) {
                continue;
            }
            for v in &e.variants {
                *short_variant_counts.entry(v.name.clone()).or_insert(0) += 1;
            }
        }
        for (ename, e) in &enums {
            if !linear_records.contains(ename) {
                continue;
            }
            let mut all_lin = !e.variants.is_empty();
            for v in &e.variants {
                let slots: Vec<Option<String>> = v
                    .fields
                    .iter()
                    .map(|f| {
                        type_expr_to_linear_name(&f.ty, &linear_records)
                            .filter(|s| is_linear_ty_name(s, &linear_records))
                    })
                    .collect();
                if !slots.iter().any(|s| s.is_some()) {
                    all_lin = false;
                }
                linear_enum_payloads.insert((ename.clone(), v.name.clone()), slots.clone());
                if short_variant_counts.get(&v.name).copied().unwrap_or(0) == 1 {
                    linear_enum_payloads.insert(("*".into(), v.name.clone()), slots);
                }
            }
            if all_lin {
                all_variants_linear_enums.insert(ename.clone());
            }
        }

        // Automatic private purity inference (Milestone M1):
        // Module-local private functions without side effects are inferred pure so they work
        // directly in `requires`/`ensures`/`where`/`assert`, L0 CTFE, Phase-1 pure summaries,
        // and Z3 axioms with zero boilerplate `pure` annotations.
        let inferred_pure_fns = purity_ghost::infer_private_pure_fns(
            program,
            &all_fns,
            &fn_overloads,
            &extern_fns,
            &records,
            &enum_variants,
            &inherent_methods,
            &impl_methods,
        );
        for fname in &inferred_pure_fns {
            if let Some(f) = all_fns.get_mut(fname) {
                f.is_pure = true;
                pure_fns.entry(fname.clone()).or_insert_with(|| f.clone());
                pure_fn_overloads
                    .entry(fname.clone())
                    .or_default()
                    .push(f.clone());
            }
            if let Some(ov) = fn_overloads.get_mut(fname) {
                for cand in ov.iter_mut() {
                    cand.is_pure = true;
                }
            }
        }
        let inferred_ghost_fns = purity_ghost::infer_ghost_only_fns(program, &records, &type_aliases);

        // Compute fixpoint subset of `pure_fn_overloads` that are strictly scalar (Int/Float/Bool) and SMT-encodable.
        // Single-definition pure functions keep their raw name; overloaded pure functions are registered under
        // their deterministic mangled overload name (`abs__ov__Int`, `abs__ov__Float`) in `smt_pure_fns` and
        // indexed via `smt_pure_overloads` so Z3 gets distinct `define-fun` symbols with zero sort collisions!
        let type_aliases_arc = Arc::new(type_aliases);
        let adt_registry = crate::smt::SmtAdtRegistry::from_enums(&enums, &type_aliases_arc);
        let recursive_sccs = Arc::new(compute_recursive_fn_sccs(&all_fns));
        let non_total_fns = Arc::new(compute_non_total_fns(&all_fns, &recursive_sccs));
        let resolve_scalar_smt_ty = |ty: &TypeExpr| -> Option<TypeExpr> {
            let mut cur = ty;
            for _ in 0..8 {
                if let TypeExpr::Named { name, args, .. } = cur {
                    if !args.is_empty() {
                        return None;
                    }
                    if ScalarKind::from_name(name).is_some_and(|k| k.is_int() || k.is_float())
                        || name == "Bool"
                        || adt_registry.enums.contains_key(name)
                    {
                        return Some(cur.clone());
                    }
                    if let Some(alias) = type_aliases_arc.get(name) {
                        cur = &alias.base;
                        continue;
                    }
                    return None;
                }
                return None;
            }
            None
        };
        let mut consts: BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)> = BTreeMap::new();
        for c in raw_consts {
            let iv = eval_const_int(&c.value, &consts, &layout);
            let fv = eval_const_float(&c.value, &consts);
            consts.insert(c.name.clone(), (c, iv, fv));
        }

        // Flatten all pure function candidates to `(smt_key, orig_name, decl)`.
        let mut pure_smt_candidates: Vec<(String, String, FnDecl)> = Vec::new();
        for (orig_name, cands) in &pure_fn_overloads {
            let is_overloaded = fn_overloads.get(orig_name).is_some_and(|v| v.len() > 1);
            for f in cands {
                let smt_key = if is_overloaded {
                    let sig = overload_sig_key(&f.params, &f.type_params, &type_aliases_arc);
                    mangled_overload_name(orig_name, &sig)
                } else {
                    orig_name.clone()
                };
                pure_smt_candidates.push((smt_key, orig_name.clone(), f.clone()));
            }
        }

        let mut smt_pure_fns: BTreeMap<String, FnDecl> = BTreeMap::new();
        let mut smt_pure_overloads: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut known_float_fns: BTreeMap<String, crate::smt::SmtSort> = BTreeMap::new();
        let mut known_fn_param_sorts: BTreeMap<String, Vec<crate::smt::SmtSort>> = BTreeMap::new();
        loop {
            let mut added = false;
            for (smt_key, orig_name, f) in &pure_smt_candidates {
                if smt_pure_fns.contains_key(smt_key) {
                    continue;
                }
                let Some(resolved_ret) = f.ret_ty.as_ref().and_then(&resolve_scalar_smt_ty) else {
                    continue;
                };
                let mut resolved_params = Vec::with_capacity(f.params.len());
                let mut params_ok = true;
                for p in &f.params {
                    if let Some(pt) = resolve_scalar_smt_ty(&p.ty) {
                        let mut p2 = p.clone();
                        p2.ty = pt;
                        resolved_params.push(p2);
                    } else {
                        params_ok = false;
                        break;
                    }
                }
                if !params_ok {
                    continue;
                }
                let mut f_inlined = f.clone();
                f_inlined.name = smt_key.clone();
                f_inlined.params = resolved_params;
                f_inlined.ret_ty = Some(resolved_ret);
                let param_bound: BTreeSet<String> =
                    f_inlined.params.iter().map(|p| p.name.clone()).collect();
                inline_int_consts_in_block(&mut f_inlined.body, &consts, &param_bound);
                let mut callees = crate::smt::pure_fn_callees(&f_inlined);
                // Rewrite calls ONLY if this function actually calls an overloaded SMT pure fn!
                if !smt_pure_overloads.is_empty()
                    && callees.iter().any(|c| smt_pure_overloads.contains_key(c))
                {
                    let mut tmp_q = crate::smt::SmtQuery::new(smt_pure_fns.clone())
                        .with_type_aliases(Arc::clone(&type_aliases_arc))
                        .with_pure_fn_overloads(smt_pure_overloads.clone());
                    for p in &f_inlined.params {
                        if let Ok(s) =
                            crate::smt::type_to_smt_sort_enum_with_aliases(&p.ty, &type_aliases_arc)
                        {
                            tmp_q.vars.insert(p.name.clone(), s);
                        }
                    }
                    f_inlined.body =
                        tmp_q.canonicalize_block_calls_with_subst(&f_inlined.body, &BTreeMap::new());
                    callees = crate::smt::pure_fn_callees(&f_inlined);
                }
                let mut bound: BTreeSet<String> = param_bound;
                let mut free = BTreeSet::new();
                collect_captured_idents_block(&f_inlined.body, &mut bound, &mut free);
                // Ignore pure fn calls & ADT enum/constructor names when checking unbound identifiers
                for c in &callees {
                    free.remove(c);
                }
                free.retain(|v| {
                    !adt_registry.enums.contains_key(v) && adt_registry.lookup_variant(v).is_none()
                });
                if !free.is_empty() {
                    continue;
                }
                if !callees.iter().all(|c| {
                    c == smt_key
                        || smt_pure_fns.contains_key(c)
                        || adt_registry.lookup_variant(c).is_some()
                }) {
                    continue;
                }
                let uses_adt = adt_registry.fn_uses_adt(&f_inlined, &type_aliases_arc);
                let cand_float = f_inlined.ret_ty.as_ref().and_then(|rt| {
                    crate::smt::type_to_smt_sort_enum_with_aliases(rt, &type_aliases_arc)
                        .ok()
                        .filter(|fs| fs.is_float_like())
                });
                let cand_ps =
                    crate::smt::fn_param_sorts_for_decl_with_aliases(&f_inlined, &type_aliases_arc);
                let prev_f = cand_float.and_then(|fs| known_float_fns.insert(smt_key.clone(), fs));
                let prev_p = cand_ps.as_ref().and_then(|ps| {
                    known_fn_param_sorts.insert(smt_key.clone(), ps.clone())
                });
                let ok_encode = if uses_adt {
                    let is_rec = callees.iter().any(|c| c == smt_key);
                    crate::smt::with_active_adt_registry(&adt_registry, || {
                        adt_registry
                            .encode_adt_pure_fn(
                                &f_inlined,
                                is_rec,
                                &known_float_fns,
                                &known_fn_param_sorts,
                                &type_aliases_arc,
                            )
                            .is_ok()
                    })
                } else {
                    crate::smt::can_encode_pure_fn_with_aliases(
                        &f_inlined,
                        &known_float_fns,
                        &known_fn_param_sorts,
                        &type_aliases_arc,
                    )
                };
                if !ok_encode {
                    if let Some(pf) = prev_f {
                        known_float_fns.insert(smt_key.clone(), pf);
                    } else if cand_float.is_some() {
                        known_float_fns.remove(smt_key);
                    }
                    if let Some(pp) = prev_p {
                        known_fn_param_sorts.insert(smt_key.clone(), pp);
                    } else if cand_ps.is_some() {
                        known_fn_param_sorts.remove(smt_key);
                    }
                    continue;
                }
                smt_pure_fns.insert(smt_key.clone(), f_inlined);
                if smt_key != orig_name {
                    smt_pure_overloads
                        .entry(orig_name.clone())
                        .or_default()
                        .push(smt_key.clone());
                }
                added = true;
            }
            if !added {
                break;
            }
        }

        Self {
            type_aliases: type_aliases_arc,
            records: Arc::new(records),
            enums: Arc::new(enums),
            enum_variants: Arc::new(enum_variants),
            bitfields: Arc::new(bitfields),
            unions: Arc::new(unions),
            extern_fns: Arc::new(extern_fns),
            consts: Arc::new(consts),
            layout: Arc::new(layout),
            interfaces: Arc::new(interfaces),
            inherent_methods: Arc::new(inherent_methods),
            interface_impls: Arc::new(interface_impls),
            from_impls: Arc::new(from_impls),
            impl_methods: Arc::new(impl_methods),
            type_assoc_types: Arc::new(type_assoc_types),
            pure_fns: Arc::new(pure_fns),
            pure_fn_overloads: Arc::new(pure_fn_overloads),
            smt_pure_fns: Arc::new(smt_pure_fns),
            smt_pure_overloads: Arc::new(smt_pure_overloads),
            smt_float_fns: Arc::new(known_float_fns),
            smt_fn_param_sorts: Arc::new(known_fn_param_sorts),
            adt_registry,
            recursive_sccs,
            non_total_fns,
            cur_fn_name: None,
            cur_fn_span: None,
            cur_fn_decreases: Vec::new(),
            cur_adt_vars: BTreeMap::new(),
            cur_adt_subterms: BTreeMap::new(),
            no_heap_fns: Arc::new(no_heap_fns),
            fip_fns: Arc::new(fip_fns),
            fip_verified_fns: BTreeSet::new(),
            arena_verified_fns: BTreeSet::new(),
            checkfree_verified_fns: BTreeSet::new(),
            linear_records: Arc::new(linear_records),
            linear_enum_payloads: Arc::new(linear_enum_payloads),
            all_variants_linear_enums: Arc::new(all_variants_linear_enums),
            must_use_types: Arc::new(must_use_types),
            all_fns: Arc::new(all_fns),
            fn_overloads: Arc::new(fn_overloads),
            inferred_pure_fns: Arc::new(inferred_pure_fns),
            inferred_ghost_fns: Arc::new(inferred_ghost_fns),
            verified_layer3_proof_fns: Arc::new(BTreeSet::new()),
            cur_ghost_local_vars: BTreeSet::new(),
            cur_auto_mutate_self: None,
            fn_modifies: Arc::new(compute_program_fn_modifies(program)),
            async_fns: Arc::new(async_fns),
            cur_type_params: BTreeSet::new(),
            cur_type_param_bounds: BTreeMap::new(),
            in_unsafe: false,
            in_ghost: false,
            strict_overflow: false,
            cur_revealed_fns: BTreeSet::new(),
            cur_ghost_view_sorts: BTreeMap::new(),
            loop_stack: Vec::new(),
            in_critical_section: None,
            cur_io_caps: None,
            active_phases: Vec::new(),
            ssa_counter: 0,
            cur_float_sorts: BTreeMap::new(),
            cur_bool_vars: BTreeSet::new(),
            cur_shadowed_consts: BTreeSet::new(),
            cur_used_idents: BTreeSet::new(),
            cur_call_ret_syms: BTreeMap::new(),
            cur_resolved_calls: BTreeMap::new(),
            cur_outer_mutable_vars: BTreeSet::new(),
            cur_closure_mutated_vars: BTreeSet::new(),
            cur_file_id: 0,
            file_packages: Arc::new(program.file_packages.clone()),
            file_pkg_roots: Arc::new(program.file_pkg_roots.clone()),
            source_files: Arc::new(program.source_files.clone()),
            test_file_ids: Arc::new(program.test_file_ids.iter().copied().collect()),
            file_visibility: Arc::new(program.file_visibility.clone()),
            proved_safe_indices: ProofSet::new(),
            proved_no_overflow: ProofSet::new(),
            proved_nonzero_divs: ProofSet::new(),
            farkas_kernel_audited: 0,
            record_kernel_witnesses: crate::smt::is_proof_recording(),
            kernel_witnesses: Vec::new(),
            infallible_casts: ProofSet::new(),
            refine_cast_types: BTreeMap::new(),
            hir: VerifiedHir::default(),
            cur_proof_inst: None,
            pending_generic_insts: BTreeMap::new(),
            semantic_local_types: BTreeMap::new(),
            semantic_scopes: Vec::new(),
            semantic_expr_end_types: BTreeMap::new(),
            semantic_binding_defs: Vec::new(),
            non_escaping_vars: BTreeMap::new(),
            stack_promotable_vars: BTreeMap::new(),
            gpu_graphs: Vec::new(),
            kernel_dispatch_contracts: BTreeMap::new(),
            bf16_shader_items: BTreeSet::new(),
            fn_summaries: BTreeMap::new(),
            proofs: Vec::new(),
            diagnostics: init_diagnostics,
        }
    }

    /// O(1) worker fork sharing all read-only program tables via `Arc::clone` with fresh output accumulators.
    fn fork_worker(&self) -> Self {
        Self {
            type_aliases: Arc::clone(&self.type_aliases),
            records: Arc::clone(&self.records),
            enums: Arc::clone(&self.enums),
            enum_variants: Arc::clone(&self.enum_variants),
            bitfields: Arc::clone(&self.bitfields),
            unions: Arc::clone(&self.unions),
            extern_fns: Arc::clone(&self.extern_fns),
            consts: Arc::clone(&self.consts),
            layout: Arc::clone(&self.layout),
            interfaces: Arc::clone(&self.interfaces),
            inherent_methods: Arc::clone(&self.inherent_methods),
            interface_impls: Arc::clone(&self.interface_impls),
            from_impls: Arc::clone(&self.from_impls),
            impl_methods: Arc::clone(&self.impl_methods),
            type_assoc_types: Arc::clone(&self.type_assoc_types),
            pure_fns: Arc::clone(&self.pure_fns),
            pure_fn_overloads: Arc::clone(&self.pure_fn_overloads),
            smt_pure_fns: Arc::clone(&self.smt_pure_fns),
            smt_pure_overloads: Arc::clone(&self.smt_pure_overloads),
            smt_float_fns: Arc::clone(&self.smt_float_fns),
            smt_fn_param_sorts: Arc::clone(&self.smt_fn_param_sorts),
            adt_registry: Arc::clone(&self.adt_registry),
            recursive_sccs: Arc::clone(&self.recursive_sccs),
            non_total_fns: Arc::clone(&self.non_total_fns),
            cur_fn_name: None,
            cur_fn_span: None,
            cur_fn_decreases: Vec::new(),
            cur_adt_vars: BTreeMap::new(),
            cur_adt_subterms: BTreeMap::new(),
            no_heap_fns: Arc::clone(&self.no_heap_fns),
            fip_fns: Arc::clone(&self.fip_fns),
            fip_verified_fns: BTreeSet::new(),
            arena_verified_fns: BTreeSet::new(),
            checkfree_verified_fns: BTreeSet::new(),
            linear_records: Arc::clone(&self.linear_records),
            linear_enum_payloads: Arc::clone(&self.linear_enum_payloads),
            all_variants_linear_enums: Arc::clone(&self.all_variants_linear_enums),
            must_use_types: Arc::clone(&self.must_use_types),
            all_fns: Arc::clone(&self.all_fns),
            fn_overloads: Arc::clone(&self.fn_overloads),
            inferred_pure_fns: Arc::clone(&self.inferred_pure_fns),
            inferred_ghost_fns: Arc::clone(&self.inferred_ghost_fns),
            verified_layer3_proof_fns: Arc::clone(&self.verified_layer3_proof_fns),
            cur_ghost_local_vars: BTreeSet::new(),
            cur_auto_mutate_self: None,
            fn_modifies: Arc::clone(&self.fn_modifies),
            async_fns: Arc::clone(&self.async_fns),
            cur_type_params: BTreeSet::new(),
            cur_type_param_bounds: BTreeMap::new(),
            in_unsafe: false,
            in_ghost: false,
            strict_overflow: self.strict_overflow,
            cur_revealed_fns: BTreeSet::new(),
            cur_ghost_view_sorts: BTreeMap::new(),
            loop_stack: Vec::new(),
            in_critical_section: None,
            cur_io_caps: None,
            active_phases: Vec::new(),
            ssa_counter: 0,
            cur_float_sorts: BTreeMap::new(),
            cur_bool_vars: BTreeSet::new(),
            cur_shadowed_consts: BTreeSet::new(),
            cur_used_idents: BTreeSet::new(),
            cur_call_ret_syms: BTreeMap::new(),
            cur_resolved_calls: BTreeMap::new(),
            cur_outer_mutable_vars: BTreeSet::new(),
            cur_closure_mutated_vars: BTreeSet::new(),
            cur_file_id: 0,
            file_packages: Arc::clone(&self.file_packages),
            file_pkg_roots: Arc::clone(&self.file_pkg_roots),
            source_files: Arc::clone(&self.source_files),
            test_file_ids: Arc::clone(&self.test_file_ids),
            file_visibility: Arc::clone(&self.file_visibility),
            proved_safe_indices: ProofSet::new(),
            proved_no_overflow: ProofSet::new(),
            proved_nonzero_divs: ProofSet::new(),
            farkas_kernel_audited: 0,
            record_kernel_witnesses: self.record_kernel_witnesses,
            kernel_witnesses: Vec::new(),
            infallible_casts: ProofSet::new(),
            refine_cast_types: BTreeMap::new(),
            hir: VerifiedHir::default(),
            cur_proof_inst: None,
            pending_generic_insts: BTreeMap::new(),
            semantic_local_types: BTreeMap::new(),
            semantic_scopes: Vec::new(),
            semantic_expr_end_types: BTreeMap::new(),
            semantic_binding_defs: Vec::new(),
            non_escaping_vars: BTreeMap::new(),
            stack_promotable_vars: BTreeMap::new(),
            gpu_graphs: Vec::new(),
            kernel_dispatch_contracts: BTreeMap::new(),
            bf16_shader_items: BTreeSet::new(),
            fn_summaries: BTreeMap::new(),
            proofs: Vec::new(),
            diagnostics: Vec::new(),
        }
    }

    fn take_delta(&mut self) -> ItemCheckDelta {
        ItemCheckDelta {
            expected_node_count: 0,
            source_file_id: 0,
            fip_verified_fns: std::mem::take(&mut self.fip_verified_fns),
            arena_verified_fns: std::mem::take(&mut self.arena_verified_fns),
            checkfree_verified_fns: std::mem::take(&mut self.checkfree_verified_fns),
            proved_safe_indices: std::mem::take(&mut self.proved_safe_indices),
            proved_no_overflow: std::mem::take(&mut self.proved_no_overflow),
            proved_nonzero_divs: std::mem::take(&mut self.proved_nonzero_divs),
            farkas_kernel_audited: std::mem::take(&mut self.farkas_kernel_audited),
            kernel_witnesses: std::mem::take(&mut self.kernel_witnesses),
            infallible_casts: std::mem::take(&mut self.infallible_casts),
            refine_cast_types: std::mem::take(&mut self.refine_cast_types),
            hir: std::mem::take(&mut self.hir),
            pending_generic_insts: std::mem::take(&mut self.pending_generic_insts),
            semantic_local_types: std::mem::take(&mut self.semantic_local_types),
            semantic_scopes: std::mem::take(&mut self.semantic_scopes),
            semantic_expr_end_types: std::mem::take(&mut self.semantic_expr_end_types),
            semantic_binding_defs: std::mem::take(&mut self.semantic_binding_defs),
            non_escaping_vars: std::mem::take(&mut self.non_escaping_vars),
            stack_promotable_vars: std::mem::take(&mut self.stack_promotable_vars),
            gpu_graphs: std::mem::take(&mut self.gpu_graphs),
            kernel_dispatch_contracts: std::mem::take(&mut self.kernel_dispatch_contracts),
            bf16_shader_items: std::mem::take(&mut self.bf16_shader_items),
            fn_summaries: std::mem::take(&mut self.fn_summaries),
            proofs: std::mem::take(&mut self.proofs),
            diagnostics: std::mem::take(&mut self.diagnostics),
        }
    }

    fn apply_delta(&mut self, d: ItemCheckDelta) {
        self.fip_verified_fns.extend(d.fip_verified_fns);
        self.arena_verified_fns.extend(d.arena_verified_fns);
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
        self.proofs.extend(d.proofs);
        self.diagnostics.extend(d.diagnostics);
    }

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
                    "add `import std.nn.gpu` (or `import std.gpu.attr as gpu`) to bring `@gpu.*` into scope".to_string()
                } else if attr.name.starts_with("mem.") {
                    "add `import std.mem` to bring `@mem.no_heap` / `@mem.arena` / `@mem.fip` into scope".to_string()
                } else if attr.name.starts_with("ffi.") {
                    "add `import std.ffi` to bring `@ffi.*` into scope".to_string()
                } else if attr.name.starts_with("verify.") {
                    "add `import std.verify` to bring `@verify.*` into scope".to_string()
                } else if attr.name.starts_with("evolve.") {
                    "add `import std.evolve` to bring `@evolve.*` into scope".to_string()
                } else if attr.name.starts_with("lock.") {
                    "add `import std.lock` to bring `@lock.lattice` / `@lock.acquires` into scope".to_string()
                } else if attr.name.starts_with("sync.") {
                    "add `import std.sync.topology as sync` (or `import std.sync`) to bring `@sync.*` into scope".to_string()
                } else if attr.name.starts_with("web.") {
                    "add `import std.web.app as web` to bring `@web.*` route attributes into scope".to_string()
                } else if attr.name.starts_with("db.") {
                    "add `import std.db.ddl as db` to bring `@db.*` schema attributes into scope".to_string()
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

    fn may_infer_pure_summary(&self, f: &FnDecl) -> bool {
        if !(f.is_pure || self.inferred_pure_fns.contains(&f.name))
            || !f.ensures.is_empty()
            || !f.type_params.is_empty()
        {
            return false;
        }
        if f.attrs.iter().any(|a| {
            let n = a.name.as_str();
            n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
        }) {
            return false;
        }
        if f.params.iter().any(|p| p.name == "result") {
            return false;
        }
        f.ret_ty.as_ref().is_some_and(|rt| {
            let base = self.resolve_base_type(rt);
            match base {
                TypeExpr::Named { name, .. } => {
                    self.is_int_type_name(&name) || name == "List" || name == "Text"
                }
                _ => false,
            }
        })
    }

    fn check_all(&mut self, program: &Program) {
        self.check_all_with_options(program, false, false);
    }

    fn check_all_with_options(
        &mut self,
        program: &Program,
        force_serial: bool,
        bypass_fn_cache: bool,
    ) {
        let mut attr_decls: BTreeMap<String, AttrDecl> = BTreeMap::new();
        for item in &program.items {
            if let Item::AttrDecl(a) = item {
                attr_decls.insert(a.canonical().to_string(), a.clone());
                attr_decls.insert(a.name.clone(), a.clone());
            }
        }
        let already_reported_spans: BTreeSet<(u32, usize, usize)> = program
            .comptime_diagnostics
            .iter()
            .filter(|d| d.code == "E0216" || d.code == "E0105")
            .map(|d| (d.span.file_id, d.span.start, d.span.end))
            .collect();
        for item in &program.items {
            match item {
                Item::Fn(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Record(d) => {
                    self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans);
                    for f in &d.fields {
                        self.validate_attr_list(&f.attrs, &attr_decls, &already_reported_spans);
                    }
                }
                Item::Enum(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Interface(d) => {
                    self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans);
                    for m in &d.methods {
                        self.validate_attr_list(&m.attrs, &attr_decls, &already_reported_spans);
                    }
                }
                Item::Impl(d) => {
                    self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans);
                    for m in &d.methods {
                        self.validate_attr_list(&m.attrs, &attr_decls, &already_reported_spans);
                    }
                }
                Item::TypeAlias(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::ExternFn(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Bitfield(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Union(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Const(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::AttrDecl(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                _ => {}
            }
            match item {
                Item::Record(r) => {
                    let prev_fid = self.cur_file_id;
                    if r.span.file_id != 0 {
                        self.cur_file_id = r.span.file_id;
                    }
                    self.check_gpu_struct_decl(r);
                    self.check_record_bitfields(r);
                    let prev_tp = self.cur_type_params.clone();
                    let prev_bounds = self.cur_type_param_bounds.clone();
                    for tp in &r.type_params {
                        self.cur_type_params.insert(tp.clone());
                    }
                    for (k, v) in &r.type_param_bounds {
                        self.cur_type_param_bounds.insert(k.clone(), v.clone());
                    }
                    for f in &r.fields {
                        self.check_type_bounds(&f.ty, f.span);
                    }
                    self.cur_type_params = prev_tp;
                    self.cur_type_param_bounds = prev_bounds;
                    self.cur_file_id = prev_fid;
                }
                Item::Enum(e) => {
                    let prev_fid = self.cur_file_id;
                    if e.span.file_id != 0 {
                        self.cur_file_id = e.span.file_id;
                    }
                    let prev_tp = self.cur_type_params.clone();
                    let prev_bounds = self.cur_type_param_bounds.clone();
                    for tp in &e.type_params {
                        self.cur_type_params.insert(tp.clone());
                    }
                    for (k, v) in &e.type_param_bounds {
                        self.cur_type_param_bounds.insert(k.clone(), v.clone());
                    }
                    for v in &e.variants {
                        for f in &v.fields {
                            self.check_type_bounds(&f.ty, f.span);
                        }
                    }
                    self.cur_type_params = prev_tp;
                    self.cur_type_param_bounds = prev_bounds;
                    self.cur_file_id = prev_fid;
                }
                Item::TypeAlias(ta) => {
                    let prev_fid = self.cur_file_id;
                    if ta.span.file_id != 0 {
                        self.cur_file_id = ta.span.file_id;
                    }
                    let prev_tp = self.cur_type_params.clone();
                    let prev_bounds = self.cur_type_param_bounds.clone();
                    for tp in &ta.type_params {
                        self.cur_type_params.insert(tp.clone());
                    }
                    for (k, v) in &ta.type_param_bounds {
                        self.cur_type_param_bounds.insert(k.clone(), v.clone());
                    }
                    self.check_type_bounds(&ta.base, ta.span);
                    self.cur_type_params = prev_tp;
                    self.cur_type_param_bounds = prev_bounds;
                    self.cur_file_id = prev_fid;
                }
                Item::Bitfield(bf) => self.check_bitfield_decl(bf),
                Item::Const(c) => self.check_const_decl(c),
                _ => {}
            }
        }

        // Phase 1: non-generic `pure fn`s without explicit `ensures` (and not `@verify.opaque`)
        // run sequentially in bottom-up call-graph order so interprocedurally inferred interval,
        // relational, branch-bound, and length summaries populate `all_fns`/`pure_fns` before
        // Phase-1 callers and Phase-2 parallel workers inspect them.
        let mut phase1_fns: Vec<&FnDecl> = program
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Fn(f) if self.may_infer_pure_summary(f) => Some(f),
                _ => None,
            })
            .collect();
        if phase1_fns.len() > 1 {
            phase1_fns = fn_check_loops::sort_phase1_pure_fns_bottom_up(phase1_fns);
        }
        for f in phase1_fns {
            self.check_fn(f);
        }

        // Phase 2: all remaining `Item::Fn` (including non-summarizable/generic/ensures-annotated `pure fn`s)
        // and `Item::Impl` items are 100% read-only on shared symbol tables -> run through
        // per-function early-cutoff cache + multi-core parallel workers!
        let mut phase2_items: Vec<&Item> = Vec::new();
        for item in &program.items {
            match item {
                Item::Fn(f) if !self.may_infer_pure_summary(f) => {
                    phase2_items.push(item);
                }
                Item::Impl(_) => phase2_items.push(item),
                _ => {}
            }
        }
        if phase2_items.is_empty() {
            return;
        }

        let recording = crate::smt::is_proof_recording();
        let use_fn_cache = !recording && !bypass_fn_cache && !crate::db::fn_mem_cache_disabled();
        let env_index = if use_fn_cache {
            Some(crate::db::compute_fn_env_index(program, &self.all_fns))
        } else {
            None
        };

        let mut results: Vec<Option<(Option<String>, ItemCheckDelta)>> =
            (0..phase2_items.len()).map(|_| None).collect();
        let mut misses: Vec<(usize, Option<String>, &Item)> = Vec::new();

        for (idx, item) in phase2_items.iter().enumerate() {
            if let Some(ref env_idx) = env_index {
                let key = crate::db::compute_fn_item_key(env_idx, item, program);
                if let Some(hit) = crate::db::load_fn_delta_cached_for_item(&key, item) {
                    results[idx] = Some((None, hit));
                    continue;
                }
                misses.push((idx, Some(key), *item));
            } else {
                misses.push((idx, None, *item));
            }
        }

        #[cfg(target_arch = "wasm32")]
        let _ = force_serial;
        #[cfg(not(target_arch = "wasm32"))]
        {
            enum VerifyWork<'a> {
                WholeItem { miss_idx: usize, slot_idx: usize, span_sz: usize, item: &'a Item },
                ImplHeader { miss_idx: usize, slot_idx: usize, imp: &'a ImplDecl },
                InherentMethod { miss_idx: usize, slot_idx: usize, span_sz: usize, imp: &'a ImplDecl, method_idx: usize },
            }
            let mut work_units: Vec<VerifyWork<'_>> = Vec::with_capacity(misses.len());
            let mut miss_slot_counts: Vec<usize> = Vec::with_capacity(misses.len());
            let mut has_split_impl = false;
            for (mi, (_, _, item)) in misses.iter().enumerate() {
                match item {
                    Item::Impl(imp) if imp.interface.is_none() && imp.methods.len() >= 2 => {
                        has_split_impl = true;
                        miss_slot_counts.push(1 + imp.methods.len());
                        work_units.push(VerifyWork::ImplHeader {
                            miss_idx: mi,
                            slot_idx: 0,
                            imp,
                        });
                        for (m_idx, m) in imp.methods.iter().enumerate() {
                            work_units.push(VerifyWork::InherentMethod {
                                miss_idx: mi,
                                slot_idx: 1 + m_idx,
                                span_sz: m.span.end.saturating_sub(m.span.start),
                                imp,
                                method_idx: m_idx,
                            });
                        }
                    }
                    _ => {
                        let span_sz = match item {
                            Item::Fn(f) => f.span.end.saturating_sub(f.span.start),
                            Item::Impl(imp) => imp.span.end.saturating_sub(imp.span.start),
                            _ => 0,
                        };
                        miss_slot_counts.push(1);
                        work_units.push(VerifyWork::WholeItem {
                            miss_idx: mi,
                            slot_idx: 0,
                            span_sz,
                            item,
                        });
                    }
                }
            }

            let allow_parallel = !recording
                && !force_serial
                && std::env::var_os("TAUT_SERIAL_VERIFY").is_none()
                && (misses.len() >= 4 || (has_split_impl && work_units.len() >= 3));

            if allow_parallel {
                // Longest-Processing-Time-first (LPT) scheduling across both top-level items
                // AND individual methods of large inherent `impl` blocks (e.g. `Deque`, `OrderedMap`).
                // Merge order remains 100% deterministic via `(miss_idx, slot_idx)`.
                work_units.sort_by(|a, b| {
                    let sz = |w: &VerifyWork<'_>| match w {
                        VerifyWork::WholeItem { span_sz, .. } => *span_sz,
                        VerifyWork::InherentMethod { span_sz, .. } => *span_sz,
                        VerifyWork::ImplHeader { .. } => 1,
                    };
                    sz(b).cmp(&sz(a))
                });
                let trace_timing = std::env::var_os("TAUT_TRACE_TIMING").is_some();
                let n_threads = std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(1)
                    .clamp(1, 8)
                    .min(work_units.len());
                if n_threads > 1 {
                    let next_idx = std::sync::atomic::AtomicUsize::new(0);
                    let out_slots: Vec<Vec<std::sync::Mutex<Option<ItemCheckDelta>>>> = miss_slot_counts
                        .iter()
                        .map(|&cnt| (0..cnt).map(|_| std::sync::Mutex::new(None)).collect())
                        .collect();
                    let work_ref = &work_units;
                    let out_ref = &out_slots;
                    let base_ctx: &CheckerCtx = &*self;
                    std::thread::scope(|s| {
                        for _ in 0..n_threads {
                            let next_ref = &next_idx;
                            std::thread::Builder::new()
                                .stack_size(16 * 1024 * 1024)
                                .spawn_scoped(s, move || {
                                    let mut worker = base_ctx.fork_worker();
                                    loop {
                                        let wi = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                        if wi >= work_ref.len() {
                                            break;
                                        }
                                        let t0 = if trace_timing { Some(std::time::Instant::now()) } else { None };
                                        let (miss_idx, slot_idx, label) = match &work_ref[wi] {
                                            VerifyWork::WholeItem { miss_idx, slot_idx, item, .. } => {
                                                match item {
                                                    Item::Fn(f) => worker.check_fn(f),
                                                    Item::Impl(imp) => worker.check_impl(imp),
                                                    _ => {}
                                                }
                                                let lbl = if trace_timing {
                                                    match item {
                                                        Item::Fn(f) => f.name.clone(),
                                                        Item::Impl(imp) => format!("impl {}", imp.target_ty.display_name()),
                                                        _ => "item".into(),
                                                    }
                                                } else {
                                                    String::new()
                                                };
                                                (*miss_idx, *slot_idx, lbl)
                                            }
                                            VerifyWork::ImplHeader { miss_idx, slot_idx, imp } => {
                                                worker.check_impl_inherent_header(imp);
                                                let lbl = if trace_timing {
                                                    format!("impl {} [hdr]", imp.target_ty.display_name())
                                                } else {
                                                    String::new()
                                                };
                                                (*miss_idx, *slot_idx, lbl)
                                            }
                                            VerifyWork::InherentMethod { miss_idx, slot_idx, imp, method_idx, .. } => {
                                                worker.check_impl_inherent_method(imp, *method_idx);
                                                let lbl = if trace_timing {
                                                    format!("{}::{}", imp.target_ty.display_name(), imp.methods[*method_idx].name)
                                                } else {
                                                    String::new()
                                                };
                                                (*miss_idx, *slot_idx, lbl)
                                            }
                                        };
                                        if let Some(start) = t0 {
                                            let ms = start.elapsed().as_secs_f64() * 1000.0;
                                            if ms >= 100.0 {
                                                eprintln!("[taut-timing] {:<40} {:8.1}ms", label, ms);
                                            }
                                        }
                                        let delta = worker.take_delta();
                                        *out_ref[miss_idx][slot_idx].lock().unwrap() = Some(delta);
                                    }
                                })
                                .expect("spawn verifier worker");
                        }
                    });
                    for (mi, (orig_idx, key_opt, item)) in misses.iter().enumerate() {
                        let mut merged: Option<ItemCheckDelta> = None;
                        for slot in &out_slots[mi] {
                            if let Some(d) = slot.lock().unwrap().take() {
                                if let Some(ref mut acc) = merged {
                                    acc.extend_from(d);
                                } else {
                                    merged = Some(d);
                                }
                            }
                        }
                        if let Some(delta) = merged {
                            if let Some(k) = key_opt {
                                crate::db::store_fn_delta_cached_for_item(k, item, &delta);
                            }
                            results[*orig_idx] = Some((None, delta));
                        }
                    }
                    for slot in results {
                        if let Some((_, delta)) = slot {
                            self.apply_delta(delta);
                        }
                    }
                    return;
                }
            }
        }

        // Sequential fallback (small miss counts, WASM, `--emit-proofs`, or `TAUT_SERIAL_VERIFY=1`)
        if use_fn_cache {
            let mut worker = self.fork_worker();
            for (orig_idx, key_opt, item) in misses {
                match item {
                    Item::Fn(f) => worker.check_fn(f),
                    Item::Impl(imp) => worker.check_impl(imp),
                    _ => {}
                }
                let delta = worker.take_delta();
                if let Some(ref k) = key_opt {
                    crate::db::store_fn_delta_cached_for_item(k, item, &delta);
                }
                results[orig_idx] = Some((None, delta));
            }
            for slot in results {
                if let Some((_, delta)) = slot {
                    self.apply_delta(delta);
                }
            }
        } else {
            for (_, _, item) in misses {
                match item {
                    Item::Fn(f) => self.check_fn(f),
                    Item::Impl(imp) => self.check_impl(imp),
                    _ => {}
                }
            }
        }
    }

}
