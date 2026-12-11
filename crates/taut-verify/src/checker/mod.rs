mod builtin_methods;
mod contracts;
mod contracts_phi;
mod contracts_kernel;
mod ctx_init;
mod decls;
mod diag_polish;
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
mod helpers_loops;
mod helpers_loops_analysis;
mod layer3;
mod modifies;
mod overload;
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
use diag_polish::polish_diagnostics_for_program;
pub(crate) use modifies::{ParamModifies, compute_program_fn_modifies};

use helpers::*;
use helpers_loops_analysis::*;
use subst::*;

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

    // 0. Standalone Closed-World Name, Type, Record-Literal & Lexical-Scope Resolution Pass
    //    (zero `"Any"` fallback; catches unknown types, unknown record literals, undefined variables,
    //    and sibling-loop/block scope leaks BEFORE typechecking/SMT!).
    let resolve_rep = crate::resolve::resolve_program(program);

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
    /// Maps each `file_id` referenced in this cached delta (e.g. an `impl`'s own file plus
    /// sibling `std/` interface contract files) to its canonical path for exact cross-program
    /// `file_id` re-anchoring.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub file_id_paths: BTreeMap<u32, String>,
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
    is_worker: bool,
    cur_inferred_ensures: Vec<Expr>,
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
                    "add `import std.sync as sync` (or `import std.sync`) to bring `@sync.*` into scope".to_string()
                } else if attr.name.starts_with("web.") {
                    "add `import std.web as web` to bring `@web.*` route attributes into scope".to_string()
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

    pub(super) fn apply_phase1_inferred_ensures(&mut self, f: &FnDecl, inferred_ens: &[Expr]) {
        if inferred_ens.is_empty() {
            return;
        }
        let mut anchored: Vec<Expr> = inferred_ens.to_vec();
        for e in &mut anchored {
            reanchor_expr_spans(e, f.span);
        }
        if let Some(af) = Arc::make_mut(&mut self.all_fns).get_mut(&f.name) {
            if af.span == f.span {
                af.ensures.extend(anchored.clone());
            }
        }
        if let Some(ov) = Arc::make_mut(&mut self.fn_overloads).get_mut(&f.name) {
            for cand in ov.iter_mut() {
                if cand.span == f.span {
                    cand.ensures.extend(anchored.clone());
                }
            }
        }
        if let Some(pf) = Arc::make_mut(&mut self.pure_fns).get_mut(&f.name) {
            if pf.span == f.span {
                pf.ensures.extend(anchored.clone());
            }
        }
        if let Some(pov) = Arc::make_mut(&mut self.pure_fn_overloads).get_mut(&f.name) {
            for cand in pov.iter_mut() {
                if cand.span == f.span {
                    cand.ensures.extend(anchored.clone());
                }
            }
        }
    }

    fn verify_items_cached_parallel(
        &mut self,
        items: &[&Item],
        program: &Program,
        env_index: Option<&crate::db::FnEnvIndex>,
        use_fn_cache: bool,
        recording: bool,
        force_serial: bool,
        apply_phase1_summaries: bool,
    ) {
        if items.is_empty() {
            return;
        }

        let mut results: Vec<Option<(Option<String>, ItemCheckDelta)>> =
            (0..items.len()).map(|_| None).collect();
        let mut misses: Vec<(usize, Option<String>, &Item)> = Vec::new();

        #[cfg(not(target_arch = "wasm32"))]
        let parallel_lookup = env_index.is_some()
            && !force_serial
            && std::env::var_os("TAUT_SERIAL_VERIFY").is_none()
            && items.len() >= 16;
        #[cfg(target_arch = "wasm32")]
        let parallel_lookup = false;

        if parallel_lookup {
            #[cfg(not(target_arch = "wasm32"))]
            {
                let env_idx = env_index.unwrap();
                let strict_ov = self.strict_overflow;
                let n_threads = std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(1)
                    .clamp(1, 8)
                    .min(items.len());
                let next_idx = std::sync::atomic::AtomicUsize::new(0);
                let lookup_out: Vec<std::sync::Mutex<Option<(String, Option<ItemCheckDelta>)>>> =
                    (0..items.len()).map(|_| std::sync::Mutex::new(None)).collect();
                let out_ref = &lookup_out;
                std::thread::scope(|s| {
                    for _ in 0..n_threads {
                        let next_ref = &next_idx;
                        s.spawn(move || loop {
                            let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if idx >= items.len() {
                                break;
                            }
                            let item = items[idx];
                            let key = crate::db::compute_fn_item_key_with_opts(
                                env_idx, item, program, strict_ov,
                            );
                            let hit = crate::db::load_fn_delta_cached_for_item(&key, item, program);
                            *out_ref[idx].lock().unwrap() = Some((key, hit));
                        });
                    }
                });
                for (idx, slot) in lookup_out.into_iter().enumerate() {
                    if let Some((key, hit_opt)) = slot.into_inner().unwrap() {
                        if let Some(hit) = hit_opt {
                            results[idx] = Some((None, hit));
                        } else {
                            misses.push((idx, Some(key), items[idx]));
                        }
                    }
                }
            }
        } else {
            for (idx, item) in items.iter().enumerate() {
                if let Some(env_idx) = env_index {
                    let key = crate::db::compute_fn_item_key_with_opts(
                        env_idx,
                        item,
                        program,
                        self.strict_overflow,
                    );
                    if let Some(hit) = crate::db::load_fn_delta_cached_for_item(&key, item, program)
                    {
                        results[idx] = Some((None, hit));
                        continue;
                    }
                    misses.push((idx, Some(key), *item));
                } else {
                    misses.push((idx, None, *item));
                }
            }
        }

        let commit_results = |ctx: &mut Self,
                              results: Vec<Option<(Option<String>, ItemCheckDelta)>>,
                              items: &[&Item]| {
            for (idx, slot) in results.into_iter().enumerate() {
                if let Some((_, delta)) = slot {
                    let inf_ens = if apply_phase1_summaries {
                        delta.inferred_ensures.clone()
                    } else {
                        Vec::new()
                    };
                    ctx.apply_delta(delta);
                    if apply_phase1_summaries
                        && !inf_ens.is_empty()
                        && let Item::Fn(f) = items[idx]
                    {
                        ctx.apply_phase1_inferred_ensures(f, &inf_ens);
                    }
                }
            }
        };

        if misses.is_empty() {
            commit_results(self, results, items);
            return;
        }

        #[cfg(target_arch = "wasm32")]
        let _ = force_serial;
        #[cfg(not(target_arch = "wasm32"))]
        {
            enum VerifyWork<'a> {
                WholeItem {
                    miss_idx: usize,
                    slot_idx: usize,
                    span_sz: usize,
                    item: &'a Item,
                },
                ImplHeader {
                    miss_idx: usize,
                    slot_idx: usize,
                    imp: &'a ImplDecl,
                },
                InherentMethod {
                    miss_idx: usize,
                    slot_idx: usize,
                    span_sz: usize,
                    imp: &'a ImplDecl,
                    method_idx: usize,
                },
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
                    let out_slots: Vec<Vec<std::sync::Mutex<Option<ItemCheckDelta>>>> =
                        miss_slot_counts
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
                                        let wi = next_ref
                                            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                        if wi >= work_ref.len() {
                                            break;
                                        }
                                        let t0 = if trace_timing {
                                            Some(std::time::Instant::now())
                                        } else {
                                            None
                                        };
                                        let (miss_idx, slot_idx, label) = match &work_ref[wi] {
                                            VerifyWork::WholeItem {
                                                miss_idx,
                                                slot_idx,
                                                item,
                                                ..
                                            } => {
                                                match item {
                                                    Item::Fn(f) => worker.check_fn(f),
                                                    Item::Impl(imp) => worker.check_impl(imp),
                                                    _ => {}
                                                }
                                                let lbl = if trace_timing {
                                                    match item {
                                                        Item::Fn(f) => f.name.clone(),
                                                        Item::Impl(imp) => format!(
                                                            "impl {}",
                                                            imp.target_ty.display_name()
                                                        ),
                                                        _ => "item".into(),
                                                    }
                                                } else {
                                                    String::new()
                                                };
                                                (*miss_idx, *slot_idx, lbl)
                                            }
                                            VerifyWork::ImplHeader {
                                                miss_idx,
                                                slot_idx,
                                                imp,
                                            } => {
                                                worker.check_impl_inherent_header(imp);
                                                let lbl = if trace_timing {
                                                    format!(
                                                        "impl {} [hdr]",
                                                        imp.target_ty.display_name()
                                                    )
                                                } else {
                                                    String::new()
                                                };
                                                (*miss_idx, *slot_idx, lbl)
                                            }
                                            VerifyWork::InherentMethod {
                                                miss_idx,
                                                slot_idx,
                                                imp,
                                                method_idx,
                                                ..
                                            } => {
                                                worker.check_impl_inherent_method(imp, *method_idx);
                                                let lbl = if trace_timing {
                                                    format!(
                                                        "{}::{}",
                                                        imp.target_ty.display_name(),
                                                        imp.methods[*method_idx].name
                                                    )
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
                                crate::db::store_fn_delta_cached_for_item(k, item, program, &delta);
                            }
                            results[*orig_idx] = Some((None, delta));
                        }
                    }
                    commit_results(self, results, items);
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
                    crate::db::store_fn_delta_cached_for_item(k, item, program, &delta);
                }
                results[orig_idx] = Some((None, delta));
            }
            commit_results(self, results, items);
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
                        if let Some(def) = &f.default
                            && !self.type_depends_on_active_tparam(&f.ty)
                        {
                            let actual_ty =
                                self.infer_expr_type_expected(def, Some(&f.ty), &BTreeMap::new());
                            if !self.types_compatible(&f.ty, &actual_ty) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "default value for field `{}` of `{}` expects `{}`, found `{}`",
                                        f.name,
                                        r.name,
                                        f.ty.display_name(),
                                        actual_ty.display_name()
                                    ),
                                    span: def.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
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
                    let has_int_repr = taut_syntax::layout::explicit_int_repr_attr(&e.attrs).is_some();
                    let has_explicit_disc = e.variants.iter().any(|v| v.discriminant.is_some());
                    if has_int_repr || has_explicit_disc {
                        if let Err(msg) = taut_syntax::layout::enum_variant_discriminants(e) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0201".into(),
                                message: msg,
                                span: e.span,
                                notes: vec![
                                    "enums with `@ffi.repr(<IntTy>)` or explicit `= N` discriminants must have unit-only variants with distinct in-range discriminants".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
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

        let recording = crate::smt::is_proof_recording();
        let use_fn_cache = !recording && !bypass_fn_cache && !crate::db::fn_mem_cache_disabled();
        let env_index = if use_fn_cache {
            Some(crate::db::compute_fn_env_index(program, &self.all_fns))
        } else {
            None
        };

        // Phase 1: non-generic `pure fn`s without explicit `ensures` (and not `@verify.opaque`)
        // run in bottom-up topological waves with persistent per-function `fn_v24` caching
        // (including cached `inferred_ensures`) and multi-core wave parallelism so 1-line edits
        // reuse every unchanged Phase-1 function and cold builds utilize all cores.
        let phase1_items: Vec<&Item> = program
            .items
            .iter()
            .filter(|item| matches!(item, Item::Fn(f) if self.may_infer_pure_summary(f)))
            .collect();
        if !phase1_items.is_empty() {
            let (waves, cyclic_seq) =
                fn_check_loops::group_phase1_pure_fns_into_waves(phase1_items);
            for wave in waves {
                self.verify_items_cached_parallel(
                    &wave,
                    program,
                    env_index.as_ref(),
                    use_fn_cache,
                    recording,
                    force_serial,
                    true,
                );
            }
            // Cyclic mutual-recursion Phase-1 items run sequentially in deterministic DFS order.
            for item in cyclic_seq {
                let single = [item];
                self.verify_items_cached_parallel(
                    &single,
                    program,
                    env_index.as_ref(),
                    use_fn_cache,
                    recording,
                    true,
                    true,
                );
            }
        }

        // Phase 2: all remaining `Item::Fn` and `Item::Impl` items run through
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
        self.verify_items_cached_parallel(
            &phase2_items,
            program,
            env_index.as_ref(),
            use_fn_cache,
            recording,
            force_serial,
            false,
        );
    }

}
