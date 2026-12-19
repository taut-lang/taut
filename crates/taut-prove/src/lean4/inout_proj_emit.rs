//! Sequential Single-`inout` Lean 4 Spec & Theorem Emission (`D-78` Phase 3A.3).
//!
//! Emits projected `def f : S → A... → S × R` definitions along with machine-checkable
//! Lean 4 invariant-preservation (`_inv`), untouched-field frame (`_frame`), and postcondition
//! (`_ensures_k`) theorems with exact `old(e)` input-state / output-state rewriting.

use super::deps::{CallDepCtx, collect_expr_call_deps};
use super::inout_proj::{
    InoutRejectReason, InoutStateKind, MAX_CONT_BRANCH_BUDGET, check_fn_modifiers_eligible,
    pat_binds_name, resolve_inout_state_kind, validate_pure_value_expr,
};
use super::inout_proj_lower::InoutLowerCtx;
use super::pkg_export::{build_fn_local_types, build_fn_post_local_types, short_named_type};
use super::pure_norm::{
    LEAN_BOOL_PROP_SIMP, collect_used_const_lean_names, render_param_callback_contract_prop,
    resolve_param_fn_callback,
};
use super::synth::PureCalleeInfo;
use super::{
    Lean4ObligationEntry, LeanRenderCtx, RefinedAliasMap, TypeDomainResolver, expr_mentions_ident,
    render_domain_alias_prop, render_domain_elem_prop, render_lean_expr_with_ctx,
    render_lean_type_erased, render_param_inline_ref_prop, sanitize_lean_ident,
    sanitize_lean_ident_raw, sha256_hex,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Rewrites a postcondition expression for Lean 4 single-`inout` theorem emission:
/// - Inside `ExprKind::Old(inner)`: strips `Old(...)` so `inout_name` evaluates against input
///   state `s_in` (the theorem's parameter binder).
/// - Outside `ExprKind::Old(...)`: rewrites free occurrences of `inout_name` to `out_name`
///   (`s_out = (f ...).1`), respecting local shadowing in `let`/`match`/quantifiers.
fn rewrite_ensures_for_inout_lean(expr: &Expr, inout_name: &str, out_name: &str) -> Expr {
    fn strip_old_keep_in(e: &Expr) -> Expr {
        let mut out = e.clone();
        struct StripOld;
        impl AstMutVisitor for StripOld {
            fn visit_type_expr_mut(&mut self, _: &mut TypeExpr) {}
            fn visit_pattern_mut(&mut self, _: &mut Pattern) {}
            fn visit_expr_mut(&mut self, expr: &mut Expr) {
                while let ExprKind::Old(inner) = &expr.kind {
                    *expr = (**inner).clone();
                }
                walk_expr_mut(self, expr);
            }
        }
        StripOld.visit_expr_mut(&mut out);
        out
    }

    fn rewrite_rec(e: &Expr, inout_name: &str, out_name: &str, shadowed: bool) -> Expr {
        let sp = e.span;
        let id = e.id;
        let mk = |kind: ExprKind| Expr { kind, span: sp, id };
        match &e.kind {
            ExprKind::Old(inner) => strip_old_keep_in(inner),
            ExprKind::Ident(s) if !shadowed && s == inout_name => {
                mk(ExprKind::Ident(out_name.to_string()))
            }
            ExprKind::Field { target, field } => mk(ExprKind::Field {
                target: Box::new(rewrite_rec(target, inout_name, out_name, shadowed)),
                field: field.clone(),
            }),
            ExprKind::TupleIndex { target, index } => mk(ExprKind::TupleIndex {
                target: Box::new(rewrite_rec(target, inout_name, out_name, shadowed)),
                index: *index,
            }),
            ExprKind::Index { target, index } => mk(ExprKind::Index {
                target: Box::new(rewrite_rec(target, inout_name, out_name, shadowed)),
                index: Box::new(rewrite_rec(index, inout_name, out_name, shadowed)),
            }),
            ExprKind::Unary { op, expr: inner } => mk(ExprKind::Unary {
                op: *op,
                expr: Box::new(rewrite_rec(inner, inout_name, out_name, shadowed)),
            }),
            ExprKind::Binary { op, left, right } => mk(ExprKind::Binary {
                op: *op,
                left: Box::new(rewrite_rec(left, inout_name, out_name, shadowed)),
                right: Box::new(rewrite_rec(right, inout_name, out_name, shadowed)),
            }),
            ExprKind::Cast {
                expr: inner,
                ty,
                mode,
            } => mk(ExprKind::Cast {
                expr: Box::new(rewrite_rec(inner, inout_name, out_name, shadowed)),
                ty: ty.clone(),
                mode: *mode,
            }),
            ExprKind::MatchPred {
                scrutinee,
                patterns,
            } => mk(ExprKind::MatchPred {
                scrutinee: Box::new(rewrite_rec(scrutinee, inout_name, out_name, shadowed)),
                patterns: patterns.clone(),
            }),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => mk(ExprKind::If {
                cond: Box::new(rewrite_rec(cond, inout_name, out_name, shadowed)),
                then_block: rewrite_blk(then_block, inout_name, out_name, shadowed),
                else_branch: else_branch
                    .as_deref()
                    .map(|eb| Box::new(rewrite_rec(eb, inout_name, out_name, shadowed))),
            }),
            ExprKind::Match { scrutinee, arms } => mk(ExprKind::Match {
                scrutinee: Box::new(rewrite_rec(scrutinee, inout_name, out_name, shadowed)),
                arms: arms
                    .iter()
                    .map(|a| {
                        let arm_shadow =
                            shadowed || a.patterns.iter().any(|p| pat_binds_name(p, inout_name));
                        MatchArm {
                            patterns: a.patterns.clone(),
                            guard: a
                                .guard
                                .as_ref()
                                .map(|g| rewrite_rec(g, inout_name, out_name, arm_shadow)),
                            body: rewrite_rec(&a.body, inout_name, out_name, arm_shadow),
                            span: a.span,
                        }
                    })
                    .collect(),
            }),
            ExprKind::Block(b) => mk(ExprKind::Block(rewrite_blk(b, inout_name, out_name, shadowed))),
            ExprKind::Wrapping(b) => {
                mk(ExprKind::Wrapping(rewrite_blk(b, inout_name, out_name, shadowed)))
            }
            ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                triggers,
                lo,
                hi,
                body,
            } => {
                let inner_shadow = shadowed || var == inout_name;
                mk(ExprKind::Quantifier {
                    is_forall: *is_forall,
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    triggers: triggers
                        .iter()
                        .map(|t| rewrite_rec(t, inout_name, out_name, inner_shadow))
                        .collect(),
                    lo: Box::new(rewrite_rec(lo, inout_name, out_name, shadowed)),
                    hi: Box::new(rewrite_rec(hi, inout_name, out_name, shadowed)),
                    body: Box::new(rewrite_rec(body, inout_name, out_name, inner_shadow)),
                })
            }
            ExprKind::Call { callee, args } => {
                let ncallee = match &callee.kind {
                    ExprKind::Ident(_) => (**callee).clone(),
                    _ => rewrite_rec(callee, inout_name, out_name, shadowed),
                };
                mk(ExprKind::Call {
                    callee: Box::new(ncallee),
                    args: args
                        .iter()
                        .map(|a| CallArg {
                            name: a.name.clone(),
                            value: rewrite_rec(&a.value, inout_name, out_name, shadowed),
                        })
                        .collect(),
                })
            }
            ExprKind::Tuple(es) => mk(ExprKind::Tuple(
                es.iter()
                    .map(|x| rewrite_rec(x, inout_name, out_name, shadowed))
                    .collect(),
            )),
            ExprKind::List(es) => mk(ExprKind::List(
                es.iter()
                    .map(|x| rewrite_rec(x, inout_name, out_name, shadowed))
                    .collect(),
            )),
            ExprKind::RecordLit {
                name,
                version,
                fields,
            } => mk(ExprKind::RecordLit {
                name: name.clone(),
                version: version.clone(),
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), rewrite_rec(v, inout_name, out_name, shadowed)))
                    .collect(),
            }),
            _ => e.clone(),
        }
    }

    fn rewrite_blk(b: &Block, inout_name: &str, out_name: &str, mut shadowed: bool) -> Block {
        let mut nstmts = Vec::with_capacity(b.stmts.len());
        for st in &b.stmts {
            match st {
                Stmt::Let {
                    name,
                    ty,
                    value,
                    is_mut,
                    span,
                } => {
                    let nv = rewrite_rec(value, inout_name, out_name, shadowed);
                    if name == inout_name {
                        shadowed = true;
                    }
                    nstmts.push(Stmt::Let {
                        name: name.clone(),
                        ty: ty.clone(),
                        value: nv,
                        is_mut: *is_mut,
                        span: *span,
                    });
                }
                _ => nstmts.push(st.clone()),
            }
        }
        Block {
            stmts: nstmts,
            tail: b
                .tail
                .as_deref()
                .map(|t| Box::new(rewrite_rec(t, inout_name, out_name, shadowed))),
            span: b.span,
        }
    }

    rewrite_rec(expr, inout_name, out_name, false)
}

fn fresh_out_ident(base_raw: &str, existing: &BTreeSet<String>) -> String {
    let cand = format!("{}_out", base_raw);
    if !existing.contains(&cand) {
        return cand;
    }
    let mut k = 1usize;
    loop {
        let c = format!("{}_out_{}", base_raw, k);
        if !existing.contains(&c) {
            return c;
        }
        k += 1;
    }
}

fn build_inout_tactic_proof(
    call_app: &str,
    fn_lean_name: &str,
    inv_names: &[String],
    const_names: &[String],
    callee_lean_names: &[String],
    is_frame_only: bool,
    uses_slice_set: bool,
) -> String {
    let mut pre_unfold: Vec<String> = Vec::new();
    pre_unfold.extend(inv_names.iter().cloned());
    pre_unfold.extend(const_names.iter().cloned());
    let mut call_unfold: Vec<String> = vec![fn_lean_name.to_string()];
    call_unfold.extend(const_names.iter().cloned());
    call_unfold.extend(callee_lean_names.iter().cloned());

    let mut lines: Vec<String> = Vec::new();
    lines.push("by".to_string());
    if !pre_unfold.is_empty() {
        lines.push(format!("  try dsimp only [{}] at *", pre_unfold.join(", ")));
    }
    lines.push(format!(
        "  rcases h_call : {} with ⟨__s_out, __r_out⟩",
        call_app
    ));
    lines.push(format!(
        "  dsimp only [{}] at h_call",
        call_unfold.join(", ")
    ));
    lines.push(
        "  repeat (any_goals (first | split at h_call | (dsimp only at h_call; split at h_call)))"
            .to_string(),
    );
    lines.push("  all_goals (try dsimp only at h_call)".to_string());
    lines.push("  all_goals (try simp only [Prod.mk.injEq] at h_call)".to_string());
    lines.push("  all_goals (try rcases h_call with ⟨h_s_eq, h_r_eq⟩)".to_string());
    lines.push("  all_goals (try subst h_s_eq)".to_string());
    lines.push("  all_goals (try subst h_r_eq)".to_string());
    if !pre_unfold.is_empty() {
        lines.push(format!(
            "  all_goals (try dsimp only [{}] at *)",
            pre_unfold.join(", ")
        ));
    } else {
        lines.push("  all_goals (try dsimp only at *)".to_string());
    }
    if is_frame_only {
        lines.push(
            "  all_goals (first | rfl | (repeat constructor) <;> rfl)".to_string(),
        );
    } else if uses_slice_set {
        lines.push("  all_goals (try dsimp only [tautListView] at *)".to_string());
        lines.push(format!(
            "  all_goals (try simp only [tautSet_length, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, {}] at *)",
            LEAN_BOOL_PROP_SIMP
        ));
        lines.push("  all_goals (try repeat (any_goals split))".to_string());
        lines.push("  all_goals (try repeat intro _)".to_string());
        lines.push(
            "  all_goals (try repeat ((first | rw [Decidable.or_iff_not_imp_left] | rw [Classical.or_iff_not_imp_left]); intro _))"
                .to_string(),
        );
        lines.push(
            "  all_goals (try simp (discharger := first | omega | (simp only [tautSet_length, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]; omega)) only [tautIdx_tautSet_eq, tautIdx_tautSet_ne, tautIdx_append_self, tautIdx_append_eq, tautIdx_append_left, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast])"
                .to_string(),
        );
        lines.push(
            "  all_goals (first | rfl | trivial | omega | (repeat constructor) <;> first | rfl | trivial | omega)"
                .to_string(),
        );
    } else {
        lines.push(format!(
            "  all_goals (try simp only [List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, {}] at *)",
            LEAN_BOOL_PROP_SIMP
        ));
        lines.push("  all_goals (try repeat (any_goals split))".to_string());
        lines.push(
            "  all_goals (first | rfl | trivial | omega | (repeat constructor) <;> first | rfl | trivial | omega)"
                .to_string(),
        );
    }
    lines.join("\n")
}

/// Collects pure callee dependencies referenced anywhere inside an `inout` function body
/// (including arguments of `self.list.push(...)` and `Stmt::Assign` RHS expressions), without
/// short-circuiting on `push` or imperative statements, so topological sorting in `export.rs`
/// always emits pure helpers before projected single-`inout` definitions.
pub(super) fn collect_inout_body_pure_deps(
    blk: &Block,
    dctx: &CallDepCtx<'_>,
    locals: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    struct BodyDepWalk<'a> {
        dctx: &'a CallDepCtx<'a>,
        locals: &'a BTreeSet<String>,
        out: &'a mut BTreeSet<String>,
    }
    impl<'ast> AstVisitor<'ast> for BodyDepWalk<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if let ExprKind::Call { callee, args } = &expr.kind
                && matches!(&callee.kind, ExprKind::Field { field, .. } if field == "push")
                && args.len() == 1
            {
                let _ = collect_expr_call_deps(&args[0].value, self.dctx, self.locals, self.out);
                return;
            }
            let _ = collect_expr_call_deps(expr, self.dctx, self.locals, self.out);
            walk_expr(self, expr);
        }
    }
    let mut w = BodyDepWalk { dctx, locals, out };
    w.visit_block(blk);
}

/// Attempts to project a sequential single-`inout` function or `impl` method into Lean 4
/// (`def f : S → ... → S × R` + invariant, frame, and `ensures` theorems).
///
/// Returns `Ok(())` when projected and emitted into `lean` / `obligations`, or
/// `Err(InoutRejectReason)` when refused fail-closed (in which case NOTHING unsound is emitted).
#[allow(clippy::too_many_arguments)]
pub(super) fn try_emit_single_inout_projection(
    f: &FnDecl,
    fn_key: &str,
    fname: &str,
    all_binders: &[String],
    records_by_name: &BTreeMap<String, &RecordDecl>,
    refined_aliases: &RefinedAliasMap,
    domain_resolver: &TypeDomainResolver,
    scalar_int_consts: &BTreeMap<String, i64>,
    const_deps: &BTreeMap<String, BTreeSet<String>>,
    pure_callees: &BTreeMap<String, PureCalleeInfo<'_>>,
    fn_index: &BTreeMap<String, usize>,
    can_emit_def: &[bool],
    render_ctx: &LeanRenderCtx<'_>,
    dctx: &CallDepCtx<'_>,
    record_field_types: &BTreeMap<(String, String), String>,
    emitted_repr_tag_fns: &BTreeMap<String, String>,
    lean: &mut String,
    obligations: &mut Vec<Lean4ObligationEntry>,
) -> Result<(), InoutRejectReason> {
    let inout_indices: Vec<usize> = f
        .params
        .iter()
        .enumerate()
        .filter_map(|(i, p)| p.is_inout.then_some(i))
        .collect();
    if inout_indices.is_empty() {
        return Err(InoutRejectReason::NoInoutParam);
    }
    if inout_indices.len() > 1 {
        return Err(InoutRejectReason::MultipleInoutParams(inout_indices.len()));
    }
    check_fn_modifiers_eligible(f)?;

    let inout_idx = inout_indices[0];
    let inout_param = &f.params[inout_idx];
    let state_kind = resolve_inout_state_kind(
        &inout_param.ty,
        records_by_name,
        refined_aliases,
        domain_resolver,
    )?;

    let state_ty_lean = match &state_kind {
        InoutStateKind::Record { lean_name, .. } => lean_name.clone(),
        InoutStateKind::Scalar { lean_ty, .. } | InoutStateKind::List { lean_ty } => {
            lean_ty.clone()
        }
    };
    let ret_ty_lean = f
        .ret_ty
        .as_ref()
        .map(|rt| render_lean_type_erased(rt, refined_aliases))
        .unwrap_or_else(|| "Unit".to_string());
    let is_unit_ret = ret_ty_lean == "Unit";

    // Validate `requires` & `ensures` pure call dependencies fail-closed before emitting anything.
    let param_names: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
    let mut spec_locals = param_names.clone();
    spec_locals.insert("result".to_string());
    spec_locals.insert(fn_key.to_string());
    let mut used_pure_callees: BTreeSet<String> = BTreeSet::new();
    for req in &f.requires {
        validate_pure_value_expr(
            req,
            dctx,
            &param_names,
            fn_index,
            can_emit_def,
            fn_key,
            &f.name,
            &mut used_pure_callees,
        )?;
    }
    let post_local_types = build_fn_post_local_types(
        f,
        record_field_types,
        emitted_repr_tag_fns,
        Some(render_ctx.fn_ret_types),
    );
    let post_dctx = CallDepCtx {
        local_types: &post_local_types,
        ..*dctx
    };
    for ens in &f.ensures {
        validate_pure_value_expr(
            ens,
            &post_dctx,
            &spec_locals,
            fn_index,
            can_emit_def,
            fn_key,
            &f.name,
            &mut used_pure_callees,
        )?;
    }

    // Lower function body into pure Lean 4 state-transition expression of type `S × R`.
    let state_lean = sanitize_lean_ident(&inout_param.name);
    let mut lower = InoutLowerCtx {
        state_raw_name: &inout_param.name,
        state_lean: state_lean.clone(),
        state_kind: &state_kind,
        render_ctx,
        dctx,
        fn_index,
        can_emit_def,
        fn_key,
        fn_raw_name: &f.name,
        is_unit_ret,
        whole_state_assigned: false,
        mutated_fields: BTreeSet::new(),
        used_pure_callees: BTreeSet::new(),
        branch_budget: MAX_CONT_BRANCH_BUDGET,
        tmp_counter: 0,
    };
    let body_str = lower.lower_slice(&f.body.stmts, f.body.tail.as_deref(), None, &param_names)?;
    let uses_slice_set = matches!(state_kind, InoutStateKind::List { .. })
        || body_str.contains("tautSet")
        || body_str.contains("++ [");
    used_pure_callees.extend(lower.used_pure_callees.iter().cloned());
    let whole_state_assigned = lower.whole_state_assigned;
    let mutated_fields = lower.mutated_fields;

    // Emit the projected state-transition `def` (`S → A... → S × R`).
    let prod_ret_ty = format!("{} × {}", state_ty_lean, ret_ty_lean);
    lean.push_str(&format!(
        "-- Sequential single-inout state-transition projection ({} × A → {} × {})\n",
        state_ty_lean, state_ty_lean, ret_ty_lean
    ));
    lean.push_str(&format!(
        "def {} {} : {} :=\n  {}\n\n",
        fname,
        all_binders.join(" "),
        prod_ret_ty,
        body_str
    ));

    // Build shared theorem call expression & entry hypotheses.
    let pargs: Vec<String> = f
        .params
        .iter()
        .map(|p| sanitize_lean_ident(&p.name))
        .collect();
    let call_app = format!("({} {})", fname, pargs.join(" "));
    let raw_stem = sanitize_lean_ident_raw(fn_key);

    let mut hyps: Vec<String> = Vec::new();
    let mut inv_names: Vec<String> = Vec::new();
    for p in &f.params {
        let pname_raw = sanitize_lean_ident_raw(&p.name);
        let pname_lean = sanitize_lean_ident(&p.name);
        let pdom = domain_resolver.resolve(&p.ty);
        if let TypeExpr::Named { name, args, .. } = &pdom.base_ty
            && args.is_empty()
        {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            if let Some(&rec) = records_by_name
                .get(name.as_str())
                .or_else(|| records_by_name.get(short))
                && !rec.where_clauses.is_empty()
            {
                let inv_fn = format!("{}.inv", sanitize_lean_ident(short));
                hyps.push(format!("(h_inv_{} : {} {})", pname_raw, inv_fn, pname_lean));
                if !inv_names.contains(&inv_fn) {
                    inv_names.push(inv_fn);
                }
            }
        }
        if let Some(alias_prop) = render_domain_alias_prop(&pdom, &p.name, &pname_lean, render_ctx)
        {
            hyps.push(format!("(h_alias_{} : {})", pname_raw, alias_prop));
        }
        if let Some(ed) = pdom.elem_domain.as_deref()
            && let Some(elem_prop) = render_domain_elem_prop(ed, &p.name, "k_idx", render_ctx)
        {
            hyps.push(format!(
                "(h_elem_{} : ∀ (k_idx : Int), (0 ≤ k_idx ∧ k_idx < (Int.ofNat ({}).length)) → {})",
                pname_raw, pname_lean, elem_prop
            ));
        }
        if let Some(pred) = &p.predicate {
            let ref_prop =
                render_param_inline_ref_prop(&pdom, pred, &p.name, &pname_lean, render_ctx);
            hyps.push(format!("(h_ref_{} : {})", pname_raw, ref_prop));
        }
        if let Some(cb) = resolve_param_fn_callback(p, domain_resolver)
            && let Some(cb_prop) =
                render_param_callback_contract_prop(&cb, refined_aliases, domain_resolver, render_ctx)
        {
            hyps.push(format!("(h_cb_{} : {})", pname_raw, cb_prop));
        }
    }
    for (ridx, req) in f.requires.iter().enumerate() {
        hyps.push(format!(
            "(h_req_{} : {})",
            ridx,
            render_lean_expr_with_ctx(req, true, render_ctx)
        ));
    }

    let mut binder_parts: Vec<String> = all_binders.to_vec();
    binder_parts.extend(hyps);
    let binder_str = binder_parts.join(" ");

    let callee_lean_names: Vec<String> = used_pure_callees
        .iter()
        .filter_map(|k| pure_callees.get(k).map(|ci| ci.lean_name.clone()))
        .collect();
    let const_names = collect_used_const_lean_names(
        f,
        None,
        domain_resolver,
        scalar_int_consts,
        const_deps,
    );

    // 1. Invariant preservation theorem (`Inv(s_in) ∧ Pre(s_in, a) → Inv(s_out)`).
    match &state_kind {
        InoutStateKind::Record {
            lean_name,
            has_inv: true,
            ..
        } => {
            let obl_id = format!("{}::inout_inv", fn_key);
            let thm_name = format!("taut_obl_{}_inv", raw_stem);
            let goal = format!("{}.inv ({}).1", lean_name, call_app);
            let statement = format!("theorem {} {} : {}", thm_name, binder_str, goal);
            let stmt_sha = sha256_hex(&statement);
            let proof = build_inout_tactic_proof(
                &call_app,
                fname,
                &inv_names,
                &const_names,
                &callee_lean_names,
                false,
                uses_slice_set,
            );
            lean.push_str(&format!(
                "-- Taut Obligation: {} [inout_inv] sha256={}\n{} := {}\n\n",
                obl_id,
                &stmt_sha[..16],
                statement,
                proof
            ));
            obligations.push(Lean4ObligationEntry {
                obligation_id: obl_id,
                fn_name: f.name.clone(),
                kind: "inout_inv".to_string(),
                lean_theorem_name: thm_name,
                lean_statement: statement,
                statement_sha256: stmt_sha,
            });
        }
        InoutStateKind::Scalar { domain, .. } => {
            let out_var = fresh_out_ident(&sanitize_lean_ident_raw(&inout_param.name), &param_names);
            let mut inv_parts = Vec::new();
            if let Some(ap) = render_domain_alias_prop(domain, &inout_param.name, &out_var, render_ctx)
            {
                inv_parts.push(ap);
            }
            if let Some(pred) = &inout_param.predicate {
                inv_parts.push(render_param_inline_ref_prop(
                    domain,
                    pred,
                    &inout_param.name,
                    &out_var,
                    render_ctx,
                ));
            }
            if !inv_parts.is_empty() {
                let obl_id = format!("{}::inout_inv", fn_key);
                let thm_name = format!("taut_obl_{}_inv", raw_stem);
                let goal = format!(
                    "(let {} := ({}).1; {})",
                    out_var,
                    call_app,
                    inv_parts.join(" ∧ ")
                );
                let statement = format!("theorem {} {} : {}", thm_name, binder_str, goal);
                let stmt_sha = sha256_hex(&statement);
                let proof = build_inout_tactic_proof(
                    &call_app,
                    fname,
                    &inv_names,
                    &const_names,
                    &callee_lean_names,
                    false,
                    uses_slice_set,
                );
                lean.push_str(&format!(
                    "-- Taut Obligation: {} [inout_inv] sha256={}\n{} := {}\n\n",
                    obl_id,
                    &stmt_sha[..16],
                    statement,
                    proof
                ));
                obligations.push(Lean4ObligationEntry {
                    obligation_id: obl_id,
                    fn_name: f.name.clone(),
                    kind: "inout_inv".to_string(),
                    lean_theorem_name: thm_name,
                    lean_statement: statement,
                    statement_sha256: stmt_sha,
                });
            }
        }
        _ => {}
    }

    // 2. Automatic frame / unmodified-field preservation theorem for `record` `inout` params.
    if let InoutStateKind::Record { decl, .. } = &state_kind
        && !whole_state_assigned
    {
        let untouched: Vec<String> = decl
            .fields
            .iter()
            .filter(|fld| !mutated_fields.contains(&fld.name))
            .map(|fld| {
                let fl = sanitize_lean_ident(&fld.name);
                format!("(({}).1.{} = {}.{})", call_app, fl, state_lean, fl)
            })
            .collect();
        if !untouched.is_empty() {
            let obl_id = format!("{}::inout_frame", fn_key);
            let thm_name = format!("taut_obl_{}_frame", raw_stem);
            let goal = if untouched.len() == 1 {
                untouched[0].clone()
            } else {
                format!("({})", untouched.join(" ∧ "))
            };
            let statement = format!("theorem {} {} : {}", thm_name, binder_str, goal);
            let stmt_sha = sha256_hex(&statement);
            let proof = build_inout_tactic_proof(
                &call_app,
                fname,
                &inv_names,
                &const_names,
                &callee_lean_names,
                true,
                false,
            );
            lean.push_str(&format!(
                "-- Taut Obligation: {} [inout_frame] sha256={}\n{} := {}\n\n",
                obl_id,
                &stmt_sha[..16],
                statement,
                proof
            ));
            obligations.push(Lean4ObligationEntry {
                obligation_id: obl_id,
                fn_name: f.name.clone(),
                kind: "inout_frame".to_string(),
                lean_theorem_name: thm_name,
                lean_statement: statement,
                statement_sha256: stmt_sha,
            });
        }
    }

    // 3. Postcondition obligations (`ensures_0`, `ensures_1`, ...).
    let out_var = fresh_out_ident(&sanitize_lean_ident_raw(&inout_param.name), &param_names);
    let mut post_local_types = build_fn_post_local_types(
        f,
        record_field_types,
        emitted_repr_tag_fns,
        Some(render_ctx.fn_ret_types),
    );
    if let Some(st_short) = short_named_type(&inout_param.ty) {
        post_local_types.insert(out_var.clone(), st_short);
    } else if let InoutStateKind::Record { short_name, .. } = &state_kind {
        post_local_types.insert(out_var.clone(), short_name.clone());
    }
    let post_render_ctx = LeanRenderCtx {
        local_types: &post_local_types,
        ..*render_ctx
    };

    for (eidx, ens) in f.ensures.iter().enumerate() {
        let rew = rewrite_ensures_for_inout_lean(ens, &inout_param.name, &out_var);
        let mentions_out = expr_mentions_ident(&rew, &out_var);
        let mentions_res = expr_mentions_ident(&rew, "result");
        let raw_goal = render_lean_expr_with_ctx(&rew, true, &post_render_ctx);
        let goal = match (mentions_out, mentions_res) {
            (true, true) => format!(
                "(let {} := ({}).1; let result := ({}).2; {})",
                out_var, call_app, call_app, raw_goal
            ),
            (true, false) => format!("(let {} := ({}).1; {})", out_var, call_app, raw_goal),
            (false, true) => format!("(let result := ({}).2; {})", call_app, raw_goal),
            (false, false) => raw_goal,
        };
        let obl_id = format!("{}::ensures_{}", fn_key, eidx);
        let thm_name = format!("taut_obl_{}_ensures_{}", raw_stem, eidx);
        let statement = format!("theorem {} {} : {}", thm_name, binder_str, goal);
        let stmt_sha = sha256_hex(&statement);
        let ens_consts = collect_used_const_lean_names(
            f,
            Some(ens),
            domain_resolver,
            scalar_int_consts,
            const_deps,
        );
        let proof = build_inout_tactic_proof(
            &call_app,
            fname,
            &inv_names,
            &ens_consts,
            &callee_lean_names,
            false,
            uses_slice_set,
        );
        lean.push_str(&format!(
            "-- Taut Obligation: {} [ensures] sha256={}\n{} := {}\n\n",
            obl_id,
            &stmt_sha[..16],
            statement,
            proof
        ));
        obligations.push(Lean4ObligationEntry {
            obligation_id: obl_id,
            fn_name: f.name.clone(),
            kind: "ensures".to_string(),
            lean_theorem_name: thm_name,
            lean_statement: statement,
            statement_sha256: stmt_sha,
        });
    }

    Ok(())
}

/// Public helper to inspect single-`inout` Lean 4 projection eligibility for a named function
/// or `Type_method` in `program` (returning exact fail-closed `InoutRejectReason` when ineligible).
pub fn check_single_inout_lean_eligibility(
    program: &Program,
    fn_name: &str,
) -> Result<(), InoutRejectReason> {
    let is_imported_std_fid = |fid: u32| -> bool {
        program.source_files.get(fid as usize).is_some_and(|sf| {
            let norm = sf.replace('\\', "/");
            norm.starts_with("std/") || norm.contains("/std/")
        }) && program.source_files.len() > 1
            && fid != 0
    };
    let exported_l3 = BTreeSet::new();
    let (fn_entries, overloaded_names) =
        super::pkg_export::collect_package_export_fns(program, &exported_l3, &is_imported_std_fid);
    let target = fn_entries
        .iter()
        .find(|e| e.key == fn_name || e.decl.name == fn_name)
        .ok_or_else(|| {
            InoutRejectReason::UnsupportedFnModifier("not collected for Lean 4 export")
        })?;
    let refined_aliases = super::build_refined_alias_map(program);
    let domain_resolver = TypeDomainResolver::from_program(program);
    let distinct_types = super::build_distinct_type_set(program);
    let layout = LayoutEngine::from_program(program);
    let mut records_by_name: BTreeMap<String, &RecordDecl> = BTreeMap::new();
    let mut known_globals: BTreeSet<String> = BTreeSet::new();
    for d in &distinct_types {
        known_globals.insert(d.clone());
    }
    let mut known_consts: BTreeSet<String> = BTreeSet::new();
    for it in &program.items {
        match it {
            Item::Record(rec) => {
                let short = rec.name.rsplit('.').next().unwrap_or(rec.name.as_str());
                records_by_name.insert(rec.name.clone(), rec);
                records_by_name.entry(short.to_string()).or_insert(rec);
            }
            Item::Enum(en) => {
                known_globals.insert(en.name.clone());
                for v in &en.variants {
                    known_globals.insert(v.name.clone());
                    known_globals.insert(format!("{}.{}", en.name, v.name));
                }
            }
            Item::Const(c) if !c.is_mutable_static() => {
                let short = c.name.rsplit('.').next().unwrap_or(c.name.as_str());
                known_globals.insert(c.name.clone());
                known_globals.insert(short.to_string());
                known_consts.insert(short.to_string());
            }
            _ => {}
        }
    }
    let fn_keys: Vec<String> = fn_entries.iter().map(|e| e.key.clone()).collect();
    let fn_index: BTreeMap<String, usize> = fn_keys
        .iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), i))
        .collect();
    let repr_tag_fns = super::pkg_export::build_repr_tag_fn_map(program, &fn_keys);
    let repr_from_tag_fns = super::pkg_export::build_repr_from_tag_fn_map(program, &fn_keys);
    let lifted_method_fns = super::pkg_export::build_lifted_method_fn_map(program, &fn_keys);
    let record_field_types = super::pkg_export::build_record_field_type_map(program);
    let fn_ret_types = super::pkg_export::build_fn_ret_type_map(program);
    let enum_variant_sets = super::pkg_export::build_enum_variant_sets(program);
    let inferred_pure = crate::purity::infer_private_pure_fns(program);
    let can_emit_def: Vec<bool> = fn_entries
        .iter()
        .map(|e| {
            (e.decl.is_pure || inferred_pure.contains(&e.decl.name))
                && e.decl.params.iter().all(|p| !p.is_inout)
                && super::is_simple_pure_body(&e.decl.body)
        })
        .collect();
    let f = &target.decl;
    let fn_local_types = build_fn_local_types(
        f,
        &record_field_types,
        &repr_tag_fns,
        Some(&fn_ret_types),
    );
    let ret_enum_hint = super::pkg_export::extract_ret_enum_hint(f.ret_ty.as_ref(), &enum_variant_sets);
    let render_ctx = LeanRenderCtx {
        overloaded: &overloaded_names,
        distinct_types: &distinct_types,
        layout: Some(&layout),
        local_types: &fn_local_types,
        record_field_types: &record_field_types,
        fn_ret_types: &fn_ret_types,
        repr_tag_fns: &repr_tag_fns,
        repr_from_tag_fns: &repr_from_tag_fns,
        lifted_method_fns: &lifted_method_fns,
        enum_variant_sets: &enum_variant_sets,
        ret_enum_hint: ret_enum_hint.as_deref(),
        known_consts: &known_consts,
    };
    let dctx = CallDepCtx {
        known_globals: &known_globals,
        overloaded: &overloaded_names,
        layout: Some(&layout),
        local_types: &fn_local_types,
        record_field_types: &record_field_types,
        repr_tag_fns: &repr_tag_fns,
        repr_from_tag_fns: &repr_from_tag_fns,
        lifted_method_fns: &lifted_method_fns,
    };
    let mut tmp_lean = String::new();
    let mut tmp_obls = Vec::new();
    let binders: Vec<String> = f
        .params
        .iter()
        .map(|p| {
            format!(
                "({} : {})",
                sanitize_lean_ident(&p.name),
                render_lean_type_erased(&p.ty, &refined_aliases)
            )
        })
        .collect();
    try_emit_single_inout_projection(
        f,
        &target.key,
        &sanitize_lean_ident(&target.key),
        &binders,
        &records_by_name,
        &refined_aliases,
        &domain_resolver,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &fn_index,
        &can_emit_def,
        &render_ctx,
        &dctx,
        &record_field_types,
        &repr_tag_fns,
        &mut tmp_lean,
        &mut tmp_obls,
    )
}
