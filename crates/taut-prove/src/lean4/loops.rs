//! Hoare-Logic Loop-Invariant Verification Condition Export & 0-`sorry` Lean 4 Proof Synthesis (D-38).
//!
//! For functions containing `while cond invariant I [decreases D] { body }`, synthesizes
//! three canonical machine-checkable Lean 4 theorems with ZERO `sorry`:
//!   1. `taut_obl_<fn>_loop<idx>_init`: Precondition ∧ initial bindings → `I ∧ (D ≥ 0)`
//!   2. `taut_obl_<fn>_loop<idx>_pres`: Precondition ∧ `I ∧ cond` → symbolic path VCs
//!      (`I' ∧ 0 ≤ D' < D` on normal paths; `ensures[result := ret]` on early-return paths)
//!   3. `taut_obl_<fn>_ensures_<eidx>`: Precondition ∧ `I ∧ ¬cond` → postcondition on tail return

use super::{
    Lean4ObligationEntry, LeanRenderCtx, RefinedAliasMap, TypeDomainResolver, expr_mentions_ident,
    render_domain_alias_prop, render_domain_elem_prop, render_lean_expr_with_ctx,
    render_lean_type_erased, render_param_inline_ref_prop, sanitize_lean_ident,
    sanitize_lean_ident_raw, sha256_hex,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

const MAX_SYM_PATHS: usize = 16;

#[derive(Debug, Clone)]
struct ElemRefinement {
    param_name: String,
    hyp_name: String,
    pred_on_elem: Expr,
}

#[derive(Debug, Clone)]
pub(super) struct SymPath {
    pub(super) conds: Vec<Expr>,
    pub(super) env: BTreeMap<String, Expr>,
    pub(super) reads: Vec<(String, Expr)>,
    pub(super) early_ret: Option<Expr>,
}

/// Attempts to emit Hoare-logic loop-invariant Lean 4 theorems (init, preservation/decreases,
/// and exit postconditions) for a function containing a single top-level `while` loop with
/// explicit, caller-supplied, or soundly inferred invariants. Returns `true` if loop VCs
/// (including postconditions) were emitted.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_emit_loop_invariant_theorems(
    f: &FnDecl,
    fn_key: &str,
    fname: &str,
    is_pure: bool,
    all_binders: &[String],
    refined_aliases: &RefinedAliasMap,
    domain_resolver: &TypeDomainResolver,
    scalar_int_consts: &BTreeMap<String, i64>,
    const_deps: &BTreeMap<String, BTreeSet<String>>,
    pure_callees: &BTreeMap<String, super::synth::PureCalleeInfo<'_>>,
    extra_loop_invariants: &BTreeMap<NodeId, Vec<Expr>>,
    render_ctx: &LeanRenderCtx<'_>,
    loop_dctx: &super::deps::CallDepCtx<'_>,
    fn_index: &BTreeMap<String, usize>,
    can_emit_def: &[bool],
    lean: &mut String,
    obligations: &mut Vec<Lean4ObligationEntry>,
) -> bool {
    // Locate top-level `while` statement (explicitly annotated OR single unannotated loop in a
    // pure function with `ensures` whose invariants can be supplied or soundly inferred).
    let mut while_indices: Vec<usize> = Vec::new();
    for (idx, st) in f.body.stmts.iter().enumerate() {
        if matches!(st, Stmt::While { .. }) {
            while_indices.push(idx);
        }
    }
    if while_indices.len() != 1 {
        return false;
    }
    let w_idx = while_indices[0];
    let Stmt::While {
        cond,
        invariants: explicit_invariants,
        decreases: explicit_decreases,
        body,
        ..
    } = &f.body.stmts[w_idx]
    else {
        return false;
    };
    let supplied_invs: Option<&[Expr]> = if cond.id != NodeId::DUMMY {
        extra_loop_invariants
            .get(&cond.id)
            .filter(|v| !v.is_empty())
            .map(Vec::as_slice)
    } else {
        None
    };
    let needs_infer = explicit_invariants.is_empty() && supplied_invs.is_none();
    if needs_infer && (!is_pure || f.ensures.is_empty()) {
        return false;
    }

    let skip_with_comment = |lean: &mut String, reason: &str| -> bool {
        if !explicit_invariants.is_empty() {
            lean.push_str(&format!(
                "-- Loop-invariant VC for `{}` skipped fail-closed ({}; verified by Taut L0/L1)\n\n",
                f.name, reason
            ));
        }
        false
    };

    // Bail out cleanly on unsupported invariant or body features (quantifiers, nested loops,
    // floats, `unsafe`, raw-pointer/FFI ops such as `MutPtr.of`, or `extern "C"` calls — DEF-223).
    if explicit_invariants
        .iter()
        .any(expr_has_unsupported_loop_feature)
        || supplied_invs.is_some_and(|v| v.iter().any(expr_has_unsupported_loop_feature))
        || expr_has_unsupported_loop_feature(cond)
        || explicit_decreases
            .as_deref()
            .is_some_and(expr_has_unsupported_loop_feature)
        || f.ensures.iter().any(expr_has_unsupported_loop_feature)
        || !block_is_supported_loop_body(body)
    {
        return skip_with_comment(
            lean,
            "loop body/contracts reference unmodeled FFI/raw-pointer/unsafe/imperative operation",
        );
    }

    // Collect pre-loop bindings (must all be simple `let`/`var` bindings).
    let mut pre_bindings: Vec<(String, Expr, bool, String)> = Vec::new();
    for st in &f.body.stmts[..w_idx] {
        match st {
            Stmt::Let {
                name,
                ty,
                value,
                is_mut,
                ..
            } => {
                if expr_has_unsupported_loop_feature(value) {
                    return skip_with_comment(
                        lean,
                        "pre-loop binding references unmodeled FFI/raw-pointer/unsafe operation",
                    );
                }
                let lty = ty
                    .as_ref()
                    .map(|t| render_lean_type_erased(t, refined_aliases))
                    .unwrap_or_else(|| infer_simple_lean_ty(value));
                pre_bindings.push((name.clone(), value.clone(), *is_mut, lty));
            }
            Stmt::Assert { .. } | Stmt::Ghost { .. } => {}
            _ => return false,
        }
    }

    // Collect post-loop return expression (straight-line tail or return, no post-loop mutation).
    let mut post_env: BTreeMap<String, Expr> = BTreeMap::new();
    let mut tail_expr: Option<Expr> = None;
    for st in &f.body.stmts[w_idx + 1..] {
        match st {
            Stmt::Let { name, value, .. } => {
                if expr_has_unsupported_loop_feature(value) {
                    return skip_with_comment(
                        lean,
                        "post-loop binding references unmodeled FFI/raw-pointer/unsafe operation",
                    );
                }
                post_env.insert(name.clone(), subst_expr_map(value, &post_env));
            }
            Stmt::Return { value: Some(v), .. } => {
                if expr_has_unsupported_loop_feature(v) {
                    return skip_with_comment(
                        lean,
                        "post-loop return references unmodeled FFI/raw-pointer/unsafe operation",
                    );
                }
                tail_expr = Some(subst_expr_map(v, &post_env));
                break;
            }
            Stmt::Assert { .. } | Stmt::Ghost { .. } => {}
            _ => return false,
        }
    }
    if tail_expr.is_none()
        && let Some(t) = &f.body.tail
    {
        if expr_has_unsupported_loop_feature(t) {
            return skip_with_comment(
                lean,
                "post-loop tail references unmodeled FFI/raw-pointer/unsafe operation",
            );
        }
        tail_expr = Some(subst_expr_map(t, &post_env));
    }

    // Detect variables mutated inside loop body + array element writes.
    let mut mutated_vars: BTreeSet<String> = BTreeSet::new();
    let mut mutated_arrays: BTreeSet<String> = BTreeSet::new();
    collect_loop_mutations(body, &mut mutated_vars, &mut mutated_arrays);

    // Explore all symbolic execution paths through the loop body before resolving invariants so
    // unannotated pure loops (`30_loop`) can infer exact affine/counting invariants from `paths`.
    let mut init_sym_env: BTreeMap<String, Expr> = BTreeMap::new();
    for (name, _, _, _) in &pre_bindings {
        init_sym_env.insert(
            name.clone(),
            Expr::new(ExprKind::Ident(name.clone()), Span::new(0, 0, 0, 0)),
        );
    }
    let start_path = SymPath {
        conds: Vec::new(),
        env: init_sym_env,
        reads: Vec::new(),
        early_ret: None,
    };
    let Some(paths) = explore_block_paths(body, vec![start_path]) else {
        return false;
    };
    if paths.is_empty() || paths.len() > MAX_SYM_PATHS {
        return false;
    }

    let (invariants_owned, decreases_owned): (Vec<Expr>, Option<Expr>) =
        if !explicit_invariants.is_empty() {
            (
                explicit_invariants.to_vec(),
                explicit_decreases.as_deref().cloned(),
            )
        } else if let Some(sup) = supplied_invs {
            (sup.to_vec(), explicit_decreases.as_deref().cloned())
        } else {
            let Some((inferred_invs, inferred_dec)) = super::loop_infer::infer_simple_loop_invariants(
                f,
                cond,
                &pre_bindings,
                &mutated_vars,
                &paths,
                domain_resolver,
                scalar_int_consts,
            ) else {
                return false;
            };
            let dec = explicit_decreases.as_deref().cloned().or(inferred_dec);
            (inferred_invs, dec)
        };
    let invariants: &[Expr] = &invariants_owned;
    let decreases: Option<&Expr> = decreases_owned.as_ref();

    // If an array has element writes (e.g. `xs[lo] = v`), ensure invariants/ensures do not read
    // its elements (only `len(xs)` is preserved across in-place swaps like Dutch National Flag).
    for arr in &mutated_arrays {
        if invariants.iter().any(|e| expr_indexes_ident(e, arr))
            || f.ensures.iter().any(|e| expr_indexes_ident(e, arr))
        {
            return false;
        }
    }

    // Fail-closed identifier/dependency closure check (DEF-223): every expression that will be
    // rendered into `loop0_init`, `loop0_pres`, or `ensures_*` MUST reference ONLY declared
    // params, loop locals, emitted scalar constants/globals, or emitted Lean 4 `def`s — never
    // undeclared `extern "C"` functions, `MutPtr.of`, `static var`s, or skipped helpers!
    {
        let param_locals: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        let mut loop_locals = param_locals.clone();
        for (name, _, _, _) in &pre_bindings {
            loop_locals.insert(name.clone());
        }
        let mut ens_locals = loop_locals.clone();
        ens_locals.insert("result".to_string());
        let mut deps = BTreeSet::new();
        let check_expr = |e: &Expr, locs: &BTreeSet<String>, deps: &mut BTreeSet<String>| -> bool {
            super::deps::collect_expr_call_deps(e, loop_dctx, locs, deps)
        };
        let mut closed = f.requires.iter().all(|r| check_expr(r, &param_locals, &mut deps))
            && check_expr(cond, &loop_locals, &mut deps)
            && invariants.iter().all(|inv| check_expr(inv, &loop_locals, &mut deps))
            && decreases.is_none_or(|d| check_expr(d, &loop_locals, &mut deps))
            && tail_expr.as_ref().is_none_or(|t| check_expr(t, &loop_locals, &mut deps))
            && f.ensures.iter().all(|e| check_expr(e, &ens_locals, &mut deps));
        if closed {
            let mut pre_locs = param_locals.clone();
            for (name, val, _, _) in &pre_bindings {
                if !check_expr(val, &pre_locs, &mut deps) {
                    closed = false;
                    break;
                }
                pre_locs.insert(name.clone());
            }
        }
        if closed {
            'path_chk: for path in &paths {
                for pc in &path.conds {
                    if !check_expr(pc, &loop_locals, &mut deps) {
                        closed = false;
                        break 'path_chk;
                    }
                }
                for ev in path.env.values() {
                    if !check_expr(ev, &loop_locals, &mut deps) {
                        closed = false;
                        break 'path_chk;
                    }
                }
                if let Some(er) = &path.early_ret
                    && !check_expr(er, &loop_locals, &mut deps)
                {
                    closed = false;
                    break 'path_chk;
                }
            }
        }
        let callees_emitted = deps
            .iter()
            .all(|dep| fn_index.get(dep).is_some_and(|&di| can_emit_def[di]));
        if !closed || !callees_emitted {
            return skip_with_comment(
                lean,
                "loop VC references unexported callee, extern fn, or raw-pointer helper",
            );
        }
    }

    // Build base function hypotheses (param refinements, refined aliases, callback contracts,
    // `requires`, and element-wise refinements for `List[RefinedAlias]` parameters).
    let mut base_hyps: Vec<String> = Vec::new();
    let mut elem_refs: Vec<ElemRefinement> = Vec::new();
    let mut list_params: Vec<String> = Vec::new();
    for p in &f.params {
        let pname = sanitize_lean_ident(&p.name);
        let pname_raw = sanitize_lean_ident_raw(&p.name);
        let pdom = domain_resolver.resolve(&p.ty);
        let is_seq_param = matches!(&pdom.base_ty, TypeExpr::Array { .. })
            || matches!(
                &pdom.base_ty,
                TypeExpr::Named { name, args, .. }
                    if args.len() == 1
                        && matches!(
                            name.rsplit('.').next().unwrap_or(name.as_str()),
                            "List" | "Span" | "MutSpan"
                        )
            );
        if is_seq_param {
            list_params.push(pname.clone());
        }
        if let Some(alias_prop) =
            render_domain_alias_prop(&pdom, &p.name, &pname, render_ctx)
        {
            base_hyps.push(format!("(h_alias_{} : {})", pname_raw, alias_prop));
        }
        if let Some(ed) = pdom.elem_domain.as_deref()
            && let Some(elem_prop) =
                render_domain_elem_prop(ed, &p.name, "k_idx", render_ctx)
        {
            let hyp_name = format!("h_elem_{}", pname_raw);
            base_hyps.push(format!(
                "({} : ∀ (k_idx : Int), (0 ≤ k_idx ∧ k_idx < (Int.ofNat ({}).length)) → {})",
                hyp_name, pname, elem_prop
            ));
            let combined = if ed.refinements.is_empty() {
                Expr::new(ExprKind::Bool(true), Span::new(0, 0, 0, 0))
            } else {
                conjoin_exprs(&ed.refinements)
            };
            elem_refs.push(ElemRefinement {
                param_name: p.name.clone(),
                hyp_name,
                pred_on_elem: combined,
            });
        }
        if let Some(pred) = &p.predicate {
            let ref_prop =
                render_param_inline_ref_prop(&pdom, pred, &p.name, &pname, render_ctx);
            base_hyps.push(format!("(h_ref_{} : {})", pname_raw, ref_prop));
        }
        if let Some(cb) = super::pure_norm::resolve_param_fn_callback(p, domain_resolver)
            && let Some(cb_prop) = super::pure_norm::render_param_callback_contract_prop(
                &cb,
                refined_aliases,
                domain_resolver,
                render_ctx,
            )
        {
            base_hyps.push(format!("(h_cb_{} : {})", pname_raw, cb_prop));
        }
    }
    let mut req_helpers: Vec<String> = Vec::new();
    for (ridx, req) in f.requires.iter().enumerate() {
        base_hyps.push(format!(
            "(h_req_{} : {})",
            ridx,
            render_lean_expr_with_ctx(req, true, render_ctx)
        ));
        if !pure_callees.is_empty() {
            let _ = super::synth_transitive::inline_pure_callees_expr(
                req,
                pure_callees,
                render_ctx.distinct_types,
                0,
                &mut req_helpers,
            );
        }
    }
    let mut used_const_set: BTreeSet<String> = super::pure_norm::collect_used_const_lean_names(
        f,
        None,
        domain_resolver,
        scalar_int_consts,
        const_deps,
    )
    .into_iter()
    .collect();
    for ens in &f.ensures {
        for c in super::pure_norm::collect_used_const_lean_names(
            f,
            Some(ens),
            domain_resolver,
            scalar_int_consts,
            const_deps,
        ) {
            used_const_set.insert(c);
        }
    }
    let used_consts: Vec<String> = used_const_set.into_iter().collect();

    // Identify bilinear invariant products `a * b` (both non-constant) for monotonicity hints.
    let bilinear_prods = collect_bilinear_products(invariants);

    // Build pre-loop substitution map for the initiation theorem.
    let mut pre_init_env: BTreeMap<String, Expr> = BTreeMap::new();
    let mut pre_reads: Vec<(String, Expr)> = Vec::new();
    for (name, val, _, _) in &pre_bindings {
        let subst_v = subst_expr_map(val, &pre_init_env);
        collect_array_reads(&subst_v, &mut pre_reads);
        pre_init_env.insert(name.clone(), subst_v);
    }

    // -------------------------------------------------------------------------
    // VC 1: Loop Initiation (`taut_obl_<fn>_loop0_init`)
    // -------------------------------------------------------------------------
    let mut init_goals: Vec<Expr> = invariants
        .iter()
        .map(|inv| subst_expr_map(inv, &pre_init_env))
        .collect();
    if let Some(dec) = decreases.as_deref() {
        let dec_init = subst_expr_map(dec, &pre_init_env);
        init_goals.push(mk_ge_zero(dec_init));
    }
    let init_goal_expr = conjoin_exprs(&init_goals);
    let init_goal_str = render_lean_expr_with_ctx(&init_goal_expr, true, render_ctx);
    let mut init_binders: Vec<String> = all_binders.to_vec();
    init_binders.extend(base_hyps.clone());

    let _ = fname;
    let fn_raw = sanitize_lean_ident_raw(fn_key);
    let init_thm_name = format!("taut_obl_{}_loop0_init", fn_raw);
    let init_obl_id = format!("{}::loop0_init", fn_key);
    let init_stmt = format!(
        "theorem {} {} : {}",
        init_thm_name,
        init_binders.join(" "),
        init_goal_str
    );
    let init_proof = build_vc_proof(
        &init_goal_expr,
        &list_params,
        &pre_reads,
        &elem_refs,
        &[],
        &[],
        &[],
        &BTreeMap::new(),
        &used_consts,
        &req_helpers,
        render_ctx,
    );
    let init_sha = sha256_hex(&init_stmt);
    lean.push_str(&format!(
        "-- Taut Loop-Invariant VC: {} [loop_init] sha256={}\n{} := {}\n\n",
        init_obl_id,
        &init_sha[..16],
        init_stmt,
        init_proof
    ));
    obligations.push(Lean4ObligationEntry {
        obligation_id: init_obl_id,
        fn_name: f.name.clone(),
        kind: "loop_init".to_string(),
        lean_theorem_name: init_thm_name,
        lean_statement: init_stmt,
        statement_sha256: init_sha,
    });

    // Build loop-state binders & invariant hypotheses shared by Preservation and Exit VCs.
    let mut state_binders: Vec<String> = all_binders.to_vec();
    let mut state_let_hyps: Vec<String> = Vec::new();
    let mut immut_env: BTreeMap<String, Expr> = BTreeMap::new();
    for (name, val, is_mut, lty) in &pre_bindings {
        let sname = sanitize_lean_ident(name);
        state_binders.push(format!("({} : {})", sname, lty));
        if !*is_mut && !mutated_vars.contains(name) {
            let rhs = subst_expr_map(val, &immut_env);
            state_let_hyps.push(format!(
                "(h_let_{} : {} = {})",
                sname,
                sname,
                render_lean_expr_with_ctx(&rhs, false, render_ctx)
            ));
            immut_env.insert(name.clone(), rhs);
        }
    }
    state_binders.extend(base_hyps.clone());
    state_binders.extend(state_let_hyps);

    let mut inv_hyps: Vec<(String, Expr)> = Vec::new();
    for (iidx, inv) in invariants.iter().enumerate() {
        let hname = format!("h_inv_{}", iidx);
        state_binders.push(format!(
            "({} : {})",
            hname,
            render_lean_expr_with_ctx(inv, true, render_ctx)
        ));
        inv_hyps.push((hname, inv.clone()));
    }

    // -------------------------------------------------------------------------
    // VC 2: Loop Preservation & Decreases (`taut_obl_<fn>_loop0_pres`)
    // -------------------------------------------------------------------------
    let mut pres_binders = state_binders.clone();
    pres_binders.push(format!(
        "(h_cond : {})",
        render_lean_expr_with_ctx(cond, true, render_ctx)
    ));

    let pres_post_locals = super::build_fn_post_local_types(
        f,
        render_ctx.record_field_types,
        render_ctx.repr_tag_fns,
        Some(render_ctx.fn_ret_types),
    );
    let pres_post_ctx = LeanRenderCtx {
        local_types: &pres_post_locals,
        ..*render_ctx
    };
    let mut path_goal_strs: Vec<String> = Vec::new();
    let mut path_proof_strs: Vec<String> = Vec::new();
    for (pidx, path) in paths.iter().enumerate() {
        let mut pgoals: Vec<Expr> = Vec::new();
        let mut early_ret_rendered: Option<String> = None;
        if let Some(ret_e) = &path.early_ret {
            if f.ensures.is_empty() {
                pgoals.push(Expr::new(ExprKind::Bool(true), Span::new(0, 0, 0, 0)));
            } else {
                let mut rm = BTreeMap::new();
                rm.insert("result".into(), ret_e.clone());
                for ens in &f.ensures {
                    pgoals.push(subst_expr_map(ens, &rm));
                }
                let raw_ens = conjoin_exprs(&f.ensures);
                early_ret_rendered = Some(format!(
                    "(let result := {}; {})",
                    render_lean_expr_with_ctx(ret_e, false, render_ctx),
                    render_lean_expr_with_ctx(&raw_ens, true, &pres_post_ctx)
                ));
            }
        } else {
            for inv in invariants {
                pgoals.push(subst_expr_map(inv, &path.env));
            }
            if let Some(dec) = decreases.as_deref() {
                let dec_after = subst_expr_map(dec, &path.env);
                pgoals.push(mk_ge_zero(dec_after.clone()));
                pgoals.push(Expr::new(
                    ExprKind::Binary {
                        op: BinOp::Lt,
                        left: Box::new(dec_after),
                        right: Box::new(dec.clone()),
                    },
                    Span::new(0, 0, 0, 0),
                ));
            }
        }
        let body_goal = conjoin_exprs(&pgoals);
        let has_early_let = early_ret_rendered.is_some();
        let mut wrapped_goal = early_ret_rendered
            .unwrap_or_else(|| render_lean_expr_with_ctx(&body_goal, true, render_ctx));
        for pc in path.conds.iter().rev() {
            wrapped_goal = format!(
                "({} → {})",
                render_lean_expr_with_ctx(pc, true, render_ctx),
                wrapped_goal
            );
        }
        path_goal_strs.push(wrapped_goal);

        let mut proof_lines: Vec<String> = Vec::new();
        let mut pc_names: Vec<(String, Expr)> = Vec::new();
        for (cidx, pc) in path.conds.iter().enumerate() {
            let hpc = format!("h_pc_{}_{}", pidx, cidx);
            proof_lines.push(format!("  intro {}", hpc));
            pc_names.push((hpc, pc.clone()));
        }
        if has_early_let {
            proof_lines.push("  dsimp only".to_string());
        }
        let inner = build_vc_proof_body(
            &body_goal,
            &list_params,
            &path.reads,
            &elem_refs,
            &inv_hyps,
            &pc_names,
            &bilinear_prods,
            &path.env,
            &used_consts,
            &req_helpers,
            render_ctx,
            "  ",
        );
        proof_lines.push(inner);
        path_proof_strs.push(format!("(by\n{})", proof_lines.join("\n")));
    }

    let pres_goal_str = path_goal_strs.join(" ∧ ");
    let pres_thm_name = format!("taut_obl_{}_loop0_pres", fn_raw);
    let pres_obl_id = format!("{}::loop0_pres", fn_key);
    let pres_stmt = format!(
        "theorem {} {} : {}",
        pres_thm_name,
        pres_binders.join(" "),
        pres_goal_str
    );
    let pres_proof = if path_proof_strs.len() == 1 {
        format!(
            "by\n  exact {}",
            path_proof_strs[0]
        )
    } else {
        format!("by\n  refine ⟨{}⟩", path_proof_strs.join(",\n    "))
    };
    let pres_sha = sha256_hex(&pres_stmt);
    lean.push_str(&format!(
        "-- Taut Loop-Invariant VC: {} [loop_pres] sha256={}\n{} := {}\n\n",
        pres_obl_id,
        &pres_sha[..16],
        pres_stmt,
        pres_proof
    ));
    obligations.push(Lean4ObligationEntry {
        obligation_id: pres_obl_id,
        fn_name: f.name.clone(),
        kind: "loop_pres".to_string(),
        lean_theorem_name: pres_thm_name,
        lean_statement: pres_stmt,
        statement_sha256: pres_sha,
    });

    // -------------------------------------------------------------------------
    // VC 3: Loop Exit Postconditions (`taut_obl_<fn>_ensures_<eidx>`)
    // -------------------------------------------------------------------------
    if let Some(ret_tail) = tail_expr {
        let mut exit_binders = state_binders;
        exit_binders.push(format!(
            "(h_exit : ¬ {})",
            render_lean_expr_with_ctx(cond, true, render_ctx)
        ));
        let mut exit_reads: Vec<(String, Expr)> = Vec::new();
        collect_array_reads(&ret_tail, &mut exit_reads);

        let post_locals = super::build_fn_post_local_types(
            f,
            render_ctx.record_field_types,
            render_ctx.repr_tag_fns,
            Some(render_ctx.fn_ret_types),
        );
        let post_render_ctx = LeanRenderCtx {
            local_types: &post_locals,
            ..*render_ctx
        };
        for (eidx, ens) in f.ensures.iter().enumerate() {
            let mut rm = BTreeMap::new();
            rm.insert("result".into(), ret_tail.clone());
            let ens_subst = simplify_tuple_projs(subst_expr_map(ens, &rm));
            let obl_id = format!("{}::ensures_{}", fn_key, eidx);
            let thm_name = format!("taut_obl_{}_ensures_{}", fn_raw, eidx);
            let raw_goal = render_lean_expr_with_ctx(ens, true, &post_render_ctx);
            let goal = format!(
                "(let result := {}; {})",
                render_lean_expr_with_ctx(&ret_tail, false, render_ctx),
                raw_goal
            );
            let stmt = format!(
                "theorem {} {} : {}",
                thm_name,
                exit_binders.join(" "),
                goal
            );
            let mut exit_proof = String::from("by\n  dsimp only\n");
            exit_proof.push_str(&build_vc_proof_body(
                &ens_subst,
                &list_params,
                &exit_reads,
                &elem_refs,
                &inv_hyps,
                &[],
                &bilinear_prods,
                &BTreeMap::new(),
                &used_consts,
                &req_helpers,
                render_ctx,
                "  ",
            ));
            let stmt_sha = sha256_hex(&stmt);
            lean.push_str(&format!(
                "-- Taut Loop-Exit Obligation: {} [loop_exit] sha256={}\n{} := {}\n\n",
                obl_id,
                &stmt_sha[..16],
                stmt,
                exit_proof
            ));
            obligations.push(Lean4ObligationEntry {
                obligation_id: obl_id,
                fn_name: f.name.clone(),
                kind: "loop_exit".to_string(),
                lean_theorem_name: thm_name,
                lean_statement: stmt,
                statement_sha256: stmt_sha,
            });
        }
    }

    true
}

#[allow(clippy::too_many_arguments)]
fn build_vc_proof(
    goal: &Expr,
    list_params: &[String],
    reads: &[(String, Expr)],
    elem_refs: &[ElemRefinement],
    inv_hyps: &[(String, Expr)],
    pc_hyps: &[(String, Expr)],
    bilinear_prods: &[(String, String)],
    env: &BTreeMap<String, Expr>,
    used_consts: &[String],
    req_helpers: &[String],
    render_ctx: &LeanRenderCtx<'_>,
) -> String {
    let body = build_vc_proof_body(
        goal,
        list_params,
        reads,
        elem_refs,
        inv_hyps,
        pc_hyps,
        bilinear_prods,
        env,
        used_consts,
        req_helpers,
        render_ctx,
        "  ",
    );
    format!("by\n{}", body)
}

#[allow(clippy::too_many_arguments)]
fn build_vc_proof_body(
    goal: &Expr,
    list_params: &[String],
    reads: &[(String, Expr)],
    elem_refs: &[ElemRefinement],
    inv_hyps: &[(String, Expr)],
    pc_hyps: &[(String, Expr)],
    bilinear_prods: &[(String, String)],
    env: &BTreeMap<String, Expr>,
    used_consts: &[String],
    req_helpers: &[String],
    render_ctx: &LeanRenderCtx<'_>,
    indent: &str,
) -> String {
    let mut lines: Vec<String> = Vec::new();
    if !req_helpers.is_empty() {
        lines.push(format!(
            "{}try dsimp only [{}] at *",
            indent,
            req_helpers.join(", ")
        ));
        lines.push(format!(
            "{}try simp only [{}] at *",
            indent,
            super::pure_norm::LEAN_BOOL_PROP_SIMP
        ));
    }
    if !used_consts.is_empty() {
        lines.push(format!(
            "{}try dsimp only [{}] at *",
            indent,
            used_consts.join(", ")
        ));
    }

    // 0. Witness non-negativity of `Int.ofNat (xs).length` for every `List` parameter so `omega`
    //    never explores negative list-length counterexamples.
    for lp in list_params {
        lines.push(format!(
            "{}have _h_len_nn_{} : 0 ≤ (Int.ofNat ({}).length) := Int.natCast_nonneg ({}).length",
            indent, lp, lp, lp
        ));
    }

    // 1. Instantiate refined `List[Alias]` element predicates for every read `xs[idx]`.
    let mut seen_reads: BTreeSet<(String, String)> = BTreeSet::new();
    let mut eb_idx = 0usize;
    for (arr, idx_expr) in reads {
        if let Some(er) = elem_refs.iter().find(|r| &r.param_name == arr) {
            let idx_str = render_lean_expr_with_ctx(idx_expr, false, render_ctx);
            if seen_reads.insert((arr.clone(), idx_str.clone())) {
                let _ = &er.pred_on_elem;
                lines.push(format!(
                    "{}have h_eb_{} := {} ({}) (by omega)",
                    indent, eb_idx, er.hyp_name, idx_str
                ));
                eb_idx += 1;
            }
        }
    }

    // 2. Emit Euclidean modulo bounds (`0 ≤ a % b ∧ a % b < b`) for symbolic `%` expressions.
    let mut mods: Vec<(Expr, Expr)> = Vec::new();
    collect_symbolic_mods(goal, &mut mods);
    let mut seen_mods: BTreeSet<(String, String)> = BTreeSet::new();
    for (midx, (l, r)) in mods.iter().enumerate() {
        let ls = render_lean_expr_with_ctx(l, false, render_ctx);
        let rs = render_lean_expr_with_ctx(r, false, render_ctx);
        if seen_mods.insert((ls.clone(), rs.clone())) {
            lines.push(format!(
                "{}have h_mod_nn_{} : 0 ≤ ({} % {}) := Int.emod_nonneg ({}) (by omega)",
                indent, midx, ls, rs, ls
            ));
            lines.push(format!(
                "{}have h_mod_lt_{} : ({} % {}) < ({}) := Int.emod_lt_of_pos ({}) (by omega)",
                indent, midx, ls, rs, rs, ls
            ));
        }
    }

    // 3. Emit bilinear monotonicity + `(i + 1) * m = i * m + m` hints (e.g. `sum <= i * mx`).
    let mut bidx = 0usize;
    for (lhs_var, rhs_var) in bilinear_prods {
        if let (Some(lhs_next), Some(rhs_next)) = (env.get(lhs_var), env.get(rhs_var)) {
            let lv = sanitize_lean_ident(lhs_var);
            let rv = sanitize_lean_ident(rhs_var);
            let rns = render_lean_expr_with_ctx(rhs_next, false, render_ctx);
            let lns = render_lean_expr_with_ctx(lhs_next, false, render_ctx);
            if rns != rv {
                lines.push(format!(
                    "{}have h_bm_mono_{} : {} * {} ≤ {} * ({}) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)",
                    indent, bidx, lv, rv, lv, rns
                ));
            }
            if is_ident_plus_one(lhs_next, lhs_var) {
                lines.push(format!(
                    "{}have h_bm_step_{} : ({}) * ({}) = {} * ({}) + ({}) := by rw [Int.add_mul, Int.one_mul]",
                    indent, bidx, lns, rns, lv, rns, rns
                ));
            }
            bidx += 1;
        }
    }
    // 3b. At loop exit (empty `env`), rewrite bilinear product operands in the goal to match
    //     the loop invariant's bilinear product variables (e.g. `xs.length * mx` -> `i * mx`).
    if env.is_empty() && !bilinear_prods.is_empty() {
        let mut goal_muls: Vec<(Expr, Expr)> = Vec::new();
        collect_all_muls(goal, &mut goal_muls);
        let mut eq_idx = 0usize;
        for (gl, gr) in &goal_muls {
            let gls = render_lean_expr_with_ctx(gl, false, render_ctx);
            let grs = render_lean_expr_with_ctx(gr, false, render_ctx);
            for (lv, rv) in bilinear_prods {
                let lvs = sanitize_lean_ident(lv);
                let rvs = sanitize_lean_ident(rv);
                if grs == rvs && gls != lvs {
                    lines.push(format!(
                        "{}have h_beq_{} : ({}) = {} := by omega",
                        indent, eq_idx, gls, lvs
                    ));
                    lines.push(format!("{}rw [h_beq_{}]", indent, eq_idx));
                    eq_idx += 1;
                } else if gls == lvs && grs != rvs {
                    lines.push(format!(
                        "{}have h_beq_{} : ({}) = {} := by omega",
                        indent, eq_idx, grs, rvs
                    ));
                    lines.push(format!("{}rw [h_beq_{}]", indent, eq_idx));
                    eq_idx += 1;
                }
            }
        }
    }

    // 4. Recursively decompose conjunctions & implications and close every leaf cleanly.
    let close = emit_goal_tactic(goal, inv_hyps, pc_hyps, render_ctx, indent, 0);
    lines.push(close);
    lines.join("\n")
}

fn emit_goal_tactic(
    goal: &Expr,
    inv_hyps: &[(String, Expr)],
    pc_hyps: &[(String, Expr)],
    render_ctx: &LeanRenderCtx<'_>,
    indent: &str,
    depth: usize,
) -> String {
    match &goal.kind {
        ExprKind::Bool(true) => format!("{}trivial", indent),
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            if !expr_contains_implies(goal) && !expr_contains_index(goal) {
                return format!("{}omega", indent);
            }
            let sub_indent = format!("{}  ", indent);
            let l_tac = emit_goal_tactic(left, inv_hyps, pc_hyps, render_ctx, &sub_indent, depth + 1);
            let r_tac = emit_goal_tactic(right, inv_hyps, pc_hyps, render_ctx, &sub_indent, depth + 1);
            format!(
                "{}constructor\n{}·\n{}\n{}·\n{}",
                indent, indent, l_tac, indent, r_tac
            )
        }
        ExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            let hname = format!("h_imp_{}", depth);
            let mut next_pcs = pc_hyps.to_vec();
            next_pcs.push((hname.clone(), left.as_ref().clone()));
            let inner = emit_goal_tactic(right, inv_hyps, &next_pcs, render_ctx, indent, depth + 1);
            format!("{}intro {}\n{}", indent, hname, inner)
        }
        _ => {
            let goal_s = render_lean_expr_with_ctx(goal, true, render_ctx);
            // Direct match against a path condition or invariant hypothesis.
            for (hname, he) in pc_hyps.iter().chain(inv_hyps.iter()) {
                if render_lean_expr_with_ctx(he, true, render_ctx) == goal_s {
                    return format!("{}exact {}", indent, hname);
                }
            }
            // Match against an implication invariant `P_inv → Q_inv` whose indexed array matches
            // up to an `omega`-provable index equality (e.g. `vt13_lower_bound`: `lo = hi` at exit).
            if let Some((arr_g, idx_g)) = first_index_in_expr(goal) {
                for (hname, he) in inv_hyps {
                    if let ExprKind::Binary {
                        op: BinOp::Implies,
                        right: inv_rhs,
                        ..
                    } = &he.kind
                        && let Some((arr_h, idx_h)) = first_index_in_expr(inv_rhs)
                        && arr_g == arr_h
                    {
                        let ig = render_lean_expr_with_ctx(&idx_g, false, render_ctx);
                        let ih = render_lean_expr_with_ctx(&idx_h, false, render_ctx);
                        if ig == ih {
                            return format!(
                                "{}first | omega | exact {} (by omega)",
                                indent, hname
                            );
                        }
                        return format!(
                            "{}first | omega | (have h_ieq_{} : ({}) = ({}) := (by omega); rw [h_ieq_{}]; exact {} (by omega))",
                            indent, depth, ig, ih, depth, hname
                        );
                    }
                }
            }
            format!("{}omega", indent)
        }
    }
}

fn explore_block_paths(block: &Block, mut paths: Vec<SymPath>) -> Option<Vec<SymPath>> {
    for st in &block.stmts {
        paths = explore_stmt_paths(st, paths)?;
        if paths.len() > MAX_SYM_PATHS {
            return None;
        }
    }
    if let Some(tail) = &block.tail {
        paths = explore_expr_stmt_paths(tail, paths)?;
        if paths.len() > MAX_SYM_PATHS {
            return None;
        }
    }
    Some(paths)
}

fn explore_stmt_paths(st: &Stmt, paths: Vec<SymPath>) -> Option<Vec<SymPath>> {
    match st {
        Stmt::Let { name, value, .. } => {
            let mut out = Vec::with_capacity(paths.len());
            for mut p in paths {
                if p.early_ret.is_none() {
                    let v = subst_expr_map(value, &p.env);
                    collect_array_reads(&v, &mut p.reads);
                    p.env.insert(name.clone(), v);
                }
                out.push(p);
            }
            Some(out)
        }
        Stmt::Assign {
            target, op, value, ..
        } => {
            let mut out = Vec::with_capacity(paths.len());
            for mut p in paths {
                if p.early_ret.is_none() {
                    let rhs = subst_expr_map(value, &p.env);
                    collect_array_reads(&rhs, &mut p.reads);
                    match &target.kind {
                        ExprKind::Ident(vname) => {
                            let cur = p
                                .env
                                .get(vname)
                                .cloned()
                                .unwrap_or_else(|| Expr::new(ExprKind::Ident(vname.clone()), Span::new(0, 0, 0, 0)));
                            let next = match op {
                                AssignOp::Set => rhs,
                                AssignOp::AddSet => mk_bin(BinOp::Add, cur, rhs),
                                AssignOp::SubSet => mk_bin(BinOp::Sub, cur, rhs),
                                AssignOp::MulSet => mk_bin(BinOp::Mul, cur, rhs),
                                _ => return None,
                            };
                            p.env.insert(vname.clone(), next);
                        }
                        ExprKind::Index { index, .. } => {
                            let idx_s = subst_expr_map(index, &p.env);
                            collect_array_reads(&idx_s, &mut p.reads);
                        }
                        _ => return None,
                    }
                }
                out.push(p);
            }
            Some(out)
        }
        Stmt::Return { value: Some(v), .. } => {
            let mut out = Vec::with_capacity(paths.len());
            for mut p in paths {
                if p.early_ret.is_none() {
                    let rv = subst_expr_map(v, &p.env);
                    collect_array_reads(&rv, &mut p.reads);
                    p.early_ret = Some(rv);
                }
                out.push(p);
            }
            Some(out)
        }
        Stmt::Expr { expr, .. } => explore_expr_stmt_paths(expr, paths),
        Stmt::Assert { .. } | Stmt::Ghost { .. } => Some(paths),
        _ => None,
    }
}

fn explore_expr_stmt_paths(expr: &Expr, paths: Vec<SymPath>) -> Option<Vec<SymPath>> {
    match &expr.kind {
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let mut out = Vec::new();
            for p in paths {
                if p.early_ret.is_some() {
                    out.push(p);
                    continue;
                }
                let cond_s = subst_expr_map(cond, &p.env);
                let mut p_then = p.clone();
                collect_array_reads(&cond_s, &mut p_then.reads);
                p_then.conds.push(cond_s.clone());
                let then_done = explore_block_paths(then_block, vec![p_then])?;
                out.extend(then_done);

                let mut p_else = p;
                collect_array_reads(&cond_s, &mut p_else.reads);
                p_else.conds.push(Expr::new(
                    ExprKind::Unary {
                        op: UnOp::Not,
                        expr: Box::new(cond_s),
                    },
                    Span::new(0, 0, 0, 0),
                ));
                match else_branch.as_deref() {
                    Some(eb) => {
                        let else_done = explore_else_branch(eb, vec![p_else])?;
                        out.extend(else_done);
                    }
                    None => out.push(p_else),
                }
                if out.len() > MAX_SYM_PATHS {
                    return None;
                }
            }
            Some(out)
        }
        ExprKind::Block(b) => explore_block_paths(b, paths),
        _ => Some(paths),
    }
}

fn explore_else_branch(eb: &Expr, paths: Vec<SymPath>) -> Option<Vec<SymPath>> {
    match &eb.kind {
        ExprKind::Block(b) => explore_block_paths(b, paths),
        ExprKind::If { .. } => explore_expr_stmt_paths(eb, paths),
        _ => Some(paths),
    }
}

fn block_is_supported_loop_body(block: &Block) -> bool {
    for st in &block.stmts {
        match st {
            Stmt::Let { value, .. } => {
                if expr_has_unsupported_loop_feature(value) {
                    return false;
                }
            }
            Stmt::Assign {
                target, op, value, ..
            } => {
                if !matches!(
                    op,
                    AssignOp::Set | AssignOp::AddSet | AssignOp::SubSet | AssignOp::MulSet
                ) || expr_has_unsupported_loop_feature(value)
                {
                    return false;
                }
                match &target.kind {
                    ExprKind::Ident(_) => {}
                    ExprKind::Index { target: arr, index } => {
                        if expr_has_unsupported_loop_feature(arr)
                            || expr_has_unsupported_loop_feature(index)
                        {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if expr_has_unsupported_loop_feature(v) {
                    return false;
                }
            }
            Stmt::Expr { expr, .. } => {
                if !expr_stmt_is_supported(expr) {
                    return false;
                }
            }
            Stmt::Assert { .. } | Stmt::Ghost { .. } => {}
            _ => return false,
        }
    }
    if let Some(tail) = &block.tail
        && !expr_stmt_is_supported(tail)
    {
        return false;
    }
    true
}

fn expr_stmt_is_supported(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            !expr_has_unsupported_loop_feature(cond)
                && block_is_supported_loop_body(then_block)
                && else_branch.as_deref().is_none_or(expr_stmt_is_supported)
        }
        ExprKind::Block(b) => block_is_supported_loop_body(b),
        _ => false,
    }
}

fn collect_loop_mutations(
    block: &Block,
    vars: &mut BTreeSet<String>,
    arrays: &mut BTreeSet<String>,
) {
    for st in &block.stmts {
        match st {
            Stmt::Assign { target, .. } => match &target.kind {
                ExprKind::Ident(s) => {
                    vars.insert(s.clone());
                }
                ExprKind::Index { target: arr, .. } => {
                    if let ExprKind::Ident(a) = &arr.kind {
                        arrays.insert(a.clone());
                    }
                }
                _ => {}
            },
            Stmt::Expr { expr, .. } => collect_expr_mutations(expr, vars, arrays),
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_expr_mutations(tail, vars, arrays);
    }
}

fn collect_expr_mutations(
    expr: &Expr,
    vars: &mut BTreeSet<String>,
    arrays: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            collect_loop_mutations(then_block, vars, arrays);
            if let Some(eb) = else_branch.as_deref() {
                collect_expr_mutations(eb, vars, arrays);
            }
        }
        ExprKind::Block(b) => collect_loop_mutations(b, vars, arrays),
        _ => {}
    }
}

fn expr_has_unsupported_loop_feature(expr: &Expr) -> bool {
    struct UnsupportedFinder(bool);
    impl<'ast> AstVisitor<'ast> for UnsupportedFinder {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_block(&mut self, block: &'ast Block) {
            if self.0 {
                return;
            }
            if !block.stmts.is_empty() {
                self.0 = true;
                return;
            }
            if let Some(t) = &block.tail {
                self.visit_expr(t);
            } else {
                self.0 = true;
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            match &expr.kind {
                ExprKind::Quantifier { .. }
                | ExprKind::Float(_)
                | ExprKind::Lambda { .. }
                | ExprKind::Match { .. }
                | ExprKind::Old(_)
                | ExprKind::Await(_)
                | ExprKind::Try(_)
                | ExprKind::Unsafe(_)
                | ExprKind::Comptime(_)
                | ExprKind::ComptimeIf { .. }
                | ExprKind::ComptimeFor { .. }
                | ExprKind::MacroCall { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_)
                | ExprKind::TryCast { .. }
                | ExprKind::UnitValue { .. } => self.0 = true,
                ExprKind::Block(b) | ExprKind::Wrapping(b) => {
                    self.visit_block(b);
                }
                ExprKind::Call { callee, args } => {
                    // Allow `len(x)` and zero-cost nominal `.raw()` unwrapping inside loop VCs.
                    if args.is_empty()
                        && let ExprKind::Field { target, field } = &callee.kind
                        && field == "raw"
                    {
                        self.visit_expr(target);
                        return;
                    }
                    if matches!(&callee.kind, ExprKind::Ident(s) if s == "len" && args.len() == 1) {
                        self.visit_expr(&args[0].value);
                    } else {
                        self.0 = true;
                    }
                }
                ExprKind::Field { target, .. } => {
                    if matches!(
                        &target.kind,
                        ExprKind::Ident(t)
                            if matches!(
                                t.as_str(),
                                "Ptr"
                                    | "MutPtr"
                                    | "CStr"
                                    | "Float"
                                    | "Float32"
                                    | "Float64"
                                    | "Int"
                                    | "Bytes"
                                    | "Text"
                            )
                    ) {
                        self.0 = true;
                        return;
                    }
                    walk_expr(self, expr);
                }
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut f = UnsupportedFinder(false);
    f.visit_expr(expr);
    f.0
}

fn expr_indexes_ident(expr: &Expr, arr_name: &str) -> bool {
    match &expr.kind {
        ExprKind::Index { target, index } => {
            matches!(&target.kind, ExprKind::Ident(s) if s == arr_name)
                || expr_indexes_ident(target, arr_name)
                || expr_indexes_ident(index, arr_name)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => {
            expr_indexes_ident(e, arr_name)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_indexes_ident(left, arr_name) || expr_indexes_ident(right, arr_name)
        }
        ExprKind::Call { args, .. } => args.iter().any(|a| expr_indexes_ident(&a.value, arr_name)),
        ExprKind::Tuple(es) | ExprKind::List(es) => es.iter().any(|e| expr_indexes_ident(e, arr_name)),
        _ => false,
    }
}

fn simplify_tuple_projs(expr: Expr) -> Expr {
    let span = expr.span;
    match expr.kind {
        ExprKind::TupleIndex { target, index } => {
            let mut t = simplify_tuple_projs(*target);
            if let ExprKind::Tuple(ref mut elems) = t.kind
                && index < elems.len()
            {
                return elems.swap_remove(index);
            }
            Expr::new(
                ExprKind::TupleIndex {
                    target: Box::new(t),
                    index,
                },
                span,
            )
        }
        ExprKind::Field { target, field } => {
            let mut t = simplify_tuple_projs(*target);
            if let Ok(idx) = field.parse::<usize>()
                && let ExprKind::Tuple(ref mut elems) = t.kind
                && idx < elems.len()
            {
                return elems.swap_remove(idx);
            }
            Expr::new(
                ExprKind::Field {
                    target: Box::new(t),
                    field,
                },
                span,
            )
        }
        ExprKind::Binary { op, left, right } => Expr::new(
            ExprKind::Binary {
                op,
                left: Box::new(simplify_tuple_projs(*left)),
                right: Box::new(simplify_tuple_projs(*right)),
            },
            span,
        ),
        ExprKind::Unary { op, expr: e } => Expr::new(
            ExprKind::Unary {
                op,
                expr: Box::new(simplify_tuple_projs(*e)),
            },
            span,
        ),
        other => Expr::new(other, span),
    }
}

fn collect_array_reads(expr: &Expr, out: &mut Vec<(String, Expr)>) {
    struct ArrayReadCollector<'a>(&'a mut Vec<(String, Expr)>);
    impl<'ast> AstVisitor<'ast> for ArrayReadCollector<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_block(&mut self, _: &'ast Block) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            match &expr.kind {
                ExprKind::Index { target, index } => {
                    if let ExprKind::Ident(arr) = &target.kind {
                        self.0.push((arr.clone(), index.as_ref().clone()));
                    }
                    walk_expr(self, expr);
                }
                ExprKind::If { .. }
                | ExprKind::Match { .. }
                | ExprKind::Lambda { .. }
                | ExprKind::Quantifier { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr(self, expr),
            }
        }
    }
    ArrayReadCollector(out).visit_expr(expr);
}

fn collect_symbolic_mods(expr: &Expr, out: &mut Vec<(Expr, Expr)>) {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::Mod,
            left,
            right,
        } => {
            if !matches!(right.kind, ExprKind::Int(_)) {
                out.push((left.as_ref().clone(), right.as_ref().clone()));
            }
            collect_symbolic_mods(left, out);
            collect_symbolic_mods(right, out);
        }
        ExprKind::Binary { left, right, .. } => {
            collect_symbolic_mods(left, out);
            collect_symbolic_mods(right, out);
        }
        ExprKind::Unary { expr: e, .. } => collect_symbolic_mods(e, out),
        _ => {}
    }
}

fn collect_all_muls(expr: &Expr, out: &mut Vec<(Expr, Expr)>) {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::Mul,
            left,
            right,
        } => {
            out.push((left.as_ref().clone(), right.as_ref().clone()));
            collect_all_muls(left, out);
            collect_all_muls(right, out);
        }
        ExprKind::Binary { left, right, .. } => {
            collect_all_muls(left, out);
            collect_all_muls(right, out);
        }
        ExprKind::Unary { expr: e, .. } => collect_all_muls(e, out),
        _ => {}
    }
}

fn collect_bilinear_products(invariants: &[Expr]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    fn visit(e: &Expr, out: &mut Vec<(String, String)>, seen: &mut BTreeSet<(String, String)>) {
        match &e.kind {
            ExprKind::Binary {
                op: BinOp::Mul,
                left,
                right,
            } => {
                if let (ExprKind::Ident(a), ExprKind::Ident(b)) = (&left.kind, &right.kind)
                    && seen.insert((a.clone(), b.clone()))
                {
                    out.push((a.clone(), b.clone()));
                }
            }
            ExprKind::Binary { left, right, .. } => {
                visit(left, out, seen);
                visit(right, out, seen);
            }
            ExprKind::Unary { expr: inner, .. } => visit(inner, out, seen),
            _ => {}
        }
    }
    for inv in invariants {
        visit(inv, &mut out, &mut seen);
    }
    out
}

fn is_ident_plus_one(expr: &Expr, var: &str) -> bool {
    matches!(
        &expr.kind,
        ExprKind::Binary {
            op: BinOp::Add,
            left,
            right,
        } if matches!(&left.kind, ExprKind::Ident(s) if s == var)
            && matches!(right.kind, ExprKind::Int(1))
    )
}

fn expr_contains_implies(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::Implies, ..
        } => true,
        ExprKind::Binary { left, right, .. } => {
            expr_contains_implies(left) || expr_contains_implies(right)
        }
        ExprKind::Unary { expr: e, .. } => expr_contains_implies(e),
        _ => false,
    }
}

fn expr_contains_index(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Index { .. } => true,
        ExprKind::Binary { left, right, .. } => {
            expr_contains_index(left) || expr_contains_index(right)
        }
        ExprKind::Unary { expr: e, .. } => expr_contains_index(e),
        _ => false,
    }
}

fn first_index_in_expr(expr: &Expr) -> Option<(String, Expr)> {
    match &expr.kind {
        ExprKind::Index { target, index } => {
            if let ExprKind::Ident(arr) = &target.kind {
                return Some((arr.clone(), index.as_ref().clone()));
            }
            first_index_in_expr(target).or_else(|| first_index_in_expr(index))
        }
        ExprKind::Binary { left, right, .. } => {
            first_index_in_expr(left).or_else(|| first_index_in_expr(right))
        }
        ExprKind::Unary { expr: e, .. } => first_index_in_expr(e),
        _ => None,
    }
}

fn conjoin_exprs(exprs: &[Expr]) -> Expr {
    if exprs.is_empty() {
        return Expr::new(ExprKind::Bool(true), Span::new(0, 0, 0, 0));
    }
    let mut acc = exprs[0].clone();
    for e in &exprs[1..] {
        acc = mk_bin(BinOp::And, acc, e.clone());
    }
    acc
}

fn mk_bin(op: BinOp, left: Expr, right: Expr) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        Span::new(0, 0, 0, 0),
    )
}

fn mk_ge_zero(e: Expr) -> Expr {
    mk_bin(BinOp::Ge, e, Expr::new(ExprKind::Int(0), Span::new(0, 0, 0, 0)))
}

fn infer_simple_lean_ty(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Bool(_) => "Bool".to_string(),
        ExprKind::Str(_) => "String".to_string(),
        ExprKind::Binary {
            op:
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies,
            ..
        } => "Bool".to_string(),
        _ => "Int".to_string(),
    }
}

#[allow(dead_code)]
fn _keep_import_used(e: &Expr) -> bool {
    expr_mentions_ident(e, "result")
}
