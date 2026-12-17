//! Path-sensitive unreachable `if` / `else` / `match` branch detector for `--audit-specs`.
//!
//! Checks whether `path_condition && branch_guard` is provably unsatisfiable (`UNSAT`) via
//! L0 abstract interpretation + Z3 SMT, with sound havocing across mutations and loops so
//! reachable branches are never falsely flagged.

use crate::checker::{
    CheckerCtx, block_always_diverges, expr_always_diverges, expr_simple_path,
    premise_mentions_target,
};
use crate::l0::{L0Env, L0Result};
use crate::spec_audit::{SpecAuditFinding, SpecAuditKind, format_source_file};
use crate::spec_audit_patterns::{
    collect_pattern_bound_vars, encode_arm_exact_cond, make_bin, mk_expr, negate_expr,
    normalize_distinct_expr,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast_helpers::expr_brief;
use taut_syntax::{
    Attr, BinOp, Block, Expr, ExprKind, FnDecl, MatchArm, NodeId, Program, Span, Stmt, TypeExpr,
};

/// Returns `true` if `attrs` suppresses unreachable-branch warnings (`W0463`).
pub(crate) fn has_allow_unreachable_branch(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg| {
                let name = match &arg.value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                };
                matches!(name, Some("unreachable_branch" | "W0463" | "w0463" | "all" | "warnings"))
            })
    })
}

fn is_desugared_node(program: &Program, id: NodeId) -> bool {
    id.is_valid()
        && program
            .node_provenance
            .get(&id)
            .is_some_and(|p| p.desugar_origin.is_some())
}

fn shadow_vars(
    names: &BTreeSet<String>,
    env: &mut L0Env,
    smt_int_vars: &mut BTreeSet<String>,
    smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    var_types: &mut BTreeMap<String, TypeExpr>,
) {
    for name in names {
        if name == "_" {
            continue;
        }
        let prefix = format!("{}.", name);
        env.remove_var_and_fields(name);
        smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, name));
        smt_int_vars.retain(|k| k != name && !k.starts_with(&prefix));
        var_types.retain(|k, _| k != name && !k.starts_with(&prefix));
    }
}

struct BranchWalker<'a> {
    program: &'a Program,
    ctx: &'a mut CheckerCtx,
    fn_name: String,
    findings: &'a mut Vec<SpecAuditFinding>,
}

impl<'a> BranchWalker<'a> {
    fn condition_is_unsat(
        &self,
        cond: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        let norm = normalize_distinct_expr(self.ctx, cond, var_types);
        if matches!(norm.kind, ExprKind::Bool(false))
            || env.has_contradiction().is_some()
            || matches!(env.check_predicate(&norm, None), L0Result::Disproved(_))
        {
            return true;
        }
        if !self.ctx.expr_smt_encodable(&norm) {
            return false;
        }
        let mut q = self.ctx.new_smt_query();
        q.speculative = true;
        q.need_model = false;
        q.allow_concrete_probe = false;
        q.rlimit = 100_000;
        self.ctx.declare_query_vars(&mut q, smt_int_vars);
        for (p, s) in smt_premises {
            let _ = q.add_premise_expr(p, s);
        }
        if !matches!(norm.kind, ExprKind::Bool(true))
            && q.add_premise_expr(&norm, &BTreeMap::new()).is_err()
        {
            return false;
        }
        q.check_premises_unsat_any_stage()
    }

    fn emit_unreachable(&mut self, span: Span, label: &str, detail: String) {
        self.findings.push(SpecAuditFinding {
            kind: SpecAuditKind::UnreachableBranch,
            code: "W0463".into(),
            fn_name: self.fn_name.clone(),
            file: format_source_file(self.program, span.file_id),
            line: span.line,
            col: span.col,
            message: format!(
                "unreachable {} in `{}`: path condition contradicts branch guard",
                label, self.fn_name
            ),
            detail: Some(detail),
            counterexample: BTreeMap::new(),
        });
    }

    fn havoc_vars(
        &mut self,
        targets: &BTreeSet<String>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        for v in targets {
            let root = v.split('.').next().unwrap_or(v);
            env.remove_var_and_fields(root);
            smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, root));
            if let Some(ty) = var_types.get(root) {
                self.ctx.assume_type_facts(root, ty, env, smt_int_vars, smt_premises);
            }
        }
    }

    fn walk_block(
        &mut self,
        blk: &Block,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
    ) {
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    self.walk_expr(value, env, smt_int_vars, smt_premises, var_types);
                    let eff_ty = ty.clone().unwrap_or_else(|| self.ctx.infer_expr_type(value, var_types));
                    if name != "_" {
                        let shadowed = BTreeSet::from([name.clone()]);
                        shadow_vars(&shadowed, env, smt_int_vars, smt_premises, var_types);
                        var_types.insert(name.clone(), eff_ty.clone());
                        self.ctx.assume_type_facts(name, &eff_ty, env, smt_int_vars, smt_premises);
                        let mut mutated = BTreeSet::new();
                        self.ctx.collect_mutated_targets_in_expr(value, var_types, &mut mutated);
                        let mentions_self = premise_mentions_target(value, &BTreeMap::new(), name);
                        if mutated.is_empty()
                            && !mentions_self
                            && self.ctx.expr_smt_encodable(value)
                            && (self.ctx.is_repr_int_ty(&eff_ty) || self.ctx.is_bool_ty(&eff_ty))
                        {
                            let eq = CheckerCtx::make_bind_eq(name.clone(), value.clone(), value.span);
                            env.assume_expr(&eq, None);
                            smt_premises.push((eq, BTreeMap::new()));
                        }
                    }
                }
                Stmt::LetTuple { names, ty, value, .. } => {
                    self.walk_expr(value, env, smt_int_vars, smt_premises, var_types);
                    let eff_ty = ty.clone().unwrap_or_else(|| self.ctx.infer_expr_type(value, var_types));
                    let shadowed: BTreeSet<String> = names.iter().filter(|n| n.as_str() != "_").cloned().collect();
                    shadow_vars(&shadowed, env, smt_int_vars, smt_premises, var_types);
                    if let TypeExpr::Tuple(elems, _) = self.ctx.resolve_base_type(&eff_ty) {
                        for (n, ety) in names.iter().zip(elems.into_iter()) {
                            if n != "_" {
                                var_types.insert(n.clone(), ety.clone());
                                self.ctx.assume_type_facts(n, &ety, env, smt_int_vars, smt_premises);
                            }
                        }
                    }
                }
                Stmt::LetRecord { fields, value, .. } => {
                    self.walk_expr(value, env, smt_int_vars, smt_premises, var_types);
                    let shadowed: BTreeSet<String> = fields
                        .iter()
                        .filter(|(_, bn, _)| bn != "_")
                        .map(|(_, bn, _)| bn.clone())
                        .collect();
                    shadow_vars(&shadowed, env, smt_int_vars, smt_premises, var_types);
                }
                Stmt::Assign { target, value, .. } => {
                    self.walk_expr(value, env, smt_int_vars, smt_premises, var_types);
                    let mut mutated = BTreeSet::new();
                    if let Some(p) = expr_simple_path(target) {
                        mutated.insert(p);
                    }
                    self.ctx.collect_mutated_targets_in_expr(value, var_types, &mut mutated);
                    self.havoc_vars(&mutated, env, smt_int_vars, smt_premises, var_types);
                }
                Stmt::Expr { expr, .. } => {
                    self.walk_expr(expr, env, smt_int_vars, smt_premises, var_types);
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        self.walk_expr(v, env, smt_int_vars, smt_premises, var_types);
                    }
                    return;
                }
                Stmt::Break { value, .. } => {
                    if let Some(v) = value {
                        self.walk_expr(v, env, smt_int_vars, smt_premises, var_types);
                    }
                    return;
                }
                Stmt::Continue { .. } => return,
                Stmt::Assert { cond, .. } => {
                    self.walk_expr(cond, env, smt_int_vars, smt_premises, var_types);
                    let norm = normalize_distinct_expr(self.ctx, cond, var_types);
                    env.assume_expr(&norm, None);
                    if self.ctx.expr_smt_encodable(&norm) {
                        smt_premises.push((norm, BTreeMap::new()));
                    }
                }
                Stmt::While { cond, invariants, body, .. } => {
                    let mut mutated = BTreeSet::new();
                    self.ctx.collect_mutated_targets_in_expr(cond, var_types, &mut mutated);
                    self.ctx.collect_mutated_targets_in_block(body, var_types, &mut mutated);
                    let (mut l_env, mut l_vars, mut l_prems, mut l_vt) =
                        (env.clone(), smt_int_vars.clone(), smt_premises.clone(), var_types.clone());
                    self.havoc_vars(&mutated, &mut l_env, &mut l_vars, &mut l_prems, &l_vt);
                    for inv in invariants {
                        let norm = normalize_distinct_expr(self.ctx, inv, &l_vt);
                        l_env.assume_expr(&norm, None);
                        if self.ctx.expr_smt_encodable(&norm) {
                            l_prems.push((norm, BTreeMap::new()));
                        }
                    }
                    let norm_cond = normalize_distinct_expr(self.ctx, cond, &l_vt);
                    l_env.assume_expr(&norm_cond, None);
                    if self.ctx.expr_smt_encodable(&norm_cond) {
                        l_prems.push((norm_cond, BTreeMap::new()));
                    }
                    self.walk_block(body, &mut l_env, &mut l_vars, &mut l_prems, &mut l_vt);
                    self.havoc_vars(&mutated, env, smt_int_vars, smt_premises, var_types);
                }
                Stmt::For { binding, iter, body, span, .. } => {
                    self.walk_expr(iter, env, smt_int_vars, smt_premises, var_types);
                    let mut mutated = BTreeSet::new();
                    self.ctx.collect_mutated_targets_in_expr(iter, var_types, &mut mutated);
                    self.ctx.collect_mutated_targets_in_block(body, var_types, &mut mutated);
                    let (mut l_env, mut l_vars, mut l_prems, mut l_vt) =
                        (env.clone(), smt_int_vars.clone(), smt_premises.clone(), var_types.clone());
                    self.havoc_vars(&mutated, &mut l_env, &mut l_vars, &mut l_prems, &l_vt);
                    let bound: BTreeSet<String> = match binding {
                        taut_syntax::ForBinding::Ident(v) if v != "_" => BTreeSet::from([v.clone()]),
                        taut_syntax::ForBinding::Tuple(vs) => vs.iter().filter(|v| v.as_str() != "_").cloned().collect(),
                        _ => BTreeSet::new(),
                    };
                    shadow_vars(&bound, &mut l_env, &mut l_vars, &mut l_prems, &mut l_vt);
                    if let taut_syntax::ForBinding::Ident(vname) = binding
                        && vname != "_"
                        && let ExprKind::Range { start, end } = &iter.kind
                    {
                        let int_ty = TypeExpr::Named { name: "Int".into(), version: None, args: Vec::new(), span: *span };
                        l_vt.insert(vname.clone(), int_ty.clone());
                        self.ctx.assume_type_facts(vname, &int_ty, &mut l_env, &mut l_vars, &mut l_prems);
                        let id_e = mk_expr(ExprKind::Ident(vname.clone()), *span);
                        if !premise_mentions_target(start, &BTreeMap::new(), vname) && self.ctx.expr_smt_encodable(start) {
                            let ge = make_bin(BinOp::Ge, id_e.clone(), (**start).clone(), *span);
                            l_env.assume_expr(&ge, None);
                            l_prems.push((ge, BTreeMap::new()));
                        }
                        if !premise_mentions_target(end, &BTreeMap::new(), vname) && self.ctx.expr_smt_encodable(end) {
                            let lt = make_bin(BinOp::Lt, id_e, (**end).clone(), *span);
                            l_env.assume_expr(&lt, None);
                            l_prems.push((lt, BTreeMap::new()));
                        }
                    }
                    self.walk_block(body, &mut l_env, &mut l_vars, &mut l_prems, &mut l_vt);
                    self.havoc_vars(&mutated, env, smt_int_vars, smt_premises, var_types);
                }
                Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                    let (mut s_env, mut s_vars, mut s_prems, mut s_vt) =
                        (env.clone(), smt_int_vars.clone(), smt_premises.clone(), var_types.clone());
                    self.walk_block(body, &mut s_env, &mut s_vars, &mut s_prems, &mut s_vt);
                    let mut mutated = BTreeSet::new();
                    self.ctx.collect_mutated_targets_in_block(body, var_types, &mut mutated);
                    if !mutated.is_empty() {
                        self.havoc_vars(&mutated, env, smt_int_vars, smt_premises, var_types);
                    }
                }
                Stmt::Ghost { .. } => {}
            }
        }
        if let Some(tail) = &blk.tail {
            self.walk_expr(tail, env, smt_int_vars, smt_premises, var_types);
        }
    }

    fn walk_if(
        &mut self,
        expr_id: NodeId,
        cond: &Expr,
        then_block: &Block,
        else_branch: &Option<Box<Expr>>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
    ) {
        self.walk_expr(cond, env, smt_int_vars, smt_premises, var_types);
        let mut cond_mut = BTreeSet::new();
        self.ctx.collect_mutated_targets_in_expr(cond, var_types, &mut cond_mut);
        let synthetic = is_desugared_node(self.program, expr_id) || cond.span.end <= cond.span.start;
        let cond_pure = cond_mut.is_empty();
        let then_unreach = !synthetic
            && cond_pure
            && self.condition_is_unsat(cond, env, smt_int_vars, smt_premises, var_types);
        let neg_cond = negate_expr(cond);
        let else_unreach = else_branch.is_some()
            && !synthetic
            && cond_pure
            && !then_unreach
            && self.condition_is_unsat(&neg_cond, env, smt_int_vars, smt_premises, var_types);

        if then_unreach {
            self.emit_unreachable(
                cond.span,
                "`if` branch",
                format!(
                    "condition `{}` is provably `false` along this path (UNSAT); silence with `@allow(unreachable_branch)`",
                    expr_brief(cond)
                ),
            );
        } else {
            let (mut t_env, mut t_vars, mut t_prems, mut t_vt) =
                (env.clone(), smt_int_vars.clone(), smt_premises.clone(), var_types.clone());
            if cond_pure {
                let norm = normalize_distinct_expr(self.ctx, cond, &t_vt);
                t_env.assume_expr(&norm, None);
                if self.ctx.expr_smt_encodable(&norm) {
                    t_prems.push((norm, BTreeMap::new()));
                }
            }
            self.walk_block(then_block, &mut t_env, &mut t_vars, &mut t_prems, &mut t_vt);
        }

        if let Some(eb) = else_branch {
            if else_unreach {
                self.emit_unreachable(
                    eb.span,
                    "`else` branch",
                    format!(
                        "condition `{}` is provably `true` along this path (`!({})` is UNSAT); silence with `@allow(unreachable_branch)`",
                        expr_brief(cond),
                        expr_brief(cond)
                    ),
                );
            } else {
                let (mut e_env, mut e_vars, mut e_prems, mut e_vt) =
                    (env.clone(), smt_int_vars.clone(), smt_premises.clone(), var_types.clone());
                if cond_pure {
                    let norm_neg = normalize_distinct_expr(self.ctx, &neg_cond, &e_vt);
                    e_env.assume_expr(&norm_neg, None);
                    if self.ctx.expr_smt_encodable(&norm_neg) {
                        e_prems.push((norm_neg, BTreeMap::new()));
                    }
                }
                self.walk_expr(eb, &mut e_env, &mut e_vars, &mut e_prems, &mut e_vt);
            }
        }

        let mut mutated = cond_mut;
        self.ctx.collect_mutated_targets_in_block(then_block, var_types, &mut mutated);
        if let Some(eb) = else_branch {
            self.ctx.collect_mutated_targets_in_expr(eb, var_types, &mut mutated);
        }
        let then_div = block_always_diverges(then_block);
        let else_div = else_branch.as_deref().is_some_and(expr_always_diverges);
        if mutated.is_empty() && then_div && !else_div {
            let norm_neg = normalize_distinct_expr(self.ctx, &neg_cond, var_types);
            env.assume_expr(&norm_neg, None);
            if self.ctx.expr_smt_encodable(&norm_neg) {
                smt_premises.push((norm_neg, BTreeMap::new()));
            }
        } else if mutated.is_empty() && !then_div && else_div {
            let norm = normalize_distinct_expr(self.ctx, cond, var_types);
            env.assume_expr(&norm, None);
            if self.ctx.expr_smt_encodable(&norm) {
                smt_premises.push((norm, BTreeMap::new()));
            }
        } else if !mutated.is_empty() {
            self.havoc_vars(&mutated, env, smt_int_vars, smt_premises, var_types);
        }
    }

    fn walk_match(
        &mut self,
        expr_id: NodeId,
        scrutinee: &Expr,
        arms: &[MatchArm],
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
    ) {
        self.walk_expr(scrutinee, env, smt_int_vars, smt_premises, var_types);
        let synthetic = is_desugared_node(self.program, expr_id) || scrutinee.span.end <= scrutinee.span.start;
        let mut scr_mut = BTreeSet::new();
        self.ctx.collect_mutated_targets_in_expr(scrutinee, var_types, &mut scr_mut);
        let scr_ok = !synthetic && scr_mut.is_empty() && self.ctx.expr_smt_encodable(scrutinee);
        let scr_ty = self.ctx.infer_expr_type(scrutinee, var_types);

        let mut prior_failed: Vec<Expr> = Vec::new();
        let mut all_mutated = scr_mut;
        for (arm_idx, arm) in arms.iter().enumerate() {
            let (arm_cond, binder) = if scr_ok {
                encode_arm_exact_cond(self.ctx, scrutinee, arm)
            } else {
                (None, None)
            };
            let (mut a_env, mut a_vars, mut a_prems, mut a_vt) =
                (env.clone(), smt_int_vars.clone(), smt_premises.clone(), var_types.clone());
            for pf in &prior_failed {
                a_env.assume_expr(pf, None);
                a_prems.push((pf.clone(), BTreeMap::new()));
            }
            let arm_unreach = if !synthetic && scr_ok {
                if let Some(ref ac) = arm_cond {
                    self.condition_is_unsat(ac, &a_env, &a_vars, &a_prems, &a_vt)
                } else if !prior_failed.is_empty() {
                    self.condition_is_unsat(
                        &mk_expr(ExprKind::Bool(true), arm.span),
                        &a_env,
                        &a_vars,
                        &a_prems,
                        &a_vt,
                    )
                } else {
                    false
                }
            } else {
                false
            };
            if arm_unreach {
                self.emit_unreachable(
                    arm.span,
                    "`match` arm",
                    format!(
                        "match arm #{} is provably unreachable under path condition and prior arms (UNSAT); silence with `@allow(unreachable_branch)`",
                        arm_idx + 1
                    ),
                );
            } else {
                if let Some(ref ac) = arm_cond {
                    a_env.assume_expr(ac, None);
                    a_prems.push((ac.clone(), BTreeMap::new()));
                }
                let mut pat_bound = BTreeSet::new();
                for p in &arm.patterns {
                    collect_pattern_bound_vars(self.ctx, p, &mut pat_bound);
                }
                let same_scrutinee_rebind = binder
                    .as_ref()
                    .is_some_and(|b| expr_simple_path(scrutinee).as_deref() == Some(b.as_str()))
                    && pat_bound.len() == 1;
                if !same_scrutinee_rebind && !pat_bound.is_empty() {
                    shadow_vars(&pat_bound, &mut a_env, &mut a_vars, &mut a_prems, &mut a_vt);
                }
                if let Some(bname) = binder
                    && !same_scrutinee_rebind
                    && !premise_mentions_target(scrutinee, &BTreeMap::new(), &bname)
                {
                    a_vt.insert(bname.clone(), scr_ty.clone());
                    self.ctx.assume_type_facts(&bname, &scr_ty, &mut a_env, &mut a_vars, &mut a_prems);
                    if self.ctx.is_repr_int_ty(&scr_ty) || self.ctx.is_bool_ty(&scr_ty) {
                        let eq = CheckerCtx::make_bind_eq(bname, scrutinee.clone(), arm.span);
                        a_env.assume_expr(&eq, None);
                        a_prems.push((eq, BTreeMap::new()));
                    }
                }
                if arm_cond.is_none()
                    && let Some(g) = &arm.guard
                {
                    self.walk_expr(g, &mut a_env, &mut a_vars, &mut a_prems, &mut a_vt);
                }
                self.walk_expr(&arm.body, &mut a_env, &mut a_vars, &mut a_prems, &mut a_vt);
            }
            if let Some(ac) = arm_cond {
                let guard_pure = arm.guard.as_ref().is_none_or(|g| {
                    let mut gm = BTreeSet::new();
                    self.ctx.collect_mutated_targets_in_expr(g, var_types, &mut gm);
                    gm.is_empty()
                });
                if guard_pure {
                    prior_failed.push(negate_expr(&ac));
                }
            }
            self.ctx.collect_mutated_targets_in_expr(&arm.body, var_types, &mut all_mutated);
        }
        if !all_mutated.is_empty() {
            self.havoc_vars(&all_mutated, env, smt_int_vars, smt_premises, var_types);
        }
    }

    fn walk_expr(
        &mut self,
        expr: &Expr,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
    ) {
        match &expr.kind {
            ExprKind::If { cond, then_block, else_branch } => {
                self.walk_if(expr.id, cond, then_block, else_branch, env, smt_int_vars, smt_premises, var_types);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.walk_match(expr.id, scrutinee, arms, env, smt_int_vars, smt_premises, var_types);
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                let (mut s_env, mut s_vars, mut s_prems, mut s_vt) =
                    (env.clone(), smt_int_vars.clone(), smt_premises.clone(), var_types.clone());
                self.walk_block(b, &mut s_env, &mut s_vars, &mut s_prems, &mut s_vt);
                let mut mutated = BTreeSet::new();
                self.ctx.collect_mutated_targets_in_block(b, var_types, &mut mutated);
                if !mutated.is_empty() {
                    self.havoc_vars(&mutated, env, smt_int_vars, smt_premises, var_types);
                }
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Range { start: left, end: right }
            | ExprKind::Index { target: left, index: right } => {
                self.walk_expr(left, env, smt_int_vars, smt_premises, var_types);
                self.walk_expr(right, env, smt_int_vars, smt_premises, var_types);
            }
            ExprKind::Unary { expr: i, .. }
            | ExprKind::Cast { expr: i, .. }
            | ExprKind::TryCast { expr: i, .. }
            | ExprKind::Try(i)
            | ExprKind::Await(i)
            | ExprKind::Field { target: i, .. }
            | ExprKind::TupleIndex { target: i, .. }
            | ExprKind::MatchPred { scrutinee: i, .. }
            | ExprKind::GenericInst { expr: i, .. }
            | ExprKind::ArrayRepeat { value: i, .. } => {
                self.walk_expr(i, env, smt_int_vars, smt_premises, var_types);
            }
            ExprKind::Call { callee, args } => {
                self.walk_expr(callee, env, smt_int_vars, smt_premises, var_types);
                for a in args {
                    self.walk_expr(&a.value, env, smt_int_vars, smt_premises, var_types);
                }
                let mut mutated = BTreeSet::new();
                self.ctx.collect_mutated_targets_in_expr(expr, var_types, &mut mutated);
                if !mutated.is_empty() {
                    self.havoc_vars(&mutated, env, smt_int_vars, smt_premises, var_types);
                }
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.walk_expr(e, env, smt_int_vars, smt_premises, var_types);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    self.walk_expr(v, env, smt_int_vars, smt_premises, var_types);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.walk_expr(base, env, smt_int_vars, smt_premises, var_types);
                for (_, v) in fields {
                    self.walk_expr(v, env, smt_int_vars, smt_premises, var_types);
                }
            }
            _ => {}
        }
    }
}

/// Walks `f.body` with path-sensitive symbolic state initialized from `f`'s preconditions,
/// recording any provably unreachable `if` / `else` / `match` branches into `findings`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn audit_unreachable_branches_in_fn(
    program: &Program,
    ctx: &mut CheckerCtx,
    f: &FnDecl,
    impl_attrs: &[Attr],
    init_env: &L0Env,
    init_smt_vars: &BTreeSet<String>,
    init_premises: &[(Expr, BTreeMap<String, String>)],
    init_var_types: &BTreeMap<String, TypeExpr>,
    findings: &mut Vec<SpecAuditFinding>,
) {
    if f.is_ghost
        || f.is_comptime
        || !f.type_params.is_empty()
        || has_allow_unreachable_branch(&f.attrs)
        || has_allow_unreachable_branch(impl_attrs)
        || f.attrs.iter().any(|a| a.name == "verify.model_check")
        || (f.body.stmts.is_empty() && f.body.tail.is_none())
    {
        return;
    }
    let mut env = init_env.clone();
    let mut smt_vars = init_smt_vars.clone();
    let mut smt_prems = init_premises.to_vec();
    let mut var_types = init_var_types.clone();
    let mut walker = BranchWalker { program, ctx, fn_name: f.name.clone(), findings };
    walker.walk_block(&f.body, &mut env, &mut smt_vars, &mut smt_prems, &mut var_types);
}
