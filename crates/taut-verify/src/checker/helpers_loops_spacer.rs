//! Fallback Z3 Spacer CHC (`(set-logic HORN)`) Loop-Invariant Synthesis Integration (`S2`).
//!
//! Invoked ONLY when a function containing a pure-scalar `while` loop fails verification
//! (0ms overhead on loops that already verify via L0 + Houdini).
//!
//! **Zero-TCB Soundness Guarantee**:
//! Synthesized candidate invariants from Z3 Spacer are NEVER trusted directly — they are fed
//! into a clean retry of `CheckerCtx::check_fn` where `check_stmt_while` independently verifies
//! EVERY candidate invariant's Base Case (`E0431`) and Inductive Step (`E0432`) through Taut's
//! own verifier before assuming it.

use super::*;
use taut_prove::smt::spacer_chc::{
    SpacerLoopProblem, SpacerOutcome, SpacerTransitionPath, synthesize_loop_invariant,
};

const MAX_SPACER_VARS: usize = 12;
const MAX_SPACER_PATHS: usize = 8;

/// Lightweight pre-loop snapshot captured during Pass 1 of `check_stmt_while`
/// (only for pure-scalar side-effect-free `while` loops).
#[derive(Clone)]
pub(super) struct SpacerLoopSnapshot {
    pub(super) span: Span,
    pub(super) cond: Expr,
    pub(super) body: Block,
    pub(super) mutated: BTreeSet<String>,
    pub(super) pre_env: L0Env,
    pub(super) pre_smt_premises: Vec<(Expr, BTreeMap<String, String>)>,
    pub(super) var_types: BTreeMap<String, TypeExpr>,
}

#[derive(Clone)]
struct SpacerPath {
    conds: Vec<Expr>,
    env: BTreeMap<String, Expr>,
    fresh_vars: Vec<String>,
}

fn sp_ident(name: &str, sp: Span) -> Expr {
    Expr::new(ExprKind::Ident(name.to_string()), sp)
}

fn sp_int(v: i64, sp: Span) -> Expr {
    Expr::new(ExprKind::Int(v), sp)
}

fn sp_bin(op: BinOp, left: Expr, right: Expr, sp: Span) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        sp,
    )
}

fn sp_not(inner: Expr, sp: Span) -> Expr {
    Expr::new(
        ExprKind::Unary {
            op: UnOp::Not,
            expr: Box::new(inner),
        },
        sp,
    )
}

fn is_spacer_pure_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnOp::Neg | UnOp::Not) && is_spacer_pure_expr(inner)
        }
        ExprKind::Binary { op, left, right } => {
            matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or
                    | BinOp::Implies
            ) && is_spacer_pure_expr(left)
                && is_spacer_pure_expr(right)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch: Some(eb),
        } if then_block.stmts.is_empty() => {
            is_spacer_pure_expr(cond)
                && then_block.tail.as_deref().is_some_and(is_spacer_pure_expr)
                && match &eb.kind {
                    ExprKind::Block(b) if b.stmts.is_empty() => {
                        b.tail.as_deref().is_some_and(is_spacer_pure_expr)
                    }
                    _ => is_spacer_pure_expr(eb),
                }
        }
        ExprKind::Block(b) if b.stmts.is_empty() => {
            b.tail.as_deref().is_some_and(is_spacer_pure_expr)
        }
        _ => false,
    }
}

fn sp_subst(expr: &Expr, env: &BTreeMap<String, Expr>) -> Expr {
    match &expr.kind {
        ExprKind::Ident(s) => env.get(s).cloned().unwrap_or_else(|| expr.clone()),
        ExprKind::Unary { op, expr: inner } => Expr::new(
            ExprKind::Unary {
                op: *op,
                expr: Box::new(sp_subst(inner, env)),
            },
            expr.span,
        ),
        ExprKind::Binary { op, left, right } => Expr::new(
            ExprKind::Binary {
                op: *op,
                left: Box::new(sp_subst(left, env)),
                right: Box::new(sp_subst(right, env)),
            },
            expr.span,
        ),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } if then_block.stmts.is_empty() => Expr::new(
            ExprKind::If {
                cond: Box::new(sp_subst(cond, env)),
                then_block: Block {
                    stmts: Vec::new(),
                    tail: then_block.tail.as_deref().map(|t| Box::new(sp_subst(t, env))),
                    span: then_block.span,
                },
                else_branch: else_branch.as_deref().map(|e| Box::new(sp_subst(e, env))),
            },
            expr.span,
        ),
        ExprKind::Block(b) if b.stmts.is_empty() => Expr::new(
            ExprKind::Block(Block {
                stmts: Vec::new(),
                tail: b.tail.as_deref().map(|t| Box::new(sp_subst(t, env))),
                span: b.span,
            }),
            expr.span,
        ),
        _ => expr.clone(),
    }
}

fn extract_spacer_block_paths(
    blk: &Block,
    mut paths: Vec<SpacerPath>,
    fresh_counter: &mut usize,
    in_loop_asserts: &mut Vec<Expr>,
) -> Option<Vec<SpacerPath>> {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Assert { cond: expr, .. } => {
                // Collect in-loop assertions as CHC safety goals (NEVER assumed!).
                for p in &paths {
                    if is_spacer_pure_expr(expr) {
                        let sub = sp_subst(expr, &p.env);
                        let guarded = p.conds.iter().rev().fold(sub, |acc, c| {
                            sp_bin(BinOp::Implies, c.clone(), acc, expr.span)
                        });
                        in_loop_asserts.push(guarded);
                    }
                }
            }
            Stmt::Ghost { .. } => {}
            Stmt::Let { name, value, .. } => {
                for p in &mut paths {
                    if is_spacer_pure_expr(value) {
                        let rhs = sp_subst(value, &p.env);
                        p.env.insert(name.clone(), rhs);
                    } else {
                        *fresh_counter += 1;
                        let fv = format!("__sp_sym_{}", *fresh_counter);
                        p.fresh_vars.push(fv.clone());
                        p.env.insert(name.clone(), sp_ident(&fv, value.span));
                    }
                }
            }
            Stmt::Assign { target, op, value, .. } => {
                let ExprKind::Ident(lhs) = &target.kind else {
                    return None;
                };
                for p in &mut paths {
                    let rhs_sub = if is_spacer_pure_expr(value) {
                        sp_subst(value, &p.env)
                    } else if *op == AssignOp::Set {
                        *fresh_counter += 1;
                        let fv = format!("__sp_sym_{}", *fresh_counter);
                        p.fresh_vars.push(fv.clone());
                        sp_ident(&fv, value.span)
                    } else {
                        return None;
                    };
                    let cur_lhs = p
                        .env
                        .get(lhs)
                        .cloned()
                        .unwrap_or_else(|| sp_ident(lhs, target.span));
                    let new_val = match op {
                        AssignOp::Set => rhs_sub,
                        AssignOp::AddSet => sp_bin(BinOp::Add, cur_lhs, rhs_sub, target.span),
                        AssignOp::SubSet => sp_bin(BinOp::Sub, cur_lhs, rhs_sub, target.span),
                        AssignOp::MulSet => sp_bin(BinOp::Mul, cur_lhs, rhs_sub, target.span),
                        _ => return None,
                    };
                    p.env.insert(lhs.clone(), new_val);
                }
            }
            Stmt::Expr { expr, .. } => {
                paths = extract_spacer_expr_paths(expr, paths, fresh_counter, in_loop_asserts)?;
            }
            _ => return None,
        }
        if paths.len() > MAX_SPACER_PATHS {
            return None;
        }
    }
    if let Some(tail) = &blk.tail {
        paths = extract_spacer_expr_paths(tail, paths, fresh_counter, in_loop_asserts)?;
    }
    Some(paths)
}

fn extract_spacer_expr_paths(
    expr: &Expr,
    paths: Vec<SpacerPath>,
    fresh_counter: &mut usize,
    in_loop_asserts: &mut Vec<Expr>,
) -> Option<Vec<SpacerPath>> {
    match &expr.kind {
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let mut next_paths = Vec::new();
            for p in paths {
                let mut then_p = p.clone();
                let mut else_p = p;
                if is_spacer_pure_expr(cond) {
                    let g_sub = sp_subst(cond, &then_p.env);
                    then_p.conds.push(g_sub.clone());
                    else_p.conds.push(sp_not(g_sub, cond.span));
                }
                let then_out = extract_spacer_block_paths(
                    then_block,
                    vec![then_p],
                    fresh_counter,
                    in_loop_asserts,
                )?;
                let else_out = if let Some(eb) = else_branch {
                    extract_spacer_expr_paths(eb, vec![else_p], fresh_counter, in_loop_asserts)?
                } else {
                    vec![else_p]
                };
                next_paths.extend(then_out);
                next_paths.extend(else_out);
                if next_paths.len() > MAX_SPACER_PATHS {
                    return None;
                }
            }
            Some(next_paths)
        }
        ExprKind::Block(b) => {
            extract_spacer_block_paths(b, paths, fresh_counter, in_loop_asserts)
        }
        _ if is_spacer_pure_expr(expr) => Some(paths),
        _ => None,
    }
}

/// Collects post-loop `assert`s and substituted `ensures` goals following the `while` at `loop_span`.
fn collect_post_loop_goals(f: &FnDecl, loop_span: Span) -> Vec<Expr> {
    let mut goals = Vec::new();
    let mut after_loop = false;
    let mut post_env: BTreeMap<String, Expr> = BTreeMap::new();
    let mut post_ret: Option<Expr> = None;

    for stmt in &f.body.stmts {
        if !after_loop {
            if let Stmt::While { span, .. } = stmt
                && *span == loop_span
            {
                after_loop = true;
            }
            continue;
        }
        match stmt {
            Stmt::Let { name, value, .. } => {
                if is_spacer_pure_expr(value) {
                    let v = sp_subst(value, &post_env);
                    post_env.insert(name.clone(), v);
                } else {
                    // Stop post-loop symbolic substitution on complex side-effecting statements.
                    break;
                }
            }
            Stmt::Assert { cond: expr, .. } => {
                if is_spacer_pure_expr(expr) {
                    goals.push(sp_subst(expr, &post_env));
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if is_spacer_pure_expr(v) {
                    post_ret = Some(sp_subst(v, &post_env));
                }
                break;
            }
            _ => break,
        }
    }
    if after_loop {
        if post_ret.is_none()
            && let Some(tail) = f.body.tail.as_deref()
            && is_spacer_pure_expr(tail)
        {
            post_ret = Some(sp_subst(tail, &post_env));
        }
        if let Some(ret_expr) = post_ret {
            let mut rmap = BTreeMap::new();
            rmap.insert("result".to_string(), ret_expr);
            for ens in &f.ensures {
                let sub = sp_subst(ens, &rmap);
                if is_spacer_pure_expr(&sub) {
                    goals.push(sub);
                }
            }
        }
    }
    goals
}

pub(super) fn is_spacer_retryable_diag_code(code: &str) -> bool {
    matches!(
        code,
        "E0412"
            | "E0413"
            | "E0414"
            | "E0415"
            | "E0430"
            | "E0431"
            | "E0432"
            | "E0433"
            | "E0622"
            | "V1002"
            | "V1003"
            | "V1004"
    )
}

impl CheckerCtx {
    pub(super) fn is_plain_int_var(&self, name: &str, var_types: &BTreeMap<String, TypeExpr>) -> bool {
        let Some(ty) = var_types.get(name) else {
            return false;
        };
        let base = self.resolve_base_type(ty);
        matches!(
            base,
            TypeExpr::Named { ref name, ref args, .. }
                if args.is_empty() && matches!(name.as_str(), "Int" | "Int64")
        )
    }

    /// Synthesizes candidate loop invariants for failing unannotated/under-annotated pure-scalar
    /// `while` loops in `f` via Z3 Spacer CHC. Returned candidates are UNTRUSTED and MUST be
    /// re-verified by `check_stmt_while` Base Case + Inductive Step on retry!
    pub(super) fn synthesize_spacer_invs_for_fn(
        &self,
        f: &FnDecl,
        snapshots: &[SpacerLoopSnapshot],
    ) -> BTreeMap<(usize, usize), Vec<Expr>> {
        let mut result = BTreeMap::new();
        for snap in snapshots.iter().take(2) {
            if snap.mutated.is_empty() || !is_spacer_pure_expr(&snap.cond) {
                continue;
            }
            if !snap
                .mutated
                .iter()
                .all(|v| self.is_plain_int_var(v, &snap.var_types))
            {
                continue;
            }

            let sp = snap.span;
            let mut init_env = BTreeMap::new();
            for v in &snap.mutated {
                init_env.insert(v.clone(), sp_ident(v, sp));
            }
            let mut fresh_counter = 0usize;
            let mut safety_goals = Vec::new();
            let Some(paths) = extract_spacer_block_paths(
                &snap.body,
                vec![SpacerPath {
                    conds: Vec::new(),
                    env: init_env,
                    fresh_vars: Vec::new(),
                }],
                &mut fresh_counter,
                &mut safety_goals,
            ) else {
                continue;
            };
            if paths.is_empty() {
                continue;
            }

            let post_goals = collect_post_loop_goals(f, snap.span);
            if post_goals.is_empty() && safety_goals.is_empty() {
                continue;
            }

            // Build ordered state variable vector: mutated vars + referenced plain-Int immutable vars.
            let mut state_set: BTreeSet<String> = snap.mutated.clone();
            let mut ref_idents = BTreeSet::new();
            collect_all_idents_expr(&snap.cond, &mut ref_idents);
            collect_all_idents_block(&snap.body, &mut ref_idents);
            for g in post_goals.iter().chain(safety_goals.iter()) {
                collect_all_idents_expr(g, &mut ref_idents);
            }
            for r in ref_idents {
                if self.is_plain_int_var(&r, &snap.var_types) {
                    state_set.insert(r);
                }
            }
            // Pull in one hop of entry-premise plain-Int variables linked to `state_set`.
            for (p, psubst) in &snap.pre_smt_premises {
                if !psubst.is_empty() || !is_spacer_pure_expr(p) {
                    continue;
                }
                let mut pids = BTreeSet::new();
                collect_all_idents_expr(p, &mut pids);
                if !pids.is_disjoint(&state_set)
                    && pids.iter().all(|v| self.is_plain_int_var(v, &snap.var_types))
                {
                    state_set.extend(pids);
                }
            }
            if state_set.is_empty() || state_set.len() > MAX_SPACER_VARS {
                continue;
            }
            let state_vars: Vec<String> = state_set.into_iter().collect();
            let state_var_set: BTreeSet<&str> = state_vars.iter().map(String::as_str).collect();

            // Build initiation premises from `pre_env` exact/bounded intervals + `pre_smt_premises`.
            let mut init_premises = Vec::new();
            for v in &state_vars {
                let iv = snap.pre_env.get_int(v).interval;
                if let Some(c) = iv.is_exact()
                    && let Ok(c64) = i64::try_from(c)
                {
                    init_premises.push(sp_bin(BinOp::Eq, sp_ident(v, sp), sp_int(c64, sp), sp));
                } else {
                    if !iv.is_unbounded_min()
                        && iv.min > i64::MIN as i128 / 2
                        && let Ok(lo64) = i64::try_from(iv.min)
                    {
                        init_premises.push(sp_bin(BinOp::Ge, sp_ident(v, sp), sp_int(lo64, sp), sp));
                    }
                    if !iv.is_unbounded_max()
                        && iv.max < i64::MAX as i128 / 2
                        && let Ok(hi64) = i64::try_from(iv.max)
                    {
                        init_premises.push(sp_bin(BinOp::Le, sp_ident(v, sp), sp_int(hi64, sp), sp));
                    }
                }
            }
            for (p, psubst) in &snap.pre_smt_premises {
                if !psubst.is_empty() || !is_spacer_pure_expr(p) {
                    continue;
                }
                let mut pids = BTreeSet::new();
                collect_all_idents_expr(p, &mut pids);
                if pids.iter().all(|v| state_var_set.contains(v.as_str())) {
                    init_premises.push(p.clone());
                }
            }

            // Filter goals to those whose free variables are all inside `state_vars`.
            let filter_goals = |gs: Vec<Expr>| -> Vec<Expr> {
                gs.into_iter()
                    .filter(|g| {
                        let mut gids = BTreeSet::new();
                        collect_all_idents_expr(g, &mut gids);
                        gids.iter().all(|v| state_var_set.contains(v.as_str()))
                    })
                    .collect()
            };
            let post_goals = filter_goals(post_goals);
            let safety_goals = filter_goals(safety_goals);
            if post_goals.is_empty() && safety_goals.is_empty() {
                continue;
            }

            let mut spacer_paths = Vec::with_capacity(paths.len());
            let mut paths_ok = true;
            for p in paths {
                let mut next_state = Vec::with_capacity(state_vars.len());
                for v in &state_vars {
                    let nv = p
                        .env
                        .get(v)
                        .cloned()
                        .unwrap_or_else(|| sp_ident(v, sp));
                    let mut nids = BTreeSet::new();
                    collect_all_idents_expr(&nv, &mut nids);
                    let fresh_set: BTreeSet<&str> = p.fresh_vars.iter().map(String::as_str).collect();
                    if !nids
                        .iter()
                        .all(|id| state_var_set.contains(id.as_str()) || fresh_set.contains(id.as_str()))
                    {
                        paths_ok = false;
                        break;
                    }
                    next_state.push(nv);
                }
                if !paths_ok {
                    break;
                }
                spacer_paths.push(SpacerTransitionPath {
                    conds: p.conds,
                    next_state,
                    fresh_vars: p.fresh_vars,
                });
            }
            if !paths_ok {
                continue;
            }

            let problem = SpacerLoopProblem {
                state_vars,
                init_premises,
                loop_cond: snap.cond.clone(),
                paths: spacer_paths,
                post_goals,
                safety_goals,
                span: sp,
                timeout_ms: 1500,
                rlimit: 500_000,
            };

            if let SpacerOutcome::Synthesized(invs) = synthesize_loop_invariant(&problem) {
                result.insert((sp.start, sp.end), invs);
            }
        }
        result
    }
}
