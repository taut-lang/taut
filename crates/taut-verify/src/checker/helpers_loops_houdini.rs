//! Compiler-Native Houdini Inductive Loop-Invariant Synthesis (`helpers_loops_houdini.rs`).
//!
//! Implements Flanagan & Leino's sound greatest-fixpoint weakening algorithm (Houdini) over
//! unannotated pure-scalar `while` loops:
//!   1. Extracts exact symbolic execution paths `(path_cond, post_state)` for straight-line and
//!      `if/else` bodies (strictly fail-closed on nested loops, early exits, container/field
//!      mutations, or side-effecting calls). Non-encodable `if` guards and nondet RHS calls are
//!      soundly over-approximated with unconstrained branches / fresh symbolic variables, and
//!      `assert`/`ghost` statements are NEVER assumed during synthesis (zero circularity).
//!   2. Generates bounded relational, affine step-conservation, counter-sum, parity,
//!      guard-disjunction, overshoot-slack, and piecewise `if`-threshold candidate templates.
//!   3. Filters candidates by Base Case (L0 or Z3 over entry premises).
//!   4. Runs bounded greatest-fixpoint Z3 weakening: every surviving candidate MUST be mutually
//!      inductive across EVERY symbolic path. If the fixpoint does not converge within the
//!      round budget, fails closed and returns an empty invariant list.

use super::*;
use crate::smt::SmtOutcome;

const MAX_HOUDINI_MUTATED: usize = 7;
const MAX_HOUDINI_PATHS: usize = 8;
const MAX_HOUDINI_CANDIDATES: usize = 72;
const MAX_HOUDINI_ROUNDS: usize = 5;

#[derive(Clone)]
struct SymPath {
    conds: Vec<Expr>,
    env: BTreeMap<String, Expr>,
    bool_conds: BTreeMap<String, Expr>,
    fresh_vars: Vec<String>,
}

fn mk_ident(name: &str, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Ident(name.to_string()),
        span: sp,
        id: Default::default(),
    }
}

fn mk_int(v: i128, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Int(v as i64),
        span: sp,
        id: Default::default(),
    }
}

fn mk_bin(op: BinOp, left: Expr, right: Expr, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        span: sp,
        id: Default::default(),
    }
}

fn mk_not(inner: Expr, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Unary {
            op: UnOp::Not,
            expr: Box::new(inner),
        },
        span: sp,
        id: Default::default(),
    }
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

fn expr_to_key(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Int(n) => n.to_string(),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Ident(s) => s.clone(),
        ExprKind::Unary { op, expr } => format!("({:?} {})", op, expr_to_key(expr)),
        ExprKind::Binary { op, left, right } => {
            format!("({:?} {} {})", op, expr_to_key(left), expr_to_key(right))
        }
        _ => format!("{:?}", e.kind),
    }
}

fn subst_expr_map(expr: &Expr, env: &BTreeMap<String, Expr>) -> Expr {
    match &expr.kind {
        ExprKind::Ident(s) => env.get(s).cloned().unwrap_or_else(|| expr.clone()),
        ExprKind::Unary { op, expr: inner } => Expr {
            kind: ExprKind::Unary {
                op: *op,
                expr: Box::new(subst_expr_map(inner, env)),
            },
            span: expr.span,
            id: Default::default(),
        },
        ExprKind::Binary { op, left, right } => Expr {
            kind: ExprKind::Binary {
                op: *op,
                left: Box::new(subst_expr_map(left, env)),
                right: Box::new(subst_expr_map(right, env)),
            },
            span: expr.span,
            id: Default::default(),
        },
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } if then_block.stmts.is_empty() && then_block.tail.is_some() => Expr {
            kind: ExprKind::If {
                cond: Box::new(subst_expr_map(cond, env)),
                then_block: Block {
                    stmts: Vec::new(),
                    tail: then_block
                        .tail
                        .as_deref()
                        .map(|t| Box::new(subst_expr_map(t, env))),
                    span: then_block.span,
                },
                else_branch: else_branch
                    .as_deref()
                    .map(|eb| Box::new(subst_expr_map(eb, env))),
            },
            span: expr.span,
            id: Default::default(),
        },
        _ => expr.clone(),
    }
}

/// Checks whether `expr` is strictly a pure linear/modulo integer/bool expression safe for
/// Houdini symbolic substitution (no calls, casts, bitwise ops, floats, or container ops).
fn is_pure_houdini_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnOp::Neg | UnOp::Not) && is_pure_houdini_expr(inner)
        }
        ExprKind::Binary { op, left, right } => {
            let ok_op = matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or
                    | BinOp::Implies
            ) || (matches!(op, BinOp::Mul)
                && (matches!(left.kind, ExprKind::Int(_))
                    || matches!(right.kind, ExprKind::Int(_))))
                || (matches!(op, BinOp::Mod)
                    && matches!(right.kind, ExprKind::Int(d) if d != 0));
            ok_op && is_pure_houdini_expr(left) && is_pure_houdini_expr(right)
        }
        _ => false,
    }
}

fn eval_const_int_expr(expr: &Expr) -> Option<i128> {
    match &expr.kind {
        ExprKind::Int(k) => Some(i128::from(*k)),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => eval_const_int_expr(inner)?.checked_neg(),
        ExprKind::Binary { op, left, right } => {
            let l = eval_const_int_expr(left)?;
            let r = eval_const_int_expr(right)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_const_delta(expr: &Expr, var: &str) -> Option<i128> {
    match &expr.kind {
        ExprKind::Ident(s) if s == var => Some(0),
        ExprKind::Binary {
            op: BinOp::Add,
            left,
            right,
        } => {
            if let (ExprKind::Ident(s), Some(k)) = (&left.kind, eval_const_int_expr(right))
                && s == var
            {
                return Some(k);
            }
            if let (Some(k), ExprKind::Ident(s)) = (eval_const_int_expr(left), &right.kind)
                && s == var
            {
                return Some(k);
            }
            if let (Some(d1), Some(k)) = (eval_const_delta(left, var), eval_const_int_expr(right)) {
                return d1.checked_add(k);
            }
            if let (Some(k), Some(d2)) = (eval_const_int_expr(left), eval_const_delta(right, var)) {
                return d2.checked_add(k);
            }
            None
        }
        ExprKind::Binary {
            op: BinOp::Sub,
            left,
            right,
        } => {
            if let (ExprKind::Ident(s), Some(k)) = (&left.kind, eval_const_int_expr(right))
                && s == var
            {
                return k.checked_neg();
            }
            if let (Some(d1), Some(k)) = (eval_const_delta(left, var), eval_const_int_expr(right)) {
                return d1.checked_sub(k);
            }
            None
        }
        _ => None,
    }
}

fn collect_houdini_consts_and_guards(
    expr: &Expr,
    consts: &mut BTreeSet<i128>,
    thresholds: &mut Vec<(String, Expr)>,
) {
    match &expr.kind {
        ExprKind::Int(n) if n.abs() <= 1_000_000 => {
            consts.insert(i128::from(*n));
        }
        ExprKind::Unary { expr: inner, .. } => {
            collect_houdini_consts_and_guards(inner, consts, thresholds);
        }
        ExprKind::Binary { op, left, right } => {
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                if let ExprKind::Ident(v) = &left.kind
                    && is_pure_houdini_expr(right)
                {
                    thresholds.push((v.clone(), (**right).clone()));
                }
                if let ExprKind::Ident(v) = &right.kind
                    && is_pure_houdini_expr(left)
                {
                    thresholds.push((v.clone(), (**left).clone()));
                }
            }
            collect_houdini_consts_and_guards(left, consts, thresholds);
            collect_houdini_consts_and_guards(right, consts, thresholds);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_houdini_consts_and_guards(cond, consts, thresholds);
            collect_houdini_block_hints(then_block, consts, thresholds);
            if let Some(eb) = else_branch {
                collect_houdini_consts_and_guards(eb, consts, thresholds);
            }
        }
        ExprKind::Block(b) => collect_houdini_block_hints(b, consts, thresholds),
        _ => {}
    }
}

fn collect_houdini_block_hints(
    blk: &Block,
    consts: &mut BTreeSet<i128>,
    thresholds: &mut Vec<(String, Expr)>,
) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } => collect_houdini_consts_and_guards(value, consts, thresholds),
            Stmt::Assign { value, .. } => {
                collect_houdini_consts_and_guards(value, consts, thresholds);
            }
            Stmt::Expr { expr, .. } => collect_houdini_consts_and_guards(expr, consts, thresholds),
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_houdini_consts_and_guards(t, consts, thresholds);
    }
}

/// Checks if `blk` contains any `assert`, division, modulo, or array indexing that could
/// benefit from compiler-native Houdini loop-invariant synthesis.
fn block_needs_houdini_synthesis(blk: &Block) -> bool {
    fn expr_check(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Index { .. } => true,
            ExprKind::Binary { op, left, right } => {
                matches!(op, BinOp::Div | BinOp::Mod) || expr_check(left) || expr_check(right)
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::Cast { expr: inner, .. } => expr_check(inner),
            ExprKind::Call { callee, args } => {
                expr_check(callee) || args.iter().any(|a| expr_check(&a.value))
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                expr_check(cond)
                    || block_needs_houdini_synthesis(then_block)
                    || else_branch.as_deref().is_some_and(expr_check)
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => block_needs_houdini_synthesis(b),
            ExprKind::Match { scrutinee, arms } => {
                expr_check(scrutinee)
                    || arms
                        .iter()
                        .any(|a| a.guard.as_ref().is_some_and(expr_check) || expr_check(&a.body))
            }
            _ => false,
        }
    }
    for s in &blk.stmts {
        match s {
            Stmt::Assert { .. } | Stmt::Ghost { .. } => return true,
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => {
                if expr_check(value) {
                    return true;
                }
            }
            Stmt::Assign { target, value, .. } => {
                if expr_check(target) || expr_check(value) {
                    return true;
                }
            }
            Stmt::Expr { expr, .. } | Stmt::Return { value: Some(expr), .. } => {
                if expr_check(expr) {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_check(cond) || block_needs_houdini_synthesis(body) {
                    return true;
                }
            }
            Stmt::For { iter, body, .. } => {
                if expr_check(iter) || block_needs_houdini_synthesis(body) {
                    return true;
                }
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                if block_needs_houdini_synthesis(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    blk.tail.as_deref().is_some_and(expr_check)
}

/// Recognizes canonical boolean-to-int lowering `if g { 1 } else { 0 }` (or reversed `0`/`1`)
/// and returns `(pure_cond, inverted)`.
fn extract_if_bool_to_int(expr: &Expr) -> Option<(&Expr, bool)> {
    let ExprKind::If {
        cond,
        then_block,
        else_branch: Some(else_e),
    } = &expr.kind
    else {
        return None;
    };
    if !then_block.stmts.is_empty() {
        return None;
    }
    let Some(t_tail) = then_block.tail.as_deref() else {
        return None;
    };
    let e_tail = match &else_e.kind {
        ExprKind::Block(b) if b.stmts.is_empty() => b.tail.as_deref()?,
        _ => else_e.as_ref(),
    };
    match (&t_tail.kind, &e_tail.kind) {
        (ExprKind::Int(1), ExprKind::Int(0)) => Some((cond.as_ref(), false)),
        (ExprKind::Int(0), ExprKind::Int(1)) => Some((cond.as_ref(), true)),
        _ => None,
    }
}

/// Resolves a branch condition `cond` through `p.bool_conds` (e.g. `_cmp != 0` where
/// `_cmp = if g { 1 } else { 0 }` resolves directly back to `g`, and `_cmp == 0` to `!g`).
fn resolve_path_guard(cond: &Expr, p: &SymPath) -> Option<Expr> {
    if let ExprKind::Binary {
        op: op @ (BinOp::Ne | BinOp::Eq),
        left,
        right,
    } = &cond.kind
    {
        let (vname, is_zero) = match (&left.kind, &right.kind) {
            (ExprKind::Ident(s), ExprKind::Int(0)) | (ExprKind::Int(0), ExprKind::Ident(s)) => {
                (s.as_str(), true)
            }
            _ => ("", false),
        };
        if is_zero && let Some(g) = p.bool_conds.get(vname) {
            return Some(if *op == BinOp::Ne {
                g.clone()
            } else {
                mk_not(g.clone(), cond.span)
            });
        }
    }
    if is_pure_houdini_expr(cond) {
        Some(subst_expr_map(cond, &p.env))
    } else {
        None
    }
}

fn extract_symbolic_block_paths(
    blk: &Block,
    mut paths: Vec<SymPath>,
    fresh_counter: &mut usize,
) -> Option<Vec<SymPath>> {
    for stmt in &blk.stmts {
        match stmt {
            // Soundness rule: NEVER assume `assert` or `ghost` statements during synthesis!
            Stmt::Assert { .. } | Stmt::Ghost { .. } => {}
            Stmt::Let { name, value, .. } => {
                for p in &mut paths {
                    if let Some((g, inverted)) = extract_if_bool_to_int(value)
                        && is_pure_houdini_expr(g)
                    {
                        let g_sub = subst_expr_map(g, &p.env);
                        let eff_g = if inverted {
                            mk_not(g_sub, value.span)
                        } else {
                            g_sub
                        };
                        p.bool_conds.insert(name.clone(), eff_g);
                        *fresh_counter += 1;
                        let fv = format!("__h_sym_{}", *fresh_counter);
                        p.fresh_vars.push(fv.clone());
                        p.env.insert(name.clone(), mk_ident(&fv, value.span));
                    } else if is_pure_houdini_expr(value) {
                        let rhs = subst_expr_map(value, &p.env);
                        p.bool_conds.remove(name);
                        p.env.insert(name.clone(), rhs);
                    } else {
                        // Sound over-approximation for nondet / opaque call RHS: fresh symbolic int.
                        p.bool_conds.remove(name);
                        *fresh_counter += 1;
                        let fv = format!("__h_sym_{}", *fresh_counter);
                        p.fresh_vars.push(fv.clone());
                        p.env.insert(name.clone(), mk_ident(&fv, value.span));
                    }
                }
            }
            Stmt::Assign { target, op, value, .. } => {
                let ExprKind::Ident(lhs) = &target.kind else {
                    return None;
                };
                for p in &mut paths {
                    let rhs_sub = if is_pure_houdini_expr(value) {
                        subst_expr_map(value, &p.env)
                    } else if *op == AssignOp::Set {
                        *fresh_counter += 1;
                        let fv = format!("__h_sym_{}", *fresh_counter);
                        p.fresh_vars.push(fv.clone());
                        mk_ident(&fv, value.span)
                    } else {
                        return None;
                    };
                    let cur_lhs = p
                        .env
                        .get(lhs)
                        .cloned()
                        .unwrap_or_else(|| mk_ident(lhs, target.span));
                    let new_val = match op {
                        AssignOp::Set => rhs_sub,
                        AssignOp::AddSet => mk_bin(BinOp::Add, cur_lhs, rhs_sub, target.span),
                        AssignOp::SubSet => mk_bin(BinOp::Sub, cur_lhs, rhs_sub, target.span),
                        AssignOp::MulSet if matches!(value.kind, ExprKind::Int(_)) => {
                            mk_bin(BinOp::Mul, cur_lhs, rhs_sub, target.span)
                        }
                        _ => return None,
                    };
                    p.bool_conds.remove(lhs);
                    p.env.insert(lhs.clone(), new_val);
                }
            }
            Stmt::Expr { expr, .. } => {
                paths = extract_symbolic_expr_paths(expr, paths, fresh_counter)?;
            }
            _ => return None,
        }
        if paths.len() > MAX_HOUDINI_PATHS {
            return None;
        }
    }
    if let Some(tail) = &blk.tail {
        paths = extract_symbolic_expr_paths(tail, paths, fresh_counter)?;
    }
    Some(paths)
}

fn extract_symbolic_expr_paths(
    expr: &Expr,
    paths: Vec<SymPath>,
    fresh_counter: &mut usize,
) -> Option<Vec<SymPath>> {
    match &expr.kind {
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let mut next_paths = Vec::new();
            for p in paths {
                let resolved_g = resolve_path_guard(cond, &p);
                let mut then_p = p.clone();
                let mut else_p = p;
                if let Some(g_sub) = resolved_g {
                    then_p.conds.push(g_sub.clone());
                    else_p.conds.push(mk_not(g_sub, cond.span));
                }
                let then_out = extract_symbolic_block_paths(then_block, vec![then_p], fresh_counter)?;
                let else_out = if let Some(eb) = else_branch {
                    extract_symbolic_expr_paths(eb, vec![else_p], fresh_counter)?
                } else {
                    vec![else_p]
                };
                next_paths.extend(then_out);
                next_paths.extend(else_out);
                if next_paths.len() > MAX_HOUDINI_PATHS {
                    return None;
                }
            }
            Some(next_paths)
        }
        ExprKind::Block(b) => extract_symbolic_block_paths(b, paths, fresh_counter),
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => Some(paths),
        _ if is_pure_houdini_expr(expr) => Some(paths),
        _ => None,
    }
}

impl CheckerCtx {
    fn houdini_build_base_query(
        &self,
        smt_int_vars: &BTreeSet<String>,
        extra_vars: &[String],
        premises: &[(Expr, BTreeMap<String, String>)],
    ) -> SmtQuery {
        let mut q = self.new_smt_query();
        q.speculative = true;
        q.need_model = false;
        q.rlimit = 60_000;
        self.declare_query_vars(&mut q, smt_int_vars);
        for ev in extra_vars {
            q.declare_int(ev.clone());
        }
        for (p, psubst) in premises {
            if self.expr_smt_encodable(p) {
                let _ = q.add_premise_expr(p, psubst);
            }
        }
        q
    }

    fn houdini_prove_z3_batch(
        &self,
        smt_int_vars: &BTreeSet<String>,
        extra_vars: &[String],
        premises: &[(Expr, BTreeMap<String, String>)],
        goals: &[Expr],
        conjunctive: bool,
    ) -> Vec<bool> {
        if goals.is_empty() {
            return Vec::new();
        }
        let base_q = self.houdini_build_base_query(smt_int_vars, extra_vars, premises);
        let mut enc_indices = Vec::with_capacity(goals.len());
        let mut enc_goals = Vec::with_capacity(goals.len());
        for (idx, g) in goals.iter().enumerate() {
            if !self.expr_smt_encodable(g) {
                continue;
            }
            let mut q_enc = base_q.clone();
            if q_enc.set_goal_expr(g, &BTreeMap::new()).is_ok() {
                enc_indices.push(idx);
                enc_goals.push(q_enc.goal);
            }
        }
        let mut proved = vec![false; goals.len()];
        if enc_goals.is_empty() {
            return proved;
        }
        let outcomes = base_q.solve_goals_batch(
            &enc_goals,
            taut_prove::smt::BatchSolveOpts {
                conjunctive,
                fetch_model: false,
            },
        );
        for (idx, out) in enc_indices.into_iter().zip(outcomes) {
            proved[idx] = out == SmtOutcome::Proved;
        }
        proved
    }

    /// Sound compiler-native Houdini inductive loop-invariant synthesis.
    /// Returns ONLY invariants mathematically proved by Base Case + Mutual Inductive Step fixpoint.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn synthesize_houdini_loop_invariants(
        &self,
        cur_fn: &FnDecl,
        cond: &Expr,
        body: &Block,
        mutated: &BTreeSet<String>,
        pre_env: &L0Env,
        pre_smt_vars: &BTreeSet<String>,
        pre_smt_premises: &[(Expr, BTreeMap<String, String>)],
        canonical_invs: &[Expr],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Vec<Expr> {
        if mutated.is_empty() || mutated.len() > MAX_HOUDINI_MUTATED {
            return Vec::new();
        }
        let is_checkfree = cur_fn.attrs.iter().any(|a| a.name == "verify.checkfree");
        if !is_checkfree
            && cur_fn.ensures.is_empty()
            && !block_needs_houdini_synthesis(&cur_fn.body)
        {
            return Vec::new();
        }
        // Only operate on pure unbounded signed `Int` / `Int64` mutated variables (never narrow
        // wrapping types or containers/floats/bools) to keep QF_LIA reasoning 100% exact.
        let mut mut_vars: Vec<String> = Vec::new();
        for v in mutated {
            let Some(ty) = var_types.get(v) else {
                return Vec::new();
            };
            let base = self.resolve_base_type(ty);
            let is_plain_int = matches!(
                base,
                TypeExpr::Named { ref name, ref args, .. }
                    if args.is_empty() && matches!(name.as_str(), "Int" | "Int64")
            );
            if !is_plain_int {
                return Vec::new();
            }
            mut_vars.push(v.clone());
        }
        let cond_pure = is_pure_houdini_expr(cond);

        // 1. Extract exact symbolic transition paths for `body` (fail-closed on unsupported stmts).
        let sp = cond.span;
        let mut init_map = BTreeMap::new();
        for v in &mut_vars {
            init_map.insert(v.clone(), mk_ident(v, sp));
        }
        let mut fresh_counter = 0usize;
        let Some(paths) = extract_symbolic_block_paths(
            body,
            vec![SymPath {
                conds: Vec::new(),
                env: init_map,
                bool_conds: BTreeMap::new(),
                fresh_vars: Vec::new(),
            }],
            &mut fresh_counter,
        ) else {
            return Vec::new();
        };
        if paths.is_empty() {
            return Vec::new();
        }

        // Collect loop-immutable integer variables referenced in `cond`, `body`, or entry premises.
        let mut referenced = BTreeSet::new();
        collect_all_idents_expr(cond, &mut referenced);
        collect_all_idents_block(body, &mut referenced);
        let mut imm_vars: Vec<String> = Vec::new();
        for v in &referenced {
            if mutated.contains(v) {
                continue;
            }
            if let Some(ty) = var_types.get(v) {
                let base = self.resolve_base_type(ty);
                if matches!(
                    base,
                    TypeExpr::Named { ref name, ref args, .. }
                        if args.is_empty() && matches!(name.as_str(), "Int" | "Int64")
                ) {
                    imm_vars.push(v.clone());
                }
            }
        }
        // Also collect immutable initial-value aliases (`v == imm`) from entry premises.
        let mut init_const: BTreeMap<String, i128> = BTreeMap::new();
        let mut init_imm: BTreeMap<String, String> = BTreeMap::new();
        for v in &mut_vars {
            let iv = pre_env.eval_abs_int(&mk_ident(v, sp), None).interval;
            if iv.min == iv.max && iv.min.abs() <= 1_000_000 {
                init_const.insert(v.clone(), iv.min);
            }
        }
        for (p, psubst) in pre_smt_premises {
            if !psubst.is_empty() {
                continue;
            }
            if let ExprKind::Binary {
                op: BinOp::Eq,
                left,
                right,
            } = &p.kind
            {
                if let (ExprKind::Ident(l), ExprKind::Ident(r)) = (&left.kind, &right.kind) {
                    // Only record symbolic immutable init aliases when the mutated variable does
                    // NOT already have a known constant initial value (e.g. `var i = nd; i = 1`).
                    if mutated.contains(l)
                        && !init_const.contains_key(l)
                        && !mutated.contains(r)
                        && var_types.contains_key(r)
                    {
                        init_imm.entry(l.clone()).or_insert_with(|| r.clone());
                        if !imm_vars.contains(r) {
                            imm_vars.push(r.clone());
                        }
                    } else if mutated.contains(r)
                        && !init_const.contains_key(r)
                        && !mutated.contains(l)
                        && var_types.contains_key(l)
                    {
                        init_imm.entry(r.clone()).or_insert_with(|| l.clone());
                        if !imm_vars.contains(l) {
                            imm_vars.push(l.clone());
                        }
                    }
                }
            }
        }
        imm_vars.truncate(4);

        let mut consts = BTreeSet::new();
        let mut thresholds: Vec<(String, Expr)> = Vec::new();
        // Harvest body & resolved symbolic path guards FIRST so branch split thresholds
        // (e.g. `if x < 50`) take priority over the outer loop guard threshold (`x < 100`).
        for p in &paths {
            for pc in &p.conds {
                collect_houdini_consts_and_guards(pc, &mut consts, &mut thresholds);
            }
        }
        collect_houdini_block_hints(body, &mut consts, &mut thresholds);
        collect_houdini_consts_and_guards(cond, &mut consts, &mut thresholds);
        // Filter out any threshold whose RHS references loop-body-local or fresh symbolic
        // `__h_sym_*` variables not in scope at loop entry (prevents undeclared SMT symbols).
        thresholds.retain(|(xv, t_expr)| {
            if !mutated.contains(xv) {
                return false;
            }
            let mut t_idents = BTreeSet::new();
            collect_all_idents_expr(t_expr, &mut t_idents);
            t_idents.iter().all(|id| {
                !id.starts_with("__h_sym_")
                    && (pre_smt_vars.contains(id) || self.smt.smt_const_ints.contains_key(id))
            })
        });
        let const_list: Vec<i128> = consts.into_iter().take(6).collect();

        // 2. Generate bounded, deduplicated candidate templates.
        let mut cands: Vec<Expr> = Vec::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut push_cand = |e: Expr| {
            if cands.len() >= MAX_HOUDINI_CANDIDATES {
                return;
            }
            let k = expr_to_key(&e);
            if seen.insert(k) {
                cands.push(e);
            }
        };

        // 2a. Sign, initial-value, constant-threshold & parity bounds per mutated var.
        for v in &mut_vars {
            let ve = mk_ident(v, sp);
            push_cand(mk_bin(BinOp::Ge, ve.clone(), mk_int(0, sp), sp));
            push_cand(mk_bin(BinOp::Ge, ve.clone(), mk_int(1, sp), sp));
            push_cand(mk_bin(BinOp::Le, ve.clone(), mk_int(0, sp), sp));
            if let Some(&c0) = init_const.get(v) {
                if c0 != 0 && c0 != 1 {
                    push_cand(mk_bin(BinOp::Ge, ve.clone(), mk_int(c0, sp), sp));
                    push_cand(mk_bin(BinOp::Le, ve.clone(), mk_int(c0, sp), sp));
                }
            }
            for &c in &const_list {
                if c != 0 && c != 1 {
                    push_cand(mk_bin(BinOp::Le, ve.clone(), mk_int(c, sp), sp));
                    push_cand(mk_bin(BinOp::Ge, ve.clone(), mk_int(c, sp), sp));
                }
            }
            // Parity if all paths change `v` by an even constant delta.
            let all_even_delta = paths.iter().all(|p| {
                p.env
                    .get(v)
                    .and_then(|e| eval_const_delta(e, v))
                    .is_some_and(|d| d != 0 && d % 2 == 0)
            });
            if all_even_delta {
                let rem = mk_bin(BinOp::Mod, ve.clone(), mk_int(2, sp), sp);
                push_cand(mk_bin(BinOp::Eq, rem.clone(), mk_int(0, sp), sp));
                push_cand(mk_bin(BinOp::Eq, rem, mk_int(1, sp), sp));
            }
        }

        // 2b. Pairwise octagonal bounds (`u <= v`, `v <= u`, `u == v`) & initial difference/sum conservation.
        let mut all_vars = mut_vars.clone();
        all_vars.extend(imm_vars.iter().cloned());
        for i in 0..all_vars.len() {
            for j in (i + 1)..all_vars.len() {
                let (u, v) = (&all_vars[i], &all_vars[j]);
                if !mutated.contains(u) && !mutated.contains(v) {
                    continue;
                }
                let ue = mk_ident(u, sp);
                let ve = mk_ident(v, sp);
                push_cand(mk_bin(BinOp::Le, ue.clone(), ve.clone(), sp));
                push_cand(mk_bin(BinOp::Ge, ue.clone(), ve.clone(), sp));
                push_cand(mk_bin(BinOp::Eq, ue.clone(), ve.clone(), sp));
                // Initial difference/sum conservation `u - v == u0 - v0` & `u + v == u0 + v0`
                let init_expr_of = |name: &str| -> Option<Expr> {
                    if let Some(&c) = init_const.get(name) {
                        Some(mk_int(c, sp))
                    } else {
                        init_imm.get(name).map(|s| mk_ident(s, sp))
                    }
                };
                if let (Some(u0e), Some(v0e)) = (init_expr_of(u), init_expr_of(v)) {
                    push_cand(mk_bin(
                        BinOp::Eq,
                        mk_bin(BinOp::Sub, ue.clone(), ve.clone(), sp),
                        mk_bin(BinOp::Sub, u0e.clone(), v0e.clone(), sp),
                        sp,
                    ));
                    push_cand(mk_bin(
                        BinOp::Eq,
                        mk_bin(BinOp::Add, ue.clone(), ve.clone(), sp),
                        mk_bin(BinOp::Add, u0e, v0e, sp),
                        sp,
                    ));
                }
            }
        }

        // 2c. Exact step-derived linear conservation (`dv * u - du * v == C`) on single-path loops.
        if paths.len() == 1 {
            let p0 = &paths[0];
            let deltas: Vec<(String, i128)> = mut_vars
                .iter()
                .filter_map(|v| p0.env.get(v).and_then(|e| eval_const_delta(e, v)).map(|d| (v.clone(), d)))
                .filter(|(_, d)| *d != 0 && d.abs() <= 16)
                .collect();
            for i in 0..deltas.len() {
                for j in (i + 1)..deltas.len() {
                    let (ref u, du) = deltas[i];
                    let (ref v, dv) = deltas[j];
                    let g = gcd_i128(du, dv);
                    let a = dv / g;
                    let b = -du / g;
                    // Normalize sign so `a > 0`.
                    let (a, b) = if a < 0 { (-a, -b) } else { (a, b) };
                    if let (Some(&u0), Some(&v0)) = (init_const.get(u), init_const.get(v)) {
                        let rhs_c = a * u0 + b * v0;
                        let lhs_u = if a == 1 {
                            mk_ident(u, sp)
                        } else {
                            mk_bin(BinOp::Mul, mk_int(a, sp), mk_ident(u, sp), sp)
                        };
                        let lhs = if b > 0 {
                            let term_v = if b == 1 {
                                mk_ident(v, sp)
                            } else {
                                mk_bin(BinOp::Mul, mk_int(b, sp), mk_ident(v, sp), sp)
                            };
                            mk_bin(BinOp::Add, lhs_u, term_v, sp)
                        } else {
                            let pb = -b;
                            let term_v = if pb == 1 {
                                mk_ident(v, sp)
                            } else {
                                mk_bin(BinOp::Mul, mk_int(pb, sp), mk_ident(v, sp), sp)
                            };
                            mk_bin(BinOp::Sub, lhs_u, term_v, sp)
                        };
                        push_cand(mk_bin(BinOp::Eq, lhs, mk_int(rhs_c, sp), sp));
                    }
                }
            }
        }

        // 2d. Multi-variable sum vs counter (`a + b == k * idx + C`) across branching paths (covers `bhmr2007`!).
        if mut_vars.len() >= 3 {
            for iv in &mut_vars {
                let is_unit_counter = paths.iter().all(|p| {
                    p.env
                        .get(iv)
                        .and_then(|e| eval_const_delta(e, iv))
                        .is_some_and(|d| d == 1)
                });
                if !is_unit_counter {
                    continue;
                }
                let others: Vec<&String> = mut_vars.iter().filter(|v| *v != iv).collect();
                for i in 0..others.len() {
                    for j in (i + 1)..others.len() {
                        let (a, b) = (others[i], others[j]);
                        let mut path_sum: Option<i128> = None;
                        let mut ok = true;
                        for p in &paths {
                            let da = p.env.get(a).and_then(|e| eval_const_delta(e, a));
                            let db = p.env.get(b).and_then(|e| eval_const_delta(e, b));
                            match (da, db) {
                                (Some(x), Some(y)) => {
                                    let s = x + y;
                                    if let Some(prev) = path_sum {
                                        if prev != s {
                                            ok = false;
                                            break;
                                        }
                                    } else {
                                        path_sum = Some(s);
                                    }
                                }
                                _ => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok
                            && let Some(k) = path_sum
                            && k != 0
                            && k.abs() <= 16
                            && let (Some(&a0), Some(&b0), Some(&i0)) =
                                (init_const.get(a), init_const.get(b), init_const.get(iv))
                        {
                            let c_off = a0 + b0 - k * i0;
                            let lhs = mk_bin(BinOp::Add, mk_ident(a, sp), mk_ident(b, sp), sp);
                            let ki = if k == 1 {
                                mk_ident(iv, sp)
                            } else {
                                mk_bin(BinOp::Mul, mk_int(k, sp), mk_ident(iv, sp), sp)
                            };
                            let rhs = if c_off == 0 {
                                ki
                            } else {
                                mk_bin(BinOp::Add, ki, mk_int(c_off, sp), sp)
                            };
                            push_cand(mk_bin(BinOp::Eq, lhs, rhs, sp));
                        }
                    }
                }
            }
        }

        // 2e. Guard-disjunction templates (`cond || (v > 0)`, `cond || (v >= 0)`) — covers `gsv2008`!
        if cond_pure {
            for v in &mut_vars {
                let ve = mk_ident(v, sp);
                push_cand(mk_bin(
                    BinOp::Or,
                    cond.clone(),
                    mk_bin(BinOp::Gt, ve.clone(), mk_int(0, sp), sp),
                    sp,
                ));
                push_cand(mk_bin(
                    BinOp::Or,
                    cond.clone(),
                    mk_bin(BinOp::Ge, ve, mk_int(0, sp), sp),
                    sp,
                ));
            }
        }

        // 2f. Guard overshoot slack bound (e.g. `while j >= i { i += 2; j -= 1 }` => `i - j <= 3`).
        if cond_pure
            && let ExprKind::Binary {
                op: gop @ (BinOp::Ge | BinOp::Gt | BinOp::Le | BinOp::Lt),
                left,
                right,
            } = &cond.kind
            && let (ExprKind::Ident(lv), ExprKind::Ident(rv)) = (&left.kind, &right.kind)
            && paths.len() == 1
        {
            let p0 = &paths[0];
            let dl = p0.env.get(lv).and_then(|e| eval_const_delta(e, lv)).unwrap_or(0);
            let dr = p0.env.get(rv).and_then(|e| eval_const_delta(e, rv)).unwrap_or(0);
            let (lo_v, hi_v, slack) = match gop {
                BinOp::Ge | BinOp::Gt => (rv, lv, dr - dl),
                BinOp::Le | BinOp::Lt => (lv, rv, dl - dr),
                _ => (lv, rv, 0),
            };
            if slack > 0 && slack <= 16 {
                let diff = mk_bin(BinOp::Sub, mk_ident(lo_v, sp), mk_ident(hi_v, sp), sp);
                push_cand(mk_bin(BinOp::Le, diff, mk_int(slack, sp), sp));
            }
        }

        // 2g. Piecewise `if`-threshold implications (`x <= T ==> y == y0`, `x >= T ==> y == x`) — covers `gj2007`!
        for (xv, t_expr) in thresholds.iter().take(3) {
            if !mutated.contains(xv) {
                continue;
            }
            for yv in &mut_vars {
                if yv == xv {
                    continue;
                }
                let xe = mk_ident(xv, sp);
                let ye = mk_ident(yv, sp);
                if let Some(&y0) = init_const.get(yv) {
                    push_cand(mk_bin(
                        BinOp::Implies,
                        mk_bin(BinOp::Le, xe.clone(), t_expr.clone(), sp),
                        mk_bin(BinOp::Eq, ye.clone(), mk_int(y0, sp), sp),
                        sp,
                    ));
                }
                push_cand(mk_bin(
                    BinOp::Implies,
                    mk_bin(BinOp::Ge, xe.clone(), t_expr.clone(), sp),
                    mk_bin(BinOp::Eq, ye.clone(), xe.clone(), sp),
                    sp,
                ));
                push_cand(mk_bin(
                    BinOp::Implies,
                    mk_bin(BinOp::Ge, xe, t_expr.clone(), sp),
                    mk_bin(BinOp::Ge, ye, t_expr.clone(), sp),
                    sp,
                ));
            }
        }

        if cands.is_empty() {
            return Vec::new();
        }

        // 3. Base-Case Filter: keep only candidates proved on loop entry (L0 fast path, then
        // single batched Z3 `(push)/(pop)` session sharing `pre_smt_premises`).
        let mut l0_ok = vec![false; cands.len()];
        let mut z3_cands: Vec<(usize, Expr)> = Vec::new();
        for (idx, c) in cands.iter().enumerate() {
            if pre_env.check_predicate(c, None) == L0Result::Proved {
                l0_ok[idx] = true;
            } else {
                z3_cands.push((idx, c.clone()));
            }
        }
        if !z3_cands.is_empty() {
            let z3_exprs: Vec<Expr> = z3_cands.iter().map(|(_, c)| c.clone()).collect();
            let z3_res =
                self.houdini_prove_z3_batch(pre_smt_vars, &[], pre_smt_premises, &z3_exprs, false);
            for ((idx, _), ok) in z3_cands.into_iter().zip(z3_res) {
                if ok {
                    l0_ok[idx] = true;
                }
            }
        }
        let mut surviving: Vec<Expr> = cands
            .into_iter()
            .enumerate()
            .filter_map(|(idx, c)| l0_ok[idx].then_some(c))
            .collect();
        if surviving.is_empty() {
            return Vec::new();
        }

        // Build sound loop-invariant background premises (premises mentioning ZERO mutated vars +
        // already-proved canonical invariants).
        let mut bg_premises: Vec<(Expr, BTreeMap<String, String>)> = Vec::new();
        for (p, psubst) in pre_smt_premises {
            let mut refs = BTreeSet::new();
            collect_all_idents_expr(p, &mut refs);
            if refs.is_disjoint(mutated) {
                bg_premises.push((p.clone(), psubst.clone()));
            }
        }
        for cinv in canonical_invs {
            bg_premises.push((cinv.clone(), BTreeMap::new()));
        }

        // 4. Greatest-Fixpoint Weakening (Houdini): batch all surviving candidates per symbolic
        // path in one `(push)/(pop)` Z3 session (conjunctive on fixpoint rounds -> 1 Z3 call!).
        for round in 0..MAX_HOUDINI_ROUNDS {
            let mut alive = vec![true; surviving.len()];
            for p in &paths {
                let alive_indices: Vec<usize> = alive
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &ok)| ok.then_some(i))
                    .collect();
                if alive_indices.is_empty() {
                    break;
                }
                let mut step_premises = bg_premises.clone();
                for s in &surviving {
                    step_premises.push((s.clone(), BTreeMap::new()));
                }
                if cond_pure {
                    step_premises.push((cond.clone(), BTreeMap::new()));
                }
                for pc in &p.conds {
                    step_premises.push((pc.clone(), BTreeMap::new()));
                }
                let post_goals: Vec<Expr> = alive_indices
                    .iter()
                    .map(|&i| subst_expr_map(&surviving[i], &p.env))
                    .collect();
                let use_conj = round > 0 || alive_indices.len() <= 4;
                let res = self.houdini_prove_z3_batch(
                    pre_smt_vars,
                    &p.fresh_vars,
                    &step_premises,
                    &post_goals,
                    use_conj,
                );
                for (cand_idx, ok) in alive_indices.into_iter().zip(res) {
                    if !ok {
                        alive[cand_idx] = false;
                    }
                }
            }
            let prev_len = surviving.len();
            surviving = surviving
                .into_iter()
                .enumerate()
                .filter_map(|(i, c)| alive[i].then_some(c))
                .collect();
            if surviving.len() == prev_len {
                // Mathematical fixpoint reached: `surviving` is 100% Base + Step inductive!
                return surviving;
            }
            if surviving.is_empty() {
                return Vec::new();
            }
        }

        // Fail-Closed: did not converge to an inductive fixpoint within round budget.
        Vec::new()
    }
}
