//! Sound affine/counting loop-invariant & termination-measure inference for Lean 4 Hoare VCs
//! (`30_loop`, `D-78` Phase 3A.1).
//!
//! When a pure function with `ensures` contains an unannotated single `while` loop over scalar
//! integers, derives sound inductive counter bounds, exact pairwise affine conservation laws
//! (e.g. `acc == 2 * i`), monotonic/sandwich branch bounds, and a non-negative `decreases`
//! measure using `L0Env` + `TypeDomainResolver`. Every synthesized invariant is machine-checked
//! by Lean 4 across all three Hoare VCs (`loop0_init`, `loop0_pres`, `ensures_0`) with 0 `sorry`.

use super::loops::SymPath;
use super::{TypeDomainResolver, expr_mentions_ident};
use crate::l0::{AbsInt, Interval, L0Env, L0Result};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

fn sp0() -> Span {
    Span::new(0, 0, 0, 0)
}

fn mk_ident(name: &str) -> Expr {
    Expr::new(ExprKind::Ident(name.to_string()), sp0())
}

fn mk_int(v: i128) -> Expr {
    Expr::new(ExprKind::Int(v as i64), sp0())
}

fn mk_bin(op: BinOp, left: Expr, right: Expr) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        sp0(),
    )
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

fn eval_const_i128(expr: &Expr, consts: &BTreeMap<String, i64>) -> Option<i128> {
    match &expr.kind {
        ExprKind::Int(k) => Some(i128::from(*k)),
        ExprKind::Ident(s) => {
            let short = s.rsplit('.').next().unwrap_or(s.as_str());
            consts
                .get(s)
                .or_else(|| consts.get(short))
                .map(|&v| i128::from(v))
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => eval_const_i128(inner, consts)?.checked_neg(),
        ExprKind::Cast { expr: inner, .. } => eval_const_i128(inner, consts),
        ExprKind::Binary { op, left, right } => {
            let l = eval_const_i128(left, consts)?;
            let r = eval_const_i128(right, consts)?;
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

fn extract_const_delta(expr: &Expr, var: &str, consts: &BTreeMap<String, i64>) -> Option<i128> {
    match &expr.kind {
        ExprKind::Ident(s) if s == var => Some(0),
        ExprKind::Cast { expr: inner, .. } => extract_const_delta(inner, var, consts),
        ExprKind::Binary {
            op: BinOp::Add,
            left,
            right,
        } => {
            if let (Some(d), Some(k)) = (
                extract_const_delta(left, var, consts),
                eval_const_i128(right, consts),
            ) {
                return d.checked_add(k);
            }
            if let (Some(k), Some(d)) = (
                eval_const_i128(left, consts),
                extract_const_delta(right, var, consts),
            ) {
                return d.checked_add(k);
            }
            None
        }
        ExprKind::Binary {
            op: BinOp::Sub,
            left,
            right,
        } => {
            if let (Some(d), Some(k)) = (
                extract_const_delta(left, var, consts),
                eval_const_i128(right, consts),
            ) {
                return d.checked_sub(k);
            }
            None
        }
        _ => None,
    }
}

fn collect_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let ExprKind::Binary {
        op: BinOp::And,
        left,
        right,
    } = &expr.kind
    {
        collect_conjuncts(left, out);
        collect_conjuncts(right, out);
    } else {
        out.push(expr);
    }
}

fn mk_offset_expr(base: Expr, delta: i128) -> Expr {
    if delta == 0 {
        base
    } else if delta > 0 {
        mk_bin(BinOp::Add, base, mk_int(delta))
    } else {
        mk_bin(BinOp::Sub, base, mk_int(-delta))
    }
}

fn mk_scaled_term(coeff: i128, expr: Expr) -> Expr {
    if coeff == 1 {
        expr
    } else if coeff == -1 {
        Expr::new(
            ExprKind::Unary {
                op: UnOp::Neg,
                expr: Box::new(expr),
            },
            sp0(),
        )
    } else {
        mk_bin(BinOp::Mul, mk_int(coeff), expr)
    }
}

fn build_entry_l0_env(
    f: &FnDecl,
    pre_bindings: &[(String, Expr, bool, String)],
    domain_resolver: &TypeDomainResolver,
    scalar_int_consts: &BTreeMap<String, i64>,
) -> L0Env {
    let mut env = L0Env::default();
    for (cname, &val) in scalar_int_consts {
        env.set_int(cname.clone(), AbsInt::exact(i128::from(val)));
    }
    for p in &f.params {
        let dom = domain_resolver.resolve(&p.ty);
        if let Some(rng) = dom.underlying_int {
            env.set_int(
                p.name.clone(),
                AbsInt::from_interval(Interval {
                    min: rng.min,
                    max: rng.max,
                }),
            );
        }
        for apred in &dom.refinements {
            let s1 = subst_ident_in_expr(apred, "self", &p.name);
            let s2 = subst_ident_in_expr(&s1, "value", &p.name);
            env.assume_expr(&s2, None);
        }
        if let Some(pred) = &p.predicate {
            let s1 = subst_ident_in_expr(pred, "self", &p.name);
            let s2 = subst_ident_in_expr(&s1, "value", &p.name);
            env.assume_expr(&s2, None);
        }
    }
    for req in &f.requires {
        env.assume_expr(req, None);
    }
    for (name, val, _, lty) in pre_bindings {
        if lty == "Int" {
            let av = env.eval_abs_int(val, None);
            env.set_int(name.clone(), av);
            env.assume_expr(&mk_bin(BinOp::Eq, mk_ident(name), val.clone()), None);
        }
    }
    env
}

fn entry_proves(env: &L0Env, pred: &Expr, consts: &BTreeMap<String, i64>) -> bool {
    if env.check_predicate(pred, None) == L0Result::Proved {
        return true;
    }
    if let ExprKind::Binary { op, left, right } = &pred.kind
        && let (Some(l), Some(r)) = (
            eval_const_i128(left, consts),
            eval_const_i128(right, consts),
        )
    {
        return match op {
            BinOp::Le => l <= r,
            BinOp::Lt => l < r,
            BinOp::Ge => l >= r,
            BinOp::Gt => l > r,
            BinOp::Eq => l == r,
            BinOp::Ne => l != r,
            _ => false,
        };
    }
    false
}

/// Synthesizes sound inductive invariants and an optional `decreases` termination measure for
/// an unannotated single `while` loop in a pure function with `ensures`.
#[allow(clippy::too_many_arguments)]
pub(super) fn infer_simple_loop_invariants(
    f: &FnDecl,
    cond: &Expr,
    pre_bindings: &[(String, Expr, bool, String)],
    mutated_vars: &BTreeSet<String>,
    paths: &[SymPath],
    domain_resolver: &TypeDomainResolver,
    scalar_int_consts: &BTreeMap<String, i64>,
) -> Option<(Vec<Expr>, Option<Expr>)> {
    if f.ensures.is_empty()
        || paths.is_empty()
        || paths.iter().any(|p| p.early_ret.is_some())
        || mutated_vars.is_empty()
        || mutated_vars.len() > 8
    {
        return None;
    }

    // Build substituted initial value expressions for every pre-loop binding.
    let mut init_env: BTreeMap<String, Expr> = BTreeMap::new();
    let mut binding_tys: BTreeMap<String, &str> = BTreeMap::new();
    for (name, val, _, lty) in pre_bindings {
        let sub = subst_expr_map(val, &init_env);
        init_env.insert(name.clone(), sub);
        binding_tys.insert(name.clone(), lty.as_str());
    }
    for v in mutated_vars {
        if binding_tys.get(v).copied() != Some("Int") {
            return None;
        }
    }

    // Extract per-path constant deltas for every mutated integer variable.
    let mut uniform_delta: BTreeMap<String, i128> = BTreeMap::new();
    let mut delta_range: BTreeMap<String, (i128, i128)> = BTreeMap::new();
    for v in mutated_vars {
        let mut dmin: Option<i128> = None;
        let mut dmax: Option<i128> = None;
        let mut all_const = true;
        for p in paths {
            let Some(next_e) = p.env.get(v) else {
                all_const = false;
                break;
            };
            let Some(d) = extract_const_delta(next_e, v, scalar_int_consts) else {
                all_const = false;
                break;
            };
            dmin = Some(dmin.map_or(d, |m| m.min(d)));
            dmax = Some(dmax.map_or(d, |m| m.max(d)));
        }
        if all_const
            && let (Some(lo), Some(hi)) = (dmin, dmax)
        {
            delta_range.insert(v.clone(), (lo, hi));
            if lo == hi {
                uniform_delta.insert(v.clone(), lo);
            }
        }
    }

    let entry_env = build_entry_l0_env(f, pre_bindings, domain_resolver, scalar_int_consts);
    let mut invs: Vec<Expr> = Vec::new();
    let mut decreases: Option<Expr> = None;
    let mut cond_counters: Vec<String> = Vec::new();
    let mut seen_keys: BTreeSet<String> = BTreeSet::new();
    let mut push_inv = |e: Expr| {
        let key = format!("{:?}", e.kind);
        if seen_keys.insert(key) {
            invs.push(e);
        }
    };

    // 1. Counter bounds & termination measure from loop condition conjuncts.
    let mut conjuncts = Vec::new();
    collect_conjuncts(cond, &mut conjuncts);
    for c in conjuncts {
        let ExprKind::Binary { op, left, right } = &c.kind else {
            continue;
        };
        // Normalize to `(var, norm_op, bound)` where `var` is mutated and `bound` is invariant.
        let norm: Option<(String, BinOp, Expr)> = match (&left.kind, &right.kind) {
            (ExprKind::Ident(v), _)
                if mutated_vars.contains(v)
                    && !mutated_vars.iter().any(|m| expr_mentions_ident(right, m)) =>
            {
                Some((v.clone(), *op, (**right).clone()))
            }
            (_, ExprKind::Ident(v))
                if mutated_vars.contains(v)
                    && !mutated_vars.iter().any(|m| expr_mentions_ident(left, m)) =>
            {
                let flipped = match op {
                    BinOp::Lt => BinOp::Gt,
                    BinOp::Le => BinOp::Ge,
                    BinOp::Gt => BinOp::Lt,
                    BinOp::Ge => BinOp::Le,
                    BinOp::Ne => BinOp::Ne,
                    _ => continue,
                };
                Some((v.clone(), flipped, (**left).clone()))
            }
            _ => None,
        };
        let Some((v, nop, bound)) = norm else {
            continue;
        };
        let Some(&(dmin, dmax)) = delta_range.get(&v) else {
            continue;
        };
        let Some(v0) = init_env.get(&v).cloned() else {
            continue;
        };

        // Counting up (`v < bound`, `v <= bound`, or `v != bound` with `dmin > 0`).
        if dmin > 0 && matches!(nop, BinOp::Lt | BinOp::Le | BinOp::Ne) {
            if nop == BinOp::Ne && (dmin != 1 || dmax != 1) {
                continue;
            }
            let slack = match nop {
                BinOp::Lt | BinOp::Ne => dmax - 1,
                BinOp::Le => dmax,
                _ => 0,
            };
            let upper = mk_offset_expr(bound.clone(), slack);
            let entry_ok = entry_proves(
                &entry_env,
                &mk_bin(BinOp::Le, v0.clone(), upper.clone()),
                scalar_int_consts,
            );
            push_inv(mk_bin(BinOp::Ge, mk_ident(&v), v0));
            if entry_ok {
                push_inv(mk_bin(BinOp::Le, mk_ident(&v), upper.clone()));
                if decreases.is_none() {
                    decreases = Some(mk_bin(BinOp::Sub, upper, mk_ident(&v)));
                }
            }
            cond_counters.push(v);
        } else if dmax < 0 && matches!(nop, BinOp::Gt | BinOp::Ge | BinOp::Ne) {
            // Counting down (`v > bound`, `v >= bound`, or `v != bound` with `dmax < 0`).
            let step_max = -dmin;
            let step_min = -dmax;
            if nop == BinOp::Ne && (step_min != 1 || step_max != 1) {
                continue;
            }
            let slack = match nop {
                BinOp::Gt | BinOp::Ne => step_max - 1,
                BinOp::Ge => step_max,
                _ => 0,
            };
            let lower = mk_offset_expr(bound.clone(), -slack);
            let entry_ok = entry_proves(
                &entry_env,
                &mk_bin(BinOp::Ge, v0.clone(), lower.clone()),
                scalar_int_consts,
            );
            push_inv(mk_bin(BinOp::Le, mk_ident(&v), v0));
            if entry_ok {
                push_inv(mk_bin(BinOp::Ge, mk_ident(&v), lower.clone()));
                if decreases.is_none() {
                    decreases = Some(mk_bin(BinOp::Sub, mk_ident(&v), lower));
                }
            }
            cond_counters.push(v);
        }
    }

    // 2. Pairwise exact affine conservation laws across uniform nonzero constant-delta variables.
    let nonzero_uniform: Vec<String> = uniform_delta
        .iter()
        .filter_map(|(k, &d)| (d != 0).then_some(k.clone()))
        .collect();
    let anchor = cond_counters
        .iter()
        .find(|c| uniform_delta.get(*c).is_some_and(|&d| d.abs() == 1))
        .or_else(|| cond_counters.iter().find(|c| uniform_delta.get(*c).is_some_and(|&d| d != 0)))
        .or_else(|| nonzero_uniform.first())
        .cloned();

    if let Some(ref u) = anchor {
        let du = uniform_delta[u];
        let u0 = init_env[u].clone();
        let u0_const = eval_const_i128(&u0, scalar_int_consts);
        for v in &nonzero_uniform {
            if v == u {
                continue;
            }
            let dv = uniform_delta[v];
            let v0 = init_env[v].clone();
            let v0_const = eval_const_i128(&v0, scalar_int_consts);
            let g = gcd_i128(du, dv);
            let (mut a, mut b) = (du / g, dv / g);
            if a < 0 {
                a = -a;
                b = -b;
            }
            // Exact invariant: `a * (v - v0) == b * (u - u0)`, simplified for clean Lean goals.
            let eq_inv = if a == 1 && u0_const == Some(0) && v0_const == Some(0) {
                mk_bin(BinOp::Eq, mk_ident(v), mk_scaled_term(b, mk_ident(u)))
            } else if a == 1 && u0_const == Some(0) {
                let rhs = if b > 0 {
                    mk_bin(BinOp::Add, v0, mk_scaled_term(b, mk_ident(u)))
                } else {
                    mk_bin(BinOp::Sub, v0, mk_scaled_term(-b, mk_ident(u)))
                };
                mk_bin(BinOp::Eq, mk_ident(v), rhs)
            } else if a == 1 && b == 1 {
                let lhs = mk_bin(BinOp::Sub, mk_ident(v), mk_ident(u));
                let rhs = match (v0_const, u0_const) {
                    (Some(vc), Some(uc)) => mk_int(vc - uc),
                    _ => mk_bin(BinOp::Sub, v0, u0.clone()),
                };
                mk_bin(BinOp::Eq, lhs, rhs)
            } else if a == 1 && b == -1 {
                let lhs = mk_bin(BinOp::Add, mk_ident(v), mk_ident(u));
                let rhs = match (v0_const, u0_const) {
                    (Some(vc), Some(uc)) => mk_int(vc + uc),
                    _ => mk_bin(BinOp::Add, v0, u0.clone()),
                };
                mk_bin(BinOp::Eq, lhs, rhs)
            } else {
                let dv_expr = if v0_const == Some(0) {
                    mk_ident(v)
                } else {
                    mk_bin(BinOp::Sub, mk_ident(v), v0)
                };
                let du_expr = if u0_const == Some(0) {
                    mk_ident(u)
                } else {
                    mk_bin(BinOp::Sub, mk_ident(u), u0.clone())
                };
                mk_bin(
                    BinOp::Eq,
                    mk_scaled_term(a, dv_expr),
                    mk_scaled_term(b, du_expr),
                )
            };
            push_inv(eq_inv);
        }
    }

    // 3. Monotonic & linear sandwich bounds for branch-varying constant-delta variables.
    for (v, &(lo, hi)) in &delta_range {
        if uniform_delta.contains_key(v) {
            continue;
        }
        let Some(v0) = init_env.get(v).cloned() else {
            continue;
        };
        let v0_const = eval_const_i128(&v0, scalar_int_consts);
        if lo >= 0 {
            push_inv(mk_bin(BinOp::Ge, mk_ident(v), v0.clone()));
        }
        if hi <= 0 {
            push_inv(mk_bin(BinOp::Le, mk_ident(v), v0.clone()));
        }
        if let Some(ref u) = anchor
            && uniform_delta.get(u) == Some(&1)
            && eval_const_i128(&init_env[u], scalar_int_consts) == Some(0)
        {
            if lo != 0 {
                let lb = if v0_const == Some(0) {
                    mk_scaled_term(lo, mk_ident(u))
                } else if lo > 0 {
                    mk_bin(BinOp::Add, v0.clone(), mk_scaled_term(lo, mk_ident(u)))
                } else {
                    mk_bin(BinOp::Sub, v0.clone(), mk_scaled_term(-lo, mk_ident(u)))
                };
                push_inv(mk_bin(BinOp::Ge, mk_ident(v), lb));
            }
            if hi != 0 {
                let ub = if v0_const == Some(0) {
                    mk_scaled_term(hi, mk_ident(u))
                } else if hi > 0 {
                    mk_bin(BinOp::Add, v0, mk_scaled_term(hi, mk_ident(u)))
                } else {
                    mk_bin(BinOp::Sub, v0, mk_scaled_term(-hi, mk_ident(u)))
                };
                push_inv(mk_bin(BinOp::Le, mk_ident(v), ub));
            }
        }
    }

    if invs.is_empty() {
        None
    } else {
        Some((invs, decreases))
    }
}
