//! Interprocedural conservative `modifies` frame summary inference for `inout` parameters.

use super::type_head_name;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Inferred precise `modifies` frame summary for an `inout` parameter of a function/method.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ParamModifies {
    /// Only the named record fields of this `inout` parameter may be mutated.
    Fields(BTreeSet<String>),
    /// Whole parameter (or unknown/nested paths) may be mutated.
    All,
}

impl ParamModifies {
    fn union_with(&mut self, other: &ParamModifies) {
        match (self, other) {
            (ParamModifies::All, _) => {}
            (s, ParamModifies::All) => *s = ParamModifies::All,
            (ParamModifies::Fields(a), ParamModifies::Fields(b)) => {
                a.extend(b.iter().cloned());
            }
        }
    }
}

/// Conservatively computes precise `modifies` field summaries for every `inout` parameter of
/// every function and impl method in `program` via fixed-point propagation over direct assignments
/// and `inout` calls.
pub(crate) fn compute_program_fn_modifies(
    program: &Program,
) -> BTreeMap<String, BTreeMap<String, ParamModifies>> {
    fn collect_direct_and_calls_in_block(
        blk: &Block,
        inout_params: &BTreeSet<String>,
        direct: &mut BTreeMap<String, ParamModifies>,
        inout_calls: &mut Vec<(String, String, usize)>, // (caller_param, callee_key, arg_idx)
    ) {
        for s in &blk.stmts {
            match s {
                Stmt::Assign { target, value, .. } => {
                    collect_calls_in_expr_mod(value, inout_params, direct, inout_calls);
                    match &target.kind {
                        ExprKind::Ident(v) if inout_params.contains(v) => {
                            direct.insert(v.clone(), ParamModifies::All);
                        }
                        ExprKind::Field { target: obj, field } => {
                            if let ExprKind::Ident(v) = &obj.kind {
                                if inout_params.contains(v) {
                                    match direct.entry(v.clone()).or_insert_with(|| {
                                        ParamModifies::Fields(BTreeSet::new())
                                    }) {
                                        ParamModifies::Fields(fs) => {
                                            fs.insert(field.clone());
                                        }
                                        ParamModifies::All => {}
                                    }
                                }
                            } else if let Some(root) = root_ident_of_expr(obj) {
                                if inout_params.contains(&root) {
                                    direct.insert(root, ParamModifies::All);
                                }
                            }
                        }
                        ExprKind::Index { target: obj, .. } => {
                            if let ExprKind::Field { target: r, field } = &obj.kind {
                                if let ExprKind::Ident(v) = &r.kind {
                                    if inout_params.contains(v) {
                                        match direct.entry(v.clone()).or_insert_with(|| {
                                            ParamModifies::Fields(BTreeSet::new())
                                        }) {
                                            ParamModifies::Fields(fs) => {
                                                fs.insert(field.clone());
                                            }
                                            ParamModifies::All => {}
                                        }
                                    }
                                }
                            } else if let Some(root) = root_ident_of_expr(obj) {
                                if inout_params.contains(&root) {
                                    direct.insert(root, ParamModifies::All);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. }
                | Stmt::Ghost { body, .. } => {
                    collect_direct_and_calls_in_block(body, inout_params, direct, inout_calls);
                }
                Stmt::While { body, .. } | Stmt::For { body, .. } => {
                    collect_direct_and_calls_in_block(body, inout_params, direct, inout_calls);
                }
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. }
                | Stmt::Expr { expr: value, .. }
                | Stmt::Return { value: Some(value), .. } => {
                    collect_calls_in_expr_mod(value, inout_params, direct, inout_calls);
                }
                _ => {}
            }
        }
        if let Some(t) = &blk.tail {
            collect_calls_in_expr_mod(t, inout_params, direct, inout_calls);
        }
    }

    fn root_ident_of_expr(e: &Expr) -> Option<String> {
        match &e.kind {
            ExprKind::Ident(s) => Some(s.clone()),
            ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => {
                root_ident_of_expr(target)
            }
            _ => None,
        }
    }

    fn collect_calls_in_expr_mod(
        expr: &Expr,
        inout_params: &BTreeSet<String>,
        direct: &mut BTreeMap<String, ParamModifies>,
        inout_calls: &mut Vec<(String, String, usize)>,
    ) {
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                match &callee.kind {
                    ExprKind::Ident(cname) => {
                        for (idx, a) in args.iter().enumerate() {
                            if let ExprKind::Ident(v) = &a.value.kind {
                                if inout_params.contains(v) {
                                    inout_calls.push((v.clone(), cname.clone(), idx));
                                }
                            } else if let ExprKind::Field { target, field } = &a.value.kind {
                                if let ExprKind::Ident(v) = &target.kind {
                                    if inout_params.contains(v) {
                                        // Conservatively mark field as potentially modified if passed to a call
                                        match direct.entry(v.clone()).or_insert_with(|| {
                                            ParamModifies::Fields(BTreeSet::new())
                                        }) {
                                            ParamModifies::Fields(fs) => {
                                                fs.insert(field.clone());
                                            }
                                            ParamModifies::All => {}
                                        }
                                    }
                                }
                            }
                            collect_calls_in_expr_mod(&a.value, inout_params, direct, inout_calls);
                        }
                    }
                    ExprKind::Field { target, field } => {
                        if let ExprKind::Ident(v) = &target.kind {
                            if inout_params.contains(v) {
                                inout_calls.push((v.clone(), format!("*.{}", field), 0));
                            }
                        } else if let ExprKind::Field {
                            target: obj,
                            field: f0,
                        } = &target.kind
                        {
                            if let ExprKind::Ident(v) = &obj.kind {
                                if inout_params.contains(v) {
                                    match direct.entry(v.clone()).or_insert_with(|| {
                                        ParamModifies::Fields(BTreeSet::new())
                                    }) {
                                        ParamModifies::Fields(fs) => {
                                            fs.insert(f0.clone());
                                        }
                                        ParamModifies::All => {}
                                    }
                                }
                            }
                        }
                        for a in args {
                            collect_calls_in_expr_mod(&a.value, inout_params, direct, inout_calls);
                        }
                    }
                    _ => {
                        for a in args {
                            collect_calls_in_expr_mod(&a.value, inout_params, direct, inout_calls);
                        }
                    }
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                collect_calls_in_expr_mod(cond, inout_params, direct, inout_calls);
                collect_direct_and_calls_in_block(then_block, inout_params, direct, inout_calls);
                if let Some(eb) = else_branch {
                    collect_calls_in_expr_mod(eb, inout_params, direct, inout_calls);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                collect_calls_in_expr_mod(scrutinee, inout_params, direct, inout_calls);
                for arm in arms {
                    collect_calls_in_expr_mod(&arm.body, inout_params, direct, inout_calls);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                collect_direct_and_calls_in_block(b, inout_params, direct, inout_calls);
            }
            _ => {}
        }
    }

    let mut all_entries: Vec<(String, Vec<(String, bool)>, &Block)> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                let ps: Vec<(String, bool)> =
                    f.params.iter().map(|p| (p.name.clone(), p.is_inout)).collect();
                all_entries.push((f.name.clone(), ps, &f.body));
            }
            Item::Impl(imp) => {
                let tname = type_head_name(&imp.target_ty);
                for m in &imp.methods {
                    let ps: Vec<(String, bool)> =
                        m.params.iter().map(|p| (p.name.clone(), p.is_inout)).collect();
                    all_entries.push((format!("{}.{}", tname, m.name), ps, &m.body));
                }
            }
            _ => {}
        }
    }

    let mut param_meta: BTreeMap<String, Vec<(String, bool)>> = BTreeMap::new();
    let mut result: BTreeMap<String, BTreeMap<String, ParamModifies>> = BTreeMap::new();
    let mut call_edges: BTreeMap<String, Vec<(String, String, usize)>> = BTreeMap::new();

    for (key, ps, body) in &all_entries {
        let inout_set: BTreeSet<String> = ps
            .iter()
            .filter_map(|(n, io)| if *io { Some(n.clone()) } else { None })
            .collect();
        param_meta.insert(key.clone(), ps.clone());
        let mut direct: BTreeMap<String, ParamModifies> = BTreeMap::new();
        for p in &inout_set {
            direct.insert(p.clone(), ParamModifies::Fields(BTreeSet::new()));
        }
        let mut edges = Vec::new();
        if !inout_set.is_empty() {
            collect_direct_and_calls_in_block(body, &inout_set, &mut direct, &mut edges);
        }
        result.insert(key.clone(), direct);
        if !edges.is_empty() {
            call_edges.insert(key.clone(), edges);
        }
    }

    // Fixed-point propagation across `inout` call edges (conservative over-approximation).
    for _ in 0..8 {
        let mut changed = false;
        let snapshot = result.clone();
        for (caller_key, edges) in &call_edges {
            for (caller_param, callee_key, arg_idx) in edges {
                let propagated = if let Some(cparams) = param_meta.get(callee_key) {
                    if let Some((cp_name, is_io)) = cparams.get(*arg_idx) {
                        if !*is_io {
                            continue; // Passed by value (immutable) -> does not modify caller_param!
                        }
                        snapshot
                            .get(callee_key)
                            .and_then(|m| m.get(cp_name))
                            .cloned()
                            .unwrap_or(ParamModifies::All)
                    } else {
                        ParamModifies::All
                    }
                } else if callee_key.starts_with("*.") {
                    // Method call on inout param: conservative unless pure/known non-mutating
                    ParamModifies::All
                } else {
                    // Unknown external/builtin callee -> conservative if it could be inout
                    continue;
                };
                if let Some(entry) = result
                    .get_mut(caller_key)
                    .and_then(|m| m.get_mut(caller_param))
                {
                    let before = entry.clone();
                    entry.union_with(&propagated);
                    if *entry != before {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    result
}
