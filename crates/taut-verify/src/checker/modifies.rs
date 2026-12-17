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
    fn root_ident_of_expr(e: &Expr) -> Option<String> {
        match &e.kind {
            ExprKind::Ident(s) => Some(s.clone()),
            ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => {
                root_ident_of_expr(target)
            }
            _ => None,
        }
    }

    struct ModifiesCollector<'a> {
        inout_params: &'a BTreeSet<String>,
        direct: &'a mut BTreeMap<String, ParamModifies>,
        inout_calls: &'a mut Vec<(String, String, usize)>, // (caller_param, callee_key, arg_idx)
    }

    impl ModifiesCollector<'_> {
        fn mark_field(&mut self, param: &str, field: &str) {
            match self
                .direct
                .entry(param.to_string())
                .or_insert_with(|| ParamModifies::Fields(BTreeSet::new()))
            {
                ParamModifies::Fields(fs) => {
                    fs.insert(field.to_string());
                }
                ParamModifies::All => {}
            }
        }
    }

    impl<'ast> AstVisitor<'ast> for ModifiesCollector<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

        fn visit_stmt(&mut self, s: &'ast Stmt) {
            match s {
                Stmt::Assign { target, value, .. } => {
                    match &target.kind {
                        ExprKind::Ident(v) if self.inout_params.contains(v) => {
                            self.direct.insert(v.clone(), ParamModifies::All);
                        }
                        ExprKind::Field { target: obj, field } => {
                            if let ExprKind::Ident(v) = &obj.kind {
                                if self.inout_params.contains(v) {
                                    self.mark_field(v, field);
                                }
                            } else if let Some(root) = root_ident_of_expr(obj)
                                && self.inout_params.contains(&root)
                            {
                                self.direct.insert(root, ParamModifies::All);
                            }
                        }
                        ExprKind::Index { target: obj, .. } => {
                            if let ExprKind::Field { target: r, field } = &obj.kind {
                                if let ExprKind::Ident(v) = &r.kind
                                    && self.inout_params.contains(v)
                                {
                                    self.mark_field(v, field);
                                }
                            } else if let Some(root) = root_ident_of_expr(obj)
                                && self.inout_params.contains(&root)
                            {
                                self.direct.insert(root, ParamModifies::All);
                            }
                        }
                        _ => {}
                    }
                    self.visit_expr(target);
                    self.visit_expr(value);
                }
                // `assert` is spec-only/read-only; skip so read-only calls like `assert p.len() >= 0`
                // never conservatively widen `p` to `ParamModifies::All`.
                Stmt::Assert { .. } => {}
                // Visit runtime loop condition/iterator and body (skip spec-only invariants/decreases).
                Stmt::While { cond, body, .. } => {
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { iter, step, body, .. } => {
                    self.visit_expr(iter);
                    if let Some(st) = step {
                        self.visit_expr(st);
                    }
                    self.visit_block(body);
                }
                _ => walk_stmt(self, s),
            }
        }

        fn visit_expr(&mut self, expr: &'ast Expr) {
            match &expr.kind {
                ExprKind::Quantifier { .. } | ExprKind::Old(_) | ExprKind::Lambda { .. } => return,
                ExprKind::Call { callee, args } => {
                    let base_callee = match &callee.kind {
                        ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                        _ => callee.as_ref(),
                    };
                    match &base_callee.kind {
                        ExprKind::Ident(cname) => {
                            for (idx, a) in args.iter().enumerate() {
                                if let ExprKind::Ident(v) = &a.value.kind {
                                    if self.inout_params.contains(v) {
                                        self.inout_calls.push((v.clone(), cname.clone(), idx));
                                    }
                                } else if let ExprKind::Field { target, field } = &a.value.kind
                                    && let ExprKind::Ident(v) = &target.kind
                                    && self.inout_params.contains(v)
                                {
                                    // Conservatively mark field as potentially modified if passed to a call
                                    self.mark_field(v, field);
                                }
                            }
                        }
                        ExprKind::Field { target, field } => {
                            if let ExprKind::Ident(v) = &target.kind {
                                if self.inout_params.contains(v) {
                                    self.inout_calls
                                        .push((v.clone(), format!("*.{}", field), 0));
                                }
                            } else if let ExprKind::Field {
                                target: obj,
                                field: f0,
                            } = &target.kind
                                && let ExprKind::Ident(v) = &obj.kind
                                && self.inout_params.contains(v)
                            {
                                self.mark_field(v, f0);
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
            walk_expr(self, expr);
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
            ModifiesCollector {
                inout_params: &inout_set,
                direct: &mut direct,
                inout_calls: &mut edges,
            }
            .visit_block(body);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_inout_calls_inside_nested_compound_exprs_and_while_cond() {
        let src = r#"
record S {
    a Int
    b Int
}

fn bump_a(inout s S) Int {
    s.a = s.a + 1
    s.a
}

fn via_binary(inout s S) Int {
    1 + bump_a(s)
}

fn via_tuple(inout s S) (Int, Int) {
    (0, bump_a(s))
}

fn via_list(inout s S) List[Int] {
    [bump_a(s)]
}

fn via_record_lit(inout s S) S {
    S { a = bump_a(s), b = 0 }
}

fn via_while_cond(inout s S) Int {
    while bump_a(s) < 0 {
        break
    }
    assert s.a >= 0
    s.b
}
"#;
        let prog = parse(src).expect("parse modifies test");
        let mods = compute_program_fn_modifies(&prog);
        let expected = ParamModifies::Fields(BTreeSet::from(["a".to_string()]));
        for fname in [
            "bump_a",
            "via_binary",
            "via_tuple",
            "via_list",
            "via_record_lit",
            "via_while_cond",
        ] {
            assert_eq!(
                mods.get(fname).and_then(|m| m.get("s")),
                Some(&expected),
                "expected `{fname}` modifies(s) to include field `a` only"
            );
        }
    }
}
