//! Interprocedural conservative `modifies` frame summary inference for `inout` parameters.
//!
//! Tracks exact dotted relative field paths (e.g., `"count"`, `"inner.pos"`, `"items"`)
//! across direct assignments, nested record mutations, free-function `inout` calls, and
//! typed method calls (`self.limit()`, `self.bump_count()`, `self.inner.advance()`,
//! `self.items.len()`), failing closed conservatively whenever a target or callee is unknown.

use super::type_head_name;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Inferred precise `modifies` frame summary for an `inout` parameter of a function/method.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ParamModifies {
    /// Only the named dotted relative record field paths (e.g. `"count"`, `"inner.pos"`, `"inner"`)
    /// of this `inout` parameter may be mutated.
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

/// Returns `true` iff a field at relative path `field_path` (e.g. `"cap"` or `"inner.max_len"`)
/// may be modified by `mod_paths` under sound prefix-conflict semantics:
/// - Exact match (`m == field_path`),
/// - Ancestor overwritten (`field_path` starts with `"{m}."`), or
/// - Descendant mutated (`m` starts with `"{field_path}."`).
pub(crate) fn field_path_is_modified(mod_paths: &BTreeSet<String>, field_path: &str) -> bool {
    mod_paths.iter().any(|m| {
        m == field_path
            || field_path
                .strip_prefix(m.as_str())
                .is_some_and(|rest| rest.starts_with('.'))
            || m.strip_prefix(field_path)
                .is_some_and(|rest| rest.starts_with('.'))
    })
}

fn is_builtin_readonly_method(ty_head: &str, method: &str) -> bool {
    match ty_head {
        "List" => matches!(
            method,
            "len"
                | "is_empty"
                | "get"
                | "first"
                | "last"
                | "contains"
                | "index_of"
                | "clone"
                | "slice"
                | "as_ptr"
        ),
        "Bytes" | "BytesSlice" => matches!(
            method,
            "len"
                | "byte_len"
                | "is_empty"
                | "get"
                | "slice"
                | "as_ptr"
                | "to_hex"
                | "to_text"
                | "equals"
                | "find_byte"
                | "read_u16_le"
                | "read_u16_be"
                | "read_u32_le"
                | "read_u32_be"
                | "read_u64_le"
                | "read_u64_be"
        ),
        "Text" | "ByteStr" | "Span" | "MutSpan" => matches!(
            method,
            "len"
                | "byte_len"
                | "is_empty"
                | "byte_at"
                | "contains"
                | "starts_with"
                | "ends_with"
                | "index_of"
                | "slice"
                | "as_ptr"
                | "to_bytes"
        ),
        "Map" | "OrderedMap" | "Set" | "OrderedSet" => matches!(
            method,
            "len"
                | "is_empty"
                | "capacity"
                | "get"
                | "get_or"
                | "has"
                | "contains_key"
                | "contains"
                | "keys"
                | "values"
        ),
        _ => false,
    }
}

fn resolve_field_path_type(
    root_ty: &str,
    rel_path: &str,
    record_field_types: &BTreeMap<(String, String), String>,
) -> Option<String> {
    let mut cur = root_ty.to_string();
    for seg in rel_path.split('.') {
        cur = record_field_types.get(&(cur, seg.to_string()))?.clone();
    }
    Some(cur)
}

/// Conservatively computes precise `modifies` field summaries for every `inout` parameter of
/// every function and impl method in `program` via fixed-point propagation over direct assignments
/// and `inout` calls (including typed method calls and nested record field paths).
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

    /// Extracts `(root_ident, relative_dotted_field_path)` for pure field chains (`self.inner.pos`)
    /// or indexed field targets (`self.items[i]`, `self.inner.items[i]`).
    fn extract_relative_field_path(
        e: &Expr,
        inout_params: &BTreeSet<String>,
    ) -> Option<(String, String)> {
        match &e.kind {
            ExprKind::Field { target, field } => match &target.kind {
                ExprKind::Ident(v) if inout_params.contains(v) => Some((v.clone(), field.clone())),
                ExprKind::Field { .. } => {
                    let (root, prefix) = extract_relative_field_path(target, inout_params)?;
                    Some((root, format!("{}.{}", prefix, field)))
                }
                _ => None,
            },
            ExprKind::Index { target, .. } => extract_relative_field_path(target, inout_params),
            _ => None,
        }
    }

    // Index record field types `(RecordName, field_name) -> field_type_head`
    let mut record_field_types: BTreeMap<(String, String), String> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            for f in &r.fields {
                record_field_types.insert((r.name.clone(), f.name.clone()), type_head_name(&f.ty));
            }
        }
    }

    // Collect all function/method entries with parameter `(name, is_inout, type_head)` metadata.
    // Note: overloaded functions/methods get unique internal keys while `key_to_cands` maps
    // logical lookup keys (`"foo"` or `"Worker.bump"`) to ALL matching candidates conservatively.
    let mut all_entries: Vec<(String, String, Vec<(String, bool, String)>, &Block)> = Vec::new();
    let mut key_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                let base_key = f.name.clone();
                let idx = {
                    let c = key_counts.entry(base_key.clone()).or_insert(0);
                    let cur = *c;
                    *c += 1;
                    cur
                };
                let uniq_key = if idx == 0 {
                    base_key.clone()
                } else {
                    format!("{}#{}", base_key, idx)
                };
                let ps: Vec<(String, bool, String)> = f
                    .params
                    .iter()
                    .map(|p| (p.name.clone(), p.is_inout, type_head_name(&p.ty)))
                    .collect();
                all_entries.push((uniq_key, base_key, ps, &f.body));
            }
            Item::Impl(imp) => {
                let tname = type_head_name(&imp.target_ty);
                for m in &imp.methods {
                    let base_key = format!("{}.{}", tname, m.name);
                    let idx = {
                        let c = key_counts.entry(base_key.clone()).or_insert(0);
                        let cur = *c;
                        *c += 1;
                        cur
                    };
                    let uniq_key = if idx == 0 {
                        base_key.clone()
                    } else {
                        format!("{}#{}", base_key, idx)
                    };
                    let ps: Vec<(String, bool, String)> = m
                        .params
                        .iter()
                        .map(|p| {
                            let ty_head = if p.name == "self" {
                                tname.clone()
                            } else {
                                type_head_name(&p.ty)
                            };
                            (p.name.clone(), p.is_inout, ty_head)
                        })
                        .collect();
                    all_entries.push((uniq_key, base_key, ps, &m.body));
                }
            }
            _ => {}
        }
    }

    let mut param_meta: BTreeMap<String, Vec<(String, bool, String)>> = BTreeMap::new();
    let mut logical_to_uniq: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (uniq_key, base_key, ps, _) in &all_entries {
        param_meta.insert(uniq_key.clone(), ps.clone());
        logical_to_uniq
            .entry(base_key.clone())
            .or_default()
            .push(uniq_key.clone());
    }

    // Call edge: `(caller_param, prefix_rel_path, callee_logical_key, arg_idx, is_method_call)`
    type CallEdge = (String, String, String, usize, bool);

    struct ModifiesCollector<'a> {
        inout_params: &'a BTreeSet<String>,
        inout_param_types: &'a BTreeMap<String, String>,
        record_field_types: &'a BTreeMap<(String, String), String>,
        logical_to_uniq: &'a BTreeMap<String, Vec<String>>,
        direct: &'a mut BTreeMap<String, ParamModifies>,
        inout_calls: &'a mut Vec<CallEdge>,
    }

    impl ModifiesCollector<'_> {
        fn mark_field(&mut self, param: &str, field_path: &str) {
            match self
                .direct
                .entry(param.to_string())
                .or_insert_with(|| ParamModifies::Fields(BTreeSet::new()))
            {
                ParamModifies::Fields(fs) => {
                    fs.insert(field_path.to_string());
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
                        ExprKind::Field { .. } | ExprKind::Index { .. } => {
                            if let Some((root, rel)) =
                                extract_relative_field_path(target, self.inout_params)
                            {
                                self.mark_field(&root, &rel);
                            } else if let Some(root) = root_ident_of_expr(target)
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
                                        self.inout_calls.push((
                                            v.clone(),
                                            String::new(),
                                            cname.clone(),
                                            idx,
                                            false,
                                        ));
                                    }
                                } else if let Some((root, rel)) =
                                    extract_relative_field_path(&a.value, self.inout_params)
                                {
                                    if self.logical_to_uniq.contains_key(cname) {
                                        self.inout_calls.push((
                                            root,
                                            rel,
                                            cname.clone(),
                                            idx,
                                            false,
                                        ));
                                    } else if !taut_syntax::builtins::lookup_builtin_decl(cname)
                                        .is_some_and(|b| b.is_pure)
                                    {
                                        self.mark_field(&root, &rel);
                                    }
                                }
                            }
                        }
                        ExprKind::Field { target, field } => {
                            // Also check non-receiver arguments passed to a method call!
                            let mut method_key_opt: Option<String> = None;
                            if let ExprKind::Ident(v) = &target.kind {
                                if self.inout_params.contains(v) {
                                    if let Some(v_ty) = self.inout_param_types.get(v) {
                                        if !is_builtin_readonly_method(v_ty, field) {
                                            let mk = format!("{}.{}", v_ty, field);
                                            method_key_opt = Some(mk.clone());
                                            self.inout_calls.push((
                                                v.clone(),
                                                String::new(),
                                                mk,
                                                0,
                                                true,
                                            ));
                                        }
                                    } else {
                                        self.inout_calls.push((
                                            v.clone(),
                                            String::new(),
                                            format!("*.{}", field),
                                            0,
                                            true,
                                        ));
                                    }
                                }
                            } else if let Some((root, rel)) =
                                extract_relative_field_path(target, self.inout_params)
                            {
                                let recv_ty = self
                                    .inout_param_types
                                    .get(&root)
                                    .and_then(|rt| {
                                        resolve_field_path_type(rt, &rel, self.record_field_types)
                                    });
                                if let Some(rt) = recv_ty {
                                    if is_builtin_readonly_method(&rt, field) {
                                        // Read-only method on a field (e.g. `self.items.len()`) -> does NOT mutate!
                                    } else {
                                        let mk = format!("{}.{}", rt, field);
                                        if self.logical_to_uniq.contains_key(&mk) {
                                            method_key_opt = Some(mk.clone());
                                            self.inout_calls.push((root, rel, mk, 0, true));
                                        } else {
                                            self.mark_field(&root, &rel);
                                        }
                                    }
                                } else {
                                    self.mark_field(&root, &rel);
                                }
                            }
                            // Check if any `inout` parameter or field is passed as an explicit argument to this method call
                            for (aidx, a) in args.iter().enumerate() {
                                let param_pos = aidx + 1;
                                if let ExprKind::Ident(v) = &a.value.kind
                                    && self.inout_params.contains(v)
                                {
                                    if let Some(ref mk) = method_key_opt {
                                        self.inout_calls.push((
                                            v.clone(),
                                            String::new(),
                                            mk.clone(),
                                            param_pos,
                                            true,
                                        ));
                                    }
                                } else if let Some((root, rel)) =
                                    extract_relative_field_path(&a.value, self.inout_params)
                                {
                                    if let Some(ref mk) = method_key_opt {
                                        self.inout_calls.push((
                                            root,
                                            rel,
                                            mk.clone(),
                                            param_pos,
                                            true,
                                        ));
                                    }
                                }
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

    let mut result: BTreeMap<String, BTreeMap<String, ParamModifies>> = BTreeMap::new();
    let mut call_edges: BTreeMap<String, Vec<CallEdge>> = BTreeMap::new();

    for (uniq_key, _base_key, ps, body) in &all_entries {
        let inout_set: BTreeSet<String> = ps
            .iter()
            .filter_map(|(n, io, _)| if *io { Some(n.clone()) } else { None })
            .collect();
        let inout_param_types: BTreeMap<String, String> = ps
            .iter()
            .filter_map(|(n, io, ty)| if *io { Some((n.clone(), ty.clone())) } else { None })
            .collect();
        let mut direct: BTreeMap<String, ParamModifies> = BTreeMap::new();
        for p in &inout_set {
            direct.insert(p.clone(), ParamModifies::Fields(BTreeSet::new()));
        }
        let mut edges = Vec::new();
        if !inout_set.is_empty() {
            ModifiesCollector {
                inout_params: &inout_set,
                inout_param_types: &inout_param_types,
                record_field_types: &record_field_types,
                logical_to_uniq: &logical_to_uniq,
                direct: &mut direct,
                inout_calls: &mut edges,
            }
            .visit_block(body);
        }
        result.insert(uniq_key.clone(), direct);
        if !edges.is_empty() {
            call_edges.insert(uniq_key.clone(), edges);
        }
    }

    // Fixed-point propagation across `inout` call edges (conservative over-approximation).
    for _ in 0..12 {
        let mut changed = false;
        let snapshot = result.clone();
        for (caller_key, edges) in &call_edges {
            for (caller_param, prefix_path, callee_logical_key, arg_idx, is_method_call) in edges {
                let propagated = if let Some(cand_keys) = logical_to_uniq.get(callee_logical_key) {
                    let mut acc = ParamModifies::Fields(BTreeSet::new());
                    for ck in cand_keys {
                        let cand_mod = if let Some(cparams) = param_meta.get(ck) {
                            if let Some((cp_name, is_io, _)) = cparams.get(*arg_idx) {
                                if !*is_io {
                                    continue; // Passed by value (immutable) -> does not modify!
                                }
                                snapshot
                                    .get(ck)
                                    .and_then(|m| m.get(cp_name))
                                    .cloned()
                                    .unwrap_or(ParamModifies::All)
                            } else {
                                ParamModifies::All
                            }
                        } else {
                            ParamModifies::All
                        };
                        if prefix_path.is_empty() {
                            acc.union_with(&cand_mod);
                        } else {
                            match cand_mod {
                                ParamModifies::All => {
                                    let mut fs = BTreeSet::new();
                                    fs.insert(prefix_path.clone());
                                    acc.union_with(&ParamModifies::Fields(fs));
                                }
                                ParamModifies::Fields(sub_fs) => {
                                    let prefixed: BTreeSet<String> = sub_fs
                                        .into_iter()
                                        .map(|sf| format!("{}.{}", prefix_path, sf))
                                        .collect();
                                    acc.union_with(&ParamModifies::Fields(prefixed));
                                }
                            }
                        }
                    }
                    acc
                } else if *is_method_call {
                    if prefix_path.is_empty() {
                        ParamModifies::All
                    } else {
                        let mut fs = BTreeSet::new();
                        fs.insert(prefix_path.clone());
                        ParamModifies::Fields(fs)
                    }
                } else {
                    // Unknown external/builtin free function: builtins don't mutate `inout` params.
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

    // Merge overloaded candidate keys back into their canonical logical keys conservatively so
    // `fn_modifies.get("Type.method")` always reflects the union over all overloads.
    let mut final_out: BTreeMap<String, BTreeMap<String, ParamModifies>> = BTreeMap::new();
    for (base_key, uniq_keys) in &logical_to_uniq {
        let mut merged: BTreeMap<String, ParamModifies> = BTreeMap::new();
        for uk in uniq_keys {
            if let Some(pmap) = result.get(uk) {
                for (pname, pmod) in pmap {
                    merged
                        .entry(pname.clone())
                        .and_modify(|cur| cur.union_with(pmod))
                        .or_insert_with(|| pmod.clone());
                }
            }
        }
        final_out.insert(base_key.clone(), merged);
    }

    final_out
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

    #[test]
    fn resolves_typed_methods_readonly_field_methods_and_nested_dotted_paths() {
        let src = r#"
record Inner { pos Int, max_len Int }
impl Inner {
    fn advance(inout self) { self.pos = self.pos + 1 }
}
record Outer { inner Inner, items List[Int], count Int, cap Int }
impl Outer {
    pure fn limit(self) Int { self.cap }
    fn bump_count(inout self) { self.count = self.count + 1 }
    fn step(inout self) {
        let lim = self.limit()
        if self.count < lim { self.bump_count() }
    }
    fn bump_inner_direct(inout self) { self.inner.pos = self.inner.pos + 1 }
    fn bump_inner_method(inout self) { self.inner.advance() }
    fn sync_len(inout self) { self.count = self.items.len() }
}
"#;
        let prog = parse(src).expect("parse nested modifies test");
        let mods = compute_program_fn_modifies(&prog);
        assert_eq!(
            mods.get("Outer.step").and_then(|m| m.get("self")),
            Some(&ParamModifies::Fields(BTreeSet::from(["count".to_string()])))
        );
        assert_eq!(
            mods.get("Outer.bump_inner_direct").and_then(|m| m.get("self")),
            Some(&ParamModifies::Fields(BTreeSet::from(["inner.pos".to_string()])))
        );
        assert_eq!(
            mods.get("Outer.bump_inner_method").and_then(|m| m.get("self")),
            Some(&ParamModifies::Fields(BTreeSet::from(["inner.pos".to_string()])))
        );
        assert_eq!(
            mods.get("Outer.sync_len").and_then(|m| m.get("self")),
            Some(&ParamModifies::Fields(BTreeSet::from(["count".to_string()])))
        );
    }
}
