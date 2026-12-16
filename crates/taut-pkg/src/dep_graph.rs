//! Explicit Package/Module Dependency DAG, DFS Cycle Detection (`E0111`), and
//! Per-Package Public-Interface Digest Computation.
//!
//! Guarantees:
//! - Deterministic topological ordering (upstream dependencies before downstream dependents).
//! - Explicit 3-color DFS cycle detection reporting `error[E0111]: circular package dependency: a -> b -> a`.
//! - Sound per-package `public_interface_digest` capturing ONLY downstream-visible items
//!   (`pub`/`pub(pkg)` declarations, contracts, trait impls, and non-`@verify.opaque` `pub pure`
//!   bodies plus their transitively unfolded pure helpers), strictly excluding private function
//!   bodies, private helpers, comments, whitespace, spans, and `NodeId`s.

use super::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;

/// A single package/module vertex in the resolved dependency DAG.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageDepNode {
    pub pkg_id: u32,
    pub name: String,
    pub dir: String,
    pub files: Vec<String>,
    pub dep_pkg_ids: Vec<u32>,
    pub dep_names: Vec<String>,
    /// 64-hex SHA-256 digest of the package's downstream-visible public interface.
    pub public_interface_digest: String,
    pub is_std: bool,
}

impl PackageDepNode {
    pub fn short_digest(&self) -> &str {
        &self.public_interface_digest[..self.public_interface_digest.len().min(12)]
    }
}

/// Resolved acyclic package/module dependency graph in deterministic topological order
/// (upstream dependencies strictly precede downstream dependents).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageDepGraph {
    pub nodes: Vec<PackageDepNode>,
}

impl PackageDepGraph {
    /// Renders a deterministic human-readable representation of the topological DAG.
    pub fn format_text(&self, include_std: bool) -> String {
        let mut out = String::new();
        out.push_str("=== Package Dependency DAG (topological order) ===\n");
        let mut shown = 0usize;
        let mut hidden_std = 0usize;
        let visible_std_names: BTreeSet<&str> = self
            .nodes
            .iter()
            .filter(|n| n.is_std)
            .map(|n| n.name.as_str())
            .collect();
        for node in &self.nodes {
            if !include_std && node.is_std {
                hidden_std += 1;
                continue;
            }
            shown += 1;
            let deps: Vec<&str> = node
                .dep_names
                .iter()
                .map(|s| s.as_str())
                .filter(|d| include_std || !visible_std_names.contains(d))
                .collect();
            let _ = writeln!(
                out,
                "  {}. {} [pub:{}] -> [{}]",
                shown,
                node.name,
                node.short_digest(),
                deps.join(", ")
            );
        }
        if hidden_std > 0 {
            let _ = writeln!(
                out,
                "  (+ {} std/ package(s); pass --verbose-std to include)",
                hidden_std
            );
        }
        out
    }

    pub fn to_json_value(&self, include_std: bool) -> serde_json::Value {
        let nodes: Vec<&PackageDepNode> = self
            .nodes
            .iter()
            .filter(|n| include_std || !n.is_std)
            .collect();
        serde_json::json!({
            "topological_order": nodes.iter().map(|n| &n.name).collect::<Vec<_>>(),
            "packages": nodes,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Unvisited,
    Visiting,
    Visited,
}

/// Deterministic 3-color DFS topological sort with explicit cycle chain reporting (`E0111`).
///
/// Returns `Ok(topo_ids)` where every dependency `v` of `u` appears strictly before `u`,
/// or `Err("error[E0111]: circular package dependency: a -> b -> a")` if any cycle exists.
pub fn topological_sort_packages(
    node_names: &BTreeMap<u32, String>,
    edges: &BTreeMap<u32, BTreeSet<u32>>,
) -> Result<Vec<u32>, String> {
    let mut all_ids: Vec<u32> = node_names.keys().copied().collect();
    all_ids.sort_by(|a, b| {
        let na = node_names.get(a).map(|s| s.as_str()).unwrap_or("");
        let nb = node_names.get(b).map(|s| s.as_str()).unwrap_or("");
        na.cmp(nb).then_with(|| a.cmp(b))
    });

    let mut state: BTreeMap<u32, VisitState> = all_ids
        .iter()
        .map(|&id| (id, VisitState::Unvisited))
        .collect();
    let mut stack: Vec<u32> = Vec::new();
    let mut topo: Vec<u32> = Vec::with_capacity(all_ids.len());

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        u: u32,
        node_names: &BTreeMap<u32, String>,
        edges: &BTreeMap<u32, BTreeSet<u32>>,
        state: &mut BTreeMap<u32, VisitState>,
        stack: &mut Vec<u32>,
        topo: &mut Vec<u32>,
    ) -> Result<(), String> {
        state.insert(u, VisitState::Visiting);
        stack.push(u);

        if let Some(nbrs) = edges.get(&u) {
            let mut sorted_nbrs: Vec<u32> = nbrs
                .iter()
                .copied()
                .filter(|&v| v != u && node_names.contains_key(&v))
                .collect();
            sorted_nbrs.sort_by(|a, b| {
                let na = node_names.get(a).map(|s| s.as_str()).unwrap_or("");
                let nb = node_names.get(b).map(|s| s.as_str()).unwrap_or("");
                na.cmp(nb).then_with(|| a.cmp(b))
            });
            for v in sorted_nbrs {
                match state.get(&v).copied().unwrap_or(VisitState::Unvisited) {
                    VisitState::Visiting => {
                        let start = stack.iter().position(|&x| x == v).unwrap_or(0);
                        let mut chain: Vec<String> = stack[start..]
                            .iter()
                            .map(|id| {
                                node_names
                                    .get(id)
                                    .cloned()
                                    .unwrap_or_else(|| format!("pkg#{}", id))
                            })
                            .collect();
                        chain.push(
                            node_names
                                .get(&v)
                                .cloned()
                                .unwrap_or_else(|| format!("pkg#{}", v)),
                        );
                        return Err(format!(
                            "error[E0111]: circular package dependency: {}",
                            chain.join(" -> ")
                        ));
                    }
                    VisitState::Unvisited => {
                        dfs(v, node_names, edges, state, stack, topo)?;
                    }
                    VisitState::Visited => {}
                }
            }
        }

        stack.pop();
        state.insert(u, VisitState::Visited);
        topo.push(u);
        Ok(())
    }

    for id in all_ids {
        if state.get(&id).copied().unwrap_or(VisitState::Unvisited) == VisitState::Unvisited {
            dfs(id, node_names, edges, &mut state, &mut stack, &mut topo)?;
        }
    }

    Ok(topo)
}

/// Checks `taut.toml` `[dependencies]` (following local path dependencies and patches) for
/// cyclic package dependencies via explicit 3-color DFS, returning topological package names
/// or `error[E0111]: circular package dependency: pkg_a -> pkg_b -> pkg_a`.
pub fn check_manifest_dep_cycles(root_dir: &Path) -> Result<Vec<String>, String> {
    let canon_root = fs::canonicalize(root_dir).unwrap_or_else(|_| root_dir.to_path_buf());
    let Some(root_manifest) = TautManifest::load_from_dir(&canon_root)? else {
        return Ok(Vec::new());
    };
    let ws_manifest = find_enclosing_workspace(&canon_root)?;
    let mut patches: BTreeMap<String, (PathBuf, DepSpec)> = BTreeMap::new();
    if let Some(ws) = &ws_manifest {
        for (k, v) in &ws.patches {
            patches.insert(k.clone(), (ws.root_dir.clone(), v.clone()));
        }
    }
    for (k, v) in &root_manifest.patches {
        patches.insert(k.clone(), (root_manifest.root_dir.clone(), v.clone()));
    }

    let mut dir_to_id: BTreeMap<PathBuf, u32> = BTreeMap::new();
    let mut node_names: BTreeMap<u32, String> = BTreeMap::new();
    let mut edges: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    let mut visited_dirs: BTreeSet<PathBuf> = BTreeSet::new();

    fn pkg_label(dir: &Path, manifest: &TautManifest, override_name: Option<&str>) -> String {
        if !manifest.name.is_empty() {
            manifest.name.clone()
        } else if let Some(ov) = override_name {
            ov.to_string()
        } else {
            dir.file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("root")
                .to_string()
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_manifest_graph(
        dir: &Path,
        override_name: Option<&str>,
        patches: &BTreeMap<String, (PathBuf, DepSpec)>,
        dir_to_id: &mut BTreeMap<PathBuf, u32>,
        node_names: &mut BTreeMap<u32, String>,
        edges: &mut BTreeMap<u32, BTreeSet<u32>>,
        visited_dirs: &mut BTreeSet<PathBuf>,
    ) -> Result<u32, String> {
        let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        let id = if let Some(&existing) = dir_to_id.get(&canon) {
            existing
        } else {
            let next_id = (dir_to_id.len() as u32) + 1;
            dir_to_id.insert(canon.clone(), next_id);
            next_id
        };
        if !visited_dirs.insert(canon.clone()) {
            return Ok(id);
        }
        let manifest = match TautManifest::load_from_dir(&canon)? {
            Some(m) => m,
            None => {
                let lbl = override_name
                    .map(|s| s.to_string())
                    .or_else(|| canon.file_name().and_then(|s| s.to_str()).map(|s| s.to_string()))
                    .unwrap_or_else(|| canon.display().to_string());
                node_names.entry(id).or_insert(lbl);
                edges.entry(id).or_default();
                return Ok(id);
            }
        };
        let label = pkg_label(&canon, &manifest, override_name);
        node_names.insert(id, label);
        edges.entry(id).or_default();

        for (dep_name, raw_spec) in &manifest.dependencies {
            let (base_dir, spec): (&Path, &DepSpec) = if let Some((pr, ps)) = patches.get(dep_name) {
                (pr.as_path(), ps)
            } else {
                (&canon, raw_spec)
            };
            if let Some(dep_dir) = crate::resolve_dep_dir(base_dir, dep_name, spec) {
                let dep_canon = fs::canonicalize(&dep_dir).unwrap_or(dep_dir);
                if dep_canon.is_dir() {
                    let dep_id = collect_manifest_graph(
                        &dep_canon,
                        Some(dep_name),
                        patches,
                        dir_to_id,
                        node_names,
                        edges,
                        visited_dirs,
                    )?;
                    edges.entry(id).or_default().insert(dep_id);
                }
            }
        }
        Ok(id)
    }

    collect_manifest_graph(
        &canon_root,
        None,
        &patches,
        &mut dir_to_id,
        &mut node_names,
        &mut edges,
        &mut visited_dirs,
    )?;

    let topo_ids = topological_sort_packages(&node_names, &edges)?;
    Ok(topo_ids
        .into_iter()
        .filter_map(|id| node_names.get(&id).cloned())
        .collect())
}

// ---------------------------------------------------------------------------
// Span/NodeId-Agnostic Public-Interface Digest Computation
// ---------------------------------------------------------------------------

struct Sha256FmtWriter(Sha256);

impl std::fmt::Write for Sha256FmtWriter {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.0.update(s.as_bytes());
        Ok(())
    }
}

impl Sha256FmtWriter {
    fn new() -> Self {
        Self(Sha256::new())
    }
    fn finish_hex(self) -> String {
        format!("{:x}", self.0.finalize())
    }
}

fn parse_debug_span_tail(s: &str, start: usize) -> Option<usize> {
    let rest = &s[start..];
    let n1 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n1 == 0 {
        return None;
    }
    let rest = rest[n1..].strip_prefix(", end: ")?;
    let n2 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n2 == 0 {
        return None;
    }
    let rest = rest[n2..].strip_prefix(", line: ")?;
    let n3 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n3 == 0 {
        return None;
    }
    let rest = rest[n3..].strip_prefix(", col: ")?;
    let n4 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n4 == 0 {
        return None;
    }
    let rest = rest[n4..].strip_prefix(", file_id: ")?;
    let n5 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n5 == 0 {
        return None;
    }
    let after = rest[n5..].strip_prefix(" }")?;
    Some(s.len() - after.len())
}

fn write_span_and_node_agnostic_debug(w: &mut Sha256FmtWriter, s: &str) {
    let bytes = s.as_bytes();
    let span_needle = b"Span { start: ";
    let node_needle = b"NodeId(";
    let mut i = 0;
    let mut last_flush = 0;
    while i < bytes.len() {
        if i + span_needle.len() <= bytes.len() && &bytes[i..i + span_needle.len()] == span_needle {
            if let Some(end_pos) = parse_debug_span_tail(s, i + span_needle.len()) {
                if i > last_flush {
                    w.0.update(&bytes[last_flush..i]);
                }
                w.0.update(b"Span(_)");
                i = end_pos;
                last_flush = end_pos;
                continue;
            }
        } else if i + node_needle.len() <= bytes.len()
            && &bytes[i..i + node_needle.len()] == node_needle
        {
            let rest = &s[i + node_needle.len()..];
            let nd = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
            if nd > 0 && rest[nd..].starts_with(')') {
                if i > last_flush {
                    w.0.update(&bytes[last_flush..i]);
                }
                w.0.update(b"NodeId(_)");
                let end_pos = i + node_needle.len() + nd + 1;
                i = end_pos;
                last_flush = end_pos;
                continue;
            }
        }
        i += 1;
    }
    if last_flush < bytes.len() {
        w.0.update(&bytes[last_flush..]);
    }
}

fn is_verify_opaque(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        let n = a.name.as_str();
        n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
    })
}

fn item_file_id(item: &Item) -> u32 {
    match item {
        Item::Fn(f) => f.span.file_id,
        Item::Impl(imp) => imp.span.file_id,
        Item::Record(r) => r.span.file_id,
        Item::Enum(e) => e.span.file_id,
        Item::TypeAlias(t) => t.span.file_id,
        Item::Interface(i) => i.span.file_id,
        Item::Const(c) => c.span.file_id,
        Item::Union(u) => u.span.file_id,
        Item::Bitfield(b) => b.span.file_id,
        Item::ExternFn(e) => e.span.file_id,
        Item::Macro(m) => m.span.file_id,
        Item::AttrDecl(a) => a.span.file_id,
        _ => 0,
    }
}

fn insert_sym_and_short(name: &str, out: &mut BTreeSet<String>) {
    if name.is_empty() {
        return;
    }
    out.insert(name.to_string());
    if let Some((_, short)) = name.rsplit_once("__") {
        if !short.is_empty() {
            out.insert(short.to_string());
        }
    }
}

fn collect_refs_type(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            insert_sym_and_short(name, out);
            for a in args {
                collect_refs_type(a, out);
            }
        }
        TypeExpr::Dyn { interface, args, .. } => {
            insert_sym_and_short(interface, out);
            for a in args {
                collect_refs_type(a, out);
            }
        }
        TypeExpr::Tuple(elems, _) => {
            for e in elems {
                collect_refs_type(e, out);
            }
        }
        TypeExpr::Array { elem, .. } => collect_refs_type(elem, out),
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                collect_refs_type(p, out);
            }
            if let Some(r) = ret {
                collect_refs_type(r, out);
            }
        }
    }
}

fn collect_refs_pat(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Wildcard(_) | Pattern::Int(_, _) | Pattern::Bool(_, _) | Pattern::Str(_, _) => {}
        Pattern::Ident(s, _) | Pattern::Variant { name: s, .. } => insert_sym_and_short(s, out),
        Pattern::VariantMulti { name, patterns, .. } => {
            insert_sym_and_short(name, out);
            for p in patterns {
                collect_refs_pat(p, out);
            }
        }
        Pattern::Tuple(ps, _) => {
            for p in ps {
                collect_refs_pat(p, out);
            }
        }
        Pattern::Record { name, fields, .. } => {
            insert_sym_and_short(name, out);
            for (_, p) in fields {
                collect_refs_pat(p, out);
            }
        }
        Pattern::Range { .. } => {}
        Pattern::ConstRange {
            start_const,
            end_const,
            ..
        } => {
            if let Some(s) = start_const {
                insert_sym_and_short(s, out);
            }
            if let Some(e) = end_const {
                insert_sym_and_short(e, out);
            }
        }
        Pattern::Bind { pat, .. } => collect_refs_pat(pat, out),
    }
}

fn collect_refs_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => insert_sym_and_short(s, out),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            collect_refs_expr(left, out);
            collect_refs_expr(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Old(inner)
        | ExprKind::Await(inner)
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. } => collect_refs_expr(inner, out),
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
            collect_refs_expr(inner, out);
            collect_refs_type(ty, out);
        }
        ExprKind::MatchPred { scrutinee, patterns } => {
            collect_refs_expr(scrutinee, out);
            for p in patterns {
                collect_refs_pat(p, out);
            }
        }
        ExprKind::GenericInst { expr: inner, type_args } => {
            collect_refs_expr(inner, out);
            for t in type_args {
                collect_refs_type(t, out);
            }
        }
        ExprKind::Field { target, field } => {
            collect_refs_expr(target, out);
            insert_sym_and_short(field, out);
        }
        ExprKind::TupleIndex { target, .. } => collect_refs_expr(target, out),
        ExprKind::Call { callee, args } => {
            collect_refs_expr(callee, out);
            for a in args {
                collect_refs_expr(&a.value, out);
            }
        }
        ExprKind::RecordLit { name, fields, .. } => {
            insert_sym_and_short(name, out);
            for (_, v) in fields {
                collect_refs_expr(v, out);
            }
        }
        ExprKind::RecordUpdate { name, base, fields, .. } => {
            insert_sym_and_short(name, out);
            collect_refs_expr(base, out);
            for (_, v) in fields {
                collect_refs_expr(v, out);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_refs_expr(e, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_refs_expr(cond, out);
            collect_refs_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_refs_expr(eb, out);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            collect_refs_expr(iter, out);
            collect_refs_block(body, out);
        }
        ExprKind::MacroCall { name, args } => {
            insert_sym_and_short(name, out);
            for a in args {
                collect_refs_expr(a, out);
            }
        }
        ExprKind::QuoteExpr(b) => collect_refs_block(b, out),
        ExprKind::QuoteItems(items) => {
            for it in items {
                collect_refs_item(it, out);
            }
        }
        ExprKind::QuoteMatchArms(arms) => {
            for arm in arms {
                for pat in &arm.patterns {
                    collect_refs_pat(pat, out);
                }
                if let Some(g) = &arm.guard {
                    collect_refs_expr(g, out);
                }
                collect_refs_expr(&arm.body, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_refs_expr(scrutinee, out);
            for arm in arms {
                for pat in &arm.patterns {
                    collect_refs_pat(pat, out);
                }
                if let Some(g) = &arm.guard {
                    collect_refs_expr(g, out);
                }
                collect_refs_expr(&arm.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_refs_block(b, out);
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                if let Some(t) = &p.ty {
                    collect_refs_type(t, out);
                }
            }
            if let Some(r) = ret_ty {
                collect_refs_type(r, out);
            }
            collect_refs_expr(body, out);
        }
        ExprKind::Quantifier { triggers, lo, hi, body, .. } => {
            for t in triggers {
                collect_refs_expr(t, out);
            }
            collect_refs_expr(lo, out);
            collect_refs_expr(hi, out);
            collect_refs_expr(body, out);
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::UnitValue { .. } => {}
    }
}

fn collect_refs_block(blk: &Block, out: &mut BTreeSet<String>) {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
                if let Some(t) = ty {
                    collect_refs_type(t, out);
                }
                collect_refs_expr(value, out);
            }
            Stmt::LetRecord { ty, value, .. } => {
                collect_refs_type(ty, out);
                collect_refs_expr(value, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_refs_expr(target, out);
                collect_refs_expr(value, out);
            }
            Stmt::Return { value: Some(v), .. } => collect_refs_expr(v, out),
            Stmt::Assert { cond, proof, .. } => {
                collect_refs_expr(cond, out);
                if let Some(pb) = proof {
                    collect_refs_block(pb, out);
                }
            }
            Stmt::Expr { expr, .. } => collect_refs_expr(expr, out),
            Stmt::While { cond, invariants, decreases, body, .. } => {
                collect_refs_expr(cond, out);
                for inv in invariants {
                    collect_refs_expr(inv, out);
                }
                if let Some(d) = decreases {
                    collect_refs_expr(d, out);
                }
                collect_refs_block(body, out);
            }
            Stmt::For { iter, step, invariants, decreases, body, .. } => {
                collect_refs_expr(iter, out);
                if let Some(s) = step {
                    collect_refs_expr(s, out);
                }
                for inv in invariants {
                    collect_refs_expr(inv, out);
                }
                if let Some(d) = decreases {
                    collect_refs_expr(d, out);
                }
                collect_refs_block(body, out);
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => collect_refs_block(body, out),
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_refs_expr(tail, out);
    }
}

fn collect_refs_params(params: &[ParamDecl], out: &mut BTreeSet<String>) {
    for p in params {
        collect_refs_type(&p.ty, out);
        if let Some(pred) = &p.predicate {
            collect_refs_expr(pred, out);
        }
        if let Some(d) = &p.default {
            collect_refs_expr(d, out);
        }
    }
}

fn collect_refs_fn_sig(f: &FnDecl, out: &mut BTreeSet<String>) {
    collect_refs_params(&f.params, out);
    if let Some(r) = &f.ret_ty {
        collect_refs_type(r, out);
    }
    for req in &f.requires {
        collect_refs_expr(req, out);
    }
    for ens in &f.ensures {
        collect_refs_expr(ens, out);
    }
    for dec in &f.decreases {
        collect_refs_expr(dec, out);
    }
}

fn collect_refs_item(item: &Item, out: &mut BTreeSet<String>) {
    match item {
        Item::Fn(f) => {
            insert_sym_and_short(&f.name, out);
            collect_refs_fn_sig(f, out);
            collect_refs_block(&f.body, out);
        }
        Item::Impl(imp) => {
            collect_refs_type(&imp.target_ty, out);
            if let Some(iface) = &imp.interface {
                collect_refs_type(iface, out);
            }
            for m in &imp.methods {
                insert_sym_and_short(&m.name, out);
                collect_refs_fn_sig(m, out);
                collect_refs_block(&m.body, out);
            }
        }
        Item::Record(r) => {
            for f in &r.fields {
                collect_refs_type(&f.ty, out);
                if let Some(p) = &f.predicate {
                    collect_refs_expr(p, out);
                }
                if let Some(d) = &f.default {
                    collect_refs_expr(d, out);
                }
            }
            for wc in &r.where_clauses {
                collect_refs_expr(wc, out);
            }
        }
        Item::Enum(e) => {
            for v in &e.variants {
                for fd in &v.fields {
                    collect_refs_type(&fd.ty, out);
                    if let Some(p) = &fd.predicate {
                        collect_refs_expr(p, out);
                    }
                    if let Some(d) = &fd.default {
                        collect_refs_expr(d, out);
                    }
                }
                if let Some(vp) = &v.predicate {
                    collect_refs_expr(vp, out);
                }
            }
        }
        Item::TypeAlias(ta) => {
            collect_refs_type(&ta.base, out);
            if let Some(p) = &ta.predicate {
                collect_refs_expr(p, out);
            }
        }
        Item::Const(c) => {
            collect_refs_type(&c.ty, out);
            collect_refs_expr(&c.value, out);
        }
        _ => {}
    }
}

#[derive(Clone)]
struct PureBodyEntry {
    canonical_id: String,
    body_hash: String,
    refs: BTreeSet<String>,
}

fn format_fn_sig_canon(f: &FnDecl) -> String {
    format!(
        "fn_sig:{} pub={} pub_pkg={} pure={} async={} ghost={} unsafe={} comptime={} tp={:?} tpb={:?} tpw={:?} params={:?} ret={:?} eff={:?} req={:?} ens={:?} dec={:?} attrs={:?}\n",
        f.name,
        f.is_pub,
        f.is_pub_pkg,
        f.is_pure,
        f.is_async,
        f.is_ghost,
        f.is_unsafe,
        f.is_comptime,
        f.type_params,
        f.type_param_bounds,
        f.type_param_where,
        f.params,
        f.ret_ty,
        f.effects,
        f.requires,
        f.ensures,
        f.decreases,
        f.attrs,
    )
}

/// Computes the deterministic SHA-256 `public_interface_digest` for `pkg_id` in `prog`.
///
/// Captures ONLY downstream-visible items:
/// - `pub` / `pub(pkg)` types (`record`, `enum`, `type` alias + `where` invariants, `union`, `bitfield`)
/// - `pub` / `pub(pkg)` `fn` & `impl` method signatures + `requires`/`ensures`/`decreases`/purity/`attrs`
/// - `pub` / `pub(pkg)` `const`, `extern fn`, `interface`, `macro`, `attr`
/// - Trait `impl Interface for Type` headers & methods
/// - For non-`@verify.opaque` `pub pure` functions/methods (and pure functions transitively
///   referenced by public contracts, `where` invariants, `pub const`s, or unfolded `pub pure` bodies):
///   their span-agnostic body hash so soundness is preserved under L0/Z3 unfolding.
///
/// Strictly EXCLUDES private (`!is_pub && !is_pub_pkg`) function bodies, private helpers (unless
/// transitively unfolded by a public pure fn/contract), private types/consts, comments, whitespace,
/// spans, and `NodeId`s.
pub fn compute_package_public_interface_digest(prog: &Program, pkg_id: u32) -> String {
    let mut pure_by_sym: BTreeMap<String, Vec<PureBodyEntry>> = BTreeMap::new();
    for item in &prog.items {
        let fid = item_file_id(item);
        if prog.test_file_ids.contains(&fid) {
            continue;
        }
        let item_pkg = prog.file_packages.get(fid as usize).copied().unwrap_or(0);
        if item_pkg != pkg_id {
            continue;
        }
        match item {
            Item::Fn(f) if f.is_pure || (!f.is_pub && !f.is_pub_pkg && !f.is_async && !f.is_unsafe && f.effects.is_empty()) => {
                // Index both explicit `pure fn` and potentially auto-inferred private pure helpers
                // so transitive unfolding from a `pub pure` fn or `pub` contract hashes their bodies!
                let mut bw = Sha256FmtWriter::new();
                write_span_and_node_agnostic_debug(
                    &mut bw,
                    &format!("pure_body:{}:{:?}\n", f.name, f.body),
                );
                let mut refs = BTreeSet::new();
                collect_refs_fn_sig(f, &mut refs);
                collect_refs_block(&f.body, &mut refs);
                let entry = PureBodyEntry {
                    canonical_id: format!("fn:{}", f.name),
                    body_hash: bw.finish_hex(),
                    refs,
                };
                let mut keys = BTreeSet::new();
                insert_sym_and_short(&f.name, &mut keys);
                for k in keys {
                    pure_by_sym.entry(k).or_default().push(entry.clone());
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if m.is_pure {
                        let mut bw = Sha256FmtWriter::new();
                        write_span_and_node_agnostic_debug(
                            &mut bw,
                            &format!("impl_pure_body:{}:{:?}\n", m.name, m.body),
                        );
                        let mut refs = BTreeSet::new();
                        collect_refs_fn_sig(m, &mut refs);
                        collect_refs_block(&m.body, &mut refs);
                        let entry = PureBodyEntry {
                            canonical_id: format!("impl_m:{}:{}", imp.target_ty.display_name(), m.name),
                            body_hash: bw.finish_hex(),
                            refs,
                        };
                        let mut keys = BTreeSet::new();
                        insert_sym_and_short(&m.name, &mut keys);
                        for k in keys {
                            pure_by_sym.entry(k).or_default().push(entry.clone());
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut entries: Vec<(String, String)> = Vec::new();
    let mut pub_pure_roots: BTreeSet<String> = BTreeSet::new();

    for item in &prog.items {
        let fid = item_file_id(item);
        if prog.test_file_ids.contains(&fid) {
            continue;
        }
        let item_pkg = prog.file_packages.get(fid as usize).copied().unwrap_or(0);
        if item_pkg != pkg_id {
            continue;
        }
        match item {
            Item::Fn(f) if f.is_pub || f.is_pub_pkg => {
                entries.push((format!("fn:{}", f.name), format_fn_sig_canon(f)));
                collect_refs_fn_sig(f, &mut pub_pure_roots);
                if (f.is_pure && !is_verify_opaque(&f.attrs)) || !f.type_params.is_empty() {
                    entries.push((
                        format!("fn_pure_body:{}", f.name),
                        format!("pure_body:{}:{:?}\n", f.name, f.body),
                    ));
                    collect_refs_block(&f.body, &mut pub_pure_roots);
                }
            }
            Item::Record(r) if r.is_pub || r.is_pub_pkg => {
                entries.push((format!("record:{}", r.name), format!("record:{:?}\n", r)));
                for fld in &r.fields {
                    collect_refs_type(&fld.ty, &mut pub_pure_roots);
                    if let Some(p) = &fld.predicate {
                        collect_refs_expr(p, &mut pub_pure_roots);
                    }
                    if let Some(d) = &fld.default {
                        collect_refs_expr(d, &mut pub_pure_roots);
                    }
                }
                for inv in &r.where_clauses {
                    collect_refs_expr(inv, &mut pub_pure_roots);
                }
            }
            Item::Enum(e) if e.is_pub || e.is_pub_pkg => {
                entries.push((format!("enum:{}", e.name), format!("enum:{:?}\n", e)));
                for v in &e.variants {
                    for fld in &v.fields {
                        collect_refs_type(&fld.ty, &mut pub_pure_roots);
                    }
                }
            }
            Item::TypeAlias(t) if t.is_pub || t.is_pub_pkg => {
                entries.push((format!("type:{}", t.name), format!("type:{:?}\n", t)));
                collect_refs_type(&t.base, &mut pub_pure_roots);
                if let Some(p) = &t.predicate {
                    collect_refs_expr(p, &mut pub_pure_roots);
                }
            }
            Item::Union(u) if u.is_pub || u.is_pub_pkg => {
                entries.push((format!("union:{}", u.name), format!("union:{:?}\n", u)));
            }
            Item::Bitfield(b) if b.is_pub || b.is_pub_pkg => {
                entries.push((format!("bitfield:{}", b.name), format!("bitfield:{:?}\n", b)));
            }
            Item::Const(c) if c.is_pub || c.is_pub_pkg => {
                entries.push((format!("const:{}", c.name), format!("const:{:?}\n", c)));
                collect_refs_type(&c.ty, &mut pub_pure_roots);
                collect_refs_expr(&c.value, &mut pub_pure_roots);
            }
            Item::ExternFn(ef) if ef.is_pub || ef.is_pub_pkg => {
                entries.push((format!("extern:{}", ef.name), format!("extern:{:?}\n", ef)));
            }
            Item::Interface(i) if i.is_pub || i.is_pub_pkg => {
                entries.push((format!("iface:{}", i.name), format!("iface:{:?}\n", i)));
                for m in &i.methods {
                    collect_refs_params(&m.params, &mut pub_pure_roots);
                    if let Some(r) = &m.ret_ty {
                        collect_refs_type(r, &mut pub_pure_roots);
                    }
                    for req in &m.requires {
                        collect_refs_expr(req, &mut pub_pure_roots);
                    }
                    for ens in &m.ensures {
                        collect_refs_expr(ens, &mut pub_pure_roots);
                    }
                }
            }
            Item::Macro(m) if m.is_pub || m.is_pub_pkg => {
                entries.push((format!("macro:{}", m.name), format!("macro:{:?}\n", m)));
            }
            Item::AttrDecl(a) if a.is_pub || a.is_pub_pkg => {
                entries.push((format!("attr:{}", a.name), format!("attr:{:?}\n", a)));
            }
            Item::Impl(imp) => {
                let is_trait_impl = imp.interface.is_some();
                let visible_methods: Vec<&FnDecl> = imp
                    .methods
                    .iter()
                    .filter(|m| is_trait_impl || m.is_pub || m.is_pub_pkg)
                    .collect();
                if is_trait_impl || !visible_methods.is_empty() {
                    let target_disp = imp.target_ty.display_name();
                    let iface_disp = imp
                        .interface
                        .as_ref()
                        .map(|t| t.display_name())
                        .unwrap_or_default();
                    let hdr = format!(
                        "impl_hdr:iface={:?} target={:?} tp={:?} tpb={:?} tpw={:?} assoc={:?} attrs={:?}\n",
                        imp.interface,
                        imp.target_ty,
                        imp.type_params,
                        imp.type_param_bounds,
                        imp.type_param_where,
                        imp.assoc_bindings,
                        imp.attrs,
                    );
                    entries.push((format!("impl:{}:{}", target_disp, iface_disp), hdr));
                    for m in visible_methods {
                        entries.push((
                            format!("impl_m:{}:{}:{}", target_disp, iface_disp, m.name),
                            format_fn_sig_canon(m),
                        ));
                        collect_refs_fn_sig(m, &mut pub_pure_roots);
                        if (m.is_pure && !is_verify_opaque(&m.attrs))
                            || !m.type_params.is_empty()
                            || !imp.type_params.is_empty()
                        {
                            entries.push((
                                format!("impl_m_pure:{}:{}:{}", target_disp, iface_disp, m.name),
                                format!("impl_pure_body:{}:{:?}\n", m.name, m.body),
                            ));
                            collect_refs_block(&m.body, &mut pub_pure_roots);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // Transitive closure of pure helpers referenced from any public contract / invariant /
    // `pub const` / non-opaque `pub pure` body inside this package.
    let mut visited_syms: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut unfolded_pures: BTreeMap<String, String> = BTreeMap::new();
    for r in pub_pure_roots {
        if visited_syms.insert(r.clone()) {
            queue.push_back(r);
        }
    }
    while let Some(sym) = queue.pop_front() {
        if let Some(list) = pure_by_sym.get(&sym) {
            for pe in list {
                unfolded_pures
                    .entry(pe.canonical_id.clone())
                    .or_insert_with(|| pe.body_hash.clone());
                for r in &pe.refs {
                    if visited_syms.insert(r.clone()) {
                        queue.push_back(r.clone());
                    }
                }
            }
        }
    }

    entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut w = Sha256FmtWriter::new();
    let _ = writeln!(w, "taut_pkg_pub_iface_v1");
    for (k, v) in entries {
        let _ = writeln!(w, "k:{}", k);
        write_span_and_node_agnostic_debug(&mut w, &v);
    }
    for (cid, bh) in unfolded_pures {
        let _ = writeln!(w, "unfolded_pure:{}:{}", cid, bh);
    }
    w.finish_hex()
}

fn std_rel_path_from_str(path: &str) -> Option<String> {
    let norm = path.replace('\\', "/");
    if norm.starts_with("std/") {
        Some(norm)
    } else if let Some(pos) = norm.rfind("/std/") {
        Some(norm[pos + 1..].to_string())
    } else {
        None
    }
}

fn derive_pkg_display_name(files: &[String], is_std: bool) -> (String, String) {
    let Some(first) = files.first() else {
        return ("<root>".to_string(), ".".to_string());
    };
    if is_std {
        if let Some(rel) = std_rel_path_from_str(first) {
            let dir = Path::new(&rel)
                .parent()
                .map(|p| p.to_string_lossy().replace('\\', "/"))
                .unwrap_or_else(|| "std".to_string());
            let name = dir.trim_matches('/').replace('/', ".");
            return (if name.is_empty() { "std".to_string() } else { name }, dir);
        }
    }
    let p = Path::new(first);
    let dir_path = p.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    let dir_str = dir_path.to_string_lossy().replace('\\', "/");
    if let Ok(Some(m)) = TautManifest::load_from_dir(dir_path) {
        if !m.name.is_empty() {
            return (m.name, dir_str);
        }
    }
    if files.len() == 1 && !dir_path.join("taut.toml").is_file() {
        let stem = source_file_stem(p);
        let dir_base = dir_path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if !dir_base.is_empty() && dir_base != "." && !stem.is_empty() && stem != dir_base {
            // Standalone file inside a non-package directory vs directory package:
            // If parent dir looks like a package subdir (not temp/root), prefer dir_base when
            // files are loaded as a directory package; fall back to stem for standalone scripts.
            if !dir_base.starts_with("taut_") {
                return (dir_base.to_string(), dir_str);
            }
            return (stem, dir_str);
        }
    }
    let name = dir_path
        .file_name()
        .and_then(|s| s.to_str())
        .map(|s| s.to_string())
        .unwrap_or_else(|| source_file_stem(p));
    (if name.is_empty() { "pkg".to_string() } else { name }, dir_str)
}

/// Builds the explicit acyclic `PackageDepGraph` (in deterministic topological order, with
/// per-package `public_interface_digest`s) from a loaded `Program`.
///
/// Fails closed with `error[E0111]: circular package dependency: ...` if any cycle is present.
pub fn build_program_dep_graph(prog: &Program) -> Result<PackageDepGraph, String> {
    let has_real_files = prog
        .source_files
        .iter()
        .enumerate()
        .any(|(fid, s)| fid > 0 || !s.starts_with('<'));

    let mut pkg_files: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    for (fid, path) in prog.source_files.iter().enumerate() {
        if has_real_files && fid == 0 && path.starts_with('<') {
            continue;
        }
        let pid = prog.file_packages.get(fid).copied().unwrap_or(0);
        pkg_files.entry(pid).or_default().push(path.clone());
    }
    if pkg_files.is_empty() {
        pkg_files.insert(0, vec!["<inline>".to_string()]);
    }

    let mut pkg_is_std: BTreeMap<u32, bool> = BTreeMap::new();
    let mut raw_names: BTreeMap<u32, String> = BTreeMap::new();
    let mut pkg_dirs: BTreeMap<u32, String> = BTreeMap::new();
    let mut name_counts: BTreeMap<String, usize> = BTreeMap::new();

    for (&pid, files) in &pkg_files {
        let is_std = !files.is_empty() && files.iter().all(|f| std_rel_path_from_str(f).is_some());
        pkg_is_std.insert(pid, is_std);
        let (nm, dir) = derive_pkg_display_name(files, is_std);
        *name_counts.entry(nm.clone()).or_insert(0) += 1;
        raw_names.insert(pid, nm);
        pkg_dirs.insert(pid, dir);
    }

    // Disambiguate colliding basenames deterministically with parent directory segment.
    let mut node_names: BTreeMap<u32, String> = BTreeMap::new();
    for (&pid, nm) in &raw_names {
        if name_counts.get(nm).copied().unwrap_or(0) > 1 {
            let dir = pkg_dirs.get(&pid).map(|s| s.as_str()).unwrap_or("");
            let parent = Path::new(dir)
                .parent()
                .and_then(|p| p.file_name())
                .and_then(|s| s.to_str())
                .unwrap_or("");
            let disamb = if !parent.is_empty() {
                format!("{}/{}", parent, nm)
            } else {
                format!("{}#{}", nm, pid)
            };
            node_names.insert(pid, disamb);
        } else {
            node_names.insert(pid, nm.clone());
        }
    }

    let mut edges: BTreeMap<u32, BTreeSet<u32>> = pkg_files.keys().map(|&pid| (pid, BTreeSet::new())).collect();
    for (fid, vis) in prog.file_visibility.iter().enumerate() {
        if has_real_files && fid == 0 && prog.source_files.first().is_some_and(|s| s.starts_with('<')) {
            continue;
        }
        let own_pkg = prog.file_packages.get(fid).copied().unwrap_or(vis.own_pkg_id);
        let dep_set = edges.entry(own_pkg).or_default();
        for &dpid in vis
            .glob_pkgs
            .iter()
            .chain(vis.direct_items.values().flatten())
            .chain(vis.qualified_spans.values().flatten())
            .chain(vis.imported_namespaces.values().flat_map(|(ps, _)| ps.iter()))
        {
            if dpid != own_pkg && node_names.contains_key(&dpid) {
                dep_set.insert(dpid);
            }
        }
    }

    let topo_ids = topological_sort_packages(&node_names, &edges)?;
    let mut nodes = Vec::with_capacity(topo_ids.len());
    for pid in topo_ids {
        let mut dep_ids: Vec<u32> = edges
            .get(&pid)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();
        dep_ids.sort_by(|a, b| {
            let na = node_names.get(a).map(|s| s.as_str()).unwrap_or("");
            let nb = node_names.get(b).map(|s| s.as_str()).unwrap_or("");
            na.cmp(nb).then_with(|| a.cmp(b))
        });
        let dep_names: Vec<String> = dep_ids
            .iter()
            .filter_map(|d| node_names.get(d).cloned())
            .collect();
        let mut files = pkg_files.get(&pid).cloned().unwrap_or_default();
        files.sort();
        nodes.push(PackageDepNode {
            pkg_id: pid,
            name: node_names.get(&pid).cloned().unwrap_or_else(|| format!("pkg#{}", pid)),
            dir: pkg_dirs.get(&pid).cloned().unwrap_or_default(),
            files,
            dep_pkg_ids: dep_ids,
            dep_names,
            public_interface_digest: compute_package_public_interface_digest(prog, pid),
            is_std: pkg_is_std.get(&pid).copied().unwrap_or(false),
        });
    }

    Ok(PackageDepGraph { nodes })
}

#[cfg(test)]
mod dep_graph_tests {
    use super::*;

    #[test]
    fn dfs_cycle_detection_emits_e0111_with_exact_chain() {
        let mut names = BTreeMap::new();
        names.insert(1, "pkg_a".to_string());
        names.insert(2, "pkg_b".to_string());
        names.insert(3, "pkg_c".to_string());
        let mut edges = BTreeMap::new();
        edges.insert(1, BTreeSet::from([2]));
        edges.insert(2, BTreeSet::from([3]));
        edges.insert(3, BTreeSet::from([1]));
        let err = topological_sort_packages(&names, &edges)
            .expect_err("3-node cycle must fail closed with E0111");
        assert!(
            err.contains("E0111") && err.contains("pkg_a -> pkg_b -> pkg_c -> pkg_a"),
            "unexpected cycle diagnostic: {}",
            err
        );
    }

    #[test]
    fn public_interface_digest_ignores_private_edits_and_tracks_pub_contracts_and_pub_pure_bodies() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_dep_graph_digest_unit_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(tmp.join("upstream")).unwrap();
        fs::create_dir_all(tmp.join("app")).unwrap();
        fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"dag_unit\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(
            tmp.join("upstream/lib.taut"),
            r#"
fn priv_helper(x Int) Int {
    x + 1
}

pub fn api(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    let v = priv_helper(x)
    if v >= 0 { v } else { 0 }
}

pub pure fn doubled(x Int) Int {
    x * 2
}
"#,
        )
        .unwrap();
        fs::write(
            tmp.join("app/main.taut"),
            "import upstream\npub fn main() Int { upstream.api(5) + upstream.doubled(3) }\n",
        )
        .unwrap();

        let p1 = load_program_with_imports(&tmp.join("app/main.taut")).expect("load p1");
        let g1 = build_program_dep_graph(&p1).expect("dag p1");
        let up1 = g1.nodes.iter().find(|n| n.name == "upstream").expect("upstream node").clone();
        let app1 = g1.nodes.iter().find(|n| n.name == "app").expect("app node").clone();
        let pos_up = g1.nodes.iter().position(|n| n.name == "upstream").unwrap();
        let pos_app = g1.nodes.iter().position(|n| n.name == "app").unwrap();
        assert!(pos_up < pos_app, "upstream must precede app in topological order");
        assert!(app1.dep_names.contains(&"upstream".to_string()));

        // Edit 1: modify private helper body + add comments + add another private helper
        fs::write(
            tmp.join("upstream/lib.taut"),
            r#"
// Updated private implementation comment!
fn priv_helper(x Int) Int {
    let t = x + 42
    t - 10
}

fn brand_new_private(y Int) Int { y * 3 }

pub fn api(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    let v = priv_helper(x)
    if v >= 0 { v } else { 0 }
}

pub pure fn doubled(x Int) Int {
    x * 2
}
"#,
        )
        .unwrap();
        let p2 = load_program_with_imports(&tmp.join("app/main.taut")).expect("load p2");
        let g2 = build_program_dep_graph(&p2).expect("dag p2");
        let up2 = g2.nodes.iter().find(|n| n.name == "upstream").unwrap();
        assert_eq!(
            up1.public_interface_digest, up2.public_interface_digest,
            "private helper/comment/whitespace edits MUST NOT change public_interface_digest"
        );

        // Edit 2: change `pub` contract `ensures`
        fs::write(
            tmp.join("upstream/lib.taut"),
            r#"
fn priv_helper(x Int) Int { x + 1 }

pub fn api(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    let v = priv_helper(x)
    if v >= 1 { v } else { 1 }
}

pub pure fn doubled(x Int) Int {
    x * 2
}
"#,
        )
        .unwrap();
        let p3 = load_program_with_imports(&tmp.join("app/main.taut")).expect("load p3");
        let g3 = build_program_dep_graph(&p3).expect("dag p3");
        let up3 = g3.nodes.iter().find(|n| n.name == "upstream").unwrap();
        assert_ne!(
            up1.public_interface_digest, up3.public_interface_digest,
            "editing pub ensures contract MUST change public_interface_digest"
        );

        // Edit 3: change non-opaque `pub pure` body
        fs::write(
            tmp.join("upstream/lib.taut"),
            r#"
fn priv_helper(x Int) Int { x + 1 }

pub fn api(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    let v = priv_helper(x)
    if v >= 0 { v } else { 0 }
}

pub pure fn doubled(x Int) Int {
    x * 3
}
"#,
        )
        .unwrap();
        let p4 = load_program_with_imports(&tmp.join("app/main.taut")).expect("load p4");
        let g4 = build_program_dep_graph(&p4).expect("dag p4");
        let up4 = g4.nodes.iter().find(|n| n.name == "upstream").unwrap();
        assert_ne!(
            up1.public_interface_digest, up4.public_interface_digest,
            "editing unfolded pub pure body MUST change public_interface_digest"
        );

        let _ = fs::remove_dir_all(&tmp);
    }
}
