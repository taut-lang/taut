//! Per-Package Public-Interface Digest Isolation for `taut-verify::db`.
//!
//! Splits per-package verification cache dependencies into:
//! - Same-package full signatures (`user_pkg_sig_hashes[own_pkg]`): includes private items.
//! - Downstream-visible public interface (`user_pkg_pub_interface_hashes[dep_pkg]`):
//!   strictly captures `pub` / `pub(pkg)` declarations, signatures, `requires`/`ensures`/
//!   `modifies`/purity/`attrs`, trait `impl`s, and non-`@verify.opaque` `pub pure` bodies
//!   (plus transitively unfolded pure helpers referenced from public surface), while
//!   strictly excluding private function bodies, private helpers, comments, whitespace,
//!   spans, and `NodeId`s.

use crate::db::{
    FN_VERIFY_CACHE_VERSION, PureDepEntry, Sha256FmtWriter, canonical_std_rel_path,
    write_node_and_file_id_agnostic_debug, write_span_and_file_id_agnostic_debug,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use taut_syntax::{
    Attr, Block, Expr, ExprKind, FileVisibility, FnDecl, Item, Program, Stmt, TypeExpr,
};

pub(crate) fn is_verify_opaque_attrs(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        let n = a.name.as_str();
        n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
    })
}

pub(crate) fn fn_is_gpu_body_item(f: &FnDecl) -> bool {
    f.attrs.iter().any(|a| {
        matches!(a.name.as_str(), "gpu.kernel" | "gpu.device" | "gpu.graph")
            || a.name.ends_with(".kernel")
            || a.name.ends_with(".device")
            || a.name.ends_with(".graph")
    })
}

/// Collects nominal non-integer type names (`record`, `enum`, `union`, `bitfield`, `interface`)
/// declared in `prog`, excluding any name that collides with a `type` alias (fail-closed: an
/// ambiguous alias could resolve to an integer type for Phase-1 summary inference).
pub(crate) fn collect_non_int_type_names(prog: &Program) -> BTreeSet<String> {
    let mut alias_names: BTreeSet<String> = BTreeSet::new();
    for item in &prog.items {
        if let Item::TypeAlias(ta) = item {
            alias_names.insert(ta.name.clone());
            if let Some((_, short)) = ta.name.rsplit_once('.') {
                alias_names.insert(short.to_string());
            }
        }
    }
    let mut out: BTreeSet<String> = BTreeSet::new();
    let mut add = |name: &str| {
        if !alias_names.contains(name) {
            out.insert(name.to_string());
        }
        if let Some((_, short)) = name.rsplit_once('.')
            && !alias_names.contains(short)
        {
            out.insert(short.to_string());
        }
    };
    for item in &prog.items {
        match item {
            Item::Record(r) => add(&r.name),
            Item::Enum(e) => add(&e.name),
            Item::Union(u) => add(&u.name),
            Item::Bitfield(b) => add(&b.name),
            Item::Interface(i) => add(&i.name),
            _ => {}
        }
    }
    out
}

/// Conservative superset of function bodies accepted by L0 CTFE, L0 float/bitmask unfolding,
/// L1 SMT `define-fun` encoding, and Phase-1 `inline_simple_pure_tail`.
///
/// Any `while`/`for` loop, assignment, `mutate`/`defer`/`phase`/`ghost`, imperative expression
/// statement (other than statement-position `if`), or `unsafe` block is rejected by all four
/// cross-package body unfolders.
pub(crate) fn block_may_unfold_in_l0_or_smt(blk: &Block) -> bool {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { value, .. } => {
                if !expr_may_unfold_in_l0_or_smt(value) {
                    return false;
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if !expr_may_unfold_in_l0_or_smt(v) {
                    return false;
                }
            }
            Stmt::Expr {
                expr:
                    Expr {
                        kind:
                            ExprKind::If {
                                cond,
                                then_block,
                                else_branch,
                            },
                        ..
                    },
                ..
            } => {
                if !expr_may_unfold_in_l0_or_smt(cond)
                    || !block_may_unfold_in_l0_or_smt(then_block)
                    || !else_branch
                        .as_deref()
                        .is_none_or(expr_may_unfold_in_l0_or_smt)
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    blk.tail.as_deref().is_none_or(expr_may_unfold_in_l0_or_smt)
}

fn expr_may_unfold_in_l0_or_smt(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) => block_may_unfold_in_l0_or_smt(b),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_may_unfold_in_l0_or_smt(cond)
                && block_may_unfold_in_l0_or_smt(then_block)
                && else_branch
                    .as_deref()
                    .is_none_or(expr_may_unfold_in_l0_or_smt)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_may_unfold_in_l0_or_smt(scrutinee)
                && arms.iter().all(|a| {
                    a.guard.as_ref().is_none_or(expr_may_unfold_in_l0_or_smt)
                        && expr_may_unfold_in_l0_or_smt(&a.body)
                })
        }
        ExprKind::Unsafe(_) => false,
        _ => true,
    }
}

/// Fail-closed check for whether `ret_ty` could resolve to an integer type eligible for
/// Phase-1 loop/interval pure return summary inference (`may_infer_pure_summary`).
pub(crate) fn ret_ty_may_infer_phase1_int_summary(
    ret_ty: Option<&TypeExpr>,
    non_int_types: &BTreeSet<String>,
) -> bool {
    let Some(rt) = ret_ty else {
        return false;
    };
    match rt {
        TypeExpr::Tuple(..) | TypeExpr::Fn { .. } | TypeExpr::Array { .. } | TypeExpr::Dyn { .. } => {
            false
        }
        TypeExpr::Named { name, .. } => {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            if matches!(
                short,
                "Unit"
                    | "Bool"
                    | "Text"
                    | "Bytes"
                    | "Float"
                    | "Float16"
                    | "BFloat16"
                    | "Float32"
                    | "Float64"
                    | "CVoid"
                    | "CStr"
                    | "List"
                    | "Map"
                    | "Set"
                    | "Option"
                    | "Result"
                    | "Ptr"
                    | "MutPtr"
                    | "Span"
                    | "MutSpan"
                    | "Slice"
                    | "Channel"
                    | "Mutex"
                    | "Arc"
                    | "Box"
                    | "Future"
                    | "Task"
            ) {
                return false;
            }
            !non_int_types.contains(name.as_str()) && !non_int_types.contains(short)
        }
    }
}

/// True if a `pure` function (or inferred-pure private helper) can ever have its body unfolded
/// or summarized across call boundaries by L0 CTFE, L0 float/bitmask, L1 SMT, or Phase-1.
pub(crate) fn fn_body_may_unfold_as_pure_callee(
    f: &FnDecl,
    non_int_types: &BTreeSet<String>,
) -> bool {
    if is_verify_opaque_attrs(&f.attrs)
        || f.ret_ty.is_none()
        || f.params.iter().any(|p| p.is_inout)
    {
        return false;
    }
    if block_may_unfold_in_l0_or_smt(&f.body) {
        return true;
    }
    f.ensures.is_empty()
        && f.type_params.is_empty()
        && !f.params.iter().any(|p| p.name == "result")
        && ret_ty_may_infer_phase1_int_summary(f.ret_ty.as_ref(), non_int_types)
}

/// Fail-closed check for whether a public function/method's *body* (and its transitively called
/// pure helpers) is ever visible to downstream packages during verification (Study §12).
///
/// Non-unfoldable imperative `pub pure fn`s (e.g., compiler passes taking/returning aggregate
/// records with `while` loops and `inout` helper calls) expose ONLY their signature and contracts
/// downstream; excluding their bodies prevents unrelated private helper edits from cascading
/// invalidation across downstream packages.
pub(crate) fn fn_body_may_affect_downstream(
    f: &FnDecl,
    non_int_types: &BTreeSet<String>,
) -> bool {
    !f.type_params.is_empty()
        || f.is_comptime
        || fn_is_gpu_body_item(f)
        || (f.is_pure && fn_body_may_unfold_as_pure_callee(f, non_int_types))
}

pub(crate) fn item_is_pub_visible(item: &Item) -> bool {
    match item {
        Item::Fn(d) => d.is_pub || d.is_pub_pkg,
        Item::Record(d) => d.is_pub || d.is_pub_pkg,
        Item::Enum(d) => d.is_pub || d.is_pub_pkg,
        Item::TypeAlias(d) => d.is_pub || d.is_pub_pkg,
        Item::Union(d) => d.is_pub || d.is_pub_pkg,
        Item::Bitfield(d) => d.is_pub || d.is_pub_pkg,
        Item::Const(d) => d.is_pub || d.is_pub_pkg,
        Item::ExternFn(d) => d.is_pub || d.is_pub_pkg,
        Item::Interface(d) => d.is_pub || d.is_pub_pkg,
        Item::Macro(d) => d.is_pub || d.is_pub_pkg,
        Item::AttrDecl(d) => d.is_pub || d.is_pub_pkg,
        _ => false,
    }
}

pub(crate) fn item_stable_key(item: &Item) -> String {
    match item {
        Item::Fn(d) => format!("fn:{}", d.name),
        Item::Record(d) => format!("record:{}", d.name),
        Item::Enum(d) => format!("enum:{}", d.name),
        Item::TypeAlias(d) => format!("type:{}", d.name),
        Item::Union(d) => format!("union:{}", d.name),
        Item::Bitfield(d) => format!("bitfield:{}", d.name),
        Item::Const(d) => format!("const:{}", d.name),
        Item::ExternFn(d) => format!("extern:{}", d.name),
        Item::Interface(d) => format!("iface:{}", d.name),
        Item::Macro(d) => format!("macro:{}", d.name),
        Item::AttrDecl(d) => format!("attr:{}", d.name),
        _ => "other".to_string(),
    }
}

/// Computes load-order-independent canonical file keys, canonical package identities (`pkg_id ->
/// canonical identity`), and the set of target-sensitive package IDs (those containing at least
/// one `@cfg`/`@target`-filtered file) so per-function verification cache keys share seamlessly
/// across distinct entrypoints (`main.taut` vs `libkova.taut`) and stay fail-closed across `--target`.
pub(crate) fn compute_canonical_pkg_identities(
    prog: &Program,
) -> (Vec<String>, BTreeMap<u32, String>, BTreeSet<u32>) {
    let fid_canon: Vec<String> = prog
        .source_files
        .iter()
        .map(|p| crate::pkg_meta::canonical_meta_file_key(p))
        .collect();
    let has_real_files = prog
        .source_files
        .iter()
        .enumerate()
        .any(|(fid, s)| fid > 0 || !s.starts_with('<'));
    let mut pkg_files: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    let mut target_sensitive_pkgs: BTreeSet<u32> = BTreeSet::new();
    for (fid, path) in prog.source_files.iter().enumerate() {
        if has_real_files && fid == 0 && path.starts_with('<') {
            continue;
        }
        let pid = prog.file_packages.get(fid).copied().unwrap_or(0);
        pkg_files.entry(pid).or_default().push(path.clone());
        if prog.target_filtered_files.contains(&(fid as u32)) {
            target_sensitive_pkgs.insert(pid);
        }
    }
    let mut pkg_id_to_canon: BTreeMap<u32, String> = BTreeMap::new();
    for (pid, files) in &pkg_files {
        let is_std = !files.is_empty() && files.iter().all(|f| canonical_std_rel_path(f).is_some());
        let (_nm, ident) = crate::pkg_meta_plan::derive_pkg_name_and_identity(files, is_std);
        pkg_id_to_canon.insert(*pid, ident);
    }
    for &pid in &prog.file_packages {
        pkg_id_to_canon
            .entry(pid)
            .or_insert_with(|| format!("pkg_synthetic:{}", pid));
    }
    (fid_canon, pkg_id_to_canon, target_sensitive_pkgs)
}

/// Computes the transitive closure of visible package IDs starting from `own_pkg`.
pub(crate) fn collect_visible_pkgs(
    own_pkg: u32,
    user_pkg_deps: &BTreeMap<u32, BTreeSet<u32>>,
) -> BTreeSet<u32> {
    let mut visible_pkgs: BTreeSet<u32> = BTreeSet::new();
    let mut q: VecDeque<u32> = VecDeque::new();
    if visible_pkgs.insert(own_pkg) {
        q.push_back(own_pkg);
    }
    while let Some(cur_pid) = q.pop_front() {
        if let Some(deps) = user_pkg_deps.get(&cur_pid) {
            for &d in deps {
                if visible_pkgs.insert(d) {
                    q.push_back(d);
                }
            }
        }
    }
    visible_pkgs
}

/// Hashes a `FileVisibility` using canonical package identities (never ephemeral numeric `pkg_id`
/// or `file_id`) so identical items across different entrypoints compute identical cache keys.
pub(crate) fn write_canonical_visibility(
    w: &mut Sha256FmtWriter,
    vis: &FileVisibility,
    pkg_id_to_canon: &BTreeMap<u32, String>,
) {
    let map_pid = |pid: &u32| {
        pkg_id_to_canon
            .get(pid)
            .map(|s| s.as_str())
            .unwrap_or("<unknown>")
    };
    let _ = writeln!(w, "vis_own:{}", map_pid(&vis.own_pkg_id));
    let globs: BTreeSet<&str> = vis.glob_pkgs.iter().map(map_pid).collect();
    let _ = writeln!(w, "vis_glob:{:?}", globs);
    for (sym, pids) in &vis.direct_items {
        let ds: BTreeSet<&str> = pids.iter().map(map_pid).collect();
        let _ = writeln!(w, "vis_dir:{}:{:?}", sym, ds);
    }
    for (sp, pids) in &vis.qualified_spans {
        let ds: BTreeSet<&str> = pids.iter().map(map_pid).collect();
        let line = format!("vis_q:{:?}:{:?}\n", sp, ds);
        write_node_and_file_id_agnostic_debug(w, &line);
    }
    for (ns, (pids, ipath)) in &vis.imported_namespaces {
        let ds: BTreeSet<&str> = pids.iter().map(map_pid).collect();
        let _ = writeln!(w, "vis_ns:{}:{}:{:?}", ns, ipath, ds);
    }
}

/// Collects transitive pure function body hashes reachable from `roots`, optionally scoped strictly
/// to `allowed_pkgs` so pure helpers in unreachable packages never perturb cache keys.
pub(crate) fn collect_transitive_pure_hashes_scoped(
    roots: &BTreeSet<String>,
    pure_by_sym: &BTreeMap<String, Vec<(u32, PureDepEntry)>>,
    fn_sig_refs: &BTreeMap<String, Vec<(u32, BTreeSet<String>)>>,
    allowed_pkgs: Option<&BTreeSet<u32>>,
) -> BTreeMap<String, String> {
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut pure_hashes: BTreeMap<String, String> = BTreeMap::new();

    for r in roots {
        if visited.insert(r.clone()) {
            queue.push_back(r.clone());
        }
    }

    while let Some(sym) = queue.pop_front() {
        if let Some(srefs_list) = fn_sig_refs.get(&sym) {
            for (pid, srefs) in srefs_list {
                if allowed_pkgs.is_none_or(|pkgs| pkgs.contains(pid)) {
                    for r in srefs {
                        if visited.insert(r.clone()) {
                            queue.push_back(r.clone());
                        }
                    }
                }
            }
        }
        if let Some(entries) = pure_by_sym.get(&sym) {
            for (pid, entry) in entries {
                if allowed_pkgs.is_none_or(|pkgs| pkgs.contains(pid)) {
                    pure_hashes
                        .entry(entry.canonical_id.clone())
                        .or_insert_with(|| entry.body_hash.clone());
                    for r in &entry.refs {
                        if visited.insert(r.clone()) {
                            queue.push_back(r.clone());
                        }
                    }
                }
            }
        }
    }
    pure_hashes
}

/// Deterministic, canonical per-package accumulator for full same-package signature digests
/// (including private items), invariant to file load order, `file_id`, and numeric `pkg_id`.
#[derive(Default)]
pub(crate) struct PkgSigAcc {
    entries: BTreeMap<u32, Vec<(String, String)>>,
    own_pure_roots: BTreeMap<u32, BTreeSet<String>>,
}

impl PkgSigAcc {
    pub(crate) fn ensure_pkg(&mut self, pkg_id: u32) {
        self.entries.entry(pkg_id).or_default();
        self.own_pure_roots.entry(pkg_id).or_default();
    }

    pub(crate) fn push_entry(&mut self, pkg_id: u32, key: String, payload: String) {
        self.entries.entry(pkg_id).or_default().push((key, payload));
    }

    pub(crate) fn extend_pure_roots(&mut self, pkg_id: u32, refs: &BTreeSet<String>) {
        if !refs.is_empty() {
            self.own_pure_roots
                .entry(pkg_id)
                .or_default()
                .extend(refs.iter().cloned());
        }
    }

    pub(crate) fn finish(
        self,
        pkg_id_to_canon: &BTreeMap<u32, String>,
        user_pkg_deps: &BTreeMap<u32, BTreeSet<u32>>,
        pure_by_sym: &BTreeMap<String, Vec<(u32, PureDepEntry)>>,
        fn_sig_refs: &BTreeMap<String, Vec<(u32, BTreeSet<String>)>>,
    ) -> BTreeMap<u32, String> {
        let mut out = BTreeMap::new();
        for (pid, list) in self.entries {
            let mut hashed_entries: Vec<(String, String)> = list
                .into_iter()
                .map(|(k, line)| {
                    let mut ew = Sha256FmtWriter::new();
                    write_span_and_file_id_agnostic_debug(&mut ew, &line);
                    (k, ew.finish_hex())
                })
                .collect();
            hashed_entries.sort();
            let pcanon = pkg_id_to_canon
                .get(&pid)
                .map(|s| s.as_str())
                .unwrap_or("<unknown>");
            let mut w = Sha256FmtWriter::new();
            let _ = writeln!(w, "pkg_own_sig:{}:{}", FN_VERIFY_CACHE_VERSION, pcanon);
            for (k, eh) in hashed_entries {
                let _ = writeln!(w, "e:{}:{}", k, eh);
            }
            if let Some(roots) = self.own_pure_roots.get(&pid)
                && !roots.is_empty()
            {
                let vis = collect_visible_pkgs(pid, user_pkg_deps);
                let pdeps = collect_transitive_pure_hashes_scoped(
                    roots,
                    pure_by_sym,
                    fn_sig_refs,
                    Some(&vis),
                );
                for (cid, bh) in pdeps {
                    let _ = writeln!(w, "pkg_own_pure:{}:{}", cid, bh);
                }
            }
            out.insert(pid, w.finish_hex());
        }
        out
    }
}

/// Deterministic per-package accumulator for downstream-visible public interface digests.
#[derive(Default)]
pub(crate) struct PkgPubInterfaceAcc {
    entries: BTreeMap<u32, Vec<(String, String)>>,
    pub_pure_roots: BTreeMap<u32, BTreeSet<String>>,
}

impl PkgPubInterfaceAcc {
    pub(crate) fn ensure_pkg(&mut self, pkg_id: u32) {
        self.entries.entry(pkg_id).or_default();
        self.pub_pure_roots.entry(pkg_id).or_default();
    }

    pub(crate) fn push_entry(&mut self, pkg_id: u32, key: String, payload: String) {
        self.entries.entry(pkg_id).or_default().push((key, payload));
    }

    pub(crate) fn extend_pure_roots(&mut self, pkg_id: u32, refs: &BTreeSet<String>) {
        if !refs.is_empty() {
            self.pub_pure_roots
                .entry(pkg_id)
                .or_default()
                .extend(refs.iter().cloned());
        }
    }

    pub(crate) fn finish(
        self,
        pkg_id_to_canon: &BTreeMap<u32, String>,
        user_pkg_deps: &BTreeMap<u32, BTreeSet<u32>>,
        pure_by_sym: &BTreeMap<String, Vec<(u32, PureDepEntry)>>,
        fn_sig_refs: &BTreeMap<String, Vec<(u32, BTreeSet<String>)>>,
    ) -> BTreeMap<u32, String> {
        let mut out = BTreeMap::new();
        for (pid, list) in self.entries {
            let mut hashed_entries: Vec<(String, String)> = list
                .into_iter()
                .map(|(k, line)| {
                    let mut ew = Sha256FmtWriter::new();
                    write_span_and_file_id_agnostic_debug(&mut ew, &line);
                    (k, ew.finish_hex())
                })
                .collect();
            hashed_entries.sort();
            let pcanon = pkg_id_to_canon
                .get(&pid)
                .map(|s| s.as_str())
                .unwrap_or("<unknown>");
            let mut w = Sha256FmtWriter::new();
            let _ = writeln!(w, "pkg_pub_iface:{}:{}", FN_VERIFY_CACHE_VERSION, pcanon);
            for (k, eh) in hashed_entries {
                let _ = writeln!(w, "e:{}:{}", k, eh);
            }
            if let Some(roots) = self.pub_pure_roots.get(&pid)
                && !roots.is_empty()
            {
                let vis = collect_visible_pkgs(pid, user_pkg_deps);
                let unfolded = collect_transitive_pure_hashes_scoped(
                    roots,
                    pure_by_sym,
                    fn_sig_refs,
                    Some(&vis),
                );
                for (cid, bh) in unfolded {
                    let _ = writeln!(w, "pub_unfolded_pure:{}:{}", cid, bh);
                }
            }
            out.insert(pid, w.finish_hex());
        }
        out
    }
}
