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
    FN_VERIFY_CACHE_VERSION, PureDepEntry, Sha256FmtWriter, VERIFY_CACHE_VERSION,
    canonical_std_rel_path, collect_refs_block, collect_refs_expr, collect_refs_fn_sig,
    collect_refs_type, item_file_id, write_span_and_file_id_agnostic_debug,
};
use crate::pkg_meta::PKG_META_FORMAT_VERSION;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use taut_syntax::{
    Attr, Block, Expr, ExprKind, FileVisibility, FnDecl, Item, Program, Span, Stmt, TypeExpr,
};

/// Logical contract & effect interface digest for a single function or method symbol.
/// Captures visibility, purity (`is_pure`/`eff_pure`), effects, `requires`/`ensures`/`decreases`,
/// attributes (`@mem.no_heap`, `@mem.fip`, `@verify.*`, `@lock.*`), precise transitive `modifies`
/// frame, totality, ghostness, recursion SCC, and single-shot HOF status — NEVER private body AST.
#[derive(Debug, Clone)]
pub(crate) struct ContractDepEntry {
    pub canonical_id: String,
    pub contract_hash: String,
    pub sig_refs: BTreeSet<String>,
}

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
            Stmt::Assign {
                target: Expr {
                    kind: ExprKind::Ident(_),
                    ..
                },
                value,
                ..
            } => {
                if !expr_may_unfold_in_l0_or_smt(value) {
                    return false;
                }
            }
            Stmt::Expr {
                expr:
                    Expr {
                        kind: ExprKind::Block(b),
                        ..
                    },
                ..
            } => {
                if !block_may_unfold_in_l0_or_smt(b) {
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
/// or `file_id`) AND scopes `qualified_spans` strictly to:
/// 1. the file-level canonical set of distinct packages referenced via qualified syntax (no byte
///    offsets — preserves `fn_check.rs` constant-reachability soundness), plus
/// 2. item-local `qualified_spans` entries inside `[item_span.start, item_span.end]` encoded with
///    item-relative offsets `(start - item_span.start, end - item_span.start)` so byte-length edits
///    elsewhere in the same file NEVER perturb this item's visibility hash!
pub(crate) fn write_canonical_visibility(
    w: &mut Sha256FmtWriter,
    vis: &FileVisibility,
    pkg_id_to_canon: &BTreeMap<u32, String>,
    item_span: Span,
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
    let mut all_q_pkgs: BTreeSet<&str> = BTreeSet::new();
    for (&(sp_start, sp_end), pids) in &vis.qualified_spans {
        let ds: BTreeSet<&str> = pids.iter().map(map_pid).collect();
        all_q_pkgs.extend(ds.iter().copied());
        if item_span.end > item_span.start && sp_start >= item_span.start && sp_end <= item_span.end {
            let _ = writeln!(
                w,
                "vis_ql:({},{})={:?}",
                sp_start - item_span.start,
                sp_end - item_span.start,
                ds
            );
        }
    }
    if !all_q_pkgs.is_empty() {
        let _ = writeln!(w, "vis_q_pkgs:{:?}", all_q_pkgs);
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

/// Fine-grained 2-layer transitive dependency closure over visible packages:
/// - Always collects Layer-2 **Logical Contract & Effect Interface** hashes (`fn_contract_by_sym`)
///   and expands signature references (`sig_refs`) — NEVER expanding private bodies of impure callees!
/// - Collects Layer-3 **Body-Unfolding** hashes (`body_dep_by_sym`) ONLY for functions whose body
///   can be unfolded/monomorphized/inspected by callers (unfoldable pure/inferred-pure, generic,
///   `comptime`, GPU), expanding their body references transitively.
/// - Optionally includes `opaque_or_loop_pure_by_sym` ONLY when `include_opaque_or_loop_bodies` is
///   true (caller mentions `reveal` or carries `@verify.lean`).
pub(crate) fn collect_transitive_fn_deps_scoped(
    roots: &BTreeSet<String>,
    fn_contract_by_sym: &BTreeMap<String, Vec<(u32, ContractDepEntry)>>,
    body_dep_by_sym: &BTreeMap<String, Vec<(u32, PureDepEntry)>>,
    opaque_or_loop_pure_by_sym: &BTreeMap<String, Vec<(u32, PureDepEntry)>>,
    allowed_pkgs: Option<&BTreeSet<u32>>,
    include_opaque_or_loop_bodies: bool,
) -> (BTreeMap<String, String>, BTreeMap<String, String>) {
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut contract_hashes: BTreeMap<String, String> = BTreeMap::new();
    let mut body_hashes: BTreeMap<String, String> = BTreeMap::new();

    for r in roots {
        if visited.insert(r.clone()) {
            queue.push_back(r.clone());
        }
    }

    while let Some(sym) = queue.pop_front() {
        if let Some(entries) = fn_contract_by_sym.get(&sym) {
            for (pid, entry) in entries {
                if allowed_pkgs.is_none_or(|pkgs| pkgs.contains(pid)) {
                    contract_hashes
                        .entry(entry.canonical_id.clone())
                        .or_insert_with(|| entry.contract_hash.clone());
                    for r in &entry.sig_refs {
                        if visited.insert(r.clone()) {
                            queue.push_back(r.clone());
                        }
                    }
                }
            }
        }
        if let Some(entries) = body_dep_by_sym.get(&sym) {
            for (pid, entry) in entries {
                if allowed_pkgs.is_none_or(|pkgs| pkgs.contains(pid)) {
                    body_hashes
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
        if include_opaque_or_loop_bodies
            && let Some(entries) = opaque_or_loop_pure_by_sym.get(&sym)
        {
            for (pid, entry) in entries {
                if allowed_pkgs.is_none_or(|pkgs| pkgs.contains(pid)) {
                    body_hashes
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
    (contract_hashes, body_hashes)
}

/// Deterministic, canonical per-package accumulator for Layer-1 **Type / Layout / Const / Trait**
/// interface digests (records, enums, type aliases, bitfields, unions, consts, externs, interfaces,
/// trait impls, overridden distinct ctors, `@embed`s, and their global-root pure helpers) —
/// intentionally EXCLUDING non-trait free/inherent function signatures and private bodies so
/// unrelated functions in the same package isolate cleanly via Layer-2 `fn_contract_by_sym`!
#[derive(Default)]
pub(crate) struct PkgTypeLayoutAcc {
    entries: BTreeMap<u32, Vec<(String, String)>>,
    own_pure_roots: BTreeMap<u32, BTreeSet<String>>,
}

impl PkgTypeLayoutAcc {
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
        fn_contract_by_sym: &BTreeMap<String, Vec<(u32, ContractDepEntry)>>,
        body_dep_by_sym: &BTreeMap<String, Vec<(u32, PureDepEntry)>>,
        opaque_or_loop_pure_by_sym: &BTreeMap<String, Vec<(u32, PureDepEntry)>>,
        ptr_width_bits: u8,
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
            let _ = writeln!(
                w,
                "pkg_type_layout:{}:{}:pw={}",
                FN_VERIFY_CACHE_VERSION, pcanon, ptr_width_bits
            );
            for (k, eh) in hashed_entries {
                let _ = writeln!(w, "e:{}:{}", k, eh);
            }
            if let Some(roots) = self.own_pure_roots.get(&pid)
                && !roots.is_empty()
            {
                // Strictly scope Layer-1 own-package root resolution to `pid` itself!
                // Upstream packages (`other_pid != pid`) are ALREADY 100% pinned by canonical
                // `dep_pkg_pub` (`compute_pkg_public_interface_digest`), so scoping to `{pid}`
                // guarantees bit-exact cold vs `.tautmeta`-skipped parity with zero soundness loss!
                let mut own_only = BTreeSet::new();
                own_only.insert(pid);
                let (cdeps, bdeps) = collect_transitive_fn_deps_scoped(
                    roots,
                    fn_contract_by_sym,
                    body_dep_by_sym,
                    opaque_or_loop_pure_by_sym,
                    Some(&own_only),
                    false,
                );
                for (cid, ch) in cdeps {
                    let _ = writeln!(w, "pkg_root_contract:{}:{}", cid, ch);
                }
                for (cid, bh) in bdeps {
                    let _ = writeln!(w, "pkg_root_body:{}:{}", cid, bh);
                }
            }
            out.insert(pid, w.finish_hex());
        }
        out
    }
}

fn insert_sym_and_short_dot(sym: &str, out: &mut BTreeSet<String>) {
    if !sym.is_empty() {
        out.insert(sym.to_string());
        if let Some((_, short)) = sym.rsplit_once('.')
            && !short.is_empty()
        {
            out.insert(short.to_string());
        }
        if let Some((_, short)) = sym.rsplit_once("__")
            && !short.is_empty()
        {
            out.insert(short.to_string());
        }
    }
}

#[derive(Clone)]
struct LocalPureEntry {
    canonical_id: String,
    body_hash: String,
    refs: BTreeSet<String>,
}

#[derive(Clone)]
struct LocalTypeEntry {
    canonical_id: String,
    decl_hash: String,
    refs: BTreeSet<String>,
}

fn pub_iface_attrs(attrs: &[Attr]) -> Vec<&Attr> {
    attrs
        .iter()
        .filter(|a| a.name != "cfg" && a.name != "target")
        .collect()
}

fn format_fn_sig_for_pub_iface(
    f: &FnDecl,
    modifies: Option<&BTreeMap<String, crate::checker::ParamModifies>>,
) -> String {
    let semantic_attrs = pub_iface_attrs(&f.attrs);
    format!(
        "fn_sig:{} pub={} pub_pkg={} pure={} async={} ghost={} unsafe={} comptime={} tp={:?} tpb={:?} tpw={:?} params={:?} ret={:?} eff={:?} req={:?} ens={:?} dec={:?} attrs={:?} mods={:?}\n",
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
        semantic_attrs,
        modifies,
    )
}

/// Single-source canonical downstream-visible `public_interface_digest` shared by BOTH
/// `.tautmeta` (`pkg_meta_plan.rs`) AND per-function `fn_cache` (`db_fn_index.rs`) so
/// cold checks, `.tautmeta`-skipped checks, and `--no-meta-cache`/LSP checks ALWAYS produce
/// bit-for-bit identical `dep_pkg_pub` keys!
///
/// Strictly INVARIANT to private non-unfolded function bodies, comments, whitespace, spans, and
/// `NodeId`s, while strictly SENSITIVE to:
/// - All `pub` / `pub(pkg)` declarations, signatures, contracts (`requires`/`ensures`/`decreases`),
///   `modifies` frame summaries, layouts (`@ffi.repr`/`@mem.align`/`@mem.packed`), `@mem.thread_local`,
///   and `pub const` values;
/// - All trait `impl`s and `pub`/`pub(pkg)` inherent methods;
/// - Bodies of non-`@verify.opaque` `pub pure` fns/methods, `pub` generic fns/methods, `comptime`, and GPU items;
/// - Transitively referenced private pure helpers, private types, private consts, and exposed `@embed` assets.
pub(crate) fn compute_pkg_public_interface_digest(
    prog: &Program,
    pkg_items: &[&Item],
    fn_modifies: &BTreeMap<String, BTreeMap<String, crate::checker::ParamModifies>>,
    non_int_types: &BTreeSet<String>,
) -> String {
    let mut pure_by_sym: BTreeMap<String, Vec<LocalPureEntry>> = BTreeMap::new();
    let mut priv_type_by_sym: BTreeMap<String, LocalTypeEntry> = BTreeMap::new();
    let mut priv_const_by_sym: BTreeMap<String, Vec<LocalTypeEntry>> = BTreeMap::new();

    for &item in pkg_items {
        let fid = item_file_id(item);
        if prog.test_file_ids.contains(&fid) || matches!(item, Item::Fn(f) if f.is_test) {
            continue;
        }
        match item {
            Item::Fn(f)
                if (f.is_pure
                    || (!f.is_pub
                        && !f.is_pub_pkg
                        && !f.is_async
                        && !f.is_unsafe
                        && f.effects.is_empty()))
                    && fn_body_may_unfold_as_pure_callee(f, non_int_types) =>
            {
                let mut bw = Sha256FmtWriter::new();
                write_span_and_file_id_agnostic_debug(
                    &mut bw,
                    &format!("pure_body:{}:{:?}\n", f.name, f.body),
                );
                let mut refs = BTreeSet::new();
                collect_refs_fn_sig(f, &mut refs);
                collect_refs_block(&f.body, &mut refs);
                let entry = LocalPureEntry {
                    canonical_id: format!("fn:{}", f.name),
                    body_hash: bw.finish_hex(),
                    refs,
                };
                let mut keys = BTreeSet::new();
                insert_sym_and_short_dot(&f.name, &mut keys);
                for k in keys {
                    pure_by_sym.entry(k).or_default().push(entry.clone());
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if m.is_pure && fn_body_may_unfold_as_pure_callee(m, non_int_types) {
                        let mut bw = Sha256FmtWriter::new();
                        write_span_and_file_id_agnostic_debug(
                            &mut bw,
                            &format!("impl_pure_body:{}:{:?}\n", m.name, m.body),
                        );
                        let mut refs = BTreeSet::new();
                        collect_refs_fn_sig(m, &mut refs);
                        collect_refs_block(&m.body, &mut refs);
                        let entry = LocalPureEntry {
                            canonical_id: format!(
                                "impl_m:{}:{}",
                                imp.target_ty.display_name(),
                                m.name
                            ),
                            body_hash: bw.finish_hex(),
                            refs,
                        };
                        let mut keys = BTreeSet::new();
                        insert_sym_and_short_dot(&m.name, &mut keys);
                        for k in keys {
                            pure_by_sym.entry(k).or_default().push(entry.clone());
                        }
                    }
                }
            }
            Item::Record(r) if !r.is_pub && !r.is_pub_pkg => {
                let mut tw = Sha256FmtWriter::new();
                write_span_and_file_id_agnostic_debug(&mut tw, &format!("priv_rec:{:?}\n", r));
                let mut refs = BTreeSet::new();
                for fld in &r.fields {
                    collect_refs_type(&fld.ty, &mut refs);
                    if let Some(p) = &fld.predicate {
                        collect_refs_expr(p, &mut refs);
                    }
                    if let Some(d) = &fld.default {
                        collect_refs_expr(d, &mut refs);
                    }
                }
                for wc in &r.where_clauses {
                    collect_refs_expr(wc, &mut refs);
                }
                priv_type_by_sym.insert(
                    r.name.clone(),
                    LocalTypeEntry {
                        canonical_id: format!("priv_rec:{}", r.name),
                        decl_hash: tw.finish_hex(),
                        refs,
                    },
                );
            }
            Item::Enum(e) if !e.is_pub && !e.is_pub_pkg => {
                let mut tw = Sha256FmtWriter::new();
                write_span_and_file_id_agnostic_debug(&mut tw, &format!("priv_enum:{:?}\n", e));
                let mut refs = BTreeSet::new();
                for v in &e.variants {
                    for fld in &v.fields {
                        collect_refs_type(&fld.ty, &mut refs);
                    }
                }
                priv_type_by_sym.insert(
                    e.name.clone(),
                    LocalTypeEntry {
                        canonical_id: format!("priv_enum:{}", e.name),
                        decl_hash: tw.finish_hex(),
                        refs,
                    },
                );
            }
            Item::TypeAlias(t) if !t.is_pub && !t.is_pub_pkg => {
                let mut tw = Sha256FmtWriter::new();
                write_span_and_file_id_agnostic_debug(&mut tw, &format!("priv_ta:{:?}\n", t));
                let mut refs = BTreeSet::new();
                collect_refs_type(&t.base, &mut refs);
                if let Some(p) = &t.predicate {
                    collect_refs_expr(p, &mut refs);
                }
                priv_type_by_sym.insert(
                    t.name.clone(),
                    LocalTypeEntry {
                        canonical_id: format!("priv_ta:{}", t.name),
                        decl_hash: tw.finish_hex(),
                        refs,
                    },
                );
            }
            Item::Union(u) if !u.is_pub && !u.is_pub_pkg => {
                let mut tw = Sha256FmtWriter::new();
                write_span_and_file_id_agnostic_debug(&mut tw, &format!("priv_union:{:?}\n", u));
                let mut refs = BTreeSet::new();
                for fld in &u.fields {
                    collect_refs_type(&fld.ty, &mut refs);
                }
                priv_type_by_sym.insert(
                    u.name.clone(),
                    LocalTypeEntry {
                        canonical_id: format!("priv_union:{}", u.name),
                        decl_hash: tw.finish_hex(),
                        refs,
                    },
                );
            }
            Item::Bitfield(b) if !b.is_pub && !b.is_pub_pkg => {
                let mut tw = Sha256FmtWriter::new();
                write_span_and_file_id_agnostic_debug(&mut tw, &format!("priv_bf:{:?}\n", b));
                priv_type_by_sym.insert(
                    b.name.clone(),
                    LocalTypeEntry {
                        canonical_id: format!("priv_bf:{}", b.name),
                        decl_hash: tw.finish_hex(),
                        refs: BTreeSet::new(),
                    },
                );
            }
            Item::Const(c) if !c.is_pub && !c.is_pub_pkg => {
                let mut cw = Sha256FmtWriter::new();
                write_span_and_file_id_agnostic_debug(&mut cw, &format!("priv_const:{:?}\n", c));
                if let Some(meta) = prog.embedded_dir_consts.get(&c.name) {
                    let _ = writeln!(cw, "embed_dir:{}:{}:{}", c.name, meta.dir_id, meta.entry_count);
                }
                let mut refs = BTreeSet::new();
                collect_refs_type(&c.ty, &mut refs);
                collect_refs_expr(&c.value, &mut refs);
                let entry = LocalTypeEntry {
                    canonical_id: format!("priv_const:{}", c.name),
                    decl_hash: cw.finish_hex(),
                    refs,
                };
                let mut keys = BTreeSet::new();
                insert_sym_and_short_dot(&c.name, &mut keys);
                for k in keys {
                    priv_const_by_sym.entry(k).or_default().push(entry.clone());
                }
            }
            _ => {}
        }
    }

    let mut entries: Vec<(String, String)> = Vec::new();
    let mut pub_roots: BTreeSet<String> = BTreeSet::new();

    for &item in pkg_items {
        let fid = item_file_id(item);
        if prog.test_file_ids.contains(&fid) || matches!(item, Item::Fn(f) if f.is_test) {
            continue;
        }
        match item {
            Item::Fn(f) if f.is_pub || f.is_pub_pkg => {
                entries.push((
                    format!("fn:{}", f.name),
                    format_fn_sig_for_pub_iface(f, fn_modifies.get(&f.name)),
                ));
                collect_refs_fn_sig(f, &mut pub_roots);
                if fn_body_may_affect_downstream(f, non_int_types) {
                    entries.push((
                        format!("fn_body:{}", f.name),
                        format!("pub_body:{}:{:?}\n", f.name, f.body),
                    ));
                    collect_refs_block(&f.body, &mut pub_roots);
                }
            }
            Item::Record(r) if r.is_pub || r.is_pub_pkg => {
                entries.push((format!("record:{}", r.name), format!("record:{:?}\n", r)));
                for fld in &r.fields {
                    collect_refs_type(&fld.ty, &mut pub_roots);
                    if let Some(p) = &fld.predicate {
                        collect_refs_expr(p, &mut pub_roots);
                    }
                    if let Some(d) = &fld.default {
                        collect_refs_expr(d, &mut pub_roots);
                    }
                }
                for wc in &r.where_clauses {
                    collect_refs_expr(wc, &mut pub_roots);
                }
            }
            Item::Enum(e) if e.is_pub || e.is_pub_pkg => {
                entries.push((format!("enum:{}", e.name), format!("enum:{:?}\n", e)));
                for v in &e.variants {
                    for fld in &v.fields {
                        collect_refs_type(&fld.ty, &mut pub_roots);
                    }
                }
            }
            Item::TypeAlias(t) if t.is_pub || t.is_pub_pkg => {
                entries.push((format!("type:{}", t.name), format!("type:{:?}\n", t)));
                collect_refs_type(&t.base, &mut pub_roots);
                if let Some(p) = &t.predicate {
                    collect_refs_expr(p, &mut pub_roots);
                }
            }
            Item::Union(u) if u.is_pub || u.is_pub_pkg => {
                entries.push((format!("union:{}", u.name), format!("union:{:?}\n", u)));
                for fld in &u.fields {
                    collect_refs_type(&fld.ty, &mut pub_roots);
                }
            }
            Item::Bitfield(b) if b.is_pub || b.is_pub_pkg => {
                entries.push((format!("bitfield:{}", b.name), format!("bitfield:{:?}\n", b)));
            }
            Item::Const(c) if c.is_pub || c.is_pub_pkg => {
                entries.push((format!("const:{}", c.name), format!("const:{:?}\n", c)));
                if let Some(meta) = prog.embedded_dir_consts.get(&c.name) {
                    entries.push((
                        format!("const_embed_dir:{}", c.name),
                        format!("embed_dir:{}:{}:{}\n", c.name, meta.dir_id, meta.entry_count),
                    ));
                }
                collect_refs_type(&c.ty, &mut pub_roots);
                collect_refs_expr(&c.value, &mut pub_roots);
            }
            Item::ExternFn(ef) if ef.is_pub || ef.is_pub_pkg => {
                entries.push((format!("extern:{}", ef.name), format!("extern:{:?}\n", ef)));
            }
            Item::Interface(i) if i.is_pub || i.is_pub_pkg => {
                entries.push((format!("iface:{}", i.name), format!("iface:{:?}\n", i)));
                for m in &i.methods {
                    for p in &m.params {
                        collect_refs_type(&p.ty, &mut pub_roots);
                    }
                    if let Some(r) = &m.ret_ty {
                        collect_refs_type(r, &mut pub_roots);
                    }
                    for req in &m.requires {
                        collect_refs_expr(req, &mut pub_roots);
                    }
                    for ens in &m.ensures {
                        collect_refs_expr(ens, &mut pub_roots);
                    }
                }
            }
            Item::Macro(m) if m.is_pub || m.is_pub_pkg => {
                entries.push((format!("macro:{}", m.name), format!("macro:{:?}\n", m)));
            }
            Item::AttrDecl(a) if a.is_pub || a.is_pub_pkg => {
                entries.push((format!("attr:{}", a.name), format!("attr:{:?}\n", a)));
            }
            Item::ComptimeBlock(cb) => {
                entries.push(("comptime_blk".to_string(), format!("cb:{:?}\n", cb)));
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
                        pub_iface_attrs(&imp.attrs),
                    );
                    entries.push((format!("impl:{}:{}", target_disp, iface_disp), hdr));
                    collect_refs_type(&imp.target_ty, &mut pub_roots);
                    if let Some(iface) = &imp.interface {
                        collect_refs_type(iface, &mut pub_roots);
                    }
                    for m in visible_methods {
                        let qname = format!("{}.{}", target_disp, m.name);
                        entries.push((
                            format!("impl_m:{}:{}:{}", target_disp, iface_disp, m.name),
                            format_fn_sig_for_pub_iface(m, fn_modifies.get(&qname)),
                        ));
                        collect_refs_fn_sig(m, &mut pub_roots);
                        if fn_body_may_affect_downstream(m, non_int_types)
                            || !imp.type_params.is_empty()
                        {
                            entries.push((
                                format!("impl_m_body:{}:{}:{}", target_disp, iface_disp, m.name),
                                format!("impl_pub_body:{}:{:?}\n", m.name, m.body),
                            ));
                            collect_refs_block(&m.body, &mut pub_roots);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut unfolded_pures: BTreeMap<String, String> = BTreeMap::new();
    let mut exposed_priv_types: BTreeMap<String, String> = BTreeMap::new();
    let mut exposed_priv_consts: BTreeMap<String, String> = BTreeMap::new();
    for r in pub_roots {
        if visited.insert(r.clone()) {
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
                    if visited.insert(r.clone()) {
                        queue.push_back(r.clone());
                    }
                }
            }
        }
        if let Some(te) = priv_type_by_sym.get(&sym) {
            exposed_priv_types
                .entry(te.canonical_id.clone())
                .or_insert_with(|| te.decl_hash.clone());
            for r in &te.refs {
                if visited.insert(r.clone()) {
                    queue.push_back(r.clone());
                }
            }
        }
        if let Some(clist) = priv_const_by_sym.get(&sym) {
            for ce in clist {
                exposed_priv_consts
                    .entry(ce.canonical_id.clone())
                    .or_insert_with(|| ce.decl_hash.clone());
                for r in &ce.refs {
                    if visited.insert(r.clone()) {
                        queue.push_back(r.clone());
                    }
                }
            }
        }
    }

    if !prog.embedded_assets.is_empty() || !prog.embedded_dir_consts.is_empty() {
        let mut exposed_embed_fids: BTreeSet<u32> = BTreeSet::new();
        for &item in pkg_items {
            if let Item::Const(c) = item
                && c.attrs.iter().any(|a| a.name == "embed")
                && (c.is_pub
                    || c.is_pub_pkg
                    || visited.contains(&c.name)
                    || c.name
                        .rsplit("__")
                        .next()
                        .is_some_and(|short| visited.contains(short)))
            {
                exposed_embed_fids.insert(c.span.file_id);
                if let Some(meta) = prog.embedded_dir_consts.get(&c.name) {
                    entries.push((
                        format!("exposed_embed_dir:{}", c.name),
                        format!("embed_dir:{}:{}:{}\n", c.name, meta.dir_id, meta.entry_count),
                    ));
                }
            }
        }
        if !exposed_embed_fids.is_empty() {
            for (fid, rel, sha) in &prog.embedded_assets {
                if exposed_embed_fids.contains(fid) {
                    entries.push((
                        format!("embed_asset:{}", rel),
                        format!("embed:{}:{}\n", rel, sha),
                    ));
                }
            }
        }
    }

    entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut w = Sha256FmtWriter::new();
    let _ = writeln!(
        w,
        "taut_pkg_pub_iface:v{}:{}:{}:pw={}",
        PKG_META_FORMAT_VERSION,
        VERIFY_CACHE_VERSION,
        FN_VERIFY_CACHE_VERSION,
        prog.target_cfg.pointer_width
    );
    for (k, v) in entries {
        let _ = writeln!(w, "k:{}", k);
        write_span_and_file_id_agnostic_debug(&mut w, &v);
    }
    for (cid, bh) in unfolded_pures {
        let _ = writeln!(w, "unfolded_pure:{}:{}", cid, bh);
    }
    for (cid, dh) in exposed_priv_types {
        let _ = writeln!(w, "exposed_priv_ty:{}:{}", cid, dh);
    }
    for (cid, dh) in exposed_priv_consts {
        let _ = writeln!(w, "exposed_priv_const:{}:{}", cid, dh);
    }
    w.finish_hex()
}
