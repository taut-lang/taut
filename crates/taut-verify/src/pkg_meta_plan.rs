//! Topological Per-Package Separate Verification Planner & `.tautmeta` Short-Circuit Engine (`Wave 8C`).
//!
//! Walks the program's package dependency DAG in deterministic topological order (upstream before
//! downstream) and validates each package's SHA-256-sealed `.tautmeta` cache entry fail-closed:
//!
//! - **Hit condition (ALL must hold)**:
//!   1. `read_pkg_meta_verified` succeeds (valid magic, format v2, exact length, SHA-256 match).
//!   2. `compiler_version` matches current compiler.
//!   3. `source_digest` matches exact current package file contents + config + test flags + `@verify.lean` proofs.
//!   4. `public_interface_digest` matches current package public interface.
//!   5. `upstream_iface_digests` matches EVERY transitively imported upstream package's current `public_interface_digest`.
//!   6. `proof_summary.strict_overflow` matches requested overflow verification mode.
//!   7. Every file path in `proof_summary.file_table` maps to a live `file_id` in `Program`.
//!
//! - **Private-body edit isolation**: editing a private function body in upstream package `A`
//!   changes `source_digest(A)` (so `A` ALWAYS re-verifies fail-closed!) while leaving
//!   `public_interface_digest(A)` unchanged (so downstream packages `B`, `C` HIT `.tautmeta` and
//!   completely skip resolve, MIR CFG audit, Phase-1, and Phase-2!).
//! - **Public-API invalidation**: editing any `pub` signature, `pub` contract, `pub pure` body,
//!   transitively unfolded private pure helper, `pub` generic body, `pub` `inout` `modifies` set,
//!   `pub` type/const/invariant, private type embedded in a `pub` type, or trait `impl` changes
//!   `public_interface_digest(A)`, invalidating EVERY downstream dependent fail-closed.

use crate::checker::{CheckReport, ProofRecord, SemanticIndex, VerificationSummary};
use crate::db::{
    FN_VERIFY_CACHE_VERSION, Sha256FmtWriter, VERIFY_CACHE_VERSION, canonical_std_rel_path,
    collect_refs_block, collect_refs_expr, collect_refs_fn_sig, collect_refs_type,
    hash_verify_lean_inputs_for_fn, item_file_id, record_fn_cache_hits,
    write_node_and_file_id_agnostic_debug, write_span_and_file_id_agnostic_debug,
};
use crate::mir::{MirFnSummary, VerifiedMir};
use crate::pkg_digest::{
    collect_non_int_type_names, fn_body_may_affect_downstream, fn_body_may_unfold_as_pure_callee,
};
use crate::pkg_meta::{
    PKG_META_FORMAT_VERSION, PackageMetaSummary, PkgProofSummary, build_pkg_meta_for_scope,
    canonical_meta_file_key, load_pkg_meta_by_key, pkg_meta_cache_dir, sanitize_pkg_cache_name,
    store_pkg_meta_by_key,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use taut_syntax::ast::*;

/// Per-run summary of `.tautmeta` package-level separate verification short-circuiting.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PkgMetaCheckStats {
    pub enabled: bool,
    pub user_pkg_hits: usize,
    pub user_pkg_total: usize,
    pub std_pkg_hits: usize,
    pub std_pkg_total: usize,
    pub all_packages_hit: bool,
    pub tampered_count: usize,
    pub skipped_items: usize,
}

impl PkgMetaCheckStats {
    pub fn is_disabled(&self) -> bool {
        !self.enabled
    }
}

/// Returns `true` when `.tautmeta` package-level caching is disabled by environment variables.
pub fn meta_cache_disabled() -> bool {
    if std::env::var_os("TAUT_NO_CACHE").is_some()
        || std::env::var_os("TAUT_NO_DISK_CACHE").is_some()
    {
        return true;
    }
    if let Some(v) = std::env::var_os("TAUT_NO_META_CACHE") {
        let s = v.to_string_lossy();
        if !s.is_empty() && s != "0" {
            return true;
        }
    }
    false
}

/// Per-package verification accumulator populated during a run for missed packages so their
/// fresh `.tautmeta` files carry exact proof attribution, counts, and Phase-1 inferred summaries.
#[derive(Default)]
pub(crate) struct PkgProofAcc {
    pub proofs: Vec<ProofRecord>,
    pub bounds_checks_elided: usize,
    pub overflow_free_ops: usize,
    pub nonzero_divs_proved: usize,
    pub infallible_casts: usize,
    pub farkas_kernel_audited: usize,
    pub pub_inferred_ensures: BTreeMap<String, Vec<Expr>>,
    pub pub_fn_summaries: BTreeMap<String, MirFnSummary>,
}

pub(crate) struct PkgUnit {
    pub name: String,
    pub pkg_key: String,
    pub source_digest: String,
    pub public_interface_digest: String,
    pub upstream_iface_digests: BTreeMap<String, String>,
    pub has_global_checks: bool,
}

pub(crate) struct PkgMetaPlan {
    pub cache_dir: PathBuf,
    pub strict_overflow: bool,
    pub topo_order: Vec<u32>,
    pub units: BTreeMap<u32, PkgUnit>,
    pub cached_hits: BTreeMap<u32, (PackageMetaSummary, Vec<ProofRecord>)>,
    pub skipped_pkg_ids: BTreeSet<u32>,
    pub stats: PkgMetaCheckStats,
}

fn read_manifest_pkg_name(dir: &Path) -> Option<String> {
    let manifest_path = dir.join("taut.toml");
    let text = std::fs::read_to_string(&manifest_path).ok()?;
    let mut in_pkg = false;
    for raw_line in text.lines() {
        let line = raw_line.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') {
            in_pkg = line == "[package]";
            continue;
        }
        if in_pkg
            && let Some((k, v)) = line.split_once('=')
            && k.trim() == "name"
        {
            let trimmed = v.trim().trim_matches('"').trim_matches('\'').trim();
            if !trimmed.is_empty() {
                return Some(trimmed.to_string());
            }
        }
    }
    None
}

pub(crate) fn derive_pkg_name_and_identity(files: &[String], is_std: bool) -> (String, String) {
    let Some(first) = files.first() else {
        return ("<inline>".to_string(), "<inline>".to_string());
    };
    if is_std {
        let mut std_rels: Vec<String> = files
            .iter()
            .filter_map(|f| canonical_std_rel_path(f))
            .collect();
        std_rels.sort();
        std_rels.dedup();
        let name = std_rels
            .first()
            .and_then(|rel| Path::new(rel).parent())
            .map(|p| p.to_string_lossy().replace('\\', "/").trim_matches('/').replace('/', "."))
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "std".to_string());
        let identity = format!("std:{}", std_rels.join("+"));
        return (name, identity);
    }
    let p = Path::new(first);
    let dir_path = p
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let canon_dir = std::fs::canonicalize(dir_path)
        .unwrap_or_else(|_| dir_path.to_path_buf())
        .to_string_lossy()
        .replace('\\', "/");

    if let Some(mname) = read_manifest_pkg_name(dir_path) {
        return (mname, format!("dir:{}", canon_dir));
    }
    if files.len() == 1 && !dir_path.join("taut.toml").is_file() {
        let stem = p
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("pkg")
            .to_string();
        let dir_base = dir_path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        let canon_file = canonical_meta_file_key(first);
        if !dir_base.is_empty() && dir_base != "." && !stem.is_empty() && stem != dir_base {
            if !dir_base.starts_with("taut_") && !dir_base.starts_with("tmp") {
                return (dir_base.to_string(), format!("dir:{}", canon_dir));
            }
            return (stem, format!("file:{}", canon_file));
        }
        return (
            if stem.is_empty() { "pkg".into() } else { stem },
            format!("file:{}", canon_file),
        );
    }
    let dir_name = dir_path
        .file_name()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .unwrap_or_else(|| "pkg".to_string());
    (dir_name, format!("dir:{}", canon_dir))
}

fn attr_is_global_check(name: &str) -> bool {
    name.starts_with("verify.model_check")
        || name == "model_check"
        || name.starts_with("lock.")
        || name.starts_with("sync.")
        || name == "gpu.graph"
        || name == "gpu.kernel"
        || name.starts_with("evolve.")
}

fn item_has_global_check(item: &Item) -> bool {
    match item {
        Item::Fn(f) => f.attrs.iter().any(|a| attr_is_global_check(&a.name)),
        Item::Record(r) => r.attrs.iter().any(|a| attr_is_global_check(&a.name)),
        Item::Enum(e) => e.attrs.iter().any(|a| attr_is_global_check(&a.name)),
        Item::Impl(imp) => {
            imp.attrs.iter().any(|a| attr_is_global_check(&a.name))
                || imp
                    .methods
                    .iter()
                    .any(|m| m.attrs.iter().any(|a| attr_is_global_check(&a.name)))
        }
        _ => false,
    }
}

fn insert_sym_and_short(sym: &str, out: &mut BTreeSet<String>) {
    if !sym.is_empty() {
        out.insert(sym.to_string());
        if let Some((_, short)) = sym.rsplit_once('.') {
            if !short.is_empty() {
                out.insert(short.to_string());
            }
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

/// Computes the sound, downstream-visible `public_interface_digest` for a single package `pkg_id`.
///
/// Strictly INVARIANT to private non-unfolded function bodies, comments, whitespace, spans, and
/// `NodeId`s, while strictly SENSITIVE to:
/// - All `pub` / `pub(pkg)` declarations, signatures, contracts (`requires`/`ensures`/`decreases`),
///   `modifies` frame summaries, layouts (`@ffi.repr`/`@mem.align`/`@mem.packed`), `@mem.thread_local`,
///   and `pub const` values;
/// - All trait `impl`s and `pub`/`pub(pkg)` inherent methods;
/// - Bodies of non-`@verify.opaque` `pub pure` fns/methods and `pub` generic fns/methods;
/// - Transitively referenced private pure helpers (unfolded by L0/Z3 from public pure bodies/contracts);
/// - Transitively referenced private types (`record`/`enum`/`type`/`union`/`bitfield`) embedded in public signatures/types.
fn compute_pkg_public_interface_digest(
    prog: &Program,
    pkg_items: &[&Item],
    fn_modifies: &BTreeMap<String, BTreeMap<String, crate::checker::ParamModifies>>,
    non_int_types: &BTreeSet<String>,
) -> String {
    let mut pure_by_sym: BTreeMap<String, Vec<LocalPureEntry>> = BTreeMap::new();
    let mut priv_type_by_sym: BTreeMap<String, LocalTypeEntry> = BTreeMap::new();

    for &item in pkg_items {
        let fid = item_file_id(item);
        if prog.test_file_ids.contains(&fid) {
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
                insert_sym_and_short(&f.name, &mut keys);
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
                        insert_sym_and_short(&m.name, &mut keys);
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
            _ => {}
        }
    }

    let mut entries: Vec<(String, String)> = Vec::new();
    let mut pub_roots: BTreeSet<String> = BTreeSet::new();

    for &item in pkg_items {
        let fid = item_file_id(item);
        if prog.test_file_ids.contains(&fid) {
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

    // Transitively close over private pure helpers AND private types referenced from public surface.
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut unfolded_pures: BTreeMap<String, String> = BTreeMap::new();
    let mut exposed_priv_types: BTreeMap<String, String> = BTreeMap::new();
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
    }

    entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut w = Sha256FmtWriter::new();
    let _ = writeln!(
        w,
        "taut_pkg_pub_iface:v{}:{}:{}",
        PKG_META_FORMAT_VERSION, VERIFY_CACHE_VERSION, FN_VERIFY_CACHE_VERSION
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
    w.finish_hex()
}

/// Computes the exact content + config + visibility + target + Lean4-proof digest for a package's own files.
fn compute_pkg_source_digest(
    prog: &Program,
    fids: &[u32],
    pkg_items: &[&Item],
    pkg_identities: &BTreeMap<u32, String>,
    fid_keys: &[String],
    is_target_sensitive: bool,
) -> String {
    let mut w = Sha256FmtWriter::new();
    let _ = writeln!(
        w,
        "pkg_src:v{}:{}:{}:{}",
        PKG_META_FORMAT_VERSION,
        VERIFY_CACHE_VERSION,
        FN_VERIFY_CACHE_VERSION,
        env!("CARGO_PKG_VERSION")
    );
    let _ = writeln!(w, "cfg:{:?}", prog.build_config);
    if is_target_sensitive {
        let _ = writeln!(w, "target_cfg:{}", prog.target_cfg.fingerprint());
    }
    // Only hash verification-affecting comptime artifacts (`sync.manifest` / `verify.protocol_cases`).
    // Whole-program informational artifacts (`ffi.metadata`, `mem.contracts`, `evolve.schema_inventory`)
    // are validated during `expand_comptime_and_macros` (`prog.comptime_diagnostics`) before `.tautmeta`
    // probing and must NOT invalidate unrelated packages across entrypoints or `--target` checks!
    for (k, v) in &prog.comptime_artifacts {
        if matches!(k.as_str(), "sync.manifest" | "verify.protocol_cases") {
            let _ = writeln!(w, "cart_k:{}", k);
            write_span_and_file_id_agnostic_debug(&mut w, v);
            w.update_bytes(b"\n");
        }
    }

    let mut all_files_read_from_disk = !fids.is_empty();
    let mut file_rows: Vec<(&str, u32)> = fids
        .iter()
        .map(|&fid| {
            let key = fid_keys
                .get(fid as usize)
                .map(|s| s.as_str())
                .unwrap_or("<inline>");
            (key, fid)
        })
        .collect();
    file_rows.sort_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.cmp(&b.1)));

    for (fkey, fid) in &file_rows {
        let is_test = prog.test_file_ids.contains(fid);
        let _ = writeln!(w, "file:{}:test={}", fkey, is_test);
        #[cfg(not(target_arch = "wasm32"))]
        {
            if let Some(raw_path) = prog.source_files.get(*fid as usize)
                && !raw_path.starts_with('<')
                && let Ok(bytes) = std::fs::read(raw_path)
            {
                w.update_bytes(b"bytes:");
                w.update_bytes(&bytes);
                w.update_bytes(b"\n");
            } else {
                all_files_read_from_disk = false;
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            all_files_read_from_disk = false;
        }
        if let Some(vis) = prog.file_visibility.get(*fid as usize) {
            let map_pid = |pid: &u32| {
                pkg_identities
                    .get(pid)
                    .map(|s| s.as_str())
                    .unwrap_or("<unknown>")
            };
            let globs: BTreeSet<&str> = vis.glob_pkgs.iter().map(map_pid).collect();
            let _ = writeln!(w, "vis_glob:{:?}", globs);
            for (sym, pids) in &vis.direct_items {
                let ds: BTreeSet<&str> = pids.iter().map(map_pid).collect();
                let _ = writeln!(w, "vis_dir:{}:{:?}", sym, ds);
            }
            for (ns, (pids, ipath)) in &vis.imported_namespaces {
                let ds: BTreeSet<&str> = pids.iter().map(map_pid).collect();
                let _ = writeln!(w, "vis_ns:{}:{}:{:?}", ns, ipath, ds);
            }
        }
    }

    // For in-memory `parse()` programs (no backing file on disk), hash every AST item in this pkg.
    if !all_files_read_from_disk {
        for &item in pkg_items {
            let dbg = format!("{:?}", item);
            write_node_and_file_id_agnostic_debug(&mut w, &dbg);
            w.update_bytes(b"\n");
        }
    }

    // Always hash external `@verify.lean` proof file bytes so editing `.lean` invalidates immediately!
    for &item in pkg_items {
        match item {
            Item::Fn(f) => hash_verify_lean_inputs_for_fn(f, prog, &mut w),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    hash_verify_lean_inputs_for_fn(m, prog, &mut w);
                }
            }
            _ => {}
        }
    }
    w.finish_hex()
}

fn topo_order_all_packages(
    pkg_names: &BTreeMap<u32, String>,
    direct_deps: &BTreeMap<u32, BTreeSet<u32>>,
) -> Vec<u32> {
    let mut ids: Vec<u32> = pkg_names.keys().copied().collect();
    ids.sort_by(|a, b| {
        let na = pkg_names.get(a).map(|s| s.as_str()).unwrap_or("");
        let nb = pkg_names.get(b).map(|s| s.as_str()).unwrap_or("");
        na.cmp(nb).then_with(|| a.cmp(b))
    });
    let mut visited: BTreeSet<u32> = BTreeSet::new();
    let mut active: BTreeSet<u32> = BTreeSet::new();
    let mut order: Vec<u32> = Vec::with_capacity(ids.len());

    fn dfs(
        u: u32,
        pkg_names: &BTreeMap<u32, String>,
        edges: &BTreeMap<u32, BTreeSet<u32>>,
        visited: &mut BTreeSet<u32>,
        active: &mut BTreeSet<u32>,
        order: &mut Vec<u32>,
    ) {
        if !visited.insert(u) {
            return;
        }
        active.insert(u);
        if let Some(deps) = edges.get(&u) {
            let mut sorted: Vec<u32> = deps
                .iter()
                .copied()
                .filter(|&v| v != u && pkg_names.contains_key(&v))
                .collect();
            sorted.sort_by(|a, b| {
                let na = pkg_names.get(a).map(|s| s.as_str()).unwrap_or("");
                let nb = pkg_names.get(b).map(|s| s.as_str()).unwrap_or("");
                na.cmp(nb).then_with(|| a.cmp(b))
            });
            for v in sorted {
                if !active.contains(&v) {
                    dfs(v, pkg_names, edges, visited, active, order);
                }
            }
        }
        active.remove(&u);
        order.push(u);
    }

    for id in ids {
        dfs(id, pkg_names, direct_deps, &mut visited, &mut active, &mut order);
    }
    order
}

/// Builds the per-package `.tautmeta` separate-verification plan in topological order.
/// Probes `.taut-cache/pkg_meta_v2/<pkg_key>.tautmeta` fail-closed for every package.
pub(crate) fn build_pkg_meta_plan(prog: &Program, strict_overflow: bool) -> PkgMetaPlan {
    let cache_dir = pkg_meta_cache_dir();
    let has_real_files = prog
        .source_files
        .iter()
        .enumerate()
        .any(|(fid, s)| fid > 0 || !s.starts_with('<'));

    let mut pkg_fids: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    let mut pkg_file_paths: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    for (fid, path) in prog.source_files.iter().enumerate() {
        if has_real_files && fid == 0 && path.starts_with('<') {
            continue;
        }
        let pid = prog.file_packages.get(fid).copied().unwrap_or(0);
        pkg_fids.entry(pid).or_default().push(fid as u32);
        pkg_file_paths.entry(pid).or_default().push(path.clone());
    }
    if pkg_fids.is_empty() {
        pkg_fids.insert(0, vec![0]);
        pkg_file_paths.insert(0, vec!["<inline>".to_string()]);
    }

    // If macro/derive expansion emitted items with synthetic `file_id == 0` (`pid == 0` not
    // owned by any real disk file), give them a dedicated `<synthetic>` bucket depending on
    // all real packages so their proofs are preserved bit-for-bit on all-hit warm runs!
    let mut synthetic_pids: BTreeSet<u32> = BTreeSet::new();
    for item in &prog.items {
        let fid = item_file_id(item) as usize;
        let pid = prog.file_packages.get(fid).copied().unwrap_or(0);
        if !pkg_fids.contains_key(&pid) {
            synthetic_pids.insert(pid);
        }
    }
    let real_pids: Vec<u32> = pkg_fids.keys().copied().collect();
    for spid in &synthetic_pids {
        pkg_fids.insert(*spid, vec![0]);
        pkg_file_paths.insert(*spid, vec!["<synthetic>".to_string()]);
    }

    let mut pkg_is_std: BTreeMap<u32, bool> = BTreeMap::new();
    let mut raw_names: BTreeMap<u32, String> = BTreeMap::new();
    let mut pkg_identities: BTreeMap<u32, String> = BTreeMap::new();
    let mut name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (&pid, files) in &pkg_file_paths {
        if synthetic_pids.contains(&pid) {
            // Treat synthetic derive bucket as internal (doesn't inflate user package count)
            // and scope its cache identity to the program's root real files.
            pkg_is_std.insert(pid, true);
            let nm = format!("__synthetic_{}", pid);
            let mut root_keys: Vec<String> = real_pids
                .iter()
                .filter_map(|rp| pkg_file_paths.get(rp))
                .flatten()
                .filter(|p| canonical_std_rel_path(p).is_none())
                .map(|p| canonical_meta_file_key(p))
                .collect();
            root_keys.sort();
            root_keys.dedup();
            let ident = format!("synthetic:{}:{}", pid, root_keys.join("|"));
            *name_counts.entry(nm.clone()).or_insert(0) += 1;
            raw_names.insert(pid, nm);
            pkg_identities.insert(pid, ident);
            continue;
        }
        let is_std = !files.is_empty() && files.iter().all(|f| canonical_std_rel_path(f).is_some());
        pkg_is_std.insert(pid, is_std);
        let (nm, ident) = derive_pkg_name_and_identity(files, is_std);
        *name_counts.entry(nm.clone()).or_insert(0) += 1;
        raw_names.insert(pid, nm);
        pkg_identities.insert(pid, ident);
    }
    // Canonical entrypoint-invariant package names (NEVER embed ephemeral load-order `pid`!).
    // `pkg_identities` uniquely identifies every package across any subset of entrypoints;
    // `pkg_names` uses deterministic canonical `raw_names` so hitting `.tautmeta` from another
    // entrypoint with fewer/more colliding sibling names never mismatches `meta.package_name`.
    let pkg_names: BTreeMap<u32, String> = raw_names;
    let _ = name_counts;

    let mut direct_deps: BTreeMap<u32, BTreeSet<u32>> =
        pkg_fids.keys().map(|&pid| (pid, BTreeSet::new())).collect();
    for (fid, vis) in prog.file_visibility.iter().enumerate() {
        if has_real_files
            && fid == 0
            && prog.source_files.first().is_some_and(|s| s.starts_with('<'))
        {
            continue;
        }
        let own = prog.file_packages.get(fid).copied().unwrap_or(vis.own_pkg_id);
        let entry = direct_deps.entry(own).or_default();
        for &dpid in vis
            .glob_pkgs
            .iter()
            .chain(vis.direct_items.values().flatten())
            .chain(vis.qualified_spans.values().flatten())
            .chain(vis.imported_namespaces.values().flat_map(|(ps, _)| ps.iter()))
        {
            if dpid != own && pkg_names.contains_key(&dpid) {
                entry.insert(dpid);
            }
        }
    }

    for &spid in &synthetic_pids {
        let entry = direct_deps.entry(spid).or_default();
        for &rpid in &real_pids {
            if rpid != spid {
                entry.insert(rpid);
            }
        }
    }

    let topo_order = topo_order_all_packages(&pkg_names, &direct_deps);

    // Pre-group items by package in one linear O(N) pass.
    let mut items_by_pkg: BTreeMap<u32, Vec<&Item>> =
        pkg_fids.keys().map(|&pid| (pid, Vec::new())).collect();
    for item in &prog.items {
        let fid = item_file_id(item) as usize;
        let pid = prog.file_packages.get(fid).copied().unwrap_or(0);
        if let Some(bucket) = items_by_pkg.get_mut(&pid) {
            bucket.push(item);
        }
    }

    // Precompute canonical file keys once for the whole program (avoids O(P*F) canonicalize calls).
    let fid_keys: Vec<String> = prog
        .source_files
        .iter()
        .map(|p| canonical_meta_file_key(p))
        .collect();
    let mut live_fid_by_key: BTreeMap<String, u32> = BTreeMap::new();
    for (fid, key) in fid_keys.iter().enumerate() {
        live_fid_by_key.insert(key.clone(), fid as u32);
    }

    let mut pkg_is_target_sensitive: BTreeMap<u32, bool> = BTreeMap::new();
    let mut pkg_keys: BTreeMap<u32, String> = BTreeMap::new();
    let target_fp = prog.target_cfg.fingerprint();
    for &pid in &topo_order {
        let fids = pkg_fids.get(&pid).map(|v| v.as_slice()).unwrap_or(&[]);
        let is_target_sensitive = fids
            .iter()
            .any(|fid| prog.target_filtered_files.contains(fid));
        let has_tests = fids.iter().any(|fid| prog.test_file_ids.contains(fid));
        pkg_is_target_sensitive.insert(pid, is_target_sensitive);
        let name = pkg_names
            .get(&pid)
            .map(|s| s.as_str())
            .unwrap_or("pkg");
        let ident = pkg_identities.get(&pid).map(|s| s.as_str()).unwrap_or(name);
        let mut kw = Sha256FmtWriter::new();
        let _ = write!(kw, "pkg_key:v{}:{}", PKG_META_FORMAT_VERSION, ident);
        if is_target_sensitive {
            let _ = write!(kw, ":tgt={}", target_fp);
        }
        if has_tests {
            let _ = write!(kw, ":tests=1");
        }
        let ident_hex = kw.finish_hex();
        pkg_keys.insert(
            pid,
            format!(
                "{}__{}_sov{}",
                sanitize_pkg_cache_name(name),
                &ident_hex[..16],
                if strict_overflow { 1 } else { 0 }
            ),
        );
    }

    let allow_hits = prog.comptime_diagnostics.is_empty();

    // Parallel Step A: compute each package's `source_digest` (raw file bytes) and load + SHA-256
    // verify its `.tautmeta` file in parallel. Does NOT run `compute_program_fn_modifies` or
    // `compute_pkg_public_interface_digest` on packages whose `source_digest` & upstream digests match!
    struct ProbeRow {
        pid: u32,
        src_d: String,
        has_glob: bool,
        icnt: usize,
        loaded: Result<Option<PackageMetaSummary>, String>,
    }

    let probe_one = |pid: u32| -> ProbeRow {
        let fids = pkg_fids.get(&pid).map(|v| v.as_slice()).unwrap_or(&[]);
        let items = items_by_pkg.get(&pid).map(|v| v.as_slice()).unwrap_or(&[]);
        let is_target_sensitive = pkg_is_target_sensitive.get(&pid).copied().unwrap_or(false);
        let src_d = compute_pkg_source_digest(
            prog,
            fids,
            items,
            &pkg_identities,
            &fid_keys,
            is_target_sensitive,
        );
        let has_glob = items.iter().any(|it| item_has_global_check(it));
        let icnt = items
            .iter()
            .filter(|it| matches!(it, Item::Fn(_) | Item::Impl(_)))
            .count();
        let loaded = if allow_hits {
            let pkey = pkg_keys.get(&pid).map(|s| s.as_str()).unwrap_or("");
            load_pkg_meta_by_key(&cache_dir, pkey)
        } else {
            Ok(None)
        };
        ProbeRow {
            pid,
            src_d,
            has_glob,
            icnt,
            loaded,
        }
    };

    let probed_rows: Vec<ProbeRow> = {
        #[cfg(not(target_arch = "wasm32"))]
        let use_par = topo_order.len() >= 4;
        #[cfg(target_arch = "wasm32")]
        let use_par = false;
        if use_par {
            #[cfg(not(target_arch = "wasm32"))]
            {
                let n_threads = std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(1)
                    .clamp(1, 8)
                    .min(topo_order.len());
                if n_threads > 1 {
                    let next_i = std::sync::atomic::AtomicUsize::new(0);
                    let slots: Vec<std::sync::Mutex<Option<ProbeRow>>> = (0..topo_order.len())
                        .map(|_| std::sync::Mutex::new(None))
                        .collect();
                    let topo_ref = &topo_order;
                    let slots_ref = &slots;
                    let probe_ref = &probe_one;
                    std::thread::scope(|s| {
                        for _ in 0..n_threads {
                            let ni = &next_i;
                            s.spawn(move || loop {
                                let idx = ni.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                if idx >= topo_ref.len() {
                                    break;
                                }
                                let res = probe_ref(topo_ref[idx]);
                                *slots_ref[idx].lock().unwrap() = Some(res);
                            });
                        }
                    });
                    slots
                        .into_iter()
                        .filter_map(|m| m.into_inner().unwrap())
                        .collect()
                } else {
                    topo_order.iter().copied().map(probe_one).collect()
                }
            }
            #[cfg(target_arch = "wasm32")]
            {
                topo_order.iter().copied().map(probe_one).collect()
            }
        } else {
            topo_order.iter().copied().map(probe_one).collect()
        }
    };

    let mut probed_by_pid: BTreeMap<u32, ProbeRow> = probed_rows
        .into_iter()
        .map(|r| (r.pid, r))
        .collect();

    // Inductive Step B (strict topological order: upstream before downstream):
    // If a package's SHA-256-verified `.tautmeta` matches its exact `source_digest` AND every
    // transitively imported upstream package's verified `public_interface_digest`, its own
    // `public_interface_digest` is mathematically guaranteed identical to `meta.public_interface_digest`!
    // Only missed packages lazily compute `fn_modifies` and `compute_pkg_public_interface_digest`.
    let mut fn_modifies_lazy: Option<
        BTreeMap<String, BTreeMap<String, crate::checker::ParamModifies>>,
    > = None;
    let mut non_int_types_lazy: Option<BTreeSet<String>> = None;
    let mut pub_digests: BTreeMap<u32, String> = BTreeMap::new();
    let mut transitive_deps: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    let mut units: BTreeMap<u32, PkgUnit> = BTreeMap::new();
    let mut cached_hits: BTreeMap<u32, (PackageMetaSummary, Vec<ProofRecord>)> = BTreeMap::new();
    let mut skipped_pkg_ids: BTreeSet<u32> = BTreeSet::new();
    let mut stats = PkgMetaCheckStats {
        enabled: true,
        ..PkgMetaCheckStats::default()
    };

    for &pid in &topo_order {
        let mut tdeps: BTreeSet<u32> = BTreeSet::new();
        if let Some(dset) = direct_deps.get(&pid) {
            for &dpid in dset {
                tdeps.insert(dpid);
                if let Some(up_t) = transitive_deps.get(&dpid) {
                    tdeps.extend(up_t.iter().copied());
                }
            }
        }
        tdeps.remove(&pid);

        let mut upstream_iface_digests: BTreeMap<String, String> = BTreeMap::new();
        for &dpid in &tdeps {
            if let (Some(dident), Some(ddig)) = (pkg_identities.get(&dpid), pub_digests.get(&dpid)) {
                upstream_iface_digests.insert(dident.clone(), ddig.clone());
            }
        }
        transitive_deps.insert(pid, tdeps);

        let name = pkg_names
            .get(&pid)
            .cloned()
            .unwrap_or_else(|| format!("pkg#{}", pid));
        let is_std = pkg_is_std.get(&pid).copied().unwrap_or(false);
        let pkg_key = pkg_keys.remove(&pid).unwrap_or_default();
        let row = probed_by_pid.remove(&pid).unwrap_or(ProbeRow {
            pid,
            src_d: String::new(),
            has_glob: false,
            icnt: 0,
            loaded: Ok(None),
        });
        let source_digest = row.src_d;
        let has_global_checks = row.has_glob;
        let item_count = row.icnt;

        if is_std {
            stats.std_pkg_total += 1;
        } else {
            stats.user_pkg_total += 1;
        }

        let mut hit_pub_digest: Option<String> = None;
        match row.loaded {
            Ok(Some(meta)) => {
                let valid = meta.compiler_version == env!("CARGO_PKG_VERSION")
                    && meta.package_name == name
                    && meta.source_digest == source_digest
                    && meta.upstream_iface_digests == upstream_iface_digests
                    && meta.proof_summary.strict_overflow == strict_overflow
                    && meta.has_global_checks == has_global_checks
                    && !meta.public_interface_digest.is_empty();
                if valid
                    && let Some(reanchored_proofs) =
                        meta.proof_summary.reanchor_proof_records_with_map(&live_fid_by_key)
                {
                    if is_std {
                        stats.std_pkg_hits += 1;
                    } else {
                        stats.user_pkg_hits += 1;
                    }
                    stats.skipped_items += item_count;
                    skipped_pkg_ids.insert(pid);
                    hit_pub_digest = Some(meta.public_interface_digest.clone());
                    cached_hits.insert(pid, (meta, reanchored_proofs));
                }
            }
            Ok(None) => {}
            Err(_) => {
                // Fail-closed: tampered or corrupted `.tautmeta` -> force full re-verification.
                stats.tampered_count += 1;
            }
        }

        let public_interface_digest = match hit_pub_digest {
            Some(d) => d,
            None => {
                let mods = fn_modifies_lazy
                    .get_or_insert_with(|| crate::checker::compute_program_fn_modifies(prog));
                let non_ints =
                    non_int_types_lazy.get_or_insert_with(|| collect_non_int_type_names(prog));
                let items = items_by_pkg.get(&pid).map(|v| v.as_slice()).unwrap_or(&[]);
                compute_pkg_public_interface_digest(prog, items, mods, non_ints)
            }
        };
        pub_digests.insert(pid, public_interface_digest.clone());

        units.insert(
            pid,
            PkgUnit {
                name,
                pkg_key,
                source_digest,
                public_interface_digest,
                upstream_iface_digests,
                has_global_checks,
            },
        );
    }

    stats.all_packages_hit = !units.is_empty() && skipped_pkg_ids.len() == units.len();

    PkgMetaPlan {
        cache_dir,
        strict_overflow,
        topo_order,
        units,
        cached_hits,
        skipped_pkg_ids,
        stats,
    }
}

impl PkgMetaPlan {
    /// Returns `true` when EVERY package in the program got a verified `.tautmeta` hit AND no
    /// package requires whole-program protocol/lock/sync/gpu/layer3 passes — allowing an instant
    /// summary-only `CheckReport` assembly with zero AST resolution or verifier setup!
    pub(crate) fn can_short_circuit_whole_program(&self, summary_only: bool) -> bool {
        summary_only
            && self.stats.all_packages_hit
            && !self.units.values().any(|u| u.has_global_checks)
    }

    /// Assembles a complete summary-only `CheckReport` directly from verified `.tautmeta` hits.
    /// Returns `None` (falling back to full verification) if distributed manifest validation fails.
    pub(crate) fn try_into_all_hit_report(mut self, prog: &Program) -> Option<CheckReport> {
        let manifest = if prog.comptime_artifacts.is_empty() {
            None
        } else {
            match crate::sync_solver::solve_distributed_manifest(prog) {
                Ok(m) => m,
                Err(_) => return None,
            }
        };
        let mut proofs: Vec<ProofRecord> = Vec::new();
        let mut fn_summaries: BTreeMap<String, MirFnSummary> = BTreeMap::new();
        let mut summary = VerificationSummary::default();

        for &pid in &self.topo_order {
            if let Some((meta, reanchored)) = self.cached_hits.remove(&pid) {
                let ps = &meta.proof_summary;
                summary.l0_fast_proofs += ps.l0_count;
                summary.l1_smt_proofs += ps.l1_count + ps.lean4_count;
                summary.bounds_checks_elided += ps.bounds_checks_elided;
                summary.overflow_free_ops += ps.overflow_free_ops;
                summary.nonzero_divs_proved += ps.nonzero_divs_proved;
                summary.infallible_casts += ps.infallible_casts;
                summary.contract_proofs += ps.contract_proofs;
                summary.farkas_kernel_audited += ps.farkas_kernel_audited;
                proofs.extend(reanchored);
                fn_summaries.extend(meta.pub_fn_summaries);
            }
        }
        summary.total_proofs = summary.l0_fast_proofs + summary.l1_smt_proofs;
        summary.zero_annotation_proofs = summary.bounds_checks_elided
            + summary.overflow_free_ops
            + summary.nonzero_divs_proved
            + summary.infallible_casts;

        record_fn_cache_hits(self.stats.skipped_items);

        let mut mir = VerifiedMir::default();
        mir.fn_summaries = fn_summaries;

        Some(CheckReport {
            ok: true,
            proofs,
            diagnostics: Vec::new(),
            manifest,
            proved_safe_indices: Default::default(),
            infallible_casts: Default::default(),
            refine_cast_types: BTreeMap::new(),
            mir,
            semantic: SemanticIndex::default(),
            summary,
            kernel_witnesses: Vec::new(),
            meta_stats: self.stats,
        })
    }

    /// Atomically persists fresh `.tautmeta` files for every missed package after a passing check.
    pub(crate) fn persist_missed_packages(
        &self,
        prog: &Program,
        per_pkg_acc: &BTreeMap<u32, PkgProofAcc>,
        report: &CheckReport,
    ) {
        if !report.ok {
            return;
        }
        for &pid in &self.topo_order {
            if self.skipped_pkg_ids.contains(&pid) {
                continue;
            }
            let Some(unit) = self.units.get(&pid) else {
                continue;
            };
            let empty_acc = PkgProofAcc::default();
            let acc = per_pkg_acc.get(&pid).unwrap_or(&empty_acc);
            let proof_summary = PkgProofSummary::from_proof_records(
                prog,
                &acc.proofs,
                self.strict_overflow,
                acc.bounds_checks_elided,
                acc.overflow_free_ops,
                acc.nonzero_divs_proved,
                acc.infallible_casts,
                acc.farkas_kernel_audited,
            );
            let meta = build_pkg_meta_for_scope(
                prog,
                Some(pid),
                &unit.name,
                unit.source_digest.clone(),
                unit.upstream_iface_digests.clone(),
                Some(unit.public_interface_digest.clone()),
                proof_summary,
                acc.pub_inferred_ensures.clone(),
                acc.pub_fn_summaries.clone(),
                unit.has_global_checks,
                Some(report),
            );
            let _ = store_pkg_meta_by_key(&self.cache_dir, &unit.pkg_key, &meta);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checker::check_program_cli_with_meta;

    struct CacheEnvGuard {
        prev_cache_dir: Option<std::ffi::OsString>,
        prev_no_cache: Option<std::ffi::OsString>,
        prev_no_disk: Option<std::ffi::OsString>,
        prev_no_meta: Option<std::ffi::OsString>,
    }

    impl CacheEnvGuard {
        fn enable_isolated(cache_dir: &Path) -> Self {
            let g = Self {
                prev_cache_dir: std::env::var_os("TAUT_CACHE_DIR"),
                prev_no_cache: std::env::var_os("TAUT_NO_CACHE"),
                prev_no_disk: std::env::var_os("TAUT_NO_DISK_CACHE"),
                prev_no_meta: std::env::var_os("TAUT_NO_META_CACHE"),
            };
            unsafe {
                std::env::set_var("TAUT_CACHE_DIR", cache_dir);
                std::env::remove_var("TAUT_NO_CACHE");
                std::env::remove_var("TAUT_NO_DISK_CACHE");
                std::env::remove_var("TAUT_NO_META_CACHE");
            }
            g
        }
    }

    impl Drop for CacheEnvGuard {
        fn drop(&mut self) {
            unsafe {
                match &self.prev_cache_dir {
                    Some(v) => std::env::set_var("TAUT_CACHE_DIR", v),
                    None => std::env::remove_var("TAUT_CACHE_DIR"),
                }
                match &self.prev_no_cache {
                    Some(v) => std::env::set_var("TAUT_NO_CACHE", v),
                    None => std::env::remove_var("TAUT_NO_CACHE"),
                }
                match &self.prev_no_disk {
                    Some(v) => std::env::set_var("TAUT_NO_DISK_CACHE", v),
                    None => std::env::remove_var("TAUT_NO_DISK_CACHE"),
                }
                match &self.prev_no_meta {
                    Some(v) => std::env::set_var("TAUT_NO_META_CACHE", v),
                    None => std::env::remove_var("TAUT_NO_META_CACHE"),
                }
            }
        }
    }

    #[test]
    fn pkg_meta_plan_three_pkg_dag_private_edit_pub_invalidation_and_tamper_unit() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_pkg_meta_plan_unit_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        let cache = tmp.join("cache");
        let base_dir = tmp.join("base");
        let mid_dir = tmp.join("mid");
        let app_dir = tmp.join("app");
        std::fs::create_dir_all(&base_dir).unwrap();
        std::fs::create_dir_all(&mid_dir).unwrap();
        std::fs::create_dir_all(&app_dir).unwrap();
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"plan_ws\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();

        let base_v1 = r#"
fn priv_add(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1
{
    x + 1
}

pub fn step(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1
{
    priv_add(x)
}

pub pure fn dbl(x Int) Int
    requires x >= 0 && x <= 50
{
    x * 2
}
"#;
        let mid_src = r#"
import base
pub fn mid_fn(x Int) Int
    requires x >= 0 && x <= 40
    ensures result >= 1
{
    base.step(x) + base.dbl(x)
}
"#;
        let app_src = r#"
import base
import mid
pub fn main() Int {
    let v = mid.mid_fn(10)
    assert v >= 1
    assert base.dbl(10) == 20
    v
}
"#;
        std::fs::write(base_dir.join("lib.taut"), base_v1).unwrap();
        std::fs::write(mid_dir.join("lib.taut"), mid_src).unwrap();
        std::fs::write(app_dir.join("main.taut"), app_src).unwrap();

        let _guard = CacheEnvGuard::enable_isolated(&cache);

        // 1. Cold check: 0/3 hits.
        let p1 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r1 = check_program_cli_with_meta(&p1, false, true, true);
        assert!(r1.ok, "cold check failed: {:?}", r1.diagnostics);
        assert_eq!(r1.meta_stats.user_pkg_hits, 0);
        assert_eq!(r1.meta_stats.user_pkg_total, 3);
        assert!(!r1.meta_stats.all_packages_hit);

        // 2. Warm check: 3/3 hits, exact same proof count.
        let p2 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r2 = check_program_cli_with_meta(&p2, false, true, true);
        assert!(r2.ok);
        assert_eq!(r2.meta_stats.user_pkg_hits, 3);
        assert_eq!(r2.meta_stats.user_pkg_total, 3);
        assert!(r2.meta_stats.all_packages_hit);
        assert_eq!(r2.proofs.len(), r1.proofs.len());
        assert_eq!(r2.summary.l0_fast_proofs, r1.summary.l0_fast_proofs);
        assert_eq!(r2.summary.l1_smt_proofs, r1.summary.l1_smt_proofs);

        // 3. Valid private body edit in `base`: 2/3 hits (`mid` + `app` skipped!).
        let base_v2 = base_v1.replace("x + 1", "x + 2");
        std::fs::write(base_dir.join("lib.taut"), &base_v2).unwrap();
        let p3 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r3 = check_program_cli_with_meta(&p3, false, true, true);
        assert!(r3.ok, "private edit failed: {:?}", r3.diagnostics);
        assert_eq!(r3.meta_stats.user_pkg_hits, 2);
        assert_eq!(r3.meta_stats.user_pkg_total, 3);

        // 4. Buggy private body edit in `base`: FAILS CLOSED!
        let base_bug = base_v1.replace("x + 1", "x - 10");
        std::fs::write(base_dir.join("lib.taut"), &base_bug).unwrap();
        let p4 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r4 = check_program_cli_with_meta(&p4, false, true, true);
        assert!(!r4.ok, "broken private body in base MUST fail closed");

        // 5. Public `ensures` edit in `base`: invalidates `mid` + `app` (0/3 hits) & fails closed!
        let base_weak = base_v1.replace("ensures result >= 1\n{\n    priv_add(x)", "ensures result >= -20\n{\n    priv_add(x)");
        std::fs::write(base_dir.join("lib.taut"), &base_weak).unwrap();
        let p5 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r5 = check_program_cli_with_meta(&p5, false, true, true);
        assert!(!r5.ok, "weakened public ensures in base MUST invalidate mid+app");
        assert_eq!(r5.meta_stats.user_pkg_hits, 0);

        // 6. Restore valid `base`, warm up, tamper 1 byte in `mid` `.tautmeta` -> tampered_count == 1!
        std::fs::write(base_dir.join("lib.taut"), base_v1).unwrap();
        let p6 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        assert!(check_program_cli_with_meta(&p6, false, true, true).ok);
        let meta_dir = cache.join(format!("pkg_meta_v{}", PKG_META_FORMAT_VERSION));
        let mid_meta = std::fs::read_dir(&meta_dir)
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .find(|p| {
                p.file_name()
                    .and_then(|s| s.to_str())
                    .is_some_and(|n| n.starts_with("mid__") && n.ends_with(".tautmeta"))
            })
            .expect("mid .tautmeta file");
        let mut raw = std::fs::read(&mid_meta).unwrap();
        let last = raw.len() - 1;
        raw[last] ^= 0x01;
        std::fs::write(&mid_meta, &raw).unwrap();

        let p7 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r7 = check_program_cli_with_meta(&p7, false, true, true);
        assert!(r7.ok);
        assert_eq!(r7.meta_stats.tampered_count, 1);
        assert_eq!(r7.meta_stats.user_pkg_hits, 2);

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn pkg_meta_plan_study12_imperative_pub_pure_private_helper_isolated_and_fail_closed() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_pkg_meta_study12_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        let cache = tmp.join("cache");
        let a_dir = tmp.join("codegen_a");
        let b_dir = tmp.join("consumer_b");
        std::fs::create_dir_all(&a_dir).unwrap();
        std::fs::create_dir_all(&b_dir).unwrap();
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"study12_ws\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();

        let a_v1 = r#"
pub record CompiledOut {
    pub total Int
}

// Private helper called ONLY from imperative `pub pure fn compile_pass` (Study §12 pattern).
pure fn slot_disp(slot Int) Int
    requires slot >= 0 && slot <= 100
{
    56 + slot * 16
}

pure fn emit_step(inout acc Int, slot Int)
    requires slot >= 0 && slot <= 100
{
    acc = acc + slot_disp(slot)
}

// Imperative `pub pure fn` returning a `Record` with `var`/`while`/`inout` helper calls:
// never unfolded or Phase-1 summarized for downstream packages.
pub pure fn compile_pass(n Int) CompiledOut
    requires n >= 0 && n <= 10
{
    var acc = 0
    var i = 0
    while i < n {
        emit_step(acc, i)
        i += 1
    }
    CompiledOut { total = acc }
}

// Private pure helper transitively called by unfoldable `pub pure fn scale2`: MUST stay in iface!
fn priv_scale(x Int) Int {
    x * 2
}

pub pure fn scale2(x Int) Int
    requires x >= 0 && x <= 100
{
    priv_scale(x)
}

// Generic `pub fn`: body instantiated downstream -> MUST stay in iface!
pub fn gen_tag[T](x Int, _v T) Int
    requires x >= 0 && x <= 100
    ensures result >= 1
{
    x + 1
}

// Unannotated loop-based `pub pure fn` returning `Int`: Phase-1 infers `result >= 0` -> MUST stay in iface!
pub pure fn count_up(n Int) Int
    requires n >= 0 && n <= 10
{
    var acc = 0
    var i = 0
    while i < n {
        acc += 1
        i += 1
    }
    acc
}
"#;

        let b_src = r#"
import codegen_a

pub fn check_scale() Int
    ensures result == 10
{
    codegen_a.scale2(5)
}

pub fn check_count() Int
    ensures result >= 0
{
    codegen_a.count_up(3)
}

pub fn main() Int {
    let out = codegen_a.compile_pass(3)
    let g = codegen_a.gen_tag[Int](4, 99)
    out.total + g + check_scale() + check_count()
}
"#;

        std::fs::write(a_dir.join("lib.taut"), a_v1).unwrap();
        std::fs::write(b_dir.join("main.taut"), b_src).unwrap();

        let _guard = CacheEnvGuard::enable_isolated(&cache);

        // 1. Cold check: 0/2 hits
        let p1 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r1 = check_program_cli_with_meta(&p1, false, true, true);
        assert!(r1.ok, "cold check failed: {:?}", r1.diagnostics);
        assert_eq!(r1.meta_stats.user_pkg_hits, 0);
        assert_eq!(r1.meta_stats.user_pkg_total, 2);

        // 2. Warm check: 2/2 hits
        let p2 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r2 = check_program_cli_with_meta(&p2, false, true, true);
        assert!(r2.ok);
        assert_eq!(r2.meta_stats.user_pkg_hits, 2);

        // 3. Edit `slot_disp` (`slot * 16` -> `16 * slot`) inside imperative `compile_pass`:
        //    ONLY `codegen_a` misses; downstream `consumer_b` MUST HIT `.tautmeta` (1/2 hits)!
        let a_priv_edit = a_v1.replace("slot * 16", "16 * slot");
        std::fs::write(a_dir.join("lib.taut"), &a_priv_edit).unwrap();
        let p3 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r3 = check_program_cli_with_meta(&p3, false, true, true);
        assert!(r3.ok, "private helper edit failed: {:?}", r3.diagnostics);
        assert_eq!(
            r3.meta_stats.user_pkg_hits, 1,
            "editing private helper called only by non-unfoldable imperative pub pure fn MUST NOT invalidate consumer_b"
        );
        assert_eq!(r3.meta_stats.user_pkg_total, 2);

        // 4. Fail-closed: edit private pure helper `priv_scale` (`x * 2` -> `x * 3`) called by unfoldable
        //    `pub pure fn scale2`: MUST invalidate `consumer_b` (0/2 hits) and reject `ensures result == 10`!
        let a_pure_dep = a_priv_edit.replace("x * 2", "x * 3");
        assert_ne!(a_pure_dep, a_priv_edit, "priv_scale replacement must match");
        std::fs::write(a_dir.join("lib.taut"), &a_pure_dep).unwrap();
        let p4 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r4 = check_program_cli_with_meta(&p4, false, true, true);
        assert_eq!(
            r4.meta_stats.user_pkg_hits, 0,
            "editing priv_scale MUST invalidate consumer_b! stats={:?}",
            r4.meta_stats
        );
        assert!(
            !r4.ok,
            "broken transitively unfolded private pure helper MUST fail closed downstream"
        );

        // Restore valid state & re-warm
        std::fs::write(a_dir.join("lib.taut"), a_v1).unwrap();
        let pw1 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        assert!(check_program_cli_with_meta(&pw1, false, true, true).ok);

        // 5. Fail-closed: edit `pub fn gen_tag[T]` body -> MUST invalidate `consumer_b` (0/2 hits)!
        let a_gen_edit = a_v1.replace("x + 1", "x + 2");
        std::fs::write(a_dir.join("lib.taut"), &a_gen_edit).unwrap();
        let p5 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r5 = check_program_cli_with_meta(&p5, false, true, true);
        assert!(r5.ok, "valid generic body edit failed: {:?}", r5.diagnostics);
        assert_eq!(
            r5.meta_stats.user_pkg_hits, 0,
            "editing pub generic fn body MUST invalidate downstream consumer_b"
        );

        // Restore valid state & re-warm
        std::fs::write(a_dir.join("lib.taut"), a_v1).unwrap();
        let pw2 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        assert!(check_program_cli_with_meta(&pw2, false, true, true).ok);

        // 6. Fail-closed: edit loop-based unannotated `pub pure fn count_up` (`acc += 1` -> `acc -= 1`)
        //    so Phase-1 no longer proves `result >= 0` -> MUST invalidate `consumer_b` (0/2 hits) and fail closed!
        let a_p1_edit = a_v1.replace("acc += 1", "acc -= 1");
        std::fs::write(a_dir.join("lib.taut"), &a_p1_edit).unwrap();
        let p6 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r6 = check_program_cli_with_meta(&p6, false, true, true);
        assert_eq!(r6.meta_stats.user_pkg_hits, 0);
        assert!(
            !r6.ok,
            "weakening Phase-1 inferred summary on loop pub pure Int fn MUST fail closed downstream"
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn def54_target_filtered_pkg_fails_closed_across_targets_while_agnostic_pkgs_hit() {
        struct TargetResetGuard;
        impl Drop for TargetResetGuard {
            fn drop(&mut self) {
                taut_syntax::set_active_target_cfg(None);
            }
        }
        let _tgt_guard = TargetResetGuard;
        let uniq = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let tmp = std::env::temp_dir().join(format!(
            "taut_def54_target_meta_{}_{}",
            std::process::id(),
            uniq
        ));
        let common_dir = tmp.join("common");
        let plat_dir = tmp.join("plat");
        let app_dir = tmp.join("app");
        let cache = tmp.join("cache");
        std::fs::create_dir_all(&common_dir).unwrap();
        std::fs::create_dir_all(&plat_dir).unwrap();
        std::fs::create_dir_all(&app_dir).unwrap();

        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"def54_demo\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(
            common_dir.join("common.taut"),
            "pub pure fn add_two(x Int) Int requires x >= 0 && x <= 100 ensures result == x + 2 { x + 2 }\n",
        )
        .unwrap();
        let plat_buggy = r#"
@target(os = "macos")
pub fn plat_magic() Int
    ensures result > 0
{
    1
}

@target(os = "linux")
pub fn plat_magic() Int
    ensures result > 0
{
    0
}
"#;
        std::fs::write(plat_dir.join("plat.taut"), plat_buggy).unwrap();
        std::fs::write(
            app_dir.join("main.taut"),
            r#"
import common
import plat

pub fn main() Int
    ensures result >= 3
{
    common.add_two(1) + plat.plat_magic() - 1
}
"#,
        )
        .unwrap();

        let _guard = CacheEnvGuard::enable_isolated(&cache);

        // 1. Check under macos-arm64: MUST PASS and populate `.tautmeta` for all 3 packages.
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(
            "macos-arm64",
        )));
        let p_mac = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        assert!(
            !p_mac.target_filtered_files.is_empty(),
            "plat.taut must be marked in target_filtered_files"
        );
        let r_mac = check_program_cli_with_meta(&p_mac, false, true, true);
        assert!(r_mac.ok, "macos-arm64 check must pass: {:?}", r_mac.diagnostics);
        assert_eq!(r_mac.meta_stats.user_pkg_hits, 0);
        assert_eq!(r_mac.meta_stats.user_pkg_total, 3);

        // 2. Switch to linux-x86_64: `plat` has a broken Linux `@target(os="linux")` body!
        //    MUST FAIL CLOSED (`!r_lin.ok`, NEVER false-HIT `plat`!), while target-independent
        //    `common` MUST HIT `.tautmeta`!
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(
            "linux-x86_64",
        )));
        let p_lin = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r_lin = check_program_cli_with_meta(&p_lin, false, true, true);
        assert!(
            !r_lin.ok,
            "DEF-54: buggy @target(os=\"linux\") body MUST fail closed, never false-HIT macOS .tautmeta!"
        );
        assert!(
            r_lin.meta_stats.user_pkg_hits >= 1,
            "target-independent `common` pkg should HIT .tautmeta across targets; stats={:?}",
            r_lin.meta_stats
        );

        // 3. Fix `plat.taut`'s Linux branch and verify both linux-x86_64 and subsequent
        //    macos-arm64 checks pass cleanly AND keep separate per-target `.tautmeta` entries!
        let plat_fixed = plat_buggy.replace("\n    0\n", "\n    2\n");
        std::fs::write(plat_dir.join("plat.taut"), &plat_fixed).unwrap();
        let p_lin_ok = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r_lin_ok = check_program_cli_with_meta(&p_lin_ok, false, true, true);
        assert!(r_lin_ok.ok, "fixed linux check failed: {:?}", r_lin_ok.diagnostics);

        // Warm macOS again (source changed so macOS refreshes once), then verify both targets
        // coexist in `.tautmeta` with 3/3 hits on alternating checks!
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(
            "macos-arm64",
        )));
        let p_mac2 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r_mac2 = check_program_cli_with_meta(&p_mac2, false, true, true);
        assert!(r_mac2.ok);
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(
            "linux-x86_64",
        )));
        let p_lin2 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r_lin2 = check_program_cli_with_meta(&p_lin2, false, true, true);
        assert!(r_lin2.ok);
        assert_eq!(
            r_lin2.meta_stats.user_pkg_hits, 3,
            "coexisting target-keyed .tautmeta entries must hit 3/3 without thrashing; stats={:?}",
            r_lin2.meta_stats
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn cross_entrypoint_shares_pkg_meta_and_fn_cache_despite_ffi_and_colliding_dir_names() {
        let uniq = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let tmp = std::env::temp_dir().join(format!(
            "taut_cross_entry_meta_{}_{}",
            std::process::id(),
            uniq
        ));
        let core_dir = tmp.join("core");
        let target_arm_dir = tmp.join("target").join("arm32");
        let emit_arm_dir = tmp.join("emit").join("arm32");
        let entry_a_dir = tmp.join("cmd").join("cli");
        let entry_b_dir = tmp.join("libentry");
        let cache = tmp.join("cache");
        for d in [
            &core_dir,
            &target_arm_dir,
            &emit_arm_dir,
            &entry_a_dir,
            &entry_b_dir,
        ] {
            std::fs::create_dir_all(d).unwrap();
        }
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"cross_entry_demo\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(
            core_dir.join("core.taut"),
            "pub pure fn clamp_pos(x Int) Int ensures result >= 0 { if x < 0 { 0 } else { x } }\n",
        )
        .unwrap();
        std::fs::write(
            target_arm_dir.join("arm32.taut"),
            "import core\npub fn target_val(x Int) Int ensures result >= 1 { core.clamp_pos(x) + 1 }\n",
        )
        .unwrap();
        std::fs::write(
            emit_arm_dir.join("emit.taut"),
            "import core\npub fn emit_val(x Int) Int ensures result >= 2 { core.clamp_pos(x) + 2 }\n",
        )
        .unwrap();
        // Entry A imports all 3 (creating colliding basename `arm32`!) + defines an unrelated pure fn.
        std::fs::write(
            entry_a_dir.join("main.taut"),
            r#"
import target.arm32
import emit.arm32 as e_arm
import core

pub pure fn clamp_pos(x Int) Int { x + 99 }

pub fn main() Int {
    arm32.target_val(1) + e_arm.emit_val(2) + core.clamp_pos(3)
}
"#,
        )
        .unwrap();
        // Entry B imports ONLY `emit.arm32` + `core` (different order, no colliding sibling `target/arm32`,
        // AND adds `@ffi.export` which changes whole-program `ffi.metadata` comptime_artifact!).
        std::fs::write(
            entry_b_dir.join("lib.taut"),
            r#"
import std.ffi
import emit.arm32
import core

@ffi.export("c_entry_b")
pub fn c_entry_b(x Int) Int {
    arm32.emit_val(x) + core.clamp_pos(x)
}
"#,
        )
        .unwrap();

        let _guard = CacheEnvGuard::enable_isolated(&cache);

        // 1. Cold check Entry A: warms `.tautmeta` + `fn_cache` for `core` and `emit/arm32`.
        let pa = taut_pkg::load_program_with_imports(&entry_a_dir.join("main.taut")).unwrap();
        let ra = check_program_cli_with_meta(&pa, false, true, true);
        assert!(ra.ok, "entry A failed: {:?}", ra.diagnostics);
        assert_eq!(ra.meta_stats.user_pkg_hits, 0);

        // 2. Immediately check Entry B: BOTH shared packages (`core` + `emit/arm32`) MUST HIT `.tautmeta`!
        let pb = taut_pkg::load_program_with_imports(&entry_b_dir.join("lib.taut")).unwrap();
        let rb = check_program_cli_with_meta(&pb, false, true, true);
        assert!(rb.ok, "entry B failed: {:?}", rb.diagnostics);
        assert_eq!(
            rb.meta_stats.user_pkg_hits, 2,
            "entry B MUST hit .tautmeta for both shared packages (`core` and `emit/arm32`); stats={:?}",
            rb.meta_stats
        );
        assert_eq!(rb.meta_stats.user_pkg_total, 3);

        // 3. Also verify per-function `fn_cache` hits across entrypoints when `.tautmeta` is bypassed!
        crate::db::reset_fn_cache_stats();
        let rb_no_meta = check_program_cli_with_meta(&pb, false, false, true);
        assert!(rb_no_meta.ok);
        let (fn_hits, _fn_misses) = crate::db::fn_cache_stats();
        assert!(
            fn_hits >= 2,
            "shared packages (`core` + `emit/arm32`) must hit per-fn cache across entrypoints; hits={}",
            fn_hits
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
