use crate::db::{
    FN_VERIFY_CACHE_VERSION, Sha256FmtWriter, canonical_std_rel_path, collect_refs_block,
    collect_refs_fn_sig, collect_refs_item, hash_verify_lean_inputs_for_fn, insert_sym_and_short,
    item_anchor_span, item_bucket_prefix, item_file_id, write_node_and_file_id_agnostic_debug,
    write_node_id_agnostic_debug, write_span_agnostic_debug, write_span_and_file_id_agnostic_debug,
    write_span_relativized_debug,
};
use crate::pkg_digest::{
    ContractDepEntry, PkgTypeLayoutAcc, collect_non_int_type_names,
    collect_transitive_fn_deps_scoped, collect_transitive_pure_hashes_scoped,
    compute_canonical_pkg_identities, compute_pkg_public_interface_digest,
    fn_body_may_unfold_as_pure_callee, fn_is_gpu_body_item, item_stable_key,
    write_canonical_visibility,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use taut_syntax::{FnDecl, Item, Program, TypeExpr};

#[derive(Debug, Clone)]
pub(crate) struct PureDepEntry {
    pub canonical_id: String,
    pub body_hash: String,
    pub refs: BTreeSet<String>,
}

/// Optional semantic side-tables already computed by `CheckerCtx::new`, avoiding duplicate AST
/// walks (`compute_program_fn_modifies`) while feeding precise effect/purity/totality/recursion
/// summaries into per-function Layer-2 contract digests.
pub(crate) struct FnEnvSemantics<'a> {
    pub all_fns: &'a BTreeMap<String, FnDecl>,
    pub fn_modifies: Option<&'a BTreeMap<String, BTreeMap<String, crate::checker::ParamModifies>>>,
    pub inferred_pure_methods: Option<&'a BTreeSet<(String, String)>>,
    pub non_total_fns: Option<&'a BTreeSet<String>>,
    pub inferred_ghost_fns: Option<&'a BTreeSet<String>>,
    pub recursive_sccs: Option<&'a BTreeMap<String, usize>>,
    pub single_shot_hof_params: Option<&'a BTreeMap<String, BTreeSet<usize>>>,
    pub model_check_fns: Option<&'a BTreeSet<String>>,
}

impl<'a> FnEnvSemantics<'a> {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn from_all_fns(all_fns: &'a BTreeMap<String, FnDecl>) -> Self {
        Self {
            all_fns,
            fn_modifies: None,
            inferred_pure_methods: None,
            non_total_fns: None,
            inferred_ghost_fns: None,
            recursive_sccs: None,
            single_shot_hof_params: None,
            model_check_fns: None,
        }
    }
}

/// Fine-grained 3-layer per-function dependency index (`fn_v74`):
/// 1. **Type / Layout / Const / Trait Interface** (`user_pkg_type_layout_hashes` /
///    `single_pkg_type_layout_hash` / `user_pkg_pub_interface_hashes`): records, enums, aliases,
///    bitfields, unions, consts, externs, interfaces, trait impls, layouts, refinements.
/// 2. **Logical Contract & Effect Interface** (`fn_contract_by_sym`): visibility, purity
///    (`is_pure`/`eff_pure`), effects, `requires`/`ensures`/`decreases`, attributes, precise
///    transitive `modifies` frame, totality, ghostness, recursion, and single-shot HOF slots.
/// 3. **Body-Unfolding Hash** (`body_dep_by_sym` + `opaque_or_loop_pure_by_sym`): ONLY functions
///    whose body is actually unfolded/monomorphized/inspected by callers (unfoldable pure/
///    inferred-pure, generic, `comptime`, GPU; plus `@verify.opaque`/loop-pure ONLY for callers
///    using `reveal` or `@verify.lean`).
#[derive(Debug, Clone)]
pub(crate) struct FnEnvIndex {
    /// Legacy whole-program signature hash retained for single-package unit diagnostics (`db_tests`).
    #[cfg_attr(not(test), allow(dead_code))]
    pub base_env_hash: String,
    /// Single-package Layer-1 Type/Layout/Const/Trait interface hash (used when `file_visibility`
    /// multi-package scoping is inactive).
    single_pkg_type_layout_hash: String,
    /// Layer-2 logical contract & effect digests indexed by symbol (and short name).
    fn_contract_by_sym: BTreeMap<String, Vec<(u32, ContractDepEntry)>>,
    /// Layer-3 body-unfolding digests ONLY for unfoldable pure / generic / comptime / GPU items.
    body_dep_by_sym: BTreeMap<String, Vec<(u32, PureDepEntry)>>,
    /// Layer-3 body digests for `@verify.opaque` or loop-containing pure items (consulted ONLY
    /// when the caller references `reveal` or carries `@verify.lean`).
    opaque_or_loop_pure_by_sym: BTreeMap<String, Vec<(u32, PureDepEntry)>>,
    /// Program-independent per-`std/<pkg>` signature digests so `std/` items hit the persistent
    /// disk verification cache across EVERY distinct user program!
    std_pkg_sig_hashes: BTreeMap<String, String>,
    std_pure_by_sym: BTreeMap<String, Vec<(String, PureDepEntry)>>,
    std_fn_sig_refs: BTreeMap<String, Vec<(String, BTreeSet<String>)>>,
    std_global_pure_roots_by_pkg: BTreeMap<String, BTreeSet<String>>,
    /// Maps `pkg_id -> canonical "std/..." dir` ONLY when every file in `pkg_id` is a `std/` file.
    pkg_id_to_std_dir: BTreeMap<u32, String>,
    /// Canonical `std/<pkg>` direct dependencies derived from `file_visibility`.
    std_pkg_deps: BTreeMap<String, BTreeSet<String>>,
    /// Entrypoint-invariant global config & verification-affecting comptime metadata digest.
    user_global_hash: String,
    /// Per-package Layer-1 Type/Layout/Const/Trait interface digests keyed by `pkg_id`,
    /// used ONLY for items inside `own_pkg` itself.
    user_pkg_type_layout_hashes: BTreeMap<u32, String>,
    /// Single-source canonical downstream-visible public-interface digests keyed by `pkg_id`,
    /// guaranteed bit-for-bit identical across cold checks, `.tautmeta` skips, and LSP!
    user_pkg_pub_interface_hashes: BTreeMap<u32, String>,
    /// Direct package dependency graph (`pkg_id -> imported pkg_ids`) derived from `file_visibility`.
    user_pkg_deps: BTreeMap<u32, BTreeSet<u32>>,
    /// Precomputed canonical file keys indexed by `file_id`.
    fid_canon: Vec<String>,
    /// Load-order-independent canonical package identity for every `pkg_id`.
    pkg_id_to_canon: BTreeMap<u32, String>,
    /// Package IDs owning at least one `@cfg`/`@target`-filtered file (`DEF-54`).
    target_sensitive_pkgs: BTreeSet<u32>,
}

/// Computes a sound, span-agnostic environment index for fine-grained `fn_v74` transitive
/// dependency-graph caching (including cross-program `std/` memoization).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn compute_fn_env_index(
    prog: &Program,
    all_fns: &BTreeMap<String, FnDecl>,
) -> FnEnvIndex {
    let sem = FnEnvSemantics::from_all_fns(all_fns);
    compute_fn_env_index_with_opts(prog, &sem, &BTreeMap::new(), true)
}

fn item_uses_lean_attr(item: &Item) -> bool {
    let fn_has = |f: &FnDecl| taut_prove::lean4::has_verify_lean_attr(f);
    match item {
        Item::Fn(f) => fn_has(f),
        Item::Impl(imp) => imp.methods.iter().any(fn_has),
        _ => false,
    }
}

fn item_mentions_reveal(item: &Item) -> bool {
    let mut refs = BTreeSet::new();
    collect_refs_item(item, &mut refs);
    refs.contains("reveal")
}

/// Fast-path environment index computation that:
/// - Reuses verified `.tautmeta` `public_interface_digest`s (`skipped_pkg_pub_digests`) for ALL
///   skipped packages (`std/` and user) with **100% bit-exact parity** against cold runs;
/// - Separates Layer-1 Type/Layout, Layer-2 Contract/Effect, and Layer-3 Body-Unfolding hashes;
/// - Skips `std_*` cross-project maps whenever zero `std/` items need verification (`!need_std_keys`).
pub(crate) fn compute_fn_env_index_with_opts(
    prog: &Program,
    sem: &FnEnvSemantics<'_>,
    skipped_pkg_pub_digests: &BTreeMap<u32, String>,
    need_std_keys: bool,
) -> FnEnvIndex {
    let all_fns = sem.all_fns;
    let distinct_pkgs: BTreeSet<u32> = prog.file_packages.iter().copied().collect();
    let skip_base_env =
        prog.file_visibility.len() >= prog.source_files.len() && distinct_pkgs.len() >= 2;

    let mut w = Sha256FmtWriter::new();
    let mut single_tl_w = Sha256FmtWriter::new();
    if !skip_base_env {
        let _ = writeln!(w, "fn_env:{}:pw={}", FN_VERIFY_CACHE_VERSION, prog.target_cfg.pointer_width);
        let _ = writeln!(w, "file_pkgs:{:?}", prog.file_packages);
        let _ = writeln!(w, "test_files:{:?}", prog.test_file_ids);
        write_span_agnostic_debug(&mut w, &format!("comptime_art:{:?}\n", prog.comptime_artifacts));
        for (fid, rel_path, sha) in &prog.embedded_assets {
            let _ = writeln!(w, "embed:{}:{}:{}", fid, rel_path, sha);
        }
        for (cname, meta) in &prog.embedded_dir_consts {
            let _ = writeln!(w, "embed_dir:{}:{}:{}", cname, meta.dir_id, meta.entry_count);
        }

        let _ = writeln!(single_tl_w, "fn_single_tl:{}:pw={}", FN_VERIFY_CACHE_VERSION, prog.target_cfg.pointer_width);
        let _ = writeln!(single_tl_w, "cfg:{:?}", prog.build_config);
        let _ = writeln!(single_tl_w, "file_pkgs:{:?}", prog.file_packages);
        let _ = writeln!(single_tl_w, "test_files:{:?}", prog.test_file_ids);
        for (k, v) in &prog.comptime_artifacts {
            if matches!(k.as_str(), "sync.manifest" | "verify.protocol_cases") {
                let _ = writeln!(single_tl_w, "cart_k:{}", k);
                write_span_agnostic_debug(&mut single_tl_w, v);
                let _ = writeln!(single_tl_w);
            }
        }
        for (fid, rel_path, sha) in &prog.embedded_assets {
            let _ = writeln!(single_tl_w, "embed:{}:{}:{}", fid, rel_path, sha);
        }
        for (cname, meta) in &prog.embedded_dir_consts {
            let _ = writeln!(
                single_tl_w,
                "embed_dir:{}:{}:{}",
                cname, meta.dir_id, meta.entry_count
            );
        }
    }

    let fid_std_rel: Vec<Option<String>> = prog
        .source_files
        .iter()
        .map(|p| canonical_std_rel_path(p))
        .collect();
    let mut pkg_std_files: BTreeMap<u32, Option<BTreeSet<String>>> = BTreeMap::new();
    for (fid, rel_opt) in fid_std_rel.iter().enumerate() {
        let Some(&pkg_id) = prog.file_packages.get(fid) else {
            continue;
        };
        if let Some(rel) = rel_opt {
            pkg_std_files
                .entry(pkg_id)
                .and_modify(|e| {
                    if let Some(set) = e {
                        set.insert(rel.clone());
                    }
                })
                .or_insert_with(|| {
                    let mut s = BTreeSet::new();
                    s.insert(rel.clone());
                    Some(s)
                });
        } else {
            pkg_std_files.insert(pkg_id, None);
        }
    }
    let pkg_id_to_std_dir: BTreeMap<u32, String> = pkg_std_files
        .into_iter()
        .filter_map(|(pid, files_opt)| {
            files_opt.map(|files| {
                let key = files.into_iter().collect::<Vec<_>>().join("+");
                (pid, key)
            })
        })
        .collect();
    let mut std_pkg_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut user_pkg_deps: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for (fid, vis) in prog.file_visibility.iter().enumerate() {
        let own_pkg = prog
            .file_packages
            .get(fid)
            .copied()
            .unwrap_or(vis.own_pkg_id);
        let udeps = user_pkg_deps.entry(own_pkg).or_default();
        for &pid in vis
            .glob_pkgs
            .iter()
            .chain(vis.direct_items.values().flatten())
            .chain(vis.qualified_spans.values().flatten())
            .chain(vis.imported_namespaces.values().flat_map(|(ps, _)| ps.iter()))
        {
            udeps.insert(pid);
        }
        let Some(Some(rel)) = fid_std_rel.get(fid) else {
            continue;
        };
        let own_key = prog
            .file_packages
            .get(fid)
            .and_then(|pid| pkg_id_to_std_dir.get(pid))
            .cloned()
            .unwrap_or_else(|| rel.clone());
        let deps = std_pkg_deps.entry(own_key).or_default();
        for &pid in vis
            .glob_pkgs
            .iter()
            .chain(vis.direct_items.values().flatten())
            .chain(vis.qualified_spans.values().flatten())
            .chain(vis.imported_namespaces.values().flat_map(|(ps, _)| ps.iter()))
        {
            if let Some(d) = pkg_id_to_std_dir.get(&pid) {
                deps.insert(d.clone());
            }
        }
    }

    let (fid_canon, pkg_id_to_canon, target_sensitive_pkgs) = compute_canonical_pkg_identities(prog);
    let mut fn_contract_by_sym: BTreeMap<String, Vec<(u32, ContractDepEntry)>> = BTreeMap::new();
    let mut body_dep_by_sym: BTreeMap<String, Vec<(u32, PureDepEntry)>> = BTreeMap::new();
    let mut opaque_or_loop_pure_by_sym: BTreeMap<String, Vec<(u32, PureDepEntry)>> = BTreeMap::new();
    // Legacy pure_by_sym / fn_sig_refs only populated when `!skip_base_env` (for `base_env_hash`).
    let mut base_pure_by_sym: BTreeMap<String, Vec<(u32, PureDepEntry)>> = BTreeMap::new();
    let mut base_fn_sig_refs: BTreeMap<String, Vec<(u32, BTreeSet<String>)>> = BTreeMap::new();

    let mut std_pkg_sig_lines: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut std_pure_by_sym: BTreeMap<String, Vec<(String, PureDepEntry)>> = BTreeMap::new();
    let mut std_fn_sig_refs: BTreeMap<String, Vec<(String, BTreeSet<String>)>> = BTreeMap::new();
    let mut std_global_pure_roots_by_pkg: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut per_rel_decl_idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut user_pkg_tl_acc = PkgTypeLayoutAcc::default();

    let mut items_by_pkg: BTreeMap<u32, Vec<&Item>> = BTreeMap::new();
    for &pid in &prog.file_packages {
        items_by_pkg.entry(pid).or_default();
        if !(skip_base_env && skipped_pkg_pub_digests.contains_key(&pid)) {
            user_pkg_tl_acc.ensure_pkg(pid);
        }
    }
    for item in &prog.items {
        let fid = item_file_id(item) as usize;
        let pid = prog.file_packages.get(fid).copied().unwrap_or(0);
        items_by_pkg.entry(pid).or_default().push(item);
    }

    let mut user_global_w = Sha256FmtWriter::new();
    let _ = writeln!(
        user_global_w,
        "user_global:{}:pw={}",
        FN_VERIFY_CACHE_VERSION, prog.target_cfg.pointer_width
    );
    let _ = writeln!(user_global_w, "cfg:{:?}", prog.build_config);
    for (k, v) in &prog.comptime_artifacts {
        if matches!(k.as_str(), "sync.manifest" | "verify.protocol_cases") {
            let _ = writeln!(user_global_w, "cart_k:{}", k);
            write_span_and_file_id_agnostic_debug(&mut user_global_w, v);
            let _ = writeln!(user_global_w);
        }
    }
    for (fid, rel_path, sha) in &prog.embedded_assets {
        let fkey = fid_canon
            .get(*fid as usize)
            .map(|s| s.as_str())
            .unwrap_or("<inline>");
        let epkg = prog.file_packages.get(*fid as usize).copied().unwrap_or(0);
        let line = format!("embed:{}:{}:{}\n", fkey, rel_path, sha);
        let _ = write!(user_global_w, "{}", line);
        if !(skip_base_env && skipped_pkg_pub_digests.contains_key(&epkg)) {
            user_pkg_tl_acc.push_entry(epkg, format!("embed:{}:{}", fkey, rel_path), line);
        }
    }
    for (cname, meta) in &prog.embedded_dir_consts {
        let _ = writeln!(
            user_global_w,
            "embed_dir:{}:{}:{}",
            cname, meta.dir_id, meta.entry_count
        );
    }

    let owned_fn_modifies;
    let fn_modifies = match sem.fn_modifies {
        Some(m) => m,
        None => {
            owned_fn_modifies = crate::checker::compute_program_fn_modifies(prog);
            &owned_fn_modifies
        }
    };
    let owned_inferred_pure_methods;
    let inferred_pure_methods = match sem.inferred_pure_methods {
        Some(m) => m,
        None => {
            owned_inferred_pure_methods = taut_prove::infer_private_pure_methods(prog);
            &owned_inferred_pure_methods
        }
    };
    let non_int_types = collect_non_int_type_names(prog);
    let mut global_pure_roots: BTreeSet<String> = BTreeSet::new();

    // Compute canonical single-source `user_pkg_pub_interface_hashes` for every package:
    // skipped packages reuse their `.tautmeta` `public_interface_digest` directly; unskipped
    // packages compute the exact same `compute_pkg_public_interface_digest`.
    let mut user_pkg_pub_interface_hashes: BTreeMap<u32, String> = BTreeMap::new();
    if skip_base_env {
        for (&pid, pkg_items) in &items_by_pkg {
            if let Some(pub_d) = skipped_pkg_pub_digests.get(&pid) {
                user_pkg_pub_interface_hashes.insert(pid, pub_d.clone());
            } else {
                let d = compute_pkg_public_interface_digest(
                    prog,
                    pkg_items,
                    fn_modifies,
                    &non_int_types,
                );
                user_pkg_pub_interface_hashes.insert(pid, d);
            }
        }
    }

    // Track whether any active (non-skipped) item may ever query `opaque_or_loop_pure_by_sym`
    // across upstream packages (only when an active item uses `@verify.lean` or `reveal`).
    let any_active_needs_opaque = prog.items.iter().any(|item| {
        let fid = item_file_id(item) as usize;
        let pid = prog.file_packages.get(fid).copied().unwrap_or(0);
        !(skip_base_env && skipped_pkg_pub_digests.contains_key(&pid))
            && (item_uses_lean_attr(item) || item_mentions_reveal(item))
    });

    for item in &prog.items {
        let item_fid = item_file_id(item) as usize;
        let item_pkg_id = prog.file_packages.get(item_fid).copied().unwrap_or(0);
        let item_is_skipped = skip_base_env && skipped_pkg_pub_digests.contains_key(&item_pkg_id);
        let item_std_rel = if need_std_keys {
            fid_std_rel.get(item_fid).and_then(|o| o.clone())
        } else {
            None
        };
        let item_std_pkg = item_std_rel.as_ref().map(|rel| {
            prog.file_packages
                .get(item_fid)
                .and_then(|pid| pkg_id_to_std_dir.get(pid))
                .cloned()
                .unwrap_or_else(|| rel.clone())
        });

        // For `.tautmeta`-skipped packages when `std_` keys aren't needed, bypass full AST
        // formatting completely (upstream packages are 100% pinned by `user_pkg_pub_interface_hashes`,
        // except `@verify.opaque`/loop-pure bodies when an active item uses `@verify.lean` or `reveal`).
        if item_is_skipped && item_std_rel.is_none() {
            if any_active_needs_opaque {
                let item_pkg_canon = pkg_id_to_canon
                    .get(&item_pkg_id)
                    .map(|s| s.as_str())
                    .unwrap_or("<unknown>");
                match item {
                    Item::Fn(f) => {
                        let effective_pure = f.is_pure
                            || all_fns
                                .get(&f.name)
                                .is_some_and(|af| af.span == f.span && af.is_pure);
                        let unfolds_normally = (effective_pure
                            && fn_body_may_unfold_as_pure_callee(f, &non_int_types))
                            || !f.type_params.is_empty()
                            || f.is_comptime
                            || fn_is_gpu_body_item(f);
                        if effective_pure && !unfolds_normally {
                            let mut bw = Sha256FmtWriter::new();
                            write_span_and_file_id_agnostic_debug(
                                &mut bw,
                                &format!("pure_body:{}:{:?}\n", f.name, f.body),
                            );
                            let bhash = bw.finish_hex();
                            let mut brefs = BTreeSet::new();
                            collect_refs_fn_sig(f, &mut brefs);
                            collect_refs_block(&f.body, &mut brefs);
                            let entry = PureDepEntry {
                                canonical_id: format!(
                                    "fn#{}#{}#{}",
                                    item_pkg_canon,
                                    f.name,
                                    &bhash[..12]
                                ),
                                body_hash: bhash,
                                refs: brefs,
                            };
                            let mut keys = BTreeSet::new();
                            insert_sym_and_short(&f.name, &mut keys);
                            for k in keys {
                                opaque_or_loop_pure_by_sym
                                    .entry(k)
                                    .or_default()
                                    .push((item_pkg_id, entry.clone()));
                            }
                        }
                    }
                    Item::Impl(imp) => {
                        let impl_head = match &imp.target_ty {
                            TypeExpr::Named { name, .. } => name.as_str(),
                            _ => "",
                        };
                        for m in &imp.methods {
                            let unfolds_normally = (m.is_pure
                                && fn_body_may_unfold_as_pure_callee(m, &non_int_types))
                                || !m.type_params.is_empty()
                                || !imp.type_params.is_empty()
                                || m.is_comptime
                                || fn_is_gpu_body_item(m);
                            if m.is_pure && !unfolds_normally {
                                let mut bw = Sha256FmtWriter::new();
                                write_span_and_file_id_agnostic_debug(
                                    &mut bw,
                                    &format!("impl_pure_body:{}:{:?}\n", m.name, m.body),
                                );
                                let bhash = bw.finish_hex();
                                let mut brefs = BTreeSet::new();
                                collect_refs_fn_sig(m, &mut brefs);
                                collect_refs_block(&m.body, &mut brefs);
                                let entry = PureDepEntry {
                                    canonical_id: format!(
                                        "impl#{}#{}#{}#{}",
                                        item_pkg_canon,
                                        impl_head,
                                        m.name,
                                        &bhash[..12]
                                    ),
                                    body_hash: bhash,
                                    refs: brefs,
                                };
                                let mut keys = BTreeSet::new();
                                insert_sym_and_short(&m.name, &mut keys);
                                for k in keys {
                                    opaque_or_loop_pure_by_sym
                                        .entry(k)
                                        .or_default()
                                        .push((item_pkg_id, entry.clone()));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            continue;
        }

        let item_file_key = fid_canon
            .get(item_fid)
            .map(|s| s.as_str())
            .unwrap_or("<inline>");
        let item_pkg_canon = pkg_id_to_canon
            .get(&item_pkg_id)
            .map(|s| s.as_str())
            .unwrap_or("<unknown>");

        match item {
            Item::Fn(f) => {
                let effective_pure = f.is_pure
                    || all_fns
                        .get(&f.name)
                        .is_some_and(|af| af.span == f.span && af.is_pure);
                let is_non_total = sem
                    .non_total_fns
                    .is_some_and(|s| s.contains(&f.name));
                let is_inferred_ghost = sem
                    .inferred_ghost_fns
                    .is_some_and(|s| s.contains(&f.name));
                let is_recursive = sem
                    .recursive_sccs
                    .is_some_and(|m| m.contains_key(&f.name));
                let hof_slots = sem
                    .single_shot_hof_params
                    .and_then(|m| m.get(&f.name));
                let is_model_check = sem
                    .model_check_fns
                    .is_some_and(|s| s.contains(&f.name));

                let sig = format!(
                    "fn_sig:{} pub={} pub_pkg={} pure={} eff_pure={} async={} ghost={} unsafe={} comptime={} test={} file={} tp={:?} tpb={:?} tpw={:?} params={:?} ret={:?} eff={:?} req={:?} ens={:?} dec={:?} attrs={:?} mods={:?} nt={} ig={} rec={} hof={:?} mc={}\n",
                    f.name,
                    f.is_pub,
                    f.is_pub_pkg,
                    f.is_pure,
                    effective_pure,
                    f.is_async,
                    f.is_ghost,
                    f.is_unsafe,
                    f.is_comptime,
                    f.is_test,
                    item_file_key,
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
                    fn_modifies.get(&f.name),
                    is_non_total,
                    is_inferred_ghost,
                    is_recursive,
                    hof_slots,
                    is_model_check,
                );
                if !skip_base_env {
                    write_span_agnostic_debug(&mut w, &sig);
                }
                if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                    std_pkg_sig_lines
                        .entry(pdir.clone())
                        .or_default()
                        .push((format!("{}:fn:{}", rel, f.name), sig.clone()));
                }

                let mut srefs = BTreeSet::new();
                collect_refs_fn_sig(f, &mut srefs);

                // Layer 2: index this function's logical contract & effect digest by symbol.
                let mut cw = Sha256FmtWriter::new();
                write_span_and_file_id_agnostic_debug(&mut cw, &sig);
                let chash = cw.finish_hex();
                let centry = ContractDepEntry {
                    canonical_id: format!("fn_c#{}#{}#{}", item_pkg_canon, f.name, &chash[..12]),
                    contract_hash: chash,
                    sig_refs: srefs.clone(),
                };
                let mut keys = BTreeSet::new();
                insert_sym_and_short(&f.name, &mut keys);
                if !item_is_skipped {
                    for k in &keys {
                        fn_contract_by_sym
                            .entry(k.clone())
                            .or_default()
                            .push((item_pkg_id, centry.clone()));
                    }
                }
                if !srefs.is_empty() {
                    for k in &keys {
                        if !skip_base_env {
                            base_fn_sig_refs
                                .entry(k.clone())
                                .or_default()
                                .push((item_pkg_id, srefs.clone()));
                        }
                        if let Some(ref pdir) = item_std_pkg {
                            std_fn_sig_refs
                                .entry(k.clone())
                                .or_default()
                                .push((pdir.clone(), srefs.clone()));
                        }
                    }
                }

                // Layer 3: body-unfolding hash ONLY for functions whose body is readable by callers!
                // Impure non-generic non-comptime non-GPU functions NEVER enter Layer 3!
                let unfolds_normally = (effective_pure
                    && fn_body_may_unfold_as_pure_callee(f, &non_int_types))
                    || !f.type_params.is_empty()
                    || f.is_comptime
                    || fn_is_gpu_body_item(f);
                let is_opaque_or_loop_pure = effective_pure && !unfolds_normally;

                if unfolds_normally || is_opaque_or_loop_pure {
                    let mut bw = Sha256FmtWriter::new();
                    write_span_and_file_id_agnostic_debug(
                        &mut bw,
                        &format!("pure_body:{}:{:?}\n", f.name, f.body),
                    );
                    let bhash = bw.finish_hex();
                    let mut brefs = srefs;
                    collect_refs_block(&f.body, &mut brefs);
                    let entry = PureDepEntry {
                        canonical_id: format!("fn#{}#{}#{}", item_pkg_canon, f.name, &bhash[..12]),
                        body_hash: bhash.clone(),
                        refs: brefs.clone(),
                    };
                    let std_entry = item_std_rel.as_ref().map(|rel| PureDepEntry {
                        canonical_id: format!("std_fn:{}:{}", rel, f.name),
                        body_hash: bhash,
                        refs: brefs,
                    });
                    for k in &keys {
                        if !item_is_skipped {
                            if unfolds_normally {
                                body_dep_by_sym
                                    .entry(k.clone())
                                    .or_default()
                                    .push((item_pkg_id, entry.clone()));
                            } else {
                                opaque_or_loop_pure_by_sym
                                    .entry(k.clone())
                                    .or_default()
                                    .push((item_pkg_id, entry.clone()));
                            }
                            if !skip_base_env && effective_pure {
                                base_pure_by_sym
                                    .entry(k.clone())
                                    .or_default()
                                    .push((item_pkg_id, entry.clone()));
                            }
                        }
                        if effective_pure
                            && let (Some(se), Some(pdir)) = (&std_entry, &item_std_pkg)
                        {
                            std_pure_by_sym
                                .entry(k.clone())
                                .or_default()
                                .push((pdir.clone(), se.clone()));
                        }
                    }
                }
            }
            Item::Impl(imp) => {
                let hdr = format!(
                    "impl_hdr:iface={:?} target={:?} tp={:?} tpb={:?} tpw={:?} assoc={:?} attrs={:?} file={}\n",
                    imp.interface,
                    imp.target_ty,
                    imp.type_params,
                    imp.type_param_bounds,
                    imp.type_param_where,
                    imp.assoc_bindings,
                    imp.attrs,
                    item_file_key
                );
                if !skip_base_env {
                    write_span_agnostic_debug(&mut w, &hdr);
                }
                let impl_head = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.as_str(),
                    _ => "",
                };
                let is_trait_impl = imp.interface.is_some();
                let impl_iface_key = imp
                    .interface
                    .as_ref()
                    .map(|t| t.display_name())
                    .unwrap_or_default();

                // Trait impls affect global trait/operator/From/TryFrom/Drop/Index resolution across
                // the package, so their headers & method signatures stay in Layer-1 Type/Layout.
                // Inherent impl headers only record overridden distinct constructors (`from`/`new`)
                // in Layer 1; individual inherent methods live in Layer 2 (`fn_contract_by_sym`)!
                if is_trait_impl {
                    if !skip_base_env {
                        write_span_agnostic_debug(&mut single_tl_w, &hdr);
                    }
                    if !item_is_skipped {
                        user_pkg_tl_acc.push_entry(
                            item_pkg_id,
                            format!(
                                "{}:trait_impl:{}:{}",
                                item_file_key,
                                imp.target_ty.display_name(),
                                impl_iface_key
                            ),
                            hdr.clone(),
                        );
                    }
                } else {
                    for m in &imp.methods {
                        if matches!(m.name.as_str(), "from" | "new") {
                            let ctor_line = format!(
                                "distinct_ctor_override:{}:{}\n",
                                imp.target_ty.display_name(),
                                m.name
                            );
                            if !skip_base_env {
                                let _ = write!(single_tl_w, "{}", ctor_line);
                            }
                            if !item_is_skipped {
                                user_pkg_tl_acc.push_entry(
                                    item_pkg_id,
                                    format!(
                                        "distinct_ctor:{}:{}",
                                        imp.target_ty.display_name(),
                                        m.name
                                    ),
                                    ctor_line,
                                );
                            }
                        }
                    }
                }

                if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                    std_pkg_sig_lines
                        .entry(pdir.clone())
                        .or_default()
                        .push((format!("{}:impl:{}:{}", rel, impl_head, impl_iface_key), hdr));
                }

                for (mi, m) in imp.methods.iter().enumerate() {
                    let mod_key = format!("{}.{}", impl_head, m.name);
                    let eff_m_pure = m.is_pure
                        || (imp.interface.is_none()
                            && inferred_pure_methods.contains(&(impl_head.to_string(), m.name.clone())));
                    let is_non_total = sem
                        .non_total_fns
                        .is_some_and(|s| s.contains(&mod_key) || s.contains(&m.name));
                    let msig = format!(
                        "impl_m_sig:{} target={} iface={} pub={} pub_pkg={} pure={} async={} ghost={} unsafe={} comptime={} file={} tp={:?} tpb={:?} imp_tp={:?} params={:?} ret={:?} eff={:?} req={:?} ens={:?} dec={:?} attrs={:?} mods={:?} nt={}\n",
                        m.name,
                        imp.target_ty.display_name(),
                        impl_iface_key,
                        m.is_pub,
                        m.is_pub_pkg,
                        eff_m_pure,
                        m.is_async,
                        m.is_ghost,
                        m.is_unsafe,
                        m.is_comptime,
                        item_file_key,
                        m.type_params,
                        m.type_param_bounds,
                        imp.type_params,
                        m.params,
                        m.ret_ty,
                        m.effects,
                        m.requires,
                        m.ensures,
                        m.decreases,
                        m.attrs,
                        fn_modifies.get(&mod_key),
                        is_non_total,
                    );
                    if !skip_base_env {
                        write_span_agnostic_debug(&mut w, &msig);
                    }
                    if is_trait_impl {
                        if !skip_base_env {
                            write_span_agnostic_debug(&mut single_tl_w, &msig);
                        }
                        if !item_is_skipped {
                            user_pkg_tl_acc.push_entry(
                                item_pkg_id,
                                format!(
                                    "{}:trait_impl_m:{}:{}:{}:{}",
                                    item_file_key,
                                    imp.target_ty.display_name(),
                                    impl_iface_key,
                                    mi,
                                    m.name
                                ),
                                msig.clone(),
                            );
                        }
                    }
                    if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                        std_pkg_sig_lines.entry(pdir.clone()).or_default().push((
                            format!("{}:impl_m:{}:{}:{}", rel, impl_head, mi, m.name),
                            msig.clone(),
                        ));
                    }

                    let mut mrefs = BTreeSet::new();
                    collect_refs_fn_sig(m, &mut mrefs);
                    if is_trait_impl && !item_is_skipped {
                        user_pkg_tl_acc.extend_pure_roots(item_pkg_id, &mrefs);
                    }

                    // Layer 2: per-method logical contract & effect digest.
                    let mut cw = Sha256FmtWriter::new();
                    write_span_and_file_id_agnostic_debug(&mut cw, &msig);
                    let chash = cw.finish_hex();
                    let centry = ContractDepEntry {
                        canonical_id: format!(
                            "impl_c#{}#{}#{}#{}",
                            item_pkg_canon,
                            impl_head,
                            m.name,
                            &chash[..12]
                        ),
                        contract_hash: chash,
                        sig_refs: mrefs.clone(),
                    };
                    let mut keys = BTreeSet::new();
                    insert_sym_and_short(&m.name, &mut keys);
                    if !item_is_skipped {
                        for k in &keys {
                            fn_contract_by_sym
                                .entry(k.clone())
                                .or_default()
                                .push((item_pkg_id, centry.clone()));
                        }
                    }
                    if !mrefs.is_empty() {
                        for k in &keys {
                            if !skip_base_env {
                                base_fn_sig_refs
                                    .entry(k.clone())
                                    .or_default()
                                    .push((item_pkg_id, mrefs.clone()));
                            }
                            if let Some(ref pdir) = item_std_pkg {
                                std_fn_sig_refs
                                    .entry(k.clone())
                                    .or_default()
                                    .push((pdir.clone(), mrefs.clone()));
                            }
                        }
                    }

                    // Layer 3: body-unfolding hash ONLY for unfoldable pure / generic / comptime / GPU methods.
                    // Concrete non-generic trait-impl methods are never unfolded by unrelated generic callers
                    // (only by sibling trait-impl `@verify.law` checks hashed explicitly below, or `reveal`/`@verify.lean`),
                    // so keeping them in `opaque_or_loop_pure_by_sym` preserves exact generic-caller cache reuse!
                    let unfolds_normally = (!is_trait_impl
                        && eff_m_pure
                        && fn_body_may_unfold_as_pure_callee(m, &non_int_types))
                        || !m.type_params.is_empty()
                        || !imp.type_params.is_empty()
                        || m.is_comptime
                        || fn_is_gpu_body_item(m);
                    let is_opaque_or_loop_pure = eff_m_pure && !unfolds_normally;

                    if unfolds_normally || is_opaque_or_loop_pure {
                        let mut bw = Sha256FmtWriter::new();
                        write_span_and_file_id_agnostic_debug(
                            &mut bw,
                            &format!("impl_pure_body:{}:{:?}\n", m.name, m.body),
                        );
                        let bhash = bw.finish_hex();
                        collect_refs_block(&m.body, &mut mrefs);
                        let entry = PureDepEntry {
                            canonical_id: format!(
                                "impl#{}#{}#{}#{}",
                                item_pkg_canon,
                                impl_head,
                                m.name,
                                &bhash[..12]
                            ),
                            body_hash: bhash.clone(),
                            refs: mrefs.clone(),
                        };
                        let std_entry = item_std_rel.as_ref().map(|rel| PureDepEntry {
                            canonical_id: format!("std_impl:{}:{}:{}:{}", rel, impl_head, mi, m.name),
                            body_hash: bhash,
                            refs: mrefs,
                        });
                        for k in &keys {
                            if !item_is_skipped {
                                if unfolds_normally {
                                    body_dep_by_sym
                                        .entry(k.clone())
                                        .or_default()
                                        .push((item_pkg_id, entry.clone()));
                                } else {
                                    opaque_or_loop_pure_by_sym
                                        .entry(k.clone())
                                        .or_default()
                                        .push((item_pkg_id, entry.clone()));
                                }
                                if !skip_base_env && m.is_pure {
                                    base_pure_by_sym
                                        .entry(k.clone())
                                        .or_default()
                                        .push((item_pkg_id, entry.clone()));
                                }
                            }
                            if m.is_pure
                                && let (Some(se), Some(pdir)) = (&std_entry, &item_std_pkg)
                            {
                                std_pure_by_sym
                                    .entry(k.clone())
                                    .or_default()
                                    .push((pdir.clone(), se.clone()));
                            }
                        }
                    }
                }
            }
            other => {
                let mut irefs = BTreeSet::new();
                collect_refs_item(other, &mut irefs);
                if !skip_base_env {
                    global_pure_roots.extend(irefs.iter().cloned());
                }
                let decl_str = format!("decl:{:?}\n", other);
                if !skip_base_env {
                    write_span_agnostic_debug(&mut w, &decl_str);
                    write_span_agnostic_debug(&mut single_tl_w, &decl_str);
                }
                let d_idx = per_rel_decl_idx.entry(item_file_key.to_string()).or_insert(0);
                let cur_d = *d_idx;
                *d_idx += 1;
                if !item_is_skipped {
                    user_pkg_tl_acc.push_entry(
                        item_pkg_id,
                        format!("{}:{}:{:06}", item_file_key, item_stable_key(other), cur_d),
                        decl_str.clone(),
                    );
                    user_pkg_tl_acc.extend_pure_roots(item_pkg_id, &irefs);
                }
                if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                    std_global_pure_roots_by_pkg
                        .entry(pdir.clone())
                        .or_default()
                        .extend(irefs);
                    std_pkg_sig_lines
                        .entry(pdir.clone())
                        .or_default()
                        .push((format!("{}:decl:{:06}", rel, cur_d), decl_str));
                }
            }
        }
    }

    if !skip_base_env {
        let global_deps = collect_transitive_pure_hashes_scoped(
            &global_pure_roots,
            &base_pure_by_sym,
            &base_fn_sig_refs,
            None,
        );
        for (cid, bh) in global_deps {
            let _ = writeln!(w, "global_pure:{}:{}", cid, bh);
        }
        let (tl_cdeps, tl_bdeps) = collect_transitive_fn_deps_scoped(
            &global_pure_roots,
            &fn_contract_by_sym,
            &body_dep_by_sym,
            &opaque_or_loop_pure_by_sym,
            None,
            false,
        );
        for (cid, ch) in tl_cdeps {
            let _ = writeln!(single_tl_w, "tl_root_c:{}:{}", cid, ch);
        }
        for (cid, bh) in tl_bdeps {
            let _ = writeln!(single_tl_w, "tl_root_b:{}:{}", cid, bh);
        }
    }

    let mut std_pkg_sig_hashes: BTreeMap<String, String> = BTreeMap::new();
    for (pdir, mut entries) in std_pkg_sig_lines {
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        let mut sw = Sha256FmtWriter::new();
        let _ = writeln!(
            sw,
            "std_pkg:{}:{}:pw={}",
            FN_VERIFY_CACHE_VERSION, pdir, prog.target_cfg.pointer_width
        );
        for (k, line) in entries {
            let _ = writeln!(sw, "k:{}", k);
            write_span_and_file_id_agnostic_debug(&mut sw, &line);
        }
        std_pkg_sig_hashes.insert(pdir, sw.finish_hex());
    }

    let ptr_width_bits: u8 = if prog.target_cfg.pointer_width == 32 {
        32
    } else {
        64
    };
    let user_pkg_type_layout_hashes = user_pkg_tl_acc.finish(
        &pkg_id_to_canon,
        &fn_contract_by_sym,
        &body_dep_by_sym,
        &opaque_or_loop_pure_by_sym,
        ptr_width_bits,
    );

    FnEnvIndex {
        base_env_hash: if skip_base_env {
            String::new()
        } else {
            w.finish_hex()
        },
        single_pkg_type_layout_hash: if skip_base_env {
            String::new()
        } else {
            single_tl_w.finish_hex()
        },
        fn_contract_by_sym,
        body_dep_by_sym,
        opaque_or_loop_pure_by_sym,
        std_pkg_sig_hashes,
        std_pure_by_sym,
        std_fn_sig_refs,
        std_global_pure_roots_by_pkg,
        pkg_id_to_std_dir,
        std_pkg_deps,
        user_global_hash: user_global_w.finish_hex(),
        user_pkg_type_layout_hashes,
        user_pkg_pub_interface_hashes,
        user_pkg_deps,
        fid_canon,
        pkg_id_to_canon,
        target_sensitive_pkgs,
    }
}

#[cfg(test)]
pub(crate) fn compute_fn_item_key(env: &FnEnvIndex, item: &Item, prog: &Program) -> String {
    compute_fn_item_key_with_opts(env, item, prog, true)
}

pub(crate) fn compute_fn_item_key_with_opts(
    env: &FnEnvIndex,
    item: &Item,
    prog: &Program,
    collect_semantic: bool,
) -> String {
    let item_sp = item_anchor_span(item);
    let item_fid = item_sp.file_id;
    let item_is_test =
        prog.test_file_ids.contains(&item_fid) || matches!(item, Item::Fn(f) if f.is_test);

    // Program-independent cross-project persistent memoization for `std/` items:
    if !item_is_test
        && let Some(src_path) = prog.source_files.get(item_fid as usize)
        && let Some(std_rel) = canonical_std_rel_path(src_path)
    {
        let vis_opt = prog.file_visibility.get(item_fid as usize);
        let vis_all_std = vis_opt.is_none_or(|vis| {
            env.pkg_id_to_std_dir.contains_key(&vis.own_pkg_id)
                && vis
                    .glob_pkgs
                    .iter()
                    .chain(vis.direct_items.values().flatten())
                    .chain(vis.qualified_spans.values().flatten())
                    .chain(vis.imported_namespaces.values().flat_map(|(ps, _)| ps.iter()))
                    .all(|pid| env.pkg_id_to_std_dir.contains_key(pid))
        });
        if vis_all_std {
            let own_pkg_key = prog
                .file_packages
                .get(item_fid as usize)
                .and_then(|pid| env.pkg_id_to_std_dir.get(pid))
                .cloned()
                .unwrap_or_else(|| std_rel.clone());
            let mut visible_pkgs: BTreeSet<String> = BTreeSet::new();
            let mut q: VecDeque<String> = VecDeque::new();
            if env.std_pkg_sig_hashes.contains_key(&own_pkg_key)
                && visible_pkgs.insert(own_pkg_key.clone())
            {
                q.push_back(own_pkg_key);
            }
            while let Some(cur_dir) = q.pop_front() {
                if let Some(deps) = env.std_pkg_deps.get(&cur_dir) {
                    for d in deps {
                        if visible_pkgs.insert(d.clone()) {
                            q.push_back(d.clone());
                        }
                    }
                }
            }
            let mut w = Sha256FmtWriter::new();
            let _ = writeln!(
                w,
                "std_item:{}:{}:sem={}:pw={}",
                FN_VERIFY_CACHE_VERSION, std_rel, collect_semantic, prog.target_cfg.pointer_width
            );
            let _ = writeln!(w, "cfg:{:?}", prog.build_config);
            let std_target_sensitive = env.target_sensitive_pkgs.iter().any(|pid| {
                env.pkg_id_to_std_dir
                    .get(pid)
                    .is_some_and(|d| visible_pkgs.contains(d))
            });
            if std_target_sensitive {
                let _ = writeln!(w, "target_cfg:{}", prog.target_cfg.fingerprint());
            }
            if let Some(vis) = vis_opt {
                let map_pid = |pid: &u32| {
                    env.pkg_id_to_std_dir
                        .get(pid)
                        .map(|s| s.as_str())
                        .unwrap_or("")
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
                    if item_sp.end > item_sp.start
                        && sp_start >= item_sp.start
                        && sp_end <= item_sp.end
                    {
                        let _ = writeln!(
                            w,
                            "vis_ql:({},{})={:?}",
                            sp_start - item_sp.start,
                            sp_end - item_sp.start,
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
            let mut roots = BTreeSet::new();
            collect_refs_item(item, &mut roots);
            for pdir in &visible_pkgs {
                if let Some(sh) = env.std_pkg_sig_hashes.get(pdir) {
                    let _ = writeln!(w, "std_pkg_sig:{}:{}", pdir, sh);
                }
                if let Some(groots) = env.std_global_pure_roots_by_pkg.get(pdir) {
                    roots.extend(groots.iter().cloned());
                }
            }
            let mut visited: BTreeSet<String> = BTreeSet::new();
            let mut dep_q: VecDeque<String> = VecDeque::new();
            let mut dep_pures: BTreeMap<String, String> = BTreeMap::new();
            for r in roots {
                if visited.insert(r.clone()) {
                    dep_q.push_back(r);
                }
            }
            while let Some(sym) = dep_q.pop_front() {
                if let Some(srefs_list) = env.std_fn_sig_refs.get(&sym) {
                    for (pdir, srefs) in srefs_list {
                        if visible_pkgs.contains(pdir) {
                            for r in srefs {
                                if visited.insert(r.clone()) {
                                    dep_q.push_back(r.clone());
                                }
                            }
                        }
                    }
                }
                if let Some(entries) = env.std_pure_by_sym.get(&sym) {
                    for (pdir, entry) in entries {
                        if visible_pkgs.contains(pdir) {
                            dep_pures
                                .entry(entry.canonical_id.clone())
                                .or_insert_with(|| entry.body_hash.clone());
                            for r in &entry.refs {
                                if visited.insert(r.clone()) {
                                    dep_q.push_back(r.clone());
                                }
                            }
                        }
                    }
                }
            }
            for (cid, bh) in dep_pures {
                let _ = writeln!(w, "std_dep_pure:{}:{}", cid, bh);
            }
            let item_dbg = format!("{:?}", item);
            if collect_semantic {
                write_node_and_file_id_agnostic_debug(&mut w, &item_dbg);
            } else {
                write_span_relativized_debug(
                    &mut w,
                    &item_dbg,
                    item_sp.file_id,
                    item_sp.start,
                    item_sp.end,
                    item_sp.line,
                );
            }
            let hex = w.finish_hex();
            let item_name = match item {
                Item::Fn(f) => f.name.as_str(),
                Item::Impl(imp) => match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.as_str(),
                    _ => "impl",
                },
                _ => "item",
            };
            let bucket =
                taut_syntax::cache::bucket_slug(item_name, &format!("{}::{}", std_rel, item_name));
            return format!("std_{}__{}", bucket, &hex[..32]);
        }
    }

    let mut w = Sha256FmtWriter::new();
    let mut own_pkg_only_scope: Option<BTreeSet<u32>> = None;
    let mut visible_pkgs_for_opaque: Option<BTreeSet<u32>> = None;

    if let Some(vis) = prog.file_visibility.get(item_fid as usize)
        && env.user_pkg_pub_interface_hashes.len() >= 2
    {
        // Multi-package 3-layer early cutoff:
        // - Upstream packages (`pid != own_pkg`): pinned 100% by single-source canonical
        //   `user_pkg_pub_interface_hashes[pid]` (bit-exact across cold & `.tautmeta`-skipped runs!).
        // - Own package (`own_pkg`): pinned by Layer-1 `user_pkg_type_layout_hashes[own_pkg]` +
        //   strictly `own_pkg`-scoped Layer-2 contracts & Layer-3 unfoldable bodies!
        let own_pkg = prog
            .file_packages
            .get(item_fid as usize)
            .copied()
            .unwrap_or(vis.own_pkg_id);
        let visible_pkgs = crate::pkg_digest::collect_visible_pkgs(own_pkg, &env.user_pkg_deps);
        let _ = writeln!(
            w,
            "item_pkg:{}:{}:sem={}:test={}",
            FN_VERIFY_CACHE_VERSION, env.user_global_hash, collect_semantic, item_is_test
        );
        if visible_pkgs
            .iter()
            .any(|pid| env.target_sensitive_pkgs.contains(pid))
        {
            let _ = writeln!(w, "target_cfg:{}", prog.target_cfg.fingerprint());
        }
        let own_canon = env
            .pkg_id_to_canon
            .get(&own_pkg)
            .map(|s| s.as_str())
            .unwrap_or("<unknown>");
        if let Some(tl_h) = env.user_pkg_type_layout_hashes.get(&own_pkg) {
            let _ = writeln!(w, "own_pkg_tl:{}:{}", own_canon, tl_h);
        }
        let mut dep_rows: Vec<(&str, &str)> = visible_pkgs
            .iter()
            .filter(|&&pid| pid != own_pkg)
            .filter_map(|pid| {
                let dcanon = env.pkg_id_to_canon.get(pid)?.as_str();
                let pub_h = env.user_pkg_pub_interface_hashes.get(pid)?.as_str();
                Some((dcanon, pub_h))
            })
            .collect();
        dep_rows.sort_unstable();
        for (dcanon, pub_h) in dep_rows {
            let _ = writeln!(w, "dep_pkg_pub:{}:{}", dcanon, pub_h);
        }
        write_canonical_visibility(&mut w, vis, &env.pkg_id_to_canon, item_sp);
        if collect_semantic {
            for (fid, path) in env.fid_canon.iter().enumerate() {
                let pid = prog.file_packages.get(fid).copied().unwrap_or(0);
                let _ = writeln!(w, "sem_fid:{}:{}:{}", fid, pid, path);
            }
        }
        let mut own_set = BTreeSet::new();
        own_set.insert(own_pkg);
        own_pkg_only_scope = Some(own_set);
        visible_pkgs_for_opaque = Some(visible_pkgs);
    } else {
        let _ = writeln!(
            w,
            "item_tl:{}:{}:sem={}",
            FN_VERIFY_CACHE_VERSION, env.single_pkg_type_layout_hash, collect_semantic
        );
        if !prog.target_filtered_files.is_empty() {
            let _ = writeln!(w, "target_cfg:{}", prog.target_cfg.fingerprint());
        }
        if let Some(vis) = prog.file_visibility.get(item_fid as usize) {
            write_canonical_visibility(&mut w, vis, &env.pkg_id_to_canon, item_sp);
        }
    }

    let mut roots = BTreeSet::new();
    collect_refs_item(item, &mut roots);
    let include_opaque_or_loop = roots.contains("reveal") || item_uses_lean_attr(item);

    let (dep_contracts, dep_bodies) = collect_transitive_fn_deps_scoped(
        &roots,
        &env.fn_contract_by_sym,
        &env.body_dep_by_sym,
        &env.opaque_or_loop_pure_by_sym,
        own_pkg_only_scope.as_ref(),
        include_opaque_or_loop,
    );
    for (cid, ch) in dep_contracts {
        let _ = writeln!(w, "dep_contract:{}:{}", cid, ch);
    }
    for (cid, bh) in dep_bodies {
        let _ = writeln!(w, "dep_body:{}:{}", cid, bh);
    }
    // If an active item uses `reveal` or `@verify.lean`, also fold any upstream (`pid != own_pkg`)
    // `@verify.opaque` or loop-containing pure callee bodies reachable across `visible_pkgs`.
    if include_opaque_or_loop
        && let Some(ref vis_pkgs) = visible_pkgs_for_opaque
    {
        let upstream_only: BTreeSet<u32> = vis_pkgs
            .iter()
            .copied()
            .filter(|pid| own_pkg_only_scope.as_ref().is_none_or(|own| !own.contains(pid)))
            .collect();
        if !upstream_only.is_empty() {
            let (_, up_opaque) = collect_transitive_fn_deps_scoped(
                &roots,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &env.opaque_or_loop_pure_by_sym,
                Some(&upstream_only),
                true,
            );
            for (cid, bh) in up_opaque {
                let _ = writeln!(w, "dep_opaque_body:{}:{}", cid, bh);
            }
        }
    }

    match item {
        Item::Fn(f) => hash_verify_lean_inputs_for_fn(f, prog, &mut w),
        Item::Impl(imp) => {
            for m in &imp.methods {
                hash_verify_lean_inputs_for_fn(m, prog, &mut w);
            }
            // D-76 & Slice 1 (`@verify.law`): `impl Trait for Type` may aggregate same-package
            // inherent `impl Type` methods AND verify `@verify.law` obligations against sibling
            // trait impls (e.g. `impl PartialEq for Type`, `impl Ord for Type`, `impl Bounded for Type`).
            // Hash all same-target impl methods so editing `PartialEq::eq` invalidates `impl Eq`!
            if imp.interface.is_some() {
                let imp_pkg = prog
                    .file_packages
                    .get(imp.span.file_id as usize)
                    .copied()
                    .unwrap_or(0);
                let imp_head = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.as_str(),
                    _ => "",
                };
                if !imp_head.is_empty() {
                    let provided: BTreeSet<&str> =
                        imp.methods.iter().map(|m| m.name.as_str()).collect();
                    for other in &prog.items {
                        if let Item::Impl(sib) = other
                            && matches!(&sib.target_ty, TypeExpr::Named { name, .. } if name == imp_head)
                        {
                            let sib_pkg = prog
                                .file_packages
                                .get(sib.span.file_id as usize)
                                .copied()
                                .unwrap_or(0);
                            if sib.interface.is_none() && sib_pkg == imp_pkg {
                                for m in &sib.methods {
                                    if !provided.contains(m.name.as_str()) || m.is_pure {
                                        let mdbg = format!("agg_inh:{:?}", m);
                                        if collect_semantic {
                                            write_node_id_agnostic_debug(&mut w, &mdbg);
                                        } else {
                                            write_span_and_file_id_agnostic_debug(&mut w, &mdbg);
                                        }
                                    }
                                }
                            } else if sib.interface.is_some() && sib.span != imp.span {
                                for m in &sib.methods {
                                    if m.is_pure {
                                        let mdbg = format!(
                                            "sib_trait_impl:{}:{:?}",
                                            sib.interface
                                                .as_ref()
                                                .map(|t| t.display_name())
                                                .unwrap_or_default(),
                                            m
                                        );
                                        if collect_semantic {
                                            write_node_id_agnostic_debug(&mut w, &mdbg);
                                        } else {
                                            write_span_and_file_id_agnostic_debug(&mut w, &mdbg);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }

    let item_dbg = format!("{:?}", item);
    if collect_semantic {
        write_node_id_agnostic_debug(&mut w, &item_dbg);
    } else {
        write_span_relativized_debug(
            &mut w,
            &item_dbg,
            item_sp.file_id,
            item_sp.start,
            item_sp.end,
            item_sp.line,
        );
    }
    let hex = w.finish_hex();
    format!(
        "{}__{}",
        item_bucket_prefix(item, prog, &env.fid_canon),
        &hex[..32]
    )
}
