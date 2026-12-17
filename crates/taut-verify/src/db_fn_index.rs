use crate::db::{
    FN_VERIFY_CACHE_VERSION, Sha256FmtWriter, canonical_std_rel_path, collect_refs_block,
    collect_refs_expr, collect_refs_fn_sig, collect_refs_item,
    hash_verify_lean_inputs_for_fn, insert_sym_and_short, item_bucket_prefix, item_file_id,
    write_node_and_file_id_agnostic_debug, write_node_id_agnostic_debug,
    write_span_agnostic_debug, write_span_and_file_id_agnostic_debug,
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

/// Fine-grained per-function transitive call-graph dependency index (`fn_v2`).
/// `base_env_hash` hashes all signatures/types/decls + global-root pure bodies (those referenced
/// by TypeAlias/Record/Const/Interface), while per-function `pure fn` bodies are indexed by
/// symbol so editing an unrelated `pure fn` ONLY invalidates its transitive callers!
#[derive(Debug, Clone)]
pub(crate) struct FnEnvIndex {
    pub base_env_hash: String,
    pure_by_sym: BTreeMap<String, Vec<(u32, PureDepEntry)>>,
    fn_sig_refs: BTreeMap<String, Vec<(u32, BTreeSet<String>)>>,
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
    /// Per-package full signature digests (including private items) keyed by `pkg_id`,
    /// used ONLY for items inside `own_pkg` itself.
    user_pkg_sig_hashes: BTreeMap<u32, String>,
    /// Per-package downstream-visible public-interface digests (`pub`/`pub(pkg)` surface +
    /// unfolded non-`@verify.opaque` `pub pure` bodies) keyed by `pkg_id`, used for upstream
    /// dependencies (`pid != own_pkg`) so private upstream edits NEVER invalidate downstream caches.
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

/// Computes a sound, span-agnostic environment index for fine-grained `fn_v14` transitive
/// dependency-graph caching (including cross-program `std/` memoization).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn compute_fn_env_index(
    prog: &Program,
    all_fns: &BTreeMap<String, FnDecl>,
) -> FnEnvIndex {
    compute_fn_env_index_with_opts(prog, all_fns, &BTreeMap::new(), true)
}

/// Fast-path environment index computation that skips redundant formatting/hashing for:
/// - `base_env_hash` when multi-package `file_visibility` scoping is active (never read);
/// - `std_*` cross-project maps when zero `std/` items need verification (`!need_std_keys`);
/// - real `std/` packages already verified & skipped via `.tautmeta`/`std_meta.bin`
///   (`skipped_std_pub_digests`), pinning downstream dependents directly to each skipped
///   `std/` package's cryptographically verified `public_interface_digest`.
pub(crate) fn compute_fn_env_index_with_opts(
    prog: &Program,
    all_fns: &BTreeMap<String, FnDecl>,
    skipped_std_pub_digests: &BTreeMap<u32, String>,
    need_std_keys: bool,
) -> FnEnvIndex {
    let distinct_pkgs: BTreeSet<u32> = prog.file_packages.iter().copied().collect();
    let skip_base_env =
        prog.file_visibility.len() >= prog.source_files.len() && distinct_pkgs.len() >= 2;
    let can_skip_std_items = skip_base_env && !need_std_keys && !skipped_std_pub_digests.is_empty();

    let mut w = Sha256FmtWriter::new();
    if !skip_base_env {
        let _ = writeln!(w, "fn_env:{}", FN_VERIFY_CACHE_VERSION);
        let _ = writeln!(w, "file_pkgs:{:?}", prog.file_packages);
        let _ = writeln!(w, "test_files:{:?}", prog.test_file_ids);
        write_span_agnostic_debug(&mut w, &format!("comptime_art:{:?}\n", prog.comptime_artifacts));
        for (fid, rel_path, sha) in &prog.embedded_assets {
            let _ = writeln!(w, "embed:{}:{}:{}", fid, rel_path, sha);
        }
        for (cname, meta) in &prog.embedded_dir_consts {
            let _ = writeln!(w, "embed_dir:{}:{}:{}", cname, meta.dir_id, meta.entry_count);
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

    let (fid_canon, pkg_id_to_canon, target_sensitive_pkgs) =
        crate::pkg_digest::compute_canonical_pkg_identities(prog);
    let mut pure_by_sym: BTreeMap<String, Vec<(u32, PureDepEntry)>> = BTreeMap::new();
    let mut fn_sig_refs: BTreeMap<String, Vec<(u32, BTreeSet<String>)>> = BTreeMap::new();
    let mut std_pkg_sig_lines: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut std_pure_by_sym: BTreeMap<String, Vec<(String, PureDepEntry)>> = BTreeMap::new();
    let mut std_fn_sig_refs: BTreeMap<String, Vec<(String, BTreeSet<String>)>> = BTreeMap::new();
    let mut std_global_pure_roots_by_pkg: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut per_rel_decl_idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut user_pkg_sig_acc = crate::pkg_digest::PkgSigAcc::default();
    let mut pub_iface_acc = crate::pkg_digest::PkgPubInterfaceAcc::default();
    for &pid in &prog.file_packages {
        if can_skip_std_items && skipped_std_pub_digests.contains_key(&pid) {
            continue;
        }
        user_pkg_sig_acc.ensure_pkg(pid);
        pub_iface_acc.ensure_pkg(pid);
    }
    let mut user_global_w = Sha256FmtWriter::new();
    let _ = writeln!(user_global_w, "user_global:{}", FN_VERIFY_CACHE_VERSION);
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
        user_pkg_sig_acc.push_entry(
            epkg,
            format!("embed:{}:{}", fkey, rel_path),
            line.clone(),
        );
        pub_iface_acc.push_entry(
            epkg,
            format!("embed:{}:{}", fkey, rel_path),
            line,
        );
    }
    for (cname, meta) in &prog.embedded_dir_consts {
        let _ = writeln!(user_global_w, "embed_dir:{}:{}:{}", cname, meta.dir_id, meta.entry_count);
    }
    let fn_modifies = crate::checker::compute_program_fn_modifies(prog);
    let non_int_types = crate::pkg_digest::collect_non_int_type_names(prog);
    let mut global_pure_roots: BTreeSet<String> = BTreeSet::new();

    for (_item_idx, item) in prog.items.iter().enumerate() {
        let item_fid = item_file_id(item) as usize;
        let item_pkg_id = prog.file_packages.get(item_fid).copied().unwrap_or(0);
        if can_skip_std_items && skipped_std_pub_digests.contains_key(&item_pkg_id) {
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
        match item {
            Item::Fn(f) => {
                let effective_pure = f.is_pure
                    || all_fns
                        .get(&f.name)
                        .is_some_and(|af| af.span == f.span && af.is_pure);
                let sig = format!(
                    "fn_sig:{} pub={} pub_pkg={} pure={} eff_pure={} async={} ghost={} file={} tp={:?} tpb={:?} tpw={:?} params={:?} ret={:?} req={:?} ens={:?} attrs={:?} mods={:?}\n",
                    f.name,
                    f.is_pub,
                    f.is_pub_pkg,
                    f.is_pure,
                    effective_pure,
                    f.is_async,
                    f.is_ghost,
                    item_file_key,
                    f.type_params,
                    f.type_param_bounds,
                    f.type_param_where,
                    f.params,
                    f.ret_ty,
                    f.requires,
                    f.ensures,
                    f.attrs,
                    fn_modifies.get(&f.name)
                );
                if !skip_base_env {
                    write_span_agnostic_debug(&mut w, &sig);
                }
                user_pkg_sig_acc.push_entry(
                    item_pkg_id,
                    format!("{}:fn:{}", item_file_key, f.name),
                    sig.clone(),
                );
                let is_pub_vis = f.is_pub || f.is_pub_pkg;
                if is_pub_vis {
                    pub_iface_acc.push_entry(item_pkg_id, format!("fn:{}", f.name), sig.clone());
                }
                if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                    std_pkg_sig_lines
                        .entry(pdir.clone())
                        .or_default()
                        .push((format!("{}:fn:{}", rel, f.name), sig));
                }
                let mut srefs = BTreeSet::new();
                collect_refs_fn_sig(f, &mut srefs);
                if let Some(af) = all_fns.get(&f.name) {
                    if af.span == f.span && af.ensures.len() != f.ensures.len() {
                        for ens in &af.ensures {
                            collect_refs_expr(ens, &mut srefs);
                        }
                        if !effective_pure {
                            let inf_ens = format!("fn_inferred_ens:{}:{:?}\n", f.name, af.ensures);
                            if !skip_base_env {
                                write_span_agnostic_debug(&mut w, &inf_ens);
                            }
                            user_pkg_sig_acc.push_entry(
                                item_pkg_id,
                                format!("{}:fn_ens:{}", item_file_key, f.name),
                                inf_ens.clone(),
                            );
                            if is_pub_vis {
                                pub_iface_acc.push_entry(
                                    item_pkg_id,
                                    format!("fn_inferred_ens:{}", f.name),
                                    inf_ens.clone(),
                                );
                            }
                            if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                                std_pkg_sig_lines
                                    .entry(pdir.clone())
                                    .or_default()
                                    .push((format!("{}:fn_ens:{}", rel, f.name), inf_ens));
                            }
                        }
                    }
                }
                if is_pub_vis {
                    pub_iface_acc.extend_pure_roots(item_pkg_id, &srefs);
                }
                if !srefs.is_empty() {
                    let mut keys = BTreeSet::new();
                    insert_sym_and_short(&f.name, &mut keys);
                    for k in keys {
                        fn_sig_refs
                            .entry(k.clone())
                            .or_default()
                            .push((item_pkg_id, srefs.clone()));
                        if let Some(ref pdir) = item_std_pkg {
                            std_fn_sig_refs
                                .entry(k)
                                .or_default()
                                .push((pdir.clone(), srefs.clone()));
                        }
                    }
                }
                if effective_pure {
                    let mut bw = Sha256FmtWriter::new();
                    write_span_and_file_id_agnostic_debug(
                        &mut bw,
                        &format!("pure_body:{}:{:?}\n", f.name, f.body),
                    );
                    if let Some(af) = all_fns.get(&f.name) {
                        if af.span == f.span && af.ensures.len() != f.ensures.len() {
                            write_span_and_file_id_agnostic_debug(
                                &mut bw,
                                &format!("pure_inferred_ens:{}:{:?}\n", f.name, af.ensures),
                            );
                        }
                    }
                    let bhash = bw.finish_hex();
                    let mut brefs = srefs;
                    collect_refs_block(&f.body, &mut brefs);
                    if is_pub_vis
                        && crate::pkg_digest::fn_body_may_affect_downstream(f, &non_int_types)
                    {
                        pub_iface_acc.push_entry(
                            item_pkg_id,
                            format!("fn_pure_body:{}", f.name),
                            format!("pure_body_hash:{}:{}\n", f.name, bhash),
                        );
                        pub_iface_acc.extend_pure_roots(item_pkg_id, &brefs);
                    }
                    let entry = PureDepEntry {
                        canonical_id: format!("fn#{}#{}#{}", item_pkg_canon, f.name, &bhash[..12]),
                        body_hash: bhash.clone(),
                        refs: brefs.clone(),
                    };
                    let std_entry = item_std_rel.as_ref().map(|rel| PureDepEntry {
                        canonical_id: format!("std_fn:{}:{}", rel, f.name),
                        body_hash: bhash.clone(),
                        refs: brefs,
                    });
                    let mut keys = BTreeSet::new();
                    insert_sym_and_short(&f.name, &mut keys);
                    for k in keys {
                        pure_by_sym
                            .entry(k.clone())
                            .or_default()
                            .push((item_pkg_id, entry.clone()));
                        if let (Some(se), Some(pdir)) = (&std_entry, &item_std_pkg) {
                            std_pure_by_sym
                                .entry(k)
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
                let has_pub_method =
                    is_trait_impl || imp.methods.iter().any(|m| m.is_pub || m.is_pub_pkg);
                let impl_iface_key = imp
                    .interface
                    .as_ref()
                    .map(|t| t.display_name())
                    .unwrap_or_default();
                user_pkg_sig_acc.push_entry(
                    item_pkg_id,
                    format!("{}:impl:{}:{}", item_file_key, imp.target_ty.display_name(), impl_iface_key),
                    hdr.clone(),
                );
                if has_pub_method {
                    pub_iface_acc.push_entry(
                        item_pkg_id,
                        format!("impl:{}:{}", imp.target_ty.display_name(), impl_iface_key),
                        hdr.clone(),
                    );
                }
                if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                    std_pkg_sig_lines
                        .entry(pdir.clone())
                        .or_default()
                        .push((format!("{}:impl:{}:{}", rel, impl_head, impl_iface_key), hdr));
                }
                for (mi, m) in imp.methods.iter().enumerate() {
                    let mod_key = format!("{}.{}", impl_head, m.name);
                    let msig = format!(
                        "impl_m_sig:{} pub={} pub_pkg={} pure={} async={} ghost={} file={} tp={:?} tpb={:?} params={:?} ret={:?} req={:?} ens={:?} attrs={:?} mods={:?}\n",
                        m.name,
                        m.is_pub,
                        m.is_pub_pkg,
                        m.is_pure,
                        m.is_async,
                        m.is_ghost,
                        item_file_key,
                        m.type_params,
                        m.type_param_bounds,
                        m.params,
                        m.ret_ty,
                        m.requires,
                        m.ensures,
                        m.attrs,
                        fn_modifies.get(&mod_key)
                    );
                    if !skip_base_env {
                        write_span_agnostic_debug(&mut w, &msig);
                    }
                    user_pkg_sig_acc.push_entry(
                        item_pkg_id,
                        format!(
                            "{}:impl_m:{}:{}:{}:{}",
                            item_file_key,
                            imp.target_ty.display_name(),
                            impl_iface_key,
                            mi,
                            m.name
                        ),
                        msig.clone(),
                    );
                    let method_pub_vis = is_trait_impl || m.is_pub || m.is_pub_pkg;
                    if method_pub_vis {
                        pub_iface_acc.push_entry(
                            item_pkg_id,
                            format!(
                                "impl_m:{}:{}:{}",
                                imp.target_ty.display_name(),
                                impl_iface_key,
                                m.name
                            ),
                            msig.clone(),
                        );
                    }
                    if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                        std_pkg_sig_lines.entry(pdir.clone()).or_default().push((
                            format!("{}:impl_m:{}:{}:{}", rel, impl_head, mi, m.name),
                            msig,
                        ));
                    }
                    let mut mrefs = BTreeSet::new();
                    collect_refs_fn_sig(m, &mut mrefs);
                    if method_pub_vis {
                        pub_iface_acc.extend_pure_roots(item_pkg_id, &mrefs);
                    }
                    if !mrefs.is_empty() {
                        let mut keys = BTreeSet::new();
                        insert_sym_and_short(&m.name, &mut keys);
                        for k in keys {
                            fn_sig_refs
                                .entry(k.clone())
                                .or_default()
                                .push((item_pkg_id, mrefs.clone()));
                            if let Some(ref pdir) = item_std_pkg {
                                std_fn_sig_refs
                                    .entry(k)
                                    .or_default()
                                    .push((pdir.clone(), mrefs.clone()));
                            }
                        }
                    }
                    if m.is_pure {
                        let mut bw = Sha256FmtWriter::new();
                        write_span_and_file_id_agnostic_debug(
                            &mut bw,
                            &format!("impl_pure_body:{}:{:?}\n", m.name, m.body),
                        );
                        let bhash = bw.finish_hex();
                        collect_refs_block(&m.body, &mut mrefs);
                        if method_pub_vis
                            && (crate::pkg_digest::fn_body_may_affect_downstream(m, &non_int_types)
                                || !imp.type_params.is_empty())
                        {
                            pub_iface_acc.push_entry(
                                item_pkg_id,
                                format!(
                                    "impl_m_pure:{}:{}:{}",
                                    imp.target_ty.display_name(),
                                    impl_iface_key,
                                    m.name
                                ),
                                format!("impl_pure_body_hash:{}:{}\n", m.name, bhash),
                            );
                            pub_iface_acc.extend_pure_roots(item_pkg_id, &mrefs);
                        }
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
                            body_hash: bhash.clone(),
                            refs: mrefs,
                        });
                        let mut keys = BTreeSet::new();
                        insert_sym_and_short(&m.name, &mut keys);
                        for k in keys {
                            pure_by_sym
                                .entry(k.clone())
                                .or_default()
                                .push((item_pkg_id, entry.clone()));
                            if let (Some(se), Some(pdir)) = (&std_entry, &item_std_pkg) {
                                std_pure_by_sym
                                    .entry(k)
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
                }
                let is_pub_vis = crate::pkg_digest::item_is_pub_visible(other);
                let d_idx = per_rel_decl_idx.entry(item_file_key.to_string()).or_insert(0);
                let cur_d = *d_idx;
                *d_idx += 1;
                user_pkg_sig_acc.push_entry(
                    item_pkg_id,
                    format!(
                        "{}:{}:{:06}",
                        item_file_key,
                        crate::pkg_digest::item_stable_key(other),
                        cur_d
                    ),
                    decl_str.clone(),
                );
                user_pkg_sig_acc.extend_pure_roots(item_pkg_id, &irefs);
                if is_pub_vis {
                    pub_iface_acc.push_entry(
                        item_pkg_id,
                        crate::pkg_digest::item_stable_key(other),
                        decl_str.clone(),
                    );
                    pub_iface_acc.extend_pure_roots(item_pkg_id, &irefs);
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

    // Any `pure fn` transitively referenced from a TypeAlias/Record/Const/Interface/Enum decl
    // can influence type checking globally, so fold its transitive closure into `base_env_hash`.
    if !skip_base_env {
        let global_deps = crate::pkg_digest::collect_transitive_pure_hashes_scoped(
            &global_pure_roots,
            &pure_by_sym,
            &fn_sig_refs,
            None,
        );
        for (cid, bh) in global_deps {
            let _ = writeln!(w, "global_pure:{}:{}", cid, bh);
        }
    }

    let mut std_pkg_sig_hashes: BTreeMap<String, String> = BTreeMap::new();
    for (pdir, mut entries) in std_pkg_sig_lines {
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        let mut sw = Sha256FmtWriter::new();
        let _ = writeln!(sw, "std_pkg:{}:{}", FN_VERIFY_CACHE_VERSION, pdir);
        for (k, line) in entries {
            let _ = writeln!(sw, "k:{}", k);
            write_span_and_file_id_agnostic_debug(&mut sw, &line);
        }
        std_pkg_sig_hashes.insert(pdir, sw.finish_hex());
    }
    let mut user_pkg_sig_hashes = user_pkg_sig_acc.finish(
        &pkg_id_to_canon,
        &user_pkg_deps,
        &pure_by_sym,
        &fn_sig_refs,
    );
    let mut user_pkg_pub_interface_hashes = pub_iface_acc.finish(
        &pkg_id_to_canon,
        &user_pkg_deps,
        &pure_by_sym,
        &fn_sig_refs,
    );
    if can_skip_std_items {
        for (&pid, pub_d) in skipped_std_pub_digests {
            user_pkg_sig_hashes.insert(pid, format!("std_meta_skip:{}", pub_d));
            user_pkg_pub_interface_hashes.insert(pid, format!("std_meta_pub:{}", pub_d));
        }
    }

    FnEnvIndex {
        base_env_hash: if skip_base_env { String::new() } else { w.finish_hex() },
        pure_by_sym,
        fn_sig_refs,
        std_pkg_sig_hashes,
        std_pure_by_sym,
        std_fn_sig_refs,
        std_global_pure_roots_by_pkg,
        pkg_id_to_std_dir,
        std_pkg_deps,
        user_global_hash: user_global_w.finish_hex(),
        user_pkg_sig_hashes,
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
    let item_fid = item_file_id(item);
    let item_is_test = prog.test_file_ids.contains(&item_fid)
        || matches!(item, Item::Fn(f) if f.is_test);
    // Program-independent cross-project persistent memoization for `std/` items:
    // a `std/` item only depends on `std/` packages reachable via `file_visibility` (plus `std/core`),
    // NEVER on user files, user `file_id`s, or unrelated `std/` imports!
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
                "std_item:{}:{}:sem={}",
                FN_VERIFY_CACHE_VERSION, std_rel, collect_semantic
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
                for (sp, pids) in &vis.qualified_spans {
                    let ds: BTreeSet<&str> = pids.iter().map(map_pid).collect();
                    let line = format!("vis_q:{:?}:{:?}\n", sp, ds);
                    write_node_and_file_id_agnostic_debug(&mut w, &line);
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
            // Scope transitive pure dependency traversal strictly to `visible_pkgs` so importing
            // an unrelated `std/<other>` package in a user program NEVER perturbs this std/ item's key!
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
            write_node_and_file_id_agnostic_debug(&mut w, &item_dbg);
            let hex = w.finish_hex();
            let item_name = match item {
                Item::Fn(f) => f.name.as_str(),
                Item::Impl(imp) => match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.as_str(),
                    _ => "impl",
                },
                _ => "item",
            };
            let bucket = taut_syntax::cache::bucket_slug(item_name, &format!("{}::{}", std_rel, item_name));
            return format!("std_{}__{}", bucket, &hex[..32]);
        }
    }

    let mut w = Sha256FmtWriter::new();
    let mut scoped_pkgs: Option<BTreeSet<u32>> = None;
    if let Some(vis) = prog.file_visibility.get(item_fid as usize)
        && env.user_pkg_sig_hashes.len() >= 2
    {
        // Multi-package transitive package-cone early cutoff: an item in package `P` only depends
        // on `user_global_hash` plus the canonical signature/public-interface digests of packages
        // transitively reachable from `P` via `file_visibility`. Because all package keys, file
        // paths, and visibility maps are canonicalized (no load-order `pkg_id`/`file_id`), shared
        // packages hit `fn_cache` across distinct entrypoints (`main.taut` vs `libkova.taut`)!
        let own_pkg = prog
            .file_packages
            .get(item_fid as usize)
            .copied()
            .unwrap_or(vis.own_pkg_id);
        let visible_pkgs = crate::pkg_digest::collect_visible_pkgs(own_pkg, &env.user_pkg_deps);
        let _ = writeln!(
            w,
            "item_pkg:{}:{}:sem={}:test={}",
            FN_VERIFY_CACHE_VERSION,
            env.user_global_hash,
            collect_semantic,
            item_is_test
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
        if let Some(ph) = env.user_pkg_sig_hashes.get(&own_pkg) {
            let _ = writeln!(w, "own_pkg_sig:{}:{}", own_canon, ph);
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
        crate::pkg_digest::write_canonical_visibility(&mut w, vis, &env.pkg_id_to_canon);
        if collect_semantic {
            // DEF-55: LSP semantic mode (`collect_semantic == true`) records cross-file `file_id`
            // spans/definitions across sibling & imported files; bind the key to the exact ordered
            // `file_id` table so semantic hits can NEVER return swapped `file_id`s across entrypoints,
            // while CLI `collect_semantic == false` retains full cross-entrypoint cache sharing.
            for (fid, path) in env.fid_canon.iter().enumerate() {
                let pid = prog.file_packages.get(fid).copied().unwrap_or(0);
                let _ = writeln!(w, "sem_fid:{}:{}:{}", fid, pid, path);
            }
        }
        scoped_pkgs = Some(visible_pkgs);
    } else {
        let _ = writeln!(
            w,
            "item:{}:{}:sem={}",
            FN_VERIFY_CACHE_VERSION, env.base_env_hash, collect_semantic
        );
        if !prog.target_filtered_files.is_empty() {
            let _ = writeln!(w, "target_cfg:{}", prog.target_cfg.fingerprint());
        }
        if let Some(vis) = prog.file_visibility.get(item_fid as usize) {
            let _ = writeln!(w, "vis:{:?}", vis);
        }
    }
    let mut roots = BTreeSet::new();
    collect_refs_item(item, &mut roots);
    let dep_pures = crate::pkg_digest::collect_transitive_pure_hashes_scoped(
        &roots,
        &env.pure_by_sym,
        &env.fn_sig_refs,
        scoped_pkgs.as_ref(),
    );
    for (cid, bh) in dep_pures {
        let _ = writeln!(w, "dep_pure:{}:{}", cid, bh);
    }
    match item {
        Item::Fn(f) => hash_verify_lean_inputs_for_fn(f, prog, &mut w),
        Item::Impl(imp) => {
            for m in &imp.methods {
                hash_verify_lean_inputs_for_fn(m, prog, &mut w);
            }
            // D-76: `impl Trait for Type {}` may aggregate same-package inherent `impl Type` methods
            // from any file in the same package; hash them so cross-file inherent edits invalidate cache!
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
                        if let Item::Impl(inh) = other
                            && inh.interface.is_none()
                            && prog
                                .file_packages
                                .get(inh.span.file_id as usize)
                                .copied()
                                .unwrap_or(0)
                                == imp_pkg
                            && matches!(&inh.target_ty, TypeExpr::Named { name, .. } if name == imp_head)
                        {
                            for m in &inh.methods {
                                if !provided.contains(m.name.as_str()) {
                                    let mdbg = format!("agg_inh:{:?}", m);
                                    if collect_semantic {
                                        write_node_id_agnostic_debug(&mut w, &mdbg);
                                    } else {
                                        write_node_and_file_id_agnostic_debug(&mut w, &mdbg);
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
        write_node_and_file_id_agnostic_debug(&mut w, &item_dbg);
    }
    let hex = w.finish_hex();
    format!("{}__{}", item_bucket_prefix(item, prog, &env.fid_canon), &hex[..32])
}


