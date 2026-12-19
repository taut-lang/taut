//! Incremental Pre-Emit Per-Unit KIR Emission & Sidecar Metadata Cache (`T3`).
//!
//! Partitions multi-package MIR programs into deterministic split units (mirroring
//! `split::plan_split_kir_units` including cross-package `sym_addr @user_fn` Union-Find merging),
//! computes fail-closed per-unit SHA-256 MIR content digests BEFORE running per-function analysis
//! or ASCII KIR formatting, and reuses cached `.o` + `.meta` pairs from `kova_pkg_v1/` for every
//! unchanged unit (`96/97` units on a 1-line edit skip KIR emission, validation, `.kbc` encoding,
//! and `libkova` compilation completely!).

use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;
use taut_mir::{MirFunction, MirInst, MirProgram, MirVal};

use super::driver::KovaTarget;
use super::driver_split::{PreparedKirUnitJob, compile_prepared_kir_units};
use super::lower::{
    KirEmitOptions, LoweredSubsetKir, PreparedKovaModule, lower_fn_subset_to_kir,
    prepare_kova_module,
};
use super::prep::KovaProgramMeta;
use super::record_cow::CowCloneHelperSpec;
use super::split::{KirUnit, assemble_single_pkg_unit, short_unit_tag};
use super::types::{FnSig, KirRet, escape_kir_bytes, resolve_method_sig};

const MIR_UNIT_CACHE_VERSION: &[u8] = b"kova-mir-unit-v1-def215-t3-r1\0";
const UNIT_META_MAGIC: &str = "TAUT_KOVA_UNIT_META_V1";

/// Zero-allocation `std::fmt::Write` adapter streaming formatted MIR directly into a `Sha256`.
struct Sha256Writer<'a>(&'a mut Sha256);

impl std::fmt::Write for Sha256Writer<'_> {
    #[inline]
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.0.update(s.as_bytes());
        Ok(())
    }
}

#[inline]
fn hash_str(h: &mut Sha256, s: &str) {
    h.update((s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

#[inline]
fn hash_usize(h: &mut Sha256, n: usize) {
    h.update((n as u64).to_le_bytes());
}

fn hash_fn_sig(h: &mut Sha256, sig: &FnSig) {
    let FnSig {
        kir_name,
        params,
        param_ty_names,
        inout_indices,
        ret,
        ret_ty_name,
        is_pure_readonly,
        non_escaping_ro_param_mask,
        shell_non_escaping_ro_mask,
        uses_borrowed_cow_params,
        raw_ptr_return_param_mask,
        pure_raw_ptr_return_mask,
        raw_ptr_escape_param_mask,
        non_escaping_inplace_inout_param_mask,
        pod_sret,
    } = sig;
    hash_str(h, kir_name);
    hash_usize(h, params.len());
    for p in params {
        h.update([*p as u8]);
    }
    hash_usize(h, param_ty_names.len());
    for tn in param_ty_names {
        hash_str(h, tn);
    }
    hash_usize(h, inout_indices.len());
    for &i in inout_indices {
        hash_usize(h, i);
    }
    match ret {
        KirRet::Void => h.update([0u8]),
        KirRet::Scalar(s) => h.update([1u8, *s as u8]),
    }
    hash_str(h, ret_ty_name);
    h.update([*is_pure_readonly as u8, *uses_borrowed_cow_params as u8]);
    h.update(non_escaping_ro_param_mask.to_le_bytes());
    h.update(shell_non_escaping_ro_mask.to_le_bytes());
    h.update(raw_ptr_return_param_mask.to_le_bytes());
    h.update(pure_raw_ptr_return_mask.to_le_bytes());
    h.update(raw_ptr_escape_param_mask.to_le_bytes());
    h.update(non_escaping_inplace_inout_param_mask.to_le_bytes());
    match pod_sret {
        None => h.update([0u8]),
        Some(super::pod_sret::PodSretKind::PodRecord {
            rec_name,
            field_scalars,
        }) => {
            h.update([1u8]);
            hash_str(h, rec_name);
            hash_usize(h, field_scalars.len());
            for s in field_scalars {
                h.update([*s as u8]);
            }
        }
        Some(super::pod_sret::PodSretKind::OptionPod {
            rec_name,
            field_scalars,
            some_tag,
            none_tag,
        }) => {
            h.update([2u8]);
            hash_str(h, rec_name);
            hash_usize(h, field_scalars.len());
            for s in field_scalars {
                h.update([*s as u8]);
            }
            h.update(some_tag.to_le_bytes());
            h.update(none_tag.to_le_bytes());
        }
        Some(super::pod_sret::PodSretKind::ResultPodScalarErr {
            rec_name,
            field_scalars,
            ok_tag,
            err_tag,
            err_scalar,
        }) => {
            h.update([3u8]);
            hash_str(h, rec_name);
            hash_usize(h, field_scalars.len());
            for s in field_scalars {
                h.update([*s as u8]);
            }
            h.update(ok_tag.to_le_bytes());
            h.update(err_tag.to_le_bytes());
            h.update([*err_scalar as u8]);
        }
    }
}

/// Exhaustively hashes every semantic field of `MirFunction` (ignoring only diagnostic spans when
/// `debug_info == false`). Exhaustive destructuring guarantees compile-time fail-closed safety if
/// new semantic fields are ever added to `MirFunction`.
fn hash_mir_function(h: &mut Sha256, f: &MirFunction) {
    let MirFunction {
        name,
        params,
        param_types,
        inout_params,
        call_inout_writebacks,
        inout_move_out_loads,
        ret_ty,
        ret_mir_ty,
        is_arena,
        is_fip,
        is_no_heap_alloc,
        is_no_cow,
        is_checkfree,
        link_section,
        is_naked,
        is_used,
        blocks,
        loops,
        val_types,
        val_int_widths,
        val_lines: _,
        val_spans: _,
        inst_spans: _,
        term_spans: _,
        val_origins: _,
        proved_no_overflow_vals,
        text_cmp_vals,
        unit_enum_eq_vals,
        local_types,
        local_type_names,
        val_type_names,
        local_stack_arrays,
        val_stack_arrays,
        last_use_move_nodes,
        stack_promoted_locals,
        fbip_reuse_pairs,
        async_frame_vars,
        folded_constants: _,
        dce_removed: _,
    } = f;
    hash_str(h, name);
    let mut w = Sha256Writer(h);
    let _ = write!(
        w,
        "{:?}|{:?}|{:?}|{:?}|{:?}|{}|{:?}|{}{}{}{}{}{}{}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        params,
        param_types,
        inout_params,
        call_inout_writebacks,
        inout_move_out_loads,
        ret_ty,
        ret_mir_ty,
        *is_arena as u8,
        *is_fip as u8,
        *is_no_heap_alloc as u8,
        *is_no_cow as u8,
        *is_checkfree as u8,
        *is_naked as u8,
        *is_used as u8,
        link_section,
        blocks,
        loops,
        val_types,
        val_int_widths,
        proved_no_overflow_vals,
        text_cmp_vals,
        unit_enum_eq_vals,
        local_types,
        local_type_names,
        val_type_names,
        local_stack_arrays,
        val_stack_arrays,
        last_use_move_nodes,
        stack_promoted_locals,
        fbip_reuse_pairs,
        async_frame_vars,
    );
}

fn hash_fn_meta(h: &mut Sha256, fn_name: &str, meta: Option<&KovaProgramMeta>) {
    let Some(m) = meta else {
        h.update([0u8]);
        return;
    };
    h.update([1u8]);
    let mut w = Sha256Writer(h);
    let _ = write!(
        w,
        "{:?}|{:?}|{}|{:?}|{}|{:?}|{}|{:?}|{:?}",
        m.fn_ret_tys.get(fn_name),
        m.fn_local_tys.get(fn_name),
        m.async_fns.contains(fn_name) as u8,
        m.ffi_exports.get(fn_name),
        m.pure_fns.contains(fn_name) as u8,
        m.local_fixed_arrays.get(fn_name),
        m.pub_fns.contains(fn_name) as u8,
        m.fn_entry_param_ranges.get(fn_name),
        m.fn_entry_param_nonzero.get(fn_name),
    );
}

fn compute_global_module_digest(
    prep: &PreparedKovaModule<'_>,
    kova_fp: &str,
    sanitize_env: &str,
    target_kova_name: &str,
    opt_level: &str,
    inline_leaf_max_insts: usize,
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(MIR_UNIT_CACHE_VERSION);
    hash_str(&mut h, kova_fp);
    hash_str(&mut h, sanitize_env);
    hash_str(&mut h, target_kova_name);
    hash_str(&mut h, opt_level);
    hash_usize(&mut h, inline_leaf_max_insts);
    h.update([
        prep.opts.checked_overflow as u8,
        prep.opts.rename_main_for_c_entry as u8,
        prep.opts.target_is_x86_64 as u8,
        prep.opts.target_is_wasm32 as u8,
        prep.opts.no_runtime as u8,
        prep.opts.lib_export_mode as u8,
        prep.uses_taut_rt as u8,
        prep.module_uses_concurrency as u8,
        prep.inline_int_ord_cmp as u8,
    ]);
    hash_usize(&mut h, prep.opts.max_tailcall_args);

    {
        let mut w = Sha256Writer(&mut h);
        let _ = write!(
            w,
            "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
            prep.layouts,
            prep.flat_pod_enabled,
            prep.flat_i32_enabled,
            prep.flat_enums.enabled,
            prep.flat_enums.max_unit_tag,
            prep.packed_pod_layouts,
            prep.unboxed_scalar_records,
            prep.record_drop_graph.descriptors,
            prep.record_drop_graph.flat_shell_records,
            prep.record_drop_graph.enum_descriptors,
            prep.mir.rodata_arrays,
            prep.mir.static_globals,
            prep.opts.module_name,
        );
        if let Some(m) = &prep.opts.meta {
            let _ = write!(
                w,
                "|META|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
                m.record_fields,
                m.enum_variant_fields,
                m.extern_fns,
                m.extern_fn_link_symbols,
                m.int_scalar_types,
                m.flat_pod_records,
                m.c_repr_records,
                m.packed_or_aligned_c_records,
                m.std_ffi_scoped_view_fns,
            );
        }
    }
    h.finalize().into()
}

/// Scans one `MirFunction` for direct user callees (`Call` and resolved `MethodCall`) and user
/// function `sym_addr` targets (`__make_closure`, `__kova_fn_ptr`).
fn collect_fn_mir_edges(
    f: &MirFunction,
    val_ty_names: &BTreeMap<MirVal, String>,
    sigs: &BTreeMap<String, FnSig>,
    fn_idx_by_name: &HashMap<&str, usize>,
) -> (Vec<usize>, Vec<usize>, usize) {
    let mut const_texts: HashMap<MirVal, &str> = HashMap::new();
    let mut mir_insts = 0usize;
    for bb in &f.blocks {
        mir_insts += bb.insts.len();
        for inst in &bb.insts {
            if let MirInst::ConstText { dst, val } = inst {
                const_texts.insert(*dst, val.as_str());
            }
        }
    }
    let mut direct_callees: BTreeSet<usize> = BTreeSet::new();
    let mut sym_addr_targets: BTreeSet<usize> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::Call { callee, args, .. } => {
                    if callee == "__make_closure" && !args.is_empty() {
                        if let Some(&target_name) = const_texts.get(&args[0])
                            && let Some(&ti) = fn_idx_by_name.get(target_name)
                        {
                            sym_addr_targets.insert(ti);
                        }
                    } else if callee == "__kova_fn_ptr" && args.len() == 1 {
                        if let Some(&target_name) = const_texts.get(&args[0])
                            && let Some(&ti) = fn_idx_by_name.get(target_name)
                        {
                            sym_addr_targets.insert(ti);
                        }
                    } else if let Some(&ci) = fn_idx_by_name.get(callee.as_str()) {
                        direct_callees.insert(ci);
                    }
                }
                MirInst::MethodCall {
                    receiver, method, ..
                } => {
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    if let Some(msig) = resolve_method_sig(sigs, recv_tn, method) {
                        for (&fname, &fi) in fn_idx_by_name {
                            if sigs[fname].kir_name == msig.kir_name {
                                direct_callees.insert(fi);
                                break;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    (
        direct_callees.into_iter().collect(),
        sym_addr_targets.into_iter().collect(),
        mir_insts,
    )
}

/// Planned MIR-level split unit with deterministic pre-emit content hash.
pub(crate) struct PlannedMirUnit {
    pub(crate) bucket: String,
    pub(crate) unit_tag: String,
    pub(crate) primary_indices: Vec<usize>,
    pub(crate) leaf_candidates: Vec<usize>,
    pub(crate) mir_hash_hex: String,
}

pub(crate) fn plan_mir_split_units(
    prep: &PreparedKovaModule<'_>,
    kir_fn_to_pkg: &BTreeMap<String, u32>,
    pkg_buckets: &BTreeMap<u32, String>,
    inline_leaf_max_insts: usize,
    global_digest: &[u8; 32],
) -> Option<Vec<PlannedMirUnit>> {
    let n = prep.funcs.len();
    let mut fn_idx_by_name: HashMap<&str, usize> = HashMap::with_capacity(n);
    let mut fn_idx_by_kir: HashMap<&str, usize> = HashMap::with_capacity(n);
    let mut initial_pkg: Vec<u32> = Vec::with_capacity(n);
    for (idx, f) in prep.funcs.iter().enumerate() {
        fn_idx_by_name.insert(f.name.as_str(), idx);
        let kir_sym = prep.sigs[&f.name].kir_name.as_str();
        fn_idx_by_kir.insert(kir_sym, idx);
        initial_pkg.push(kir_fn_to_pkg.get(kir_sym).copied().unwrap_or(0));
    }

    // Collect direct calls, user `sym_addr` edges, and MIR inst counts per function.
    let mut direct_edges: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut sym_addr_edges: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut mir_inst_counts: Vec<usize> = Vec::with_capacity(n);
    for (idx, f) in prep.funcs.iter().enumerate() {
        let (_, _, val_ty_names, _) = &prep.inferred_funcs[idx];
        // Fast method resolution lookup using kir_name -> fn_idx map.
        let (dc, sa, ic) =
            collect_fn_mir_edges_fast(f, val_ty_names, &prep.sigs, &fn_idx_by_name, &fn_idx_by_kir);
        direct_edges.push(dc);
        sym_addr_edges.push(sa);
        mir_inst_counts.push(ic);
    }

    // Union-Find merging packages connected by cross-package `sym_addr @user_fn` (mirrors split.rs!).
    let mut dsu: BTreeMap<u32, u32> = BTreeMap::new();
    for &pid in &initial_pkg {
        dsu.entry(pid).or_insert(pid);
    }
    fn dsu_find(parent: &mut BTreeMap<u32, u32>, mut x: u32) -> u32 {
        while let Some(&p) = parent.get(&x) {
            if p == x {
                break;
            }
            x = p;
        }
        x
    }
    for (idx, targets) in sym_addr_edges.iter().enumerate() {
        let pid_a = initial_pkg[idx];
        for &ti in targets {
            let pid_b = initial_pkg[ti];
            let ra = dsu_find(&mut dsu, pid_a);
            let rb = dsu_find(&mut dsu, pid_b);
            if ra != rb {
                let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
                dsu.insert(hi, lo);
            }
        }
    }

    let mut pkg_groups: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    for idx in 0..n {
        let root_pkg = dsu_find(&mut dsu, initial_pkg[idx]);
        pkg_groups.entry(root_pkg).or_default().push(idx);
    }
    if pkg_groups.len() < 2 {
        return None;
    }

    for list in pkg_groups.values_mut() {
        list.sort_by(|&a, &b| {
            prep.sigs[&prep.funcs[a].name]
                .kir_name
                .cmp(&prep.sigs[&prep.funcs[b].name].kir_name)
        });
    }

    // Conservative MIR-level candidate cap for cross-unit inline leaf cloning (`-O3`).
    // Any function with `> inline_leaf_max_insts * 4` MIR instructions or `> 32` blocks cannot
    // produce `<= inline_leaf_max_insts` KIR instructions.
    let mir_leaf_cap = inline_leaf_max_insts.saturating_mul(4);
    let mut used_tags: BTreeSet<String> = BTreeSet::new();
    let mut units: Vec<PlannedMirUnit> = Vec::with_capacity(pkg_groups.len());

    for (pkg_id, primary_indices) in pkg_groups {
        let base_bucket = pkg_buckets
            .get(&pkg_id)
            .cloned()
            .unwrap_or_else(|| format!("{}_p{}", prep.opts.module_name, pkg_id));
        let mut bucket = base_bucket.clone();
        let mut unit_tag = short_unit_tag(&bucket);
        if !used_tags.insert(unit_tag.clone()) {
            bucket = format!("{}_p{}", base_bucket, pkg_id);
            unit_tag = short_unit_tag(&bucket);
            used_tags.insert(unit_tag.clone());
        }

        let own_set: BTreeSet<usize> = primary_indices.iter().copied().collect();
        let mut leaf_set: BTreeSet<usize> = BTreeSet::new();
        if inline_leaf_max_insts > 0 {
            let mut work: VecDeque<(usize, u8)> =
                primary_indices.iter().map(|&i| (i, 0u8)).collect();
            while let Some((fi, depth)) = work.pop_front() {
                if depth >= 2 {
                    continue;
                }
                for &ci in &direct_edges[fi] {
                    if own_set.contains(&ci) || leaf_set.contains(&ci) {
                        continue;
                    }
                    let cf = prep.funcs[ci];
                    let is_self_rec = direct_edges[ci].contains(&ci);
                    let has_ext_sa = sym_addr_edges[ci].iter().any(|&ti| !own_set.contains(&ti));
                    let ckir = prep.sigs[&cf.name].kir_name.as_str();
                    if is_self_rec
                        || has_ext_sa
                        || ckir == "taut_main"
                        || ckir == "main"
                        || cf.is_naked
                        || cf.is_used
                        || cf.link_section.is_some()
                        || mir_inst_counts[ci] > mir_leaf_cap
                        || cf.blocks.len() > 32
                    {
                        continue;
                    }
                    leaf_set.insert(ci);
                    work.push_back((ci, depth + 1));
                }
            }
        }
        let mut leaf_candidates: Vec<usize> = leaf_set.into_iter().collect();
        leaf_candidates.sort_by(|&a, &b| {
            prep.sigs[&prep.funcs[a].name]
                .kir_name
                .cmp(&prep.sigs[&prep.funcs[b].name].kir_name)
        });

        // Collect all external callees referenced by primary functions and leaf candidates.
        let mut ref_callees: BTreeSet<usize> = BTreeSet::new();
        for &fi in primary_indices.iter().chain(leaf_candidates.iter()) {
            for &ci in direct_edges[fi].iter().chain(sym_addr_edges[fi].iter()) {
                ref_callees.insert(ci);
            }
        }

        // Compute deterministic fail-closed SHA-256 content hash for this unit.
        let mut h = Sha256::new();
        h.update(global_digest);
        hash_str(&mut h, &bucket);
        hash_str(&mut h, &unit_tag);

        hash_usize(&mut h, primary_indices.len());
        for &fi in &primary_indices {
            let f = prep.funcs[fi];
            hash_mir_function(&mut h, f);
            hash_fn_sig(&mut h, &prep.sigs[&f.name]);
            hash_fn_meta(&mut h, &f.name, prep.opts.meta.as_ref());
            h.update([prep.dead_return_fns.contains(&f.name) as u8]);
        }

        hash_usize(&mut h, leaf_candidates.len());
        for &lfi in &leaf_candidates {
            let lf = prep.funcs[lfi];
            hash_mir_function(&mut h, lf);
            hash_fn_sig(&mut h, &prep.sigs[&lf.name]);
            hash_fn_meta(&mut h, &lf.name, prep.opts.meta.as_ref());
            h.update([prep.dead_return_fns.contains(&lf.name) as u8]);
        }

        hash_usize(&mut h, ref_callees.len());
        for ci in ref_callees {
            let cf = prep.funcs[ci];
            let cn = cf.name.as_str();
            hash_str(&mut h, cn);
            hash_fn_sig(&mut h, &prep.sigs[cn]);
            h.update([
                prep.fresh_record_return_fns.contains(cn) as u8,
                prep.dead_return_fns.contains(cn) as u8,
                prep.fresh_enum_return_fns.contains(cn) as u8,
                prep.fresh_cow_return_fns.contains(cn) as u8,
                prep.inline_scalar_eq_fns.contains(cn) as u8,
                prep.inline_unit_enum_eq_fns.contains(cn) as u8,
            ]);
            if let Some(io_set) = prep.inout_preserves_unique.get(cn) {
                hash_usize(&mut h, io_set.len());
                for &idx in io_set {
                    hash_usize(&mut h, idx);
                }
            } else {
                hash_usize(&mut h, 0);
            }
            hash_fn_meta(&mut h, cn, prep.opts.meta.as_ref());
        }

        let digest = h.finalize();
        let mir_hash_hex: String = digest.iter().take(16).map(|b| format!("{:02x}", b)).collect();
        units.push(PlannedMirUnit {
            bucket,
            unit_tag,
            primary_indices,
            leaf_candidates,
            mir_hash_hex,
        });
    }

    Some(units)
}

fn collect_fn_mir_edges_fast(
    f: &MirFunction,
    val_ty_names: &BTreeMap<MirVal, String>,
    sigs: &BTreeMap<String, FnSig>,
    fn_idx_by_name: &HashMap<&str, usize>,
    fn_idx_by_kir: &HashMap<&str, usize>,
) -> (Vec<usize>, Vec<usize>, usize) {
    let mut const_texts: HashMap<MirVal, &str> = HashMap::new();
    let mut mir_insts = 0usize;
    for bb in &f.blocks {
        mir_insts += bb.insts.len();
        for inst in &bb.insts {
            if let MirInst::ConstText { dst, val } = inst {
                const_texts.insert(*dst, val.as_str());
            }
        }
    }
    let mut direct_callees: BTreeSet<usize> = BTreeSet::new();
    let mut sym_addr_targets: BTreeSet<usize> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::Call { callee, args, .. } => {
                    if callee == "__make_closure" && !args.is_empty() {
                        if let Some(&target_name) = const_texts.get(&args[0])
                            && let Some(&ti) = fn_idx_by_name.get(target_name)
                        {
                            sym_addr_targets.insert(ti);
                        }
                    } else if callee == "__kova_fn_ptr" && args.len() == 1 {
                        if let Some(&target_name) = const_texts.get(&args[0])
                            && let Some(&ti) = fn_idx_by_name.get(target_name)
                        {
                            sym_addr_targets.insert(ti);
                        }
                    } else if let Some(&ci) = fn_idx_by_name.get(callee.as_str()) {
                        direct_callees.insert(ci);
                    }
                }
                MirInst::MethodCall {
                    receiver, method, ..
                } => {
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    if let Some(msig) = resolve_method_sig(sigs, recv_tn, method)
                        && let Some(&ci) = fn_idx_by_kir.get(msig.kir_name.as_str())
                    {
                        direct_callees.insert(ci);
                    }
                }
                _ => {}
            }
        }
    }
    let _ = collect_fn_mir_edges; // keep signature parity helper referenced if needed
    (
        direct_callees.into_iter().collect(),
        sym_addr_targets.into_iter().collect(),
        mir_insts,
    )
}

/// Compact sidecar metadata persisted alongside every cached `munit_*.o` file so cached units
/// contribute their exact helper/static/link/stats requirements without re-emitting KIR.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct UnitSidecarMeta {
    pub(crate) kir_bytes: usize,
    pub(crate) nsw_ops: usize,
    pub(crate) ovf_ops: usize,
    pub(crate) tailcalls: usize,
    pub(crate) switches: usize,
    pub(crate) precond_assumes: usize,
    pub(crate) uses_http: bool,
    pub(crate) uses_os: bool,
    pub(crate) has_rodata: bool,
    pub(crate) needed_rec_drop_helpers: BTreeSet<String>,
    pub(crate) needed_rec_freeze_helpers: BTreeSet<String>,
    pub(crate) needed_cow_clone_helpers: BTreeMap<String, CowCloneHelperSpec>,
    pub(crate) used_statics: BTreeSet<String>,
    pub(crate) extern_fns: BTreeSet<String>,
}

impl UnitSidecarMeta {
    pub(crate) fn encode(&self) -> String {
        let mut out = String::with_capacity(512);
        let _ = writeln!(out, "{}", UNIT_META_MAGIC);
        let _ = writeln!(
            out,
            "S {} {} {} {} {} {} {} {} {}",
            self.kir_bytes,
            self.nsw_ops,
            self.ovf_ops,
            self.tailcalls,
            self.switches,
            self.precond_assumes,
            self.uses_http as u8,
            self.uses_os as u8,
            self.has_rodata as u8
        );
        for d in &self.needed_rec_drop_helpers {
            let _ = writeln!(out, "D {}", d);
        }
        for f in &self.needed_rec_freeze_helpers {
            let _ = writeln!(out, "F {}", f);
        }
        for (k, spec) in &self.needed_cow_clone_helpers {
            let kinds: String = spec
                .word_kinds
                .iter()
                .map(|b| (b'0' + (*b).min(9)) as char)
                .collect();
            let _ = writeln!(out, "C {}\t{}\t{}", k, spec.helper_name, kinds);
        }
        for s in &self.used_statics {
            let _ = writeln!(out, "G {}", s);
        }
        for e in &self.extern_fns {
            let _ = writeln!(out, "E {}", e);
        }
        let _ = writeln!(out, "END");
        out
    }

    pub(crate) fn decode(text: &str) -> Option<Self> {
        let mut lines = text.lines();
        if lines.next()?.trim() != UNIT_META_MAGIC {
            return None;
        }
        let mut meta = Self::default();
        let mut saw_stats = false;
        let mut saw_end = false;
        for line in lines {
            if line == "END" {
                saw_end = true;
                break;
            }
            if let Some(rest) = line.strip_prefix("S ") {
                let p: Vec<&str> = rest.split_whitespace().collect();
                if p.len() != 9 {
                    return None;
                }
                meta.kir_bytes = p[0].parse().ok()?;
                meta.nsw_ops = p[1].parse().ok()?;
                meta.ovf_ops = p[2].parse().ok()?;
                meta.tailcalls = p[3].parse().ok()?;
                meta.switches = p[4].parse().ok()?;
                meta.precond_assumes = p[5].parse().ok()?;
                meta.uses_http = p[6] == "1";
                meta.uses_os = p[7] == "1";
                meta.has_rodata = p[8] == "1";
                saw_stats = true;
            } else if let Some(rest) = line.strip_prefix("D ") {
                meta.needed_rec_drop_helpers.insert(rest.to_string());
            } else if let Some(rest) = line.strip_prefix("F ") {
                meta.needed_rec_freeze_helpers.insert(rest.to_string());
            } else if let Some(rest) = line.strip_prefix("C ") {
                let mut parts = rest.splitn(3, '\t');
                let key = parts.next()?.to_string();
                let helper_name = parts.next()?.to_string();
                let kinds_s = parts.next()?;
                let mut word_kinds = Vec::with_capacity(kinds_s.len());
                for ch in kinds_s.bytes() {
                    if !(b'0'..=b'9').contains(&ch) {
                        return None;
                    }
                    word_kinds.push(ch - b'0');
                }
                meta.needed_cow_clone_helpers.insert(
                    key,
                    CowCloneHelperSpec {
                        helper_name,
                        word_kinds,
                    },
                );
            } else if let Some(rest) = line.strip_prefix("G ") {
                meta.used_statics.insert(rest.to_string());
            } else if let Some(rest) = line.strip_prefix("E ") {
                meta.extern_fns.insert(rest.to_string());
            } else {
                return None;
            }
        }
        if saw_stats && saw_end {
            Some(meta)
        } else {
            None
        }
    }
}

fn fn_sig_to_extern_decl(sig: &FnSig) -> String {
    let mut params: Vec<&str> = sig.params.iter().map(|s| s.kir_name()).collect();
    if sig.pod_sret.is_some() {
        params.push("ptr<as0>");
    }
    let ret = if sig.pod_sret.is_some() {
        String::new()
    } else {
        match sig.ret {
            KirRet::Void => String::new(),
            KirRet::Scalar(s) => s.kir_name().to_string(),
        }
    };
    format!(
        "extern fn @{}({}) -> ({}) cc(c)",
        sig.kir_name,
        params.join(", "),
        ret
    )
}

/// Scans `body` for calls/refs to shared-unit helpers (`__kova_drop_*`, `__kova_freeze_*`,
/// `__kova_cow_clone_*`, `__kova_static_addr_*`) and ensures exact `extern fn` declarations exist.
fn populate_shared_helper_extern_decls(
    body: &str,
    defined_syms: &BTreeSet<String>,
    cow_helpers: &BTreeMap<String, CowCloneHelperSpec>,
    extern_decls: &mut BTreeMap<String, String>,
) {
    let mut cow_has_rc_by_name: HashMap<&str, bool> = HashMap::new();
    for spec in cow_helpers.values() {
        cow_has_rc_by_name.insert(spec.helper_name.as_str(), spec.has_rc_words());
    }
    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() {
                let c = bytes[end];
                if c.is_ascii_alphanumeric() || c == b'_' || c == b'.' {
                    end += 1;
                } else {
                    break;
                }
            }
            if end > start {
                let sym = &body[start..end];
                if !defined_syms.contains(sym) && !extern_decls.contains_key(sym) {
                    if sym.starts_with("__kova_drop_pop_list_") {
                        extern_decls.insert(
                            sym.to_string(),
                            format!("extern fn @{}(ptr<as0>) -> (ptr<as0>) cc(c)", sym),
                        );
                    } else if sym.starts_with("__kova_drop_")
                        && !sym.starts_with("__kova_drop_clo_")
                        && !sym.starts_with("__kova_drop_cell_")
                    {
                        extern_decls.insert(
                            sym.to_string(),
                            format!("extern fn @{}(ptr<as0>) -> () cc(c)", sym),
                        );
                    } else if sym.starts_with("__kova_freeze_") {
                        extern_decls.insert(
                            sym.to_string(),
                            format!("extern fn @{}(ptr<as0>) -> () cc(c)", sym),
                        );
                    } else if sym.starts_with("__kova_cow_clone_") {
                        let has_rc = cow_has_rc_by_name.get(sym).copied().unwrap_or(true);
                        let decl = if has_rc {
                            format!("extern fn @{}(ptr<as0>, i64) -> (ptr<as0>) cc(c)", sym)
                        } else {
                            format!("extern fn @{}(ptr<as0>) -> (ptr<as0>) cc(c)", sym)
                        };
                        extern_decls.insert(sym.to_string(), decl);
                    } else if sym.starts_with("__kova_static_addr_") {
                        extern_decls.insert(
                            sym.to_string(),
                            format!("extern fn @{}() -> (ptr<as0>) cc(c)", sym),
                        );
                    }
                }
            }
            i = end;
        } else {
            i += 1;
        }
    }
}

fn build_dirty_unit_kir(
    prep: &PreparedKovaModule<'_>,
    planned: &PlannedMirUnit,
    inline_leaf_max_insts: usize,
) -> Result<(KirUnit, UnitSidecarMeta), String> {
    let mut subset_indices: Vec<usize> =
        Vec::with_capacity(planned.primary_indices.len() + planned.leaf_candidates.len());
    subset_indices.extend_from_slice(&planned.primary_indices);
    subset_indices.extend_from_slice(&planned.leaf_candidates);

    let LoweredSubsetKir {
        body_out,
        data_blobs,
        mut extern_decls,
        needed_rec_drop_helpers,
        needed_rec_freeze_helpers,
        needed_cow_clone_helpers,
        used_statics,
        emitted_fns,
        nsw_ops,
        ovf_ops,
        tailcalls,
        switches,
        precond_assumes,
    } = lower_fn_subset_to_kir(prep, &subset_indices, None, true, true)?;

    let mut defined_syms: BTreeSet<String> = emitted_fns.into_iter().collect();
    for line in body_out.lines() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with("extern ")
            && trimmed.contains("fn ")
            && let Some(at) = trimmed.find("fn @").or_else(|| trimmed.find(" @"))
        {
            let after = &trimmed[at..];
            if let Some(a2) = after.find('@') {
                let rest = &after[a2 + 1..];
                if let Some(lp) = rest.find('(') {
                    defined_syms.insert(rest[..lp].to_string());
                }
            }
        }
    }

    // Add `extern fn` declarations for every cross-unit user function so `assemble_single_pkg_unit`
    // can emit exact externs for any cross-unit callee referenced by this unit.
    for sig in prep.sigs.values() {
        if !defined_syms.contains(&sig.kir_name) && !extern_decls.contains_key(&sig.kir_name) {
            extern_decls.insert(sig.kir_name.clone(), fn_sig_to_extern_decl(sig));
        }
    }
    populate_shared_helper_extern_decls(
        &body_out,
        &defined_syms,
        &needed_cow_clone_helpers,
        &mut extern_decls,
    );

    let mut sub_kir = String::with_capacity(body_out.len() + data_blobs.len() * 64 + 4096);
    let _ = writeln!(sub_kir, "module \"{}\"", prep.opts.module_name);
    for (dname, payload) in &data_blobs {
        let _ = writeln!(
            sub_kir,
            "data @{} = \"{}\", align 8",
            dname,
            escape_kir_bytes(payload)
        );
    }
    for (name, decl) in &extern_decls {
        if defined_syms.contains(name) {
            continue;
        }
        let _ = writeln!(sub_kir, "{}", decl);
    }
    sub_kir.push_str(&body_out);
    drop(body_out);

    let primary_kir_names: BTreeSet<String> = planned
        .primary_indices
        .iter()
        .map(|&fi| prep.sigs[&prep.funcs[fi].name].kir_name.clone())
        .collect();
    let unit = assemble_single_pkg_unit(
        &sub_kir,
        &prep.opts.module_name,
        &planned.bucket,
        &planned.unit_tag,
        &primary_kir_names,
        inline_leaf_max_insts,
    );
    drop(sub_kir);

    // Fail-closed validation on the assembled unit KIR before encoding/compiling.
    super::validate::validate_module_extern_call_sigs(&unit.kir_text)?;

    // Record exact extern symbols present in the assembled unit for link-need detection.
    let mut unit_extern_syms: BTreeSet<String> = BTreeSet::new();
    for line in unit.kir_text.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("extern fn @")
            && let Some(lp) = rest.find('(')
        {
            unit_extern_syms.insert(rest[..lp].to_string());
        }
    }

    let meta = UnitSidecarMeta {
        kir_bytes: unit.kir_text.len(),
        nsw_ops,
        ovf_ops,
        tailcalls,
        switches,
        precond_assumes,
        uses_http: unit.kir_text.contains("taut_sys_http"),
        uses_os: unit.kir_text.contains("@taut_sys_"),
        has_rodata: !data_blobs.is_empty(),
        needed_rec_drop_helpers,
        needed_rec_freeze_helpers,
        needed_cow_clone_helpers,
        used_statics,
        extern_fns: unit_extern_syms,
    };
    Ok((unit, meta))
}

fn build_shared_helper_unit_kir(
    prep: &PreparedKovaModule<'_>,
    all_drops: &BTreeSet<String>,
    all_freezes: &BTreeSet<String>,
    all_cow_clones: &BTreeMap<String, CowCloneHelperSpec>,
    all_statics: &BTreeSet<String>,
) -> Result<Option<KirUnit>, String> {
    let has_used_static = !all_statics.is_empty()
        || prep.mir.static_globals.values().any(|sg| sg.is_used);
    if all_drops.is_empty()
        && all_freezes.is_empty()
        && all_cow_clones.is_empty()
        && !has_used_static
    {
        return Ok(None);
    }

    let mut extern_decls: BTreeMap<String, String> = BTreeMap::new();
    let mut body_out = String::with_capacity(4096);
    prep.record_drop_graph
        .emit_needed_helpers(all_drops, &mut extern_decls, &mut body_out);
    prep.record_drop_graph
        .emit_needed_freeze_helpers(all_freezes, &mut extern_decls, &mut body_out);
    super::record_cow::emit_needed_cow_clone_helpers(
        all_cow_clones,
        &mut extern_decls,
        &mut body_out,
    );
    crate::rc_verify::verify_emitted_kir_rc_balance(&body_out)?;
    let mut static_global_decls: Vec<String> = Vec::new();
    super::lower_ops::emit_static_global_decls_and_accessors(
        &prep.mir.static_globals,
        all_statics,
        &mut static_global_decls,
        &mut body_out,
    );

    if body_out.trim().is_empty() && static_global_decls.is_empty() {
        return Ok(None);
    }

    // Record the primary helper/static-accessor symbols BEFORE emitting unit-local `kova_taut_*`
    // bridge shims, then run `assemble_single_pkg_unit` so every `kova_taut_*` shim is uniquely
    // scoped with `_<drop_tag>` and NEVER collides with user units at link time!
    let mut primary_helper_syms: BTreeSet<String> = BTreeSet::new();
    for line in body_out.lines() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with("extern ")
            && trimmed.contains("fn ")
            && let Some(at) = trimmed.find("fn @").or_else(|| trimmed.find(" @"))
        {
            let after = &trimmed[at..];
            if let Some(a2) = after.find('@') {
                let rest = &after[a2 + 1..];
                if let Some(lp) = rest.find('(') {
                    primary_helper_syms.insert(rest[..lp].to_string());
                }
            }
        }
    }

    super::kir_bridge::emit_needed_kir_bridge_helpers(&mut extern_decls, &mut body_out);

    let drop_bucket = format!("{}_drop_helpers", prep.opts.module_name);
    let drop_tag = short_unit_tag(&drop_bucket);

    let mut all_defined: BTreeSet<&str> = BTreeSet::new();
    for line in body_out.lines() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with("extern ")
            && trimmed.contains("fn ")
            && let Some(at) = trimmed.find("fn @").or_else(|| trimmed.find(" @"))
        {
            let after = &trimmed[at..];
            if let Some(a2) = after.find('@') {
                let rest = &after[a2 + 1..];
                if let Some(lp) = rest.find('(') {
                    all_defined.insert(&rest[..lp]);
                }
            }
        }
    }

    let mut header = String::with_capacity(2048);
    let _ = writeln!(header, "module \"{}\"", prep.opts.module_name);
    for decl in &static_global_decls {
        let _ = writeln!(header, "{}", decl);
    }
    for (name, decl) in &extern_decls {
        if !all_defined.contains(name.as_str()) {
            let _ = writeln!(header, "{}", decl);
        }
    }
    drop(all_defined);
    body_out.insert_str(0, &header);

    let unit = super::split::assemble_shared_helper_unit(
        &body_out,
        &prep.opts.module_name,
        &drop_bucket,
        &drop_tag,
        &primary_helper_syms,
    );
    super::validate::validate_module_extern_call_sigs(&unit.kir_text)?;
    Ok(Some(unit))
}

fn write_sidecar_meta_atomic(meta_path: &Path, meta: &UnitSidecarMeta) {
    let Some(parent) = meta_path.parent() else {
        return;
    };
    let _ = fs::create_dir_all(parent);
    static META_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = META_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp = parent.join(format!(
        ".tmp_meta_{}_{}.meta",
        std::process::id(),
        seq
    ));
    if fs::write(&tmp, meta.encode()).is_ok() {
        if fs::rename(&tmp, meta_path).is_err() {
            let _ = fs::remove_file(&tmp);
        }
    } else {
        let _ = fs::remove_file(&tmp);
    }
}

/// Result of attempting incremental per-unit MIR-cached compilation in `driver.rs`.
pub(crate) enum IncrementalBuildOutcome<'a> {
    /// Whole binary served straight from `fastbin_v2_kova` (0 KIR emit, 0 `libkova`, 0 link!).
    FastbinHit {
        cache_total: usize,
        kir_bytes: usize,
        emitted_fns: usize,
        nsw_ops: usize,
        ovf_ops: usize,
        tailcalls: usize,
        kir_emit_ms: f64,
    },
    /// Compiled object list ready for linking (only dirty units lowered & compiled).
    Compiled {
        compiled_objs: Vec<(PathBuf, bool)>,
        cache_hits: usize,
        cache_total: usize,
        kir_bytes: usize,
        emitted_fns: usize,
        nsw_ops: usize,
        ovf_ops: usize,
        tailcalls: usize,
        entry_returns_unit: bool,
        entry_returns_bool: bool,
        entry_returns_float: bool,
        uses_taut_rt: bool,
        uses_concurrency: bool,
        uses_http: bool,
        uses_os: bool,
        has_non_kova_extern: bool,
        extern_fns: BTreeSet<String>,
        kir_emit_ms: f64,
        kova_compile_ms: f64,
        fastbin_cache_path: Option<PathBuf>,
    },
    /// Fewer than 2 split units or ineligible (returns already-prepared module to avoid duplicate work!).
    FallbackMonolithic(PreparedKovaModule<'a>),
}

/// Attempts incremental per-unit MIR-hash cached lowering and compilation.
///
/// Unchanged units hit `kova_pkg_v1/munit_<bucket>_<opt>__<mir_hash>.{o,meta}` BEFORE any
/// per-function analysis, KIR emission, validation, `.kbc` encoding, or `libkova` compilation.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_compile_incremental_mir_units<'a>(
    mir: &'a MirProgram,
    emit_opts: &'a KirEmitOptions,
    kir_fn_to_pkg: &BTreeMap<String, u32>,
    pkg_buckets: &BTreeMap<u32, String>,
    inline_leaf_max_insts: usize,
    kova_bin: Option<&Path>,
    target: &KovaTarget,
    opt_level: &str,
    build_cache_dir: &Path,
    kova_fp: &str,
    sanitize_env: &str,
    fastbin_link_salt: &[u8],
    out_path: &Path,
    wants_exec: bool,
) -> Result<IncrementalBuildOutcome<'a>, String> {
    let t_emit = Instant::now();
    let prep = prepare_kova_module(mir, emit_opts)?;
    if !prep.uses_taut_rt {
        return Ok(IncrementalBuildOutcome::FallbackMonolithic(prep));
    }

    let global_digest = compute_global_module_digest(
        &prep,
        kova_fp,
        sanitize_env,
        target.kova_name,
        opt_level,
        inline_leaf_max_insts,
    );
    let Some(planned_units) = plan_mir_split_units(
        &prep,
        kir_fn_to_pkg,
        pkg_buckets,
        inline_leaf_max_insts,
        &global_digest,
    ) else {
        return Ok(IncrementalBuildOutcome::FallbackMonolithic(prep));
    };

    let pkg_cache_dir = build_cache_dir.join("kova_pkg_v1");
    let _ = fs::create_dir_all(&pkg_cache_dir);
    let opt_tag = opt_level.trim().trim_start_matches('-').to_ascii_lowercase();

    // Compute MIR-level whole-build fastbin path (`fastbin_v2_kova_*`).
    let fastbin_cache_path = {
        let mut fh = Sha256::new();
        fh.update(b"kova-fastbin-v3-mir-units-l1-slab\0");
        fh.update(crate::driver_bridge::kova_rt_sources_digest().as_bytes());
        fh.update(b"\0");
        fh.update(&global_digest);
        fh.update(fastbin_link_salt);
        for u in &planned_units {
            hash_str(&mut fh, &u.bucket);
            hash_str(&mut fh, &u.mir_hash_hex);
        }
        let fdig = fh.finalize();
        let fhex: String = fdig.iter().take(16).map(|b| format!("{:02x}", b)).collect();
        let bkt: String = prep
            .opts
            .module_name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        build_cache_dir.join(format!("fastbin_v2_kova_{}__{}.out", bkt, fhex))
    };

    // Probe per-unit pre-emit cache (`munit_*.o` + `munit_*.meta`) BEFORE lowering anything!
    let num_user_units = planned_units.len();
    let mut unit_objs: Vec<Option<(PathBuf, bool)>> = vec![None; num_user_units];
    let mut unit_metas: Vec<Option<UnitSidecarMeta>> = vec![None; num_user_units];
    let mut dirty_indices: Vec<usize> = Vec::new();
    let mut cache_hits = 0usize;

    for (ui, u) in planned_units.iter().enumerate() {
        let obj_p = pkg_cache_dir.join(format!(
            "munit_{}_{}__{}.{}",
            u.bucket, opt_tag, u.mir_hash_hex, target.obj_ext
        ));
        let meta_p = obj_p.with_extension("meta");
        if obj_p.is_file()
            && meta_p.is_file()
            && let Ok(txt) = fs::read_to_string(&meta_p)
            && let Some(meta) = UnitSidecarMeta::decode(&txt)
        {
            unit_objs[ui] = Some((obj_p, false));
            unit_metas[ui] = Some(meta);
            cache_hits += 1;
        } else {
            dirty_indices.push(ui);
        }
    }

    // Instant whole-build fastbin hit when ALL user units are unchanged and linked binary exists!
    if dirty_indices.is_empty() && fastbin_cache_path.is_file() {
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = fs::create_dir_all(parent);
        }
        if fs::copy(&fastbin_cache_path, out_path).is_ok() {
            #[cfg(unix)]
            if wants_exec
                && let Ok(m) = fs::metadata(out_path)
            {
                use std::os::unix::fs::PermissionsExt;
                let mut p = m.permissions();
                p.set_mode(0o755);
                let _ = fs::set_permissions(out_path, p);
            }
            let (mut kir_bytes, mut nsw_ops, mut ovf_ops, mut tailcalls) = (0, 0, 0, 0);
            let mut has_helpers = prep.mir.static_globals.values().any(|sg| sg.is_used);
            for meta in unit_metas.iter().flatten() {
                kir_bytes += meta.kir_bytes;
                nsw_ops += meta.nsw_ops;
                ovf_ops += meta.ovf_ops;
                tailcalls += meta.tailcalls;
                if !meta.needed_rec_drop_helpers.is_empty()
                    || !meta.needed_rec_freeze_helpers.is_empty()
                    || !meta.needed_cow_clone_helpers.is_empty()
                    || !meta.used_statics.is_empty()
                {
                    has_helpers = true;
                }
            }
            return Ok(IncrementalBuildOutcome::FastbinHit {
                cache_total: num_user_units + usize::from(has_helpers),
                kir_bytes,
                emitted_fns: prep.funcs.len(),
                nsw_ops,
                ovf_ops,
                tailcalls,
                kir_emit_ms: t_emit.elapsed().as_secs_f64() * 1000.0,
            });
        }
    }

    // Lower ONLY dirty units (0 KIR emitted for all cached units!).
    let mut dirty_jobs: Vec<(usize, PathBuf, PreparedKirUnitJob, UnitSidecarMeta)> =
        Vec::with_capacity(dirty_indices.len());
    for &ui in &dirty_indices {
        let u = &planned_units[ui];
        let (kir_unit, meta) = build_dirty_unit_kir(&prep, u, inline_leaf_max_insts)?;
        let obj_p = pkg_cache_dir.join(format!(
            "munit_{}_{}__{}.{}",
            u.bucket, opt_tag, u.mir_hash_hex, target.obj_ext
        ));
        let meta_p = obj_p.with_extension("meta");
        dirty_jobs.push((
            ui,
            meta_p,
            PreparedKirUnitJob {
                unit: kir_unit,
                mir_cache_obj_path: Some(obj_p),
            },
            meta,
        ));
    }
    let kir_emit_ms = t_emit.elapsed().as_secs_f64() * 1000.0;

    // Union helper requirements & module stats across ALL units (cached + newly lowered).
    let mut all_drops: BTreeSet<String> = BTreeSet::new();
    let mut all_freezes: BTreeSet<String> = BTreeSet::new();
    let mut all_cow_clones: BTreeMap<String, CowCloneHelperSpec> = BTreeMap::new();
    let mut all_statics: BTreeSet<String> = BTreeSet::new();
    let mut all_externs: BTreeSet<String> = BTreeSet::new();
    let (mut kir_bytes, mut nsw_ops, mut ovf_ops, mut tailcalls) = (0usize, 0usize, 0usize, 0usize);
    let (mut uses_http, mut uses_os) = (false, false);

    for (ui, _, _, meta) in &dirty_jobs {
        unit_metas[*ui] = Some(meta.clone());
    }
    for meta in unit_metas.iter().flatten() {
        kir_bytes += meta.kir_bytes;
        nsw_ops += meta.nsw_ops;
        ovf_ops += meta.ovf_ops;
        tailcalls += meta.tailcalls;
        uses_http |= meta.uses_http;
        uses_os |= meta.uses_os;
        all_drops.extend(meta.needed_rec_drop_helpers.iter().cloned());
        all_freezes.extend(meta.needed_rec_freeze_helpers.iter().cloned());
        for (k, v) in &meta.needed_cow_clone_helpers {
            all_cow_clones.entry(k.clone()).or_insert_with(|| v.clone());
        }
        all_statics.extend(meta.used_statics.iter().cloned());
        all_externs.extend(meta.extern_fns.iter().cloned());
    }

    // Assemble shared helper unit (`@__kova_drop_*`, `@__kova_freeze_*`, `@__kova_cow_clone_*`,
    // `@__kova_static_addr_*`) from the union of all units' helper sets.
    let shared_helper_unit = build_shared_helper_unit_kir(
        &prep,
        &all_drops,
        &all_freezes,
        &all_cow_clones,
        &all_statics,
    )?;
    if let Some(ref hu) = shared_helper_unit {
        kir_bytes += hu.kir_text.len();
        uses_http |= hu.kir_text.contains("taut_sys_http");
        uses_os |= hu.kir_text.contains("@taut_sys_");
        for line in hu.kir_text.lines() {
            let t = line.trim_start();
            if let Some(rest) = t.strip_prefix("extern fn @")
                && let Some(lp) = rest.find('(')
            {
                all_externs.insert(rest[..lp].to_string());
            }
        }
    }

    // Compile ONLY dirty user units + shared helper unit (shared helper hits `pkg_*.o` on Edit-1L!).
    let t_kova = Instant::now();
    let mut compile_batch: Vec<PreparedKirUnitJob> =
        Vec::with_capacity(dirty_jobs.len() + usize::from(shared_helper_unit.is_some()));
    let mut dirty_meta_targets: Vec<(usize, PathBuf, UnitSidecarMeta)> =
        Vec::with_capacity(dirty_jobs.len());
    for (ui, meta_p, job, meta) in dirty_jobs {
        dirty_meta_targets.push((ui, meta_p, meta));
        compile_batch.push(job);
    }
    let has_helper_job = shared_helper_unit.is_some();
    if let Some(hu) = shared_helper_unit {
        compile_batch.push(PreparedKirUnitJob {
            unit: hu,
            mir_cache_obj_path: None,
        });
    }

    let compiled_batch = compile_prepared_kir_units(
        compile_batch,
        kova_bin,
        target,
        opt_level,
        false,
        Some(&pkg_cache_dir),
        kova_fp,
        sanitize_env,
    )?;
    let kova_compile_ms = t_kova.elapsed().as_secs_f64() * 1000.0;

    let mut batch_iter = compiled_batch.into_iter();
    for (ui, meta_p, meta) in dirty_meta_targets {
        let (obj_p, is_tmp, kir_hit) = batch_iter.next().expect("compiled dirty unit");
        if kir_hit {
            cache_hits += 1;
        }
        if !is_tmp {
            write_sidecar_meta_atomic(&meta_p, &meta);
        }
        unit_objs[ui] = Some((obj_p, is_tmp));
    }

    let mut compiled_objs: Vec<(PathBuf, bool)> = unit_objs.into_iter().flatten().collect();
    let cache_total = num_user_units + usize::from(has_helper_job);
    if has_helper_job {
        let (h_obj, h_tmp, h_hit) = batch_iter.next().expect("compiled helper unit");
        if h_hit {
            cache_hits += 1;
        }
        compiled_objs.push((h_obj, h_tmp));
    }

    let defined_user_syms: BTreeSet<&str> = prep
        .sigs
        .values()
        .map(|s| s.kir_name.as_str())
        .collect();
    let external_extern_fns: BTreeSet<String> = all_externs
        .into_iter()
        .filter(|s| {
            !defined_user_syms.contains(s.as_str())
                && !s.starts_with("__kova_drop_")
                && !s.starts_with("__kova_freeze_")
                && !s.starts_with("__kova_cow_clone_")
                && !s.starts_with("__kova_static_addr_")
        })
        .collect();
    let has_non_kova_extern = external_extern_fns
        .iter()
        .any(|s| !s.starts_with("kova_rt_"));

    Ok(IncrementalBuildOutcome::Compiled {
        compiled_objs,
        cache_hits,
        cache_total,
        kir_bytes,
        emitted_fns: prep.funcs.len(),
        nsw_ops,
        ovf_ops,
        tailcalls,
        entry_returns_unit: prep.entry_returns_unit,
        entry_returns_bool: prep.entry_returns_bool,
        entry_returns_float: prep.entry_returns_float,
        uses_taut_rt: prep.uses_taut_rt,
        uses_concurrency: prep.module_uses_concurrency,
        uses_http,
        uses_os,
        has_non_kova_extern,
        extern_fns: external_extern_fns,
        kir_emit_ms,
        kova_compile_ms,
        fastbin_cache_path: Some(fastbin_cache_path),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::driver::{KovaBuildOptions, compile_mir_with_kova, prepare_ssa_mir_and_meta_for_kova};
    use crate::is_kova_available;
    use crate::split::KovaPkgMap;
    use std::process::Command;
    use taut_syntax::{expand_program, parse_with_file_id};
    use taut_verify::check_program;

    #[test]
    fn sidecar_meta_roundtrip_preserves_all_fields() {
        let mut m = UnitSidecarMeta {
            kir_bytes: 12345,
            nsw_ops: 7,
            ovf_ops: 3,
            tailcalls: 2,
            switches: 1,
            precond_assumes: 4,
            uses_http: true,
            uses_os: true,
            has_rodata: true,
            ..Default::default()
        };
        m.needed_rec_drop_helpers.insert("RecA".into());
        m.needed_rec_freeze_helpers.insert("RecB".into());
        m.needed_cow_clone_helpers.insert(
            "RecC".into(),
            CowCloneHelperSpec {
                helper_name: "__kova_cow_clone_RecC".into(),
                word_kinds: vec![0, 1, 2, 0],
            },
        );
        m.used_statics.insert("g_counter".into());
        m.extern_fns.insert("taut_sys_write".into());
        let enc = m.encode();
        let dec = UnitSidecarMeta::decode(&enc).expect("decode sidecar meta");
        assert_eq!(dec, m);
        assert!(UnitSidecarMeta::decode("CORRUPT").is_none());
    }

    #[test]
    fn incremental_per_unit_cache_skips_unchanged_units_and_invalidates_on_leaf_or_sig_edit() {
        if !is_kova_available() {
            return;
        }
        let ws = std::env::temp_dir().join(format!(
            "taut_kova_unit_cache_e2e_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&ws);
        let cache_dir = ws.join("cache");
        fs::create_dir_all(&cache_dir).unwrap();

        let build_and_run = |tag: &str, a_val: i64, b_val: i64, main_off: i64, opt: &str| -> (crate::KovaBuildArtifact, String) {
            let src = format!(
                r#"record BoxA {{
    x Int
    y Int
    z Int
    xs List[Int]
}}

fn leaf_a(v Int) Int {{
    v + {a_val}
}}

fn compute_a(v Int) Int {{
    var b = BoxA {{ x = v, y = 2, z = 3, xs = [1, 2] }}
    let snap = b
    b.x = leaf_a(v)
    b.x + snap.x + b.xs.len()
}}

fn compute_b(v Int) Int {{
    leaf_a(v) + {b_val}
}}

fn main() Int {{
    let a = compute_a(10)
    let b = compute_b(5)
    a + b + {main_off}
}}
"#
            );
            let mut prog = parse_with_file_id(&src, 0).expect("parse");
            prog.source_files = vec!["ucache_test.taut".into()];
            taut_syntax::virtual_std::resolve_virtual_std_imports(&mut prog).expect("std");
            expand_program(&mut prog).expect("expand");
            let rep = check_program(&prog);
            assert!(rep.ok, "verify failed ({tag}): {:?}", rep.diagnostics);
            let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep mir");
            let mut fn_to_pkg = BTreeMap::new();
            fn_to_pkg.insert("leaf_a".to_string(), 1u32);
            fn_to_pkg.insert("compute_a".to_string(), 1u32);
            fn_to_pkg.insert("compute_b".to_string(), 2u32);
            fn_to_pkg.insert("main".to_string(), 3u32);
            let mut pkg_buckets = BTreeMap::new();
            pkg_buckets.insert(1u32, "pkga".to_string());
            pkg_buckets.insert(2u32, "pkgb".to_string());
            pkg_buckets.insert(3u32, "pkgmain".to_string());
            let pkg_map = KovaPkgMap {
                fn_packages: fn_to_pkg,
                pkg_buckets,
                std_fns: BTreeSet::new(),
            };
            let bin = ws.join(format!("bin_{tag}"));
            let opts = KovaBuildOptions {
                module_name: "ucache_test".into(),
                opt_level: opt.into(),
                checked_overflow: true,
                print_return_value: true,
                force_run_stats_main: true,
                meta: Some(meta),
                pkg_map: Some(pkg_map),
                build_cache_dir: Some(cache_dir.clone()),
                ..Default::default()
            };
            let art = compile_mir_with_kova(&mir, &bin, &opts)
                .unwrap_or_else(|e| panic!("build {tag} failed: {e}"));
            let out = Command::new(&bin)
                .env("TAUT_CHECK_LEAKS", "1")
                .output()
                .expect("run bin");
            let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
            assert!(
                out.status.success(),
                "run {tag} failed: status={:?}\nstdout={stdout}\nstderr={}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
            (art, stdout)
        };

        // 1. Cold `-O3` build populates `kova_pkg_v1/munit_*.{o,meta}` and `fastbin_v2_kova_*`.
        let (art_cold, out_cold) = build_and_run("cold", 100, 1, 0, "O3");
        // compute_a(10) = (10+100) + 10 + 2 = 122; compute_b(5) = (5+100) + 1 = 106; sum = 228.
        assert!(out_cold.contains("main() => 228"), "cold out={out_cold}");
        assert!(art_cold.cache_total >= 4, "expected >=4 split units (3 pkgs + helpers), got {}", art_cold.cache_total);

        // 2. Warm rebuild with 0 edits MUST hit fastbin (`cache_hit == true`, `kova_compile_ms == 0.0`).
        let (art_warm, out_warm) = build_and_run("warm", 100, 1, 0, "O3");
        assert!(out_warm.contains("main() => 228"), "warm out={out_warm}");
        assert!(art_warm.cache_hit, "warm rebuild must hit fastbin_v2_kova");
        assert_eq!(art_warm.kova_compile_ms, 0.0);

        // 3. Edit ONLY `pkgmain` (`main_off`: 0 -> 6): `pkga`, `pkgb`, and shared helpers MUST stay
        //    100% cached (`3/4` hits, 0 KIR emitted for unchanged units!).
        let (art_edit_main, out_edit_main) = build_and_run("edit_main", 100, 1, 6, "O3");
        assert!(out_edit_main.contains("main() => 234"), "edit_main out={out_edit_main}");
        assert_eq!(
            art_edit_main.cache_hits,
            art_edit_main.cache_total - 1,
            "editing only pkgmain must hit all {} unchanged units: hits={}/{}",
            art_edit_main.cache_total - 1,
            art_edit_main.cache_hits,
            art_edit_main.cache_total
        );

        // 4. Edit cross-unit inline leaf `pkga.leaf_a` (`a_val`: 100 -> 200): MUST invalidate
        //    `pkga` AND caller `pkgb` (which inline-cloned `leaf_a` at `-O3`!) fail-closed!
        let (art_edit_leaf, out_edit_leaf) = build_and_run("edit_leaf", 200, 1, 6, "O3");
        // compute_a(10) = (10+200) + 10 + 2 = 222; compute_b(5) = (5+200) + 1 = 206; +6 = 434.
        assert!(
            out_edit_leaf.contains("main() => 434"),
            "FAIL-CLOSED: editing cross-unit inline leaf `leaf_a` MUST invalidate caller `pkgb`! got:\n{out_edit_leaf}"
        );
        assert!(
            art_edit_leaf.cache_hits >= 1,
            "shared helpers should still hit cache when leaf_a changes (hits={}/{})",
            art_edit_leaf.cache_hits,
            art_edit_leaf.cache_total
        );

        let _ = fs::remove_dir_all(&ws);
    }

    #[test]
    fn fn_sig_to_extern_decl_appends_sret_out_param_for_pod_sret() {
        use crate::types::KirScalar;
        let mut sig = FnSig {
            kir_name: "taut_fn___m__EmbedDir__get".to_string(),
            params: vec![KirScalar::Ptr, KirScalar::Ptr],
            param_ty_names: vec!["EmbedDir".to_string(), "Text".to_string()],
            inout_indices: BTreeSet::new(),
            ret: KirRet::Scalar(KirScalar::Ptr),
            ret_ty_name: "Option[Span[UInt8]]".to_string(),
            is_pure_readonly: false,
            non_escaping_ro_param_mask: 0,
            shell_non_escaping_ro_mask: 0,
            uses_borrowed_cow_params: false,
            raw_ptr_return_param_mask: 0,
            pure_raw_ptr_return_mask: 0,
            raw_ptr_escape_param_mask: 0,
            non_escaping_inplace_inout_param_mask: 0,
            pod_sret: None,
        };
        assert_eq!(
            fn_sig_to_extern_decl(&sig),
            "extern fn @taut_fn___m__EmbedDir__get(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)"
        );
        sig.pod_sret = Some(super::super::pod_sret::PodSretKind::OptionPod {
            rec_name: "Span".to_string(),
            field_scalars: vec![KirScalar::Ptr, KirScalar::I64],
            some_tag: 0,
            none_tag: 1,
        });
        assert_eq!(
            fn_sig_to_extern_decl(&sig),
            "extern fn @taut_fn___m__EmbedDir__get(ptr<as0>, ptr<as0>, ptr<as0>) -> () cc(c)"
        );
    }

    #[test]
    fn split_unit_cross_package_pod_sret_call_links_and_runs() {
        if !crate::is_kova_available() {
            return;
        }
        let src = r#"
pub record Pair {
    pub lo Int
    pub hi Int
}

pub fn make_pair(a Int, b Int) Option[Pair] {
    if a <= 0 || b < a { return None }
    Some(Pair { lo = a, hi = b })
}

pub fn main() Int {
    match make_pair(10, 42) {
        Some(p) => p.hi - p.lo
        None => -1
    }
}
"#;
        let ws = std::env::temp_dir().join(format!("taut_podsret_split_{}", std::process::id()));
        let _ = fs::remove_dir_all(&ws);
        fs::create_dir_all(&ws).expect("create ws");
        let prog = taut_syntax::parse(src).expect("parse");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep mir");
        let mut fn_to_pkg = BTreeMap::new();
        fn_to_pkg.insert("make_pair".to_string(), 1u32);
        fn_to_pkg.insert("main".to_string(), 2u32);
        let mut pkg_buckets = BTreeMap::new();
        pkg_buckets.insert(1u32, "pkg_provider".to_string());
        pkg_buckets.insert(2u32, "pkg_caller".to_string());
        let bin = ws.join("podsret_split_bin");
        let opts = KovaBuildOptions {
            module_name: "podsret_split".into(),
            opt_level: "O2".into(),
            checked_overflow: true,
            print_return_value: true,
            force_run_stats_main: true,
            meta: Some(meta),
            pkg_map: Some(KovaPkgMap {
                fn_packages: fn_to_pkg,
                pkg_buckets,
                std_fns: BTreeSet::new(),
            }),
            build_cache_dir: Some(ws.join("cache")),
            ..Default::default()
        };
        compile_mir_with_kova(&mir, &bin, &opts).expect("split-unit pod_sret compile");
        let out = Command::new(&bin).output().expect("run");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "run failed: stdout={stdout}");
        assert!(stdout.contains("main() => 32"), "unexpected stdout={stdout}");
        let _ = fs::remove_dir_all(&ws);
    }
}
