//! Sharded On-Disk Verification Cache Persistence & Public Cached Entrypoints.
//! Split from `db.rs` (`H15`).

use super::db::*;
use crate::checker::{
    CheckConfig, CheckReport, Diagnostic, ItemCheckDelta, ProofRecord, SemanticIndex,
    VerificationSummary, check_program_with_config,
};
use crate::gpu_graph::GpuGraphPlan;
use crate::mir::VerifiedMir;
use crate::modelcheck::{ModelCheckSuiteReport, check_program_protocols};
use crate::sync_solver::DistributedAppManifest;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{BufWriter, Write};
use std::sync::atomic::Ordering;
use taut_syntax::{Item, Program};

static CACHE_SERIALIZATION_ERRORS: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

/// Number of cache serialization errors encountered in this process (MUST always be 0).
pub fn cache_serialization_error_count() -> usize {
    CACHE_SERIALIZATION_ERRORS.load(Ordering::Relaxed)
}

fn canonical_file_path_for_cache(path: &str) -> String {
    crate::pkg_meta::canonical_meta_file_key(path)
}

/// Discovers the optional read-only precomputed `std/` `.tautmeta` cache directory.
///
/// Resolution order (returns `None` whenever `TAUT_NO_CACHE=1` or `TAUT_NO_DISK_CACHE=1`):
/// 1. `TAUT_STD_META_DIR` environment variable (if non-empty; fails closed to `None` if invalid).
/// 2. `<exe_dir>/std_meta`, `<exe_dir>/../share/taut/std_meta`, `<exe_dir>/../lib/taut/std_meta`
///    relative to the running `taut` executable (matching `share/taut/std` toolchain discovery).
#[cfg(not(target_arch = "wasm32"))]
pub fn bundled_std_meta_dir() -> Option<std::path::PathBuf> {
    if taut_syntax::cache::disk_cache_disabled() {
        return None;
    }
    if std::env::var_os("TAUT_NO_BUNDLED_STD_META")
        .is_some_and(|v| !v.is_empty() && v != "0")
    {
        return None;
    }
    if let Ok(raw) = std::env::var("TAUT_STD_META_DIR") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let p = std::path::PathBuf::from(trimmed);
            return p.is_dir().then_some(p);
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        let exe_canon = std::fs::canonicalize(&exe).unwrap_or(exe);
        if let Some(exe_dir) = exe_canon.parent() {
            for cand in [
                exe_dir.join("std_meta"),
                exe_dir.join("../share/taut/std_meta"),
                exe_dir.join("../lib/taut/std_meta"),
            ] {
                if cand.is_dir() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

#[cfg(target_arch = "wasm32")]
pub fn bundled_std_meta_dir() -> Option<std::path::PathBuf> {
    None
}

/// Target-validated, strictly fail-closed lookup for the read-only bundled `std_meta` directory.
///
/// Requires `std_meta_target.txt` to exist inside the discovered directory AND its trimmed
/// contents to equal `target_fp` verbatim. Missing, unreadable, or mismatched manifests return
/// `None` so neither package `.tautmeta` nor bundled `fn_<VER>/std_*.json` entries can ever hit
/// across targets or on untargeted bundles.
#[cfg(not(target_arch = "wasm32"))]
pub fn bundled_std_meta_dir_for_target(target_fp: &str) -> Option<std::path::PathBuf> {
    let dir = bundled_std_meta_dir()?;
    let target_file = dir.join(crate::pkg_meta::STD_META_TARGET_FILE);
    let text = std::fs::read_to_string(&target_file).ok()?;
    (text.trim() == target_fp).then_some(dir)
}

#[cfg(target_arch = "wasm32")]
pub fn bundled_std_meta_dir_for_target(_target_fp: &str) -> Option<std::path::PathBuf> {
    None
}

/// Converts all `NodeId`s in `delta` into item-local 1-based pre-order ordinals so cached entries
/// remain valid across edits/processes even when global `NodeId` numbering shifts.
pub(super) fn relativize_delta_for_item(
    delta: &ItemCheckDelta,
    item: &Item,
    prog: &Program,
) -> ItemCheckDelta {
    let live_ids = taut_syntax::collect_item_node_ids(item);
    let mut to_ordinal = BTreeMap::new();
    for (idx, &nid) in live_ids.iter().enumerate() {
        if nid.is_valid() {
            to_ordinal.insert(nid, taut_syntax::NodeId((idx as u32) + 1));
        }
    }
    let mut out = delta.clone();
    out.expected_node_count = live_ids.len();
    let item_sp = item_anchor_span(item);
    let item_fid = item_sp.file_id;
    out.source_file_id = item_fid;
    out.source_item_start = item_sp.start;
    out.source_item_end = item_sp.end;
    out.source_item_line = item_sp.line;
    out.source_item_col = item_sp.col;
    let mut referenced_fids = BTreeSet::new();
    referenced_fids.insert(item_fid);
    for p in &out.proofs {
        referenced_fids.insert(p.span.file_id);
    }
    for d in &out.diagnostics {
        referenced_fids.insert(d.span.file_id);
    }
    for w in &out.warnings {
        referenced_fids.insert(w.span.file_id);
    }
    for sc in &out.semantic_scopes {
        referenced_fids.insert(sc.file_id);
    }
    for bd in &out.semantic_binding_defs {
        referenced_fids.insert(bd.file_id);
        referenced_fids.insert(bd.def_span.file_id);
    }
    for &k in out
        .semantic_local_types
        .keys()
        .chain(out.semantic_expr_end_types.keys())
    {
        referenced_fids.insert((k >> 32) as u32);
    }
    out.hir.collect_referenced_file_ids(&mut referenced_fids);
    let mut fid_paths = BTreeMap::new();
    for fid in referenced_fids {
        if let Some(p) = prog.source_files.get(fid as usize) {
            fid_paths.insert(fid, canonical_file_path_for_cache(p));
        }
    }
    out.file_id_paths = fid_paths;
    out.proved_safe_indices = delta.proved_safe_indices.remap_ids(&to_ordinal);
    out.proved_no_overflow = delta.proved_no_overflow.remap_ids(&to_ordinal);
    out.proved_nonzero_divs = delta.proved_nonzero_divs.remap_ids(&to_ordinal);
    out.infallible_casts = delta.infallible_casts.remap_ids(&to_ordinal);
    out.refine_cast_types = delta
        .refine_cast_types
        .iter()
        .filter_map(|(k, v)| to_ordinal.get(k).map(|&nk| (nk, v.clone())))
        .collect();
    out.hir = delta.hir.remap_ids(&to_ordinal);
    out
}

/// Re-anchors cached item-local pre-order ordinals (and `file_id`s for cross-program `std/` hits)
/// back to the current compilation's live `NodeId`s and `file_id`s.
/// Returns `None` (fail-closed cache miss) if the item's node structure or any referenced
/// cross-file `file_id` cannot be mapped soundly to the current `Program`.
pub(super) fn reanchor_delta_for_item(
    delta: &ItemCheckDelta,
    item: &Item,
    prog: &Program,
) -> Option<ItemCheckDelta> {
    let live_ids = taut_syntax::collect_item_node_ids(item);
    if delta.expected_node_count != live_ids.len() {
        return None;
    }
    let old_fid = delta.source_file_id;
    let live_sp = item_anchor_span(item);
    let new_fid = live_sp.file_id;
    let needs_span_shift = delta.source_item_end > delta.source_item_start
        && (live_sp.start != delta.source_item_start || live_sp.line != delta.source_item_line);
    let (byte_delta, line_delta) = if needs_span_shift {
        if live_sp.col != delta.source_item_col
            || live_sp.end.saturating_sub(live_sp.start)
                != delta.source_item_end.saturating_sub(delta.source_item_start)
        {
            return None;
        }
        let bd = (live_sp.start as isize).checked_sub(delta.source_item_start as isize)?;
        let ld = (live_sp.line as isize).checked_sub(delta.source_item_line as isize)?;
        (bd, ld)
    } else {
        (0isize, 0isize)
    };
    let mut live_path_to_fid: BTreeMap<String, u32> = BTreeMap::new();
    for (idx, p) in prog.source_files.iter().enumerate() {
        live_path_to_fid.insert(canonical_file_path_for_cache(p), idx as u32);
    }
    let mut fid_map: BTreeMap<u32, u32> = BTreeMap::new();
    fid_map.insert(old_fid, new_fid);
    for (&cached_fid, cached_path) in &delta.file_id_paths {
        if cached_fid == old_fid {
            continue;
        }
        let live_fid = *live_path_to_fid.get(cached_path)?;
        fid_map.insert(cached_fid, live_fid);
    }
    let num_files = prog.source_files.len();
    let resolve_fid = |fid: u32| -> Option<u32> {
        if let Some(&mapped) = fid_map.get(&fid) {
            if (mapped as usize) < num_files {
                return Some(mapped);
            }
            return None;
        }
        // Fail closed on legacy cache entries that lack `file_id_paths` for sibling files
        // whenever `old_fid != new_fid` or the raw `file_id` is out of bounds.
        if old_fid == new_fid && (fid as usize) < num_files {
            Some(fid)
        } else {
            None
        }
    };

    let mut out = delta.clone();
    out.source_file_id = new_fid;
    out.source_item_start = live_sp.start;
    out.source_item_end = live_sp.end;
    out.source_item_line = live_sp.line;
    out.source_item_col = live_sp.col;
    out.file_id_paths.clear();
    out.proved_safe_indices = delta.proved_safe_indices.reanchor_from_ordinals(&live_ids)?;
    out.proved_no_overflow = delta.proved_no_overflow.reanchor_from_ordinals(&live_ids)?;
    out.proved_nonzero_divs = delta.proved_nonzero_divs.reanchor_from_ordinals(&live_ids)?;
    out.infallible_casts = delta.infallible_casts.reanchor_from_ordinals(&live_ids)?;
    let mut new_rc = BTreeMap::new();
    for (k, v) in &delta.refine_cast_types {
        let idx = k.0.checked_sub(1)? as usize;
        let live = *live_ids.get(idx)?;
        if !live.is_valid() {
            return None;
        }
        new_rc.insert(live, v.clone());
    }
    out.refine_cast_types = new_rc;
    out.hir = delta.hir.reanchor_from_ordinals(&live_ids)?;
    if needs_span_shift {
        let shift_local_span = |sp: &mut taut_syntax::Span| -> Option<()> {
            if sp.file_id == old_fid
                && sp.start >= delta.source_item_start
                && sp.end <= delta.source_item_end
            {
                sp.start = usize::try_from(sp.start as isize + byte_delta).ok()?;
                sp.end = usize::try_from(sp.end as isize + byte_delta).ok()?;
                sp.line = usize::try_from(sp.line as isize + line_delta).ok()?;
            }
            Some(())
        };
        out.hir.shift_item_local_spans(
            old_fid,
            delta.source_item_start,
            delta.source_item_end,
            byte_delta,
            line_delta,
        )?;
        for p in &mut out.proofs {
            shift_local_span(&mut p.span)?;
        }
        for d in &mut out.diagnostics {
            shift_local_span(&mut d.span)?;
        }
        for w in &mut out.warnings {
            shift_local_span(&mut w.span)?;
        }
    }
    out.hir.remap_file_ids(&resolve_fid)?;
    for p in &mut out.proofs {
        p.span.file_id = resolve_fid(p.span.file_id)?;
    }
    for d in &mut out.diagnostics {
        d.span.file_id = resolve_fid(d.span.file_id)?;
    }
    for w in &mut out.warnings {
        w.span.file_id = resolve_fid(w.span.file_id)?;
    }
    let remap_pos_map = |m: &BTreeMap<u64, String>| -> Option<BTreeMap<u64, String>> {
        let mut res = BTreeMap::new();
        for (&k, v) in m {
            let fid = (k >> 32) as u32;
            let off = k & 0xFFFF_FFFF;
            let nfid = resolve_fid(fid)?;
            res.insert(((nfid as u64) << 32) | off, v.clone());
        }
        Some(res)
    };
    out.semantic_local_types = remap_pos_map(&out.semantic_local_types)?;
    out.semantic_expr_end_types = remap_pos_map(&out.semantic_expr_end_types)?;
    for sc in &mut out.semantic_scopes {
        sc.file_id = resolve_fid(sc.file_id)?;
    }
    for bd in &mut out.semantic_binding_defs {
        bd.file_id = resolve_fid(bd.file_id)?;
        bd.def_span.file_id = resolve_fid(bd.def_span.file_id)?;
    }
    Some(out)
}

pub(crate) fn load_fn_delta_cached_for_item_with_opts(
    key: &str,
    item: &Item,
    prog: &Program,
    retain_mem_cache: bool,
) -> Option<ItemCheckDelta> {
    let target_fp = prog.target_cfg.fingerprint();
    let raw = load_fn_delta_cached_with_opts_and_target(key, retain_mem_cache, &target_fp)?;
    reanchor_delta_for_item(&raw, item, prog)
}

pub(crate) fn store_fn_delta_cached_for_item_with_opts(
    key: &str,
    item: &Item,
    prog: &Program,
    delta: &ItemCheckDelta,
    retain_mem_cache: bool,
) {
    if fn_mem_cache_disabled() || !delta.diagnostics.is_empty() {
        return;
    }
    let rel = relativize_delta_for_item(delta, item, prog);
    store_fn_delta_cached_with_opts(key, &rel, retain_mem_cache);
}

#[cfg(test)]
pub(crate) fn load_fn_delta_cached(key: &str) -> Option<ItemCheckDelta> {
    let target_fp = taut_syntax::active_target_cfg().fingerprint();
    load_fn_delta_cached_with_opts_and_target(key, true, &target_fp)
}

fn load_fn_delta_cached_with_opts_and_target(
    key: &str,
    retain_mem_cache: bool,
    target_fp: &str,
) -> Option<ItemCheckDelta> {
    if fn_mem_cache_disabled() {
        return None;
    }
    if let Ok(guard) = fn_mem_cache().lock() {
        if let Some(hit) = guard.get(key) {
            FN_CACHE_HITS.fetch_add(1, Ordering::Relaxed);
            return Some(hit.clone());
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    if !fn_disk_cache_disabled() {
        let dir = fn_cache_dir();
        let shard = dir.join(format!("fn_{}", FN_VERIFY_CACHE_VERSION));
        let bin_path = shard.join(format!("{}.bin", key));
        let decoded_user = if let Ok(bytes) = taut_syntax::cache::read_cached_with_lazy_touch(
            &bin_path,
            taut_syntax::cache::FN_LRU_TOUCH_INTERVAL,
        ) {
            crate::bin_codec::from_slice::<ItemCheckDelta>(&bytes).ok()
        } else {
            let json_path = shard.join(format!("{}.json", key));
            taut_syntax::cache::read_cached_with_lazy_touch(
                &json_path,
                taut_syntax::cache::FN_LRU_TOUCH_INTERVAL,
            )
            .ok()
            .and_then(|bytes| serde_json::from_slice::<ItemCheckDelta>(&bytes).ok())
        };
        if let Some(delta) = decoded_user {
            if retain_mem_cache {
                if let Ok(mut guard) = fn_mem_cache().lock() {
                    if guard.len() >= MAX_FN_MEM_CACHE_ENTRIES {
                        guard.clear();
                    }
                    guard.insert(key.to_string(), delta.clone());
                }
            }
            FN_CACHE_HITS.fetch_add(1, Ordering::Relaxed);
            return Some(delta);
        }
        // Read-only fallback into target-validated bundled `std_fn_meta.bin` (or legacy `fn_<VER>/`) for `std_` keys.
        if key.starts_with("std_")
            && let Some(std_meta_dir) = bundled_std_meta_dir_for_target(target_fp)
        {
            let bundled_delta: Option<ItemCheckDelta> =
                match crate::std_meta_bundle::load_std_fn_bundle_cached(&std_meta_dir, target_fp) {
                    Ok(Some(bundle)) => bundle.get_fn_delta(key).ok().flatten(),
                    Err(_) => None, // Fail closed when `std_fn_meta.bin` exists but is tampered/corrupted!
                    Ok(None) => {
                        let ro_shard = std_meta_dir.join(format!("fn_{}", FN_VERIFY_CACHE_VERSION));
                        std::fs::read(ro_shard.join(format!("{}.bin", key)))
                            .ok()
                            .and_then(|b| crate::bin_codec::from_slice::<ItemCheckDelta>(&b).ok())
                            .or_else(|| {
                                std::fs::read(ro_shard.join(format!("{}.json", key)))
                                    .ok()
                                    .and_then(|b| serde_json::from_slice::<ItemCheckDelta>(&b).ok())
                            })
                    }
                };
            if let Some(delta) = bundled_delta {
                if retain_mem_cache {
                    if let Ok(mut guard) = fn_mem_cache().lock() {
                        if guard.len() >= MAX_FN_MEM_CACHE_ENTRIES {
                            guard.clear();
                        }
                        guard.insert(key.to_string(), delta.clone());
                    }
                }
                FN_CACHE_HITS.fetch_add(1, Ordering::Relaxed);
                return Some(delta);
            }
        }
    }
    FN_CACHE_MISSES.fetch_add(1, Ordering::Relaxed);
    None
}

pub(crate) fn store_fn_delta_cached_with_opts(
    key: &str,
    delta: &ItemCheckDelta,
    retain_mem_cache: bool,
) {
    if fn_mem_cache_disabled() || !delta.diagnostics.is_empty() {
        return;
    }
    if retain_mem_cache {
        if let Ok(mut guard) = fn_mem_cache().lock() {
            if guard.len() >= MAX_FN_MEM_CACHE_ENTRIES {
                guard.clear();
            }
            guard.insert(key.to_string(), delta.clone());
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    if !fn_disk_cache_disabled() {
        let cache_dir = fn_cache_dir();
        let dir_name = format!("fn_{}", FN_VERIFY_CACHE_VERSION);
        let shard_dir = cache_dir.join(&dir_name);
        let target = shard_dir.join(format!("{}.bin", key));
        let write_id = FN_DISK_WRITES.fetch_add(1, Ordering::Relaxed);
        let tmp = shard_dir.join(format!(
            "{}.{}.{}.tmp",
            key,
            std::process::id(),
            write_id
        ));
        let open_tmp = || {
            std::fs::File::create(&tmp).or_else(|_| {
                std::fs::create_dir_all(&shard_dir)?;
                std::fs::File::create(&tmp)
            })
        };
        let encoded = match crate::bin_codec::to_vec(delta) {
            Ok(b) => b,
            Err(err) => {
                CACHE_SERIALIZATION_ERRORS.fetch_add(1, Ordering::Relaxed);
                debug_assert!(
                    false,
                    "taut-verify fn cache serialization failed for `{}`: {}",
                    key, err
                );
                return;
            }
        };
        if let Ok(f) = open_tmp() {
            let mut bw = BufWriter::new(f);
            let ok = bw.write_all(&encoded).is_ok() && bw.flush().is_ok();
            drop(bw);
            if ok {
                let _ = std::fs::rename(&tmp, &target);
                if write_id == 0 || (write_id + 1) % 512 == 0 {
                    prune_stale_cache_versions(&cache_dir, "fn_v", &dir_name);
                    trim_shard_dir(&shard_dir, MAX_FN_SHARDED_CACHE_ENTRIES);
                }
            } else {
                let _ = std::fs::remove_file(&tmp);
            }
        }
    }
}

fn prune_stale_cache_versions(cache_dir: &std::path::Path, prefix: &str, keep_dir_name: &str) {
    let Ok(entries) = std::fs::read_dir(cache_dir) else { return };
    for ent in entries.flatten() {
        let name = ent.file_name();
        let s = name.to_string_lossy();
        if !s.starts_with(prefix) || s == keep_dir_name {
            continue;
        }
        let path = ent.path();
        if path.is_dir() {
            let _ = std::fs::remove_dir_all(&path);
        } else if s.ends_with(".json") || s.ends_with(".bin") {
            let _ = std::fs::remove_file(&path);
        }
    }
}

fn trim_shard_dir(shard_dir: &std::path::Path, max_entries: usize) {
    let Ok(entries) = std::fs::read_dir(shard_dir) else { return };
    let mut files: Vec<(std::time::SystemTime, std::path::PathBuf)> = entries
        .flatten()
        .filter_map(|e| {
            let p = e.path();
            if !matches!(p.extension().and_then(|x| x.to_str()), Some("bin" | "json")) {
                return None;
            }
            let mtime = e
                .metadata()
                .and_then(|m| m.modified())
                .unwrap_or(std::time::UNIX_EPOCH);
            Some((mtime, p))
        })
        .collect();
    if files.len() <= max_entries {
        return;
    }
    files.sort_by_key(|(t, _)| *t);
    let to_remove = files.len() - max_entries;
    for (_, p) in files.into_iter().take(to_remove) {
        let _ = std::fs::remove_file(p);
    }
}

fn write_sharded_bin<T: Serialize>(
    cache_dir: &std::path::Path,
    prefix: &str,
    dir_name: &str,
    hash: &str,
    value: &T,
) {
    let encoded = match crate::bin_codec::to_vec(value) {
        Ok(b) => b,
        Err(err) => {
            CACHE_SERIALIZATION_ERRORS.fetch_add(1, Ordering::Relaxed);
            debug_assert!(
                false,
                "taut-verify binary cache serialization failed for `{}/{}`: {}",
                dir_name, hash, err
            );
            eprintln!(
                "warning: taut-verify binary cache serialization failed for `{}/{}`: {}",
                dir_name, hash, err
            );
            return;
        }
    };
    let shard_dir = cache_dir.join(dir_name);
    if std::fs::create_dir_all(&shard_dir).is_err() {
        return;
    }
    let target = shard_dir.join(format!("{}.bin", hash));
    let tmp = shard_dir.join(format!("{}.{}.tmp", hash, std::process::id()));
    if let Ok(file) = std::fs::File::create(&tmp) {
        let mut bw = BufWriter::new(file);
        let ok = bw.write_all(&encoded).is_ok() && bw.flush().is_ok();
        drop(bw);
        if ok {
            let _ = std::fs::rename(&tmp, &target);
            prune_stale_cache_versions(cache_dir, prefix, dir_name);
            trim_shard_dir(&shard_dir, MAX_SHARDED_CACHE_ENTRIES);
        } else {
            let _ = std::fs::remove_file(&tmp);
        }
    }
}

fn write_sharded_json<T: Serialize>(
    cache_dir: &std::path::Path,
    prefix: &str,
    dir_name: &str,
    hash: &str,
    value: &T,
) {
    let encoded = match serde_json::to_vec(value) {
        Ok(b) => b,
        Err(err) => {
            CACHE_SERIALIZATION_ERRORS.fetch_add(1, Ordering::Relaxed);
            debug_assert!(
                false,
                "taut-verify JSON cache serialization failed for `{}/{}`: {}",
                dir_name, hash, err
            );
            eprintln!(
                "warning: taut-verify JSON cache serialization failed for `{}/{}`: {}",
                dir_name, hash, err
            );
            return;
        }
    };
    let shard_dir = cache_dir.join(dir_name);
    if std::fs::create_dir_all(&shard_dir).is_err() {
        return;
    }
    let target = shard_dir.join(format!("{}.json", hash));
    let tmp = shard_dir.join(format!("{}.{}.tmp", hash, std::process::id()));
    if let Ok(file) = std::fs::File::create(&tmp) {
        let mut bw = BufWriter::new(file);
        let ok = bw.write_all(&encoded).is_ok() && bw.flush().is_ok();
        drop(bw);
        if ok {
            let _ = std::fs::rename(&tmp, &target);
            prune_stale_cache_versions(cache_dir, prefix, dir_name);
            trim_shard_dir(&shard_dir, MAX_SHARDED_CACHE_ENTRIES);
        } else {
            let _ = std::fs::remove_file(&tmp);
        }
    }
}

/// Fixed-chunk parallel deterministic full program structural SHA-256 hash.
/// Uses fixed 64-item chunks so the digest is 100% independent of CPU thread count while
/// parallelizing AST `Debug` hashing across up to 8 threads on large multi-file programs.
pub(super) fn program_full_hash_parallel(prog: &Program) -> String {
    const CHUNK_SIZE: usize = 64;
    let hash_chunk = |items: &[Item]| -> [u8; 32] {
        let mut w = Sha256FmtWriter::new();
        let _ = write!(w, "chunk:{:?}", items);
        for item in items {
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
        w.finish_bytes()
    };

    let chunks: Vec<&[Item]> = prog.items.chunks(CHUNK_SIZE).collect();
    let chunk_digests: Vec<[u8; 32]> = {
        #[cfg(not(target_arch = "wasm32"))]
        let use_par = chunks.len() >= 2;
        #[cfg(target_arch = "wasm32")]
        let use_par = false;
        if use_par {
            #[cfg(not(target_arch = "wasm32"))]
            {
                let n_threads = std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(1)
                    .clamp(1, 8)
                    .min(chunks.len());
                if n_threads > 1 {
                    let next_idx = std::sync::atomic::AtomicUsize::new(0);
                    let slots: Vec<std::sync::Mutex<[u8; 32]>> =
                        (0..chunks.len()).map(|_| std::sync::Mutex::new([0u8; 32])).collect();
                    let chunks_ref = &chunks;
                    let slots_ref = &slots;
                    let hc_ref = &hash_chunk;
                    std::thread::scope(|s| {
                        for _ in 0..n_threads {
                            let ni = &next_idx;
                            s.spawn(move || loop {
                                let idx = ni.fetch_add(1, Ordering::Relaxed);
                                if idx >= chunks_ref.len() {
                                    break;
                                }
                                let d = hc_ref(chunks_ref[idx]);
                                *slots_ref[idx].lock().unwrap() = d;
                            });
                        }
                    });
                    slots.into_iter().map(|m| m.into_inner().unwrap()).collect()
                } else {
                    chunks.iter().map(|c| hash_chunk(c)).collect()
                }
            }
            #[cfg(target_arch = "wasm32")]
            {
                chunks.iter().map(|c| hash_chunk(c)).collect()
            }
        } else {
            chunks.iter().map(|c| hash_chunk(c)).collect()
        }
    };

    let mut w = Sha256FmtWriter::new();
    let _ = write!(w, "taut_prog_v2|chunks:{}|", chunk_digests.len());
    for d in &chunk_digests {
        w.update_bytes(d);
    }
    let _ = write!(
        w,
        "|pw:{}|cfg:{:?}|pkgs:{:?}|tests:{:?}|vis:{:?}|cdiags:{:?}|carts:{:?}",
        prog.target_cfg.pointer_width,
        prog.build_config,
        prog.file_packages,
        prog.test_file_ids,
        prog.file_visibility,
        prog.comptime_diagnostics,
        prog.comptime_artifacts
    );
    if !prog.target_filtered_files.is_empty() {
        let _ = write!(w, "|tgt:{}", prog.target_cfg.fingerprint());
    }
    if !prog.embedded_assets.is_empty() || !prog.embedded_dir_consts.is_empty() {
        let _ = write!(
            w,
            "|embeds:{:?}|embed_dirs:{:?}",
            prog.embedded_assets, prog.embedded_dir_consts
        );
    }
    w.finish_hex()
}

/// Deduplicated on-disk wire representation for `CheckReport` that avoids serializing
/// `proved_safe_indices`, `infallible_casts`, and `refine_cast_types` twice (they already live
/// inside `mir`) and omits empty `semantic` indices for CLI cache hits.
#[derive(Serialize, Deserialize)]
struct CachedCheckReportDisk {
    ok: bool,
    proofs: Vec<ProofRecord>,
    diagnostics: Vec<Diagnostic>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    warnings: Vec<Diagnostic>,
    manifest: Option<DistributedAppManifest>,
    mir: VerifiedMir,
    summary: VerificationSummary,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    kernel_witnesses: Vec<(String, taut_prove::proof_kernel::KernelRule)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    dep_kernel_bundle: Option<taut_prove::dep_kernel::DepKernelCertBundle>,
}

impl CachedCheckReportDisk {
    fn from_report(r: &CheckReport) -> Self {
        Self {
            ok: r.ok,
            proofs: r.proofs.clone(),
            diagnostics: r.diagnostics.clone(),
            warnings: r.warnings.clone(),
            manifest: r.manifest.clone(),
            mir: r.mir.clone(),
            summary: r.summary.clone(),
            kernel_witnesses: r.kernel_witnesses.clone(),
            dep_kernel_bundle: r.dep_kernel_bundle.clone(),
        }
    }

    fn into_report(self) -> CheckReport {
        let proved_safe_indices = self.mir.proved_safe_indices.clone();
        let infallible_casts = self.mir.infallible_casts.clone();
        let refine_cast_types = self.mir.refine_cast_types.clone();
        CheckReport {
            ok: self.ok,
            proofs: self.proofs,
            diagnostics: self.diagnostics,
            warnings: self.warnings,
            manifest: self.manifest,
            proved_safe_indices,
            infallible_casts,
            refine_cast_types,
            mir: self.mir,
            semantic: SemanticIndex::default(),
            summary: self.summary,
            kernel_witnesses: self.kernel_witnesses,
            dep_kernel_bundle: self.dep_kernel_bundle,
            meta_stats: Default::default(),
        }
    }
}

/// Compact CLI verification summary sidecar (`verify_cli_summary_<ver>/<entry_key>.json`)
/// omitting the multi-megabyte `VerifiedHir`, `node_spans`, escape tables, and `SemanticIndex`
/// so warm summary-only `taut check` hits deserialize in single-digit milliseconds.
#[derive(Serialize, Deserialize)]
struct CliVerifySummaryDisk {
    ok: bool,
    proofs: Vec<ProofRecord>,
    diagnostics: Vec<Diagnostic>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    warnings: Vec<Diagnostic>,
    manifest: Option<DistributedAppManifest>,
    summary: VerificationSummary,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    gpu_graphs: Vec<GpuGraphPlan>,
}

impl CliVerifySummaryDisk {
    fn from_report(r: &CheckReport) -> Self {
        Self {
            ok: r.ok,
            proofs: r.proofs.clone(),
            diagnostics: r.diagnostics.clone(),
            warnings: r.warnings.clone(),
            manifest: r.manifest.clone(),
            summary: r.summary.clone(),
            gpu_graphs: r.mir.gpu_graphs.clone(),
        }
    }

    fn into_report(self) -> CheckReport {
        let mut mir = VerifiedMir::default();
        mir.gpu_graphs = self.gpu_graphs;
        CheckReport {
            ok: self.ok,
            proofs: self.proofs,
            diagnostics: self.diagnostics,
            warnings: self.warnings,
            manifest: self.manifest,
            proved_safe_indices: Default::default(),
            infallible_casts: Default::default(),
            refine_cast_types: BTreeMap::new(),
            mir,
            semantic: SemanticIndex::default(),
            summary: self.summary,
            kernel_witnesses: Vec::new(),
            dep_kernel_bundle: None,
            meta_stats: Default::default(),
        }
    }
}

fn cli_summary_dir_name() -> String {
    format!(
        "verify_cli_summary_{}_{}",
        CLI_SUMMARY_CACHE_VERSION, VERIFY_CACHE_VERSION
    )
}

/// O(1) sharded persistent disk verification cache (`.taut-cache/verify_<ver>/<hash>.json`)
/// keyed by full structural SHA-256 hash (`program_full_hash` covering all items, fields,
/// variadic flags, views, comptime artifacts, and metadata).
fn apply_w0451_filter(mut report: CheckReport, warn_redundant_checks: bool) -> CheckReport {
    if !warn_redundant_checks {
        report.warnings.retain(|w| w.code != "W0451");
    }
    report
}

/// Automatically prunes stale older-version cache files/directories and writes a compact
/// `verify_cli_summary_*` sidecar alongside the full report.
/// Returns `(CheckReport, cache_hit)`.
pub fn check_program_cached_on_disk(
    prog: &Program,
    cache_dir: &std::path::Path,
) -> (CheckReport, bool) {
    check_program_cached_on_disk_with_warn_opts(prog, cache_dir, false, false)
}

/// Lightweight CLI summary disk cache (`.taut-cache/verify_cli_summary_<ver>/<hash>.json`)
/// for summary-only `taut check` / `--receipt-out` invocations that do not require codegen
/// `VerifiedHir` or LSP `SemanticIndex`. Falls back transparently to the full `verify_<ver>`
/// entry (backfilling the summary sidecar) or full verification on miss.
pub fn check_program_summary_cached_on_disk(
    prog: &Program,
    cache_dir: &std::path::Path,
) -> (CheckReport, bool) {
    check_program_cached_on_disk_with_warn_opts(prog, cache_dir, true, false)
}

/// Dispatches to `check_program_summary_cached_on_disk` when `summary_only == true` (omitting
/// codegen `VerifiedHir` deserialization) or full `check_program_cached_on_disk` when `false`.
pub fn check_program_cached_on_disk_with_opts(
    prog: &Program,
    cache_dir: &std::path::Path,
    summary_only: bool,
) -> (CheckReport, bool) {
    check_program_cached_on_disk_with_warn_opts(prog, cache_dir, summary_only, false)
}

/// Full/summary disk-cached verification honoring `--warn-redundant-checks` (`W0451`).
/// Cached entries retain `W0451` internally so alternating default and `--warn-redundant-checks`
/// runs both hit the warm cache with exact warning fidelity.
pub fn check_program_cached_on_disk_with_warn_opts(
    prog: &Program,
    cache_dir: &std::path::Path,
    summary_only: bool,
    warn_redundant_checks: bool,
) -> (CheckReport, bool) {
    let hash = program_full_hash(prog);
    let entry_key = format!("{}__{}", program_bucket_prefix(prog), &hash[..32]);
    let dir_name = format!("verify_{}", VERIFY_CACHE_VERSION);
    let summary_dir = cli_summary_dir_name();

    if summary_only {
        let summary_bin = cache_dir
            .join(&summary_dir)
            .join(format!("{}.bin", entry_key));
        if let Ok(bytes) = std::fs::read(&summary_bin) {
            if let Ok(summary_rec) = crate::bin_codec::from_slice::<CliVerifySummaryDisk>(&bytes) {
                taut_syntax::cache::touch_if_stale(&summary_bin);
                return (
                    apply_w0451_filter(summary_rec.into_report(), warn_redundant_checks),
                    true,
                );
            }
        }
        let summary_json = cache_dir
            .join(&summary_dir)
            .join(format!("{}.json", entry_key));
        if let Ok(bytes) = std::fs::read(&summary_json) {
            if let Ok(summary_rec) = serde_json::from_slice::<CliVerifySummaryDisk>(&bytes) {
                taut_syntax::cache::touch_if_stale(&summary_json);
                return (
                    apply_w0451_filter(summary_rec.into_report(), warn_redundant_checks),
                    true,
                );
            }
        }
    }

    let full_bin = cache_dir.join(&dir_name).join(format!("{}.bin", entry_key));
    let full_hit: Option<(CheckReport, std::path::PathBuf)> =
        if let Ok(bytes) = std::fs::read(&full_bin) {
            crate::bin_codec::from_slice::<CachedCheckReportDisk>(&bytes)
                .ok()
                .map(|r| (r.into_report(), full_bin))
        } else {
            let full_json = cache_dir.join(&dir_name).join(format!("{}.json", entry_key));
            std::fs::read(&full_json).ok().and_then(|bytes| {
                serde_json::from_slice::<CachedCheckReportDisk>(&bytes)
                    .map(CachedCheckReportDisk::into_report)
                    .or_else(|_| serde_json::from_slice::<CheckReport>(&bytes))
                    .ok()
                    .map(|r| (r, full_json))
            })
        };
    if let Some((full_rep, hit_path)) = full_hit {
        taut_syntax::cache::touch_if_stale(&hit_path);
        if summary_only {
            let summary_rec = CliVerifySummaryDisk::from_report(&full_rep);
            write_sharded_bin(
                cache_dir,
                "verify_cli_summary_",
                &summary_dir,
                &entry_key,
                &summary_rec,
            );
        }
        return (apply_w0451_filter(full_rep, warn_redundant_checks), true);
    }

    let mut cfg = CheckConfig::for_cli();
    cfg.warn_redundant_checks = true;
    let report = check_program_with_config(prog, cfg);
    if report.ok {
        let disk_rec = CachedCheckReportDisk::from_report(&report);
        write_sharded_bin(cache_dir, "verify_v", &dir_name, &entry_key, &disk_rec);
        let summary_rec = CliVerifySummaryDisk::from_report(&report);
        write_sharded_bin(
            cache_dir,
            "verify_cli_summary_",
            &summary_dir,
            &entry_key,
            &summary_rec,
        );
    }
    (apply_w0451_filter(report, warn_redundant_checks), false)
}

/// O(1) sharded persistent disk model-checking cache (`<cache_dir>/mc_<ver>/<bucket>__<hash>.json`)
/// keyed by full structural SHA-256 hash (`program_full_hash`).
/// Shared-MIR BFS + Tarjan-SCC WF/SF liveness checks are 100% deterministic for identical
/// program AST + metadata, allowing unchanged protocols to hit disk cache in milliseconds.
/// Returns `(ModelCheckSuiteReport, cache_hit)`.
pub fn check_program_protocols_cached_on_disk(
    prog: &Program,
    cache_dir: &std::path::Path,
) -> (ModelCheckSuiteReport, bool) {
    let hash = program_full_hash(prog);
    let entry_key = format!("{}__{}", program_bucket_prefix(prog), &hash[..32]);
    let dir_name = format!("mc_{}", MODELCHECK_CACHE_VERSION);
    let entry_path = cache_dir.join(&dir_name).join(format!("{}.json", entry_key));
    if let Ok(bytes) = std::fs::read(&entry_path) {
        if let Ok(cached) = serde_json::from_slice::<ModelCheckSuiteReport>(&bytes) {
            taut_syntax::cache::touch_if_stale(&entry_path);
            return (cached, true);
        }
    }

    let report = check_program_protocols(prog);
    write_sharded_json(cache_dir, "mc_v", &dir_name, &entry_key, &report);
    (report, false)
}

pub(super) fn sha256_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    format!("{:x}", h.finalize())
}


