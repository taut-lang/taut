//! Sharded On-Disk Verification Cache Persistence & Public Cached Entrypoints.
//! Split from `db.rs` (`H15`).

use super::db::*;
use crate::checker::{CheckReport, ItemCheckDelta, check_program_for_cli};
use crate::modelcheck::{ModelCheckSuiteReport, check_program_protocols};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufReader, BufWriter, Write};
use std::sync::atomic::Ordering;
use taut_syntax::{Item, Program};

fn canonical_file_path_for_cache(path: &str) -> String {
    canonical_std_rel_path(path).unwrap_or_else(|| path.replace('\\', "/"))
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
    let item_fid = item_file_id(item);
    out.source_file_id = item_fid;
    let mut referenced_fids = BTreeSet::new();
    referenced_fids.insert(item_fid);
    for p in &out.proofs {
        referenced_fids.insert(p.span.file_id);
    }
    for d in &out.diagnostics {
        referenced_fids.insert(d.span.file_id);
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
    let new_fid = item_file_id(item);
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
    if old_fid != new_fid {
        out.hir.remap_file_id(old_fid, new_fid);
    }
    for p in &mut out.proofs {
        p.span.file_id = resolve_fid(p.span.file_id)?;
    }
    for d in &mut out.diagnostics {
        d.span.file_id = resolve_fid(d.span.file_id)?;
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
    let raw = load_fn_delta_cached_with_opts(key, retain_mem_cache)?;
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
    load_fn_delta_cached_with_opts(key, true)
}

pub(crate) fn load_fn_delta_cached_with_opts(
    key: &str,
    retain_mem_cache: bool,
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
        let entry_path = dir
            .join(format!("fn_{}", FN_VERIFY_CACHE_VERSION))
            .join(format!("{}.json", key));
        if let Ok(file) = std::fs::File::open(&entry_path) {
            if let Ok(delta) = serde_json::from_reader::<_, ItemCheckDelta>(BufReader::new(file)) {
                taut_syntax::cache::touch_if_stale(&entry_path);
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
        let target = shard_dir.join(format!("{}.json", key));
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
        if let Ok(f) = open_tmp() {
            let mut bw = BufWriter::new(f);
            let ok = serde_json::to_writer(&mut bw, delta).is_ok() && bw.flush().is_ok();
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
        } else if s.ends_with(".json") {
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
            if p.extension().and_then(|x| x.to_str()) != Some("json") {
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

fn write_sharded_json<T: Serialize>(
    cache_dir: &std::path::Path,
    prefix: &str,
    dir_name: &str,
    hash: &str,
    value: &T,
) {
    let shard_dir = cache_dir.join(dir_name);
    if std::fs::create_dir_all(&shard_dir).is_err() {
        return;
    }
    let target = shard_dir.join(format!("{}.json", hash));
    let tmp = shard_dir.join(format!("{}.{}.tmp", hash, std::process::id()));
    if let Ok(file) = std::fs::File::create(&tmp) {
        let mut bw = BufWriter::new(file);
        let ok = serde_json::to_writer(&mut bw, value).is_ok() && bw.flush().is_ok();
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

/// O(1) sharded persistent disk verification cache (`.taut-cache/verify_<ver>/<hash>.json`)
/// keyed by full structural SHA-256 hash (`program_full_hash` covering all items, fields,
/// variadic flags, views, comptime artifacts, and metadata).
/// Automatically prunes stale older-version cache files/directories.
/// Returns `(CheckReport, cache_hit)`.
pub fn check_program_cached_on_disk(
    prog: &Program,
    cache_dir: &std::path::Path,
) -> (CheckReport, bool) {
    let hash = program_full_hash(prog);
    let entry_key = format!("{}__{}", program_bucket_prefix(prog), &hash[..32]);
    let dir_name = format!("verify_{}", VERIFY_CACHE_VERSION);
    let entry_path = cache_dir.join(&dir_name).join(format!("{}.json", entry_key));
    if let Ok(file) = std::fs::File::open(&entry_path) {
        if let Ok(cached) = serde_json::from_reader::<_, CheckReport>(BufReader::new(file)) {
            taut_syntax::cache::touch_if_stale(&entry_path);
            return (cached, true);
        }
    }

    let report = check_program_for_cli(prog, false);
    if report.ok {
        write_sharded_json(cache_dir, "verify_v", &dir_name, &entry_key, &report);
    }
    (report, false)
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
    if let Ok(file) = std::fs::File::open(&entry_path) {
        if let Ok(cached) =
            serde_json::from_reader::<_, ModelCheckSuiteReport>(BufReader::new(file))
        {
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


