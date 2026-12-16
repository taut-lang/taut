//! Single-File Indexed Compact Binary `std_meta.bin` & Lazy `std_fn_meta.bin` Bundles (`Milestone 3`).
//!
//! Splits prewarmed `std/` verification artifacts into two deterministic SHA-256-sealed binary
//! bundles with O(1) TOC offset tables, loaded once per process via `OnceLock`:
//!
//! - `std_meta.bin` (`TAUTSTDB\x00\x02`): packs ONLY the ~50 verified `std/` `PackageMetaSummary`
//!   records (~250 KB, ~4x smaller than JSON `.tautmeta` files, 1 `open()` instead of 50+!).
//! - `std_fn_meta.bin` (`TAUTSTDF\x00\x01`): packs per-function `std_` `ItemCheckDelta` blobs,
//!   loaded lazily ONLY when a caller bypasses package `.tautmeta` (`--no-meta-cache`).
//!
//! Wire format (shared by both bundles):
//! ```text
//! [0..10]         magic                   = b"TAUTSTDB\x00\x02" | b"TAUTSTDF\x00\x01"
//! [10..42]        sha256                  = SHA-256(bytes[42..])
//! [42..46]        version_tag_len         = u32 LE
//! [46..46+V]      version_tag             = UTF-8 `"v<PKG>:<VERIFY>:<FN>"`
//! [46+V..50+V]    target_fp_len           = u32 LE
//! [50+V..50+V+T]  target_fp               = UTF-8 target fingerprint
//! [..+8]          toc_offset              = u64 LE
//! [..+8]          toc_len                 = u64 LE
//! [body..toc_off] concatenated `bin_codec` payload blobs
//! [toc_off..]     TOC: count: u32, (key_len: u32, key, off: u64, len: u32)*
//! ```

use crate::bin_codec;
use crate::checker::ItemCheckDelta;
use crate::db::{FN_VERIFY_CACHE_VERSION, VERIFY_CACHE_VERSION};
use crate::pkg_meta::{PKG_META_FORMAT_VERSION, PackageMetaSummary};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::UNIX_EPOCH;

pub const STD_META_BUNDLE_FILE: &str = "std_meta.bin";
pub const STD_META_BUNDLE_MAGIC: &[u8; 10] = b"TAUTSTDB\x00\x02";

pub const STD_FN_META_BUNDLE_FILE: &str = "std_fn_meta.bin";
pub const STD_FN_META_BUNDLE_MAGIC: &[u8; 10] = b"TAUTSTDF\x00\x01";

#[derive(Debug)]
pub struct StdMetaBundle {
    bytes: Vec<u8>,
    pub target_fp: String,
    toc: HashMap<String, (usize, usize)>,
}

impl StdMetaBundle {
    pub fn pkg_count(&self) -> usize {
        self.toc.len()
    }

    pub fn entry_count(&self) -> usize {
        self.toc.len()
    }

    pub fn get_pkg_meta(&self, pkg_key: &str) -> Result<Option<PackageMetaSummary>, String> {
        let Some(&(off, len)) = self.toc.get(pkg_key) else {
            return Ok(None);
        };
        let end = off
            .checked_add(len)
            .filter(|&e| e <= self.bytes.len())
            .ok_or_else(|| {
                format!("corrupted `std_meta.bin`: slice out of bounds for `{}`", pkg_key)
            })?;
        let meta: PackageMetaSummary = bin_codec::from_slice(&self.bytes[off..end])
            .map_err(|e| format!("corrupted `std_meta.bin` pkg `{}`: {}", pkg_key, e))?;
        if meta.format_version != PKG_META_FORMAT_VERSION {
            return Err(format!(
                "corrupted `std_meta.bin` pkg `{}`: format_version {} != {}",
                pkg_key, meta.format_version, PKG_META_FORMAT_VERSION
            ));
        }
        Ok(Some(meta))
    }

    pub(crate) fn get_fn_delta(&self, fn_key: &str) -> Result<Option<ItemCheckDelta>, String> {
        let Some(&(off, len)) = self.toc.get(fn_key) else {
            return Ok(None);
        };
        let end = off
            .checked_add(len)
            .filter(|&e| e <= self.bytes.len())
            .ok_or_else(|| {
                format!("corrupted `std_fn_meta.bin`: slice out of bounds for `{}`", fn_key)
            })?;
        let delta: ItemCheckDelta = bin_codec::from_slice(&self.bytes[off..end])
            .map_err(|e| format!("corrupted `std_fn_meta.bin` fn `{}`: {}", fn_key, e))?;
        Ok(Some(delta))
    }
}

fn expected_version_tag() -> String {
    format!(
        "v{}:{}:{}",
        PKG_META_FORMAT_VERSION, VERIFY_CACHE_VERSION, FN_VERIFY_CACHE_VERSION
    )
}

fn encode_blob_bundle(
    magic: &[u8; 10],
    target_fp: &str,
    blobs: &BTreeMap<String, Vec<u8>>,
) -> Result<Vec<u8>, String> {
    let ver_tag = expected_version_tag();
    let ver_bytes = ver_tag.as_bytes();
    let ver_len = u32::try_from(ver_bytes.len())
        .map_err(|_| "version_tag exceeds u32::MAX".to_string())?;
    let tfp_bytes = target_fp.as_bytes();
    let tfp_len = u32::try_from(tfp_bytes.len())
        .map_err(|_| "target_fp exceeds u32::MAX".to_string())?;

    let approx_body: usize = blobs.values().map(|b| b.len()).sum();
    let mut out: Vec<u8> = Vec::with_capacity(approx_body + blobs.len() * 48 + 128);
    out.extend_from_slice(magic);
    let sha_pos = out.len();
    out.extend_from_slice(&[0u8; 32]);
    let hashed_start = out.len();
    out.extend_from_slice(&ver_len.to_le_bytes());
    out.extend_from_slice(ver_bytes);
    out.extend_from_slice(&tfp_len.to_le_bytes());
    out.extend_from_slice(tfp_bytes);
    let toc_meta_pos = out.len();
    out.extend_from_slice(&0u64.to_le_bytes()); // toc_offset placeholder
    out.extend_from_slice(&0u64.to_le_bytes()); // toc_len placeholder

    let mut entries: Vec<(&str, u64, u32)> = Vec::with_capacity(blobs.len());
    for (k, blob) in blobs {
        let off = out.len() as u64;
        let len = u32::try_from(blob.len())
            .map_err(|_| format!("bundle entry `{}` exceeds 4 GiB", k))?;
        out.extend_from_slice(blob);
        entries.push((k.as_str(), off, len));
    }

    let toc_offset = out.len() as u64;
    let count = u32::try_from(entries.len()).map_err(|_| "entry count overflow")?;
    out.extend_from_slice(&count.to_le_bytes());
    for (k, off, len) in entries {
        let kb = k.as_bytes();
        let klen = u32::try_from(kb.len()).map_err(|_| "entry key too long")?;
        out.extend_from_slice(&klen.to_le_bytes());
        out.extend_from_slice(kb);
        out.extend_from_slice(&off.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
    }
    let toc_len = (out.len() as u64) - toc_offset;

    out[toc_meta_pos..toc_meta_pos + 8].copy_from_slice(&toc_offset.to_le_bytes());
    out[toc_meta_pos + 8..toc_meta_pos + 16].copy_from_slice(&toc_len.to_le_bytes());

    let digest = Sha256::digest(&out[hashed_start..]);
    out[sha_pos..sha_pos + 32].copy_from_slice(&digest);
    Ok(out)
}

/// Encodes all verified `std/` `PackageMetaSummary` records into a compact SHA-256-sealed
/// `std_meta.bin` byte vector.
pub fn encode_std_meta_bundle(
    target_fp: &str,
    pkg_metas: &BTreeMap<String, PackageMetaSummary>,
) -> Result<Vec<u8>, String> {
    let mut blobs: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for (k, meta) in pkg_metas {
        blobs.insert(k.clone(), bin_codec::to_vec(meta)?);
    }
    encode_blob_bundle(STD_META_BUNDLE_MAGIC, target_fp, &blobs)
}

/// Encodes pre-encoded `bin_codec` `std_` fn delta blobs into a compact SHA-256-sealed
/// `std_fn_meta.bin` byte vector.
pub fn encode_std_fn_bundle(
    target_fp: &str,
    fn_delta_blobs: &BTreeMap<String, Vec<u8>>,
) -> Result<Vec<u8>, String> {
    encode_blob_bundle(STD_FN_META_BUNDLE_MAGIC, target_fp, fn_delta_blobs)
}

fn write_bundle_atomic(dir: &Path, filename: &str, bytes: &[u8]) -> Result<(PathBuf, usize), String> {
    std::fs::create_dir_all(dir)
        .map_err(|e| format!("failed to create std_meta dir `{}`: {}", dir.display(), e))?;
    let dst = dir.join(filename);
    let tmp = dir.join(format!("{}.{}.tmp", filename, std::process::id()));
    std::fs::write(&tmp, bytes)
        .and_then(|_| std::fs::rename(&tmp, &dst))
        .map_err(|e| {
            let _ = std::fs::remove_file(&tmp);
            format!("failed to write `{}`: {}", dst.display(), e)
        })?;
    Ok((dst, bytes.len()))
}

/// Atomically writes `std_meta.bin` into `dir`.
pub fn write_std_meta_bundle(
    dir: &Path,
    target_fp: &str,
    pkg_metas: &BTreeMap<String, PackageMetaSummary>,
) -> Result<(PathBuf, usize), String> {
    let bytes = encode_std_meta_bundle(target_fp, pkg_metas)?;
    write_bundle_atomic(dir, STD_META_BUNDLE_FILE, &bytes)
}

/// Scans a freshly populated scratch `cache_root` (`pkg_meta_v*/` + `verify/fn_*/std_*.{bin,json}`),
/// verifies every entry, and atomically writes `<out_dir>/std_meta.bin` (package metas) and
/// `<out_dir>/std_fn_meta.bin` (optional lazy fn deltas).
/// Returns `(pkg_count, fn_count, pkg_bundle_bytes, fn_bundle_bytes)`.
pub fn pack_std_meta_bundle_from_cache(
    cache_root: &Path,
    out_dir: &Path,
    target_fp: &str,
) -> Result<(usize, usize, usize, usize), String> {
    let meta_src_dir = cache_root.join(format!("pkg_meta_v{}", PKG_META_FORMAT_VERSION));
    let mut pkg_metas: BTreeMap<String, PackageMetaSummary> = BTreeMap::new();
    if let Ok(rd) = std::fs::read_dir(&meta_src_dir) {
        let mut paths: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        paths.sort();
        for src_path in paths {
            if src_path.extension().is_none_or(|e| e != "tautmeta") {
                continue;
            }
            let Ok(meta) = crate::pkg_meta::read_pkg_meta_verified(&src_path) else {
                continue;
            };
            if meta.package_name != "std" && !meta.package_name.starts_with("std.") {
                continue;
            }
            let Some(stem) = src_path.file_stem().and_then(|s| s.to_str()) else {
                continue;
            };
            pkg_metas.insert(stem.to_string(), meta);
        }
    }

    let fn_src_dir = cache_root
        .join("verify")
        .join(format!("fn_{}", FN_VERIFY_CACHE_VERSION));
    let mut fn_delta_blobs: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    if let Ok(rd) = std::fs::read_dir(&fn_src_dir) {
        let mut paths: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        paths.sort();
        for src_path in paths {
            let Some(stem) = src_path.file_stem().and_then(|s| s.to_str()) else {
                continue;
            };
            if !stem.starts_with("std_") {
                continue;
            }
            let Ok(bytes) = std::fs::read(&src_path) else {
                continue;
            };
            if src_path.extension().is_some_and(|e| e == "bin") {
                if bin_codec::from_slice::<ItemCheckDelta>(&bytes).is_ok() {
                    fn_delta_blobs.insert(stem.to_string(), bytes);
                }
            } else if src_path.extension().is_some_and(|e| e == "json")
                && let Ok(delta) = serde_json::from_slice::<ItemCheckDelta>(&bytes)
                && let Ok(bin) = bin_codec::to_vec(&delta)
            {
                fn_delta_blobs.insert(stem.to_string(), bin);
            }
        }
    }

    let pkg_count = pkg_metas.len();
    let fn_count = fn_delta_blobs.len();
    let (_, pkg_bytes) = write_std_meta_bundle(out_dir, target_fp, &pkg_metas)?;
    let fn_bytes = if !fn_delta_blobs.is_empty() {
        let raw_fn = encode_std_fn_bundle(target_fp, &fn_delta_blobs)?;
        write_bundle_atomic(out_dir, STD_FN_META_BUNDLE_FILE, &raw_fn)?.1
    } else {
        let _ = std::fs::remove_file(out_dir.join(STD_FN_META_BUNDLE_FILE));
        0
    };
    Ok((pkg_count, fn_count, pkg_bytes, fn_bytes))
}

fn read_u32_le(bytes: &[u8], pos: &mut usize, label: &str) -> Result<u32, String> {
    let end = pos.checked_add(4).ok_or("offset overflow")?;
    if end > bytes.len() {
        return Err(format!("invalid `{}`: truncated u32", label));
    }
    let v = u32::from_le_bytes(bytes[*pos..end].try_into().unwrap());
    *pos = end;
    Ok(v)
}

fn read_u64_le(bytes: &[u8], pos: &mut usize, label: &str) -> Result<u64, String> {
    let end = pos.checked_add(8).ok_or("offset overflow")?;
    if end > bytes.len() {
        return Err(format!("invalid `{}`: truncated u64", label));
    }
    let v = u64::from_le_bytes(bytes[*pos..end].try_into().unwrap());
    *pos = end;
    Ok(v)
}

fn decode_blob_bundle_verified(
    bytes: Vec<u8>,
    expected_magic: &[u8; 10],
    expected_target_fp: &str,
    label: &str,
) -> Result<StdMetaBundle, String> {
    if bytes.len() < 66 {
        return Err(format!("invalid `{}`: truncated header", label));
    }
    if &bytes[0..10] != expected_magic {
        return Err(format!(
            "invalid `{}`: bad magic or unsupported bundle version",
            label
        ));
    }
    let expected_sha = &bytes[10..42];
    let actual_sha = Sha256::digest(&bytes[42..]);
    if actual_sha.as_slice() != expected_sha {
        return Err(format!("corrupted or tampered `{}`: SHA-256 mismatch", label));
    }

    let mut pos = 42usize;
    let ver_len = read_u32_le(&bytes, &mut pos, label)? as usize;
    let ver_end = pos
        .checked_add(ver_len)
        .filter(|&e| e <= bytes.len())
        .ok_or_else(|| format!("invalid `{}`: truncated version_tag", label))?;
    let ver_tag = std::str::from_utf8(&bytes[pos..ver_end])
        .map_err(|_| format!("invalid `{}`: non-UTF8 version_tag", label))?;
    pos = ver_end;
    let expected_ver = expected_version_tag();
    if ver_tag != expected_ver {
        return Err(format!(
            "stale `{}` cache versions (got `{}`, expected `{}`)",
            label, ver_tag, expected_ver
        ));
    }

    let tfp_len = read_u32_le(&bytes, &mut pos, label)? as usize;
    let tfp_end = pos
        .checked_add(tfp_len)
        .filter(|&e| e <= bytes.len())
        .ok_or_else(|| format!("invalid `{}`: truncated target_fp", label))?;
    let target_fp = std::str::from_utf8(&bytes[pos..tfp_end])
        .map_err(|_| format!("invalid `{}`: non-UTF8 target_fp", label))?
        .to_string();
    pos = tfp_end;
    if target_fp != expected_target_fp {
        return Err(format!(
            "`{}` target mismatch: bundle=`{}`, active=`{}`",
            label, target_fp, expected_target_fp
        ));
    }

    let toc_offset = read_u64_le(&bytes, &mut pos, label)? as usize;
    let toc_len = read_u64_le(&bytes, &mut pos, label)? as usize;
    let body_start = pos;
    let toc_end = toc_offset
        .checked_add(toc_len)
        .ok_or_else(|| format!("invalid `{}`: toc bounds overflow", label))?;
    if toc_offset < body_start || toc_end != bytes.len() {
        return Err(format!("invalid `{}`: invalid TOC offset/length", label));
    }

    let mut tpos = toc_offset;
    let count = read_u32_le(&bytes, &mut tpos, label)? as usize;
    if count > 200_000 {
        return Err(format!("invalid `{}`: implausible TOC count", label));
    }
    let mut toc = HashMap::with_capacity(count);
    for _ in 0..count {
        let klen = read_u32_le(&bytes, &mut tpos, label)? as usize;
        let kend = tpos
            .checked_add(klen)
            .filter(|&e| e <= bytes.len())
            .ok_or_else(|| format!("invalid `{}`: truncated TOC key", label))?;
        let key = std::str::from_utf8(&bytes[tpos..kend])
            .map_err(|_| format!("invalid `{}`: non-UTF8 TOC key", label))?
            .to_string();
        tpos = kend;
        let off = read_u64_le(&bytes, &mut tpos, label)? as usize;
        let len = read_u32_le(&bytes, &mut tpos, label)? as usize;
        let end = off
            .checked_add(len)
            .ok_or_else(|| format!("invalid `{}`: entry range overflow", label))?;
        if off < body_start || end > toc_offset {
            return Err(format!(
                "invalid `{}`: entry `{}` escapes body bounds",
                label, key
            ));
        }
        toc.insert(key, (off, len));
    }
    if tpos != bytes.len() {
        return Err(format!("invalid `{}`: trailing bytes after TOC", label));
    }

    Ok(StdMetaBundle {
        bytes,
        target_fp,
        toc,
    })
}

/// Parses and cryptographically verifies a `std_meta.bin` byte buffer (strictly fail-closed!).
pub fn decode_std_meta_bundle_verified(
    bytes: Vec<u8>,
    expected_target_fp: &str,
) -> Result<StdMetaBundle, String> {
    decode_blob_bundle_verified(
        bytes,
        STD_META_BUNDLE_MAGIC,
        expected_target_fp,
        STD_META_BUNDLE_FILE,
    )
}

/// Parses and cryptographically verifies a `std_fn_meta.bin` byte buffer (strictly fail-closed!).
pub fn decode_std_fn_bundle_verified(
    bytes: Vec<u8>,
    expected_target_fp: &str,
) -> Result<StdMetaBundle, String> {
    decode_blob_bundle_verified(
        bytes,
        STD_FN_META_BUNDLE_MAGIC,
        expected_target_fp,
        STD_FN_META_BUNDLE_FILE,
    )
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct BundleCacheKey {
    path: PathBuf,
    target_fp: String,
    len: u64,
    mtime_nanos: u128,
}

static BUNDLE_CACHE: OnceLock<Mutex<HashMap<BundleCacheKey, Arc<StdMetaBundle>>>> = OnceLock::new();

#[cfg(not(target_arch = "wasm32"))]
fn load_bundle_cached_impl(
    dir: &Path,
    filename: &str,
    expected_magic: &[u8; 10],
    target_fp: &str,
) -> Result<Option<Arc<StdMetaBundle>>, String> {
    let path = dir.join(filename);
    let meta = match std::fs::metadata(&path) {
        Ok(m) if m.is_file() => m,
        Ok(_) => return Ok(None),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("failed to stat `{}`: {}", path.display(), e)),
    };
    let canon = std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
    let mtime_nanos = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let key = BundleCacheKey {
        path: canon,
        target_fp: target_fp.to_string(),
        len: meta.len(),
        mtime_nanos,
    };
    let cache = BUNDLE_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock()
        && let Some(hit) = guard.get(&key)
    {
        return Ok(Some(Arc::clone(hit)));
    }
    let bytes = std::fs::read(&path)
        .map_err(|e| format!("failed to read `{}`: {}", path.display(), e))?;
    let bundle = Arc::new(decode_blob_bundle_verified(
        bytes,
        expected_magic,
        target_fp,
        filename,
    )?);
    if let Ok(mut guard) = cache.lock() {
        if guard.len() >= 16 {
            guard.clear();
        }
        guard.insert(key, Arc::clone(&bundle));
    }
    Ok(Some(bundle))
}

/// Loads and verifies `<dir>/std_meta.bin` (package metas ONLY) into the process-global cache.
#[cfg(not(target_arch = "wasm32"))]
pub fn load_std_meta_bundle_cached(
    dir: &Path,
    target_fp: &str,
) -> Result<Option<Arc<StdMetaBundle>>, String> {
    load_bundle_cached_impl(dir, STD_META_BUNDLE_FILE, STD_META_BUNDLE_MAGIC, target_fp)
}

/// Lazily loads and verifies `<dir>/std_fn_meta.bin` (`std_` fn deltas) into the process-global cache.
#[cfg(not(target_arch = "wasm32"))]
pub fn load_std_fn_bundle_cached(
    dir: &Path,
    target_fp: &str,
) -> Result<Option<Arc<StdMetaBundle>>, String> {
    load_bundle_cached_impl(
        dir,
        STD_FN_META_BUNDLE_FILE,
        STD_FN_META_BUNDLE_MAGIC,
        target_fp,
    )
}

#[cfg(target_arch = "wasm32")]
pub fn load_std_meta_bundle_cached(
    _dir: &Path,
    _target_fp: &str,
) -> Result<Option<Arc<StdMetaBundle>>, String> {
    Ok(None)
}

#[cfg(target_arch = "wasm32")]
pub fn load_std_fn_bundle_cached(
    _dir: &Path,
    _target_fp: &str,
) -> Result<Option<Arc<StdMetaBundle>>, String> {
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pkg_meta::build_pkg_meta;

    #[test]
    fn std_meta_bundle_roundtrips_and_rejects_tamper_and_target_mismatch() {
        let prog = taut_syntax::parse("pub pure fn id(x Int) Int { x }").expect("parse");
        let meta = build_pkg_meta(&prog, "std.core", None);
        let mut pkgs = BTreeMap::new();
        pkgs.insert("std_core__deadbeef01234567".to_string(), meta.clone());

        let raw = encode_std_meta_bundle("aarch64-macos-64", &pkgs).expect("encode pkg");
        let bundle = decode_std_meta_bundle_verified(raw.clone(), "aarch64-macos-64")
            .expect("decode valid pkg");
        assert_eq!(bundle.pkg_count(), 1);
        assert_eq!(
            bundle.get_pkg_meta("std_core__deadbeef01234567").unwrap(),
            Some(meta)
        );
        assert!(bundle.get_pkg_meta("missing").unwrap().is_none());

        let mut fns = BTreeMap::new();
        let mut delta = ItemCheckDelta::default();
        delta.expected_node_count = 7;
        fns.insert("std_deadbeef".to_string(), bin_codec::to_vec(&delta).unwrap());
        let raw_fn = encode_std_fn_bundle("aarch64-macos-64", &fns).expect("encode fn");
        let fn_bundle = decode_std_fn_bundle_verified(raw_fn, "aarch64-macos-64")
            .expect("decode valid fn");
        assert_eq!(fn_bundle.entry_count(), 1);
        assert_eq!(
            fn_bundle.get_fn_delta("std_deadbeef").unwrap().unwrap().expected_node_count,
            7
        );

        // 1-bit tamper -> fail-closed SHA-256 rejection!
        let mut bad = raw.clone();
        let idx = bad.len() - 5;
        bad[idx] ^= 0x01;
        let err = decode_std_meta_bundle_verified(bad, "aarch64-macos-64").unwrap_err();
        assert!(err.contains("SHA-256 mismatch"), "got: {}", err);

        // Wrong target -> fail-closed target mismatch rejection!
        let err_t = decode_std_meta_bundle_verified(raw, "x86_64-linux-64").unwrap_err();
        assert!(err_t.contains("target mismatch"), "got: {}", err_t);
    }
}
