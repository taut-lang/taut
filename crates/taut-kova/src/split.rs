//! Per-package KIR splitting, canonical rodata/microkernel scoping, and optional cross-unit
//! small-leaf inline cloning for `--backend kova`.
//!
//! Splits a monolithic verified Kova KIR module into self-contained per-package KIR units so:
//! 1. Each package compiles independently through `libkova` / `kova` one unit at a time,
//!    keeping backend peak RSS bounded by a single package rather than the entire program.
//! 2. Unchanged packages produce byte-for-byte identical KIR (canonical per-unit `@str_*`
//!    renumbering + stable package-slug prefixes) and hit the content-addressed `.o` cache
//!    (`cache=(N-1)/N obj` on Edit-1L).
//! 3. Zero duplicate symbols at link time: each unit owns its primary user functions, gets
//!    unit-scoped copies of referenced `@__kova_mk_*` / `@__kova_cold_*` microkernels and
//!    `data @str_*` blobs, and shares `@__kova_drop_*` helpers via one dedicated helper unit.
//! 4. At `-O3`, tiny non-recursive cross-unit leaf helpers are cloned as unit-local
//!    `@__kova_inl_<tag>_<orig>` copies for direct calls only (preserving `sym_addr` identity)
//!    so cross-package inlining parity matches monolithic `-O3` builds.

use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::path::Path;
use taut_syntax::{Item, Program};

/// Package ownership metadata extracted from a prepared Taut AST `Program`.
#[derive(Debug, Clone, Default)]
pub struct KovaPkgMap {
    /// Lowered MIR/AST function name -> package ID (`program.file_packages[file_id]`).
    pub fn_packages: BTreeMap<String, u32>,
    /// Package ID -> canonical cache bucket slug (stable across runs & projects).
    pub pkg_buckets: BTreeMap<u32, String>,
    /// Functions originating from standard library source files (`std/` or `<std:...>`).
    pub std_fns: BTreeSet<String>,
}

fn is_std_source_file(path: &str) -> bool {
    path.starts_with("<std:")
        || path.starts_with("std/")
        || path.starts_with("std\\")
        || path.contains("/std/")
        || path.contains("\\std\\")
}

const KOVA_SHARD_UID_FLAG: u32 = 0x8000_0000;
const KOVA_SHARD_MIN_PROGRAM_PKGS: usize = 4;
const KOVA_SHARD_MIN_PROGRAM_FNS: usize = 200;
const KOVA_SHARD_PKG_FN_THRESHOLD: usize = 32;
const KOVA_SHARD_MAX_FNS_PER_FILE: usize = 64;

fn fnv1a64(s: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn encode_kova_cgu_uid(pkg_id: u32, shard_id: u32) -> u32 {
    if shard_id == 0 || pkg_id >= 0xFFFF {
        pkg_id
    } else {
        KOVA_SHARD_UID_FLAG | ((pkg_id & 0xFFFF) << 12) | (shard_id & 0xFFF)
    }
}

fn stable_file_shard_key(path: &str) -> String {
    let norm = path.replace('\\', "/");
    let parts: Vec<&str> = norm.split('/').filter(|p| !p.is_empty()).collect();
    if parts.len() >= 2 {
        format!("{}/{}", parts[parts.len() - 2], parts[parts.len() - 1])
    } else {
        norm
    }
}

fn alloc_kova_shard_id(seed: u64, used: &mut BTreeSet<u32>) -> u32 {
    let mut cand = ((seed % 4094) as u32) + 1;
    for _ in 0..4094 {
        if used.insert(cand) {
            return cand;
        }
        cand = (cand % 4094) + 1;
    }
    1
}

/// Extract per-function compilation-unit IDs and canonical cache bucket slugs from `prog`.
///
/// For large multi-package programs (`>= 4` packages and `> 200` fns), oversized packages
/// (`> 32` fns) are deterministically sharded by source file (and giant single files `> 64` fns
/// sub-sharded deterministically by function name, mirroring `taut-llvm`'s CGU sharding) so
/// parallel workers stay balanced without mega-package tail stragglers and untouched files
/// retain 100% `.o` cache hit rates on Edit-1-Line.
pub fn extract_kova_pkg_map(prog: &Program) -> KovaPkgMap {
    let mut type_packages: BTreeMap<String, u32> = BTreeMap::new();
    let mut type_files: BTreeMap<String, u32> = BTreeMap::new();
    let mut type_is_std: BTreeSet<String> = BTreeSet::new();
    for item in &prog.items {
        let (tname, fid) = match item {
            Item::Record(r) => (&r.name, r.span.file_id),
            Item::Enum(e) => (&e.name, e.span.file_id),
            _ => continue,
        };
        let pid = prog.file_packages.get(fid as usize).copied().unwrap_or(0);
        type_packages.insert(tname.clone(), pid);
        type_files.insert(tname.clone(), fid);
        if prog
            .source_files
            .get(fid as usize)
            .is_some_and(|sf| is_std_source_file(sf))
        {
            type_is_std.insert(tname.clone());
        }
    }

    // Pass 1: Resolve each function's owning `(pkg_id, file_id)` and count package/file sizes.
    let mut fn_owners: Vec<(String, u32, u32, bool)> = Vec::new();
    let mut pkg_fn_counts: BTreeMap<u32, usize> = BTreeMap::new();
    let mut pkg_file_fn_counts: BTreeMap<u32, BTreeMap<u32, usize>> = BTreeMap::new();
    for item in &prog.items {
        if let Item::Fn(f) = item {
            // Route synthetic `file_id == 0` derived methods (`__m__<Type>__<method>` or
            // `__i__<Type>__<Iface>__<method>`) to their defining type's package & file (`DEF-75`).
            let synthetic_owner_ty = if f.span.file_id == 0 {
                f.name
                    .strip_prefix("__m__")
                    .or_else(|| f.name.strip_prefix("__i__"))
                    .and_then(|rest| rest.split("__").next())
            } else {
                None
            };
            let pkg_id = synthetic_owner_ty
                .and_then(|ot| type_packages.get(ot).copied())
                .unwrap_or_else(|| {
                    prog.file_packages
                        .get(f.span.file_id as usize)
                        .copied()
                        .unwrap_or(0)
                });
            let owner_fid = synthetic_owner_ty
                .and_then(|ot| type_files.get(ot).copied())
                .unwrap_or(f.span.file_id);
            let is_std = synthetic_owner_ty
                .map(|ot| type_is_std.contains(ot))
                .unwrap_or_else(|| {
                    prog.source_files
                        .get(f.span.file_id as usize)
                        .is_some_and(|sf| is_std_source_file(sf))
                });
            *pkg_fn_counts.entry(pkg_id).or_insert(0) += 1;
            *pkg_file_fn_counts
                .entry(pkg_id)
                .or_default()
                .entry(owner_fid)
                .or_insert(0) += 1;
            fn_owners.push((f.name.clone(), pkg_id, owner_fid, is_std));
        }
    }

    // Pass 2: Deterministically plan file-level shards for oversized packages in large builds.
    let mut file_shards: BTreeMap<(u32, u32), Vec<u32>> = BTreeMap::new();
    let mut pkg_buckets: BTreeMap<u32, String> = BTreeMap::new();
    let enable_sharding = pkg_fn_counts.len() >= KOVA_SHARD_MIN_PROGRAM_PKGS
        && fn_owners.len() > KOVA_SHARD_MIN_PROGRAM_FNS;

    if enable_sharding {
        for (&pid, &total) in &pkg_fn_counts {
            if total <= KOVA_SHARD_PKG_FN_THRESHOLD || pid >= 0xFFFF {
                continue;
            }
            let Some(fmap) = pkg_file_fn_counts.get(&pid) else {
                continue;
            };
            let mut files: Vec<(String, u32, usize)> = fmap
                .iter()
                .map(|(&fid, &cnt)| {
                    let raw = prog
                        .source_files
                        .get(fid as usize)
                        .map(|s| s.as_str())
                        .unwrap_or("");
                    (stable_file_shard_key(raw), fid, cnt)
                })
                .collect();
            files.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
            let mut used_shards: BTreeSet<u32> = BTreeSet::new();
            if files.len() >= 2 {
                for (fkey, fid, cnt) in files {
                    let raw = prog
                        .source_files
                        .get(fid as usize)
                        .map(|s| s.as_str())
                        .unwrap_or("pkg");
                    let stem = Path::new(raw)
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("pkg");
                    let seed = fnv1a64(&fkey);
                    if cnt <= KOVA_SHARD_MAX_FNS_PER_FILE {
                        let s = alloc_kova_shard_id(seed, &mut used_shards);
                        let uid = encode_kova_cgu_uid(pid, s);
                        pkg_buckets.insert(uid, taut_syntax::cache::bucket_slug(stem, &fkey));
                        file_shards.insert((pid, fid), vec![s]);
                    } else {
                        let n_sub = ((cnt + 47) / 48).clamp(2, 16);
                        let mut subs = Vec::with_capacity(n_sub);
                        for k in 0..n_sub {
                            let s = alloc_kova_shard_id(
                                seed ^ (k as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
                                &mut used_shards,
                            );
                            let uid = encode_kova_cgu_uid(pid, s);
                            let sub_stem = format!("{}_s{:02}", stem, k);
                            let sub_canon = format!("{}#s{}", fkey, k);
                            pkg_buckets
                                .insert(uid, taut_syntax::cache::bucket_slug(&sub_stem, &sub_canon));
                            subs.push(s);
                        }
                        file_shards.insert((pid, fid), subs);
                    }
                }
            } else if total > 48
                && let Some((fkey, fid, _)) = files.first()
            {
                let raw = prog
                    .source_files
                    .get(*fid as usize)
                    .map(|s| s.as_str())
                    .unwrap_or("pkg");
                let stem = Path::new(raw)
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("pkg");
                let seed = fnv1a64(fkey);
                let n_sub = ((total + 47) / 48).clamp(2, 16);
                let mut subs = Vec::with_capacity(n_sub);
                for k in 0..n_sub {
                    let s = alloc_kova_shard_id(
                        seed ^ (k as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
                        &mut used_shards,
                    );
                    let uid = encode_kova_cgu_uid(pid, s);
                    let sub_stem = format!("{}_s{:02}", stem, k);
                    let sub_canon = format!("{}#s{}", fkey, k);
                    pkg_buckets.insert(uid, taut_syntax::cache::bucket_slug(&sub_stem, &sub_canon));
                    subs.push(s);
                }
                file_shards.insert((pid, *fid), subs);
            }
        }
    }

    let resolve_uid = |pid: u32, fid: u32, sym_name: &str| -> u32 {
        if let Some(shards) = file_shards.get(&(pid, fid)) {
            if shards.len() == 1 {
                encode_kova_cgu_uid(pid, shards[0])
            } else {
                let idx = (fnv1a64(sym_name) as usize) % shards.len();
                encode_kova_cgu_uid(pid, shards[idx])
            }
        } else {
            pid
        }
    };

    let mut fn_packages: BTreeMap<String, u32> = BTreeMap::new();
    let mut std_fns: BTreeSet<String> = BTreeSet::new();
    for (fname, pkg_id, owner_fid, is_std) in fn_owners {
        let uid = resolve_uid(pkg_id, owner_fid, &fname);
        if is_std {
            std_fns.insert(fname.clone());
        }
        fn_packages.insert(fname, uid);
    }
    for item in &prog.items {
        if let Item::Const(c) = item
            && c.is_mutable_static()
        {
            // Route `@static_global` / `@thread_local` address accessors to the static's defining
            // unit so each mutable static is emitted in exactly ONE split object unit (`DEF-81`).
            let (_, acc) = super::lower_ops::static_global_sym_and_accessor(&c.name);
            let pkg_id = prog
                .file_packages
                .get(c.span.file_id as usize)
                .copied()
                .unwrap_or(0);
            let uid = resolve_uid(pkg_id, c.span.file_id, &acc);
            fn_packages.insert(acc.clone(), uid);
            if prog
                .source_files
                .get(c.span.file_id as usize)
                .is_some_and(|sf| is_std_source_file(sf))
            {
                std_fns.insert(acc);
            }
        }
    }

    let mut pkg_files: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    for (fid, sf) in prog.source_files.iter().enumerate() {
        let pkg_id = prog.file_packages.get(fid).copied().unwrap_or(0);
        pkg_files.entry(pkg_id).or_default().push(sf.clone());
    }

    for (pkg_id, mut files) in pkg_files {
        files.sort();
        let first = files.first().map(String::as_str).unwrap_or("pkg");
        let stem = Path::new(first)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("pkg");
        let canon = files.join("|");
        pkg_buckets.insert(pkg_id, taut_syntax::cache::bucket_slug(stem, &canon));
    }

    KovaPkgMap {
        fn_packages,
        pkg_buckets,
        std_fns,
    }
}

/// Maps every MIR function symbol and every `@static_global` / `@thread_local` accessor symbol
/// to its owning package ID for per-package KIR splitting (`DEF-81`).
pub(crate) fn populate_kir_fn_to_pkg_from_mir(
    mir: &taut_mir::MirProgram,
    pm: KovaPkgMap,
    rename_main: bool,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> (BTreeMap<String, u32>, BTreeMap<u32, String>) {
    let mut kir_fn_to_pkg: BTreeMap<String, u32> = BTreeMap::new();
    for f in &mir.functions {
        let ksym = super::types::kir_fn_symbol_name(&f.name, rename_main, meta);
        let pid = pm.fn_packages.get(&f.name).copied().unwrap_or(0);
        kir_fn_to_pkg.insert(ksym, pid);
    }
    for gname in mir.static_globals.keys() {
        let (_, acc) = super::lower_ops::static_global_sym_and_accessor(gname);
        let pid = pm.fn_packages.get(&acc).copied().unwrap_or(0);
        kir_fn_to_pkg.insert(acc, pid);
    }
    (kir_fn_to_pkg, pm.pkg_buckets)
}

/// One self-contained KIR compilation unit produced by `split_kir_by_package`.
#[derive(Debug, Clone)]
pub struct KirUnit {
    /// Stable unit tag (`u<8hex>`) used to scope internal `data`/`__kova_mk_*`/`__kova_inl_*` symbols.
    pub unit_tag: String,
    /// Human-readable canonical cache bucket slug (e.g. `main_a1b2c3d4`).
    pub bucket: String,
    /// Complete standalone KIR v0.1 text ready for `.kbc` encoding & `libkova` compilation.
    pub kir_text: String,
    /// Number of primary functions defined by this unit.
    pub primary_fns: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FnKind {
    User,
    Microkernel,
    DropHelper,
}

struct ParsedKirFn<'a> {
    name: &'a str,
    /// Full signature header line without trailing `{` (e.g. `fn @foo(i64) -> (i64) cc(c)`).
    header_sig: &'a str,
    /// Body text starting right after the opening `{` line up to and including the closing `}`.
    body_lines: &'a str,
    kind: FnKind,
    /// Instruction line count (excluding labels and closing brace) for inline-leaf sizing.
    inst_count: usize,
    /// Direct call / tailcall targets (`@sym(`) referenced in `body_lines`.
    direct_calls: Vec<&'a str>,
    /// Address-of references (`@sym` NOT followed by `(`) in `body_lines` (data blobs or fn ptrs).
    sym_addr_refs: Vec<&'a str>,
    /// All `@sym` references in `body_lines` (in deterministic order of appearance).
    all_refs: Vec<&'a str>,
    /// True if `name` calls itself directly.
    is_recursive: bool,
}

#[inline]
fn is_kir_sym_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'.'
}

pub(crate) fn short_unit_tag(bucket: &str) -> String {
    let mut h = Sha256::new();
    h.update(b"kova-unit-tag-v1\0");
    h.update(bucket.as_bytes());
    let d = h.finalize();
    format!("u{:02x}{:02x}{:02x}{:02x}", d[0], d[1], d[2], d[3])
}

/// Extract the `@symbol` name right after a prefix like `fn @` or `data @` or `extern fn @`.
fn parse_at_symbol(s: &str) -> Option<&str> {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() && is_kir_sym_cont(bytes[i]) {
        i += 1;
    }
    if i == 0 { None } else { Some(&s[..i]) }
}

/// Scan all `@sym` occurrences inside a KIR function body (zero heap allocations per symbol).
fn scan_body_symbols<'a>(body: &'a str) -> (Vec<&'a str>, Vec<&'a str>, Vec<&'a str>, usize) {
    let mut direct_calls = Vec::new();
    let mut sym_addr_refs = Vec::new();
    let mut all_refs = Vec::new();
    let mut inst_count = 0usize;
    for line in body.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty()
            || trimmed == "}"
            || trimmed.ends_with(':')
            || trimmed.starts_with("dbg.var ")
        {
            // Labels (`bb1(...):`), `dbg.var` metadata, and closing brace are not instructions.
            if trimmed.starts_with("dbg.var ") {
                continue;
            }
        } else {
            inst_count += 1;
        }
        let bytes = line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'@' {
                let start = i + 1;
                let mut end = start;
                while end < bytes.len() && is_kir_sym_cont(bytes[end]) {
                    end += 1;
                }
                if end > start {
                    let sym = &line[start..end];
                    all_refs.push(sym);
                    if end < bytes.len() && bytes[end] == b'(' {
                        direct_calls.push(sym);
                    } else {
                        sym_addr_refs.push(sym);
                    }
                    i = end;
                    continue;
                }
            }
            i += 1;
        }
    }
    (direct_calls, sym_addr_refs, all_refs, inst_count)
}

/// Strip optional leading visibility/linkage modifiers (`local`, `hidden`, `weak`, `used`)
/// from a top-level KIR global declaration, returning `(leading_prefix_with_space, rest)`.
fn strip_global_vis_prefixes(trimmed: &str) -> (&str, &str) {
    let bytes = trimmed.as_bytes();
    let mut pos = 0usize;
    loop {
        while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
            pos += 1;
        }
        let tok_start = pos;
        while pos < bytes.len() && !bytes[pos].is_ascii_whitespace() {
            pos += 1;
        }
        let tok = &trimmed[tok_start..pos];
        if matches!(tok, "local" | "hidden" | "weak" | "used") {
            while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                pos += 1;
            }
            continue;
        }
        return (&trimmed[..tok_start], &trimmed[tok_start..]);
    }
}

/// Extract the `@name` symbol from a top-level global data/bss/tls declaration line
/// (accepting optional leading visibility/linkage prefixes such as `hidden `, `local `, `weak `
/// and skipping any quoted `section "..."` attribute before `@name`).
fn parse_global_decl_sym(trimmed: &str) -> Option<&str> {
    let (_, decl_rest) = strip_global_vis_prefixes(trimmed);
    let first_tok = decl_rest.split_whitespace().next()?;
    let is_global_kw = matches!(
        first_tok,
        "data" | "data.used" | "data.mut" | "data.mut.used" | "bss" | "bss.used" | "tls" | "tls.used"
    );
    if !is_global_kw {
        return None;
    }
    let after_kw = &decl_rest[first_tok.len()..];
    let mut in_str = false;
    let mut esc = false;
    for (idx, b) in after_kw.bytes().enumerate() {
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            continue;
        }
        if b == b'"' {
            in_str = true;
        } else if b == b'@' {
            return parse_at_symbol(&after_kw[idx + 1..]);
        }
    }
    None
}

/// Extract any `@target` relocation symbol references after `=` in a verbatim global declaration
/// (e.g., `, reloc 0 @__kova_static_cstr_*`), skipping string literal bytes.
fn collect_global_reloc_targets<'a>(decl_line: &'a str, out: &mut Vec<&'a str>) {
    let Some((_, rhs)) = decl_line.split_once('=') else {
        return;
    };
    let bytes = rhs.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut in_str = false;
    while i < len {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < len {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if b == b'@' {
            if let Some(sym) = parse_at_symbol(&rhs[i + 1..]) {
                out.push(sym);
                i += 1 + sym.len();
                continue;
            }
        }
        i += 1;
    }
}

/// Parse monolithic KIR v0.1 text emitted by `lower.rs` into top-level `data`, verbatim mutable/
/// bss/tls globals, `extern fn`, and `fn` items.
fn parse_monolithic_kir<'a>(
    kir_text: &'a str,
) -> (
    HashMap<&'a str, (&'a str, &'a str)>,
    HashMap<&'a str, &'a str>,
    HashMap<&'a str, &'a str>,
    Vec<ParsedKirFn<'a>>,
) {
    let mut data_decls: HashMap<&'a str, (&'a str, &'a str)> = HashMap::new();
    let mut verbatim_globals: HashMap<&'a str, &'a str> = HashMap::new();
    let mut extern_decls: HashMap<&'a str, &'a str> = HashMap::new();
    let mut fns: Vec<ParsedKirFn<'a>> = Vec::new();

    let bytes = kir_text.as_bytes();
    let len = bytes.len();
    let mut pos = 0usize;

    while pos < len {
        let line_start = pos;
        while pos < len && bytes[pos] != b'\n' {
            pos += 1;
        }
        let line_end = pos;
        if pos < len && bytes[pos] == b'\n' {
            pos += 1;
        }
        let line = kir_text[line_start..line_end].trim_end_matches('\r');
        let trimmed = line.trim_start();
        if trimmed.is_empty() || trimmed.starts_with("module ") || trimmed.starts_with(';') {
            continue;
        }
        let (vis_prefix, decl_rest) = strip_global_vis_prefixes(trimmed);
        if let Some(rest) = decl_rest.strip_prefix("data @") {
            if let Some(name) = parse_at_symbol(rest) {
                if name.starts_with("__kova_static_cstr_") {
                    verbatim_globals.insert(name, trimmed);
                } else if let Some(eq_idx) = rest.find('=') {
                    data_decls.insert(name, (vis_prefix, rest[eq_idx + 1..].trim()));
                }
            }
            continue;
        }
        if let Some(name) = parse_global_decl_sym(trimmed) {
            verbatim_globals.insert(name, trimmed);
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("extern fn @") {
            if let Some(name) = parse_at_symbol(rest) {
                extern_decls.insert(name, trimmed);
            }
            continue;
        }
        if let Some(at_pos) = parse_fn_header_at_pos(trimmed) {
            let rest = &trimmed[at_pos + 1..];
            let Some(name) = parse_at_symbol(rest) else {
                continue;
            };
            let header_sig = trimmed.trim_end_matches('{').trim_end();
            let body_start = pos;
            // Scan forward until the closing `}` on column 0.
            let mut body_end = pos;
            while pos < len {
                let ls = pos;
                while pos < len && bytes[pos] != b'\n' {
                    pos += 1;
                }
                let le = pos;
                if pos < len && bytes[pos] == b'\n' {
                    pos += 1;
                }
                let bline = kir_text[ls..le].trim_end_matches('\r');
                body_end = pos;
                if bline == "}" {
                    break;
                }
            }
            let body_lines = &kir_text[body_start..body_end];
            let (direct_calls, sym_addr_refs, all_refs, inst_count) = scan_body_symbols(body_lines);
            let is_recursive = direct_calls.iter().any(|&c| c == name);
            let kind = if name.starts_with("__kova_mk_")
                || name.starts_with("__kova_cold_")
                || name.starts_with("kova_taut_")
                || name.starts_with("__kova_drop_clo_")
                || name.starts_with("__kova_drop_cell_")
            {
                FnKind::Microkernel
            } else if name.starts_with("__kova_drop_")
                || name.starts_with("__kova_freeze_")
                || name.starts_with("__kova_cow_clone_")
            {
                FnKind::DropHelper
            } else {
                FnKind::User
            };
            fns.push(ParsedKirFn {
                name,
                header_sig,
                body_lines,
                kind,
                inst_count,
                direct_calls,
                sym_addr_refs,
                all_refs,
                is_recursive,
            });
        }
    }

    (data_decls, verbatim_globals, extern_decls, fns)
}

/// Rewrite `@sym` tokens inside `body` using:
/// - `data_renames`: `orig_str_sym -> canonical_unit_str_sym` (all occurrences)
/// - `mk_renames`: `orig_mk_sym -> unit_scoped_mk_sym` (all occurrences)
/// - `inl_call_renames`: `orig_leaf_sym -> unit_local_inl_sym` (ONLY direct calls `@sym(`!)
/// Also records all still-external symbol references into `referenced_syms`.
fn rewrite_fn_body<'a>(
    body: &'a str,
    data_renames: &HashMap<&'a str, String>,
    mk_renames: &HashMap<&'a str, String>,
    inl_call_renames: &HashMap<&'a str, String>,
    out: &mut String,
    referenced_syms: &mut BTreeSet<&'a str>,
) {
    let bytes = body.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut copy_from = 0usize;

    while i < len {
        if bytes[i] == b'@' {
            let start = i + 1;
            let mut end = start;
            while end < len && is_kir_sym_cont(bytes[end]) {
                end += 1;
            }
            if end > start {
                let sym = &body[start..end];
                let is_direct_call = end < len && bytes[end] == b'(';
                let replacement = if let Some(r) = data_renames.get(sym) {
                    Some(r.as_str())
                } else if let Some(r) = mk_renames.get(sym) {
                    Some(r.as_str())
                } else if is_direct_call {
                    inl_call_renames.get(sym).map(String::as_str)
                } else {
                    None
                };
                if let Some(new_sym) = replacement {
                    out.push_str(&body[copy_from..start]);
                    out.push_str(new_sym);
                    copy_from = end;
                } else {
                    referenced_syms.insert(sym);
                }
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out.push_str(&body[copy_from..]);
}

/// Return the byte offset of `@` in a KIR function header (`fn[.naked][.used] [section "..."] @sym(...)`).
fn parse_fn_header_at_pos(trimmed: &str) -> Option<usize> {
    let mut offset = 0usize;
    let rest_all = trimmed;
    loop {
        let rem = &rest_all[offset..];
        let trimmed_rem = rem.trim_start();
        offset += rem.len() - trimmed_rem.len();
        let tok = trimmed_rem.split_whitespace().next()?;
        if matches!(tok, "local" | "hidden" | "weak" | "naked" | "used") {
            offset += tok.len();
            continue;
        }
        if tok != "fn" && !tok.starts_with("fn.") {
            return None;
        }
        offset += tok.len();
        break;
    }
    let after_kw = &rest_all[offset..];
    let mut in_str = false;
    let mut esc = false;
    for (idx, b) in after_kw.bytes().enumerate() {
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            continue;
        }
        if b == b'"' {
            in_str = true;
        } else if b == b'@' {
            return Some(offset + idx);
        }
    }
    None
}

/// Convert any defined function header (`fn[.naked][.used] [section "..."] @sym(...) -> (...) cc(...)`)
/// into a clean `extern fn @sym(...) -> (...) cc(...)` declaration.
fn header_to_extern_decl(header_sig: &str) -> String {
    if let Some(at_pos) = parse_fn_header_at_pos(header_sig) {
        format!("extern fn {}", &header_sig[at_pos..])
    } else {
        format!("extern {}", header_sig)
    }
}

/// Rewrite the defined symbol name in a `fn[.naked][.used] [section "..."] @orig(...) -> (...) cc(...)` header line.
fn rewrite_fn_header(header_sig: &str, orig_name: &str, new_name: &str) -> String {
    if let Some(at_pos) = parse_fn_header_at_pos(header_sig) {
        let prefix = &header_sig[..at_pos];
        let needle = format!("@{}", orig_name);
        if let Some(rest) = header_sig[at_pos..].strip_prefix(&needle) {
            return format!("{}@{}{}", prefix, new_name, rest);
        }
    }
    header_sig.to_string()
}

/// Build one standalone `KirUnit` from a primary function list, optional cloned leaf list,
/// transitive microkernels, canonicalized `data` blobs, and exact `extern fn` declarations.
#[allow(clippy::too_many_arguments)]
fn assemble_kir_unit<'a>(
    module_name: &str,
    bucket: String,
    unit_tag: String,
    primary_indices: &[usize],
    cloned_leaves: &[(&'a str, usize)],
    fns: &[ParsedKirFn<'a>],
    fn_by_name: &HashMap<&'a str, usize>,
    data_decls: &HashMap<&'a str, (&'a str, &'a str)>,
    verbatim_globals: &HashMap<&'a str, &'a str>,
    extern_decls: &HashMap<&'a str, &'a str>,
) -> KirUnit {
    // 1. Transitive closure of referenced microkernels (`__kova_mk_*`, `__kova_cold_*`, `kova_taut_*`).
    let mut unit_mk_set: BTreeSet<usize> = BTreeSet::new();
    let mut mk_queue: VecDeque<usize> = VecDeque::new();
    let seed_mk_refs = |fi: usize, q: &mut VecDeque<usize>, set: &mut BTreeSet<usize>| {
        for &r in &fns[fi].all_refs {
            if let Some(&idx) = fn_by_name.get(r)
                && fns[idx].kind == FnKind::Microkernel
                && set.insert(idx)
            {
                q.push_back(idx);
            }
        }
    };
    for &fi in primary_indices {
        seed_mk_refs(fi, &mut mk_queue, &mut unit_mk_set);
    }
    for &(_, lfi) in cloned_leaves {
        seed_mk_refs(lfi, &mut mk_queue, &mut unit_mk_set);
    }
    while let Some(mki) = mk_queue.pop_front() {
        seed_mk_refs(mki, &mut mk_queue, &mut unit_mk_set);
    }
    let mut unit_mk_indices: Vec<usize> = unit_mk_set.into_iter().collect();
    unit_mk_indices.sort_by(|&a, &b| fns[a].name.cmp(fns[b].name));

    // 2. Unit-scoped rename tables for microkernels and cloned inline leaves.
    let mut mk_renames: HashMap<&'a str, String> = HashMap::with_capacity(unit_mk_indices.len());
    for &mki in &unit_mk_indices {
        let orig = fns[mki].name;
        mk_renames.insert(orig, format!("{}_{}", orig, unit_tag));
    }
    let mut inl_call_renames: HashMap<&'a str, String> =
        HashMap::with_capacity(cloned_leaves.len());
    for &(orig, _) in cloned_leaves {
        inl_call_renames.insert(orig, format!("__kova_inl_{}_{}", unit_tag, orig));
    }

    // 3. Canonical per-unit `data` blob renumbering in deterministic order of first appearance.
    //    Ensures editing a string in Package A never shifts `@str_*` hashes in Packages B..Z!
    let mut data_renames: HashMap<&'a str, String> = HashMap::new();
    let mut ordered_data: Vec<(&'a str, String, &'a str)> = Vec::new();
    let mut collect_data = |fi: usize| {
        for &r in &fns[fi].all_refs {
            if let Some(&(vis_prefix, payload)) = data_decls.get(r)
                && !data_renames.contains_key(r)
            {
                let canon_name = format!("str_{}_{}", unit_tag, ordered_data.len());
                data_renames.insert(r, canon_name.clone());
                ordered_data.push((vis_prefix, canon_name, payload));
            }
        }
    };
    for &fi in primary_indices {
        collect_data(fi);
    }
    for &(_, lfi) in cloned_leaves {
        collect_data(lfi);
    }
    for &mki in &unit_mk_indices {
        collect_data(mki);
    }

    // 3b. Collect verbatim globals (`data.mut`/`bss`/`tls` + `c"..."` reloc targets) referenced
    //     by this unit's owning functions without renaming or duplicating across units (`DEF-81`).
    let mut unit_verbatim_globals: BTreeMap<&'a str, &'a str> = BTreeMap::new();
    let mut vg_queue: VecDeque<&'a str> = VecDeque::new();
    let mut seed_vg = |fi: usize| {
        for &r in &fns[fi].all_refs {
            if let Some(&decl_line) = verbatim_globals.get(r)
                && !unit_verbatim_globals.contains_key(r)
            {
                unit_verbatim_globals.insert(r, decl_line);
                vg_queue.push_back(r);
            }
        }
    };
    for &fi in primary_indices {
        seed_vg(fi);
    }
    for &(_, lfi) in cloned_leaves {
        seed_vg(lfi);
    }
    for &mki in &unit_mk_indices {
        seed_vg(mki);
    }
    let mut reloc_targets: Vec<&'a str> = Vec::new();
    while let Some(gname) = vg_queue.pop_front() {
        reloc_targets.clear();
        collect_global_reloc_targets(unit_verbatim_globals[gname], &mut reloc_targets);
        for &target in &reloc_targets {
            if let Some(&decl_line) = verbatim_globals.get(target)
                && !unit_verbatim_globals.contains_key(target)
            {
                unit_verbatim_globals.insert(target, decl_line);
                vg_queue.push_back(target);
            }
        }
    }

    // 4. Rewrite all function bodies into `body_buf` while recording exact post-rewrite refs.
    let est_body_cap: usize = primary_indices
        .iter()
        .map(|&i| fns[i].body_lines.len() + 96)
        .sum::<usize>()
        + cloned_leaves
            .iter()
            .map(|&(_, i)| fns[i].body_lines.len() + 96)
            .sum::<usize>()
        + unit_mk_indices
            .iter()
            .map(|&i| fns[i].body_lines.len() + 96)
            .sum::<usize>();
    let mut body_buf = String::with_capacity(est_body_cap);
    let mut defined_primary: BTreeSet<&'a str> = BTreeSet::new();
    let mut referenced_syms: BTreeSet<&'a str> = BTreeSet::new();

    for &fi in primary_indices {
        let f = &fns[fi];
        defined_primary.insert(f.name);
        let _ = writeln!(body_buf, "\n{} {{", f.header_sig);
        rewrite_fn_body(
            f.body_lines,
            &data_renames,
            &mk_renames,
            &inl_call_renames,
            &mut body_buf,
            &mut referenced_syms,
        );
    }
    for &(orig, lfi) in cloned_leaves {
        let f = &fns[lfi];
        let new_name = &inl_call_renames[orig];
        let hdr = rewrite_fn_header(f.header_sig, orig, new_name);
        let _ = writeln!(body_buf, "\n{} {{", hdr);
        rewrite_fn_body(
            f.body_lines,
            &data_renames,
            &mk_renames,
            &inl_call_renames,
            &mut body_buf,
            &mut referenced_syms,
        );
    }
    for &mki in &unit_mk_indices {
        let f = &fns[mki];
        let new_name = &mk_renames[f.name];
        let hdr = rewrite_fn_header(f.header_sig, f.name, new_name);
        let _ = writeln!(body_buf, "\n{} {{", hdr);
        rewrite_fn_body(
            f.body_lines,
            &data_renames,
            &mk_renames,
            &inl_call_renames,
            &mut body_buf,
            &mut referenced_syms,
        );
    }

    // 5. Collect exact sorted `extern fn` declarations for every referenced non-local symbol.
    let mut unit_externs: BTreeMap<&'a str, String> = BTreeMap::new();
    for &sym in &referenced_syms {
        if defined_primary.contains(sym) {
            continue;
        }
        if let Some(&ext_line) = extern_decls.get(sym) {
            unit_externs.insert(sym, ext_line.to_string());
        } else if let Some(&fi) = fn_by_name.get(sym) {
            unit_externs.insert(sym, header_to_extern_decl(fns[fi].header_sig));
        }
    }

    // 6. Assemble final unit KIR text.
    let mut kir_text = String::with_capacity(
        body_buf.len()
            + unit_verbatim_globals.len() * 80
            + ordered_data.len() * 64
            + unit_externs.len() * 64
            + 64,
    );
    let _ = writeln!(kir_text, "module \"{}_{}\"", module_name, unit_tag);
    for decl_line in unit_verbatim_globals.values() {
        let _ = writeln!(kir_text, "{}", decl_line);
    }
    for (vis_prefix, dname, payload) in &ordered_data {
        let _ = writeln!(kir_text, "{}data @{} = {}", vis_prefix, dname, payload);
    }
    for decl in unit_externs.values() {
        let _ = writeln!(kir_text, "{}", decl);
    }
    kir_text.push_str(&body_buf);

    KirUnit {
        unit_tag,
        bucket,
        kir_text,
        primary_fns: primary_indices.len(),
    }
}

/// Planned metadata for one split KIR unit (borrows parsed monolithic KIR, zero KIR text allocated
/// until `SplitKirPlan::assemble_unit` runs on a worker thread).
pub(crate) struct PlannedSplitUnit<'a> {
    pub(crate) bucket: String,
    pub(crate) unit_tag: String,
    pub(crate) primary_indices: Vec<usize>,
    pub(crate) cloned_leaves: Vec<(&'a str, usize)>,
    /// Approximate KIR body byte count for deterministic Longest-Processing-Time (LPT) scheduling.
    pub(crate) est_kir_bytes: usize,
}

/// Immutable, `Sync` split plan over monolithic KIR text so worker threads can assemble, hash,
/// encode `.kbc`, and compile independent package units concurrently without duplicating KIR.
pub(crate) struct SplitKirPlan<'a> {
    module_name: &'a str,
    data_decls: HashMap<&'a str, (&'a str, &'a str)>,
    verbatim_globals: HashMap<&'a str, &'a str>,
    extern_decls: HashMap<&'a str, &'a str>,
    fns: Vec<ParsedKirFn<'a>>,
    fn_by_name: HashMap<&'a str, usize>,
    pub(crate) units: Vec<PlannedSplitUnit<'a>>,
}

impl<'a> SplitKirPlan<'a> {
    pub(crate) fn unit_count(&self) -> usize {
        self.units.len()
    }

    /// Assemble unit `idx` into a standalone `KirUnit` (pure read-only on `&self`, thread-safe).
    pub(crate) fn assemble_unit(&self, idx: usize) -> KirUnit {
        let u = &self.units[idx];
        assemble_kir_unit(
            self.module_name,
            u.bucket.clone(),
            u.unit_tag.clone(),
            &u.primary_indices,
            &u.cloned_leaves,
            &self.fns,
            &self.fn_by_name,
            &self.data_decls,
            &self.verbatim_globals,
            &self.extern_decls,
        )
    }
}

/// Parse monolithic KIR text once and compute the deterministic per-package split plan
/// (plus shared `@__kova_drop_*` helper unit when present), without allocating per-unit KIR text.
///
/// Returns `None` if fewer than 2 distinct user packages exist (caller stays on single-unit path).
pub(crate) fn plan_split_kir_units<'a>(
    kir_text: &'a str,
    module_name: &'a str,
    kir_fn_to_pkg: &BTreeMap<String, u32>,
    pkg_buckets: &BTreeMap<u32, String>,
    inline_leaf_max_insts: usize,
) -> Option<SplitKirPlan<'a>> {
    let (data_decls, verbatim_globals, extern_decls, fns) = parse_monolithic_kir(kir_text);
    let mut fn_by_name: HashMap<&str, usize> = HashMap::with_capacity(fns.len());
    let mut drop_indices: Vec<usize> = Vec::new();
    let mut initial_fn_pkg: Vec<u32> = Vec::with_capacity(fns.len());

    for (idx, f) in fns.iter().enumerate() {
        fn_by_name.insert(f.name, idx);
        match f.kind {
            FnKind::User => {
                let pkg_id = kir_fn_to_pkg.get(f.name).copied().unwrap_or(0);
                initial_fn_pkg.push(pkg_id);
            }
            FnKind::DropHelper => {
                initial_fn_pkg.push(0);
                drop_indices.push(idx);
            }
            FnKind::Microkernel => {
                initial_fn_pkg.push(0);
            }
        }
    }

    // Kova's `emit_a64` requires `sym_addr @fn` targets to be defined in the SAME object unit
    // (external undefined function `sym_addr` is rejected). Merge any two packages connected by
    // a cross-package `sym_addr @user_fn` edge via Union-Find so function pointers stay intra-unit.
    let mut dsu_parent: BTreeMap<u32, u32> = BTreeMap::new();
    for (idx, f) in fns.iter().enumerate() {
        if f.kind == FnKind::User {
            let pid = initial_fn_pkg[idx];
            dsu_parent.entry(pid).or_insert(pid);
        }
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
    for (idx, f) in fns.iter().enumerate() {
        if f.kind != FnKind::User {
            continue;
        }
        let pid_a = initial_fn_pkg[idx];
        for &sym in &f.sym_addr_refs {
            if data_decls.contains_key(sym) || verbatim_globals.contains_key(sym) {
                continue;
            }
            if let Some(&target_idx) = fn_by_name.get(sym)
                && fns[target_idx].kind == FnKind::User
            {
                let pid_b = initial_fn_pkg[target_idx];
                let ra = dsu_find(&mut dsu_parent, pid_a);
                let rb = dsu_find(&mut dsu_parent, pid_b);
                if ra != rb {
                    let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
                    dsu_parent.insert(hi, lo);
                }
            }
        }
    }

    let mut pkg_groups: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    for (idx, f) in fns.iter().enumerate() {
        if f.kind == FnKind::User {
            let root_pkg = dsu_find(&mut dsu_parent, initial_fn_pkg[idx]);
            pkg_groups.entry(root_pkg).or_default().push(idx);
        }
    }

    if pkg_groups.len() < 2 {
        return None;
    }

    // Sort function lists deterministically inside every package for 100% cache hash stability.
    for list in pkg_groups.values_mut() {
        list.sort_by(|&a, &b| fns[a].name.cmp(fns[b].name));
    }
    drop_indices.sort_by(|&a, &b| fns[a].name.cmp(fns[b].name));

    let total_units = pkg_groups.len() + usize::from(!drop_indices.is_empty());
    let mut units: Vec<PlannedSplitUnit<'a>> = Vec::with_capacity(total_units);
    // Guard against two package IDs mapping to the same bucket string by disambiguating if needed.
    let mut used_tags: BTreeSet<String> = BTreeSet::new();

    for (pkg_id, primary_indices) in pkg_groups {
        let base_bucket = pkg_buckets
            .get(&pkg_id)
            .cloned()
            .unwrap_or_else(|| format!("{}_p{}", module_name, pkg_id));
        let mut bucket = base_bucket.clone();
        let mut unit_tag = short_unit_tag(&bucket);
        if !used_tags.insert(unit_tag.clone()) {
            bucket = format!("{}_p{}", base_bucket, pkg_id);
            unit_tag = short_unit_tag(&bucket);
            used_tags.insert(unit_tag.clone());
        }

        // Optional cross-unit small-leaf inlineable cloning (e.g. at `-O3`):
        // Replicate tiny non-recursive cross-package helpers (depth <= 2, capped at 128 leaves)
        // as unit-local `@__kova_inl_<tag>_<orig>` copies for direct calls only!
        let mut cloned_leaves: Vec<(&str, usize)> = Vec::new();
        if inline_leaf_max_insts > 0 {
            let own_set: BTreeSet<usize> = primary_indices.iter().copied().collect();
            let mut cloned_map: BTreeMap<&str, usize> = BTreeMap::new();
            let mut work: VecDeque<(usize, u8)> =
                primary_indices.iter().map(|&i| (i, 0u8)).collect();
            const MAX_CLONED_LEAVES_PER_UNIT: usize = 128;

            while let Some((fi, depth)) = work.pop_front() {
                if depth >= 2 || cloned_map.len() >= MAX_CLONED_LEAVES_PER_UNIT {
                    continue;
                }
                for &callee_name in &fns[fi].direct_calls {
                    if cloned_map.len() >= MAX_CLONED_LEAVES_PER_UNIT {
                        break;
                    }
                    if cloned_map.contains_key(callee_name) {
                        continue;
                    }
                    let Some(&ci) = fn_by_name.get(callee_name) else {
                        continue;
                    };
                    if own_set.contains(&ci) {
                        continue;
                    }
                    let cf = &fns[ci];
                    // Never clone a leaf whose body takes `sym_addr` of a function outside this unit
                    // (`emit_a64` requires function `sym_addr` targets to be defined in the same unit).
                    let has_ext_fn_addr = cf.sym_addr_refs.iter().any(|&s| {
                        !data_decls.contains_key(s)
                            && fn_by_name
                                .get(s)
                                .is_none_or(|&ti| fns[ti].kind != FnKind::Microkernel && !own_set.contains(&ti))
                    });
                    if cf.kind != FnKind::User
                        || cf.is_recursive
                        || has_ext_fn_addr
                        || cf.name == "taut_main"
                        || cf.name == "main"
                        || cf.name.starts_with("__kova_static_addr_")
                        || !cf.header_sig.starts_with("fn @")
                        || cf.inst_count > inline_leaf_max_insts
                    {
                        continue;
                    }
                    cloned_map.insert(cf.name, ci);
                    work.push_back((ci, depth + 1));
                }
            }
            cloned_leaves = cloned_map.into_iter().collect();
        }

        let est_kir_bytes: usize = primary_indices
            .iter()
            .map(|&i| fns[i].body_lines.len() + 96)
            .sum::<usize>()
            + cloned_leaves
                .iter()
                .map(|&(_, i)| fns[i].body_lines.len() + 96)
                .sum::<usize>();
        units.push(PlannedSplitUnit {
            bucket,
            unit_tag,
            primary_indices,
            cloned_leaves,
            est_kir_bytes,
        });
    }

    if !drop_indices.is_empty() {
        let drop_bucket = format!("{}_drop_helpers", module_name);
        let drop_tag = short_unit_tag(&drop_bucket);
        let est_kir_bytes: usize = drop_indices
            .iter()
            .map(|&i| fns[i].body_lines.len() + 96)
            .sum();
        units.push(PlannedSplitUnit {
            bucket: drop_bucket,
            unit_tag: drop_tag,
            primary_indices: drop_indices,
            cloned_leaves: Vec::new(),
            est_kir_bytes,
        });
    }

    Some(SplitKirPlan {
        module_name,
        data_decls,
        verbatim_globals,
        extern_decls,
        fns,
        fn_by_name,
        units,
    })
}

/// Assemble one standalone per-package `KirUnit` from a pre-filtered subset KIR string
/// containing the unit's primary functions, optional cross-unit inline-leaf candidates,
/// unit-local microkernels, `data` blobs, and `extern fn` declarations (`T3` incremental emit).
pub(crate) fn assemble_single_pkg_unit(
    sub_kir_text: &str,
    module_name: &str,
    bucket: &str,
    unit_tag: &str,
    primary_kir_names: &BTreeSet<String>,
    inline_leaf_max_insts: usize,
) -> KirUnit {
    let (data_decls, verbatim_globals, extern_decls, fns) = parse_monolithic_kir(sub_kir_text);
    let mut fn_by_name: HashMap<&str, usize> = HashMap::with_capacity(fns.len());
    let mut primary_indices: Vec<usize> = Vec::new();
    for (idx, f) in fns.iter().enumerate() {
        fn_by_name.insert(f.name, idx);
        if f.kind == FnKind::User && primary_kir_names.contains(f.name) {
            primary_indices.push(idx);
        }
    }
    primary_indices.sort_by(|&a, &b| fns[a].name.cmp(fns[b].name));

    let mut cloned_leaves: Vec<(&str, usize)> = Vec::new();
    if inline_leaf_max_insts > 0 {
        let own_set: BTreeSet<usize> = primary_indices.iter().copied().collect();
        let mut cloned_map: BTreeMap<&str, usize> = BTreeMap::new();
        let mut work: VecDeque<(usize, u8)> =
            primary_indices.iter().map(|&i| (i, 0u8)).collect();
        const MAX_CLONED_LEAVES_PER_UNIT: usize = 128;

        while let Some((fi, depth)) = work.pop_front() {
            if depth >= 2 || cloned_map.len() >= MAX_CLONED_LEAVES_PER_UNIT {
                continue;
            }
            for &callee_name in &fns[fi].direct_calls {
                if cloned_map.len() >= MAX_CLONED_LEAVES_PER_UNIT {
                    break;
                }
                if cloned_map.contains_key(callee_name) {
                    continue;
                }
                let Some(&ci) = fn_by_name.get(callee_name) else {
                    continue;
                };
                if own_set.contains(&ci) {
                    continue;
                }
                let cf = &fns[ci];
                let has_ext_fn_addr = cf.sym_addr_refs.iter().any(|&s| {
                    !data_decls.contains_key(s)
                        && fn_by_name.get(s).is_none_or(|&ti| {
                            fns[ti].kind != FnKind::Microkernel && !own_set.contains(&ti)
                        })
                });
                if cf.kind != FnKind::User
                    || cf.is_recursive
                    || has_ext_fn_addr
                    || cf.name == "taut_main"
                    || cf.name == "main"
                    || cf.name.starts_with("__kova_static_addr_")
                    || !cf.header_sig.starts_with("fn @")
                    || cf.inst_count > inline_leaf_max_insts
                {
                    continue;
                }
                cloned_map.insert(cf.name, ci);
                work.push_back((ci, depth + 1));
            }
        }
        cloned_leaves = cloned_map.into_iter().collect();
    }

    assemble_kir_unit(
        module_name,
        bucket.to_string(),
        unit_tag.to_string(),
        &primary_indices,
        &cloned_leaves,
        &fns,
        &fn_by_name,
        &data_decls,
        &verbatim_globals,
        &extern_decls,
    )
}

/// Assemble the shared helper unit (`__kova_drop_*`, `__kova_freeze_*`, `__kova_cow_clone_*`,
/// `__kova_static_addr_*`) with unit-scoped `kova_taut_*` microkernels so zero duplicate symbols
/// can ever collide with user package units (`T3` incremental emit).
pub(crate) fn assemble_shared_helper_unit(
    sub_kir_text: &str,
    module_name: &str,
    bucket: &str,
    unit_tag: &str,
    primary_syms: &BTreeSet<String>,
) -> KirUnit {
    let (data_decls, verbatim_globals, extern_decls, fns) = parse_monolithic_kir(sub_kir_text);
    let mut fn_by_name: HashMap<&str, usize> = HashMap::with_capacity(fns.len());
    let mut primary_indices: Vec<usize> = Vec::new();
    for (idx, f) in fns.iter().enumerate() {
        fn_by_name.insert(f.name, idx);
        if primary_syms.contains(f.name) {
            primary_indices.push(idx);
        }
    }
    primary_indices.sort_by(|&a, &b| fns[a].name.cmp(fns[b].name));
    assemble_kir_unit(
        module_name,
        bucket.to_string(),
        unit_tag.to_string(),
        &primary_indices,
        &[],
        &fns,
        &fn_by_name,
        &data_decls,
        &verbatim_globals,
        &extern_decls,
    )
}

/// Stream monolithic KIR text into per-package `KirUnit`s ONE unit at a time (plus a shared
/// `@__kova_drop_*` unit when drop helpers are present), never holding all split units in memory
/// simultaneously.
///
/// Returns `Ok(None)` if fewer than 2 distinct user packages exist (caller stays on single-unit path),
/// or `Ok(Some(total_units))` after invoking `on_unit(idx, total_units, unit)` for every unit.
pub fn for_each_split_kir_unit<F>(
    kir_text: &str,
    module_name: &str,
    kir_fn_to_pkg: &BTreeMap<String, u32>,
    pkg_buckets: &BTreeMap<u32, String>,
    inline_leaf_max_insts: usize,
    mut on_unit: F,
) -> Result<Option<usize>, String>
where
    F: FnMut(usize, usize, KirUnit) -> Result<(), String>,
{
    let Some(plan) = plan_split_kir_units(
        kir_text,
        module_name,
        kir_fn_to_pkg,
        pkg_buckets,
        inline_leaf_max_insts,
    ) else {
        return Ok(None);
    };
    let total_units = plan.unit_count();
    for idx in 0..total_units {
        let unit = plan.assemble_unit(idx);
        on_unit(idx, total_units, unit)?;
    }
    Ok(Some(total_units))
}

/// Partition monolithic KIR text into a `Vec<KirUnit>` (convenience wrapper over streaming
/// `for_each_split_kir_unit`).
pub fn split_kir_by_package(
    kir_text: &str,
    module_name: &str,
    kir_fn_to_pkg: &BTreeMap<String, u32>,
    pkg_buckets: &BTreeMap<u32, String>,
    inline_leaf_max_insts: usize,
) -> Option<Vec<KirUnit>> {
    let mut units = Vec::new();
    match for_each_split_kir_unit(
        kir_text,
        module_name,
        kir_fn_to_pkg,
        pkg_buckets,
        inline_leaf_max_insts,
        |_, total, u| {
            if units.capacity() < total {
                units.reserve(total - units.len());
            }
            units.push(u);
            Ok(())
        },
    ) {
        Ok(Some(_)) => Some(units),
        _ => None,
    }
}

/// Scopes module-defined internal KIR helpers (`fn @kova_taut_*`, `fn @__kova_mk_*`,
/// `fn @__kova_cold_*`, `fn @__kova_drop_*`, `fn @__kova_freeze_*`, `data @str_*`,
/// `data @__kova_enum_*`) — and, when `exported_c_symbols` is non-empty (`DEF-124`), ALL
/// non-`@ffi.export` defined functions and globals — with a deterministic module-content hash
/// prefix plus `local` (single-unit) / `hidden` (multi-unit) linkage so multiple `--lib static`
/// archives can be co-linked into the same host binary with zero symbol clashes.
pub(crate) fn scope_static_lib_internal_symbols(
    kir_text: &str,
    module_name: &str,
    exported_c_symbols: &[String],
    localize_single_unit: bool,
    kir_fn_to_pkg: &mut BTreeMap<String, u32>,
) -> String {
    let mut h = Sha256::new();
    h.update(b"kova-static-lib-scope-v2-def124\0");
    h.update(module_name.as_bytes());
    h.update(b"\0");
    h.update(kir_text.as_bytes());
    let dig = h.finalize();
    let tag: String = dig.iter().take(4).map(|b| format!("{:02x}", b)).collect();

    let exported_set: HashSet<&str> = exported_c_symbols.iter().map(|s| s.as_str()).collect();
    let isolate_all_non_exports = !exported_set.is_empty();
    let vis_kw = if localize_single_unit { "local " } else { "hidden " };

    let mut renames: HashMap<String, String> = HashMap::new();
    let mut vis_syms: HashSet<String> = HashSet::new();
    for line in kir_text.lines() {
        let trimmed = line.trim_start();
        if let Some(at_pos) = parse_fn_header_at_pos(trimmed)
            && let Some(sym) = parse_at_symbol(&trimmed[at_pos + 1..])
        {
            if let Some(rest) = sym.strip_prefix("kova_taut_") {
                let ns = format!("__ksl_{}_{}", tag, rest);
                vis_syms.insert(ns.clone());
                renames.insert(sym.to_string(), ns);
            } else if sym.starts_with("__kova_mk_")
                || sym.starts_with("__kova_cold_")
                || sym.starts_with("__kova_drop_")
                || sym.starts_with("__kova_freeze_")
                || sym.starts_with("__kova_cow_clone_")
            {
                let ns = format!("__ksl_{}_{}", tag, sym);
                vis_syms.insert(ns.clone());
                renames.insert(sym.to_string(), ns);
            } else if isolate_all_non_exports
                && !exported_set.contains(sym)
                && !trimmed.contains(".used")
                && !trimmed.starts_with("used ")
            {
                let ns = format!("__ksl_{}_{}", tag, sym);
                vis_syms.insert(ns.clone());
                renames.insert(sym.to_string(), ns);
            }
        } else if let Some(sym) = parse_global_decl_sym(trimmed)
            && !trimmed.contains(".used")
        {
            if sym.starts_with("str_")
                || sym.starts_with("__kova_enum_")
                || (isolate_all_non_exports && !exported_set.contains(sym))
            {
                let ns = format!("__ksl_{}_{}", tag, sym);
                vis_syms.insert(ns.clone());
                renames.insert(sym.to_string(), ns);
            }
        }
    }
    if renames.is_empty() {
        return kir_text.to_string();
    }

    if !kir_fn_to_pkg.is_empty() {
        let mut updated = BTreeMap::new();
        for (k, v) in std::mem::take(kir_fn_to_pkg) {
            let nk = renames.get(&k).cloned().unwrap_or(k);
            updated.insert(nk, v);
        }
        *kir_fn_to_pkg = updated;
    }

    let bytes = kir_text.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len + renames.len() * 24);
    let mut i = 0usize;
    let mut copy_from = 0usize;
    let mut in_str = false;
    while i < len {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < len {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if b == b'@' {
            let start = i + 1;
            let mut end = start;
            while end < len && is_kir_sym_cont(bytes[end]) {
                end += 1;
            }
            if end > start {
                let sym = &kir_text[start..end];
                if let Some(new_sym) = renames.get(sym) {
                    out.push_str(&kir_text[copy_from..start]);
                    out.push_str(new_sym);
                    copy_from = end;
                }
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out.push_str(&kir_text[copy_from..]);

    if !isolate_all_non_exports {
        return out;
    }
    let mut with_vis = String::with_capacity(out.len() + vis_syms.len() * 8);
    for line in out.lines() {
        let trimmed = line.trim_start();
        let needs_vis = if let Some(at_pos) = parse_fn_header_at_pos(trimmed)
            && let Some(sym) = parse_at_symbol(&trimmed[at_pos + 1..])
        {
            vis_syms.contains(sym)
                && !trimmed.starts_with("local ")
                && !trimmed.starts_with("hidden ")
        } else if let Some(sym) = parse_global_decl_sym(trimmed)
            && !trimmed.contains(".used")
            && !trimmed.starts_with("local ")
            && !trimmed.starts_with("hidden ")
        {
            vis_syms.contains(sym)
        } else {
            false
        };
        if needs_vis {
            with_vis.push_str(vis_kw);
        }
        with_vis.push_str(line);
        with_vis.push('\n');
    }
    with_vis
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_multi_pkg_kir(extra_pkg1_str: bool) -> String {
        let extra_data = if extra_pkg1_str {
            "data @str_0 = \"edited_pkg1\\00\", align 8\ndata @str_1 = \"hello_pkg1\\00\", align 8\ndata @str_2 = \"stable_pkg2\\00\", align 8\n"
        } else {
            "data @str_0 = \"hello_pkg1\\00\", align 8\ndata @str_1 = \"stable_pkg2\\00\", align 8\n"
        };
        let (p1_s, p2_s) = if extra_pkg1_str { ("str_1", "str_2") } else { ("str_0", "str_1") };
        let extra_ref = if extra_pkg1_str {
            "    %ex = sym_addr.ptr<as0> @str_0\n"
        } else {
            ""
        };
        format!(
            "module \"app\"\n\
{extra_data}\
extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)\n\
extern fn @kova_taut_list_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c)\n\
\n\
fn @taut_main() -> (i64) cc(c) {{\n\
entry():\n\
{extra_ref}\
    %s1 = sym_addr.ptr<as0> @{p1_s}\n\
    %v = const.i64 7\n\
    %r = call.i64 @taut_fn_pkg2_leaf(%v)\n\
    %cb = call.ptr<as0> @taut_fn_pkg3_maker()\n\
    %m = call.ptr<as0> @__kova_mk_list_push_i64(%s1, %r)\n\
    call.void @__kova_drop_rec_Box(%m, %cb, %v)\n\
    ret %r\n\
}}\n\
\n\
fn @taut_fn_pkg2_leaf(i64) -> (i64) cc(c) {{\n\
entry(i64 %p0):\n\
    %s2 = sym_addr.ptr<as0> @{p2_s}\n\
    %c = const.i64 1\n\
    %sum = add.nsw.i64 %p0, %c\n\
    %m2 = call.ptr<as0> @__kova_mk_list_push_i64(%s2, %sum)\n\
    ret %sum\n\
}}\n\
\n\
fn @taut_fn_pkg3_maker() -> (ptr<as0>) cc(c) {{\n\
entry():\n\
    %fp = sym_addr.ptr<as0> @taut_fn_pkg3_thunk\n\
    ret %fp\n\
}}\n\
\n\
fn @taut_fn_pkg3_thunk(i64) -> (i64) cc(c) {{\n\
entry(i64 %x):\n\
    ret %x\n\
}}\n\
\n\
fn @__kova_drop_rec_Box(ptr<as0>, ptr<as0>, i64) -> () cc(c) {{\n\
entry(ptr<as0> %p, ptr<as0> %k, i64 %c):\n\
    call.void @kova_taut_rc_dec(%p)\n\
    ret\n\
}}\n\
\n\
fn @__kova_mk_list_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(fast) {{\n\
entry(ptr<as0> %p, i64 %v):\n\
    %r = call.ptr<as0> @__kova_cold_list_push_i64(%p, %v)\n\
    ret %r\n\
}}\n\
\n\
fn @__kova_cold_list_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c) preserve(most) {{\n\
entry(ptr<as0> %p, i64 %v):\n\
    %r = call.ptr<as0> @kova_taut_list_push_i64(%p, %v)\n\
    ret %r\n\
}}\n"
        )
    }

    #[test]
    fn split_kir_zero_duplicate_symbols_cache_stability_and_sym_addr_safety() {
        let mut fn_to_pkg = BTreeMap::new();
        fn_to_pkg.insert("taut_main".to_string(), 1);
        fn_to_pkg.insert("taut_fn_pkg2_leaf".to_string(), 2);
        fn_to_pkg.insert("taut_fn_pkg3_maker".to_string(), 3);
        fn_to_pkg.insert("taut_fn_pkg3_thunk".to_string(), 3);
        let mut buckets = BTreeMap::new();
        buckets.insert(1, "pkg1_main".to_string());
        buckets.insert(2, "pkg2_math".to_string());
        buckets.insert(3, "pkg3_cb".to_string());

        let base_units = split_kir_by_package(
            &sample_multi_pkg_kir(false),
            "app",
            &fn_to_pkg,
            &buckets,
            32,
        )
        .expect("should split into 4 units (pkg1, pkg2, pkg3, drop_helpers)");
        assert_eq!(base_units.len(), 4);

        // 1. Verify ZERO duplicate global `fn @` or `data @` symbols across all units,
        //    ZERO external `sym_addr @fn`, and clean binary `.kbc` encoding!
        let mut all_defs: BTreeSet<String> = BTreeSet::new();
        for u in &base_units {
            crate::kbc::encode_kir_text_to_kbc(&u.kir_text)
                .unwrap_or_else(|e| panic!("unit `{}` failed KBC encode: {}\n{}", u.bucket, e, u.kir_text));
            let mut local_defs: BTreeSet<String> = BTreeSet::new();
            for line in u.kir_text.lines() {
                let t = line.trim_start();
                if let Some(rest) = t.strip_prefix("fn @").or_else(|| t.strip_prefix("data @")) {
                    let sym = parse_at_symbol(rest).expect("symbol name").to_string();
                    local_defs.insert(sym.clone());
                    assert!(
                        all_defs.insert(sym.clone()),
                        "duplicate global symbol `@{}` across split units!",
                        sym
                    );
                }
            }
            for line in u.kir_text.lines() {
                if let Some(idx) = line.find("sym_addr.") {
                    let rest = &line[idx..];
                    if let Some(at) = rest.find('@') {
                        let sym = parse_at_symbol(&rest[at + 1..]).expect("sym_addr target");
                        assert!(
                            local_defs.contains(sym),
                            "unit `{}` takes sym_addr of external symbol `@{}`!\n{}",
                            u.bucket,
                            sym,
                            u.kir_text
                        );
                    }
                }
            }
        }

        // 2. Verify small-leaf cloning cloned `pkg2_leaf` into `pkg1`, while REFUSING to clone
        //    `pkg3_maker` (which takes `sym_addr @taut_fn_pkg3_thunk`!).
        let u1 = base_units.iter().find(|u| u.bucket == "pkg1_main").unwrap();
        let inl_name = format!("__kova_inl_{}_taut_fn_pkg2_leaf", u1.unit_tag);
        assert!(
            u1.kir_text.contains(&format!("call.i64 @{}(", inl_name)),
            "expected direct call to cloned leaf `@{}`:\n{}",
            inl_name,
            u1.kir_text
        );
        assert!(
            u1.kir_text.contains("extern fn @taut_fn_pkg3_maker() -> (ptr<as0>) cc(c)"),
            "expected `pkg3_maker` (contains `sym_addr @fn`) to stay extern, not cloned:\n{}",
            u1.kir_text
        );

        // 3. Edit pkg1 (adding a new string literal shifting global `@str_N` indices!)
        //    and assert pkg2, pkg3 & drop_helpers KIR texts are 100% BYTE-FOR-BYTE IDENTICAL!
        let edited_units = split_kir_by_package(
            &sample_multi_pkg_kir(true),
            "app",
            &fn_to_pkg,
            &buckets,
            32,
        )
        .expect("should split edited KIR");
        for stable_bucket in ["pkg2_math", "pkg3_cb", "app_drop_helpers"] {
            let b = base_units.iter().find(|u| u.bucket == stable_bucket).unwrap();
            let e = edited_units.iter().find(|u| u.bucket == stable_bucket).unwrap();
            assert_eq!(
                b.kir_text, e.kir_text,
                "unchanged `{}` KIR drifted after adding string literal in pkg1!",
                stable_bucket
            );
        }

        // 4. Cross-package `sym_addr @fn` merges the connected packages via Union-Find so
        //    `sym_addr` never references an external function!
        let mut merged_pkgs = fn_to_pkg.clone();
        merged_pkgs.insert("taut_fn_pkg3_thunk".to_string(), 4);
        buckets.insert(4, "pkg4_thunk".to_string());
        let merged_units = split_kir_by_package(
            &sample_multi_pkg_kir(false),
            "app",
            &merged_pkgs,
            &buckets,
            32,
        )
        .expect("should still split into 4 units after merging pkg3+pkg4");
        assert_eq!(merged_units.len(), 4);
        let u3 = merged_units.iter().find(|u| u.bucket == "pkg3_cb").unwrap();
        assert!(
            u3.kir_text.contains("fn @taut_fn_pkg3_maker(")
                && u3.kir_text.contains("fn @taut_fn_pkg3_thunk("),
            "expected Union-Find to co-locate `sym_addr` caller and target in one unit:\n{}",
            u3.kir_text
        );
    }

    #[test]
    fn split_kir_scopes_pure_kir_bridge_microkernels_zero_duplicates() {
        let kir = "\
module \"bridge_split\"
extern fn @taut_rc_inc(i64) -> (i64) cc(c)

fn @taut_fn_a(ptr<as0>, ptr<as0>) -> () cc(c) {
entry(ptr<as0> %r, ptr<as0> %l):
    call.void @kova_taut_rc_inc_and_share_list_if_rec_shared(%r, %l)
    ret
}

fn @taut_fn_b(ptr<as0>, ptr<as0>) -> () cc(c) {
entry(ptr<as0> %r, ptr<as0> %l):
    call.void @kova_taut_rc_inc_and_share_list_if_rec_shared(%r, %l)
    ret
}

fn @kova_taut_rc_inc_and_share_list_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c) {
entry(ptr<as0> %r, ptr<as0> %l):
    call.void @kova_taut_mark_list_records_shared(%l)
    ret
}

fn @kova_taut_mark_list_records_shared(ptr<as0>) -> () cc(c) {
entry(ptr<as0> %p):
    %z = const.i64 0
    %_ = call.i64 @taut_rc_inc(%z)
    ret
}
";
        let mut fn_to_pkg = BTreeMap::new();
        fn_to_pkg.insert("taut_fn_a".to_string(), 1);
        fn_to_pkg.insert("taut_fn_b".to_string(), 2);
        let mut buckets = BTreeMap::new();
        buckets.insert(1, "pkg_a".to_string());
        buckets.insert(2, "pkg_b".to_string());

        let units = split_kir_by_package(kir, "bridge_split", &fn_to_pkg, &buckets, 0)
            .expect("should split into 2 package units");
        assert_eq!(units.len(), 2);

        let mut all_defs = BTreeSet::new();
        for u in &units {
            let scoped_outer = format!("kova_taut_rc_inc_and_share_list_if_rec_shared_{}", u.unit_tag);
            let scoped_inner = format!("kova_taut_mark_list_records_shared_{}", u.unit_tag);
            assert!(
                u.kir_text.contains(&format!("fn @{}(", scoped_outer))
                    && u.kir_text.contains(&format!("fn @{}(", scoped_inner))
                    && u.kir_text.contains(&format!("call.void @{}(%l)", scoped_inner))
                    && u.kir_text.contains("extern fn @taut_rc_inc(i64) -> (i64) cc(c)"),
                "unit `{}` missing scoped pure-KIR bridge helpers:\n{}",
                u.bucket,
                u.kir_text
            );
            for line in u.kir_text.lines() {
                if let Some(rest) = line.strip_prefix("fn @") {
                    let sym = rest.split('(').next().unwrap().to_string();
                    assert!(all_defs.insert(sym.clone()), "duplicate fn `@{}` across split units!", sym);
                }
            }
        }
    }

    #[test]
    fn split_kir_preserves_static_globals_tls_relocs_and_never_clones_accessors() {
        let kir = "\
module \"static_split\"
data @__kova_static_cstr_taut_static_pkg1__key = \"GOROOT\\00\", align 1
data.mut @taut_static_pkg1__cnt = \"\\29\\00\\00\\00\\00\\00\\00\\00\", align 8
bss @taut_static_pkg1__zero = 8, align 8
tls @taut_static_pkg1__tls = \"\\07\\00\\00\\00\\00\\00\\00\\00\", align 8
data.mut @taut_static_pkg1__key = \"\\00\\00\\00\\00\\00\\00\\00\\00\", align 8, reloc 0 @__kova_static_cstr_taut_static_pkg1__key

fn @__kova_static_addr_taut_static_pkg1__cnt() -> (ptr<as0>) cc(c) {
  entry:
    %p = sym_addr.ptr<as0> @taut_static_pkg1__cnt
    ret %p
}

fn @__kova_static_addr_taut_static_pkg1__zero() -> (ptr<as0>) cc(c) {
  entry:
    %p = sym_addr.ptr<as0> @taut_static_pkg1__zero
    ret %p
}

fn @__kova_static_addr_taut_static_pkg1__tls() -> (ptr<as0>) cc(c) {
  entry:
    %p = sym_addr.ptr<as0> @taut_static_pkg1__tls
    ret %p
}

fn @__kova_static_addr_taut_static_pkg1__key() -> (ptr<as0>) cc(c) {
  entry:
    %p = sym_addr.ptr<as0> @taut_static_pkg1__key
    ret %p
}

fn @taut_fn_pkg1_read() -> (i64) cc(c) {
  entry:
    %p1 = call.readonly.ptr<as0> @__kova_static_addr_taut_static_pkg1__cnt()
    %v1 = load.i64 %p1, align 8
    %p2 = call.readonly.ptr<as0> @__kova_static_addr_taut_static_pkg1__zero()
    %v2 = load.i64 %p2, align 8
    %p3 = call.readonly.ptr<as0> @__kova_static_addr_taut_static_pkg1__tls()
    %v3 = load.i64 %p3, align 8
    %p4 = call.readonly.ptr<as0> @__kova_static_addr_taut_static_pkg1__key()
    %v4 = load.i64 %p4, align 8
    %s1 = add.i64 %v1, %v2
    %s2 = add.i64 %s1, %v3
    %s3 = add.i64 %s2, %v4
    ret %s3
}

fn @taut_main() -> (i64) cc(c) {
  entry:
    %p = call.readonly.ptr<as0> @__kova_static_addr_taut_static_pkg1__cnt()
    %v = load.i64 %p, align 8
    %r = call.i64 @taut_fn_pkg1_read()
    %out = add.i64 %v, %r
    ret %out
}
";
        let mut fn_to_pkg = BTreeMap::new();
        for acc in [
            "__kova_static_addr_taut_static_pkg1__cnt",
            "__kova_static_addr_taut_static_pkg1__zero",
            "__kova_static_addr_taut_static_pkg1__tls",
            "__kova_static_addr_taut_static_pkg1__key",
            "taut_fn_pkg1_read",
        ] {
            fn_to_pkg.insert(acc.to_string(), 1);
        }
        fn_to_pkg.insert("taut_main".to_string(), 2);
        let mut buckets = BTreeMap::new();
        buckets.insert(1, "pkg_state".to_string());
        buckets.insert(2, "pkg_main".to_string());

        // Enable aggressive leaf cloning (`inline_leaf_max_insts = 64`) to prove `@__kova_static_addr_*`
        // accessors are NEVER cloned into another unit!
        let units = split_kir_by_package(kir, "static_split", &fn_to_pkg, &buckets, 64)
            .expect("should split into 2 package units");
        assert_eq!(units.len(), 2);

        let u_state = units.iter().find(|u| u.bucket == "pkg_state").expect("pkg_state unit");
        let u_main = units.iter().find(|u| u.bucket == "pkg_main").expect("pkg_main unit");

        for decl in [
            "data.mut @taut_static_pkg1__cnt",
            "bss @taut_static_pkg1__zero",
            "tls @taut_static_pkg1__tls",
            "data.mut @taut_static_pkg1__key",
            "data @__kova_static_cstr_taut_static_pkg1__key",
        ] {
            assert!(
                u_state.kir_text.contains(decl),
                "owning unit pkg_state missing `{}`:\n{}",
                decl,
                u_state.kir_text
            );
            assert!(
                !u_main.kir_text.contains(decl),
                "consumer unit pkg_main must NOT duplicate `{}`:\n{}",
                decl,
                u_main.kir_text
            );
        }
        assert!(
            u_main.kir_text.contains("extern fn @__kova_static_addr_taut_static_pkg1__cnt() -> (ptr<as0>) cc(c)")
                && !u_main.kir_text.lines().any(|l| l.starts_with("fn @__kova_static_addr_"))
                && !u_main.kir_text.contains("___kova_static_addr_"),
            "pkg_main must call static accessor as extern (never cloned!):\n{}",
            u_main.kir_text
        );
        for u in &units {
            crate::encode_kir_text_to_kbc(&u.kir_text)
                .unwrap_or_else(|e| panic!("unit `{}` failed KBC encode: {}\n{}", u.bucket, e, u.kir_text));
        }
    }

    #[test]
    fn split_kir_localizes_custom_closure_and_cell_drops_zero_external_sym_addr() {
        let kir = "\
module \"clo_cell_split\"
extern fn @taut_rc_register_drop(i64, i64, i64) -> () cc(c)
extern fn @taut_rc_alloc(i64, i64) -> (i64) cc(c)

fn @taut_fn_pkg1_make() -> (ptr<as0>) cc(c) {
entry():
    %tag = const.i64 50000
    %nw = const.i64 2
    %fp = sym_addr.ptr<as0> @__kova_drop_clo_0
    %b = stack_slot.noescape.ptr<as0> 8, align 8
    store %b, %fp, align 8
    %fpi = load.i64 %b, align 8
    %r = call.ptr<as0> @kova_taut_closure_alloc_tagged(%tag, %nw, %fpi)
    ret %r
}

fn @taut_main() -> (ptr<as0>) cc(c) {
entry():
    %tag = const.i64 50001
    %fp = sym_addr.ptr<as0> @__kova_drop_cell_1
    %b = stack_slot.noescape.ptr<as0> 8, align 8
    store %b, %fp, align 8
    %fpi = load.i64 %b, align 8
    %z = const.i64 0
    %r = call.ptr<as0> @kova_taut_cell_alloc_tagged(%tag, %fpi, %z)
    ret %r
}

fn @kova_taut_closure_alloc_tagged(i64, i64, i64) -> (ptr<as0>) cc(c) {
entry(i64 %tag, i64 %nw, i64 %df):
    %b = stack_slot.noescape.ptr<as0> 8, align 8
    %z = const.i64 0
    call.void @taut_rc_register_drop(%tag, %df, %z)
    %h = call.i64 @taut_rc_alloc(%tag, %nw)
    store %b, %h, align 8
    %p = load.ptr<as0> %b, align 8
    ret %p
}

fn @kova_taut_cell_alloc_tagged(i64, i64, i64) -> (ptr<as0>) cc(c) {
entry(i64 %tag, i64 %df, i64 %init):
    %b = stack_slot.noescape.ptr<as0> 8, align 8
    %z = const.i64 0
    call.void @taut_rc_register_drop(%tag, %df, %z)
    %c1 = const.i64 1
    %h = call.i64 @taut_rc_alloc(%tag, %c1)
    store %b, %h, align 8
    %p = load.ptr<as0> %b, align 8
    ret %p
}

fn @__kova_drop_clo_0(i64) -> (i64) cc(c) {
entry(i64 %raw):
    %b = stack_slot.noescape.ptr<as0> 8, align 8
    store %b, %raw, align 8
    %p = load.ptr<as0> %b, align 8
    call.void @__kova_drop_list_Item(%p)
    %z = const.i64 0
    ret %z
}

fn @__kova_drop_cell_1(i64) -> (i64) cc(c) {
entry(i64 %raw):
    %b = stack_slot.noescape.ptr<as0> 8, align 8
    store %b, %raw, align 8
    %p = load.ptr<as0> %b, align 8
    call.void @__kova_drop_list_Item(%p)
    %z = const.i64 0
    ret %z
}

fn @__kova_drop_list_Item(ptr<as0>) -> () cc(c) {
entry(ptr<as0> %p):
    ret
}
";
        let mut fn_to_pkg = BTreeMap::new();
        fn_to_pkg.insert("taut_fn_pkg1_make".to_string(), 1);
        fn_to_pkg.insert("taut_main".to_string(), 2);
        let mut buckets = BTreeMap::new();
        buckets.insert(1, "pkg_a".to_string());
        buckets.insert(2, "pkg_b".to_string());

        let units = split_kir_by_package(kir, "clo_cell_split", &fn_to_pkg, &buckets, 0)
            .expect("split with custom closure/cell drops");
        assert_eq!(units.len(), 3, "expected pkg_a + pkg_b + shared drop unit");

        let ua = units.iter().find(|u| u.bucket == "pkg_a").unwrap();
        let ub = units.iter().find(|u| u.bucket == "pkg_b").unwrap();
        let ud = units
            .iter()
            .find(|u| u.bucket == "clo_cell_split_drop_helpers")
            .unwrap();

        // Both pkg_a and pkg_b MUST define unit-local `@__kova_drop_{clo,cell}_*_<tag>` so
        // `sym_addr` NEVER targets an external symbol on AArch64 Mach-O/ELF!
        let local_clo = format!("__kova_drop_clo_0_{}", ua.unit_tag);
        assert!(
            ua.kir_text.contains(&format!("fn @{local_clo}("))
                && ua.kir_text.contains(&format!("sym_addr.ptr<as0> @{local_clo}"))
                && !ua.kir_text.contains("extern fn @__kova_drop_clo_0")
                && ua.kir_text.contains("extern fn @__kova_drop_list_Item("),
            "pkg_a must localize __kova_drop_clo_0 with zero external sym_addr:\n{}",
            ua.kir_text
        );
        let local_cell = format!("__kova_drop_cell_1_{}", ub.unit_tag);
        assert!(
            ub.kir_text.contains(&format!("fn @{local_cell}("))
                && ub.kir_text.contains(&format!("sym_addr.ptr<as0> @{local_cell}"))
                && !ub.kir_text.contains("extern fn @__kova_drop_cell_1")
                && ub.kir_text.contains("extern fn @__kova_drop_list_Item("),
            "pkg_b must localize __kova_drop_cell_1 with zero external sym_addr:\n{}",
            ub.kir_text
        );
        assert!(
            ud.kir_text.contains("fn @__kova_drop_list_Item(")
                && !ud.kir_text.contains("fn @__kova_drop_clo_")
                && !ud.kir_text.contains("fn @__kova_drop_cell_"),
            "shared drop unit must own only __kova_drop_list_Item:\n{}",
            ud.kir_text
        );
        for u in &units {
            crate::encode_kir_text_to_kbc(&u.kir_text)
                .unwrap_or_else(|e| panic!("unit `{}` failed KBC encode: {}\n{}", u.bucket, e, u.kir_text));
        }
    }

    #[test]
    fn extract_kova_pkg_map_shards_oversized_packages_deterministically() {
        // 1. Small program (< 4 pkgs / <= 200 fns): MUST stay 1:1 unsharded.
        let mut small_src = String::new();
        for i in 0..40 {
            small_src.push_str(&format!("fn f_{i}() Int {{ {i} }}\n"));
        }
        let mut small_prog = taut_syntax::parse(&small_src).expect("parse small");
        small_prog.source_files = vec!["pkg0/a.taut".to_string(), "pkg0/b.taut".to_string()];
        small_prog.file_packages = vec![0, 0];
        for (idx, item) in small_prog.items.iter_mut().enumerate() {
            if let Item::Fn(f) = item {
                f.span.file_id = (idx % 2) as u32;
            }
        }
        let small_map = extract_kova_pkg_map(&small_prog);
        let small_uids: BTreeSet<u32> = small_map.fn_packages.values().copied().collect();
        assert_eq!(small_uids, BTreeSet::from([0]), "small builds must stay unsharded");

        // 2. Large multi-package program (>= 4 pkgs, > 200 fns):
        //    - pkg 0 (2 files: 20 fns + 20 fns = 40 > 32) -> 2 file shards
        //    - pkg 1 (1 giant file: 100 fns > 64) -> deterministic sub-shards
        //    - pkg 2, 3, 4 (small packages: 30 fns each <= 32) -> unsharded 1:1
        let mut big_src = String::new();
        for i in 0..230 {
            big_src.push_str(&format!("fn fn_{i}() Int {{ {i} }}\n"));
        }
        let mut big_prog = taut_syntax::parse(&big_src).expect("parse big");
        big_prog.source_files = vec![
            "wasi/http.taut".to_string(),   // fid 0 -> pkg 0
            "wasi/fs.taut".to_string(),     // fid 1 -> pkg 0
            "compiler/jit.taut".to_string(),// fid 2 -> pkg 1 (giant file)
            "core/a.taut".to_string(),      // fid 3 -> pkg 2 (small)
            "vm/b.taut".to_string(),        // fid 4 -> pkg 3 (small)
            "cli/main.taut".to_string(),    // fid 5 -> pkg 4 (small)
        ];
        big_prog.file_packages = vec![0, 0, 1, 2, 3, 4];
        for (idx, item) in big_prog.items.iter_mut().enumerate() {
            if let Item::Fn(f) = item {
                f.span.file_id = match idx {
                    0..20 => 0,
                    20..40 => 1,
                    40..140 => 2,
                    140..170 => 3,
                    170..200 => 4,
                    _ => 5,
                };
            }
        }
        let map_a = extract_kova_pkg_map(&big_prog);
        let map_b = extract_kova_pkg_map(&big_prog);
        assert_eq!(map_a.fn_packages, map_b.fn_packages, "sharding must be deterministic");
        assert_eq!(map_a.pkg_buckets, map_b.pkg_buckets, "buckets must be deterministic");

        // pkg 0 files must land in 2 distinct sharded UIDs with distinct buckets.
        let uid_http = map_a.fn_packages["fn_0"];
        let uid_fs = map_a.fn_packages["fn_20"];
        assert_ne!(uid_http, uid_fs, "multi-file oversized pkg must shard by file");
        assert!(uid_http >= KOVA_SHARD_UID_FLAG && uid_fs >= KOVA_SHARD_UID_FLAG);
        assert!(map_a.pkg_buckets.contains_key(&uid_http));
        assert!(map_a.pkg_buckets.contains_key(&uid_fs));
        assert_ne!(map_a.pkg_buckets[&uid_http], map_a.pkg_buckets[&uid_fs]);

        // pkg 1 giant single file (100 fns) must split across >= 2 sub-shards.
        let jit_uids: BTreeSet<u32> = (40..140)
            .map(|i| map_a.fn_packages[&format!("fn_{i}")])
            .collect();
        assert!(jit_uids.len() >= 2, "giant single file should sub-shard, got {:?}", jit_uids);

        // Small packages (pkg 2, 3, 4) remain unsharded at their original pkg IDs.
        assert_eq!(map_a.fn_packages["fn_140"], 2);
        assert_eq!(map_a.fn_packages["fn_170"], 3);
        assert_eq!(map_a.fn_packages["fn_200"], 4);
    }

    #[test]
    fn split_kir_preserves_hidden_local_weak_global_storage_under_sharding() {
        let kir = "\
module \"staticlib_hidden_globals\"
hidden data @__ksl_aa11_str_0 = \"shared_ro\\00\", align 8
hidden bss @__ksl_aa11_g_buf = 64, align 8
hidden data.mut @__ksl_aa11_g_state = \"\\01\\00\\00\\00\\00\\00\\00\\00\", align 8
hidden tls @__ksl_aa11_g_tls = \"\\07\\00\\00\\00\\00\\00\\00\\00\", align 8
local bss @__ksl_aa11_g_local = 16, align 8
weak data.mut @__ksl_aa11_g_weak = \"\\02\\00\\00\\00\\00\\00\\00\\00\", align 8

hidden fn @__ksl_aa11_f_bss() -> (ptr<as0>) cc(c) {
entry():
    %s = sym_addr.ptr<as0> @__ksl_aa11_str_0
    %p = sym_addr.ptr<as0> @__ksl_aa11_g_buf
    ret %p
}

hidden fn @__ksl_aa11_f_mut_tls() -> (ptr<as0>) cc(c) {
entry():
    %s = sym_addr.ptr<as0> @__ksl_aa11_str_0
    %m = sym_addr.ptr<as0> @__ksl_aa11_g_state
    %t = sym_addr.ptr<as0> @__ksl_aa11_g_tls
    %l = sym_addr.ptr<as0> @__ksl_aa11_g_local
    %w = sym_addr.ptr<as0> @__ksl_aa11_g_weak
    ret %m
}
";
        let mut fn_to_pkg = BTreeMap::new();
        fn_to_pkg.insert("__ksl_aa11_f_bss".to_string(), encode_kova_cgu_uid(1, 1));
        fn_to_pkg.insert("__ksl_aa11_f_mut_tls".to_string(), encode_kova_cgu_uid(1, 2));
        let mut buckets = BTreeMap::new();
        buckets.insert(encode_kova_cgu_uid(1, 1), "shard_bss".to_string());
        buckets.insert(encode_kova_cgu_uid(1, 2), "shard_mut_tls".to_string());

        let units = split_kir_by_package(kir, "staticlib_hidden_globals", &fn_to_pkg, &buckets, 0)
            .expect("sharded split must preserve hidden/local/weak globals");
        assert_eq!(units.len(), 2);

        let u_bss = units.iter().find(|u| u.bucket == "shard_bss").unwrap();
        let u_mut = units.iter().find(|u| u.bucket == "shard_mut_tls").unwrap();

        assert!(
            u_bss.kir_text.contains("hidden bss @__ksl_aa11_g_buf = 64, align 8"),
            "hidden bss must be preserved:\n{}",
            u_bss.kir_text
        );
        assert!(
            !u_bss.kir_text.contains("hidden data.mut @__ksl_aa11_g_state"),
            "unreferenced globals must not leak across shards:\n{}",
            u_bss.kir_text
        );
        assert!(
            u_mut.kir_text.contains("hidden data.mut @__ksl_aa11_g_state =")
                && u_mut.kir_text.contains("hidden tls @__ksl_aa11_g_tls =")
                && u_mut.kir_text.contains("local bss @__ksl_aa11_g_local = 16, align 8")
                && u_mut.kir_text.contains("weak data.mut @__ksl_aa11_g_weak ="),
            "hidden/local/weak data.mut/tls/bss must all be preserved:\n{}",
            u_mut.kir_text
        );
        // Shared `hidden data` blobs must be unit-scoped with preserved `hidden ` visibility (no duplicate symbols).
        let expected_u_bss_ro = format!("hidden data @str_{}_0 =", u_bss.unit_tag);
        let expected_u_mut_ro = format!("hidden data @str_{}_0 =", u_mut.unit_tag);
        assert!(
            u_bss.kir_text.contains(&expected_u_bss_ro) && u_mut.kir_text.contains(&expected_u_mut_ro),
            "hidden data blobs must remain unit-scoped & hidden:\n{}\n---\n{}",
            u_bss.kir_text,
            u_mut.kir_text
        );
        for u in &units {
            crate::encode_kir_text_to_kbc(&u.kir_text)
                .unwrap_or_else(|e| panic!("unit `{}` failed KBC encode: {}\n{}", u.bucket, e, u.kir_text));
        }
    }
}
