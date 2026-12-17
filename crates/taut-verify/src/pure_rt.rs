//! Shared Pure-Taut Runtime Front-End Loader, Contract Digest & `@sym` IR Isolator (`D-74`).
//!
//! Single canonical source of truth consumed by both `taut-llvm::llvm_aot::rt_compile`
//! and `taut-kova::rt_compile`:
//! - Embedded `.taut` package parsing, `@target` evaluation, `ExternFn` deduplication,
//!   virtual-std attribute-only resolution (`file_id < pkg_file_count`), Go-style `file_packages`,
//!   `expand_program`, and fail-closed `check_program_with_config` with RAII `ACTIVE_TARGET_CFG`.
//! - Content-addressed length-prefixed SHA-256 contract digest hashing.
//! - Backend-agnostic `@ident` reference scanning, rewriting, reachability pruning, and
//!   `DEF-124` private symbol rename-map generation (shared between LLVM IR and Kova KIR).

use crate::{CheckConfig, CheckReport, check_program_with_config};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use taut_syntax::ast::Item;
use taut_syntax::{
    Program, TargetCfg, eval_cfg_attrs_checked, expand_program, parse_with_file_id,
};

/// RAII guard that clears thread-local `ACTIVE_TARGET_CFG` on drop (including early `?` returns).
pub struct ActiveTargetCfgGuard {
    _private: (),
}

impl ActiveTargetCfgGuard {
    pub fn enter(target_str: &str) -> Self {
        taut_syntax::set_active_target_cfg(Some(TargetCfg::from_target_str(target_str)));
        Self { _private: () }
    }
}

impl Drop for ActiveTargetCfgGuard {
    fn drop(&mut self) {
        taut_syntax::set_active_target_cfg(None);
    }
}

/// Verified embedded Pure-Taut runtime program paired with its RAII `ACTIVE_TARGET_CFG` guard.
///
/// Keep this value alive across MIR/IR emission so target-conditional lowering sees the same
/// `TargetCfg`, then drop it before post-processing or returning.
pub struct LoadedPureRtUnit {
    pub program: Program,
    pub report: CheckReport,
    _target_guard: ActiveTargetCfgGuard,
}

/// Parses, `@target`-filters, resolves virtual-std attributes, expands, and verifies an embedded
/// Pure-Taut runtime source unit (`packages/taut-rt*`) in-process.
pub fn load_and_verify_pure_rt_unit(
    tag: &str,
    target_str: &str,
    sources: &[(&str, &str)],
) -> Result<LoadedPureRtUnit, String> {
    let target_guard = ActiveTargetCfgGuard::enter(target_str);

    let mut merged = parse_with_file_id("", 0)
        .map_err(|e| format!("failed to initialize empty Program for {}: {}", tag, e))?;
    merged.items.clear();
    merged.source_files.clear();
    merged.source_files.reserve(sources.len());
    let mut seen_externs: HashSet<String> = HashSet::new();

    for (idx, (rel_path, src)) in sources.iter().enumerate() {
        let fid = idx as u32;
        merged.source_files.push((*rel_path).to_string());
        let mut fprog = parse_with_file_id(src, fid)
            .map_err(|e| format!("failed to parse embedded `{}`: {}", rel_path, e))?;
        eval_cfg_attrs_checked(&mut fprog)
            .map_err(|e| format!("failed @target eval in embedded `{}`: {}", rel_path, e))?;
        for item in fprog.items {
            match item {
                Item::Fn(ref f) if f.is_test => {}
                Item::ExternFn(ref ef) => {
                    if seen_externs.insert(ef.name.clone()) {
                        merged.items.push(item);
                    }
                }
                other => merged.items.push(other),
            }
        }
    }

    taut_syntax::virtual_std::resolve_virtual_std_imports(&mut merged)
        .map_err(|e| format!("failed virtual std resolution for {}: {}", tag, e))?;
    // `packages/taut-rt*` only imports `@mem.*` / `@ffi.*` / `@verify.*` attribute declarations
    // from `std.{mem,ffi,verify}` (zero stdlib function calls). Drop non-attribute runtime items
    // injected from virtual std files (`file_id >= sources.len()`) so `std.mem.{free,memcpy,...}`
    // stay out of the flat package namespace and never collide with `extern "C" fn free/memcpy/...`.
    let pkg_file_count = sources.len() as u32;
    merged.items.retain(|it| match it {
        Item::AttrDecl(_) => true,
        Item::Fn(f) => f.span.file_id < pkg_file_count,
        Item::ExternFn(ef) => ef.span.file_id < pkg_file_count,
        Item::Record(r) => r.span.file_id < pkg_file_count,
        Item::Enum(e) => e.span.file_id < pkg_file_count,
        Item::Interface(i) => i.span.file_id < pkg_file_count,
        Item::Impl(im) => im.span.file_id < pkg_file_count,
        Item::TypeAlias(ta) => ta.span.file_id < pkg_file_count,
        Item::Const(c) => c.span.file_id < pkg_file_count,
        _ => true,
    });
    // All sibling `.taut` files in the runtime directory belong to package `1` (Go-style D-26),
    // while any virtual std attribute files belong to distinct package IDs.
    merged.file_packages = (0..merged.source_files.len())
        .map(|i| if (i as u32) < pkg_file_count { 1 } else { (i as u32) + 2 })
        .collect();
    expand_program(&mut merged)
        .map_err(|e| format!("failed AST expansion for {}: {}", tag, e))?;

    let vcfg = CheckConfig {
        use_meta_cache: false,
        ..CheckConfig::default()
    };
    let report = check_program_with_config(&merged, vcfg);
    if !report.ok {
        let errs: Vec<String> = report
            .diagnostics
            .iter()
            .take(8)
            .map(|d| format!("[{}] {}", d.code, d.message))
            .collect();
        return Err(format!(
            "embedded Pure-Taut runtime `{}` failed verification:\n{}",
            tag,
            errs.join("\n")
        ));
    }

    Ok(LoadedPureRtUnit {
        program: merged,
        report,
        _target_guard: target_guard,
    })
}

/// Computes a domain-separated, length-prefixed SHA-256 hex digest over a Pure-Taut runtime unit's
/// cache metadata, embedded `.taut` sources, required exports, and export renames.
pub fn compute_pure_rt_contract_digest(
    domain: &str,
    pkg_version: &str,
    extra_fields: &[&str],
    sources: &[(&str, &str)],
    required_exports: &[&str],
    rename_exports: &[(&str, &str)],
) -> String {
    let mut h = Sha256::new();
    let feed = |h: &mut Sha256, s: &str| {
        h.update((s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    feed(&mut h, domain);
    feed(&mut h, pkg_version);
    h.update((extra_fields.len() as u64).to_le_bytes());
    for field in extra_fields {
        feed(&mut h, field);
    }
    h.update((sources.len() as u64).to_le_bytes());
    for (name, body) in sources {
        feed(&mut h, name);
        feed(&mut h, body);
    }
    h.update((required_exports.len() as u64).to_le_bytes());
    for exp in required_exports {
        feed(&mut h, exp);
    }
    h.update((rename_exports.len() as u64).to_le_bytes());
    for (old_s, new_s) in rename_exports {
        feed(&mut h, old_s);
        feed(&mut h, new_s);
    }
    let dig = h.finalize();
    dig.iter().map(|b| format!("{:02x}", b)).collect()
}

/// True for bytes valid in LLVM IR and Kova KIR `@symbol` identifiers.
#[inline]
pub fn is_ir_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'$')
}

/// Extracts the `@ident` symbol immediately following the `'@'` byte at `at_pos`.
pub fn extract_at_ident_after(s: &str, at_pos: usize) -> Option<&str> {
    let bytes = s.as_bytes();
    let start = at_pos + 1;
    let mut end = start;
    while end < bytes.len() && is_ir_ident_byte(bytes[end]) {
        end += 1;
    }
    if end > start {
        Some(&s[start..end])
    } else {
        None
    }
}

/// Collects every `@symbol` identifier referenced anywhere in `text`.
pub fn collect_at_refs(text: &str, out: &mut HashSet<String>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'@'
            && let Some(sym) = extract_at_ident_after(text, i)
        {
            out.insert(sym.to_string());
            i += 1 + sym.len();
            continue;
        }
        i += 1;
    }
}

/// Rewrites every `@sym` occurrence in `text` whose name appears in `renames`.
pub fn replace_at_idents(text: &str, renames: &HashMap<String, String>) -> String {
    if renames.is_empty() {
        return text.to_string();
    }
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len() + 256);
    let mut i = 0;
    let mut last = 0;
    while i < bytes.len() {
        if bytes[i] == b'@'
            && let Some(sym) = extract_at_ident_after(text, i)
        {
            let end = i + 1 + sym.len();
            if let Some(new_sym) = renames.get(sym) {
                out.push_str(&text[last..=i]);
                out.push_str(new_sym);
                last = end;
            }
            i = end;
            continue;
        }
        i += 1;
    }
    out.push_str(&text[last..]);
    out
}

/// Transitive `@sym` reachability over a symbol -> IR-body map starting from `roots`.
pub fn compute_reachable_ir_syms(
    by_sym: &HashMap<&str, &str>,
    roots: &[&str],
) -> HashSet<String> {
    let mut kept: HashSet<String> = HashSet::new();
    let mut work: Vec<String> = roots.iter().map(|s| (*s).to_string()).collect();
    while let Some(cur) = work.pop() {
        if !kept.insert(cur.clone()) {
            continue;
        }
        if let Some(body) = by_sym.get(cur.as_str()) {
            let mut refs = HashSet::new();
            collect_at_refs(body, &mut refs);
            for r in refs {
                if by_sym.contains_key(r.as_str()) && !kept.contains(&r) {
                    work.push(r);
                }
            }
        }
    }
    kept
}

/// Transitive `@sym` reachability for globals/data blobs referenced by `kept_bodies`
/// (including globals referencing other globals). Returns `(kept_globals, all_referenced_syms)`.
pub fn compute_reachable_ir_globals(
    kept_bodies: &[(&str, &str)],
    global_by_name: &HashMap<&str, &str>,
) -> (HashSet<String>, HashSet<String>) {
    let mut referenced_syms: HashSet<String> = HashSet::new();
    for (_, b) in kept_bodies {
        collect_at_refs(b, &mut referenced_syms);
    }
    let mut work: Vec<String> = referenced_syms
        .iter()
        .filter(|s| global_by_name.contains_key(s.as_str()))
        .cloned()
        .collect();
    let mut kept_globals: HashSet<String> = HashSet::new();
    while let Some(g) = work.pop() {
        if !kept_globals.insert(g.clone()) {
            continue;
        }
        if let Some(gline) = global_by_name.get(g.as_str()) {
            let mut grefs = HashSet::new();
            collect_at_refs(gline, &mut grefs);
            for r in grefs {
                referenced_syms.insert(r.clone());
                if global_by_name.contains_key(r.as_str()) && !kept_globals.contains(&r) {
                    work.push(r);
                }
            }
        }
    }
    (kept_globals, referenced_syms)
}

/// Builds the `DEF-124` private symbol rename map (`sym -> <priv_prefix><sym>`) for every
/// non-export kept function and kept global/data symbol.
pub fn build_def124_priv_renames(
    priv_prefix: &str,
    required_set: &HashSet<&str>,
    kept_fns: &[(&str, &str)],
    global_lines: &[(String, String)],
    kept_globals: &HashSet<String>,
) -> HashMap<String, String> {
    let mut priv_renames: HashMap<String, String> = HashMap::new();
    for (sym, _) in kept_fns {
        if !required_set.contains(sym) {
            priv_renames.insert((*sym).to_string(), format!("{}{}", priv_prefix, sym));
        }
    }
    for (gname, _) in global_lines {
        if kept_globals.contains(gname) && !required_set.contains(gname.as_str()) {
            priv_renames.insert(gname.clone(), format!("{}{}", priv_prefix, gname));
        }
    }
    priv_renames
}
