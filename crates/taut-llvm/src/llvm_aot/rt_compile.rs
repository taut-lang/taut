//! In-process on-demand Pure-Taut runtime compiler & `DEF-124` symbol sanitizer (`D-74` Wave 2).
//!
//! Replaces all 6 retired checked-in `crates/taut-rt-src/ir/*.ll` blobs (`-106,887` LOC):
//!   - Compiles the embedded `.taut` source packages from `taut-rt-src` in-process using the
//!     current compiler's own front-end, verifier, MIR lowerer, and LLVM IR emitter (zero
//!     pre-installed `taut` binary, zero network access, zero filesystem dependency on repo CWD).
//!   - Enforces strict `DEF-124` symbol isolation: EVERY non-`@ffi.export` helper function and
//!     global is forced to `internal` linkage AND prefixed `@__taut_rt_priv_<unit>__<sym>`, so
//!     runtime helpers (even when promoted to `hidden` across `rt_parallel` chunks) can NEVER
//!     collide with user symbols such as `ObjPtr.is_null` / `ObjPtr.addr`.
//!   - Caches compiled IR in two tiers: in-process `OnceLock` (`< 0.01 ms`) + persistent
//!     content-addressed `TAUT_CACHE_DIR/rt_ir_v2_<tag>_<hash24>.ll` (`< 1 ms` warm hit).

use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock};
use taut_syntax::ast::Item;
use taut_syntax::{TargetCfg, eval_cfg_attrs_checked, expand_program, parse_with_file_id};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PureRtUnit {
    RtCore,
    CoreAbi,
    SyncAbi,
    PalDarwin,
    PalLinux,
    PalWindows,
}

impl PureRtUnit {
    pub fn tag(self) -> &'static str {
        match self {
            Self::RtCore => "rt_core",
            Self::CoreAbi => "core_abi",
            Self::SyncAbi => "sync_abi",
            Self::PalDarwin => "pal_darwin",
            Self::PalLinux => "pal_linux",
            Self::PalWindows => "pal_windows",
        }
    }

    pub fn compile_target(self) -> &'static str {
        match self {
            Self::RtCore | Self::CoreAbi | Self::SyncAbi | Self::PalLinux => "linux-x86_64",
            Self::PalDarwin => "macos-arm64",
            Self::PalWindows => "windows-x86_64",
        }
    }

    pub fn sources(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Self::RtCore => taut_rt_src::RT_CORE_TAUT_SRCS,
            Self::CoreAbi => taut_rt_src::RT_CORE_ABI_TAUT_SRCS,
            Self::SyncAbi => taut_rt_src::RT_SYNC_ABI_TAUT_SRCS,
            Self::PalDarwin | Self::PalLinux | Self::PalWindows => taut_rt_src::RT_PAL_TAUT_SRCS,
        }
    }

    pub fn required_exports(self) -> &'static [&'static str] {
        match self {
            Self::RtCore => taut_rt_src::RT_CORE_EXPORTS,
            Self::CoreAbi => taut_rt_src::RT_CORE_ABI_EXPORTS,
            Self::SyncAbi => taut_rt_src::RT_SYNC_ABI_EXPORTS,
            Self::PalDarwin | Self::PalLinux | Self::PalWindows => taut_rt_src::RT_PAL_EXPORTS,
        }
    }

    pub fn rename_exports(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Self::CoreAbi => taut_rt_src::RT_CORE_ABI_RENAME_EXPORTS,
            Self::SyncAbi => taut_rt_src::RT_SYNC_ABI_RENAME_EXPORTS,
            _ => &[],
        }
    }

    fn is_pal(self) -> bool {
        matches!(self, Self::PalDarwin | Self::PalLinux | Self::PalWindows)
    }
}

/// Content-addressed digest for a single `PureRtUnit` (depends only on compiler version,
/// embedded `.taut` sources, and export contract — zero compilation required).
pub fn unit_cache_digest(unit: PureRtUnit) -> String {
    let mut h = Sha256::new();
    h.update(b"pure-rt-ir-v2-def124\0");
    h.update(env!("CARGO_PKG_VERSION").as_bytes());
    h.update(b"\0");
    h.update(unit.tag().as_bytes());
    h.update(b"\0");
    h.update(unit.compile_target().as_bytes());
    h.update(b"\0");
    for (name, body) in unit.sources() {
        h.update(name.as_bytes());
        h.update(b"\0");
        h.update(body.as_bytes());
        h.update(b"\0");
    }
    for exp in unit.required_exports() {
        h.update(exp.as_bytes());
        h.update(b"\0");
    }
    for (old_s, new_s) in unit.rename_exports() {
        h.update(old_s.as_bytes());
        h.update(b"->");
        h.update(new_s.as_bytes());
        h.update(b"\0");
    }
    let dig = h.finalize();
    dig.iter().map(|b| format!("{:02x}", b)).collect()
}

fn mem_cache() -> &'static Mutex<HashMap<PureRtUnit, Arc<String>>> {
    static CACHE: OnceLock<Mutex<HashMap<PureRtUnit, Arc<String>>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

fn disk_cache_path(unit: PureRtUnit, digest: &str) -> Option<PathBuf> {
    if taut_syntax::cache::disk_cache_disabled() {
        return None;
    }
    let dir = taut_syntax::cache::build_cache_dir().join("rt_ir_v2");
    Some(dir.join(format!("{}_{}.ll", unit.tag(), &digest[..24])))
}

/// Returns the sanitized, `DEF-124`-isolated LLVM IR for `unit`, compiling in-process on cold
/// cache miss and caching in both process memory and `TAUT_CACHE_DIR`.
pub fn get_or_compile_pure_rt_ir(unit: PureRtUnit) -> Result<Arc<String>, String> {
    if let Ok(guard) = mem_cache().lock() {
        if let Some(hit) = guard.get(&unit) {
            return Ok(Arc::clone(hit));
        }
    }

    let digest = unit_cache_digest(unit);
    let disk_path = disk_cache_path(unit, &digest);
    if let Some(ref path) = disk_path {
        if let Ok(cached) = std::fs::read_to_string(path) {
            if cached.starts_with("; taut-pure-rt-ir-v2 ") && cached.contains(&digest[..24]) {
                taut_syntax::cache::touch_if_stale(path);
                let arc = Arc::new(cached);
                if let Ok(mut guard) = mem_cache().lock() {
                    guard.insert(unit, Arc::clone(&arc));
                }
                return Ok(arc);
            }
        }
    }

    // Compile on a dedicated 16 MiB-stack worker thread so:
    //  1. Caller's thread-local `ACTIVE_TARGET_CFG` is never clobbered.
    //  2. Deep verification/MIR passes never overflow small Rust test-runner stacks.
    let compiled = std::thread::Builder::new()
        .name(format!("taut-rt-compile-{}", unit.tag()))
        .stack_size(16 * 1024 * 1024)
        .spawn(move || compile_unit_fresh(unit, &digest))
        .map_err(|e| format!("failed to spawn runtime compiler thread for {}: {e}", unit.tag()))?
        .join()
        .map_err(|_| format!("runtime compiler thread panicked for {}", unit.tag()))??;

    if let Some(ref path) = disk_path {
        if let Some(parent) = path.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        let tmp = path.with_extension(format!(
            "ll.tmp.{}.{:x}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0)
        ));
        if std::fs::write(&tmp, &compiled).is_ok() {
            if std::fs::rename(&tmp, path).is_err() {
                let _ = std::fs::remove_file(&tmp);
            }
        }
    }

    let arc = Arc::new(compiled);
    if let Ok(mut guard) = mem_cache().lock() {
        guard.insert(unit, Arc::clone(&arc));
    }
    Ok(arc)
}

fn compile_unit_fresh(unit: PureRtUnit, digest: &str) -> Result<String, String> {
    let target_str = unit.compile_target();
    let target_cfg = TargetCfg::from_target_str(target_str);
    taut_syntax::set_active_target_cfg(Some(target_cfg));

    let srcs = unit.sources();
    let mut merged = parse_with_file_id("", 0)
        .map_err(|e| format!("failed to initialize empty Program for {}: {}", unit.tag(), e))?;
    merged.items.clear();
    merged.source_files.clear();
    merged.source_files.reserve(srcs.len());
    let mut seen_externs: HashSet<String> = HashSet::new();

    for (idx, (rel_path, src)) in srcs.iter().enumerate() {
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
        .map_err(|e| format!("failed virtual std resolution for {}: {}", unit.tag(), e))?;
    // `packages/taut-rt*` only imports `@mem.*` / `@ffi.*` / `@verify.*` attribute declarations
    // from `std.{mem,ffi,verify}` (zero stdlib function calls). Drop non-attribute runtime items
    // injected from virtual std files (`file_id >= srcs.len()`) so `std.mem.{free,memcpy,memset,memcmp}`
    // stay out of the flat package namespace and never collide with `extern "C" fn free/memcpy/...`.
    let pkg_file_count = srcs.len() as u32;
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
        .map_err(|e| format!("failed AST expansion for {}: {}", unit.tag(), e))?;

    let vcfg = taut_verify::CheckConfig {
        use_meta_cache: false,
        ..taut_verify::CheckConfig::default()
    };
    let report = taut_verify::check_program_with_config(&merged, vcfg);
    if !report.ok {
        let errs: Vec<String> = report
            .diagnostics
            .iter()
            .take(8)
            .map(|d| format!("[{}] {}", d.code, d.message))
            .collect();
        return Err(format!(
            "embedded Pure-Taut runtime `{}` failed verification:\n{}",
            unit.tag(),
            errs.join("\n")
        ));
    }

    let resolved = crate::targets::resolve_target(target_str)
        .map_err(|e| format!("invalid Pure-Taut RT target `{}`: {}", target_str, e))?;
    let mut opts = BuildOptions::default();
    opts.output_kind = OutputKind::Object;
    opts.opt_level = "O2".to_string();
    opts.checked_overflow = matches!(unit, PureRtUnit::RtCore);
    opts.target_triple = Some(resolved.llvm_target.clone());
    opts.resolved_target = Some(resolved);
    opts.apply_verified_mir(&report.mir);

    let raw_ir = emit_llvm_ir_with_build_options(&merged, &opts)
        .map_err(|e| format!("failed LLVM IR emission for `{}`: {}", unit.tag(), e))?;

    taut_syntax::set_active_target_cfg(None);

    if matches!(unit, PureRtUnit::RtCore) {
        sanitize_rt_core_ir(&raw_ir, digest)
    } else {
        sanitize_pure_rt_module_ir(unit, &raw_ir, digest)
    }
}

fn is_llvm_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'$')
}

fn extract_at_ident_after(s: &str, at_pos: usize) -> Option<&str> {
    let bytes = s.as_bytes();
    let start = at_pos + 1;
    let mut end = start;
    while end < bytes.len() && is_llvm_ident_byte(bytes[end]) {
        end += 1;
    }
    if end > start {
        Some(&s[start..end])
    } else {
        None
    }
}

fn extract_define_sym(line: &str) -> Option<&str> {
    if !line.starts_with("define ") {
        return None;
    }
    let at = line.find('@')?;
    let sym = extract_at_ident_after(line, at)?;
    let after = at + 1 + sym.len();
    if line.as_bytes().get(after) == Some(&b'(') {
        Some(sym)
    } else {
        None
    }
}

fn extract_declare_sym(line: &str) -> Option<&str> {
    if !line.starts_with("declare ") {
        return None;
    }
    let at = line.find('@')?;
    let sym = extract_at_ident_after(line, at)?;
    let after = at + 1 + sym.len();
    if line.as_bytes().get(after) == Some(&b'(') {
        Some(sym)
    } else {
        None
    }
}

fn extract_global_def_sym(line: &str) -> Option<&str> {
    if !line.starts_with('@') {
        return None;
    }
    let sym = extract_at_ident_after(line, 0)?;
    let rest = line[1 + sym.len()..].trim_start();
    if rest.starts_with('=') {
        Some(sym)
    } else {
        None
    }
}

fn collect_at_refs(text: &str, out: &mut HashSet<String>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            if let Some(sym) = extract_at_ident_after(text, i) {
                out.insert(sym.to_string());
                i += 1 + sym.len();
                continue;
            }
        }
        i += 1;
    }
}

fn replace_at_idents(text: &str, renames: &HashMap<String, String>) -> String {
    if renames.is_empty() {
        return text.to_string();
    }
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len() + 256);
    let mut i = 0;
    let mut last = 0;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            if let Some(sym) = extract_at_ident_after(text, i) {
                let end = i + 1 + sym.len();
                if let Some(new_sym) = renames.get(sym) {
                    out.push_str(&text[last..=i]);
                    out.push_str(new_sym);
                    last = end;
                }
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out.push_str(&text[last..]);
    out
}

fn collect_meta_refs(text: &str, out: &mut Vec<usize>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'!' {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            if end > start {
                let prev_ok = i == 0 || !is_llvm_ident_byte(bytes[i - 1]);
                let next_ok = end == bytes.len() || !is_llvm_ident_byte(bytes[end]);
                if prev_ok && next_ok {
                    if let Ok(id) = text[start..end].parse::<usize>() {
                        out.push(id);
                    }
                }
                i = end;
                continue;
            }
        }
        i += 1;
    }
}

fn parse_meta_def_id(line: &str) -> Option<usize> {
    let rest = line.strip_prefix('!')?;
    let end = rest
        .bytes()
        .take_while(|b| b.is_ascii_digit())
        .count();
    if end == 0 {
        return None;
    }
    let after = rest[end..].trim_start();
    if after.starts_with('=') {
        rest[..end].parse::<usize>().ok()
    } else {
        None
    }
}

fn sanitize_rt_core_ir(raw_ll: &str, digest: &str) -> Result<String, String> {
    let lines: Vec<&str> = raw_ll.lines().collect();
    let mut extracted: HashMap<String, String> = HashMap::new();
    let mut i = 0;
    while i < lines.len() {
        let ln = lines[i];
        if let Some(sym) = extract_define_sym(ln) {
            if let Some(fn_name) = sym.strip_prefix("taut_fn_") {
                if fn_name.starts_with("taut_rt_core_") {
                    let paren_start = ln.find('(').ok_or("missing '(' in rt_core define")?;
                    let paren_end = ln[paren_start..]
                        .find(')')
                        .map(|o| paren_start + o)
                        .ok_or("missing ')' in rt_core define")?;
                    let params = &ln[paren_start + 1..paren_end];
                    let mut body = Vec::new();
                    body.push(format!(
                        "define hidden i64 @{}({}) alwaysinline nounwind willreturn {{",
                        fn_name, params
                    ));
                    i += 1;
                    while i < lines.len() {
                        body.push(lines[i].to_string());
                        if lines[i].trim() == "}" {
                            break;
                        }
                        i += 1;
                    }
                    let full_body = body.join("\n");
                    for bad in taut_rt_src::FORBIDDEN_RT_CORE_IR_CALLS {
                        if full_body.contains(&format!("@{}", bad)) {
                            return Err(format!(
                                "FAIL-CLOSED: verified runtime kernel `{}` references forbidden symbol `@{}`",
                                fn_name, bad
                            ));
                        }
                    }
                    if full_body.contains(" call ") {
                        return Err(format!(
                            "FAIL-CLOSED: verified runtime kernel `{}` contains non-leaf call in LLVM IR",
                            fn_name
                        ));
                    }
                    extracted.insert(fn_name.to_string(), full_body);
                }
            }
        }
        i += 1;
    }

    let mut missing = Vec::new();
    for &exp in taut_rt_src::RT_CORE_EXPORTS {
        if !extracted.contains_key(exp) {
            missing.push(exp);
        }
    }
    if !missing.is_empty() {
        return Err(format!(
            "missing exported runtime microkernel IR functions: {:?}",
            missing
        ));
    }

    let mut out = String::with_capacity(raw_ll.len());
    out.push_str(&format!(
        "; taut-pure-rt-ir-v2 rt_core {}\n\
         ; Compiled on demand in-process from embedded packages/taut-rt-core/*.taut ({} kernels).\n\n",
        &digest[..24],
        taut_rt_src::RT_CORE_EXPORTS.len()
    ));
    for (idx, &exp) in taut_rt_src::RT_CORE_EXPORTS.iter().enumerate() {
        if idx > 0 {
            out.push_str("\n\n");
        }
        out.push_str(&extracted[exp]);
    }
    out.push('\n');
    Ok(out)
}

fn is_cold_diag_sym(sym: &str) -> bool {
    const COLD_KEYS: &[&str] = &[
        "rt_err_",
        "rt_trap_",
        "rt_panic_",
        "rt_pure_panic",
        "rt_pure_assert_fail",
        "rt_pure_overflow_trap",
        "rt_tg_host_unsupported",
        "rt_cow_",
        "rt_trace_cow_",
        "rt_drop_wl_push_slow",
        "rt_rc_register_drop",
        "rt_rc_freeze_immortal",
        "rt_immortal_",
        "rt_freeze_wl_",
        "taut_cow_record_abi",
        "taut_drop_wl_push_slow_abi",
        "taut_rc_register_drop",
    ];
    COLD_KEYS.iter().any(|k| sym.contains(k))
}

fn strip_attr_group_and_add_attrs(header: &str, fn_attrs: &str) -> String {
    let trimmed = header.trim_end();
    let without_brace = trimmed.strip_suffix('{').unwrap_or(trimmed).trim_end();
    let cleaned = if let Some(hash_idx) = without_brace.rfind(" #") {
        let after = &without_brace[hash_idx + 2..];
        if !after.is_empty() && after.bytes().all(|b| b.is_ascii_digit()) {
            without_brace[..hash_idx].trim_end()
        } else {
            without_brace
        }
    } else {
        without_brace
    };
    format!("{} {} {{", cleaned, fn_attrs)
}

fn force_define_internal(header: &str) -> String {
    if header.starts_with("define internal ") {
        header.to_string()
    } else if let Some(rest) = header.strip_prefix("define hidden ") {
        format!("define internal {}", rest)
    } else if let Some(rest) = header.strip_prefix("define linkonce_odr ") {
        format!("define internal {}", rest)
    } else if let Some(rest) = header.strip_prefix("define dso_local ") {
        format!("define internal {}", rest)
    } else if let Some(rest) = header.strip_prefix("define ") {
        format!("define internal {}", rest)
    } else {
        header.to_string()
    }
}

fn ensure_global_internal(gline: &str) -> String {
    let Some((lhs, rhs)) = gline.split_once('=') else {
        return gline.to_string();
    };
    let r = rhs.trim_start();
    if r.starts_with("private ") || r.starts_with("internal ") {
        gline.to_string()
    } else {
        format!("{} = internal {}", lhs.trim_end(), r)
    }
}

fn sanitize_pure_rt_module_ir(
    unit: PureRtUnit,
    raw_ll: &str,
    digest: &str,
) -> Result<String, String> {
    let tag = unit.tag();
    let required_exports = unit.required_exports();
    let required_set: HashSet<&str> = required_exports.iter().copied().collect();
    let rename_map: HashMap<String, String> = unit
        .rename_exports()
        .iter()
        .map(|(old_s, new_s)| ((*old_s).to_string(), (*new_s).to_string()))
        .collect();

    let lines: Vec<&str> = raw_ll.lines().collect();
    let mut decl_lines: Vec<String> = Vec::new();
    let mut global_lines: Vec<(String, String)> = Vec::new();
    let mut meta_map: BTreeMap<usize, String> = BTreeMap::new();
    let mut fn_blocks: Vec<(String, String)> = Vec::new();

    let mut i = 0;
    while i < lines.len() {
        let ln = lines[i];
        if ln.starts_with("target triple =")
            || ln.starts_with("target datalayout =")
            || ln.starts_with("attributes #")
            || ln.starts_with("source_filename")
        {
            i += 1;
            continue;
        }
        if ln.starts_with("declare ") {
            decl_lines.push(ln.to_string());
            i += 1;
            continue;
        }
        if let Some(gname) = extract_global_def_sym(ln) {
            global_lines.push((gname.to_string(), ln.to_string()));
            i += 1;
            continue;
        }
        if let Some(mid) = parse_meta_def_id(ln) {
            meta_map.insert(mid, ln.to_string());
            i += 1;
            continue;
        }
        if let Some(raw_sym) = extract_define_sym(ln) {
            let fn_attrs = if is_cold_diag_sym(raw_sym) {
                "cold minsize optsize nounwind"
            } else {
                "nounwind"
            };
            let clean_def = strip_attr_group_and_add_attrs(ln, fn_attrs);
            let mut block = Vec::new();
            block.push(clean_def);
            i += 1;
            while i < lines.len() {
                block.push(lines[i].to_string());
                if lines[i].trim() == "}" {
                    break;
                }
                i += 1;
            }
            // Drop compiler-emitted `linkonce_odr` `taut_rt_overflow_trap`
            if raw_sym == "taut_rt_overflow_trap" {
                i += 1;
                continue;
            }
            let sym = rename_map
                .get(raw_sym)
                .cloned()
                .unwrap_or_else(|| raw_sym.to_string());
            let joined = replace_at_idents(&block.join("\n"), &rename_map);
            fn_blocks.push((sym, joined));
        }
        i += 1;
    }

    let by_sym: HashMap<&str, &str> = fn_blocks
        .iter()
        .map(|(s, b)| (s.as_str(), b.as_str()))
        .collect();
    let missing: Vec<&str> = required_exports
        .iter()
        .copied()
        .filter(|s| !by_sym.contains_key(s))
        .collect();
    if !missing.is_empty() {
        return Err(format!(
            "[{}] missing required runtime exports: {:?}",
            tag, missing
        ));
    }

    // Reachability pruning from `required_exports`
    let mut kept: HashSet<String> = HashSet::new();
    let mut work: Vec<String> = required_exports.iter().map(|s| (*s).to_string()).collect();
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

    // Fail-closed invariant checks (before private symbol renaming)
    if unit.is_pal() {
        if let Some(clock_blk) = by_sym.get("taut_fn_pal_time_now_ns") {
            for bad in taut_rt_src::FORBIDDEN_CLOCK_CALLS {
                if clock_blk.contains(bad) {
                    return Err(format!(
                        "[{}] FAIL-CLOSED: `pal_time_now_ns` must be zero-heap, found `{}`",
                        tag, bad
                    ));
                }
            }
        }
        for zfn in taut_rt_src::ZERO_COPY_NO_MALLOC_PAL_EXPORTS {
            if let Some(zblk) = by_sym.get(zfn) {
                if zblk.contains("@malloc") {
                    return Err(format!(
                        "[{}] FAIL-CLOSED: zero-copy PAL export `{}` must NOT call @malloc",
                        tag, zfn
                    ));
                }
            }
        }
    }
    if matches!(unit, PureRtUnit::CoreAbi) {
        for fname in [
            "taut_int_to_text",
            "taut_rt_print_float",
            "taut_rt_print_float_part",
        ] {
            if let Some(fblk) = by_sym.get(fname) {
                if fblk.contains("taut_cstruct_alloc") || fblk.contains("taut_rc_alloc") {
                    return Err(format!(
                        "[{}] FAIL-CLOSED: `{}` must stack-promote scratch without heap alloc",
                        tag, fname
                    ));
                }
            }
        }
        // FPD-012 fail-closed wait-free hot-path audit: `taut_rc_lookup_drop_abi` (and every
        // internal callee reachable from it) MUST NEVER acquire any lock or allocate heap memory!
        let mut wf_seen: HashSet<String> = HashSet::new();
        let mut wf_work: Vec<String> = vec!["taut_rc_lookup_drop_abi".to_string()];
        const FORBIDDEN_WAITFREE_DROP_CALLS: &[&str] = &[
            "@taut_drops_lock_abi",
            "@taut_drops_unlock_abi",
            "@pthread_mutex_lock",
            "@malloc",
            "@calloc",
            "@realloc",
            "@free",
            "@taut_rc_alloc",
        ];
        while let Some(cur) = wf_work.pop() {
            if !wf_seen.insert(cur.clone()) {
                continue;
            }
            if let Some(fblk) = by_sym.get(cur.as_str()) {
                for bad in FORBIDDEN_WAITFREE_DROP_CALLS {
                    if fblk.contains(bad) {
                        return Err(format!(
                            "[{}] FAIL-CLOSED FPD-012: wait-free drop lookup `{}` (reachable from `taut_rc_lookup_drop_abi`) must NOT reference `{}`",
                            tag, cur, bad
                        ));
                    }
                }
                let mut refs = HashSet::new();
                collect_at_refs(fblk, &mut refs);
                for r in refs {
                    if by_sym.contains_key(r.as_str()) && !wf_seen.contains(&r) {
                        wf_work.push(r);
                    }
                }
            }
        }
    }

    let kept_raw_blocks: Vec<(&str, &str)> = fn_blocks
        .iter()
        .filter(|(sym, _)| kept.contains(sym))
        .map(|(s, b)| (s.as_str(), b.as_str()))
        .collect();

    if unit.is_pal()
        && kept_raw_blocks
            .iter()
            .any(|(_, b)| b.contains("@taut_cstruct_alloc"))
    {
        return Err(format!(
            "[{}] FAIL-CLOSED: PAL IR must stack-promote all @ffi.repr(C) buffers (found @taut_cstruct_alloc)",
            tag
        ));
    }

    // Collect referenced globals transitively (globals can reference other globals)
    let global_by_name: HashMap<&str, &str> = global_lines
        .iter()
        .map(|(n, l)| (n.as_str(), l.as_str()))
        .collect();
    let mut referenced_syms: HashSet<String> = HashSet::new();
    for (_, b) in &kept_raw_blocks {
        collect_at_refs(b, &mut referenced_syms);
    }
    let mut gwork: Vec<String> = referenced_syms
        .iter()
        .filter(|s| global_by_name.contains_key(s.as_str()))
        .cloned()
        .collect();
    let mut kept_globals_set: HashSet<String> = HashSet::new();
    while let Some(g) = gwork.pop() {
        if !kept_globals_set.insert(g.clone()) {
            continue;
        }
        if let Some(gline) = global_by_name.get(g.as_str()) {
            let mut grefs = HashSet::new();
            collect_at_refs(gline, &mut grefs);
            for r in grefs {
                referenced_syms.insert(r.clone());
                if global_by_name.contains_key(r.as_str()) && !kept_globals_set.contains(&r) {
                    gwork.push(r);
                }
            }
        }
    }

    // DEF-124 strict isolation: EVERY non-export function and EVERY runtime global is forced to
    // `internal` linkage AND prefixed with `__taut_rt_priv_<tag>__`.
    let priv_prefix = format!("__taut_rt_priv_{}__", tag);
    let mut priv_renames: HashMap<String, String> = HashMap::new();
    for (sym, _) in &kept_raw_blocks {
        if !required_set.contains(sym) {
            priv_renames.insert((*sym).to_string(), format!("{}{}", priv_prefix, sym));
        }
    }
    for (gname, _) in &global_lines {
        if kept_globals_set.contains(gname) && !required_set.contains(gname.as_str()) {
            priv_renames.insert(gname.clone(), format!("{}{}", priv_prefix, gname));
        }
    }

    let mut isolated_globals: Vec<String> = Vec::new();
    for (gname, gline) in &global_lines {
        if kept_globals_set.contains(gname) {
            let renamed = replace_at_idents(gline, &priv_renames);
            isolated_globals.push(ensure_global_internal(&renamed));
        }
    }

    let mut isolated_blocks: Vec<String> = Vec::with_capacity(kept_raw_blocks.len());
    for (sym, body) in &kept_raw_blocks {
        let renamed = replace_at_idents(body, &priv_renames);
        if required_set.contains(sym) {
            isolated_blocks.push(renamed);
        } else {
            let mut lines_iter = renamed.lines();
            let first = lines_iter.next().unwrap_or("");
            let forced_first = force_define_internal(first);
            let mut rebuilt = String::with_capacity(renamed.len() + 16);
            rebuilt.push_str(&forced_first);
            for rest_ln in lines_iter {
                rebuilt.push('\n');
                rebuilt.push_str(rest_ln);
            }
            isolated_blocks.push(rebuilt);
        }
    }
    let body_text = isolated_blocks.join("\n\n");

    // Fail-closed DEF-124 audit on final emitted functions: ZERO non-export external defines!
    for line in body_text.lines() {
        if let Some(sym) = extract_define_sym(line) {
            if line.starts_with("define internal ") {
                if !sym.starts_with(&priv_prefix) {
                    return Err(format!(
                        "[{}] FAIL-CLOSED DEF-124: internal helper `@{}` missing private prefix `{}`",
                        tag, sym, priv_prefix
                    ));
                }
            } else if !required_set.contains(sym) {
                return Err(format!(
                    "[{}] FAIL-CLOSED DEF-124: leaked non-export external runtime symbol `@{}`",
                    tag, sym
                ));
            }
        }
    }

    // Keep only referenced external declarations
    let mut final_refs: HashSet<String> = HashSet::new();
    collect_at_refs(&body_text, &mut final_refs);
    for g in &isolated_globals {
        collect_at_refs(g, &mut final_refs);
    }
    let mut defined_final: HashSet<String> = HashSet::new();
    for (sym, _) in &kept_raw_blocks {
        if let Some(r) = priv_renames.get(*sym) {
            defined_final.insert(r.clone());
        } else {
            defined_final.insert((*sym).to_string());
        }
    }
    for (gname, _) in &global_lines {
        if kept_globals_set.contains(gname) {
            if let Some(r) = priv_renames.get(gname) {
                defined_final.insert(r.clone());
            } else {
                defined_final.insert(gname.clone());
            }
        }
    }

    let mut seen_decls: HashSet<String> = HashSet::new();
    let mut used_decls: Vec<String> = Vec::new();
    for d in &decl_lines {
        let renamed_d = replace_at_idents(d, &rename_map);
        let Some(sym) = extract_declare_sym(&renamed_d) else {
            continue;
        };
        if final_refs.contains(sym)
            && !defined_final.contains(sym)
            && seen_decls.insert(sym.to_string())
        {
            used_decls.push(renamed_d);
        }
    }
    if final_refs.contains("taut_rt_overflow_trap")
        && !seen_decls.contains("taut_rt_overflow_trap")
        && !defined_final.contains("taut_rt_overflow_trap")
    {
        used_decls.push("declare void @taut_rt_overflow_trap(i64) cold noreturn".to_string());
    }

    // Transitive metadata pruning
    let mut used_meta_ids: BTreeSet<usize> = BTreeSet::new();
    let mut meta_work: Vec<usize> = Vec::new();
    collect_meta_refs(&body_text, &mut meta_work);
    while let Some(mid) = meta_work.pop() {
        if !used_meta_ids.insert(mid) {
            continue;
        }
        if let Some(mline) = meta_map.get(&mid) {
            if let Some((_, rhs)) = mline.split_once('=') {
                collect_meta_refs(rhs, &mut meta_work);
            }
        }
    }

    let mut out = String::with_capacity(body_text.len() + 4096);
    out.push_str(&format!(
        "; taut-pure-rt-ir-v2 {} {}\n\
         ; Compiled on demand in-process ({} exported C-ABI symbols, DEF-124 isolated).\n\n",
        tag,
        &digest[..24],
        required_exports.len()
    ));
    if !used_decls.is_empty() {
        for d in &used_decls {
            out.push_str(d);
            out.push('\n');
        }
        out.push('\n');
    }
    if !isolated_globals.is_empty() {
        for g in &isolated_globals {
            out.push_str(g);
            out.push('\n');
        }
        out.push('\n');
    }
    out.push_str(&body_text);
    if !used_meta_ids.is_empty() {
        out.push_str("\n\n");
        for mid in &used_meta_ids {
            if let Some(mline) = meta_map.get(mid) {
                out.push_str(mline);
                out.push('\n');
            }
        }
    } else {
        out.push('\n');
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn pure_rt_warm_cache_hit_is_instant() {
        let ir1 = get_or_compile_pure_rt_ir(PureRtUnit::RtCore).expect("compile RtCore");
        let t0 = Instant::now();
        let ir2 = get_or_compile_pure_rt_ir(PureRtUnit::RtCore).expect("warm hit RtCore");
        let elapsed_us = t0.elapsed().as_micros();
        assert!(Arc::ptr_eq(&ir1, &ir2), "expected in-process OnceLock cache hit");
        assert!(
            elapsed_us < 5_000,
            "warm in-process cache hit took {}us (expected < 5ms)",
            elapsed_us
        );
    }

    #[test]
    fn def181_pal_windows_verifies_and_compiles_without_cast_traps() {
        let ir = get_or_compile_pure_rt_ir(PureRtUnit::PalWindows)
            .expect("compile PureRtUnit::PalWindows");
        assert!(
            !ir.contains("cast out of range"),
            "DEF-181: PalWindows Pure-Taut RT must emit zero checked-cast traps"
        );
    }
}
