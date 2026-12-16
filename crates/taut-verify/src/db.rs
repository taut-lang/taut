use crate::checker::{CheckReport, ItemCheckDelta, check_program};
use crate::sync_solver::DistributedAppManifest;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use taut_syntax::{Block, Expr, ExprKind, FnDecl, Item, Pattern, Program, Stmt, TypeExpr, parse};

/// Zero-allocation `std::fmt::Write` adapter streaming directly into a SHA-256 hasher.
pub(crate) struct Sha256FmtWriter(Sha256);

impl std::fmt::Write for Sha256FmtWriter {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.0.update(s.as_bytes());
        Ok(())
    }
}

impl Sha256FmtWriter {
    pub(crate) fn new() -> Self {
        Self(Sha256::new())
    }
    pub(crate) fn update_bytes(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }
    pub(crate) fn finish_bytes(self) -> [u8; 32] {
        self.0.finalize().into()
    }
    pub(crate) fn finish_hex(self) -> String {
        format!("{:x}", self.0.finalize())
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct QueryStats {
    pub parse_hits: usize,
    pub parse_misses: usize,
    pub check_hits: usize,
    pub check_misses: usize,
    /// Number of incremental edits where file content changed but public/interface signatures did NOT change (Early Cutoff!).
    pub early_cutoffs: usize,
    /// Number of per-function verification summaries reused from cache.
    pub fn_cache_hits: usize,
    pub fn_cache_misses: usize,
}

#[derive(Clone, Default)]
pub struct IncrementalDb {
    inner: Arc<Mutex<DbInner>>,
}

#[derive(Default)]
struct DbInner {
    file_hashes: BTreeMap<String, String>,
    file_sources: BTreeMap<String, String>,
    file_sig_hashes: BTreeMap<String, String>,
    parsed_cache: BTreeMap<String, Program>,
    check_cache: BTreeMap<String, CheckReport>,
    /// Keyed by `(program_content_hash)` for merged multi-file programs (e.g. LSP overlays).
    program_report_cache: BTreeMap<String, CheckReport>,
    /// Keyed by `(module_key, env_sig_hash, fn_name, fn_body_hash)` -> cached diagnostics count & proof count.
    fn_sig_index: BTreeMap<String, (String, BTreeMap<String, String>)>,
    stats: QueryStats,
}

/// Computes a deterministic hash of all item signatures (types, records, enums, function headers,
/// contracts `requires`/`ensures`, interfaces, attrs, reactive views, streams, protocols, etc.)
/// WITHOUT function bodies.
/// When only a function body changes, `program_signature_hash` stays identical -> Early Cutoff!
pub(crate) fn hash_fn_signature(f: &taut_syntax::FnDecl, out: &mut String) {
    // Exhaustive destructuring ensures any future AST field on FnDecl triggers a compile error if unhashed.
    let taut_syntax::FnDecl {
        attrs,
        is_pub,
        is_pub_pkg,
        is_pure,
        is_async,
        is_test,
        is_unsafe,
        is_comptime,
        is_ghost,
        name,
        type_params,
        type_param_bounds,
        type_param_where,
        params,
        ret_ty,
        effects,
        requires,
        ensures,
        decreases,
        body: _,
        span: _,
    } = f;
    out.push_str(&format!(
        "fn:{}:{}:{}:{}:{}:{}:{}:{}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}\n",
        is_pub,
        is_pub_pkg,
        is_pure,
        is_async,
        is_test,
        is_unsafe,
        is_comptime,
        is_ghost,
        name,
        attrs,
        type_params,
        type_param_bounds,
        type_param_where,
        params,
        ret_ty,
        effects,
        requires,
        ensures,
        decreases,
    ));
}

pub fn program_signature_hash(prog: &Program) -> String {
    let mut sig_buf = String::new();
    sig_buf.push_str(&format!(
        "prog_meta:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}\n",
        prog.build_config, prog.file_packages, prog.file_pkg_roots, prog.test_file_ids, prog.file_visibility, prog.embedded_assets, prog.embedded_dir_consts
    ));
    for item in &prog.items {
        match item {
            Item::Import {
                is_pub,
                path,
                alias,
                kind,
                span: _,
            } => {
                sig_buf.push_str(&format!("import:{}:{}:{:?}:{:?}\n", is_pub, path, alias, kind));
            }
            Item::Macro(m) => {
                sig_buf.push_str(&format!("macro:{:?}\n", m));
            }
            Item::ComptimeBlock(b) => {
                sig_buf.push_str(&format!("comptime:{:?}\n", b));
            }
            Item::MacroCall {
                name,
                args,
                span: _,
            } => {
                sig_buf.push_str(&format!("mcall:{}:{:?}\n", name, args));
            }
            Item::TypeAlias(taut_syntax::TypeAliasDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                is_distinct,
                name,
                type_params,
                type_param_bounds,
                type_param_where,
                type_param_defaults,
                variadic_param,
                base,
                predicate,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "ta:{}:{}:{}:{}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}\n",
                    is_pub,
                    is_pub_pkg,
                    is_distinct,
                    name,
                    attrs,
                    type_params,
                    type_param_bounds,
                    type_param_where,
                    type_param_defaults,
                    variadic_param,
                    base,
                    predicate
                ));
            }
            Item::Record(taut_syntax::RecordDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                is_ghost,
                is_linear,
                name,
                type_params,
                type_param_bounds,
                type_param_where,
                type_param_defaults,
                fields,
                where_clauses,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "rec:{}:{}:{}:{}:{}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}\n",
                    is_pub,
                    is_pub_pkg,
                    is_ghost,
                    is_linear,
                    name,
                    attrs,
                    type_params,
                    type_param_bounds,
                    type_param_where,
                    type_param_defaults,
                    fields,
                    where_clauses
                ));
            }
            Item::Enum(taut_syntax::EnumDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                name,
                type_params,
                type_param_bounds,
                type_param_where,
                type_param_defaults,
                variants,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "enum:{}:{}:{}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}\n",
                    is_pub, is_pub_pkg, name, attrs, type_params, type_param_bounds, type_param_where, type_param_defaults, variants
                ));
            }
            Item::Interface(taut_syntax::InterfaceDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                name,
                type_params,
                type_param_bounds,
                type_param_where,
                supertraits,
                assoc_types,
                methods,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "iface:{}:{}:{}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}\n",
                    is_pub, is_pub_pkg, name, attrs, type_params, type_param_bounds, type_param_where, supertraits, assoc_types, methods
                ));
            }
            Item::Fn(f) => {
                hash_fn_signature(f, &mut sig_buf);
            }
            Item::ExternFn(taut_syntax::ExternFnDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                abi,
                name,
                c_symbol,
                params,
                ret_ty,
                is_variadic,
                link_lib,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "ext:{}:{}:{}:{}:{:?}:{}:{:?}:{:?}:{:?}:{:?}\n",
                    is_pub, is_pub_pkg, abi, name, c_symbol, is_variadic, link_lib, attrs, params, ret_ty
                ));
            }
            Item::Const(taut_syntax::ConstDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                storage,
                name,
                ty,
                value,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "const:{}:{}:{:?}:{}:{:?}:{:?}:{:?}\n",
                    is_pub, is_pub_pkg, storage, name, attrs, ty, value
                ));
            }
            Item::Bitfield(taut_syntax::BitfieldDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                name,
                backing_ty,
                fields,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "bf:{}:{}:{}:{:?}:{:?}:{:?}\n",
                    is_pub, is_pub_pkg, name, attrs, backing_ty, fields
                ));
            }
            Item::Union(taut_syntax::UnionDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                name,
                fields,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "union:{}:{}:{}:{:?}:{:?}\n",
                    is_pub, is_pub_pkg, name, attrs, fields
                ));
            }
            Item::AttrDecl(taut_syntax::AttrDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                name,
                canonical_name,
                params,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "attr:{}:{}:{}:{:?}:{:?}:{:?}\n",
                    is_pub, is_pub_pkg, name, canonical_name, attrs, params
                ));
            }
            Item::Impl(taut_syntax::ImplDecl {
                attrs,
                type_params,
                type_param_bounds,
                type_param_where,
                interface,
                target_ty,
                assoc_bindings,
                methods,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "impl:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}\n",
                    attrs, type_params, type_param_bounds, type_param_where, interface, target_ty, assoc_bindings
                ));
                for m in methods {
                    sig_buf.push_str("  impl_m:");
                    hash_fn_signature(m, &mut sig_buf);
                }
            }
        }
    }
    sig_buf.push_str(&format!(
        "comptime_diags:{:?}\ncomptime_artifacts:{:?}\n",
        prog.comptime_diagnostics, prog.comptime_artifacts
    ));
    let mut w = Sha256FmtWriter::new();
    write_span_agnostic_debug(&mut w, &sig_buf);
    w.finish_hex()
}

/// Computes per-function body hashes for incremental function-level tracking.
pub fn program_fn_body_hashes(prog: &Program) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for item in &prog.items {
        if let Item::Fn(f) = item {
            let mut w = Sha256FmtWriter::new();
            write_span_agnostic_debug(&mut w, &format!("{:?}", f.body));
            out.insert(f.name.clone(), w.finish_hex());
        } else if let Item::Impl(imp) = item {
            for m in &imp.methods {
                let mut w = Sha256FmtWriter::new();
                write_span_agnostic_debug(&mut w, &format!("{:?}", m.body));
                out.insert(
                    format!("{}::{}", imp.target_ty.display_name(), m.name),
                    w.finish_hex(),
                );
            }
        }
    }
    out
}

/// Hashes external `@verify.lean(...)` and `.lean`-targeting `@verify.pin(...)` inputs
/// (resolved `.lean` proof bytes, `.taut/lean4_receipt.json` bytes, and referenced `TautSpecDefs.lean`
/// bytes) into all verification caches (`verify_v*`, `fn_v*`, `.tautmeta`) so editing any Lean 4
/// file or receipt IMMEDIATELY invalidates warm caches!
pub(crate) fn hash_verify_lean_inputs_for_fn(f: &FnDecl, prog: &Program, w: &mut Sha256FmtWriter) {
    let spec_opt = if taut_prove::lean4::has_verify_lean_attr(f) {
        taut_prove::lean4::parse_verify_lean_attr(f).ok().flatten()
    } else {
        taut_prove::lean4::parse_verify_pin_lean_spec(f)
    };
    let Some(spec) = spec_opt else {
        return;
    };
    let _ = writeln!(w, "lean_ver:{}", taut_prove::lean4::lean_version_tag());
    match spec {
        taut_prove::lean4::VerifyLeanSpec::Inline { tactic, .. } => {
            let _ = writeln!(w, "lean_inline:{}:{}", f.name, tactic);
        }
        taut_prove::lean4::VerifyLeanSpec::External {
            proof_path,
            theorem,
            positional,
            ..
        } => {
            let resolved =
                taut_prove::lean4::resolve_lean_proof_path(prog, f.span.file_id, &proof_path);
            let _ = writeln!(
                w,
                "lean_ext:{}:{}:{:?}:pos={}",
                f.name,
                resolved.display(),
                theorem,
                positional
            );
            #[cfg(not(target_arch = "wasm32"))]
            {
                match std::fs::read(&resolved) {
                    Ok(bytes) => {
                        w.0.update(b"lean_bytes:");
                        w.0.update(&bytes);
                        w.0.update(b"\n");
                    }
                    Err(_) => {
                        let _ = writeln!(w, "lean_missing");
                    }
                }
                if let Some(receipt_path) =
                    taut_prove::lean4::default_lean4_receipt_path(prog, f.span.file_id)
                {
                    match std::fs::read(&receipt_path) {
                        Ok(rbytes) => {
                            w.0.update(b"lean4_receipt_bytes:");
                            w.0.update(&rbytes);
                            w.0.update(b"\n");
                            if let Ok(rec) = serde_json::from_slice::<taut_prove::lean4::Lean4Receipt>(&rbytes)
                                && let Some(root) = taut_prove::lean4::resolve_project_root_for_file(prog, f.span.file_id)
                            {
                                if !rec.spec_defs_path.is_empty() {
                                    let defs_p = {
                                        let p = std::path::Path::new(&rec.spec_defs_path);
                                        if p.is_absolute() { p.to_path_buf() } else { root.join(p) }
                                    };
                                    match std::fs::read(&defs_p) {
                                        Ok(dbytes) => {
                                            w.0.update(b"lean4_spec_defs_bytes:");
                                            w.0.update(&dbytes);
                                            w.0.update(b"\n");
                                        }
                                        Err(_) => {
                                            let _ = writeln!(w, "lean4_spec_defs_missing");
                                        }
                                    }
                                }
                                // Always hash local transitive imported `.lean` helpers referenced
                                // by receipt entries, even when `spec_defs_path` is empty!
                                for entry in &rec.entries {
                                    for (imp_rel, _) in &entry.imported_lean_files {
                                        let imp_p = {
                                            let p = std::path::Path::new(imp_rel);
                                            if p.is_absolute() { p.to_path_buf() } else { root.join(p) }
                                        };
                                        match std::fs::read(&imp_p) {
                                            Ok(ibytes) => {
                                                w.0.update(b"lean4_imp_bytes:");
                                                w.0.update(imp_rel.as_bytes());
                                                w.0.update(b":");
                                                w.0.update(&ibytes);
                                                w.0.update(b"\n");
                                            }
                                            Err(_) => {
                                                let _ = writeln!(w, "lean4_imp_missing:{}", imp_rel);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Err(_) => {
                            let _ = writeln!(w, "lean4_receipt_missing");
                        }
                    }
                }
            }
        }
    }
}

pub fn program_full_hash(prog: &Program) -> String {
    crate::db_disk::program_full_hash_parallel(prog)
}

impl IncrementalDb {
    pub fn new() -> Self {
        Self::default()
    }

    /// Set or update a source file. Returns `true` if content actually changed.
    pub fn set_file(&self, path: impl Into<String>, source: impl Into<String>) -> bool {
        let path = path.into();
        let source = source.into();
        let hash = sha256_hex(source.as_bytes());
        let mut inner = self.inner.lock().unwrap();
        let changed = inner.file_hashes.get(&path) != Some(&hash);
        if changed {
            inner.file_hashes.insert(path.clone(), hash);
            inner.file_sources.insert(path, source);
        }
        changed
    }

    /// Memoized `parse(file)` query keyed by content hash (Salsa-style early cutoff).
    pub fn parse_file(&self, path: &str) -> Result<Program, String> {
        let (hash, src) = {
            let mut inner = self.inner.lock().unwrap();
            let h = inner
                .file_hashes
                .get(path)
                .cloned()
                .ok_or_else(|| format!("file `{}` not registered in IncrementalDb", path))?;
            if let Some(cached) = inner.parsed_cache.get(&h).cloned() {
                inner.stats.parse_hits += 1;
                return Ok(cached);
            }
            let s = inner.file_sources.get(path).cloned().unwrap_or_default();
            (h, s)
        };
        self.parse_snapshot(path, hash, &src)
    }

    fn parse_snapshot(&self, path: &str, hash: String, src: &str) -> Result<Program, String> {
        let prog = parse(src).map_err(|e| e.to_string())?;
        let new_sig = program_signature_hash(&prog);
        let mut inner = self.inner.lock().unwrap();
        inner.stats.parse_misses += 1;
        if inner.file_hashes.get(path).map(|h| h.as_str()) == Some(hash.as_str()) {
            if let Some(prev_sig) = inner.file_sig_hashes.get(path) {
                if prev_sig == &new_sig {
                    inner.stats.early_cutoffs += 1;
                }
            }
            inner.file_sig_hashes.insert(path.to_string(), new_sig);
        }
        inner.parsed_cache.insert(hash, prog.clone());
        Ok(prog)
    }

    /// Memoized `check_program(file)` query keyed by content hash.
    /// Captures `(source_hash, parsed_or_source)` atomically under one snapshot lock so a
    /// concurrent `set_file` update can never cause revision B's report to be cached under hash A.
    pub fn check_file(&self, path: &str) -> Result<CheckReport, String> {
        let (hash, cached_prog, src) = {
            let mut inner = self.inner.lock().unwrap();
            let h = inner
                .file_hashes
                .get(path)
                .cloned()
                .ok_or_else(|| format!("file `{}` not registered in IncrementalDb", path))?;
            if let Some(cached) = inner.check_cache.get(&h).cloned() {
                inner.stats.check_hits += 1;
                return Ok(cached);
            }
            if let Some(prog) = inner.parsed_cache.get(&h).cloned() {
                inner.stats.parse_hits += 1;
                (h, Some(prog), None)
            } else {
                let s = inner.file_sources.get(path).cloned().unwrap_or_default();
                (h, None, Some(s))
            }
        };
        let prog = match cached_prog {
            Some(p) => p,
            None => self.parse_snapshot(path, hash.clone(), src.as_deref().unwrap_or(""))?,
        };
        let report = self.check_program_incremental(path, &prog);
        let mut inner = self.inner.lock().unwrap();
        inner.check_cache.insert(hash, report.clone());
        Ok(report)
    }

    /// Checks a pre-loaded (possibly multi-file merged) `Program` with signature-level early cutoff
    /// and per-function change tracking (ideal for `taut lsp` live edits).
    pub fn check_program_incremental(&self, module_key: &str, prog: &Program) -> CheckReport {
        let full_hash = program_full_hash(prog);
        let sig_hash = program_signature_hash(prog);
        let fn_bodies = program_fn_body_hashes(prog);
        {
            let mut inner = self.inner.lock().unwrap();
            if let Some(cached) = inner.program_report_cache.get(&full_hash).cloned() {
                inner.stats.check_hits += 1;
                inner.stats.fn_cache_hits += fn_bodies.len();
                return cached;
            }
            if let Some((prev_sig, prev_bodies)) = inner.fn_sig_index.get(module_key).cloned() {
                if prev_sig == sig_hash {
                    inner.stats.early_cutoffs += 1;
                    for (fname, bhash) in &fn_bodies {
                        if prev_bodies.get(fname) == Some(bhash) {
                            inner.stats.fn_cache_hits += 1;
                        } else {
                            inner.stats.fn_cache_misses += 1;
                        }
                    }
                } else {
                    inner.stats.fn_cache_misses += fn_bodies.len();
                }
            } else {
                inner.stats.fn_cache_misses += fn_bodies.len();
            }
        }
        // Full verification leverages thread-safe persistent L1 VC cache + fast L0
        let report = check_program(prog);
        let mut inner = self.inner.lock().unwrap();
        inner.stats.check_misses += 1;
        inner.fn_sig_index.insert(module_key.to_string(), (sig_hash, fn_bodies));
        if inner.program_report_cache.len() > 64 {
            inner.program_report_cache.clear();
        }
        inner.program_report_cache.insert(full_hash, report.clone());
        report
    }

    pub fn manifest_for_file(&self, path: &str) -> Result<Option<DistributedAppManifest>, String> {
        Ok(self.check_file(path)?.manifest)
    }

    pub fn stats(&self) -> QueryStats {
        self.inner.lock().unwrap().stats.clone()
    }

    pub fn vc_cache_entries(&self) -> usize {
        crate::smt::vc_cache_len()
    }
}

/// Cache format/semantics version for `.taut-cache/verify_<ver>/<hash>.json`.
/// Bump whenever verifier semantics or proof attribution change so previously cached PASS
/// reports from older verifier versions are explicitly invalidated and never reused.
pub const VERIFY_CACHE_VERSION: &str = "v77";
/// Cache format/semantics version for compact CLI summary sidecar `.taut-cache/verify_cli_summary_<ver>/<hash>.json`.
pub const CLI_SUMMARY_CACHE_VERSION: &str = "v2";
/// Cache format/semantics version for `.taut-cache/mc_<ver>/<hash>.json`.
pub const MODELCHECK_CACHE_VERSION: &str = "v2";
/// Cache format/semantics version for `.taut-cache/fn_<ver>/<hash>.json` (per-function transitive dep-graph early-cutoff cache).
pub const FN_VERIFY_CACHE_VERSION: &str = "v67";
pub(crate) const MAX_SHARDED_CACHE_ENTRIES: usize = 512;
#[cfg(not(target_arch = "wasm32"))]
pub(crate) const MAX_FN_SHARDED_CACHE_ENTRIES: usize = 8192;
pub(crate) const MAX_FN_MEM_CACHE_ENTRIES: usize = 8192;

pub(crate) static FN_CACHE_HITS: AtomicUsize = AtomicUsize::new(0);
pub(crate) static FN_CACHE_MISSES: AtomicUsize = AtomicUsize::new(0);
#[cfg(not(target_arch = "wasm32"))]
pub(crate) static FN_DISK_WRITES: AtomicUsize = AtomicUsize::new(0);

/// Returns `(hits, misses)` for per-function early-cutoff verification cache.
pub fn fn_cache_stats() -> (usize, usize) {
    (
        FN_CACHE_HITS.load(Ordering::Relaxed),
        FN_CACHE_MISSES.load(Ordering::Relaxed),
    )
}

/// Resets per-function early-cutoff cache counters (for tests & benchmarks).
pub fn reset_fn_cache_stats() {
    FN_CACHE_HITS.store(0, Ordering::Relaxed);
    FN_CACHE_MISSES.store(0, Ordering::Relaxed);
}

pub(crate) fn record_fn_cache_hits(n: usize) {
    if n > 0 {
        FN_CACHE_HITS.fetch_add(n, Ordering::Relaxed);
    }
}

pub(crate) fn fn_mem_cache_disabled() -> bool {
    std::env::var_os("TAUT_NO_CACHE").is_some()
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn fn_disk_cache_disabled() -> bool {
    std::env::var_os("TAUT_NO_CACHE").is_some()
        || std::env::var_os("TAUT_NO_DISK_CACHE").is_some()
}

/// Clears and shrinks the process-global in-memory per-function cache (`FN_MEM_CACHE`).
pub fn clear_fn_mem_cache() {
    if let Ok(mut guard) = fn_mem_cache().lock() {
        guard.clear();
        guard.shrink_to_fit();
    }
}

pub(crate) fn fn_mem_cache() -> &'static Mutex<HashMap<String, ItemCheckDelta>> {
    static CACHE: OnceLock<Mutex<HashMap<String, ItemCheckDelta>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn fn_cache_dir() -> std::path::PathBuf {
    taut_syntax::cache::verify_cache_dir()
}

pub(crate) fn program_bucket_prefix(prog: &Program) -> String {
    let primary = prog
        .source_files
        .first()
        .map(|s| s.as_str())
        .unwrap_or("anon");
    let stem = std::path::Path::new(primary)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("prog");
    taut_syntax::cache::bucket_slug(stem, primary)
}

pub(crate) fn item_bucket_prefix(item: &Item, prog: &Program, fid_canon: &[String]) -> String {
    let (fid, item_name) = match item {
        Item::Fn(f) => (f.span.file_id, f.name.clone()),
        Item::Impl(imp) => (
            imp.span.file_id,
            format!("impl_{}", imp.target_ty.display_name()),
        ),
        _ => (0, "item".to_string()),
    };
    let src = fid_canon
        .get(fid as usize)
        .or_else(|| prog.source_files.get(fid as usize))
        .map(|s| s.as_str())
        .unwrap_or("anon");
    let file_stem = std::path::Path::new(src)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("mod");
    let identity = format!("{}::{}", src, item_name);
    taut_syntax::cache::bucket_slug(&format!("{}_{}", file_stem, item_name), &identity)
}

/// Feeds a `Debug`-formatted AST string into `w` while stripping byte/line/col coordinates from
/// `Span { start: N, end: N, line: N, col: N, file_id: F }` (preserving `file_id` for visibility!)
/// AND stripping per-compilation `NodeId(N)` values.
/// This ensures editing a function body in one file NEVER spuriously invalidates `fn_env_hash`
/// or `program_signature_hash` for unchanged functions in other files or above the edit.
pub(crate) fn write_span_agnostic_debug(w: &mut Sha256FmtWriter, s: &str) {
    let bytes = s.as_bytes();
    let span_needle = b"Span { start: ";
    let node_needle = b"NodeId(";
    let mut i = 0;
    let mut last_flush = 0;
    while i < bytes.len() {
        if i + span_needle.len() <= bytes.len() && &bytes[i..i + span_needle.len()] == span_needle {
            if let Some((end_pos, fid_slice)) = parse_debug_span_tail(s, i + span_needle.len()) {
                if i > last_flush {
                    w.0.update(&bytes[last_flush..i]);
                }
                w.0.update(b"Span(f=");
                w.0.update(fid_slice.as_bytes());
                w.0.update(b")");
                i = end_pos;
                last_flush = end_pos;
                continue;
            }
        } else if i + node_needle.len() <= bytes.len()
            && &bytes[i..i + node_needle.len()] == node_needle
        {
            let rest = &s[i + node_needle.len()..];
            let nd = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
            if nd > 0 && rest[nd..].starts_with(')') {
                if i > last_flush {
                    w.0.update(&bytes[last_flush..i]);
                }
                w.0.update(b"NodeId(_)");
                let end_pos = i + node_needle.len() + nd + 1;
                i = end_pos;
                last_flush = end_pos;
                continue;
            }
        }
        i += 1;
    }
    if last_flush < bytes.len() {
        w.0.update(&bytes[last_flush..]);
    }
}

/// Same as `write_span_agnostic_debug`, but also strips `file_id` (replacing each `Span` with
/// `Span(_)`), used exclusively for cross-program `std/` signature & pure-body digests whose
/// canonical file path `std/...` is already hashed explicitly.
pub(crate) fn write_span_and_file_id_agnostic_debug(w: &mut Sha256FmtWriter, s: &str) {
    let bytes = s.as_bytes();
    let span_needle = b"Span { start: ";
    let node_needle = b"NodeId(";
    let mut i = 0;
    let mut last_flush = 0;
    while i < bytes.len() {
        if i + span_needle.len() <= bytes.len() && &bytes[i..i + span_needle.len()] == span_needle {
            if let Some((end_pos, _)) = parse_debug_span_tail(s, i + span_needle.len()) {
                if i > last_flush {
                    w.0.update(&bytes[last_flush..i]);
                }
                w.0.update(b"Span(_)");
                i = end_pos;
                last_flush = end_pos;
                continue;
            }
        } else if i + node_needle.len() <= bytes.len()
            && &bytes[i..i + node_needle.len()] == node_needle
        {
            let rest = &s[i + node_needle.len()..];
            let nd = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
            if nd > 0 && rest[nd..].starts_with(')') {
                if i > last_flush {
                    w.0.update(&bytes[last_flush..i]);
                }
                w.0.update(b"NodeId(_)");
                let end_pos = i + node_needle.len() + nd + 1;
                i = end_pos;
                last_flush = end_pos;
                continue;
            }
        }
        i += 1;
    }
    if last_flush < bytes.len() {
        w.0.update(&bytes[last_flush..]);
    }
}

/// Feeds a `Debug`-formatted AST string into `w` while stripping ONLY per-compilation `NodeId(N)`
/// values (preserving `Span` coordinates so cached span-keyed diagnostics/LSP metadata stay exact
/// while cross-file edits that shift global `NodeId` counters still hit `fn_v8` cache and
/// re-associate proofs by item-local pre-order node ordinal!).
pub(crate) fn write_node_id_agnostic_debug(w: &mut Sha256FmtWriter, s: &str) {
    let bytes = s.as_bytes();
    let node_needle = b"NodeId(";
    let mut i = 0;
    let mut last_flush = 0;
    while i + node_needle.len() <= bytes.len() {
        if &bytes[i..i + node_needle.len()] == node_needle {
            let rest = &s[i + node_needle.len()..];
            let nd = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
            if nd > 0 && rest[nd..].starts_with(')') {
                if i > last_flush {
                    w.0.update(&bytes[last_flush..i]);
                }
                w.0.update(b"NodeId(_)");
                let end_pos = i + node_needle.len() + nd + 1;
                i = end_pos;
                last_flush = end_pos;
                continue;
            }
        }
        i += 1;
    }
    if last_flush < bytes.len() {
        w.0.update(&bytes[last_flush..]);
    }
}

/// Strips both `NodeId(N)` and `file_id: N` from Debug output so identical `std/` items share
/// the exact same persistent cache key regardless of which `file_id` a user program assigned them.
pub(crate) fn write_node_and_file_id_agnostic_debug(w: &mut Sha256FmtWriter, s: &str) {
    let bytes = s.as_bytes();
    let node_needle = b"NodeId(";
    let fid_needle = b"file_id: ";
    let mut i = 0;
    let mut last_flush = 0;
    while i < bytes.len() {
        if i + node_needle.len() <= bytes.len() && &bytes[i..i + node_needle.len()] == node_needle {
            let rest = &s[i + node_needle.len()..];
            let nd = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
            if nd > 0 && rest[nd..].starts_with(')') {
                if i > last_flush {
                    w.0.update(&bytes[last_flush..i]);
                }
                w.0.update(b"NodeId(_)");
                let end_pos = i + node_needle.len() + nd + 1;
                i = end_pos;
                last_flush = end_pos;
                continue;
            }
        } else if i + fid_needle.len() <= bytes.len() && &bytes[i..i + fid_needle.len()] == fid_needle {
            let rest = &s[i + fid_needle.len()..];
            let nd = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
            if nd > 0 {
                if i > last_flush {
                    w.0.update(&bytes[last_flush..i]);
                }
                w.0.update(b"file_id: _");
                let end_pos = i + fid_needle.len() + nd;
                i = end_pos;
                last_flush = end_pos;
                continue;
            }
        }
        i += 1;
    }
    if last_flush < bytes.len() {
        w.0.update(&bytes[last_flush..]);
    }
}

pub fn canonical_std_rel_path(path: &str) -> Option<String> {
    let norm = path.replace('\\', "/");
    if norm.starts_with("std/") {
        Some(norm)
    } else if let Some(pos) = norm.rfind("/std/") {
        Some(norm[pos + 1..].to_string())
    } else {
        None
    }
}

pub(crate) fn item_file_id(item: &Item) -> u32 {
    match item {
        Item::Fn(f) => f.span.file_id,
        Item::Impl(imp) => imp.span.file_id,
        Item::Record(r) => r.span.file_id,
        Item::Enum(e) => e.span.file_id,
        Item::TypeAlias(t) => t.span.file_id,
        Item::Interface(i) => i.span.file_id,
        Item::Const(c) => c.span.file_id,
        Item::Union(u) => u.span.file_id,
        Item::Bitfield(b) => b.span.file_id,
        Item::ExternFn(e) => e.span.file_id,
        _ => 0,
    }
}

fn parse_debug_span_tail(s: &str, start: usize) -> Option<(usize, &str)> {
    let rest = &s[start..];
    let n1 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n1 == 0 {
        return None;
    }
    let rest = rest[n1..].strip_prefix(", end: ")?;
    let n2 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n2 == 0 {
        return None;
    }
    let rest = rest[n2..].strip_prefix(", line: ")?;
    let n3 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n3 == 0 {
        return None;
    }
    let rest = rest[n3..].strip_prefix(", col: ")?;
    let n4 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n4 == 0 {
        return None;
    }
    let rest = rest[n4..].strip_prefix(", file_id: ")?;
    let n5 = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if n5 == 0 {
        return None;
    }
    let fid = &rest[..n5];
    let after = rest[n5..].strip_prefix(" }")?;
    let consumed = s.len() - after.len();
    Some((consumed, fid))
}

pub(crate) fn insert_sym_and_short(name: &str, out: &mut BTreeSet<String>) {
    if name.is_empty() {
        return;
    }
    out.insert(name.to_string());
    if let Some((_, short)) = name.rsplit_once("__") {
        if !short.is_empty() {
            out.insert(short.to_string());
        }
    }
}

pub(crate) fn collect_refs_type(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            insert_sym_and_short(name, out);
            for a in args {
                collect_refs_type(a, out);
            }
        }
        TypeExpr::Dyn { interface, args, .. } => {
            insert_sym_and_short(interface, out);
            for a in args {
                collect_refs_type(a, out);
            }
        }
        TypeExpr::Tuple(elems, _) => {
            for e in elems {
                collect_refs_type(e, out);
            }
        }
        TypeExpr::Array { elem, .. } => collect_refs_type(elem, out),
        TypeExpr::Fn { params, ret, contract, .. } => {
            for p in params {
                collect_refs_type(p, out);
            }
            if let Some(r) = ret {
                collect_refs_type(r, out);
            }
            if let Some(c) = contract {
                for r in &c.requires {
                    collect_refs_expr(r, out);
                }
                for e in &c.ensures {
                    collect_refs_expr(e, out);
                }
            }
        }
    }
}

fn collect_refs_pat(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Wildcard(_) | Pattern::Int(_, _) | Pattern::Bool(_, _) | Pattern::Str(_, _) => {}
        Pattern::Ident(s, _) => insert_sym_and_short(s, out),
        Pattern::Variant { name, .. } => insert_sym_and_short(name, out),
        Pattern::VariantMulti { name, patterns, .. } => {
            insert_sym_and_short(name, out);
            for p in patterns {
                collect_refs_pat(p, out);
            }
        }
        Pattern::Tuple(ps, _) => {
            for p in ps {
                collect_refs_pat(p, out);
            }
        }
        Pattern::Record { name, fields, .. } => {
            insert_sym_and_short(name, out);
            for (_, p) in fields {
                collect_refs_pat(p, out);
            }
        }
        Pattern::Range { .. } => {}
        Pattern::ConstRange {
            start_const,
            end_const,
            ..
        } => {
            if let Some(s) = start_const {
                insert_sym_and_short(s, out);
            }
            if let Some(e) = end_const {
                insert_sym_and_short(e, out);
            }
        }
        Pattern::Bind { pat, .. } => collect_refs_pat(pat, out),
    }
}

pub(crate) fn collect_refs_block(blk: &Block, out: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        collect_refs_stmt(s, out);
    }
    if let Some(t) = &blk.tail {
        collect_refs_expr(t, out);
    }
}

fn collect_refs_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
            if let Some(t) = ty {
                collect_refs_type(t, out);
            }
            collect_refs_expr(value, out);
        }
        Stmt::LetRecord { ty, value, .. } => {
            collect_refs_type(ty, out);
            collect_refs_expr(value, out);
        }
        Stmt::Assign { target, value, .. } => {
            collect_refs_expr(target, out);
            collect_refs_expr(value, out);
        }
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                collect_refs_expr(v, out);
            }
        }
        Stmt::Assert { cond, proof, .. } => {
            collect_refs_expr(cond, out);
            if let Some(p) = proof {
                collect_refs_block(p, out);
            }
        }
        Stmt::Expr { expr, .. } => collect_refs_expr(expr, out),
        Stmt::While { cond, invariants, decreases, body, .. } => {
            collect_refs_expr(cond, out);
            for inv in invariants {
                collect_refs_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_refs_expr(d, out);
            }
            collect_refs_block(body, out);
        }
        Stmt::For { iter, step, invariants, decreases, body, .. } => {
            collect_refs_expr(iter, out);
            if let Some(s) = step {
                collect_refs_expr(s, out);
            }
            for inv in invariants {
                collect_refs_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_refs_expr(d, out);
            }
            collect_refs_block(body, out);
        }
        Stmt::Phase { body, .. }
        | Stmt::Defer { body, .. }
        | Stmt::Ghost { body, .. } => {
            collect_refs_block(body, out);
        }
        Stmt::Break { .. } | Stmt::Continue { .. } => {}
    }
}

pub(crate) fn collect_refs_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => insert_sym_and_short(s, out),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            collect_refs_expr(left, out);
            collect_refs_expr(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Old(inner)
        | ExprKind::Await(inner)
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. } => collect_refs_expr(inner, out),
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
            collect_refs_expr(inner, out);
            collect_refs_type(ty, out);
        }
        ExprKind::MatchPred { scrutinee, patterns } => {
            collect_refs_expr(scrutinee, out);
            for p in patterns {
                collect_refs_pat(p, out);
            }
        }
        ExprKind::GenericInst { expr: inner, type_args } => {
            collect_refs_expr(inner, out);
            for t in type_args {
                collect_refs_type(t, out);
            }
        }
        ExprKind::Field { target, field } => {
            collect_refs_expr(target, out);
            insert_sym_and_short(field, out);
        }
        ExprKind::TupleIndex { target, .. } => collect_refs_expr(target, out),
        ExprKind::Call { callee, args } => {
            collect_refs_expr(callee, out);
            for a in args {
                collect_refs_expr(&a.value, out);
            }
        }
        ExprKind::RecordLit { name, fields, .. } => {
            insert_sym_and_short(name, out);
            for (_, v) in fields {
                collect_refs_expr(v, out);
            }
        }
        ExprKind::RecordUpdate { name, base, fields, .. } => {
            insert_sym_and_short(name, out);
            collect_refs_expr(base, out);
            for (_, v) in fields {
                collect_refs_expr(v, out);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_refs_expr(e, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_refs_expr(cond, out);
            collect_refs_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_refs_expr(eb, out);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            collect_refs_expr(iter, out);
            collect_refs_block(body, out);
        }
        ExprKind::MacroCall { name, args } => {
            insert_sym_and_short(name, out);
            for a in args {
                collect_refs_expr(a, out);
            }
        }
        ExprKind::QuoteExpr(b) => collect_refs_block(b, out),
        ExprKind::QuoteItems(items) => {
            for it in items {
                collect_refs_item(it, out);
            }
        }
        ExprKind::QuoteMatchArms(arms) => {
            for arm in arms {
                for pat in &arm.patterns {
                    collect_refs_pat(pat, out);
                }
                if let Some(g) = &arm.guard {
                    collect_refs_expr(g, out);
                }
                collect_refs_expr(&arm.body, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_refs_expr(scrutinee, out);
            for arm in arms {
                for pat in &arm.patterns {
                    collect_refs_pat(pat, out);
                }
                if let Some(g) = &arm.guard {
                    collect_refs_expr(g, out);
                }
                collect_refs_expr(&arm.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_refs_block(b, out);
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                if let Some(t) = &p.ty {
                    collect_refs_type(t, out);
                }
            }
            if let Some(r) = ret_ty {
                collect_refs_type(r, out);
            }
            collect_refs_expr(body, out);
        }
        ExprKind::Quantifier {
            triggers,
            lo,
            hi,
            body,
            ..
        } => {
            for t in triggers {
                collect_refs_expr(t, out);
            }
            collect_refs_expr(lo, out);
            collect_refs_expr(hi, out);
            collect_refs_expr(body, out);
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::UnitValue { .. } => {}
    }
}

fn collect_refs_params(params: &[taut_syntax::ParamDecl], out: &mut BTreeSet<String>) {
    for p in params {
        collect_refs_type(&p.ty, out);
        if let Some(pred) = &p.predicate {
            collect_refs_expr(pred, out);
        }
        if let Some(d) = &p.default {
            collect_refs_expr(d, out);
        }
    }
}

pub(crate) fn collect_refs_fn_sig(f: &FnDecl, out: &mut BTreeSet<String>) {
    collect_refs_params(&f.params, out);
    if let Some(r) = &f.ret_ty {
        collect_refs_type(r, out);
    }
    for req in &f.requires {
        collect_refs_expr(req, out);
    }
    for ens in &f.ensures {
        collect_refs_expr(ens, out);
    }
}

pub(crate) fn collect_refs_item(item: &Item, out: &mut BTreeSet<String>) {
    match item {
        Item::Fn(f) => {
            insert_sym_and_short(&f.name, out);
            collect_refs_fn_sig(f, out);
            collect_refs_block(&f.body, out);
        }
        Item::Impl(imp) => {
            collect_refs_type(&imp.target_ty, out);
            if let Some(iface) = &imp.interface {
                collect_refs_type(iface, out);
            }
            for m in &imp.methods {
                insert_sym_and_short(&m.name, out);
                collect_refs_fn_sig(m, out);
                collect_refs_block(&m.body, out);
            }
        }
        Item::TypeAlias(ta) => {
            collect_refs_type(&ta.base, out);
            if let Some(p) = &ta.predicate {
                collect_refs_expr(p, out);
            }
        }
        Item::Record(rec) => {
            for f in &rec.fields {
                collect_refs_type(&f.ty, out);
                if let Some(p) = &f.predicate {
                    collect_refs_expr(p, out);
                }
                if let Some(d) = &f.default {
                    collect_refs_expr(d, out);
                }
            }
            for wc in &rec.where_clauses {
                collect_refs_expr(wc, out);
            }
        }
        Item::Enum(en) => {
            for v in &en.variants {
                for fd in &v.fields {
                    collect_refs_type(&fd.ty, out);
                    if let Some(p) = &fd.predicate {
                        collect_refs_expr(p, out);
                    }
                    if let Some(d) = &fd.default {
                        collect_refs_expr(d, out);
                    }
                }
                if let Some(vp) = &v.predicate {
                    collect_refs_expr(vp, out);
                }
            }
        }
        Item::Interface(iface) => {
            for sup in &iface.supertraits {
                collect_refs_type(sup, out);
            }
            for m in &iface.methods {
                collect_refs_params(&m.params, out);
                if let Some(r) = &m.ret_ty {
                    collect_refs_type(r, out);
                }
                for req in &m.requires {
                    collect_refs_expr(req, out);
                }
                for ens in &m.ensures {
                    collect_refs_expr(ens, out);
                }
                if let Some(b) = &m.default_body {
                    collect_refs_block(b, out);
                }
            }
        }
        Item::Const(c) => {
            collect_refs_type(&c.ty, out);
            collect_refs_expr(&c.value, out);
        }
        Item::Union(u) => {
            for f in &u.fields {
                collect_refs_type(&f.ty, out);
            }
        }
        Item::Bitfield(bf) => collect_refs_type(&bf.backing_ty, out),
        Item::ExternFn(ef) => {
            collect_refs_params(&ef.params, out);
            if let Some(r) = &ef.ret_ty {
                collect_refs_type(r, out);
            }
        }
        _ => {}
    }
}


pub(crate) use crate::db_fn_index::*;

pub use crate::db_disk::{
    bundled_std_meta_dir, bundled_std_meta_dir_for_target, check_program_cached_on_disk,
    check_program_cached_on_disk_with_opts, check_program_cached_on_disk_with_warn_opts,
    check_program_protocols_cached_on_disk, check_program_summary_cached_on_disk,
};
#[cfg(test)]
use crate::db_disk::load_fn_delta_cached;
pub(crate) use crate::db_disk::{
    load_fn_delta_cached_for_item_with_opts, store_fn_delta_cached_for_item_with_opts,
};
use crate::db_disk::sha256_hex;

#[cfg(test)]
#[path = "db_tests.rs"]
mod tests;
