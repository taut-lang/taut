use crate::checker::{CheckReport, ItemCheckDelta, check_program};
use crate::modelcheck::{ModelCheckSuiteReport, check_program_protocols};
use crate::sync_solver::DistributedAppManifest;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use taut_syntax::{Block, Expr, ExprKind, FnDecl, Item, Pattern, Program, Stmt, TypeExpr, parse};

/// Zero-allocation `std::fmt::Write` adapter streaming directly into a SHA-256 hasher.
struct Sha256FmtWriter(Sha256);

impl std::fmt::Write for Sha256FmtWriter {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.0.update(s.as_bytes());
        Ok(())
    }
}

impl Sha256FmtWriter {
    fn new() -> Self {
        Self(Sha256::new())
    }
    fn finish_hex(self) -> String {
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
fn hash_fn_signature(f: &taut_syntax::FnDecl, out: &mut String) {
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
        "prog_meta:{:?}:{:?}:{:?}:{:?}:{:?}\n",
        prog.build_config, prog.file_packages, prog.file_pkg_roots, prog.test_file_ids, prog.file_visibility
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
                    "ta:{}:{}:{}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}\n",
                    is_pub,
                    is_pub_pkg,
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
                params,
                ret_ty,
                is_variadic,
                link_lib,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "ext:{}:{}:{}:{}:{}:{:?}:{:?}:{:?}:{:?}\n",
                    is_pub, is_pub_pkg, abi, name, is_variadic, link_lib, attrs, params, ret_ty
                ));
            }
            Item::Const(taut_syntax::ConstDecl {
                attrs,
                is_pub,
                is_pub_pkg,
                name,
                ty,
                value,
                span: _,
            }) => {
                sig_buf.push_str(&format!(
                    "const:{}:{}:{}:{:?}:{:?}:{:?}\n",
                    is_pub, is_pub_pkg, name, attrs, ty, value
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

/// Computes a full structural hash of a parsed `Program` (exhaustive AST + metadata)
/// in a single zero-allocation streaming pass directly into SHA-256.
pub fn program_full_hash(prog: &Program) -> String {
    let mut w = Sha256FmtWriter::new();
    let _ = write!(
        w,
        "items:{:?}|cfg:{:?}|pkgs:{:?}|tests:{:?}|vis:{:?}|cdiags:{:?}|carts:{:?}",
        prog.items,
        prog.build_config,
        prog.file_packages,
        prog.test_file_ids,
        prog.file_visibility,
        prog.comptime_diagnostics,
        prog.comptime_artifacts
    );
    w.finish_hex()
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
            let inner = self.inner.lock().unwrap();
            let h = inner
                .file_hashes
                .get(path)
                .cloned()
                .ok_or_else(|| format!("file `{}` not registered in IncrementalDb", path))?;
            let s = inner.file_sources.get(path).cloned().unwrap_or_default();
            if let Some(cached) = inner.parsed_cache.get(&h).cloned() {
                drop(inner);
                self.inner.lock().unwrap().stats.parse_hits += 1;
                return Ok(cached);
            }
            (h, s)
        };
        let prog = parse(&src).map_err(|e| e.to_string())?;
        let new_sig = program_signature_hash(&prog);
        let mut inner = self.inner.lock().unwrap();
        inner.stats.parse_misses += 1;
        if let Some(prev_sig) = inner.file_sig_hashes.get(path) {
            if prev_sig == &new_sig {
                inner.stats.early_cutoffs += 1;
            }
        }
        inner.file_sig_hashes.insert(path.to_string(), new_sig);
        inner.parsed_cache.insert(hash, prog.clone());
        Ok(prog)
    }

    /// Memoized `check_program(file)` query keyed by content hash.
    pub fn check_file(&self, path: &str) -> Result<CheckReport, String> {
        let hash = {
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
            h
        };
        let prog = self.parse_file(path)?;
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
pub const VERIFY_CACHE_VERSION: &str = "v35";
/// Cache format/semantics version for `.taut-cache/mc_<ver>/<hash>.json`.
pub const MODELCHECK_CACHE_VERSION: &str = "v1";
/// Cache format/semantics version for `.taut-cache/fn_<ver>/<hash>.json` (per-function transitive dep-graph early-cutoff cache).
pub const FN_VERIFY_CACHE_VERSION: &str = "v22";
const MAX_SHARDED_CACHE_ENTRIES: usize = 512;
#[cfg(not(target_arch = "wasm32"))]
const MAX_FN_SHARDED_CACHE_ENTRIES: usize = 2048;
const MAX_FN_MEM_CACHE_ENTRIES: usize = 2048;

static FN_CACHE_HITS: AtomicUsize = AtomicUsize::new(0);
static FN_CACHE_MISSES: AtomicUsize = AtomicUsize::new(0);
#[cfg(not(target_arch = "wasm32"))]
static FN_DISK_WRITES: AtomicUsize = AtomicUsize::new(0);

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

pub(crate) fn fn_mem_cache_disabled() -> bool {
    std::env::var_os("TAUT_NO_CACHE").is_some()
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn fn_disk_cache_disabled() -> bool {
    std::env::var_os("TAUT_NO_CACHE").is_some()
        || std::env::var_os("TAUT_NO_DISK_CACHE").is_some()
}

fn fn_mem_cache() -> &'static Mutex<HashMap<String, ItemCheckDelta>> {
    static CACHE: OnceLock<Mutex<HashMap<String, ItemCheckDelta>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

#[cfg(not(target_arch = "wasm32"))]
fn fn_cache_dir() -> std::path::PathBuf {
    taut_syntax::cache::verify_cache_dir()
}

fn program_bucket_prefix(prog: &Program) -> String {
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

fn item_bucket_prefix(item: &Item, prog: &Program) -> String {
    let (fid, item_name) = match item {
        Item::Fn(f) => (f.span.file_id, f.name.clone()),
        Item::Impl(imp) => (
            imp.span.file_id,
            format!("impl_{}", imp.target_ty.display_name()),
        ),
        _ => (0, "item".to_string()),
    };
    let src = prog
        .source_files
        .get(fid as usize)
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
fn write_span_agnostic_debug(w: &mut Sha256FmtWriter, s: &str) {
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
fn write_span_and_file_id_agnostic_debug(w: &mut Sha256FmtWriter, s: &str) {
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
fn write_node_id_agnostic_debug(w: &mut Sha256FmtWriter, s: &str) {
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
fn write_node_and_file_id_agnostic_debug(w: &mut Sha256FmtWriter, s: &str) {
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

fn item_file_id(item: &Item) -> u32 {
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

fn insert_sym_and_short(name: &str, out: &mut BTreeSet<String>) {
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

fn collect_refs_type(ty: &TypeExpr, out: &mut BTreeSet<String>) {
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
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                collect_refs_type(p, out);
            }
            if let Some(r) = ret {
                collect_refs_type(r, out);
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

fn collect_refs_block(blk: &Block, out: &mut BTreeSet<String>) {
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
        Stmt::Mutate { body, .. }
        | Stmt::Phase { body, .. }
        | Stmt::Defer { body, .. }
        | Stmt::Ghost { body, .. } => {
            collect_refs_block(body, out);
        }
        Stmt::Break { .. } | Stmt::Continue { .. } => {}
    }
}

fn collect_refs_expr(expr: &Expr, out: &mut BTreeSet<String>) {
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
        ExprKind::Cast { expr: inner, ty } | ExprKind::TryCast { expr: inner, ty } => {
            collect_refs_expr(inner, out);
            collect_refs_type(ty, out);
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
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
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

fn collect_refs_fn_sig(f: &FnDecl, out: &mut BTreeSet<String>) {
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

fn collect_refs_item(item: &Item, out: &mut BTreeSet<String>) {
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
    pure_by_sym: BTreeMap<String, Vec<PureDepEntry>>,
    fn_sig_refs: BTreeMap<String, BTreeSet<String>>,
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
}

/// Computes a sound, span-agnostic environment index for fine-grained `fn_v14` transitive
/// dependency-graph caching (including cross-program `std/` memoization).
pub(crate) fn compute_fn_env_index(
    prog: &Program,
    all_fns: &BTreeMap<String, FnDecl>,
) -> FnEnvIndex {
    let mut w = Sha256FmtWriter::new();
    let _ = writeln!(w, "fn_env:{}", FN_VERIFY_CACHE_VERSION);
    let _ = writeln!(w, "file_pkgs:{:?}", prog.file_packages);
    let _ = writeln!(w, "test_files:{:?}", prog.test_file_ids);
    write_span_agnostic_debug(&mut w, &format!("comptime_art:{:?}\n", prog.comptime_artifacts));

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
    for (fid, vis) in prog.file_visibility.iter().enumerate() {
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

    let mut pure_by_sym: BTreeMap<String, Vec<PureDepEntry>> = BTreeMap::new();
    let mut fn_sig_refs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut std_pkg_sig_lines: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut std_pure_by_sym: BTreeMap<String, Vec<(String, PureDepEntry)>> = BTreeMap::new();
    let mut std_fn_sig_refs: BTreeMap<String, Vec<(String, BTreeSet<String>)>> = BTreeMap::new();
    let mut std_global_pure_roots_by_pkg: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut per_rel_decl_idx: BTreeMap<String, usize> = BTreeMap::new();
    let fn_modifies = crate::checker::compute_program_fn_modifies(prog);
    let mut global_pure_roots: BTreeSet<String> = BTreeSet::new();

    for (item_idx, item) in prog.items.iter().enumerate() {
        let item_fid = item_file_id(item) as usize;
        let item_std_rel = fid_std_rel.get(item_fid).and_then(|o| o.clone());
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
                    "fn_sig:{} pub={} pure={} eff_pure={} async={} ghost={} fid={} tp={:?} tpb={:?} tpw={:?} params={:?} ret={:?} req={:?} ens={:?} attrs={:?} mods={:?}\n",
                    f.name,
                    f.is_pub,
                    f.is_pure,
                    effective_pure,
                    f.is_async,
                    f.is_ghost,
                    f.span.file_id,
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
                write_span_agnostic_debug(&mut w, &sig);
                if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                    let std_sig = format!(
                        "fn_sig:{} pub={} pure={} eff_pure={} async={} ghost={} rel={} tp={:?} tpb={:?} tpw={:?} params={:?} ret={:?} req={:?} ens={:?} attrs={:?} mods={:?}\n",
                        f.name,
                        f.is_pub,
                        f.is_pure,
                        effective_pure,
                        f.is_async,
                        f.is_ghost,
                        rel,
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
                    std_pkg_sig_lines
                        .entry(pdir.clone())
                        .or_default()
                        .push((format!("{}:fn:{}", rel, f.name), std_sig));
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
                            write_span_agnostic_debug(&mut w, &inf_ens);
                            if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                                std_pkg_sig_lines
                                    .entry(pdir.clone())
                                    .or_default()
                                    .push((format!("{}:fn_ens:{}", rel, f.name), inf_ens));
                            }
                        }
                    }
                }
                if !srefs.is_empty() {
                    let mut keys = BTreeSet::new();
                    insert_sym_and_short(&f.name, &mut keys);
                    for k in keys {
                        fn_sig_refs.entry(k.clone()).or_default().extend(srefs.iter().cloned());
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
                    write_span_agnostic_debug(&mut bw, &format!("pure_body:{}:{:?}\n", f.name, f.body));
                    if let Some(af) = all_fns.get(&f.name) {
                        if af.span == f.span && af.ensures.len() != f.ensures.len() {
                            write_span_agnostic_debug(
                                &mut bw,
                                &format!("pure_inferred_ens:{}:{:?}\n", f.name, af.ensures),
                            );
                        }
                    }
                    let bhash = bw.finish_hex();
                    let mut brefs = srefs;
                    collect_refs_block(&f.body, &mut brefs);
                    let entry = PureDepEntry {
                        canonical_id: format!("fn#{}#{}", item_idx, f.name),
                        body_hash: bhash.clone(),
                        refs: brefs.clone(),
                    };
                    let std_entry = item_std_rel.as_ref().map(|rel| {
                        let mut sbw = Sha256FmtWriter::new();
                        write_span_and_file_id_agnostic_debug(
                            &mut sbw,
                            &format!("pure_body:{}:{:?}\n", f.name, f.body),
                        );
                        if let Some(af) = all_fns.get(&f.name) {
                            if af.span == f.span && af.ensures.len() != f.ensures.len() {
                                write_span_and_file_id_agnostic_debug(
                                    &mut sbw,
                                    &format!("pure_inferred_ens:{}:{:?}\n", f.name, af.ensures),
                                );
                            }
                        }
                        PureDepEntry {
                            canonical_id: format!("std_fn:{}:{}", rel, f.name),
                            body_hash: sbw.finish_hex(),
                            refs: brefs,
                        }
                    });
                    let mut keys = BTreeSet::new();
                    insert_sym_and_short(&f.name, &mut keys);
                    for k in keys {
                        pure_by_sym.entry(k.clone()).or_default().push(entry.clone());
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
                    "impl_hdr:iface={:?} target={:?} tp={:?} tpb={:?} tpw={:?} assoc={:?} attrs={:?} fid={}\n",
                    imp.interface,
                    imp.target_ty,
                    imp.type_params,
                    imp.type_param_bounds,
                    imp.type_param_where,
                    imp.assoc_bindings,
                    imp.attrs,
                    imp.span.file_id
                );
                write_span_agnostic_debug(&mut w, &hdr);
                let impl_head = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.as_str(),
                    _ => "",
                };
                if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                    let std_hdr = format!(
                        "impl_hdr:iface={:?} target={:?} tp={:?} tpb={:?} tpw={:?} assoc={:?} attrs={:?} rel={}\n",
                        imp.interface,
                        imp.target_ty,
                        imp.type_params,
                        imp.type_param_bounds,
                        imp.type_param_where,
                        imp.assoc_bindings,
                        imp.attrs,
                        rel
                    );
                    let iface_key = imp
                        .interface
                        .as_ref()
                        .map(|t| t.display_name())
                        .unwrap_or_default();
                    std_pkg_sig_lines
                        .entry(pdir.clone())
                        .or_default()
                        .push((format!("{}:impl:{}:{}", rel, impl_head, iface_key), std_hdr));
                }
                for (mi, m) in imp.methods.iter().enumerate() {
                    let mod_key = format!("{}.{}", impl_head, m.name);
                    let msig = format!(
                        "impl_m_sig:{} pub={} pure={} async={} ghost={} fid={} tp={:?} tpb={:?} params={:?} ret={:?} req={:?} ens={:?} attrs={:?} mods={:?}\n",
                        m.name,
                        m.is_pub,
                        m.is_pure,
                        m.is_async,
                        m.is_ghost,
                        m.span.file_id,
                        m.type_params,
                        m.type_param_bounds,
                        m.params,
                        m.ret_ty,
                        m.requires,
                        m.ensures,
                        m.attrs,
                        fn_modifies.get(&mod_key)
                    );
                    write_span_agnostic_debug(&mut w, &msig);
                    if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                        let std_msig = format!(
                            "impl_m_sig:{} pub={} pure={} async={} ghost={} rel={} tp={:?} tpb={:?} params={:?} ret={:?} req={:?} ens={:?} attrs={:?} mods={:?}\n",
                            m.name,
                            m.is_pub,
                            m.is_pure,
                            m.is_async,
                            m.is_ghost,
                            rel,
                            m.type_params,
                            m.type_param_bounds,
                            m.params,
                            m.ret_ty,
                            m.requires,
                            m.ensures,
                            m.attrs,
                            fn_modifies.get(&mod_key)
                        );
                        std_pkg_sig_lines
                            .entry(pdir.clone())
                            .or_default()
                            .push((format!("{}:impl_m:{}:{}:{}", rel, impl_head, mi, m.name), std_msig));
                    }
                    let mut mrefs = BTreeSet::new();
                    collect_refs_fn_sig(m, &mut mrefs);
                    if !mrefs.is_empty() {
                        let mut keys = BTreeSet::new();
                        insert_sym_and_short(&m.name, &mut keys);
                        for k in keys {
                            fn_sig_refs.entry(k.clone()).or_default().extend(mrefs.iter().cloned());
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
                        write_span_agnostic_debug(
                            &mut bw,
                            &format!("impl_pure_body:{}:{:?}\n", m.name, m.body),
                        );
                        let bhash = bw.finish_hex();
                        collect_refs_block(&m.body, &mut mrefs);
                        let entry = PureDepEntry {
                            canonical_id: format!("impl#{}#{}#{}", item_idx, mi, m.name),
                            body_hash: bhash.clone(),
                            refs: mrefs.clone(),
                        };
                        let std_entry = item_std_rel.as_ref().map(|rel| {
                            let mut sbw = Sha256FmtWriter::new();
                            write_span_and_file_id_agnostic_debug(
                                &mut sbw,
                                &format!("impl_pure_body:{}:{:?}\n", m.name, m.body),
                            );
                            PureDepEntry {
                                canonical_id: format!("std_impl:{}:{}:{}:{}", rel, impl_head, mi, m.name),
                                body_hash: sbw.finish_hex(),
                                refs: mrefs,
                            }
                        });
                        let mut keys = BTreeSet::new();
                        insert_sym_and_short(&m.name, &mut keys);
                        for k in keys {
                            pure_by_sym.entry(k.clone()).or_default().push(entry.clone());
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
                collect_refs_item(other, &mut global_pure_roots);
                let decl_str = format!("decl:{:?}\n", other);
                write_span_agnostic_debug(&mut w, &decl_str);
                if let (Some(rel), Some(pdir)) = (&item_std_rel, &item_std_pkg) {
                    let mut sroots = BTreeSet::new();
                    collect_refs_item(other, &mut sroots);
                    std_global_pure_roots_by_pkg
                        .entry(pdir.clone())
                        .or_default()
                        .extend(sroots);
                    let d_idx = per_rel_decl_idx.entry(rel.clone()).or_insert(0);
                    let cur_d = *d_idx;
                    *d_idx += 1;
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
    let global_deps = collect_transitive_pure_hashes(&global_pure_roots, &pure_by_sym, &fn_sig_refs);
    for (cid, bh) in global_deps {
        let _ = writeln!(w, "global_pure:{}:{}", cid, bh);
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

    FnEnvIndex {
        base_env_hash: w.finish_hex(),
        pure_by_sym,
        fn_sig_refs,
        std_pkg_sig_hashes,
        std_pure_by_sym,
        std_fn_sig_refs,
        std_global_pure_roots_by_pkg,
        pkg_id_to_std_dir,
        std_pkg_deps,
    }
}

fn collect_transitive_pure_hashes(
    roots: &BTreeSet<String>,
    pure_by_sym: &BTreeMap<String, Vec<PureDepEntry>>,
    fn_sig_refs: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, String> {
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut pure_hashes: BTreeMap<String, String> = BTreeMap::new();

    for r in roots {
        if visited.insert(r.clone()) {
            queue.push_back(r.clone());
        }
    }

    while let Some(sym) = queue.pop_front() {
        if let Some(srefs) = fn_sig_refs.get(&sym) {
            for r in srefs {
                if visited.insert(r.clone()) {
                    queue.push_back(r.clone());
                }
            }
        }
        if let Some(entries) = pure_by_sym.get(&sym) {
            for entry in entries {
                pure_hashes
                    .entry(entry.canonical_id.clone())
                    .or_insert_with(|| entry.body_hash.clone());
                for r in &entry.refs {
                    if visited.insert(r.clone()) {
                        queue.push_back(r.clone());
                    }
                }
            }
        }
    }
    pure_hashes
}

pub(crate) fn compute_fn_item_key(env: &FnEnvIndex, item: &Item, prog: &Program) -> String {
    let item_fid = item_file_id(item);
    // Program-independent cross-project persistent memoization for `std/` items:
    // a `std/` item only depends on `std/` packages reachable via `file_visibility` (plus `std/core`),
    // NEVER on user files, user `file_id`s, or unrelated `std/` imports!
    if !prog.test_file_ids.contains(&item_fid)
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
            let _ = writeln!(w, "std_item:{}:{}", FN_VERIFY_CACHE_VERSION, std_rel);
            let _ = writeln!(w, "cfg:{:?}", prog.build_config);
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
    let _ = writeln!(w, "item:{}:{}", FN_VERIFY_CACHE_VERSION, env.base_env_hash);
    if let Some(vis) = prog.file_visibility.get(item_fid as usize) {
        let _ = writeln!(w, "vis:{:?}", vis);
    }
    let mut roots = BTreeSet::new();
    collect_refs_item(item, &mut roots);
    let dep_pures = collect_transitive_pure_hashes(&roots, &env.pure_by_sym, &env.fn_sig_refs);
    for (cid, bh) in dep_pures {
        let _ = writeln!(w, "dep_pure:{}:{}", cid, bh);
    }
    let item_dbg = format!("{:?}", item);
    write_node_id_agnostic_debug(&mut w, &item_dbg);
    let hex = w.finish_hex();
    format!("{}__{}", item_bucket_prefix(item, prog), &hex[..32])
}

fn canonical_file_path_for_cache(path: &str) -> String {
    canonical_std_rel_path(path).unwrap_or_else(|| path.replace('\\', "/"))
}

/// Converts all `NodeId`s in `delta` into item-local 1-based pre-order ordinals so cached entries
/// remain valid across edits/processes even when global `NodeId` numbering shifts.
fn relativize_delta_for_item(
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
fn reanchor_delta_for_item(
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

pub(crate) fn load_fn_delta_cached_for_item(
    key: &str,
    item: &Item,
    prog: &Program,
) -> Option<ItemCheckDelta> {
    let raw = load_fn_delta_cached(key)?;
    reanchor_delta_for_item(&raw, item, prog)
}

pub(crate) fn store_fn_delta_cached_for_item(
    key: &str,
    item: &Item,
    prog: &Program,
    delta: &ItemCheckDelta,
) {
    if fn_mem_cache_disabled() || !delta.diagnostics.is_empty() {
        return;
    }
    let rel = relativize_delta_for_item(delta, item, prog);
    store_fn_delta_cached(key, &rel);
}

pub(crate) fn load_fn_delta_cached(key: &str) -> Option<ItemCheckDelta> {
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
        if let Ok(txt) = std::fs::read_to_string(&entry_path) {
            if let Ok(delta) = serde_json::from_str::<ItemCheckDelta>(&txt) {
                taut_syntax::cache::touch_if_stale(&entry_path);
                if let Ok(mut guard) = fn_mem_cache().lock() {
                    if guard.len() >= MAX_FN_MEM_CACHE_ENTRIES {
                        guard.clear();
                    }
                    guard.insert(key.to_string(), delta.clone());
                }
                FN_CACHE_HITS.fetch_add(1, Ordering::Relaxed);
                return Some(delta);
            }
        }
    }
    FN_CACHE_MISSES.fetch_add(1, Ordering::Relaxed);
    None
}

pub(crate) fn store_fn_delta_cached(key: &str, delta: &ItemCheckDelta) {
    if fn_mem_cache_disabled() || !delta.diagnostics.is_empty() {
        return;
    }
    if let Ok(mut guard) = fn_mem_cache().lock() {
        if guard.len() >= MAX_FN_MEM_CACHE_ENTRIES {
            guard.clear();
        }
        guard.insert(key.to_string(), delta.clone());
    }
    #[cfg(not(target_arch = "wasm32"))]
    if !fn_disk_cache_disabled() {
        let cache_dir = fn_cache_dir();
        let dir_name = format!("fn_{}", FN_VERIFY_CACHE_VERSION);
        let shard_dir = cache_dir.join(&dir_name);
        if let Ok(json) = serde_json::to_string(delta) {
            let target = shard_dir.join(format!("{}.json", key));
            let write_id = FN_DISK_WRITES.fetch_add(1, Ordering::Relaxed);
            let tmp = shard_dir.join(format!(
                "{}.{}.{}.tmp",
                key,
                std::process::id(),
                write_id
            ));
            let wrote = std::fs::write(&tmp, &json).is_ok()
                || (std::fs::create_dir_all(&shard_dir).is_ok()
                    && std::fs::write(&tmp, &json).is_ok());
            if wrote {
                let _ = std::fs::rename(&tmp, &target);
                if write_id == 0 || (write_id + 1) % 512 == 0 {
                    prune_stale_cache_versions(&cache_dir, "fn_v", &dir_name);
                    trim_shard_dir(&shard_dir, MAX_FN_SHARDED_CACHE_ENTRIES);
                }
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
    if let Ok(json) = serde_json::to_string(value) {
        let target = shard_dir.join(format!("{}.json", hash));
        let tmp = shard_dir.join(format!("{}.{}.tmp", hash, std::process::id()));
        if std::fs::write(&tmp, json).is_ok() {
            let _ = std::fs::rename(&tmp, &target);
            prune_stale_cache_versions(cache_dir, prefix, dir_name);
            trim_shard_dir(&shard_dir, MAX_SHARDED_CACHE_ENTRIES);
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
    if let Ok(txt) = std::fs::read_to_string(&entry_path) {
        if let Ok(cached) = serde_json::from_str::<CheckReport>(&txt) {
            taut_syntax::cache::touch_if_stale(&entry_path);
            return (cached, true);
        }
    }

    let report = check_program(prog);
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
    if let Ok(txt) = std::fs::read_to_string(&entry_path) {
        if let Ok(cached) = serde_json::from_str::<ModelCheckSuiteReport>(&txt) {
            taut_syntax::cache::touch_if_stale(&entry_path);
            return (cached, true);
        }
    }

    let report = check_program_protocols(prog);
    write_sharded_json(cache_dir, "mc_v", &dir_name, &entry_key, &report);
    (report, false)
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    format!("{:x}", h.finalize())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reactive_view_bounds_change_invalidates_disk_and_memory_cache() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let load_src = |src: &str, name: &str| {
            let fake = repo_root.join(format!("examples/dast_mini/__{}.taut", name));
            let mut ov = BTreeMap::new();
            ov.insert(fake.clone(), src.to_string());
            taut_pkg::load_package_with_overlays(
                &fake,
                taut_pkg::LoadMode::Production,
                &BTreeMap::new(),
                &ov,
            )
            .unwrap()
        };
        let ok_src = r#"
import std.sync.topology as sync

@sync.view(
    "session.msg_list",
    durability = "Reconstructible",
    max_items = 50,
    max_payload = 16 MiB,
    max_frame = 4 MiB,
    journal_budget = 16 MiB,
    offline_recovery = "BoundedReset"
)
pub record SyncView {
    session_id Text
}
"#;
        let bad_src = ok_src.replace("BoundedReset", "NeverReset");
        let ok_prog = load_src(ok_src, "db_cache_ok");
        let bad_prog = load_src(&bad_src, "db_cache_bad");
        assert_ne!(
            program_full_hash(&ok_prog),
            program_full_hash(&bad_prog),
            "@sync.view declaration edits must change program_full_hash"
        );

        let cache_dir = std::env::temp_dir().join(format!(
            "taut_verify_cache_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        let (r1, hit1) = check_program_cached_on_disk(&ok_prog, &cache_dir);
        assert!(r1.ok && !hit1, "first BoundedReset check should pass with miss");
        let (r2, hit2) = check_program_cached_on_disk(&ok_prog, &cache_dir);
        assert!(r2.ok && hit2, "second BoundedReset check should hit cache");
        let (r3, hit3) = check_program_cached_on_disk(&bad_prog, &cache_dir);
        let _ = std::fs::remove_dir_all(&cache_dir);
        assert!(!hit3, "NeverReset must NEVER hit BoundedReset cache entry");
        assert!(
            !r3.ok && r3.diagnostics.iter().any(|d| d.code == "P2014"),
            "NeverReset with bounded journal_budget must fail with P2014, got: {:?}",
            r3.diagnostics
        );
    }

    #[test]
    fn extern_fn_is_variadic_change_invalidates_disk_and_memory_cache() {
        let var_src = r#"
extern "C" {
    fn mysum(a Int, ...) Int
}
pub fn main() Int {
    unsafe { mysum(1, 2) }
}
"#;
        let nonvar_src = var_src.replace(", ...", "     ");
        let var_prog = parse(var_src).unwrap();
        let nonvar_prog = parse(&nonvar_src).unwrap();
        assert_ne!(
            program_signature_hash(&var_prog),
            program_signature_hash(&nonvar_prog),
            "ExternFn.is_variadic change must invalidate program_signature_hash"
        );
        assert_ne!(
            program_full_hash(&var_prog),
            program_full_hash(&nonvar_prog),
            "ExternFn.is_variadic change must invalidate program_full_hash"
        );

        let cache_dir = std::env::temp_dir().join(format!(
            "taut_verify_variadic_cache_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        let (r1, hit1) = check_program_cached_on_disk(&var_prog, &cache_dir);
        assert!(r1.ok && !hit1, "variadic extern call should pass with miss");
        let (r2, hit2) = check_program_cached_on_disk(&nonvar_prog, &cache_dir);
        let _ = std::fs::remove_dir_all(&cache_dir);
        assert!(!hit2, "removing `, ...` must NEVER hit variadic cache entry");
        assert!(
            !r2.ok && r2.diagnostics.iter().any(|d| d.code == "E0202"),
            "non-variadic call with extra arg must fail with E0202, got: {:?}",
            r2.diagnostics
        );
    }

    #[test]
    fn stale_v3_disk_cache_is_invalidated_by_v4_verifier() {
        let src = r#"
pub pure fn inc(x Float) Float { x + 1.0 }
pub fn check_inc(x Float) Float
    ensures result > x
{
    inc(x)
}
"#;
        let prog = parse(src).unwrap();
        let cache_dir = std::env::temp_dir().join(format!(
            "taut_verify_v4_cache_invalidation_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        std::fs::create_dir_all(&cache_dir).unwrap();
        // Seed a legacy `verify_v3.json` entry claiming PASS (as produced by b689745).
        let fake_pass = check_program(&parse("pub fn ok() Int { 1 }").unwrap());
        assert!(fake_pass.ok);
        let mut stale_map = BTreeMap::new();
        stale_map.insert(format!("v3_{}", program_full_hash(&prog)), fake_pass);
        std::fs::write(
            cache_dir.join("verify_v3.json"),
            serde_json::to_string(&stale_map).unwrap(),
        )
        .unwrap();

        let (report, hit) = check_program_cached_on_disk(&prog, &cache_dir);
        let _ = std::fs::remove_dir_all(&cache_dir);
        assert!(!hit, "v4 verifier must NEVER hit stale verify_v3.json cache");
        assert!(
            !report.ok && report.diagnostics.iter().any(|d| d.code == "V1004"),
            "unbounded float inc(x) > x must fail with V1004, got: {:?}",
            report.diagnostics
        );
    }

    #[test]
    fn stale_verify_cache_versions_are_pruned_on_persist() {
        let prog = parse("pub pure fn ok(x Int) Int ensures result == x { x }").unwrap();
        let cache_dir = std::env::temp_dir().join(format!(
            "taut_verify_prune_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        std::fs::create_dir_all(&cache_dir).unwrap();
        let old1 = cache_dir.join("verify_v1.json");
        let old14 = cache_dir.join("verify_v14.json");
        std::fs::write(&old1, "{}").unwrap();
        std::fs::write(&old14, "{}").unwrap();

        let (rep, hit) = check_program_cached_on_disk(&prog, &cache_dir);
        assert!(rep.ok && !hit);
        assert!(!old1.exists(), "stale verify_v1.json must be pruned");
        assert!(!old14.exists(), "stale verify_v14.json must be pruned");
        assert!(cache_dir.join(format!("verify_{}", VERIFY_CACHE_VERSION)).is_dir());
        let _ = std::fs::remove_dir_all(&cache_dir);
    }

    #[test]
    fn modelcheck_disk_cache_hits_on_unchanged_and_invalidates_on_edit() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let load_inline = |name: &str, src: &str| {
            let fake = repo_root.join(format!("examples/protocols/__{}.taut", name));
            let mut ov = BTreeMap::new();
            ov.insert(fake.clone(), src.to_string());
            taut_pkg::load_package_with_overlays(
                &fake,
                taut_pkg::LoadMode::Production,
                &BTreeMap::new(),
                &ov,
            )
            .expect("load mc fixture")
        };
        let src_ok = r#"
import std.verify

pub record Counter {
    val Int
}

pub enum Ev { Inc }
pub enum Rej { Maxed }

@verify.model_check(name = "ok_case", init = init_c, events = evs_c, invariants = [bounded], max_states = 16)
impl StateMachine for Counter {
    type Event = Ev
    type Rejection = Rej
    pub pure fn step(self, ev Ev) Result[Counter, Rej] {
        match ev {
            Inc => if self.val < 3 {
                Ok(Counter { val = self.val + 1 })
            } else {
                Err(Maxed)
            }
        }
    }
}

pub pure fn init_c() Counter { Counter { val = 0 } }
pub pure fn evs_c(s Counter) List[Ev] { [Inc] }
pub pure fn bounded(s Counter) Bool { s.val <= 3 }
"#;
        let src_bad = src_ok.replace("s.val <= 3", "s.val <= 2");
        let prog_ok = load_inline("mc_cache_ok", src_ok);
        let prog_bad = load_inline("mc_cache_bad", &src_bad);
        let cache_dir = std::env::temp_dir().join(format!(
            "taut_mc_cache_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        let (r1, hit1) = check_program_protocols_cached_on_disk(&prog_ok, &cache_dir);
        assert!(
            r1.ok && !hit1 && !r1.cases.is_empty(),
            "first modelcheck should miss and pass: ok={} hit={} cases={:?}",
            r1.ok,
            hit1,
            r1.cases
        );
        let (r2, hit2) = check_program_protocols_cached_on_disk(&prog_ok, &cache_dir);
        assert!(
            r2.ok && hit2 && r2.cases.len() == r1.cases.len(),
            "unchanged modelcheck should hit disk cache: ok={} hit={} cases={:?}",
            r2.ok,
            hit2,
            r2.cases
        );
        let (r3, hit3) = check_program_protocols_cached_on_disk(&prog_bad, &cache_dir);
        let _ = std::fs::remove_dir_all(&cache_dir);
        assert!(
            !hit3 && !r3.ok,
            "edited invariant must invalidate modelcheck cache and fail: ok={} hit={} cases={:?}",
            r3.ok,
            hit3,
            r3.cases
        );
    }

    #[test]
    fn per_fn_ssa_counter_reset_keeps_downstream_vc_hashes_stable() {
        // Editing `alpha()` (adding extra branches/SSA vars) MUST NOT shift `ssa_counter`
        // inside `beta()`, so `beta()`'s L1 Z3 VCs remain 100% cache-identical!
        let v1 = r#"
pub pure fn alpha(x Int where self >= 0) Int {
    var a = x
    if a > 10 { a = a - 1 }
    a
}
pub pure fn beta(n Int where self >= 1 && self <= 32) Int {
    var s = 0
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant s >= 0
        decreases n - i
    {
        if i > 0 { s = s + i }
        i += 1
    }
    s
}
"#;
        let v2 = v1.replace(
            "if a > 10 { a = a - 1 }",
            "if a > 10 { a = a - 1 }\n    if a > 5 { a = a - 1 }\n    if a > 2 { a = a - 1 }",
        );
        let p1 = parse(v1).unwrap();
        let p2 = parse(&v2).unwrap();
        crate::smt::begin_proof_recording();
        let r1 = check_program(&p1);
        let c1 = crate::smt::end_proof_recording();
        assert!(r1.ok && !c1.is_empty());

        crate::smt::begin_proof_recording();
        let r2 = check_program(&p2);
        let c2 = crate::smt::end_proof_recording();
        assert!(r2.ok && !c2.is_empty());

        // Every proof certificate emitted for `beta` in v1 must have an IDENTICAL SHA-256 in v2!
        let h2: std::collections::BTreeSet<String> = c2.iter().map(|c| c.sha256.clone()).collect();
        let beta_certs_v1: Vec<&crate::smt::ExportedProofCert> = c1
            .iter()
            .filter(|c| c.smtlib2.contains("(declare-const s Int)"))
            .collect();
        assert!(
            !beta_certs_v1.is_empty(),
            "expected at least one L1 proof cert for `beta`"
        );
        for cert in beta_certs_v1 {
            assert!(
                h2.contains(&cert.sha256),
                "editing `alpha()` shifted `beta()` VC hash! cert:\n{}",
                cert.smtlib2
            );
        }
    }

    #[test]
    fn per_fn_early_cutoff_cache_skips_unchanged_fns_and_invalidates_on_sig_or_pure_edit() {
        let base_src = r#"
pub pure fn helper_leaf(x Int where self >= 0 && self <= 100) Int
    ensures result >= 0 && result <= 200
{
    x * 2
}

pub pure fn helper_scale(x Int where self >= 0 && self <= 100) Int
    ensures result >= 0 && result <= 200
{
    helper_leaf(x)
}

pub pure fn helper_other(x Int where self >= 0 && self <= 100) Int
    ensures result >= 0 && result <= 100
{
    x
}

pub fn worker_b(n Int where self >= 1 && self <= 10) Int
    ensures result >= 2
{
    var acc = 0
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant acc >= 0
        decreases n - i
    {
        acc = acc + helper_other(1)
        i += 1
    }
    acc + 2
}

pub fn worker_a(n Int where self >= 1 && self <= 10) Int
    ensures result >= 2
{
    helper_scale(n)
}
"#;
        // 1. Editing `worker_a`'s non-pure body preserves `base_env_hash` AND unchanged `worker_b`'s key!
        let edited_body_src = base_src.replace("helper_scale(n)", "helper_scale(n) + 1");
        // 2. Editing `worker_a`'s signature (`ensures`) invalidates `base_env_hash`!
        let edited_sig_src = base_src.replace(
            "ensures result >= 2\n{\n    helper_scale(n)",
            "ensures result >= 1\n{\n    helper_scale(n)",
        );
        // 3. Editing `pure fn helper_leaf`'s body (same byte length so `worker_b` spans don't shift!)
        //    preserves `base_env_hash` AND `worker_b`'s key (unrelated!) while invalidating
        //    transitive callers `helper_scale` and `worker_a`!
        let edited_pure_src = base_src.replace("x * 2", "x + x");

        let p_base = parse(base_src).unwrap();
        let p_body = parse(&edited_body_src).unwrap();
        let p_sig = parse(&edited_sig_src).unwrap();
        let p_pure = parse(&edited_pure_src).unwrap();

        let empty_fns = BTreeMap::new();
        let env_base = compute_fn_env_index(&p_base, &empty_fns);
        let env_body = compute_fn_env_index(&p_body, &empty_fns);
        let env_sig = compute_fn_env_index(&p_sig, &empty_fns);
        let env_pure = compute_fn_env_index(&p_pure, &empty_fns);

        assert_eq!(
            env_base.base_env_hash, env_body.base_env_hash,
            "editing a non-pure fn body must preserve base_env_hash for early cutoff"
        );
        assert_ne!(
            env_base.base_env_hash, env_sig.base_env_hash,
            "editing a function signature/contract must invalidate base_env_hash"
        );
        assert_eq!(
            env_base.base_env_hash, env_pure.base_env_hash,
            "fn_v2: editing a non-global-root pure fn body must preserve base_env_hash"
        );

        fn find_fn<'a>(p: &'a Program, name: &str) -> &'a Item {
            p.items
                .iter()
                .find(|it| matches!(it, Item::Fn(f) if f.name == name))
                .unwrap()
        }
        let key_b_base = compute_fn_item_key(&env_base, find_fn(&p_base, "worker_b"), &p_base);
        let key_b_body = compute_fn_item_key(&env_body, find_fn(&p_body, "worker_b"), &p_body);
        let key_b_pure = compute_fn_item_key(&env_pure, find_fn(&p_pure, "worker_b"), &p_pure);
        let key_a_base = compute_fn_item_key(&env_base, find_fn(&p_base, "worker_a"), &p_base);
        let key_a_body = compute_fn_item_key(&env_body, find_fn(&p_body, "worker_a"), &p_body);
        let key_a_pure = compute_fn_item_key(&env_pure, find_fn(&p_pure, "worker_a"), &p_pure);
        let key_hs_base = compute_fn_item_key(&env_base, find_fn(&p_base, "helper_scale"), &p_base);
        let key_hs_pure = compute_fn_item_key(&env_pure, find_fn(&p_pure, "helper_scale"), &p_pure);

        assert_eq!(key_b_base, key_b_body, "unchanged sibling fn must reuse exact item key");
        assert_eq!(
            key_b_base, key_b_pure,
            "fn_v2: editing unrelated pure fn `helper_leaf` must NOT invalidate `worker_b`"
        );
        assert_ne!(key_a_base, key_a_body, "edited fn must compute a fresh item key");
        assert_ne!(
            key_hs_base, key_hs_pure,
            "fn_v2: direct caller `helper_scale` of edited pure fn MUST be invalidated"
        );
        assert_ne!(
            key_a_base, key_a_pure,
            "fn_v2: transitive caller `worker_a` -> `helper_scale` -> `helper_leaf` MUST be invalidated"
        );

        // Run real check_program on both and verify correctness (plus warm lookup when cache enabled)
        let r_base = check_program(&p_base);
        let r_body = check_program(&p_body);
        let r_pure = check_program(&p_pure);
        assert!(r_base.ok, "base failed: {:?}", r_base.diagnostics);
        assert!(r_body.ok, "edited body failed: {:?}", r_body.diagnostics);
        assert!(r_pure.ok, "edited pure failed: {:?}", r_pure.diagnostics);
        if !fn_mem_cache_disabled() {
            assert!(
                load_fn_delta_cached(&key_b_body).is_some(),
                "unchanged `worker_b` delta should be present in per-fn cache after base check"
            );
            assert!(
                load_fn_delta_cached(&key_b_pure).is_some(),
                "unrelated `worker_b` delta should stay warm even after editing `pure fn helper_leaf`"
            );
        }
    }

    #[test]
    fn parallel_verify_matches_serial_verify_deterministically() {
        let src = r#"
pub record Vec2 { x Float, y Float }

pub pure fn clamp_idx(i Int where self >= 0 && self <= 50) Int {
    if i > 10 { 10 } else { i }
}

pub pure fn vec_dot(a Vec2, b Vec2) Float {
    a.x * b.x + a.y * b.y
}

pub pure fn vec_scale(a Vec2, s Float) Vec2 {
    Vec2 { x = a.x * s, y = a.y * s }
}

pub fn f1(n Int where self >= 1 && self <= 20) Int ensures result >= 0 {
    var s = 0
    var i = 0
    while i < n invariant 0 <= i && i <= n invariant s >= 0 decreases n - i {
        s = s + clamp_idx(i)
        i += 1
    }
    s
}

pub fn f2(n Int where self >= 1 && self <= 20) Int ensures result >= n {
    var s = 0
    var i = 0
    while i < n invariant 0 <= i && i <= n invariant s >= i decreases n - i {
        s = s + 1
        i += 1
    }
    s
}

pub fn f3(a Int where self >= 0 && self <= 10, b Int where self >= 1 && self <= 10) Int
    ensures result >= 0
{
    (a * 10) / b
}

pub fn f4(xs List[Int] where len(self) >= 2) Int {
    xs[0] + xs[1]
}

pub fn f5(v Vec2) Float {
    vec_dot(vec_scale(v, 2.0), v)
}

pub fn f6(x Int where self >= 5 && self <= 15) Int ensures result >= 0 {
    x - 5
}
"#;
        let prog = parse(src).unwrap();
        let serial = crate::checker::check_program_with_options(&prog, true, true);
        let parallel = crate::checker::check_program_with_options(&prog, false, true);
        assert!(serial.ok, "serial check failed: {:?}", serial.diagnostics);
        assert_eq!(serial.ok, parallel.ok);
        assert_eq!(serial.diagnostics.len(), parallel.diagnostics.len());
        assert_eq!(serial.proofs.len(), parallel.proofs.len());
        assert_eq!(serial.proved_safe_indices, parallel.proved_safe_indices);
        assert_eq!(serial.infallible_casts, parallel.infallible_casts);
        assert_eq!(
            format!("{:?}", serial.mir),
            format!("{:?}", parallel.mir),
            "parallel VerifiedMir must match serial deterministically"
        );
        // Verify deterministic proof ordering!
        let s_obs: Vec<&str> = serial.proofs.iter().map(|p| p.obligation.as_str()).collect();
        let p_obs: Vec<&str> = parallel.proofs.iter().map(|p| p.obligation.as_str()).collect();
        assert_eq!(s_obs, p_obs, "parallel verification proof order must match serial deterministically");
    }

    #[test]
    fn upstream_declaration_mutations_invalidate_downstream_fn_cache_matrix() {
        // Exhaustive upstream mutation invalidation matrix (`D-17`):
        // Mutating ANY upstream declaration (`const`, `type ... where`, `record ... where`,
        // `enum`, `interface`, `impl`, `extern fn`, `pure fn` body) MUST invalidate downstream
        // verification keys (via either `base_env_hash` or per-function `compute_fn_item_key`).
        let base_src = r#"
pub const BASE_CAP Int = 100
pub type Bounded = Int where self >= 0 && self <= 50
pub record Boxed {
    lo Int
    hi Int
} where lo <= hi
pub enum Mode {
    Fast
    Safe(Int)
}
pub interface Scorer {
    pure fn score(self) Int ensures result >= 0
}
impl Scorer for Boxed {
    pub pure fn score(self) Int ensures result >= 0 {
        self.hi - self.lo
    }
}
extern "C" fn c_ext_probe(x Int) Int
pub pure fn pure_bias(x Int) Int {
    x + 1
}

pub fn consumer(b Boxed, m Mode, v Bounded) Int
    ensures result >= 0
{
    let s = b.score()
    let mv = match m {
        Mode.Fast => 1
        Mode.Safe(k) => if k >= 0 { k } else { 0 }
    }
    let pb = pure_bias(v)
    if pb >= 0 && s >= 0 && BASE_CAP > 0 { s + mv + pb } else { 0 }
}
"#;
        let mutations: Vec<(&str, String)> = vec![
            ("const_value", base_src.replace("BASE_CAP Int = 100", "BASE_CAP Int = 200")),
            ("type_alias_where", base_src.replace("self <= 50", "self <= 80")),
            ("record_where", base_src.replace("where lo <= hi", "where lo <= hi && lo >= 0")),
            ("enum_variant", base_src.replace("Safe(Int)", "Safe(Int)\n    Turbo")),
            ("interface_ensures", base_src.replace("pure fn score(self) Int ensures result >= 0", "pure fn score(self) Int ensures result >= 1")),
            ("impl_method_body", base_src.replace("self.hi - self.lo", "self.hi - self.lo + 1")),
            ("extern_fn_sig", base_src.replace("c_ext_probe(x Int) Int", "c_ext_probe(x Int, y Int) Int")),
            ("pure_fn_body", base_src.replace("x + 1", "x + 2")),
        ];

        let p_base = parse(base_src).expect("parse base");
        let empty = BTreeMap::new();
        let env_base = compute_fn_env_index(&p_base, &empty);
        let consumer_base = p_base
            .items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name == "consumer"))
            .expect("consumer fn");
        let key_base = compute_fn_item_key(&env_base, consumer_base, &p_base);

        for (label, mutated_src) in mutations {
            let p_mut = parse(&mutated_src)
                .unwrap_or_else(|e| panic!("parse mutation `{}` failed: {}", label, e));
            let env_mut = compute_fn_env_index(&p_mut, &empty);
            let consumer_mut = p_mut
                .items
                .iter()
                .find(|it| matches!(it, Item::Fn(f) if f.name == "consumer"))
                .expect("consumer fn in mutated");
            let key_mut = compute_fn_item_key(&env_mut, consumer_mut, &p_mut);
            assert!(
                env_base.base_env_hash != env_mut.base_env_hash || key_base != key_mut,
                "CACHE SOUNDNESS FAILURE: upstream `{}` mutation failed to invalidate downstream `consumer` cache key!",
                label
            );
        }
    }

    #[test]
    fn kova_p1_std_fn_cache_hits_across_distinct_programs_with_different_file_ids() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let load_inline = |name: &str, src: &str| {
            let fake = repo_root.join(format!("examples/basics/__{}.taut", name));
            let mut ov = BTreeMap::new();
            ov.insert(fake.clone(), src.to_string());
            taut_pkg::load_package_with_overlays(
                &fake,
                taut_pkg::LoadMode::Production,
                &BTreeMap::new(),
                &ov,
            )
            .expect("load std cache fixture")
        };
        let src_a = r#"
import std.time

pub fn prog_a() Int {
    time.days_from_civil(2026, 1, 1)
}
"#;
        // Program B imports std.math BEFORE std.time so `std/time` receives a different numeric `file_id`
        // AND completely different user items!
        let src_b = r#"
import std.math
import std.time

pub pure fn extra_user_helper(x Int) Int { x + 7 }

pub fn prog_b(x Int) Int {
    let d = time.days_from_civil(2026, 1, 1)
    let m = math.gcd(extra_user_helper(x), 12)
    d + m
}
"#;
        let prog_a = load_inline("kova_std_cache_a", src_a);
        let prog_b = load_inline("kova_std_cache_b", src_b);

        // Sanity-check that `std/time` indeed received distinct file_ids in prog_a vs prog_b
        // and that its per-item key is identical across both programs!
        let env_a = compute_fn_env_index(&prog_a, &BTreeMap::new());
        let env_b = compute_fn_env_index(&prog_b, &BTreeMap::new());
        let time_item_a = prog_a
            .items
            .iter()
            .find(|it| {
                let Item::Fn(f) = it else { return false };
                prog_a
                    .source_files
                    .get(f.span.file_id as usize)
                    .and_then(|p| canonical_std_rel_path(p))
                    .is_some_and(|r| r.starts_with("std/time/"))
            })
            .expect("std/time fn item in prog_a");
        let (time_fn_name, time_fid_a) = match time_item_a {
            Item::Fn(f) => (f.name.clone(), f.span.file_id),
            _ => unreachable!(),
        };
        let time_item_b = prog_b
            .items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name == time_fn_name))
            .expect("matching std/time fn item in prog_b");
        let time_fid_b = match time_item_b {
            Item::Fn(f) => f.span.file_id,
            _ => unreachable!(),
        };
        assert_ne!(
            time_fid_a,
            time_fid_b,
            "fixture must assign distinct file_id to std/time across programs A and B"
        );
        let key_a = compute_fn_item_key(&env_a, time_item_a, &prog_a);
        let key_b = compute_fn_item_key(&env_b, time_item_b, &prog_b);
        assert!(
            key_a.starts_with("std_"),
            "std/ item key must use cross-program std_ namespace, got: {}",
            key_a
        );
        assert_eq!(
            key_a, key_b,
            "std/time item cache key MUST be identical across distinct programs with different file_ids!"
        );

        // Verify full check_program produces valid file_ids on all proofs for prog_b!
        let rep_a = check_program(&prog_a);
        assert!(rep_a.ok, "prog_a check failed: {:?}", rep_a.diagnostics);
        let rep_b = check_program(&prog_b);
        assert!(rep_b.ok, "prog_b check failed: {:?}", rep_b.diagnostics);
        assert!(
            rep_b.proofs.iter().all(|p| (p.span.file_id as usize) < prog_b.source_files.len()),
            "every proof span.file_id must remain valid after cross-program std/ cache re-anchoring"
        );
        let has_reanchored_time_proof = rep_b.proofs.iter().any(|p| p.span.file_id == time_fid_b);
        assert!(
            has_reanchored_time_proof,
            "expected std/time proofs in prog_b to be re-anchored to prog_b's file_id {}",
            time_fid_b
        );
    }
}
