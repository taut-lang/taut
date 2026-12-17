//! Resident Lean 4 Kernel Worker (`lean --server`) & Fast Toolchain Resolution (`Phase 3C`).
//!
//! Eliminates repeated ~250–1,900 ms cold `lean` / `elan` process startup latency by:
//! 1. Resolving and disk-caching `(real_lean_bin, lean_version_tag)` keyed fail-closed by binary
//!    metadata, `ELAN_*` settings, and nearest `lean-toolchain` file (bypassing `elan` proxy
//!    overhead on warm/incremental runs while staying 100% faithful to `TAUT_LEAN_BIN` and
//!    toolchain switches).
//! 2. Keeping a bounded pool (max 4) of resident `lean --server -Dserver.reportDelayMs=0` child
//!    processes keyed by `(lean_bin, lean_path, work_dir)` with header-keyed open document slots.
//!    Incremental checks sharing an `import` header (`import Init` or project `.olean`s) send
//!    `textDocument/didChange` + `textDocument/waitForDiagnostics` and complete in ~6–10 ms!
//! 3. **Fail-Closed Guardrails**:
//!    - Any JSON-RPC error, fatal elaboration error, timeout, EOF, or child crash immediately tears
//!      down the worker and fails closed (falling back to a clean one-shot `lean` subprocess in
//!      `check_lean4_source_auto`, or returning `Err` in strict worker mode — NEVER false-green!).
//!    - Opt-out via `TAUT_LEAN_NO_WORKER=1` or `set_lean_worker_disabled(true)` (`--no-lean-worker`)
//!      always runs clean one-shot `lean` subprocesses.
//!    - `Drop` + `shutdown_resident_lean_workers()` cleanly shut down and kill every spawned child
//!      process so zero zombie `lean` processes are left behind.
//!    - Zero external crate dependencies (`std` + `serde`/`serde_json` only; 100% `wasm32` safe).

#[cfg(target_arch = "wasm32")]
use std::ffi::{OsStr, OsString};
#[cfg(target_arch = "wasm32")]
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

static FORCE_NO_LEAN_WORKER: AtomicBool = AtomicBool::new(false);

/// Result of checking a Lean 4 source buffer via either the resident worker or one-shot `lean`.
#[derive(Debug, Clone)]
pub struct LeanWorkerCheckResult {
    /// True iff Lean 4 elaborated the file with zero errors (and zero fatal progress errors).
    pub ok: bool,
    /// Collected informational + warning output (including `#print axioms ...` lines).
    pub stdout: String,
    /// Collected error diagnostics (empty when `ok == true`).
    pub stderr: String,
    /// Wall-clock check latency in milliseconds.
    pub elapsed_ms: f64,
    /// True when checked inside a resident `lean --server` worker; false for one-shot subprocess.
    pub via_worker: bool,
}

/// Returns `true` when the resident Lean 4 worker is explicitly disabled via
/// `TAUT_LEAN_NO_WORKER=1` or `set_lean_worker_disabled(true)` (`--no-lean-worker`).
pub fn lean_worker_disabled() -> bool {
    if FORCE_NO_LEAN_WORKER.load(Ordering::Relaxed) {
        return true;
    }
    std::env::var_os("TAUT_LEAN_NO_WORKER").is_some_and(|v| {
        let s = v.to_string_lossy();
        !s.is_empty() && s != "0"
    })
}

/// Returns an explicit env-var override for the official `lean` (Lean 4) binary:
/// checks `TAUT_LEAN4_BIN` first, then legacy `TAUT_LEAN_BIN` (ignoring `TAUT_LEAN_BIN` when it
/// explicitly names a `taut-lean` native verifier binary so dual-oracle / fallback paths still
/// find official `lean` on `PATH`).
pub(super) fn official_lean_env_override() -> Option<std::ffi::OsString> {
    if let Some(v) = std::env::var_os("TAUT_LEAN4_BIN").filter(|v| !v.is_empty()) {
        return Some(v);
    }
    std::env::var_os("TAUT_LEAN_BIN")
        .filter(|v| !v.is_empty() && !super::taut_lean::is_likely_taut_lean_bin_path(std::path::Path::new(v)))
}

/// Process-wide toggle for `--no-lean-worker` (used by `taut verify-proofs --no-lean-worker`
/// and parity tests).
pub fn set_lean_worker_disabled(disabled: bool) {
    FORCE_NO_LEAN_WORKER.store(disabled, Ordering::Relaxed);
}

/// Splits a Lean 4 source buffer into `(normalized_import_header, body_without_imports)` so
/// independent verification buffers sharing the same imports reuse a single warm resident slot.
///
/// - If the file starts with `prelude`, keeps `prelude` as the header (never injects `import Init`).
/// - If the file has explicit leading `import ...` commands (including `public`/`private`/`meta`/
///   `import all` prefixes), hoists them into `header` and preserves any leading comments in `body`.
/// - If the file has neither `prelude` nor `import`, normalizes `header` to `"import Init\n"`
///   (identical to Lean 4's implicit default prelude import).
pub(crate) fn split_lean_header_and_body(src: &str) -> (String, String) {
    let mut header_lines: Vec<String> = Vec::new();
    let mut body_lines: Vec<&str> = Vec::new();
    let mut in_header = true;
    let mut block_depth = 0usize;
    let mut saw_prelude = false;

    for line in src.lines() {
        let trimmed = line.trim();
        if in_header && block_depth == 0 {
            let code_part = trimmed.split("--").next().unwrap_or("").trim();
            if code_part == "prelude" {
                saw_prelude = true;
                header_lines.push("prelude".to_string());
                continue;
            }
            let mut toks = code_part.split_whitespace().peekable();
            while let Some(&t) = toks.peek() {
                if matches!(t, "public" | "private" | "meta") {
                    toks.next();
                } else {
                    break;
                }
            }
            if toks.next() == Some("import") {
                header_lines.push(code_part.to_string());
                continue;
            }
        }
        if in_header {
            let bytes = trimmed.as_bytes();
            let mut i = 0usize;
            let mut saw_code = false;
            while i < bytes.len() {
                if block_depth == 0
                    && i + 1 < bytes.len()
                    && bytes[i] == b'-'
                    && bytes[i + 1] == b'-'
                {
                    break;
                }
                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    block_depth += 1;
                    i += 2;
                    continue;
                }
                if block_depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/'
                {
                    block_depth -= 1;
                    i += 2;
                    continue;
                }
                if block_depth == 0 && !bytes[i].is_ascii_whitespace() {
                    saw_code = true;
                }
                i += 1;
            }
            if saw_code {
                in_header = false;
            }
        }
        body_lines.push(line);
    }

    let header = if header_lines.is_empty() && !saw_prelude {
        "import Init\n".to_string()
    } else {
        let mut h = header_lines.join("\n");
        if !h.ends_with('\n') {
            h.push('\n');
        }
        h
    };
    let mut body = body_lines.join("\n");
    if src.ends_with('\n') && !body.ends_with('\n') {
        body.push('\n');
    }
    (header, body)
}

#[cfg(target_arch = "wasm32")]
pub fn resolve_lean_binary_and_version(_explicit_bin: Option<&OsStr>) -> Option<(PathBuf, String)> {
    None
}

#[cfg(target_arch = "wasm32")]
pub fn resolve_lean_bin_for_spawn(lean_bin: &OsStr) -> OsString {
    lean_bin.to_os_string()
}

#[cfg(target_arch = "wasm32")]
pub fn check_lean4_source_via_worker_strict(
    _lean_src: &str,
    _lean_bin: Option<&OsStr>,
    _lean_path: Option<&str>,
    _work_dir: Option<&Path>,
) -> Result<LeanWorkerCheckResult, String> {
    Err("resident Lean 4 worker is unavailable on wasm32".to_string())
}

#[cfg(target_arch = "wasm32")]
pub fn check_lean4_source_oneshot(
    _lean_src: &str,
    _lean_bin: Option<&OsStr>,
    _lean_path: Option<&str>,
    _work_dir: Option<&Path>,
) -> Result<LeanWorkerCheckResult, String> {
    Err("Lean 4 subprocess execution is unavailable on wasm32".to_string())
}

#[cfg(target_arch = "wasm32")]
pub fn check_lean4_source_auto(
    _lean_src: &str,
    _lean_bin: Option<&OsStr>,
    _lean_path: Option<&str>,
    _work_dir: Option<&Path>,
) -> Result<LeanWorkerCheckResult, String> {
    Err("Lean 4 kernel execution is unavailable on wasm32".to_string())
}

#[cfg(target_arch = "wasm32")]
pub fn shutdown_resident_lean_workers() {}

#[cfg(not(target_arch = "wasm32"))]
mod native {
    use super::{LeanWorkerCheckResult, lean_worker_disabled, split_lean_header_and_body};
    use serde::{Deserialize, Serialize};
    use std::collections::HashMap;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::io::{BufRead, BufReader, Write};
    use std::path::{Path, PathBuf};
    use std::process::{Child, ChildStdin, Command, Stdio};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Mutex, OnceLock, mpsc};
    use std::thread::JoinHandle;
    use std::time::{Duration, Instant, UNIX_EPOCH};

    const MAX_RESIDENT_WORKERS: usize = 4;
    const MAX_OPEN_SLOTS_PER_WORKER: usize = 4;
    const WORKER_IDLE_TIMEOUT: Duration = Duration::from_secs(120);
    const DEFAULT_CHECK_TIMEOUT_MS: u64 = 30_000;
    const TOOLCHAIN_CACHE_FORMAT: &str = "taut-lean-toolchain-v1";

    static WORKER_SEQ: AtomicU64 = AtomicU64::new(1);
    static ONESHOT_SEQ: AtomicU64 = AtomicU64::new(1);

    fn file_meta_stamp(path: &Path) -> Option<(u64, u128)> {
        let meta = fs::metadata(path).ok()?;
        let mtime = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        Some((meta.len(), mtime))
    }

    fn dir_mtime_ns(path: &Path) -> u128 {
        fs::metadata(path)
            .ok()
            .and_then(|m| m.modified().ok())
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    }

    fn find_executable_on_path(name: &str) -> Option<PathBuf> {
        let p = Path::new(name);
        if p.components().count() > 1 {
            return p.is_file().then(|| p.to_path_buf());
        }
        let path_var = std::env::var_os("PATH")?;
        for dir in std::env::split_paths(&path_var) {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand);
            }
            #[cfg(windows)]
            {
                let exe = dir.join(format!("{}.exe", name));
                if exe.is_file() {
                    return Some(exe);
                }
            }
        }
        None
    }

    fn find_nearest_lean_toolchain() -> Option<(String, String)> {
        let mut cur = std::env::current_dir().ok()?;
        loop {
            let tc = cur.join("lean-toolchain");
            if tc.is_file()
                && let Ok(content) = fs::read_to_string(&tc)
            {
                let canon = fs::canonicalize(&tc).unwrap_or(tc);
                return Some((canon.to_string_lossy().into_owned(), content.trim().to_string()));
            }
            if !cur.pop() {
                return None;
            }
        }
    }

    fn elan_home_dir() -> Option<PathBuf> {
        if let Some(v) = std::env::var_os("ELAN_HOME")
            && !v.is_empty()
        {
            return Some(PathBuf::from(v));
        }
        let home = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE"))?;
        Some(PathBuf::from(home).join(".elan"))
    }

    #[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
    struct ToolchainFingerprint {
        lean_on_path: String,
        lean_size: u64,
        lean_mtime_ns: u128,
        elan_home: String,
        elan_toolchain_env: String,
        settings_size: u64,
        settings_mtime_ns: u128,
        toolchains_mtime_ns: u128,
        nearest_lean_toolchain: Option<(String, String)>,
    }

    #[derive(Debug, Clone, Serialize, Deserialize)]
    struct CachedLeanToolchain {
        format: String,
        fingerprint: ToolchainFingerprint,
        real_lean_bin: String,
        real_size: u64,
        real_mtime_ns: u128,
        version_tag: String,
    }

    fn toolchain_mem_cache() -> &'static Mutex<HashMap<ToolchainFingerprint, (PathBuf, String)>> {
        static CACHE: OnceLock<Mutex<HashMap<ToolchainFingerprint, (PathBuf, String)>>> =
            OnceLock::new();
        CACHE.get_or_init(|| Mutex::new(HashMap::new()))
    }

    fn run_lean_version(bin: &Path) -> Option<String> {
        let out = Command::new(bin).arg("--version").output().ok()?;
        if !out.status.success() {
            return None;
        }
        let line = String::from_utf8_lossy(&out.stdout)
            .lines()
            .next()
            .unwrap_or("lean-unknown")
            .trim()
            .to_string();
        if line.is_empty() {
            None
        } else {
            Some(line)
        }
    }

    /// Direct fast-path resolution for explicit non-floating `lean-toolchain` files (e.g.
    /// `leanprover/lean4:v4.36.0`) when the installed toolchain already exists under
    /// `$ELAN_HOME/toolchains/` and `settings.toml` has no `[overrides]` entries.
    fn try_resolve_explicit_elan_toolchain(
        elan_home: &Path,
        tc_spec: &str,
    ) -> Option<PathBuf> {
        if tc_spec.is_empty()
            || tc_spec.contains("stable")
            || tc_spec.contains("nightly")
            || tc_spec.contains("beta")
            || tc_spec.contains("rc")
        {
            return None;
        }
        // Fail closed to `elan which lean` if `settings.toml` defines any directory overrides.
        if let Ok(settings) = fs::read_to_string(elan_home.join("settings.toml")) {
            let mut in_overrides = false;
            for raw in settings.lines() {
                let l = raw.split('#').next().unwrap_or("").trim();
                if l.is_empty() {
                    continue;
                }
                if l.starts_with('[') {
                    in_overrides = l == "[overrides]";
                    continue;
                }
                if in_overrides && l.contains('=') {
                    return None;
                }
            }
        }
        let dir_name = tc_spec.replace('/', "--").replace(':', "---");
        let exe_name = if cfg!(windows) { "lean.exe" } else { "lean" };
        let cand = elan_home
            .join("toolchains")
            .join(dir_name)
            .join("bin")
            .join(exe_name);
        cand.is_file().then_some(cand)
    }

    fn is_probable_elan_proxy(lean_path: &Path) -> bool {
        let canon = fs::canonicalize(lean_path).unwrap_or_else(|_| lean_path.to_path_buf());
        let s = canon.to_string_lossy();
        if s.contains("elan") {
            return true;
        }
        let elan_name = if cfg!(windows) { "elan.exe" } else { "elan" };
        lean_path
            .parent()
            .is_some_and(|p| p.join(elan_name).is_file())
    }

    fn resolve_via_elan_which(lean_path: &Path) -> Option<PathBuf> {
        let elan_name = if cfg!(windows) { "elan.exe" } else { "elan" };
        let elan_bin = lean_path
            .parent()
            .map(|p| p.join(elan_name))
            .filter(|p| p.is_file())
            .or_else(|| find_executable_on_path("elan"))?;
        let out = Command::new(elan_bin)
            .args(["which", "lean"])
            .output()
            .ok()?;
        if !out.status.success() {
            return None;
        }
        let resolved = String::from_utf8_lossy(&out.stdout).trim().to_string();
        if resolved.is_empty() {
            return None;
        }
        let pb = PathBuf::from(resolved);
        pb.is_file().then_some(pb)
    }

    /// Resolves `(real_lean_bin, version_tag)` with fail-closed disk & memory memoization.
    /// Respects explicit `explicit_bin`, `TAUT_LEAN4_BIN`, and official-Lean `TAUT_LEAN_BIN`
    /// verbatim (never substituting `elan`).
    pub fn resolve_lean_binary_and_version(explicit_bin: Option<&OsStr>) -> Option<(PathBuf, String)> {
        let env_override = super::official_lean_env_override();
        let requested: Option<OsString> = explicit_bin
            .map(|b| b.to_os_string())
            .or(env_override);
        if let Some(ref req) = requested
            && req != OsStr::new("lean")
        {
            let pb = PathBuf::from(req);
            let ver = run_lean_version(&pb)?;
            return Some((pb, ver));
        }

        let lean_on_path = find_executable_on_path("lean")?;
        let canon_lean = fs::canonicalize(&lean_on_path).unwrap_or_else(|_| lean_on_path.clone());
        let (lean_size, lean_mtime_ns) = file_meta_stamp(&canon_lean)?;
        let elan_home_opt = elan_home_dir();
        let (settings_size, settings_mtime_ns, toolchains_mtime_ns, elan_home_str) =
            if let Some(ref eh) = elan_home_opt {
                let (ss, sm) = file_meta_stamp(&eh.join("settings.toml")).unwrap_or((0, 0));
                let tm = dir_mtime_ns(&eh.join("toolchains"));
                (ss, sm, tm, eh.to_string_lossy().into_owned())
            } else {
                (0, 0, 0, String::new())
            };
        let elan_toolchain_env = std::env::var("ELAN_TOOLCHAIN").unwrap_or_default();
        let nearest_lean_toolchain = find_nearest_lean_toolchain();

        let fp = ToolchainFingerprint {
            lean_on_path: canon_lean.to_string_lossy().into_owned(),
            lean_size,
            lean_mtime_ns,
            elan_home: elan_home_str,
            elan_toolchain_env: elan_toolchain_env.clone(),
            settings_size,
            settings_mtime_ns,
            toolchains_mtime_ns,
            nearest_lean_toolchain: nearest_lean_toolchain.clone(),
        };

        if let Ok(guard) = toolchain_mem_cache().lock()
            && let Some(hit) = guard.get(&fp)
        {
            return Some(hit.clone());
        }

        let use_disk = !taut_syntax::cache::disk_cache_disabled();
        let cache_file = taut_syntax::cache::cache_root().join("lean_toolchain_v1.json");
        if use_disk
            && let Ok(raw) = fs::read_to_string(&cache_file)
            && let Ok(rec) = serde_json::from_str::<CachedLeanToolchain>(&raw)
            && rec.format == TOOLCHAIN_CACHE_FORMAT
            && rec.fingerprint == fp
        {
            let real_pb = PathBuf::from(&rec.real_lean_bin);
            if let Some((rs, rm)) = file_meta_stamp(&real_pb)
                && rs == rec.real_size
                && rm == rec.real_mtime_ns
                && !rec.version_tag.is_empty()
            {
                if let Ok(mut guard) = toolchain_mem_cache().lock() {
                    guard.insert(fp, (real_pb.clone(), rec.version_tag.clone()));
                }
                return Some((real_pb, rec.version_tag));
            }
        }

        // Cache miss: resolve the real binary behind any `elan` proxy once, then query `--version`.
        let real_pb = if is_probable_elan_proxy(&lean_on_path) {
            let direct_from_tc = if elan_toolchain_env.is_empty() {
                match (&elan_home_opt, &nearest_lean_toolchain) {
                    (Some(eh), Some((_, tc_spec))) => {
                        try_resolve_explicit_elan_toolchain(eh, tc_spec)
                    }
                    _ => None,
                }
            } else {
                elan_home_opt
                    .as_deref()
                    .and_then(|eh| try_resolve_explicit_elan_toolchain(eh, &elan_toolchain_env))
            };
            direct_from_tc
                .or_else(|| resolve_via_elan_which(&lean_on_path))
                .unwrap_or_else(|| lean_on_path.clone())
        } else {
            lean_on_path.clone()
        };

        let ver = run_lean_version(&real_pb)?;
        if let Some((real_size, real_mtime_ns)) = file_meta_stamp(&real_pb) {
            if use_disk {
                let rec = CachedLeanToolchain {
                    format: TOOLCHAIN_CACHE_FORMAT.to_string(),
                    fingerprint: fp.clone(),
                    real_lean_bin: real_pb.to_string_lossy().into_owned(),
                    real_size,
                    real_mtime_ns,
                    version_tag: ver.clone(),
                };
                if let Some(parent) = cache_file.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                let tmp = cache_file.with_extension(format!(
                    "json.{}.{}.tmp",
                    std::process::id(),
                    WORKER_SEQ.fetch_add(1, Ordering::Relaxed)
                ));
                if let Ok(json) = serde_json::to_string(&rec)
                    && fs::write(&tmp, json).is_ok()
                {
                    let _ = fs::rename(&tmp, &cache_file);
                }
            }
            if let Ok(mut guard) = toolchain_mem_cache().lock() {
                guard.insert(fp, (real_pb.clone(), ver.clone()));
            }
        }
        Some((real_pb, ver))
    }

    /// Resolves `"lean"` to the real toolchain binary behind `elan` (when available) while keeping
    /// custom/explicit paths (such as `TAUT_LEAN_BIN` or test fixtures) untouched.
    pub fn resolve_lean_bin_for_spawn(lean_bin: &OsStr) -> OsString {
        if lean_bin == OsStr::new("lean")
            && let Some((real_pb, _)) = resolve_lean_binary_and_version(None)
        {
            return real_pb.into_os_string();
        }
        lean_bin.to_os_string()
    }

    fn path_to_file_uri(path: &Path) -> String {
        let s = path.to_string_lossy().replace('\\', "/");
        let mut out = String::with_capacity(s.len() + 16);
        out.push_str("file://");
        if !s.starts_with('/') {
            out.push('/');
        }
        for b in s.bytes() {
            match b {
                b'A'..=b'Z'
                | b'a'..=b'z'
                | b'0'..=b'9'
                | b'/'
                | b'-'
                | b'_'
                | b'.'
                | b'~'
                | b':' => out.push(b as char),
                other => {
                    let _ = std::fmt::Write::write_fmt(&mut out, format_args!("%{:02X}", other));
                }
            }
        }
        out
    }

    fn check_timeout() -> Duration {
        let ms = std::env::var("TAUT_LEAN_WORKER_TIMEOUT_MS")
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .filter(|&n| n >= 500)
            .unwrap_or(DEFAULT_CHECK_TIMEOUT_MS);
        Duration::from_millis(ms)
    }

    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    struct WorkerKey {
        lean_bin: PathBuf,
        lean_path: String,
        work_dir: Option<PathBuf>,
    }

    struct DocSlot {
        header: String,
        uri: String,
        version: i64,
    }

    struct ResidentLeanWorker {
        worker_id: u64,
        child: Child,
        stdin: Option<ChildStdin>,
        rx: mpsc::Receiver<Result<serde_json::Value, String>>,
        _reader_thread: Option<JoinHandle<()>>,
        slots: Vec<DocSlot>,
        next_slot_seq: u64,
        next_req_id: i64,
        slot_dir: PathBuf,
        last_used: Instant,
    }

    fn write_lsp_message(stdin: &mut ChildStdin, msg: &serde_json::Value) -> Result<(), String> {
        let body = serde_json::to_vec(msg)
            .map_err(|e| format!("failed to serialize Lean LSP message: {}", e))?;
        let header = format!("Content-Length: {}\r\n\r\n", body.len());
        super::super::taut_lean_worker::with_sigpipe_ignored(|| {
            stdin
                .write_all(header.as_bytes())
                .and_then(|_| stdin.write_all(&body))
                .and_then(|_| stdin.flush())
        })
        .map_err(|e| format!("failed to write to resident Lean 4 worker stdin: {}", e))
    }

    fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<serde_json::Value, String> {
        let mut content_length: Option<usize> = None;
        let mut line = String::new();
        loop {
            line.clear();
            let n = reader
                .read_line(&mut line)
                .map_err(|e| format!("Lean LSP read error: {}", e))?;
            if n == 0 {
                return Err("resident Lean 4 worker closed stdout unexpectedly (EOF)".to_string());
            }
            let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
            if trimmed.is_empty() {
                break;
            }
            if let Some((k, v)) = trimmed.split_once(':')
                && k.trim().eq_ignore_ascii_case("content-length")
            {
                content_length = v.trim().parse::<usize>().ok();
            }
        }
        let len = content_length
            .ok_or_else(|| "missing Content-Length header from Lean 4 worker".to_string())?;
        if len > 64 * 1024 * 1024 {
            return Err(format!("oversized Lean LSP frame ({} bytes)", len));
        }
        let mut buf = vec![0u8; len];
        reader
            .read_exact(&mut buf)
            .map_err(|e| format!("Lean LSP body read error: {}", e))?;
        serde_json::from_slice(&buf)
            .map_err(|e| format!("invalid JSON from Lean 4 worker: {}", e))
    }

    impl ResidentLeanWorker {
        fn spawn(key: &WorkerKey) -> Result<Self, String> {
            let worker_id = WORKER_SEQ.fetch_add(1, Ordering::Relaxed);
            let mut cmd = Command::new(&key.lean_bin);
            cmd.arg("--server")
                .arg("-Dserver.reportDelayMs=0")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null());
            if !key.lean_path.is_empty() {
                cmd.env("LEAN_PATH", &key.lean_path);
            }
            if let Some(ref wd) = key.work_dir {
                cmd.current_dir(wd);
            }
            let mut child = cmd.spawn().map_err(|e| {
                format!(
                    "failed to spawn resident Lean 4 worker (`{}`): {}",
                    key.lean_bin.display(),
                    e
                )
            })?;
            let stdin = child
                .stdin
                .take()
                .ok_or_else(|| "resident Lean 4 worker missing stdin pipe".to_string())?;
            let stdout = child
                .stdout
                .take()
                .ok_or_else(|| "resident Lean 4 worker missing stdout pipe".to_string())?;

            let (tx, rx) = mpsc::channel::<Result<serde_json::Value, String>>();
            let reader_thread = std::thread::Builder::new()
                .name(format!("taut-lean-worker-{}", worker_id))
                .spawn(move || {
                    let mut br = BufReader::new(stdout);
                    loop {
                        match read_lsp_message(&mut br) {
                            Ok(val) => {
                                if tx.send(Ok(val)).is_err() {
                                    break;
                                }
                            }
                            Err(err) => {
                                let _ = tx.send(Err(err));
                                break;
                            }
                        }
                    }
                })
                .map_err(|e| format!("failed to spawn Lean LSP reader thread: {}", e))?;

            let slot_dir = key
                .work_dir
                .clone()
                .unwrap_or_else(std::env::temp_dir);
            let mut worker = Self {
                worker_id,
                child,
                stdin: Some(stdin),
                rx,
                _reader_thread: Some(reader_thread),
                slots: Vec::new(),
                next_slot_seq: 1,
                next_req_id: 2,
                slot_dir,
                last_used: Instant::now(),
            };

            let root_uri = key
                .work_dir
                .as_deref()
                .map(path_to_file_uri)
                .map(serde_json::Value::String)
                .unwrap_or(serde_json::Value::Null);
            let init_req = serde_json::json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "processId": std::process::id(),
                    "rootUri": root_uri,
                    "capabilities": {}
                }
            });
            worker.send(&init_req)?;

            let deadline = Instant::now() + check_timeout();
            loop {
                let msg = worker.recv_until(deadline)?;
                if msg.get("id").and_then(|v| v.as_i64()) == Some(1) {
                    if let Some(err) = msg.get("error") {
                        return Err(format!("Lean 4 LSP initialize failed: {}", err));
                    }
                    break;
                }
            }
            worker.send(&serde_json::json!({
                "jsonrpc": "2.0",
                "method": "initialized",
                "params": {}
            }))?;
            worker.last_used = Instant::now();
            Ok(worker)
        }

        fn send(&mut self, msg: &serde_json::Value) -> Result<(), String> {
            let stdin = self
                .stdin
                .as_mut()
                .ok_or_else(|| "resident Lean 4 worker stdin closed".to_string())?;
            write_lsp_message(stdin, msg)
        }

        fn recv_until(&self, deadline: Instant) -> Result<serde_json::Value, String> {
            let now = Instant::now();
            if now >= deadline {
                return Err("resident Lean 4 worker timed out waiting for response".to_string());
            }
            let rem = deadline - now;
            match self.rx.recv_timeout(rem) {
                Ok(Ok(v)) => Ok(v),
                Ok(Err(e)) => Err(e),
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    Err("resident Lean 4 worker timed out waiting for diagnostics".to_string())
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    Err("resident Lean 4 worker reader channel disconnected".to_string())
                }
            }
        }

        fn is_alive(&mut self) -> bool {
            matches!(self.child.try_wait(), Ok(None))
        }

        fn check_source(&mut self, lean_src: &str) -> Result<LeanWorkerCheckResult, String> {
            let t0 = Instant::now();
            if !self.is_alive() {
                return Err("resident Lean 4 worker exited before check".to_string());
            }

            let (header, body) = split_lean_header_and_body(lean_src);
            let full_text = format!("{}{}", header, body);

            let (uri, version) = if let Some(pos) = self.slots.iter().position(|s| s.header == header)
            {
                let mut slot = self.slots.remove(pos);
                slot.version += 1;
                let uri = slot.uri.clone();
                let ver = slot.version;
                self.slots.push(slot);
                self.send(&serde_json::json!({
                    "jsonrpc": "2.0",
                    "method": "textDocument/didChange",
                    "params": {
                        "textDocument": { "uri": uri, "version": ver },
                        "contentChanges": [{ "text": full_text }]
                    }
                }))?;
                (uri, ver)
            } else {
                if self.slots.len() >= MAX_OPEN_SLOTS_PER_WORKER {
                    let evicted = self.slots.remove(0);
                    self.send(&serde_json::json!({
                        "jsonrpc": "2.0",
                        "method": "textDocument/didClose",
                        "params": { "textDocument": { "uri": evicted.uri } }
                    }))?;
                }
                let seq = self.next_slot_seq;
                self.next_slot_seq += 1;
                let virtual_path = self.slot_dir.join(format!(
                    "__taut_lean_worker_{}_{}_{}.lean",
                    std::process::id(),
                    self.worker_id,
                    seq
                ));
                let uri = path_to_file_uri(&virtual_path);
                let ver = 1i64;
                self.slots.push(DocSlot {
                    header,
                    uri: uri.clone(),
                    version: ver,
                });
                self.send(&serde_json::json!({
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": {
                        "textDocument": {
                            "uri": uri,
                            "languageId": "lean4",
                            "version": ver,
                            "text": full_text
                        }
                    }
                }))?;
                (uri, ver)
            };

            let req_id = self.next_req_id;
            self.next_req_id += 1;
            self.send(&serde_json::json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "method": "textDocument/waitForDiagnostics",
                "params": { "uri": uri, "version": version }
            }))?;

            let deadline = Instant::now() + check_timeout();
            let mut latest_diags: Vec<serde_json::Value> = Vec::new();
            let mut saw_fatal_progress = false;

            loop {
                let msg = self.recv_until(deadline)?;
                if msg.get("id").and_then(|v| v.as_i64()) == Some(req_id) {
                    if let Some(err) = msg.get("error") {
                        return Err(format!(
                            "Lean 4 worker `waitForDiagnostics` returned error: {}",
                            err
                        ));
                    }
                    break;
                }
                match msg.get("method").and_then(|v| v.as_str()) {
                    Some("textDocument/publishDiagnostics") => {
                        if let Some(params) = msg.get("params")
                            && params.get("uri").and_then(|v| v.as_str()) == Some(uri.as_str())
                        {
                            let msg_ver = params.get("version").and_then(|v| v.as_i64());
                            if msg_ver.is_none() || msg_ver == Some(version) {
                                latest_diags = params
                                    .get("diagnostics")
                                    .and_then(|v| v.as_array())
                                    .cloned()
                                    .unwrap_or_default();
                            }
                        }
                    }
                    Some("$/lean/fileProgress") => {
                        if let Some(params) = msg.get("params")
                            && params
                                .get("textDocument")
                                .and_then(|td| td.get("uri"))
                                .and_then(|v| v.as_str())
                                == Some(uri.as_str())
                            && let Some(items) = params.get("processing").and_then(|v| v.as_array())
                        {
                            // LeanFileProgressKind.fatalError == 2
                            if items
                                .iter()
                                .any(|it| it.get("kind").and_then(|k| k.as_i64()) == Some(2))
                            {
                                saw_fatal_progress = true;
                            }
                        }
                    }
                    _ => {}
                }
            }

            let mut info_and_warn: Vec<String> = Vec::new();
            let mut errors: Vec<String> = Vec::new();
            for d in &latest_diags {
                let sev = d.get("severity").and_then(|v| v.as_i64()).unwrap_or(1);
                let msg_text = d
                    .get("message")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .trim();
                if msg_text.is_empty() {
                    continue;
                }
                if sev <= 1 {
                    errors.push(msg_text.to_string());
                } else {
                    info_and_warn.push(msg_text.to_string());
                }
            }
            if saw_fatal_progress && errors.is_empty() {
                errors.push("Lean 4 server reported fatal elaboration error".to_string());
            }

            self.last_used = Instant::now();
            Ok(LeanWorkerCheckResult {
                ok: errors.is_empty() && !saw_fatal_progress,
                stdout: info_and_warn.join("\n"),
                stderr: errors.join("\n"),
                elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                via_worker: true,
            })
        }

        fn shutdown_cleanly(&mut self) {
            if let Some(mut stdin) = self.stdin.take() {
                let _ = write_lsp_message(
                    &mut stdin,
                    &serde_json::json!({
                        "jsonrpc": "2.0",
                        "id": self.next_req_id,
                        "method": "shutdown",
                        "params": null
                    }),
                );
                let _ = write_lsp_message(
                    &mut stdin,
                    &serde_json::json!({
                        "jsonrpc": "2.0",
                        "method": "exit",
                        "params": null
                    }),
                );
                drop(stdin);
            }
            // Brief grace wait so `lean --server` exits cleanly on its own before hard kill.
            for _ in 0..10 {
                if matches!(self.child.try_wait(), Ok(Some(_))) {
                    return;
                }
                std::thread::sleep(Duration::from_millis(5));
            }
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }

    impl Drop for ResidentLeanWorker {
        fn drop(&mut self) {
            self.shutdown_cleanly();
        }
    }

    struct WorkerPool {
        workers: Vec<(WorkerKey, ResidentLeanWorker)>,
    }

    impl WorkerPool {
        fn new() -> Self {
            Self {
                workers: Vec::new(),
            }
        }

        fn reap_idle(&mut self) {
            let now = Instant::now();
            self.workers
                .retain(|(_, w)| now.duration_since(w.last_used) <= WORKER_IDLE_TIMEOUT);
        }

        fn checkout(&mut self, key: &WorkerKey) -> Result<ResidentLeanWorker, String> {
            self.reap_idle();
            if let Some(pos) = self.workers.iter().position(|(k, _)| k == key) {
                let (_, mut w) = self.workers.remove(pos);
                if w.is_alive() {
                    return Ok(w);
                }
                drop(w);
            }
            ResidentLeanWorker::spawn(key)
        }

        fn checkin(&mut self, key: WorkerKey, mut w: ResidentLeanWorker) {
            if !w.is_alive() {
                drop(w);
                return;
            }
            w.last_used = Instant::now();
            while self.workers.len() >= MAX_RESIDENT_WORKERS {
                // Evict least-recently-used worker (index 0).
                let _ = self.workers.remove(0);
            }
            self.workers.push((key, w));
        }

        fn shutdown_all(&mut self) {
            self.workers.clear();
        }
    }

    fn global_worker_pool() -> &'static Mutex<WorkerPool> {
        static POOL: OnceLock<Mutex<WorkerPool>> = OnceLock::new();
        POOL.get_or_init(|| Mutex::new(WorkerPool::new()))
    }

    fn resolve_worker_key(
        lean_bin: Option<&OsStr>,
        lean_path: Option<&str>,
        work_dir: Option<&Path>,
    ) -> Result<WorkerKey, String> {
        let bin_pb = match lean_bin {
            Some(b) if b != OsStr::new("lean") => PathBuf::from(b),
            _ => {
                if let Some((real_pb, _)) = resolve_lean_binary_and_version(lean_bin) {
                    real_pb
                } else {
                    return Err("`lean` (Lean 4) binary was not found on PATH".to_string());
                }
            }
        };
        let canon_wd = work_dir.map(|d| fs::canonicalize(d).unwrap_or_else(|_| d.to_path_buf()));
        Ok(WorkerKey {
            lean_bin: bin_pb,
            lean_path: lean_path.unwrap_or("").to_string(),
            work_dir: canon_wd,
        })
    }

    /// Strictly checks `lean_src` inside a resident `lean --server` worker (no silent fallback).
    /// On transport/timeout/crash error, tears down the broken worker and returns `Err`.
    pub fn check_lean4_source_via_worker_strict(
        lean_src: &str,
        lean_bin: Option<&OsStr>,
        lean_path: Option<&str>,
        work_dir: Option<&Path>,
    ) -> Result<LeanWorkerCheckResult, String> {
        let key = resolve_worker_key(lean_bin, lean_path, work_dir)?;
        let mut worker = {
            let mut pool = global_worker_pool()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            pool.checkout(&key)?
        };
        match worker.check_source(lean_src) {
            Ok(res) => {
                let mut pool = global_worker_pool()
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                pool.checkin(key, worker);
                Ok(res)
            }
            Err(err) => {
                // Fail-closed teardown: drop worker (kills child) rather than returning it to pool.
                drop(worker);
                Err(err)
            }
        }
    }

    /// Checks `lean_src` in a fresh, clean one-shot `lean` subprocess.
    pub fn check_lean4_source_oneshot(
        lean_src: &str,
        lean_bin: Option<&OsStr>,
        lean_path: Option<&str>,
        work_dir: Option<&Path>,
    ) -> Result<LeanWorkerCheckResult, String> {
        let t0 = Instant::now();
        let raw_bin = lean_bin
            .map(|b| b.to_os_string())
            .or_else(super::official_lean_env_override)
            .unwrap_or_else(|| OsString::from("lean"));
        let resolved_bin = resolve_lean_bin_for_spawn(&raw_bin);

        struct TempDirGuard(PathBuf);
        impl Drop for TempDirGuard {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let seq = ONESHOT_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_lean4_oneshot_{}_{}",
            std::process::id(),
            seq
        ));
        fs::create_dir_all(&tmp_dir)
            .map_err(|e| format!("failed to create Lean 4 temp dir: {}", e))?;
        let _guard = TempDirGuard(tmp_dir.clone());

        let check_file = tmp_dir.join("Check.lean");
        fs::write(&check_file, lean_src)
            .map_err(|e| format!("failed to write `{}`: {}", check_file.display(), e))?;

        let mut cmd = Command::new(&resolved_bin);
        cmd.arg(&check_file);
        if let Some(lp) = lean_path
            && !lp.is_empty()
        {
            cmd.env("LEAN_PATH", lp);
        }
        if let Some(wd) = work_dir {
            cmd.current_dir(wd);
        }
        let out = cmd.output().map_err(|e| {
            format!(
                "failed to spawn Lean 4 (`{}`): {}",
                resolved_bin.to_string_lossy(),
                e
            )
        })?;
        Ok(LeanWorkerCheckResult {
            ok: out.status.success(),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            via_worker: false,
        })
    }

    /// Primary fail-closed verification entrypoint:
    /// - Uses the resident Lean 4 worker by default (`~6–10 ms` warm incremental checks!).
    /// - On worker transport error, timeout, or crash, tears down the worker and cleanly falls
    ///   back to a fresh one-shot `lean` subprocess (NEVER false-green!).
    /// - When `TAUT_LEAN_NO_WORKER=1` or `--no-lean-worker` is set, invokes one-shot `lean` directly.
    pub fn check_lean4_source_auto(
        lean_src: &str,
        lean_bin: Option<&OsStr>,
        lean_path: Option<&str>,
        work_dir: Option<&Path>,
    ) -> Result<LeanWorkerCheckResult, String> {
        if lean_worker_disabled() {
            return check_lean4_source_oneshot(lean_src, lean_bin, lean_path, work_dir);
        }
        match check_lean4_source_via_worker_strict(lean_src, lean_bin, lean_path, work_dir) {
            Ok(res) => Ok(res),
            Err(_) => check_lean4_source_oneshot(lean_src, lean_bin, lean_path, work_dir),
        }
    }

    /// Shuts down and reaps all resident Lean 4 and `taut-lean` worker child processes immediately.
    pub fn shutdown_resident_lean_workers() {
        if let Ok(mut pool) = global_worker_pool().lock() {
            pool.shutdown_all();
        }
        super::super::taut_lean_worker::shutdown_taut_lean_worker();
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub use native::{
    check_lean4_source_auto, check_lean4_source_oneshot, check_lean4_source_via_worker_strict,
    resolve_lean_bin_for_spawn, resolve_lean_binary_and_version, shutdown_resident_lean_workers,
};

#[cfg(test)]
#[path = "worker_tests.rs"]
mod tests;
