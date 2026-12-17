//! Persistent NDJSON `taut-lean worker` Client & One-Shot `verify-file` Fallback (`M5.2`).
//!
//! Keeps a single resident `taut-lean worker` child process per binary path in a process-global
//! `Mutex<Option<TautLeanWorkerProcess>>`, amortizing Lean 4.36.0 prelude initialization across
//! consecutive verification requests (`~0.2ms–6ms` warm latency via O(1) CoW prelude clones with
//! zero cross-request state leakage).
//!
//! ## Fail-Closed Guardrails
//! - Respects `super::worker::lean_worker_disabled()` (`--no-lean-worker` / `TAUT_LEAN_NO_WORKER=1`):
//!   when disabled, bypasses the worker completely and invokes fresh one-shot `taut-lean verify-file`.
//! - Performs an explicit `{"id": 0, "cmd": "ping"}` handshake on spawn; if the binary is an older
//!   `taut-lean` without `worker` support (or a legacy mock script), falls back cleanly to one-shot
//!   `taut-lean verify-file` (NEVER silently accepting an error).
//! - Validates every JSON response strictly: exact matching `id`, strict boolean `ok`, recognized
//!   `mode`, integer `decls`/`thms`, valid `transitive_axioms` (and optional `theorem_axioms`),
//!   and fail-closed `validate_taut_lean_axioms(...)`.
//! - On broken pipe / unexpected EOF / timeout / worker crash mid-request, drops and reaps the
//!   dead handle, respawns ONCE for retry, and fails closed if the retry also crashes or rejects.
//! - Protocol violations (`id` mismatch, truncated/malformed JSON) drop the worker and fail closed
//!   immediately without retrying.
//! - `Drop` and `shutdown_taut_lean_worker()` send `{"id": ..., "cmd": "shutdown"}` and wait/kill
//!   cleanly so zero zombie processes remain.

#[cfg(any(not(target_arch = "wasm32"), test))]
use super::taut_lean::{
    ALLOWED_TAUT_LEAN_AXIOMS, validate_taut_lean_axioms,
};
use super::taut_lean::TautLeanVerifyResult;
#[cfg(any(not(target_arch = "wasm32"), test))]
use std::collections::BTreeMap;
#[cfg(target_arch = "wasm32")]
use std::path::Path;

/// Resolves the effective axiom allowlist matching `taut-lean` CLI semantics.
#[cfg(any(not(target_arch = "wasm32"), test))]
pub(super) fn effective_allow_axioms<'a>(allow_axioms: &'a [&'a str], strict: bool) -> &'a [&'a str] {
    if strict {
        &[]
    } else if allow_axioms.is_empty() {
        ALLOWED_TAUT_LEAN_AXIOMS
    } else {
        allow_axioms
    }
}

/// Validates a single axiom identifier string reported in worker JSON.
#[cfg(any(not(target_arch = "wasm32"), test))]
fn validate_axiom_ident(name: &str) -> Result<String, String> {
    let trimmed = name.trim();
    if trimmed.is_empty()
        || trimmed.contains('\'')
        || trimmed.contains('"')
        || trimmed.chars().any(char::is_whitespace)
    {
        return Err(format!(
            "invalid axiom identifier `{}` in `taut-lean worker` JSON response",
            name
        ));
    }
    Ok(trimmed.to_string())
}

/// Parses a JSON array of axiom strings strictly.
#[cfg(any(not(target_arch = "wasm32"), test))]
fn parse_json_axiom_array(val: &serde_json::Value, field_name: &str) -> Result<Vec<String>, String> {
    let Some(arr) = val.as_array() else {
        return Err(format!(
            "`taut-lean worker` response field `{}` must be a JSON array",
            field_name
        ));
    };
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(s) = item.as_str() else {
            return Err(format!(
                "`taut-lean worker` response field `{}` contains non-string element",
                field_name
            ));
        };
        out.push(validate_axiom_ident(s)?);
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// Parses an optional JSON integer count field (`defs`, `inds`, `axioms`, `certified`).
#[cfg(any(not(target_arch = "wasm32"), test))]
fn parse_opt_usize_field(
    obj: &serde_json::Map<String, serde_json::Value>,
    key: &str,
) -> Result<usize, String> {
    match obj.get(key) {
        None | Some(serde_json::Value::Null) => Ok(0),
        Some(v) => v
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or_else(|| {
                format!(
                    "`taut-lean worker` response field `{}` must be a non-negative integer",
                    key
                )
            }),
    }
}

/// Classification of worker response parsing failures so callers distinguish
/// protocol corruption (drop worker + fail closed) from clean proof rejection (keep worker + fail closed).
#[cfg(any(not(target_arch = "wasm32"), test))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WorkerResponseError {
    /// Worker returned a well-formed JSON response with matching `id`, but proof verification or
    /// axiom validation rejected the obligation. Worker state remains clean and reusable.
    Rejected(String),
    /// Worker returned malformed JSON, missing required fields, or a mismatched `id`.
    /// Stream may be desynchronized; caller MUST drop the worker and fail closed.
    Protocol(String),
}

/// Builds a strictly escaped single-line NDJSON `verify` request for either a file `path`
/// or inline Lean 4 `source`.
#[cfg(any(not(target_arch = "wasm32"), test))]
pub(crate) fn build_verify_request_line(
    req_id: u64,
    path: Option<&str>,
    source: Option<&str>,
    strict: bool,
    allow_axioms: &[&str],
) -> Result<String, String> {
    let mut obj = serde_json::Map::new();
    obj.insert("id".to_string(), serde_json::Value::from(req_id));
    obj.insert("cmd".to_string(), serde_json::Value::from("verify"));
    match (path, source) {
        (Some(p), None) => {
            obj.insert("path".to_string(), serde_json::Value::from(p));
        }
        (None, Some(s)) => {
            obj.insert("source".to_string(), serde_json::Value::from(s));
        }
        _ => {
            return Err("internal error: worker verify request requires exactly one of `path` or `source`".to_string());
        }
    }
    obj.insert("strict".to_string(), serde_json::Value::from(strict));
    obj.insert(
        "allow_axioms".to_string(),
        serde_json::Value::Array(
            allow_axioms
                .iter()
                .map(|s| serde_json::Value::String((*s).to_string()))
                .collect(),
        ),
    );
    let mut line = serde_json::to_string(&serde_json::Value::Object(obj))
        .map_err(|e| format!("failed to serialize `taut-lean worker` JSON request: {}", e))?;
    line.push('\n');
    Ok(line)
}

/// Strictly validates a `ping` handshake response line (`{"id": 0, "ok": true, "pong": true}`).
#[cfg(any(not(target_arch = "wasm32"), test))]
pub(crate) fn parse_ping_response_line(line: &str, expected_id: u64) -> Result<(), String> {
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return Err("empty ping response from `taut-lean worker`".to_string());
    }
    let val: serde_json::Value = serde_json::from_str(trimmed)
        .map_err(|e| format!("non-JSON ping response from `taut-lean worker`: {}", e))?;
    let Some(obj) = val.as_object() else {
        return Err("non-object JSON ping response from `taut-lean worker`".to_string());
    };
    if obj.get("id").and_then(|v| v.as_u64()) != Some(expected_id) {
        return Err(format!(
            "`taut-lean worker` ping id mismatch (expected {}, got {:?})",
            expected_id,
            obj.get("id")
        ));
    }
    if obj.get("ok").and_then(|v| v.as_bool()) != Some(true)
        || obj.get("pong").and_then(|v| v.as_bool()) != Some(true)
    {
        return Err(format!(
            "`taut-lean worker` ping rejected: {}",
            trimmed
        ));
    }
    Ok(())
}

/// Strictly parses and validates a single NDJSON `verify` response line from `taut-lean worker`,
/// enforcing matching `id`, valid fields, strict zero-axiom mode invariants, and `validate_taut_lean_axioms`.
#[cfg(any(not(target_arch = "wasm32"), test))]
pub(crate) fn parse_verify_response_line(
    line: &str,
    expected_id: u64,
    effective_allowed: &[&str],
    strict: bool,
) -> Result<TautLeanVerifyResult, WorkerResponseError> {
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return Err(WorkerResponseError::Protocol(
            "empty response line from `taut-lean worker` (fail-closed)".to_string(),
        ));
    }
    let val: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
        WorkerResponseError::Protocol(format!(
            "malformed JSON from `taut-lean worker` (fail-closed): {} (raw=`{}`)",
            e, trimmed
        ))
    })?;
    let Some(obj) = val.as_object() else {
        return Err(WorkerResponseError::Protocol(format!(
            "non-object JSON response from `taut-lean worker` (fail-closed): `{}`",
            trimmed
        )));
    };

    let got_id = obj.get("id").and_then(|v| v.as_u64());
    if got_id != Some(expected_id) {
        return Err(WorkerResponseError::Protocol(format!(
            "`taut-lean worker` response id mismatch (fail-closed): expected {}, got {:?}",
            expected_id,
            obj.get("id")
        )));
    }

    let Some(ok) = obj.get("ok").and_then(|v| v.as_bool()) else {
        return Err(WorkerResponseError::Protocol(format!(
            "missing boolean `ok` field in `taut-lean worker` response (fail-closed): `{}`",
            trimmed
        )));
    };

    if !ok {
        let err_msg = match obj.get("error") {
            Some(serde_json::Value::String(s)) if !s.trim().is_empty() => s.trim().to_string(),
            None | Some(serde_json::Value::Null) => "verification rejected (no error detail)".to_string(),
            Some(other) => {
                return Err(WorkerResponseError::Protocol(format!(
                    "non-string `error` field in `taut-lean worker` rejection: {}",
                    other
                )));
            }
        };
        return Err(WorkerResponseError::Rejected(format!(
            "`taut-lean worker` rejected proof: {}",
            err_msg
        )));
    }

    // Contradictory `ok: true` with non-empty `error` field MUST fail closed.
    if let Some(err_val) = obj.get("error")
        && !err_val.is_null()
        && err_val.as_str().is_none_or(|s| !s.trim().is_empty())
    {
        return Err(WorkerResponseError::Protocol(format!(
            "contradictory `ok: true` with `error` field in `taut-lean worker` response (fail-closed): `{}`",
            trimmed
        )));
    }

    let Some(mode_str) = obj.get("mode").and_then(|v| v.as_str()) else {
        return Err(WorkerResponseError::Protocol(format!(
            "missing string `mode` field in `taut-lean worker` response (fail-closed): `{}`",
            trimmed
        )));
    };
    let mode = mode_str.trim().to_string();
    if !matches!(
        mode.as_str(),
        "strict" | "strict-zero-axiom" | "compatible"
    ) {
        return Err(WorkerResponseError::Protocol(format!(
            "unrecognized `taut-lean worker` verification mode `{}` (fail-closed)",
            mode
        )));
    }

    let Some(decls) = obj
        .get("decls")
        .and_then(|v| v.as_u64())
        .and_then(|n| usize::try_from(n).ok())
    else {
        return Err(WorkerResponseError::Protocol(format!(
            "missing or invalid integer `decls` in `taut-lean worker` response (fail-closed): `{}`",
            trimmed
        )));
    };
    let Some(thms) = obj
        .get("thms")
        .and_then(|v| v.as_u64())
        .and_then(|n| usize::try_from(n).ok())
    else {
        return Err(WorkerResponseError::Protocol(format!(
            "missing or invalid integer `thms` in `taut-lean worker` response (fail-closed): `{}`",
            trimmed
        )));
    };
    let defs = parse_opt_usize_field(obj, "defs").map_err(WorkerResponseError::Protocol)?;
    let inds = parse_opt_usize_field(obj, "inds").map_err(WorkerResponseError::Protocol)?;
    let axioms = parse_opt_usize_field(obj, "axioms").map_err(WorkerResponseError::Protocol)?;
    let certified =
        parse_opt_usize_field(obj, "certified").map_err(WorkerResponseError::Protocol)?;

    let Some(trans_val) = obj.get("transitive_axioms") else {
        return Err(WorkerResponseError::Protocol(format!(
            "missing `transitive_axioms` in `taut-lean worker` response (fail-closed): `{}`",
            trimmed
        )));
    };
    let transitive_axioms = parse_json_axiom_array(trans_val, "transitive_axioms")
        .map_err(WorkerResponseError::Protocol)?;

    let mut theorem_axioms: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if let Some(ta_val) = obj.get("theorem_axioms")
        && !ta_val.is_null()
    {
        let Some(ta_obj) = ta_val.as_object() else {
            return Err(WorkerResponseError::Protocol(
                "`taut-lean worker` response field `theorem_axioms` must be a JSON object"
                    .to_string(),
            ));
        };
        for (thm_name, axs_val) in ta_obj {
            if thm_name.trim().is_empty() {
                return Err(WorkerResponseError::Protocol(
                    "empty theorem name in `taut-lean worker` `theorem_axioms`".to_string(),
                ));
            }
            let axs = parse_json_axiom_array(axs_val, thm_name)
                .map_err(WorkerResponseError::Protocol)?;
            theorem_axioms.insert(thm_name.clone(), axs);
        }
    }

    let elapsed_ms = match obj.get("elapsed_ms") {
        None | Some(serde_json::Value::Null) => None,
        Some(v) => Some(v.as_u64().ok_or_else(|| {
            WorkerResponseError::Protocol(
                "`taut-lean worker` response field `elapsed_ms` must be a non-negative integer"
                    .to_string(),
            )
        })?),
    };

    if strict && mode != "strict-zero-axiom" {
        return Err(WorkerResponseError::Rejected(format!(
            "`taut-lean worker` strict zero-axiom check expected `mode=strict-zero-axiom`, got `mode={}`",
            mode
        )));
    }
    validate_taut_lean_axioms(&transitive_axioms, effective_allowed, strict)
        .map_err(WorkerResponseError::Rejected)?;
    for (thm, axs) in &theorem_axioms {
        validate_taut_lean_axioms(axs, effective_allowed, strict).map_err(|e| {
            WorkerResponseError::Rejected(format!("theorem `{}` failed axiom audit: {}", thm, e))
        })?;
    }

    Ok(TautLeanVerifyResult {
        mode,
        decls,
        thms,
        defs,
        inds,
        axioms,
        certified,
        transitive_axioms,
        theorem_axioms,
        elapsed_ms,
    })
}

#[cfg(target_arch = "wasm32")]
pub fn run_taut_lean_verify_file_oneshot(
    _bin: &Path,
    _lean_file: &Path,
    _allow_axioms: &[&str],
    _strict: bool,
) -> Result<TautLeanVerifyResult, String> {
    Err("`taut-lean` subprocess execution is unavailable on wasm32".to_string())
}

#[cfg(target_arch = "wasm32")]
pub fn run_taut_lean_verify_source_oneshot(
    _bin: &Path,
    _lean_source: &str,
    _allow_axioms: &[&str],
    _strict: bool,
) -> Result<TautLeanVerifyResult, String> {
    Err("`taut-lean` subprocess execution is unavailable on wasm32".to_string())
}

#[cfg(target_arch = "wasm32")]
pub fn run_taut_lean_verify_file(
    _bin: &Path,
    _lean_file: &Path,
    _allow_axioms: &[&str],
    _strict: bool,
) -> Result<TautLeanVerifyResult, String> {
    Err("`taut-lean` subprocess execution is unavailable on wasm32".to_string())
}

#[cfg(target_arch = "wasm32")]
pub fn run_taut_lean_verify_source(
    _bin: &Path,
    _lean_source: &str,
    _allow_axioms: &[&str],
    _strict: bool,
) -> Result<TautLeanVerifyResult, String> {
    Err("`taut-lean` subprocess execution is unavailable on wasm32".to_string())
}

#[cfg(target_arch = "wasm32")]
pub fn shutdown_taut_lean_worker() {}

#[cfg(not(target_arch = "wasm32"))]
mod native {
    use super::super::taut_lean::{
        TautLeanVerifyResult, parse_taut_lean_verify_output, validate_taut_lean_axioms,
    };
    use super::super::worker::lean_worker_disabled;
    use super::{
        WorkerResponseError, build_verify_request_line, effective_allow_axioms,
        parse_ping_response_line, parse_verify_response_line,
    };
    use std::fs;
    use std::io::{BufRead, BufReader, Write};
    use std::path::{Path, PathBuf};
    use std::process::{Child, ChildStdin, Command, Stdio};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Mutex, OnceLock, mpsc};
    use std::thread::JoinHandle;
    use std::time::{Duration, Instant, UNIX_EPOCH};

    const WORKER_IDLE_TIMEOUT: Duration = Duration::from_secs(120);
    const DEFAULT_VERIFY_TIMEOUT_MS: u64 = 30_000;
    const MAX_HANDSHAKE_TIMEOUT_MS: u64 = 5_000;
    const MAX_NDJSON_LINE_BYTES: usize = 16 * 1024 * 1024;
    const MAX_UNSUPPORTED_BIN_CACHE: usize = 16;

    static WORKER_THREAD_SEQ: AtomicU64 = AtomicU64::new(1);
    static ONESHOT_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

    /// Temporarily ignores `SIGPIPE` around writing to a child worker's `stdin` pipe on Unix.
    ///
    /// `taut-cli` restores `SIGPIPE = SIG_DFL` at startup so `taut check ... | head` exits cleanly
    /// without panicking (`D-20`). Without this guard, writing to a worker child that already exited
    /// (e.g. a legacy binary rejecting `worker`, a fast-exiting mock, or a crashing worker) delivers
    /// `SIGPIPE` (signal 13) and kills `taut` before `write_all` can return `Err(BrokenPipe)`.
    #[cfg(unix)]
    pub(crate) fn with_sigpipe_ignored<T>(f: impl FnOnce() -> T) -> T {
        static SIGPIPE_LOCK: OnceLock<Mutex<()>> = OnceLock::new();
        let _lock = SIGPIPE_LOCK
            .get_or_init(|| Mutex::new(()))
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        unsafe extern "C" {
            fn signal(sig: i32, handler: usize) -> usize;
        }
        const SIGPIPE: i32 = 13;
        const SIG_IGN: usize = 1;
        const SIG_ERR: usize = usize::MAX;
        struct Restore(usize);
        impl Drop for Restore {
            fn drop(&mut self) {
                if self.0 != SIG_ERR {
                    unsafe {
                        let _ = signal(SIGPIPE, self.0);
                    }
                }
            }
        }
        let prev = unsafe { signal(SIGPIPE, SIG_IGN) };
        let _restore = Restore(prev);
        f()
    }

    #[cfg(not(unix))]
    pub(crate) fn with_sigpipe_ignored<T>(f: impl FnOnce() -> T) -> T {
        f()
    }

    type BinStamp = Option<(u64, u128)>;

    #[derive(Clone, Copy)]
    enum VerifyPayload<'a> {
        Path(&'a Path),
        Source(&'a str),
    }

    enum SpawnError {
        /// Binary could not be spawned at all (missing executable, permission denied). Fail closed.
        SpawnFailed(String),
        /// Binary spawned, but failed the `ping` handshake (older `taut-lean` without `worker`
        /// subcommand or legacy mock script). Eligible for clean fallback to `verify-file`.
        Unsupported(String),
    }

    enum RequestError {
        /// Broken pipe, EOF, timeout, or dead child. Drop dead worker and respawn ONCE.
        Transport(String),
        /// Valid JSON rejection or disallowed axiom. Keep healthy worker alive and fail closed.
        Rejected(String),
        /// Malformed JSON, missing required fields, or `id` mismatch. Drop worker and fail closed.
        Protocol(String),
        /// Non-UTF8 path that cannot be serialized as JSON string. Fall back to one-shot `verify-file`.
        FallbackOneshot,
    }

    fn verify_timeout() -> Duration {
        let ms = std::env::var("TAUT_LEAN_WORKER_TIMEOUT_MS")
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .filter(|&n| n >= 500)
            .unwrap_or(DEFAULT_VERIFY_TIMEOUT_MS);
        Duration::from_millis(ms)
    }

    fn handshake_timeout() -> Duration {
        verify_timeout().min(Duration::from_millis(MAX_HANDSHAKE_TIMEOUT_MS))
    }

    fn file_meta_stamp(path: &Path) -> BinStamp {
        let meta = fs::metadata(path).ok()?;
        let mtime = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        Some((meta.len(), mtime))
    }

    fn canonical_bin_key(bin: &Path) -> (PathBuf, BinStamp) {
        let key = fs::canonicalize(bin).unwrap_or_else(|_| bin.to_path_buf());
        let stamp = file_meta_stamp(&key);
        (key, stamp)
    }

    struct TautLeanWorkerProcess {
        bin_path: PathBuf,
        bin_stamp: BinStamp,
        child: Child,
        stdin: Option<ChildStdin>,
        rx: mpsc::Receiver<Result<String, String>>,
        _reader_thread: Option<JoinHandle<()>>,
        next_req_id: u64,
        last_used: Instant,
    }

    impl TautLeanWorkerProcess {
        fn spawn(bin_path: PathBuf, bin_stamp: BinStamp) -> Result<Self, SpawnError> {
            let seq = WORKER_THREAD_SEQ.fetch_add(1, Ordering::Relaxed);
            let mut cmd = Command::new(&bin_path);
            cmd.arg("worker")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null());

            let mut child = cmd.spawn().map_err(|e| {
                SpawnError::SpawnFailed(format!(
                    "failed to launch `taut-lean worker` (`{}`): {}",
                    bin_path.display(),
                    e
                ))
            })?;
            let stdin = child.stdin.take().ok_or_else(|| {
                SpawnError::SpawnFailed("`taut-lean worker` missing stdin pipe".to_string())
            })?;
            let stdout = child.stdout.take().ok_or_else(|| {
                SpawnError::SpawnFailed("`taut-lean worker` missing stdout pipe".to_string())
            })?;

            let (tx, rx) = mpsc::channel::<Result<String, String>>();
            let reader_thread = std::thread::Builder::new()
                .name(format!("taut-lean-ndjson-{}", seq))
                .spawn(move || {
                    let mut br = BufReader::new(stdout);
                    let mut buf = String::new();
                    loop {
                        buf.clear();
                        match br.read_line(&mut buf) {
                            Ok(0) => {
                                let _ = tx.send(Err(
                                    "`taut-lean worker` closed stdout unexpectedly (EOF)"
                                        .to_string(),
                                ));
                                break;
                            }
                            Ok(_) => {
                                if buf.len() > MAX_NDJSON_LINE_BYTES {
                                    let _ = tx.send(Err(format!(
                                        "`taut-lean worker` exceeded max line length ({} bytes)",
                                        buf.len()
                                    )));
                                    break;
                                }
                                if tx.send(Ok(std::mem::take(&mut buf))).is_err() {
                                    break;
                                }
                            }
                            Err(e) => {
                                let _ = tx.send(Err(format!(
                                    "`taut-lean worker` stdout read error: {}",
                                    e
                                )));
                                break;
                            }
                        }
                    }
                })
                .map_err(|e| {
                    SpawnError::SpawnFailed(format!(
                        "failed to spawn `taut-lean worker` reader thread: {}",
                        e
                    ))
                })?;

            let mut worker = Self {
                bin_path,
                bin_stamp,
                child,
                stdin: Some(stdin),
                rx,
                _reader_thread: Some(reader_thread),
                next_req_id: 1,
                last_used: Instant::now(),
            };

            // Mandatory initial ping handshake (`{"id": 0, "cmd": "ping"}`).
            // Older `taut-lean` binaries without `worker` support fail here -> fallback to `verify-file`.
            if let Err(e) = worker.write_line("{\"id\":0,\"cmd\":\"ping\"}\n") {
                return Err(SpawnError::Unsupported(format!(
                    "`taut-lean worker` ping write failed: {}",
                    e
                )));
            }
            let line = worker
                .recv_line(handshake_timeout())
                .map_err(SpawnError::Unsupported)?;
            parse_ping_response_line(&line, 0).map_err(SpawnError::Unsupported)?;
            worker.last_used = Instant::now();
            Ok(worker)
        }

        fn is_alive(&mut self) -> bool {
            matches!(self.child.try_wait(), Ok(None))
        }

        fn matches_bin(&self, bin_path: &Path, bin_stamp: BinStamp) -> bool {
            self.bin_path == bin_path && self.bin_stamp == bin_stamp
        }

        fn write_line(&mut self, line: &str) -> Result<(), String> {
            let stdin = self
                .stdin
                .as_mut()
                .ok_or_else(|| "`taut-lean worker` stdin closed".to_string())?;
            with_sigpipe_ignored(|| stdin.write_all(line.as_bytes()).and_then(|_| stdin.flush()))
                .map_err(|e| format!("failed to write to `taut-lean worker` stdin: {}", e))
        }

        fn recv_line(&self, timeout: Duration) -> Result<String, String> {
            match self.rx.recv_timeout(timeout) {
                Ok(Ok(line)) => Ok(line),
                Ok(Err(e)) => Err(e),
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    Err("`taut-lean worker` timed out waiting for response".to_string())
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    Err("`taut-lean worker` reader channel disconnected".to_string())
                }
            }
        }

        fn verify(
            &mut self,
            payload: VerifyPayload<'_>,
            effective_allowed: &[&str],
            strict: bool,
        ) -> Result<TautLeanVerifyResult, RequestError> {
            if !self.is_alive() {
                return Err(RequestError::Transport(
                    "`taut-lean worker` exited before request".to_string(),
                ));
            }
            let req_id = self.next_req_id;
            self.next_req_id = self.next_req_id.saturating_add(1).max(1);

            let abs_path_owned: Option<String> = match payload {
                VerifyPayload::Path(p) => {
                    let abs = if p.is_absolute() {
                        p.to_path_buf()
                    } else {
                        std::env::current_dir()
                            .map(|cwd| cwd.join(p))
                            .unwrap_or_else(|_| p.to_path_buf())
                    };
                    let Some(s) = abs.to_str() else {
                        return Err(RequestError::FallbackOneshot);
                    };
                    Some(s.to_string())
                }
                VerifyPayload::Source(_) => None,
            };
            let src_opt = match payload {
                VerifyPayload::Path(_) => None,
                VerifyPayload::Source(s) => Some(s),
            };
            let req_line = build_verify_request_line(
                req_id,
                abs_path_owned.as_deref(),
                src_opt,
                strict,
                effective_allowed,
            )
            .map_err(RequestError::Protocol)?;

            self.write_line(&req_line)
                .map_err(RequestError::Transport)?;
            let resp_line = self
                .recv_line(verify_timeout())
                .map_err(RequestError::Transport)?;
            self.last_used = Instant::now();

            parse_verify_response_line(&resp_line, req_id, effective_allowed, strict).map_err(|e| {
                match e {
                    WorkerResponseError::Rejected(msg) => RequestError::Rejected(msg),
                    WorkerResponseError::Protocol(msg) => RequestError::Protocol(msg),
                }
            })
        }

        fn shutdown_cleanly(&mut self) {
            if let Some(mut stdin) = self.stdin.take() {
                let msg = format!("{{\"id\":{},\"cmd\":\"shutdown\"}}\n", self.next_req_id);
                let _ = with_sigpipe_ignored(|| {
                    stdin.write_all(msg.as_bytes()).and_then(|_| stdin.flush())
                });
                drop(stdin);
            }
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

    impl Drop for TautLeanWorkerProcess {
        fn drop(&mut self) {
            self.shutdown_cleanly();
        }
    }

    fn global_taut_lean_worker() -> &'static Mutex<Option<TautLeanWorkerProcess>> {
        static WORKER: OnceLock<Mutex<Option<TautLeanWorkerProcess>>> = OnceLock::new();
        WORKER.get_or_init(|| Mutex::new(None))
    }

    fn unsupported_worker_bins() -> &'static Mutex<Vec<(PathBuf, BinStamp)>> {
        static CACHE: OnceLock<Mutex<Vec<(PathBuf, BinStamp)>>> = OnceLock::new();
        CACHE.get_or_init(|| Mutex::new(Vec::new()))
    }

    fn is_cached_unsupported(bin_path: &Path, bin_stamp: BinStamp) -> bool {
        let guard = unsupported_worker_bins()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        guard
            .iter()
            .any(|(p, st)| p == bin_path && *st == bin_stamp)
    }

    fn mark_cached_unsupported(bin_path: PathBuf, bin_stamp: BinStamp) {
        let mut guard = unsupported_worker_bins()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if !guard
            .iter()
            .any(|(p, st)| p == &bin_path && *st == bin_stamp)
        {
            while guard.len() >= MAX_UNSUPPORTED_BIN_CACHE {
                guard.remove(0);
            }
            guard.push((bin_path, bin_stamp));
        }
    }

    /// Runs a fresh one-shot `<bin> verify-file` subprocess with strict output parsing and
    /// fail-closed axiom validation.
    pub fn run_taut_lean_verify_file_oneshot(
        bin: &Path,
        lean_file: &Path,
        allow_axioms: &[&str],
        strict: bool,
    ) -> Result<TautLeanVerifyResult, String> {
        let effective_allowed = effective_allow_axioms(allow_axioms, strict);

        let mut cmd = Command::new(bin);
        cmd.arg("verify-file");
        if strict {
            cmd.arg("--strict");
        } else {
            for ax in effective_allowed {
                cmd.arg("--allow-axiom").arg(ax);
            }
        }
        cmd.arg("--verbose").arg(lean_file);

        let out = cmd.output().map_err(|e| {
            format!(
                "failed to launch `taut-lean` (`{}`) on `{}`: {}",
                bin.display(),
                lean_file.display(),
                e
            )
        })?;
        let exit_code = out.status.code().unwrap_or(-1);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let parsed = parse_taut_lean_verify_output(&stdout, &stderr, exit_code)?;

        if strict && parsed.mode != "strict-zero-axiom" {
            return Err(format!(
                "`taut-lean` strict zero-axiom check expected `mode=strict-zero-axiom`, got `mode={}`",
                parsed.mode
            ));
        }
        validate_taut_lean_axioms(&parsed.transitive_axioms, effective_allowed, strict)?;
        for (thm, axs) in &parsed.theorem_axioms {
            validate_taut_lean_axioms(axs, effective_allowed, strict)
                .map_err(|e| format!("theorem `{}` failed axiom audit: {}", thm, e))?;
        }
        Ok(parsed)
    }

    /// Writes `lean_source` to a temporary `.lean` file and verifies it via one-shot `verify-file`.
    pub fn run_taut_lean_verify_source_oneshot(
        bin: &Path,
        lean_source: &str,
        allow_axioms: &[&str],
        strict: bool,
    ) -> Result<TautLeanVerifyResult, String> {
        struct TempDirGuard(PathBuf);
        impl Drop for TempDirGuard {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let seq = ONESHOT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_lean_oneshot_{}_{}",
            std::process::id(),
            seq
        ));
        fs::create_dir_all(&tmp_dir)
            .map_err(|e| format!("failed to create temp dir `{}`: {}", tmp_dir.display(), e))?;
        let _guard = TempDirGuard(tmp_dir.clone());
        let tmp_file = tmp_dir.join("Verify.lean");
        fs::write(&tmp_file, lean_source)
            .map_err(|e| format!("failed to write temp Lean file `{}`: {}", tmp_file.display(), e))?;
        run_taut_lean_verify_file_oneshot(bin, &tmp_file, allow_axioms, strict)
    }

    fn run_oneshot_payload(
        bin: &Path,
        payload: VerifyPayload<'_>,
        allow_axioms: &[&str],
        strict: bool,
    ) -> Result<TautLeanVerifyResult, String> {
        match payload {
            VerifyPayload::Path(p) => run_taut_lean_verify_file_oneshot(bin, p, allow_axioms, strict),
            VerifyPayload::Source(s) => {
                run_taut_lean_verify_source_oneshot(bin, s, allow_axioms, strict)
            }
        }
    }

    /// Executes `payload` through the persistent `taut-lean worker` when enabled, or one-shot
    /// `verify-file` when `worker_disabled == true` or the binary does not support `worker`.
    fn verify_payload_with_worker_opt(
        bin: &Path,
        payload: VerifyPayload<'_>,
        allow_axioms: &[&str],
        strict: bool,
        worker_disabled: bool,
    ) -> Result<TautLeanVerifyResult, String> {
        if worker_disabled {
            return run_oneshot_payload(bin, payload, allow_axioms, strict);
        }

        let effective_allowed = effective_allow_axioms(allow_axioms, strict);
        let (bin_key, bin_stamp) = canonical_bin_key(bin);

        if is_cached_unsupported(&bin_key, bin_stamp) {
            return run_oneshot_payload(bin, payload, allow_axioms, strict);
        }

        let mut slot = global_taut_lean_worker()
            .lock()
            .unwrap_or_else(|e| e.into_inner());

        // Drop stale, idle, dead, or mismatched-binary worker handle before checkout.
        let need_drop = match slot.as_mut() {
            Some(w) => {
                !w.matches_bin(&bin_key, bin_stamp)
                    || w.last_used.elapsed() > WORKER_IDLE_TIMEOUT
                    || !w.is_alive()
            }
            None => false,
        };
        if need_drop {
            *slot = None;
        }

        if slot.is_none() {
            match TautLeanWorkerProcess::spawn(bin_key.clone(), bin_stamp) {
                Ok(w) => *slot = Some(w),
                Err(SpawnError::Unsupported(_)) => {
                    drop(slot);
                    mark_cached_unsupported(bin_key, bin_stamp);
                    return run_oneshot_payload(bin, payload, allow_axioms, strict);
                }
                Err(SpawnError::SpawnFailed(msg)) => return Err(msg),
            }
        }

        let first_attempt = slot
            .as_mut()
            .expect("worker present after spawn")
            .verify(payload, effective_allowed, strict);

        match first_attempt {
            Ok(res) => Ok(res),
            Err(RequestError::Rejected(msg)) => Err(msg),
            Err(RequestError::Protocol(msg)) => {
                // Stream may be desynchronized; drop worker and fail closed immediately.
                *slot = None;
                Err(msg)
            }
            Err(RequestError::FallbackOneshot) => {
                drop(slot);
                run_oneshot_payload(bin, payload, allow_axioms, strict)
            }
            Err(RequestError::Transport(first_err)) => {
                // Broken pipe / unexpected EOF / worker crash: drop dead handle, respawn ONCE,
                // retry ONCE; fail closed if retry also crashes or rejects.
                *slot = None;
                let mut respawned = match TautLeanWorkerProcess::spawn(bin_key, bin_stamp) {
                    Ok(w) => w,
                    Err(SpawnError::SpawnFailed(e)) | Err(SpawnError::Unsupported(e)) => {
                        return Err(format!(
                            "{} (worker respawn failed: {})",
                            first_err, e
                        ));
                    }
                };
                match respawned.verify(payload, effective_allowed, strict) {
                    Ok(res) => {
                        *slot = Some(respawned);
                        Ok(res)
                    }
                    Err(RequestError::Rejected(msg)) => {
                        *slot = Some(respawned);
                        Err(msg)
                    }
                    Err(RequestError::Protocol(msg)) | Err(RequestError::Transport(msg)) => {
                        drop(respawned);
                        Err(format!(
                            "`taut-lean worker` failed after respawn retry (fail-closed): {}",
                            msg
                        ))
                    }
                    Err(RequestError::FallbackOneshot) => {
                        *slot = Some(respawned);
                        drop(slot);
                        run_oneshot_payload(bin, payload, allow_axioms, strict)
                    }
                }
            }
        }
    }

    /// Primary entrypoint to verify an on-disk `.lean` file with `taut-lean`:
    /// uses the persistent `taut-lean worker` daemon by default, or one-shot `verify-file` when
    /// `lean_worker_disabled()` (`--no-lean-worker` / `TAUT_LEAN_NO_WORKER=1`) is set or the
    /// binary lacks `worker` support.
    pub fn run_taut_lean_verify_file(
        bin: &Path,
        lean_file: &Path,
        allow_axioms: &[&str],
        strict: bool,
    ) -> Result<TautLeanVerifyResult, String> {
        verify_payload_with_worker_opt(
            bin,
            VerifyPayload::Path(lean_file),
            allow_axioms,
            strict,
            lean_worker_disabled(),
        )
    }

    /// Primary entrypoint to verify an in-memory Lean 4 source string with `taut-lean`:
    /// streams `"source"` directly over the persistent `taut-lean worker` pipe (zero temp files!),
    /// or falls back to a temporary file + one-shot `verify-file` when disabled/unsupported.
    pub fn run_taut_lean_verify_source(
        bin: &Path,
        lean_source: &str,
        allow_axioms: &[&str],
        strict: bool,
    ) -> Result<TautLeanVerifyResult, String> {
        verify_payload_with_worker_opt(
            bin,
            VerifyPayload::Source(lean_source),
            allow_axioms,
            strict,
            lean_worker_disabled(),
        )
    }

    /// Explicitly shuts down and reaps any active persistent `taut-lean worker` child process.
    pub fn shutdown_taut_lean_worker() {
        if let Ok(mut slot) = global_taut_lean_worker().lock() {
            *slot = None;
        }
    }

    #[cfg(test)]
    pub(super) fn verify_file_direct_worker_for_test(
        bin: &Path,
        lean_file: &Path,
        allow_axioms: &[&str],
        strict: bool,
    ) -> Result<TautLeanVerifyResult, String> {
        verify_payload_with_worker_opt(bin, VerifyPayload::Path(lean_file), allow_axioms, strict, false)
    }

    #[cfg(test)]
    pub(super) fn verify_source_direct_worker_for_test(
        bin: &Path,
        lean_source: &str,
        allow_axioms: &[&str],
        strict: bool,
    ) -> Result<TautLeanVerifyResult, String> {
        verify_payload_with_worker_opt(
            bin,
            VerifyPayload::Source(lean_source),
            allow_axioms,
            strict,
            false,
        )
    }

    #[cfg(test)]
    pub(super) fn verify_file_with_disabled_flag_for_test(
        bin: &Path,
        lean_file: &Path,
        allow_axioms: &[&str],
        strict: bool,
        worker_disabled: bool,
    ) -> Result<TautLeanVerifyResult, String> {
        verify_payload_with_worker_opt(
            bin,
            VerifyPayload::Path(lean_file),
            allow_axioms,
            strict,
            worker_disabled,
        )
    }

    #[cfg(test)]
    pub(super) fn clear_unsupported_cache_for_test() {
        if let Ok(mut cache) = unsupported_worker_bins().lock() {
            cache.clear();
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) use native::with_sigpipe_ignored;
#[cfg(not(target_arch = "wasm32"))]
pub use native::{
    run_taut_lean_verify_file, run_taut_lean_verify_file_oneshot, run_taut_lean_verify_source,
    run_taut_lean_verify_source_oneshot, shutdown_taut_lean_worker,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_json_request_escaping_and_response_validation() {
        // Strict single-line JSON escaping for paths/sources with quotes, backslashes, newlines, UTF-8.
        let req_src = build_verify_request_line(
            7,
            None,
            Some("theorem t : \"a\\b\" = \"a\\b\" := rfl\n-- ≤ ≥ →\n"),
            false,
            ALLOWED_TAUT_LEAN_AXIOMS,
        )
        .expect("serialize verify source request");
        assert!(req_src.ends_with('\n'));
        assert_eq!(req_src.trim_end().matches('\n').count(), 0, "must be single-line NDJSON");
        let parsed_req: serde_json::Value = serde_json::from_str(req_src.trim()).expect("valid JSON");
        assert_eq!(parsed_req["id"], 7);
        assert_eq!(parsed_req["cmd"], "verify");
        assert_eq!(parsed_req["strict"], false);
        assert!(parsed_req["source"].as_str().unwrap().contains("≤ ≥ →"));

        // Valid ping handshake
        assert!(parse_ping_response_line(r#"{"id": 0, "ok": true, "pong": true}"#, 0).is_ok());
        assert!(parse_ping_response_line(r#"{"id": 1, "ok": true, "pong": true}"#, 0).is_err());
        assert!(parse_ping_response_line(r#"{"id": 0, "ok": false}"#, 0).is_err());
        assert!(parse_ping_response_line("VERIFIED [lean4-native, mode=strict] ...", 0).is_err());

        // Valid verify response (compatible mode with certified omega)
        let ok_line = r#"{"id": 3, "ok": true, "mode": "compatible", "decls": 23, "thms": 4, "defs": 15, "inds": 4, "axioms": 0, "certified": 3, "transitive_axioms": ["Taut.CertifiedOmega"], "elapsed_ms": 2}"#;
        let res = parse_verify_response_line(ok_line, 3, ALLOWED_TAUT_LEAN_AXIOMS, false)
            .expect("valid verify response");
        assert_eq!(res.mode, "compatible");
        assert_eq!(res.decls, 23);
        assert_eq!(res.thms, 4);
        assert_eq!(res.defs, 15);
        assert_eq!(res.inds, 4);
        assert_eq!(res.certified, 3);
        assert_eq!(res.transitive_axioms, vec!["Taut.CertifiedOmega"]);
        assert_eq!(res.elapsed_ms, Some(2));

        // id mismatch -> Protocol error (fail-closed)
        assert!(matches!(
            parse_verify_response_line(ok_line, 4, ALLOWED_TAUT_LEAN_AXIOMS, false),
            Err(WorkerResponseError::Protocol(m)) if m.contains("id mismatch")
        ));

        // ok: false -> Rejected error (fail-closed)
        let fail_line = r#"{"id": 3, "ok": false, "error": "[FrontTacticError] omega failed", "elapsed_ms": 0}"#;
        assert!(matches!(
            parse_verify_response_line(fail_line, 3, ALLOWED_TAUT_LEAN_AXIOMS, false),
            Err(WorkerResponseError::Rejected(m)) if m.contains("FrontTacticError")
        ));

        // Disallowed transitive axiom -> Rejected error (fail-closed)
        let evil_ax = r#"{"id": 3, "ok": true, "mode": "compatible", "decls": 2, "thms": 1, "transitive_axioms": ["Evil.ForgedAxiom"]}"#;
        assert!(matches!(
            parse_verify_response_line(evil_ax, 3, ALLOWED_TAUT_LEAN_AXIOMS, false),
            Err(WorkerResponseError::Rejected(m)) if m.contains("Evil.ForgedAxiom")
        ));

        // Strict zero-axiom mode MUST reject `mode=compatible` and any axiom
        assert!(matches!(
            parse_verify_response_line(ok_line, 3, &[], true),
            Err(WorkerResponseError::Rejected(_))
        ));
        let zero_ok = r#"{"id": 5, "ok": true, "mode": "strict-zero-axiom", "decls": 1, "thms": 1, "transitive_axioms": [], "elapsed_ms": 0}"#;
        assert!(parse_verify_response_line(zero_ok, 5, &[], true).is_ok());

        // Malformed / truncated / missing required fields -> Protocol error (fail-closed)
        assert!(matches!(
            parse_verify_response_line("{truncated", 3, ALLOWED_TAUT_LEAN_AXIOMS, false),
            Err(WorkerResponseError::Protocol(_))
        ));
        assert!(matches!(
            parse_verify_response_line(
                r#"{"id": 3, "ok": true, "mode": "strict", "decls": 1}"#,
                3,
                ALLOWED_TAUT_LEAN_AXIOMS,
                false
            ),
            Err(WorkerResponseError::Protocol(_))
        ));
        // Contradictory ok: true + error -> Protocol error (fail-closed)
        assert!(matches!(
            parse_verify_response_line(
                r#"{"id": 3, "ok": true, "error": "boom", "mode": "strict", "decls": 1, "thms": 1, "transitive_axioms": []}"#,
                3,
                ALLOWED_TAUT_LEAN_AXIOMS,
                false
            ),
            Err(WorkerResponseError::Protocol(_))
        ));
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn worker_test_lock() -> std::sync::MutexGuard<'static, ()> {
        static LOCK: std::sync::OnceLock<std::sync::Mutex<()>> = std::sync::OnceLock::new();
        LOCK.get_or_init(|| std::sync::Mutex::new(()))
            .lock()
            .unwrap_or_else(|e| e.into_inner())
    }

    #[cfg(unix)]
    mod unix_mock_tests {
        use super::*;
        use std::fs;
        use std::os::unix::fs::PermissionsExt;
        use std::path::{Path, PathBuf};
        use std::sync::atomic::{AtomicU64, Ordering};

        static TEST_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

        fn make_tmp(tag: &str) -> PathBuf {
            let seq = TEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "taut_lean_worker_test_{}_{}_{}",
                tag,
                std::process::id(),
                seq
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).expect("create temp dir");
            dir
        }

        fn write_sh(dir: &Path, name: &str, script: &str) -> PathBuf {
            let p = dir.join(name);
            fs::write(&p, format!("#!/bin/sh\n{}\n", script)).expect("write mock sh");
            let mut perms = fs::metadata(&p).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&p, perms).unwrap();
            p
        }

        #[test]
        fn mock_worker_reuses_single_process_and_respects_disable_toggle() {
            let _lock = worker_test_lock();
            shutdown_taut_lean_worker();
            native::clear_unsupported_cache_for_test();

            let tmp = make_tmp("reuse");
            let spawn_log = tmp.join("spawns.log");
            let oneshot_log = tmp.join("oneshot.log");
            let lean_file = tmp.join("Spec.lean");
            fs::write(&lean_file, "theorem t : 1 = 1 := rfl\n").unwrap();

            let mock_bin = write_sh(
                &tmp,
                "mock_taut_lean_worker",
                &format!(
                    r#"if [ "$1" = "worker" ]; then
  echo "spawn" >> "{spawn_log}"
  while IFS= read -r line; do
    id=$(printf '%s\n' "$line" | sed -n 's/.*"id":\([0-9][0-9]*\).*/\1/p')
    case "$line" in
      *'"cmd":"ping"'*)
        printf '{{"id":%s,"ok":true,"pong":true}}\n' "$id"
        ;;
      *'"cmd":"shutdown"'*)
        printf '{{"id":%s,"ok":true,"shutdown":true}}\n' "$id"
        exit 0
        ;;
      *)
        printf '{{"id":%s,"ok":true,"mode":"compatible","decls":4,"thms":1,"defs":2,"inds":1,"axioms":0,"certified":1,"transitive_axioms":["Taut.CertifiedOmega"],"elapsed_ms":1}}\n' "$id"
        ;;
    esac
  done
  exit 0
fi
echo "oneshot" >> "{oneshot_log}"
echo "VERIFIED [lean4-native, mode=compatible] decls=4 thms=1 defs=2 inds=1 axioms=0 certified=1 transitive_axioms=['Taut.CertifiedOmega']"
exit 0"#,
                    spawn_log = spawn_log.display(),
                    oneshot_log = oneshot_log.display()
                ),
            );

            // 5 consecutive verifications MUST reuse a single spawned worker process!
            for _ in 0..5 {
                let res = native::verify_file_direct_worker_for_test(&mock_bin, &lean_file, &[], false)
                    .expect("mock worker verify");
                assert_eq!(res.thms, 1);
                assert_eq!(res.transitive_axioms, vec!["Taut.CertifiedOmega"]);
            }
            let spawns = fs::read_to_string(&spawn_log).expect("spawn log");
            assert_eq!(
                spawns.lines().count(),
                1,
                "5 requests must share exactly 1 persistent worker spawn, got:\n{}",
                spawns
            );
            assert!(!oneshot_log.exists(), "worker path must not invoke one-shot");

            // Explicit `--no-lean-worker` bypass MUST run one-shot `verify-file`!
            let res_oneshot = native::verify_file_with_disabled_flag_for_test(
                &mock_bin, &lean_file, &[], false, true,
            )
            .expect("oneshot bypass");
            assert_eq!(res_oneshot.thms, 1);
            let oneshots = fs::read_to_string(&oneshot_log).expect("oneshot log");
            assert_eq!(oneshots.lines().count(), 1);

            shutdown_taut_lean_worker();
            let _ = fs::remove_dir_all(&tmp);
        }

        #[test]
        fn mock_worker_fail_closed_on_id_mismatch_ok_false_and_bad_axioms() {
            let _lock = worker_test_lock();
            shutdown_taut_lean_worker();
            native::clear_unsupported_cache_for_test();

            let tmp = make_tmp("rejects");
            let lean_file = tmp.join("Spec.lean");
            fs::write(&lean_file, "theorem t : 1 = 1 := rfl\n").unwrap();

            // 1. `id` mismatch MUST fail closed immediately
            let bad_id_bin = write_sh(
                &tmp,
                "mock_bad_id",
                r#"if [ "$1" = "worker" ]; then
  while IFS= read -r line; do
    case "$line" in
      *'"cmd":"ping"'*) printf '{"id":0,"ok":true,"pong":true}\n' ;;
      *'"cmd":"shutdown"'*) exit 0 ;;
      *) printf '{"id":999,"ok":true,"mode":"strict","decls":1,"thms":1,"transitive_axioms":[]}\n' ;;
    esac
  done
fi"#,
            );
            let err_id = native::verify_file_direct_worker_for_test(&bad_id_bin, &lean_file, &[], false)
                .expect_err("id mismatch must fail closed");
            assert!(err_id.contains("id mismatch"), "unexpected error: {}", err_id);

            // 2. `ok: false` MUST fail closed and keep worker healthy for subsequent requests
            let ok_false_bin = write_sh(
                &tmp,
                "mock_ok_false",
                r#"if [ "$1" = "worker" ]; then
  while IFS= read -r line; do
    id=$(printf '%s\n' "$line" | sed -n 's/.*"id":\([0-9][0-9]*\).*/\1/p')
    case "$line" in
      *'"cmd":"ping"'*) printf '{"id":0,"ok":true,"pong":true}\n' ;;
      *'"cmd":"shutdown"'*) exit 0 ;;
      *bad_goal*) printf '{"id":%s,"ok":false,"error":"[FrontTacticError] goal is falsifiable"}\n' "$id" ;;
      *) printf '{"id":%s,"ok":true,"mode":"strict-zero-axiom","decls":1,"thms":1,"transitive_axioms":[]}\n' "$id" ;;
    esac
  done
fi"#,
            );
            let err_rej = native::verify_source_direct_worker_for_test(
                &ok_false_bin,
                "theorem bad_goal : 1 = 2 := by omega\n",
                &[],
                false,
            )
            .expect_err("ok:false must fail closed");
            assert!(err_rej.contains("FrontTacticError"), "unexpected err: {}", err_rej);
            let ok_after = native::verify_source_direct_worker_for_test(
                &ok_false_bin,
                "theorem good_goal : 1 = 1 := rfl\n",
                &[],
                true,
            )
            .expect("worker must remain usable after clean ok:false rejection");
            assert_eq!(ok_after.thms, 1);

            // 3. Disallowed `transitive_axioms` MUST fail closed
            let evil_ax_bin = write_sh(
                &tmp,
                "mock_evil_ax",
                r#"if [ "$1" = "worker" ]; then
  while IFS= read -r line; do
    id=$(printf '%s\n' "$line" | sed -n 's/.*"id":\([0-9][0-9]*\).*/\1/p')
    case "$line" in
      *'"cmd":"ping"'*) printf '{"id":0,"ok":true,"pong":true}\n' ;;
      *'"cmd":"shutdown"'*) exit 0 ;;
      *) printf '{"id":%s,"ok":true,"mode":"compatible","decls":1,"thms":1,"transitive_axioms":["Sneaky.CustomAxiom"]}\n' "$id" ;;
    esac
  done
fi"#,
            );
            let err_ax = native::verify_file_direct_worker_for_test(&evil_ax_bin, &lean_file, &[], false)
                .expect_err("disallowed axiom must fail closed");
            assert!(
                err_ax.contains("Sneaky.CustomAxiom"),
                "unexpected axiom error: {}",
                err_ax
            );

            shutdown_taut_lean_worker();
            let _ = fs::remove_dir_all(&tmp);
        }

        #[test]
        fn mock_worker_crash_recovery_respawns_once_and_double_crash_fails_closed() {
            let _lock = worker_test_lock();
            shutdown_taut_lean_worker();
            native::clear_unsupported_cache_for_test();

            let tmp = make_tmp("crash");
            let marker = tmp.join("crashed_once");
            let spawns = tmp.join("spawns.log");
            let lean_file = tmp.join("Spec.lean");
            fs::write(&lean_file, "theorem t : 1 = 1 := rfl\n").unwrap();

            // Crashes on the FIRST verify request after ping; succeeds on respawned worker!
            let crash_once_bin = write_sh(
                &tmp,
                "mock_crash_once",
                &format!(
                    r#"if [ "$1" = "worker" ]; then
  echo "spawn" >> "{spawns}"
  while IFS= read -r line; do
    id=$(printf '%s\n' "$line" | sed -n 's/.*"id":\([0-9][0-9]*\).*/\1/p')
    case "$line" in
      *'"cmd":"ping"'*) printf '{{"id":0,"ok":true,"pong":true}}\n' ;;
      *'"cmd":"shutdown"'*) exit 0 ;;
      *)
        if [ ! -f "{marker}" ]; then
          touch "{marker}"
          exit 137
        fi
        printf '{{"id":%s,"ok":true,"mode":"strict-zero-axiom","decls":1,"thms":1,"transitive_axioms":[]}}\n' "$id"
        ;;
    esac
  done
fi"#,
                    spawns = spawns.display(),
                    marker = marker.display()
                ),
            );
            let recovered =
                native::verify_file_direct_worker_for_test(&crash_once_bin, &lean_file, &[], true)
                    .expect("single mid-request crash must respawn once and succeed");
            assert_eq!(recovered.thms, 1);
            assert_eq!(
                fs::read_to_string(&spawns).unwrap().lines().count(),
                2,
                "must have spawned original + 1 respawn"
            );

            // Always crashes after ping -> retry ALSO crashes -> MUST fail closed!
            let always_crash_bin = write_sh(
                &tmp,
                "mock_always_crash",
                r#"if [ "$1" = "worker" ]; then
  while IFS= read -r line; do
    case "$line" in
      *'"cmd":"ping"'*) printf '{"id":0,"ok":true,"pong":true}\n' ;;
      *) exit 137 ;;
    esac
  done
fi"#,
            );
            let err_crash = native::verify_file_direct_worker_for_test(
                &always_crash_bin,
                &lean_file,
                &[],
                false,
            )
            .expect_err("repeated worker crash must fail closed");
            assert!(
                err_crash.contains("respawn retry") || err_crash.contains("EOF"),
                "unexpected double-crash error: {}",
                err_crash
            );

            // Legacy binary without `worker` subcommand that closes stdin and exits immediately
            // without reading stdin -> must handle `BrokenPipe` cleanly and fall back to `verify-file`!
            let legacy_bin = write_sh(
                &tmp,
                "mock_legacy_no_worker",
                r#"if [ "$1" = "worker" ]; then
  exec <&-
  echo "unknown subcommand: worker" >&2
  exit 2
fi
echo "VERIFIED [lean4-native, mode=strict-zero-axiom] decls=2 thms=1 defs=1 inds=0 axioms=0 certified=0 transitive_axioms=[]"
exit 0"#,
            );
            let fallback_ok =
                native::verify_file_direct_worker_for_test(&legacy_bin, &lean_file, &[], true)
                    .expect("legacy binary without worker must fall back cleanly to verify-file");
            assert_eq!(fallback_ok.thms, 1);

            shutdown_taut_lean_worker();
            let _ = fs::remove_dir_all(&tmp);
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn live_taut_lean_worker_cross_request_isolation_and_warm_batch_latency() {
        let Some(bin) = super::super::taut_lean::find_taut_lean_bin() else {
            eprintln!("skipping live taut-lean worker test: `taut-lean` not found");
            return;
        };
        let _lock = worker_test_lock();
        shutdown_taut_lean_worker();
        native::clear_unsupported_cache_for_test();

        // 1. Cross-request isolation:
        // Req 1a fails with `axiom evil : False`
        let err_evil = native::verify_source_direct_worker_for_test(
            &bin,
            "axiom evil : False\ntheorem cheat : False := evil\n",
            &[],
            false,
        )
        .expect_err("axiom evil must be rejected");
        assert!(
            err_evil.contains("evil") || err_evil.contains("Axiom"),
            "unexpected evil axiom error: {}",
            err_evil
        );

        // Req 1b defines `theorem leaked_thm : 1 = 1 := rfl`
        let ok_leak = native::verify_source_direct_worker_for_test(
            &bin,
            "theorem leaked_thm : 1 = 1 := rfl\n",
            &[],
            true,
        )
        .expect("leaked_thm defines cleanly in its own CoW snapshot");
        assert_eq!(ok_leak.thms, 1);

        // Req 2a MUST NOT see `leaked_thm` from Req 1b (isolated O(1) CoW snapshot!)
        let err_iso = native::verify_source_direct_worker_for_test(
            &bin,
            "theorem try_use_leaked : 1 = 1 := leaked_thm\n",
            &[],
            true,
        )
        .expect_err("subsequent request must NOT see leaked_thm from previous request");
        assert!(
            err_iso.contains("leaked_thm") || err_iso.contains("unknown"),
            "unexpected isolation error: {}",
            err_iso
        );

        // Req 2b verifies cleanly without seeing `evil` or `leaked_thm`
        let ok_clean = native::verify_source_direct_worker_for_test(
            &bin,
            "theorem clean_after_evil (x : Int) (h : x >= 0) : x + 1 > x := by omega\n",
            &[],
            false,
        )
        .expect("clean request after evil/leaked must verify cleanly");
        assert_eq!(ok_clean.thms, 1);

        // 2. Warm-batch latency: 8 consecutive verifications via persistent worker vs one-shot `verify-file`
        // (and official `lean` when installed).
        let samples: Vec<String> = (0..8)
            .map(|i| {
                format!(
                    "theorem batch_thm_{i} (a b : Int) (h : 0 ≤ a ∧ a ≤ {lo} ∧ 0 ≤ b ∧ b ≤ 500) : a + b ≥ a ∧ a + b ≤ {hi} := by\n  omega\n",
                    i = i,
                    lo = 100 + i,
                    hi = 600 + i,
                )
            })
            .collect();

        // Warmup 1 request on worker
        let _ = native::verify_source_direct_worker_for_test(&bin, &samples[0], &[], false)
            .expect("warmup");

        let mut worker_ms: Vec<f64> = Vec::with_capacity(samples.len());
        for s in &samples {
            let t0 = std::time::Instant::now();
            let res = native::verify_source_direct_worker_for_test(&bin, s, &[], false)
                .expect("warm worker verify");
            assert_eq!(res.thms, 1);
            worker_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        }

        let mut oneshot_ms: Vec<f64> = Vec::with_capacity(samples.len());
        for s in &samples {
            let t0 = std::time::Instant::now();
            let res = run_taut_lean_verify_source_oneshot(&bin, s, &[], false)
                .expect("oneshot verify-file");
            assert_eq!(res.thms, 1);
            oneshot_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        }

        let avg = |xs: &[f64]| xs.iter().sum::<f64>() / (xs.len().max(1) as f64);
        let w_avg = avg(&worker_ms);
        let o_avg = avg(&oneshot_ms);
        let w_total: f64 = worker_ms.iter().sum();
        let o_total: f64 = oneshot_ms.iter().sum();

        if super::super::worker::resolve_lean_binary_and_version(None).is_some() {
            let mut lean_oneshot_ms: Vec<f64> = Vec::with_capacity(3);
            for s in samples.iter().take(3) {
                let res = super::super::worker::check_lean4_source_oneshot(s, None, None, None)
                    .expect("official lean oneshot");
                assert!(res.ok, "official lean failed: {}", res.stderr);
                lean_oneshot_ms.push(res.elapsed_ms);
            }
            let l_avg = avg(&lean_oneshot_ms);
            eprintln!(
                "[M5.2 LIVE BENCH] 8-batch: taut-lean worker avg={:.2}ms (total={:.2}ms) vs cold verify-file avg={:.2}ms (total={:.2}ms, {:.1}x faster) vs official lean oneshot avg={:.2}ms ({:.0}x faster)",
                w_avg,
                w_total,
                o_avg,
                o_total,
                o_avg / w_avg.max(0.01),
                l_avg,
                l_avg / w_avg.max(0.01),
            );
        } else {
            eprintln!(
                "[M5.2 LIVE BENCH] 8-batch: taut-lean worker avg={:.2}ms (total={:.2}ms) vs cold verify-file avg={:.2}ms (total={:.2}ms, {:.1}x faster)",
                w_avg,
                w_total,
                o_avg,
                o_total,
                o_avg / w_avg.max(0.01),
            );
        }

        shutdown_taut_lean_worker();
    }
}
