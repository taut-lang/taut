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
use std::collections::BTreeMap;
#[cfg(target_arch = "wasm32")]
use std::path::Path;

/// Outcome of a single certified `solve_smt2` request against persistent `taut-lean worker` (`M5.3c`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TautLeanSmtOutcome {
    /// Certified UNSAT (`ok == true && status == "unsat" && certified == true` with non-empty `cert_kind`).
    Unsat {
        cert_kind: String,
        elapsed_ms: Option<u64>,
    },
    /// Model-verified SAT (`ok == true && status == "sat"`, independently checked by `Smt2Model.verify_script`).
    Sat {
        model: BTreeMap<String, String>,
        elapsed_ms: Option<u64>,
    },
    /// Solver cleanly returned `unknown` (or fail-closed when `unsat` lacks `certified: true`).
    Unknown(String),
    /// Worker/binary unavailable, `solve_smt2` unsupported by an older binary, IO/timeout/protocol failure.
    Unavailable(String),
}

/// Classification of `solve_smt2` response failures so callers distinguish older binaries lacking
/// `solve_smt2` (cache `smt2_unsupported = true`) from stream desynchronization (drop worker).
#[cfg(any(not(target_arch = "wasm32"), test))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Smt2ResponseError {
    /// Older `taut-lean` binary without `solve_smt2` command support (e.g. `ok: false` "missing `source`").
    /// Worker process remains alive for Lean verification, and `smt2_unsupported` is cached per binary.
    UnsupportedCmd(String),
    /// Malformed JSON, `id` mismatch, missing `ok`/`status`, or contradictory fields.
    /// Stream may be desynchronized; caller MUST drop the worker and return `Unavailable`.
    Protocol(String),
}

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

/// Builds a strictly escaped single-line NDJSON `solve_smt2` request (`M5.3c`).
#[cfg(any(not(target_arch = "wasm32"), test))]
pub(crate) fn build_smt2_request_line(
    req_id: u64,
    smt2: &str,
    fuel: u32,
) -> Result<String, String> {
    let mut obj = serde_json::Map::new();
    obj.insert("id".to_string(), serde_json::Value::from(req_id));
    obj.insert("cmd".to_string(), serde_json::Value::from("solve_smt2"));
    obj.insert("smt2".to_string(), serde_json::Value::from(smt2));
    obj.insert("fuel".to_string(), serde_json::Value::from(fuel));
    let mut line = serde_json::to_string(&serde_json::Value::Object(obj))
        .map_err(|e| format!("failed to serialize `taut-lean worker` solve_smt2 JSON request: {}", e))?;
    line.push('\n');
    Ok(line)
}

/// Strictly parses and validates a single NDJSON `solve_smt2` response line from `taut-lean worker` (`M5.3c`).
///
/// Fail-Closed invariants:
/// - Exact matching `id` and strict boolean `ok`.
/// - `status == "unsat"` MUST carry `certified == true` AND non-empty `cert_kind`; otherwise
///   returns `TautLeanSmtOutcome::Unknown` (NEVER trusts uncertified `unsat`).
/// - `status == "sat"` MUST carry a JSON object `model` of string->string bindings; otherwise
///   returns `TautLeanSmtOutcome::Unknown`.
/// - `ok == false` with non-SMT-parse error (e.g. older pre-M5.3b binary returning `"missing \`source\`"`
///   or `"request must specify \`path\` or \`source\`"`) returns `Err(Smt2ResponseError::UnsupportedCmd)`.
#[cfg(any(not(target_arch = "wasm32"), test))]
pub(crate) fn parse_smt2_response_line(
    line: &str,
    expected_id: u64,
) -> Result<TautLeanSmtOutcome, Smt2ResponseError> {
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return Err(Smt2ResponseError::Protocol(
            "empty `solve_smt2` response line from `taut-lean worker`".to_string(),
        ));
    }
    let val: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
        Smt2ResponseError::Protocol(format!(
            "malformed JSON in `solve_smt2` response from `taut-lean worker`: {} (raw=`{}`)",
            e, trimmed
        ))
    })?;
    let Some(obj) = val.as_object() else {
        return Err(Smt2ResponseError::Protocol(format!(
            "non-object JSON `solve_smt2` response from `taut-lean worker`: `{}`",
            trimmed
        )));
    };

    let got_id = obj.get("id").and_then(|v| v.as_u64());
    if got_id != Some(expected_id) {
        return Err(Smt2ResponseError::Protocol(format!(
            "`taut-lean worker` solve_smt2 response id mismatch: expected {}, got {:?}",
            expected_id,
            obj.get("id")
        )));
    }

    let Some(ok) = obj.get("ok").and_then(|v| v.as_bool()) else {
        return Err(Smt2ResponseError::Protocol(format!(
            "missing boolean `ok` field in `solve_smt2` response: `{}`",
            trimmed
        )));
    };

    if !ok {
        let err_msg = match obj.get("error") {
            Some(serde_json::Value::String(s)) if !s.trim().is_empty() => s.trim().to_string(),
            None | Some(serde_json::Value::Null) => "solve_smt2 rejected (no error detail)".to_string(),
            Some(other) => {
                return Err(Smt2ResponseError::Protocol(format!(
                    "non-string `error` field in `solve_smt2` rejection: {}",
                    other
                )));
            }
        };
        if err_msg.starts_with("SMT-LIB2 parse error:") {
            return Ok(TautLeanSmtOutcome::Unknown(err_msg));
        }
        return Err(Smt2ResponseError::UnsupportedCmd(err_msg));
    }

    // Contradictory `ok: true` with non-empty `error` field MUST fail closed.
    if let Some(err_val) = obj.get("error")
        && !err_val.is_null()
        && err_val.as_str().is_none_or(|s| !s.trim().is_empty())
    {
        return Err(Smt2ResponseError::Protocol(format!(
            "contradictory `ok: true` with `error` field in `solve_smt2` response: `{}`",
            trimmed
        )));
    }

    let elapsed_ms = match obj.get("elapsed_ms") {
        None | Some(serde_json::Value::Null) => None,
        Some(v) => Some(v.as_u64().ok_or_else(|| {
            Smt2ResponseError::Protocol(
                "`taut-lean worker` solve_smt2 field `elapsed_ms` must be a non-negative integer"
                    .to_string(),
            )
        })?),
    };

    let Some(status) = obj.get("status").and_then(|v| v.as_str()) else {
        return Err(Smt2ResponseError::Protocol(format!(
            "missing string `status` field in `solve_smt2` response: `{}`",
            trimmed
        )));
    };

    match status.trim() {
        "unsat" => {
            if obj.get("certified").and_then(|v| v.as_bool()) != Some(true) {
                return Ok(TautLeanSmtOutcome::Unknown(
                    "`taut-lean worker` returned `unsat` without `certified: true` (fail-closed)"
                        .to_string(),
                ));
            }
            let cert_kind = match obj.get("cert_kind").and_then(|v| v.as_str()) {
                Some(s) if !s.trim().is_empty() => s.trim().to_string(),
                _ => {
                    return Ok(TautLeanSmtOutcome::Unknown(
                        "`taut-lean worker` returned `unsat` without valid `cert_kind` (fail-closed)"
                            .to_string(),
                    ));
                }
            };
            Ok(TautLeanSmtOutcome::Unsat {
                cert_kind,
                elapsed_ms,
            })
        }
        "sat" => {
            let Some(model_obj) = obj.get("model").and_then(|v| v.as_object()) else {
                return Ok(TautLeanSmtOutcome::Unknown(
                    "`taut-lean worker` returned `sat` without JSON object `model` (fail-closed)"
                        .to_string(),
                ));
            };
            let mut model = BTreeMap::new();
            for (k, v) in model_obj {
                let Some(vs) = v.as_str() else {
                    return Ok(TautLeanSmtOutcome::Unknown(format!(
                        "`taut-lean worker` `sat` model binding `{}` is not a string (fail-closed)",
                        k
                    )));
                };
                model.insert(k.clone(), vs.to_string());
            }
            Ok(TautLeanSmtOutcome::Sat { model, elapsed_ms })
        }
        "unknown" => {
            let reason = obj
                .get("reason")
                .and_then(|v| v.as_str())
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| "unknown".to_string());
            Ok(TautLeanSmtOutcome::Unknown(reason))
        }
        other => Err(Smt2ResponseError::Protocol(format!(
            "unrecognized `solve_smt2` status `{}` from `taut-lean worker`",
            other
        ))),
    }
}

#[cfg(target_arch = "wasm32")]
pub fn run_taut_lean_solve_smt2(
    _bin: &Path,
    _smt2: &str,
    _fuel: Option<u32>,
) -> TautLeanSmtOutcome {
    TautLeanSmtOutcome::Unavailable(
        "`taut-lean` subprocess execution is unavailable on wasm32".to_string(),
    )
}

#[cfg(target_arch = "wasm32")]
pub fn is_taut_lean_smt2_unsupported(_bin: &Path) -> bool {
    true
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
        Smt2ResponseError, TautLeanSmtOutcome, WorkerResponseError, build_smt2_request_line,
        build_verify_request_line, effective_allow_axioms, parse_ping_response_line,
        parse_smt2_response_line, parse_verify_response_line,
    };
    use std::fs;
    use std::io::{BufRead, BufReader, Write};
    use std::path::{Path, PathBuf};
    use std::process::{Child, ChildStdin, Command, Stdio};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Mutex, Once, OnceLock, mpsc};
    use std::thread::JoinHandle;
    use std::time::{Duration, Instant, UNIX_EPOCH};

    const WORKER_IDLE_TIMEOUT: Duration = Duration::from_secs(120);
    const DEFAULT_VERIFY_TIMEOUT_MS: u64 = 30_000;
    const DEFAULT_SMT2_TIMEOUT_MS: u64 = 1_500;
    const DEFAULT_SMT2_FUEL: u32 = 10_000;
    const MAX_HANDSHAKE_TIMEOUT_MS: u64 = 5_000;
    const MAX_NDJSON_LINE_BYTES: usize = 16 * 1024 * 1024;
    const MAX_UNSUPPORTED_BIN_CACHE: usize = 16;

    static WORKER_THREAD_SEQ: AtomicU64 = AtomicU64::new(1);
    static ONESHOT_TMP_SEQ: AtomicU64 = AtomicU64::new(1);
    static WORKER_ATEXIT_ONCE: Once = Once::new();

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

    enum Smt2RequestError {
        /// Broken pipe, EOF, or dead child. Drop dead worker and respawn ONCE.
        Transport(String),
        /// Query exceeded `smt2_timeout()`. Kill & drop stuck worker immediately WITHOUT retrying
        /// the exact same slow query a second time!
        Timeout(String),
        /// Older binary lacking `solve_smt2` support. Keep worker alive; cache `smt2_unsupported`.
        UnsupportedCmd(String),
        /// Stream corruption / `id` mismatch. Drop worker immediately and return `Unavailable`.
        Protocol(String),
    }

    fn verify_timeout() -> Duration {
        let ms = std::env::var("TAUT_LEAN_WORKER_TIMEOUT_MS")
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .filter(|&n| n >= 500)
            .unwrap_or(DEFAULT_VERIFY_TIMEOUT_MS);
        Duration::from_millis(ms)
    }

    fn smt2_timeout() -> Duration {
        let ms = std::env::var("TAUT_LEAN_SMT_TIMEOUT_MS")
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .filter(|&n| n >= 100)
            .or_else(|| {
                std::env::var("TAUT_LEAN_WORKER_TIMEOUT_MS")
                    .ok()
                    .and_then(|s| s.trim().parse::<u64>().ok())
                    .filter(|&n| n >= 500)
            })
            .unwrap_or(DEFAULT_SMT2_TIMEOUT_MS);
        Duration::from_millis(ms)
    }

    fn default_smt2_fuel() -> u32 {
        std::env::var("TAUT_LEAN_SMT_FUEL")
            .ok()
            .and_then(|s| s.trim().parse::<u32>().ok())
            .unwrap_or(DEFAULT_SMT2_FUEL)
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

        fn solve_smt2(&mut self, smt2: &str, fuel: u32) -> Result<TautLeanSmtOutcome, Smt2RequestError> {
            if !self.is_alive() {
                return Err(Smt2RequestError::Transport(
                    "`taut-lean worker` exited before solve_smt2 request".to_string(),
                ));
            }
            let req_id = self.next_req_id;
            self.next_req_id = self.next_req_id.saturating_add(1).max(1);

            let req_line =
                build_smt2_request_line(req_id, smt2, fuel).map_err(Smt2RequestError::Protocol)?;
            self.write_line(&req_line)
                .map_err(Smt2RequestError::Transport)?;
            let resp_line = match self.rx.recv_timeout(smt2_timeout()) {
                Ok(Ok(line)) => line,
                Ok(Err(e)) => return Err(Smt2RequestError::Transport(e)),
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    return Err(Smt2RequestError::Timeout(
                        "`taut-lean worker` timed out waiting for solve_smt2 response".to_string(),
                    ));
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    return Err(Smt2RequestError::Transport(
                        "`taut-lean worker` reader channel disconnected".to_string(),
                    ));
                }
            };
            self.last_used = Instant::now();

            parse_smt2_response_line(&resp_line, req_id).map_err(|e| match e {
                Smt2ResponseError::UnsupportedCmd(msg) => Smt2RequestError::UnsupportedCmd(msg),
                Smt2ResponseError::Protocol(msg) => Smt2RequestError::Protocol(msg),
            })
        }

        fn begin_shutdown(&mut self) {
            if let Some(mut stdin) = self.stdin.take() {
                let msg = format!("{{\"id\":{},\"cmd\":\"shutdown\"}}\n", self.next_req_id);
                let _ = with_sigpipe_ignored(|| {
                    stdin.write_all(msg.as_bytes()).and_then(|_| stdin.flush())
                });
                drop(stdin);
            }
        }

        fn shutdown_cleanly(&mut self) {
            self.begin_shutdown();
            for _ in 0..25 {
                if matches!(self.child.try_wait(), Ok(Some(_))) {
                    return;
                }
                std::thread::sleep(Duration::from_millis(1));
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

    fn global_taut_lean_worker_pool() -> &'static Mutex<Vec<TautLeanWorkerProcess>> {
        static POOL: OnceLock<Mutex<Vec<TautLeanWorkerProcess>>> = OnceLock::new();
        POOL.get_or_init(|| Mutex::new(Vec::new()))
    }

    fn worker_pool_capacity() -> usize {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(2)
            .clamp(2, 8)
    }

    extern "C" fn atexit_shutdown_taut_lean_worker() {
        shutdown_taut_lean_worker();
    }

    fn register_taut_lean_worker_atexit() {
        WORKER_ATEXIT_ONCE.call_once(|| {
            unsafe extern "C" {
                fn atexit(cb: extern "C" fn()) -> std::ffi::c_int;
            }
            unsafe {
                let _ = atexit(atexit_shutdown_taut_lean_worker);
            }
        });
    }

    fn checkout_worker(
        bin_key: &Path,
        bin_stamp: BinStamp,
    ) -> Result<TautLeanWorkerProcess, SpawnError> {
        let mut stale_to_drop = Vec::new();
        let reused = {
            let mut pool = global_taut_lean_worker_pool()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let mut chosen = None;
            let mut keep = Vec::with_capacity(pool.len());
            for mut w in pool.drain(..) {
                let healthy = w.matches_bin(bin_key, bin_stamp)
                    && w.last_used.elapsed() <= WORKER_IDLE_TIMEOUT
                    && w.is_alive();
                if healthy {
                    if chosen.is_none() {
                        chosen = Some(w);
                    } else {
                        keep.push(w);
                    }
                } else {
                    stale_to_drop.push(w);
                }
            }
            *pool = keep;
            chosen
        };
        drop(stale_to_drop);
        if let Some(w) = reused {
            return Ok(w);
        }
        register_taut_lean_worker_atexit();
        TautLeanWorkerProcess::spawn(bin_key.to_path_buf(), bin_stamp)
    }

    fn return_worker(w: TautLeanWorkerProcess) {
        let cap = worker_pool_capacity();
        let overflow = {
            let mut pool = global_taut_lean_worker_pool()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if pool.len() < cap {
                pool.push(w);
                None
            } else {
                Some(w)
            }
        };
        drop(overflow);
    }

    fn unsupported_worker_bins() -> &'static Mutex<Vec<(PathBuf, BinStamp)>> {
        static CACHE: OnceLock<Mutex<Vec<(PathBuf, BinStamp)>>> = OnceLock::new();
        CACHE.get_or_init(|| Mutex::new(Vec::new()))
    }

    fn unsupported_smt2_bins() -> &'static Mutex<Vec<(PathBuf, BinStamp)>> {
        static CACHE: OnceLock<Mutex<Vec<(PathBuf, BinStamp)>>> = OnceLock::new();
        CACHE.get_or_init(|| Mutex::new(Vec::new()))
    }

    fn supported_smt2_bins() -> &'static Mutex<Vec<(PathBuf, BinStamp)>> {
        static CACHE: OnceLock<Mutex<Vec<(PathBuf, BinStamp)>>> = OnceLock::new();
        CACHE.get_or_init(|| Mutex::new(Vec::new()))
    }

    /// Serializes ONLY the first `solve_smt2` capability probe per binary so concurrent threads
    /// never spawn N redundant workers against an older pre-M5.3b binary. Once confirmed
    /// supported, all threads bypass this gate and run in parallel on the worker pool.
    fn smt2_probe_gate() -> &'static Mutex<()> {
        static GATE: OnceLock<Mutex<()>> = OnceLock::new();
        GATE.get_or_init(|| Mutex::new(()))
    }

    fn is_in_bin_cache(
        cache: &'static Mutex<Vec<(PathBuf, BinStamp)>>,
        bin_path: &Path,
        bin_stamp: BinStamp,
    ) -> bool {
        let guard = cache.lock().unwrap_or_else(|e| e.into_inner());
        guard
            .iter()
            .any(|(p, st)| p == bin_path && *st == bin_stamp)
    }

    fn mark_in_bin_cache(
        cache: &'static Mutex<Vec<(PathBuf, BinStamp)>>,
        bin_path: PathBuf,
        bin_stamp: BinStamp,
    ) {
        let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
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

    fn is_cached_unsupported(bin_path: &Path, bin_stamp: BinStamp) -> bool {
        is_in_bin_cache(unsupported_worker_bins(), bin_path, bin_stamp)
    }

    fn mark_cached_unsupported(bin_path: PathBuf, bin_stamp: BinStamp) {
        mark_in_bin_cache(unsupported_worker_bins(), bin_path, bin_stamp);
    }

    fn is_cached_smt2_unsupported(bin_path: &Path, bin_stamp: BinStamp) -> bool {
        is_in_bin_cache(unsupported_smt2_bins(), bin_path, bin_stamp)
            || is_in_bin_cache(unsupported_worker_bins(), bin_path, bin_stamp)
    }

    fn mark_cached_smt2_unsupported(bin_path: PathBuf, bin_stamp: BinStamp) {
        mark_in_bin_cache(unsupported_smt2_bins(), bin_path, bin_stamp);
    }

    /// Returns `true` if `bin` has already been observed not to support `worker` or `solve_smt2`.
    pub fn is_taut_lean_smt2_unsupported(bin: &Path) -> bool {
        let (bin_key, bin_stamp) = canonical_bin_key(bin);
        is_cached_smt2_unsupported(&bin_key, bin_stamp)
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

        let mut worker = match checkout_worker(&bin_key, bin_stamp) {
            Ok(w) => w,
            Err(SpawnError::Unsupported(_)) => {
                mark_cached_unsupported(bin_key, bin_stamp);
                return run_oneshot_payload(bin, payload, allow_axioms, strict);
            }
            Err(SpawnError::SpawnFailed(msg)) => return Err(msg),
        };

        let first_attempt = worker.verify(payload, effective_allowed, strict);

        match first_attempt {
            Ok(res) => {
                return_worker(worker);
                Ok(res)
            }
            Err(RequestError::Rejected(msg)) => {
                return_worker(worker);
                Err(msg)
            }
            Err(RequestError::Protocol(msg)) => {
                // Stream may be desynchronized; drop worker and fail closed immediately.
                drop(worker);
                Err(msg)
            }
            Err(RequestError::FallbackOneshot) => {
                return_worker(worker);
                run_oneshot_payload(bin, payload, allow_axioms, strict)
            }
            Err(RequestError::Transport(first_err)) => {
                // Broken pipe / unexpected EOF / worker crash: drop dead handle, respawn ONCE,
                // retry ONCE; fail closed if retry also crashes or rejects.
                drop(worker);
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
                        return_worker(respawned);
                        Ok(res)
                    }
                    Err(RequestError::Rejected(msg)) => {
                        return_worker(respawned);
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
                        return_worker(respawned);
                        run_oneshot_payload(bin, payload, allow_axioms, strict)
                    }
                }
            }
        }
    }

    /// Executes a single certified `solve_smt2` query on the persistent `taut-lean worker` pool (`M5.3c`).
    ///
    /// Never panics: returns `TautLeanSmtOutcome::Unavailable` if the worker is disabled, the
    /// binary lacks `worker`/`solve_smt2` support (cached per binary path+stamp), or IO/protocol
    /// errors persist after one crash-respawn retry.
    fn solve_smt2_with_worker_opt(
        bin: &Path,
        smt2: &str,
        fuel: Option<u32>,
        worker_disabled: bool,
    ) -> TautLeanSmtOutcome {
        if worker_disabled {
            return TautLeanSmtOutcome::Unavailable(
                "`taut-lean worker` is disabled via `--no-lean-worker` / `TAUT_LEAN_NO_WORKER=1`"
                    .to_string(),
            );
        }
        let eff_fuel = fuel.unwrap_or_else(default_smt2_fuel);
        let (bin_key, bin_stamp) = canonical_bin_key(bin);
        if is_cached_smt2_unsupported(&bin_key, bin_stamp) {
            return TautLeanSmtOutcome::Unavailable(format!(
                "`taut-lean` (`{}`) does not support `solve_smt2` (cached)",
                bin.display()
            ));
        }

        let _probe_guard = if is_in_bin_cache(supported_smt2_bins(), &bin_key, bin_stamp) {
            None
        } else {
            let guard = smt2_probe_gate()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if is_cached_smt2_unsupported(&bin_key, bin_stamp) {
                return TautLeanSmtOutcome::Unavailable(format!(
                    "`taut-lean` (`{}`) does not support `solve_smt2` (cached)",
                    bin.display()
                ));
            }
            if is_in_bin_cache(supported_smt2_bins(), &bin_key, bin_stamp) {
                drop(guard);
                None
            } else {
                Some(guard)
            }
        };

        let mut worker = match checkout_worker(&bin_key, bin_stamp) {
            Ok(w) => w,
            Err(SpawnError::Unsupported(msg)) => {
                mark_cached_unsupported(bin_key, bin_stamp);
                return TautLeanSmtOutcome::Unavailable(msg);
            }
            Err(SpawnError::SpawnFailed(msg)) => return TautLeanSmtOutcome::Unavailable(msg),
        };

        match worker.solve_smt2(smt2, eff_fuel) {
            Ok(out) => {
                return_worker(worker);
                if _probe_guard.is_some() {
                    mark_in_bin_cache(supported_smt2_bins(), bin_key, bin_stamp);
                }
                out
            }
            Err(Smt2RequestError::UnsupportedCmd(msg)) => {
                return_worker(worker);
                mark_cached_smt2_unsupported(bin_key, bin_stamp);
                TautLeanSmtOutcome::Unavailable(format!(
                    "`taut-lean worker` does not support `solve_smt2`: {}",
                    msg
                ))
            }
            Err(Smt2RequestError::Protocol(msg)) | Err(Smt2RequestError::Timeout(msg)) => {
                drop(worker);
                TautLeanSmtOutcome::Unavailable(msg)
            }
            Err(Smt2RequestError::Transport(first_err)) => {
                drop(worker);
                let mut respawned = match TautLeanWorkerProcess::spawn(bin_key.clone(), bin_stamp) {
                    Ok(w) => w,
                    Err(SpawnError::Unsupported(e)) => {
                        mark_cached_unsupported(bin_key, bin_stamp);
                        return TautLeanSmtOutcome::Unavailable(format!(
                            "{} (worker respawn unsupported: {})",
                            first_err, e
                        ));
                    }
                    Err(SpawnError::SpawnFailed(e)) => {
                        return TautLeanSmtOutcome::Unavailable(format!(
                            "{} (worker respawn failed: {})",
                            first_err, e
                        ));
                    }
                };
                match respawned.solve_smt2(smt2, eff_fuel) {
                    Ok(out) => {
                        return_worker(respawned);
                        if _probe_guard.is_some() {
                            mark_in_bin_cache(supported_smt2_bins(), bin_key, bin_stamp);
                        }
                        out
                    }
                    Err(Smt2RequestError::UnsupportedCmd(msg)) => {
                        return_worker(respawned);
                        mark_cached_smt2_unsupported(bin_key, bin_stamp);
                        TautLeanSmtOutcome::Unavailable(format!(
                            "`taut-lean worker` does not support `solve_smt2`: {}",
                            msg
                        ))
                    }
                    Err(Smt2RequestError::Protocol(msg))
                    | Err(Smt2RequestError::Timeout(msg))
                    | Err(Smt2RequestError::Transport(msg)) => {
                        drop(respawned);
                        TautLeanSmtOutcome::Unavailable(format!(
                            "`taut-lean worker` solve_smt2 failed after respawn retry: {}",
                            msg
                        ))
                    }
                }
            }
        }
    }

    /// Runs a certified `solve_smt2` query on the persistent `taut-lean worker` pool.
    pub fn run_taut_lean_solve_smt2(
        bin: &Path,
        smt2: &str,
        fuel: Option<u32>,
    ) -> TautLeanSmtOutcome {
        solve_smt2_with_worker_opt(bin, smt2, fuel, lean_worker_disabled())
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

    /// Explicitly shuts down and reaps all active persistent `taut-lean worker` child processes.
    /// Sends `shutdown` to all pooled workers first so they exit concurrently instead of serially.
    pub fn shutdown_taut_lean_worker() {
        let mut drained = {
            let mut pool = global_taut_lean_worker_pool()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            std::mem::take(&mut *pool)
        };
        for w in &mut drained {
            w.begin_shutdown();
        }
        drop(drained);
    }

    #[cfg(test)]
    pub(super) fn solve_smt2_direct_worker_for_test(
        bin: &Path,
        smt2: &str,
        fuel: Option<u32>,
    ) -> TautLeanSmtOutcome {
        solve_smt2_with_worker_opt(bin, smt2, fuel, false)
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
        if let Ok(mut cache) = unsupported_smt2_bins().lock() {
            cache.clear();
        }
        if let Ok(mut cache) = supported_smt2_bins().lock() {
            cache.clear();
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) use native::with_sigpipe_ignored;
#[cfg(not(target_arch = "wasm32"))]
pub use native::{
    is_taut_lean_smt2_unsupported, run_taut_lean_solve_smt2, run_taut_lean_verify_file,
    run_taut_lean_verify_file_oneshot, run_taut_lean_verify_source,
    run_taut_lean_verify_source_oneshot, shutdown_taut_lean_worker,
};

#[cfg(test)]
#[path = "taut_lean_worker_tests.rs"]
mod tests;
