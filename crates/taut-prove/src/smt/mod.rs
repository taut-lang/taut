use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(target_arch = "wasm32"))]
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
#[cfg(not(target_arch = "wasm32"))]
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Arc, Mutex, OnceLock};
use taut_syntax::*;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SmtOutcome {
    Proved,
    Counterexample(BTreeMap<String, String>),
    Unknown(String),
}

static VC_CACHE: OnceLock<Mutex<BTreeMap<String, SmtOutcome>>> = OnceLock::new();

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExportedProofCert {
    pub index: usize,
    pub sha256: String,
    pub smtlib2: String,
}

thread_local! {
    static PROOF_RECORDER: std::cell::RefCell<Option<Vec<ExportedProofCert>>> =
        const { std::cell::RefCell::new(None) };
}

/// Starts recording standalone SMT-LIB2 proof certificates on the current thread for all proved L1 obligations.
pub fn begin_proof_recording() {
    PROOF_RECORDER.with(|r| *r.borrow_mut() = Some(Vec::new()));
}

/// Returns `true` if proof certificate recording is currently active on this thread.
pub fn is_proof_recording() -> bool {
    PROOF_RECORDER.with(|r| r.borrow().is_some())
}

/// Stops recording on the current thread and returns all captured standalone SMT-LIB2 proof certificates.
pub fn end_proof_recording() -> Vec<ExportedProofCert> {
    PROOF_RECORDER.with(|r| r.borrow_mut().take().unwrap_or_default())
}

/// Writes standalone `.smt2` proof certificates + `proof_manifest.json` to `dir`.
pub fn export_proof_certificates(
    dir: &std::path::Path,
    certs: &[ExportedProofCert],
) -> Result<usize, String> {
    std::fs::create_dir_all(dir)
        .map_err(|e| format!("failed to create `{}`: {}", dir.display(), e))?;
    let mut manifest = Vec::new();
    for c in certs {
        let fname = format!("vc_{:04}_{}.smt2", c.index, &c.sha256[..12]);
        let path = dir.join(&fname);
        std::fs::write(&path, &c.smtlib2)
            .map_err(|e| format!("failed to write `{}`: {}", path.display(), e))?;
        manifest.push(serde_json::json!({
            "index": c.index,
            "file": fname,
            "sha256": format!("{:x}", Sha256::digest(c.smtlib2.as_bytes())),
            "expected": "unsat"
        }));
    }
    let mpath = dir.join("proof_manifest.json");
    let mjson = serde_json::to_string_pretty(&serde_json::json!({
        "format": "taut-smtlib2-proof-certificates-v2",
        "count": certs.len(),
        "certificates": manifest
    }))
    .map_err(|e| e.to_string())?;
    std::fs::write(&mpath, mjson)
        .map_err(|e| format!("failed to write `{}`: {}", mpath.display(), e))?;
    Ok(certs.len())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofAuditReport {
    pub ok: bool,
    pub solver: String,
    pub total: usize,
    pub verified: usize,
    pub failed: Vec<String>,
    #[serde(default)]
    pub lean_state: crate::diag::LeanReceiptState,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub theorem_axioms: BTreeMap<String, crate::diag::TheoremAxiomAudit>,
}

pub(super) const Z3_SIMPLIFIED_CHECK: &str = "(check-sat-using (then simplify solve-eqs smt))";
pub(super) const Z3_SNF_CHECK: &str = "(check-sat-using (then simplify nnf snf smt))";

/// Effective Z3 `:smt.random_seed` (defaults to `42` for deterministic builds; overridable
/// via `TAUT_SMT_SEED=<u64>` for Mariposa verification stability perturbation audits, `D-28`).
pub fn effective_smt_random_seed() -> u64 {
    #[cfg(not(target_arch = "wasm32"))]
    {
        if let Ok(raw) = std::env::var("TAUT_SMT_SEED") {
            if let Ok(seed) = raw.trim().parse::<u64>() {
                return seed;
            }
        }
    }
    42
}

/// Change only the final solver command. Assertions and the resource limit stay intact.
pub(crate) fn simplified_z3_check(script: &str) -> Option<String> {
    script
        .trim_end()
        .strip_suffix("(check-sat)")
        .map(|prefix| format!("{prefix}{Z3_SIMPLIFIED_CHECK}\n"))
}

pub(crate) fn snf_z3_check(script: &str) -> Option<String> {
    script
        .trim_end()
        .strip_suffix("(check-sat)")
        .map(|prefix| format!("{prefix}{Z3_SNF_CHECK}\n"))
}

// Only remove standalone Z3 tuning commands with an unsigned integer value.
// Assertions, check-sat commands and every other byte retain their original order.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn without_z3_tuning(input: &[u8]) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(input).ok()?;
    let clean: String = text.split_inclusive('\n').filter(|line| {
        let Some(command) = line.trim().strip_prefix("(set-option ").and_then(|s| s.strip_suffix(')')) else { return true };
        let mut args = command.split_ascii_whitespace();
        !matches!((args.next(), args.next(), args.next()), (Some(":timeout" | ":rlimit" | ":smt.random_seed"), Some(value), None) if value.parse::<u64>().is_ok())
    }).collect();
    (clean.len() != input.len()).then(|| clean.into_bytes())
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn replay_certificate(
    solver: &str,
    is_cvc5: bool,
    bytes: &[u8],
) -> std::io::Result<std::process::Output> {
    let mut cmd = Command::new(solver);
    if is_cvc5 {
        cmd.args(["--lang=smt2", "--tlimit=30000"]);
    } else {
        cmd.arg("-in");
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut stdin = child.stdin.take().unwrap();
    std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(bytes));
        let output = child.wait_with_output()?;
        writer.join().unwrap()?;
        Ok(output)
    })
}

/// Independently audits exported SMT-LIB2 proof certificates in `dir` (M4 TCB minimization):
/// 1. Validates SHA-256 integrity of every `.smt2` file against `proof_manifest.json`.
/// 2. Invokes standalone external solver (`z3`, `cvc5`, or `auto`) on every `.smt2` file
///    and verifies it outputs `unsat` with exit code 0.
#[cfg(target_arch = "wasm32")]
pub fn verify_proof_certificates_dir(
    dir: &std::path::Path,
    solver: &str,
) -> Result<ProofAuditReport, String> {
    if solver == "kernel" {
        return crate::proof_kernel::verify_kernel_proof_bundle_dir(dir);
    }
    if solver == "alethe"
        || (solver == "auto"
            && dir.join("alethe_manifest.json").is_file()
            && !dir.join("proof_manifest.json").is_file())
    {
        return crate::alethe::verify_alethe_proof_dir(dir);
    }
    if solver == "dep-kernel"
        || (solver == "auto"
            && dir.join("dep_kernel_proofs.json").is_file()
            && !dir.join("proof_manifest.json").is_file())
    {
        return crate::dep_kernel::verify_dep_kernel_bundle_dir(dir);
    }
    if solver == "taut-lean" {
        return crate::lean4::audit_lean4_dir_with_taut_lean(dir, &[], false);
    }
    if solver == "taut-lean-strict" {
        return crate::lean4::audit_lean4_dir_with_taut_lean(dir, &[], true);
    }
    if solver == "taut-lean+lean4" {
        return crate::lean4::audit_lean4_dir_cross_check(dir, &[], false);
    }
    if solver == "lean4-kernel" {
        return crate::lean4::verify_lean4_certificates_dir_with_opts(dir, true);
    }
    if solver == "lean4"
        || (solver == "auto"
            && dir.join("lean4_manifest.json").is_file()
            && !dir.join("proof_manifest.json").is_file())
    {
        return crate::lean4::verify_lean4_certificates_dir(dir);
    }
    Err("independent SMT proof auditing requires a native z3/cvc5 binary (use `--solver kernel`, `dep-kernel`, or `lean4` in WASM)".into())
}

#[cfg(not(target_arch = "wasm32"))]
pub fn verify_proof_certificates_dir(
    dir: &std::path::Path,
    solver: &str,
) -> Result<ProofAuditReport, String> {
    if solver == "kernel" {
        return crate::proof_kernel::verify_kernel_proof_bundle_dir(dir);
    }
    if solver == "alethe"
        || (solver == "auto"
            && dir.join("alethe_manifest.json").is_file()
            && !dir.join("proof_manifest.json").is_file())
    {
        return crate::alethe::verify_alethe_proof_dir(dir);
    }
    if solver == "dep-kernel"
        || (solver == "auto"
            && dir.join("dep_kernel_proofs.json").is_file()
            && !dir.join("proof_manifest.json").is_file())
    {
        return crate::dep_kernel::verify_dep_kernel_bundle_dir(dir);
    }
    if solver == "taut-lean" {
        return crate::lean4::audit_lean4_dir_with_taut_lean(dir, &[], false);
    }
    if solver == "taut-lean-strict" {
        return crate::lean4::audit_lean4_dir_with_taut_lean(dir, &[], true);
    }
    if solver == "taut-lean+lean4" {
        return crate::lean4::audit_lean4_dir_cross_check(dir, &[], false);
    }
    if solver == "lean4-kernel" {
        return crate::lean4::verify_lean4_certificates_dir_with_opts(dir, true);
    }
    if solver == "lean4"
        || (solver == "auto"
            && dir.join("lean4_manifest.json").is_file()
            && !dir.join("proof_manifest.json").is_file())
    {
        return crate::lean4::verify_lean4_certificates_dir(dir);
    }
    if solver == "all" {
        if dir.join("lean4_manifest.json").is_file()
            && !dir.join("kernel_proofs.json").is_file()
            && !dir.join("proof_manifest.json").is_file()
        {
            return crate::lean4::audit_lean4_dir_cross_check(dir, &[], false);
        }
        let k_rep = crate::proof_kernel::verify_kernel_proof_bundle_dir(dir)?;
        let s_rep = verify_proof_certificates_dir(dir, "auto")?;
        let mut failed = k_rep.failed;
        failed.extend(s_rep.failed);
        return Ok(ProofAuditReport {
            ok: failed.is_empty(),
            solver: format!("{}+{}", k_rep.solver, s_rep.solver),
            total: k_rep.total + s_rep.total,
            verified: k_rep.verified + s_rep.verified,
            failed,
            lean_state: s_rep.lean_state,
            theorem_axioms: s_rep.theorem_axioms,
        });
    }
    let manifest_path = dir.join("proof_manifest.json");
    let raw = std::fs::read_to_string(&manifest_path)
        .map_err(|e| format!("failed to read `{}`: {}", manifest_path.display(), e))?;
    let val: serde_json::Value =
        serde_json::from_str(&raw).map_err(|e| format!("invalid proof_manifest.json: {}", e))?;
    let certs = val
        .get("certificates")
        .and_then(|c| c.as_array())
        .ok_or_else(|| "proof_manifest.json missing `certificates` array".to_string())?;

    let legacy = match val.get("format").and_then(|v| v.as_str()) {
        Some("taut-smtlib2-proof-certificates-v1") => true,
        Some("taut-smtlib2-proof-certificates-v2") => false,
        _ => return Err("unknown proof certificate format".into()),
    };
    if val["count"].as_u64() != Some(certs.len() as u64) {
        return Err("proof manifest count mismatch".into());
    }
    let chosen_solver = if solver == "auto" {
        if Command::new("z3")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            "z3"
        } else if Command::new("cvc5")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            "cvc5"
        } else {
            return Err("no supported SMT solver (`z3` or `cvc5`) found in PATH".into());
        }
    } else {
        solver
    };

    let mut verified = 0usize;
    let mut failed = Vec::new();
    for entry in certs {
        let fname = entry
            .get("file")
            .and_then(|f| f.as_str())
            .unwrap_or("<missing>");
        if std::path::Path::new(fname)
            .file_name()
            .and_then(|s| s.to_str())
            != Some(fname)
            || entry["expected"].as_str() != Some("unsat")
        {
            failed.push(format!("invalid certificate entry: {fname}"));
            continue;
        }
        let bytes = match std::fs::read(dir.join(fname)) {
            Ok(bytes) => bytes,
            Err(e) => {
                failed.push(format!("{fname}: {e}"));
                continue;
            }
        };
        let digest = entry["sha256"].as_str().unwrap_or("");
        let valid = if legacy {
            // v1 identified the original solver query and added a deterministic replay header.
            let index = entry["index"].as_u64().unwrap_or(0);
            let header = format!(
                "; Taut Independent SMT-LIB2 Proof Certificate #{index}\n; SHA-256: {digest}\n; Verify independently: z3 <file.smt2>  (expected: unsat)\n"
            );
            bytes.strip_prefix(header.as_bytes()).is_some_and(|body| {
                let hash = Sha256::new().chain_update(body);
                format!("{:x}", hash.clone().finalize()) == digest
                    || format!("{:x}", hash.chain_update(b"(get-model)\n").finalize()) == digest
            })
        } else {
            format!("{:x}", Sha256::digest(&bytes)) == digest
        };
        if !valid {
            failed.push(format!("{fname}: SHA-256 mismatch"));
            continue;
        }
        let is_cvc5 = std::path::Path::new(chosen_solver)
            .file_stem()
            .is_some_and(|s| s == "cvc5");
        // Replay the exact bytes already checked against the manifest. cvc5 reports
        // Z3-only options on stdout. If present, isolate their effect by replaying
        // from the same immutable bytes and still require a single clean unsat.
        let output = replay_certificate(chosen_solver, is_cvc5, &bytes).and_then(|out| {
            if !is_cvc5
                && out.status.success()
                && out.stdout.trim_ascii() == b"unknown"
                && let Ok(script) = std::str::from_utf8(&bytes)
                && let Some(retry) = simplified_z3_check(script)
            {
                return replay_certificate(chosen_solver, false, retry.as_bytes());
            }
            if is_cvc5 && out.status.success() {
                let output = String::from_utf8_lossy(&out.stdout);
                let mut lines = output.trim().lines().rev();
                let status = lines.next();
                if (status == Some("unknown") || (status == Some("unsat") && lines.clone().next().is_some()))
                    && lines.all(|line| line == "unsupported")
                    && let Some(portable) = without_z3_tuning(&bytes)
                {
                    return replay_certificate(chosen_solver, true, &portable);
                }
            }
            Ok(out)
        });
        match output {
            Ok(out) => {
                let first = String::from_utf8_lossy(&out.stdout)
                    .lines()
                    .next()
                    .unwrap_or("")
                    .trim()
                    .to_string();
                if out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "unsat" {
                    verified += 1;
                } else {
                    failed.push(format!(
                        "{}: solver `{}` returned `{}` (stderr: {})",
                        fname,
                        chosen_solver,
                        first,
                        String::from_utf8_lossy(&out.stderr).trim()
                    ));
                }
            }
            Err(e) => {
                failed.push(format!(
                    "{}: failed to invoke `{}`: {}",
                    fname, chosen_solver, e
                ));
            }
        }
    }
    Ok(ProofAuditReport {
        ok: failed.is_empty(),
        solver: chosen_solver.to_string(),
        total: certs.len(),
        verified,
        failed,
        lean_state: crate::diag::LeanReceiptState::NotGenerated,
        theorem_axioms: BTreeMap::new(),
    })
}

pub(super) fn maybe_record_proved_cert(hash: &str, script: &str) {
    PROOF_RECORDER.with(|r| {
        let mut guard = r.borrow_mut();
        if let Some(list) = guard.as_mut() {
            let idx = list.len() + 1;
            // Standalone certificate omits `(get-model)` so offline `z3 file.smt2` returns clean `unsat` (exit 0)
            let query = script.trim_end().strip_suffix("(get-model)").unwrap_or(script);
            let portable = match query.trim_end().strip_suffix(Z3_SIMPLIFIED_CHECK) {
                Some(prefix) => format!("{prefix}(check-sat)\n"),
                None => query.to_owned(),
            };
            let cert_script = format!(
                "; Taut Independent SMT-LIB2 Proof Certificate #{}\n; SHA-256: {}\n; Verify independently: z3 <file.smt2>  (expected: unsat)\n{}",
                idx,
                hash,
                portable
            );
            list.push(ExportedProofCert {
                index: idx,
                sha256: hash.to_string(),
                smtlib2: cert_script,
            });
        }
    });
}

pub(super) const VC_CACHE_FILENAME: &str = "vc_cache_v9.tsv";
pub(super) const MAX_VC_DISK_ENTRIES: usize = 8192;

pub(super) fn disk_cache_path() -> Option<PathBuf> {
    #[cfg(target_arch = "wasm32")]
    {
        return None;
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        if taut_syntax::cache::disk_cache_disabled() {
            return None;
        }
        Some(taut_syntax::cache::smt_cache_dir().join(VC_CACHE_FILENAME))
    }
}

fn encode_vc_entry(out: &mut String, k: &str, v: &SmtOutcome) {
    match v {
        SmtOutcome::Proved => {
            out.push_str(k);
            out.push_str("\tP\n");
        }
        SmtOutcome::Unknown(reason) => {
            out.push_str(k);
            out.push_str("\tK\t");
            out.push_str(&reason.replace(['\t', '\n', '\r'], " "));
            out.push('\n');
        }
        SmtOutcome::Counterexample(model) => {
            out.push_str(k);
            out.push_str("\tC\t");
            if let Ok(js) = serde_json::to_string(model) {
                out.push_str(&js);
            } else {
                out.push_str("{}");
            }
            out.push('\n');
        }
    }
}

pub(super) fn encode_vc_tsv(map: &BTreeMap<String, SmtOutcome>) -> String {
    let mut out = String::with_capacity(map.len() * 72);
    // Keep at most MAX_VC_DISK_ENTRIES deterministic entries to bound disk footprint.
    let skip = map.len().saturating_sub(MAX_VC_DISK_ENTRIES);
    for (k, v) in map.iter().skip(skip) {
        encode_vc_entry(&mut out, k, v);
    }
    out
}

pub(super) fn decode_vc_tsv(text: &str) -> BTreeMap<String, SmtOutcome> {
    let mut map = BTreeMap::new();
    for line in text.lines() {
        let mut parts = line.splitn(3, '\t');
        let Some(hash) = parts.next() else { continue };
        let Some(tag) = parts.next() else { continue };
        if hash.is_empty() {
            continue;
        }
        let outcome = match tag {
            "P" => SmtOutcome::Proved,
            "K" => SmtOutcome::Unknown(parts.next().unwrap_or_default().to_string()),
            "C" => {
                let model = parts
                    .next()
                    .and_then(|s| serde_json::from_str::<BTreeMap<String, String>>(s).ok())
                    .unwrap_or_default();
                SmtOutcome::Counterexample(model)
            }
            _ => continue,
        };
        map.insert(hash.to_string(), outcome);
    }
    map
}

pub(super) fn prune_stale_vc_cache_files(dir: &std::path::Path) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for ent in entries.flatten() {
        let name = ent.file_name();
        let s = name.to_string_lossy();
        if s.starts_with("vc_cache_v") && s != VC_CACHE_FILENAME && !s.ends_with(".tmp") {
            let _ = std::fs::remove_file(ent.path());
        }
    }
}

static VC_DISK_LINES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static VC_PENDING_APPEND: OnceLock<Mutex<Vec<(String, SmtOutcome)>>> = OnceLock::new();

fn pending_append() -> &'static Mutex<Vec<(String, SmtOutcome)>> {
    VC_PENDING_APPEND.get_or_init(|| Mutex::new(Vec::new()))
}

pub(super) fn cache() -> &'static Mutex<BTreeMap<String, SmtOutcome>> {
    VC_CACHE.get_or_init(|| {
        let mut map = BTreeMap::new();
        if let Some(p) = disk_cache_path() {
            if let Ok(text) = std::fs::read_to_string(&p) {
                VC_DISK_LINES.store(text.lines().count(), std::sync::atomic::Ordering::Relaxed);
                map = decode_vc_tsv(&text);
            }
        }
        Mutex::new(map)
    })
}

static VC_CACHE_DIRTY: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

pub(super) fn persist_disk_cache(map: &BTreeMap<String, SmtOutcome>) {
    let Some(path) = disk_cache_path() else {
        return;
    };
    let Some(parent) = path.parent() else {
        return;
    };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    let payload = encode_vc_tsv(map);
    let tmp = parent.join(format!("vc_cache_v9.{}.tmp", std::process::id()));
    if std::fs::write(&tmp, payload.as_bytes()).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
        VC_DISK_LINES.store(
            map.len().min(MAX_VC_DISK_ENTRIES),
            std::sync::atomic::Ordering::Relaxed,
        );
        prune_stale_vc_cache_files(parent);
    }
}

fn append_delta_or_compact(delta: &[(String, SmtOutcome)]) {
    if delta.is_empty() {
        return;
    }
    let Some(path) = disk_cache_path() else {
        return;
    };
    let Some(parent) = path.parent() else {
        return;
    };
    let cur_lines = VC_DISK_LINES.load(std::sync::atomic::Ordering::Relaxed);
    // Append-only O(delta) fast path when the on-disk TSV is already initialized and within budget.
    if path.is_file() && cur_lines + delta.len() <= MAX_VC_DISK_ENTRIES + 512 {
        let mut buf = String::with_capacity(delta.len() * 72);
        for (k, v) in delta {
            encode_vc_entry(&mut buf, k, v);
        }
        if let Ok(mut f) = std::fs::OpenOptions::new().append(true).open(&path) {
            use std::io::Write as _;
            if f.write_all(buf.as_bytes()).is_ok() {
                VC_DISK_LINES.fetch_add(delta.len(), std::sync::atomic::Ordering::Relaxed);
                return;
            }
        }
    }
    let _ = std::fs::create_dir_all(parent);
    let snapshot = cache().lock().unwrap().clone();
    persist_disk_cache(&snapshot);
}

/// Inserts a newly solved VC into the in-memory cache and queues it for O(delta) append-only
/// persistence, avoiding O(N^2) full-cache re-serialization on every verification pass.
pub(super) fn insert_vc_cache(hash: String, outcome: SmtOutcome) {
    let batch = {
        let mut guard = cache().lock().unwrap();
        guard.insert(hash.clone(), outcome.clone());
        drop(guard);
        let mut pend = pending_append().lock().unwrap();
        pend.push((hash, outcome));
        let dirty = VC_CACHE_DIRTY.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
        if dirty >= 64 {
            VC_CACHE_DIRTY.store(0, std::sync::atomic::Ordering::Relaxed);
            Some(std::mem::take(&mut *pend))
        } else {
            None
        }
    };
    if let Some(delta) = batch {
        append_delta_or_compact(&delta);
    }
}

/// Flushes any buffered VC cache entries to disk incrementally (O(delta) append with bounded compaction).
pub fn flush_vc_disk_cache() {
    if VC_CACHE_DIRTY.swap(0, std::sync::atomic::Ordering::AcqRel) == 0 {
        return;
    }
    let delta = {
        let mut pend = pending_append().lock().unwrap();
        std::mem::take(&mut *pend)
    };
    append_delta_or_compact(&delta);
}

pub fn vc_cache_len() -> usize {
    cache().lock().unwrap().len()
}

/// Solves a batch of independent SMT queries in parallel across OS worker threads
/// (sharing the thread-safe in-memory & disk VC cache).
pub fn solve_batch_parallel(queries: &[SmtQuery]) -> Vec<SmtOutcome> {
    #[cfg(target_arch = "wasm32")]
    {
        return queries.iter().map(|q| q.solve()).collect();
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        if queries.len() <= 1 {
            return queries.iter().map(|q| q.solve()).collect();
        }
        let max_workers = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(2)
            .min(8)
            .min(queries.len());
        let chunk_size = queries.len().div_ceil(max_workers);
        let mut results: Vec<Vec<SmtOutcome>> = Vec::with_capacity(max_workers);
        std::thread::scope(|s| {
            let mut handles = Vec::new();
            for chunk in queries.chunks(chunk_size) {
                handles.push(s.spawn(move || chunk.iter().map(|q| q.solve()).collect::<Vec<_>>()));
            }
            for h in handles {
                results.push(h.join().unwrap_or_default());
            }
        });
        results.into_iter().flatten().collect()
    }
}

#[derive(Clone)]
pub struct SmtQuery {
    pub pure_fns: Arc<BTreeMap<String, FnDecl>>,
    pub pure_fn_overloads: Arc<BTreeMap<String, Vec<String>>>,
    /// Inherent pure methods `(TypeName, method_name) -> [mangled_smt_key, ...]` (`DEF-191`).
    pub pure_methods: Arc<BTreeMap<(String, String), Vec<String>>>,
    pub type_aliases: Arc<BTreeMap<String, TypeAliasDecl>>,
    pub precomputed_float_fns: Option<Arc<BTreeMap<String, SmtSort>>>,
    pub precomputed_fn_param_sorts: Option<Arc<BTreeMap<String, Vec<SmtSort>>>>,
    /// Function names explicitly revealed via `reveal(fn_name)` in the active proof scope,
    /// overriding `@verify.opaque` so Z3 sees their full `(define-fun ...)` definition.
    pub revealed_fns: BTreeSet<String>,
    /// Contracted pure callees temporarily treated as uninterpreted `(declare-fun ...)` during
    /// Contract-Summary-First (Auto-Opaque) verification (`A1`).
    pub auto_opaque_fns: BTreeSet<String>,
    /// Functions excluded from Auto-Opaque abstraction (the current function being verified
    /// and any peers in its recursive SCC so self/mutual-recursion never assumes its own contract).
    pub no_auto_opaque_fns: BTreeSet<String>,
    /// Recursive pure function names emitted as exact uninterpreted symbols `(declare-fun ...)`
    /// (instead of bounded fuel-suffixed unrollings) during well-founded `@verify.induct` proofs
    /// so the inductive hypothesis and one-step defining unfolding share the exact same symbol.
    pub uninterpreted_rec_fns: BTreeSet<String>,
    /// User-defined non-generic algebraic datatypes (recursive `enum`s) encoded via Z3 `declare-datatypes`.
    pub adt_registry: Arc<SmtAdtRegistry>,
    /// Variables with user-defined ADT sorts (`var_name -> enum_name`).
    pub adt_vars: BTreeMap<String, String>,
    /// Outermost Taut type head name per variable/dotted-field (`var -> TypeName`, e.g. `Port`, `LangStd`).
    pub var_type_names: BTreeMap<String, String>,
    pub vars: BTreeMap<String, SmtSort>,
    /// Explicit `inout` parameter root names with entry-state `old__*` snapshots (`D-78` Phase 3A.3).
    pub old_roots: BTreeSet<String>,
    /// Immutable entry-state variables (non-`inout` parameters & immutable constants) safe to
    /// reference directly inside general pure `old(...)` expressions.
    pub immutable_vars: BTreeSet<String>,
    /// Variables with unsigned 64-bit (`UInt64`/`USize`) semantics for exact `QF_BV` encoding.
    pub uint64_vars: BTreeSet<String>,
    /// Exact integer scalar width & signedness (`I8..I64`, `U8..U64`) for variables, ensuring
    /// narrow unsigned bitwise complement (`~(x : UInt8)`) masks to the operand's bit width.
    pub int_var_kinds: BTreeMap<String, taut_syntax::ScalarKind>,
    /// Exact integer element scalar width & signedness for indexed containers (`List[T]`,
    /// `Array[T; N]`, `Bytes`, `BytesSlice`, `Span[T]`, `MutSpan[T]`) and their SSA array symbols,
    /// kept separate from scalar `int_var_kinds`/`uint64_vars` so container indexing (`arr[i] & 63`)
    /// uses exact element width without ever affecting scalar declarations.
    pub elem_int_kinds: BTreeMap<String, taut_syntax::ScalarKind>,
    /// Flattened variable/field paths known to be stdlib `Map[K, V]` with Int-repr `K`/`V`,
    /// encoded algebraically via `__set__<flat>` (`(Array Int Bool)`) and `__arr__map__<flat>`
    /// (`(Array Int Int)`).
    pub map_vars: BTreeSet<String>,
    /// Generic variables whose type parameter only implements `PartialEq` (without `Eq`),
    /// encoded via uninterpreted symmetric non-reflexive `__taut_partial_eq` (`D-80`).
    pub non_reflexive_eq_vars: BTreeSet<String>,
    /// Uninterpreted trait-method function declarations for generic & compositional `@verify.law`
    /// proof reuse: `uf_sym -> (param_sort_strs, ret_sort)`.
    pub trait_uf_decls: BTreeMap<String, (Vec<String>, SmtSort)>,
    /// `(type_or_param_name, method_name) -> (uf_sym, has_self)` for canonicalizing trait calls.
    pub trait_method_uf_map: BTreeMap<(String, String), (String, bool)>,
    /// Quantified `@verify.law` SMT axioms attached to concrete component trait UFs:
    /// `(required_uf_syms, smt2_assert_line)`, emitted ONLY when every required UF is emitted.
    pub trait_law_axioms: Vec<(Vec<String>, String)>,
    /// Target pointer width in bits (`32` or `64`) for `ISize`/`USize` `Bounded`/`Bitwise` (`D-80`).
    pub ptr_width_bits: u8,
    /// Explicit SMT element sorts for tracked array symbols (`__arr__*`), covering both direct
    /// container arrays (`__arr__<flat>`) and `List[Record]` / `Array[Record, N]` SoA field
    /// arrays (`__arr__<flat>__f_<field>`), plus their SSA (`__arr__ssa_*`) and `old`
    /// (`__arr__old__*`) snapshots. Prevents any non-`Int` element/field (`Bool`, ADT `enum`,
    /// `Float`, `Text`, `Option`, `Result`, nested `Record`, etc.) from being misdeclared or
    /// encoded as `(Array Int Int)`.
    pub array_elem_sorts: BTreeMap<String, SmtArrayElemSort>,
    /// Compile-time integer constants visible in pure expressions (`const NAME = ...`).
    pub const_ints: Arc<BTreeMap<String, i64>>,
    /// Exact integer scalar width & signedness for compile-time integer constants.
    pub const_int_kinds: Arc<BTreeMap<String, taut_syntax::ScalarKind>>,
    /// Register-packed C-style `: N` bitfield layouts visible in `QF_BV` bit-packing queries.
    pub bitfields: Arc<BTreeMap<String, taut_syntax::layout::BitfieldLayout>>,
    pub premises: Vec<String>,
    pub goal: String,
    pub(crate) raw_premises: Vec<(Expr, BTreeMap<String, String>)>,
    pub(crate) raw_bindings: Vec<(String, Expr, BTreeMap<String, String>)>,
    pub(crate) raw_goal: Option<(Expr, BTreeMap<String, String>)>,
    pub rlimit: u64,
    /// When `true`, marks an optimization-only query (e.g. speculative bounds-check elision)
    /// where returning `Unknown`/`Counterexample` safely falls back to a runtime check.
    /// Avoids multi-second nonlinear retries on unprovable speculative checks while keeping
    /// mandatory contract verification at full solver budget.
    pub speculative: bool,
    /// Strictly opt-in optimization-only pre-screen flag (`T4`): when BOTH `speculative` AND
    /// `opt_only_prescreen` are `true` (and `!need_model` and `!is_proof_recording()`), allows
    /// skipping L1 SMT on bounds/range goals that directly contain an unconstrained `Int` symbol
    /// with zero constraining premises. NEVER set on `requires`, `ensures`, `assert`, refinements,
    /// mandatory casts, invariants, `@verify.checkfree`, or `pending_oob_diag`!
    pub opt_only_prescreen: bool,
    /// When `true` (default), allows the zero-Z3 concrete counterexample probe on complete queries.
    /// Automatically disabled on premise-dropping fast-path clones (COI / QF).
    pub allow_concrete_probe: bool,
    /// When `true` (default), requests `(get-model)` + counterexample shrinking when Z3 returns
    /// `sat`. Callers that only inspect `== SmtOutcome::Proved` (and discard counterexample models)
    /// should set `need_model = false` to avoid `(get-model)` and up to 24 incremental shrinking
    /// probes per `sat` outcome.
    pub need_model: bool,
    /// Set to `true` whenever any premise in `add_premise_expr` failed to encode and was dropped.
    /// Guarantees the concrete counterexample probe NEVER fires on incomplete premise sets.
    pub dropped_premise: bool,
    /// Internal Stage-1 `auto_opaque` hint: when `true` (ONLY set on Stage-1 contract-summary
    /// queries whose Stage-2 exact body unfolding is strictly stronger and guaranteed to run
    /// next), a `Sat` result from `taut-lean` on a weakened ground-instantiated/abstracted script
    /// skips the redundant Stage-1 Z3 call in `Auto` mode and lets `auto_opaque` advance directly
    /// to exact Stage-2 verification (NEVER used in `Both`/`Z3`, NEVER returns `Counterexample`).
    pub(super) skip_z3_on_weakened_sat: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SmtArrayElemSort {
    /// `(Array Int Int)` with OOB fallback `0`.
    Int,
    /// `(Array Int Bool)` with OOB fallback `false`.
    Bool,
    /// `(Array Int TautAdt_<esym>)` with auto-declared OOB fallback `__tn_oob_TautAdt_<esym>`.
    Adt(String),
    /// Non-SMT element/field type (`Float`, `Text`, `Option`, `Result`, nested `Record`, `List`,
    /// `Map`, generic `T`, etc.): fails closed rather than defaulting to `(Array Int Int)`.
    Unsupported,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SmtSort {
    Int,
    Bool,
    Real,
    Float64,
    Float32,
    IntArray,
    IntSet,
    IntSeq,
    IntMultiset,
    OptionInt,
    ResultInt,
    Text,
}

impl SmtSort {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            SmtSort::Int => "Int",
            SmtSort::Bool => "Bool",
            SmtSort::Real => "Real",
            SmtSort::Float64 => "Float64",
            SmtSort::Float32 => "Float32",
            SmtSort::IntArray => "(Array Int Int)",
            SmtSort::IntSet => "(Array Int Bool)",
            SmtSort::IntSeq => "(Seq Int)",
            SmtSort::IntMultiset => "(Array Int Int)",
            SmtSort::OptionInt => "TautOptionInt",
            SmtSort::ResultInt => "TautResultInt",
            SmtSort::Text => "String",
        }
    }

    pub fn is_fp(self) -> bool {
        matches!(self, SmtSort::Float64 | SmtSort::Float32)
    }

    pub fn is_float_like(self) -> bool {
        matches!(self, SmtSort::Real | SmtSort::Float64 | SmtSort::Float32)
    }

    pub fn is_ghost_view(self) -> bool {
        matches!(
            self,
            SmtSort::IntArray | SmtSort::IntSet | SmtSort::IntSeq | SmtSort::IntMultiset
        )
    }
}


pub(super) fn collect_fn_param_int_kinds(
    f: &FnDecl,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    ptr_width_bits: u8,
) -> BTreeMap<String, taut_syntax::ScalarKind> {
    let mut out = BTreeMap::new();
    for p in &f.params {
        let mut cur = p.ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { ref name, ref args, .. } = cur {
                if let Some(alias) = type_aliases.get(name) {
                    cur = taut_syntax::instantiate_alias_base(alias, args);
                    continue;
                }
                if args.is_empty()
                    && let Some(sk) =
                        taut_syntax::ScalarKind::from_name_for_ptr_width(name, ptr_width_bits)
                    && sk.is_int()
                {
                    out.insert(p.name.clone(), sk);
                    break;
                }
            }
            break;
        }
    }
    out
}

impl SmtQuery {
    pub fn new(pure_fns: impl Into<Arc<BTreeMap<String, FnDecl>>>) -> Self {
        Self {
            pure_fns: pure_fns.into(),
            pure_fn_overloads: Arc::new(BTreeMap::new()),
            pure_methods: Arc::new(BTreeMap::new()),
            type_aliases: Arc::new(BTreeMap::new()),
            precomputed_float_fns: None,
            precomputed_fn_param_sorts: None,
            revealed_fns: BTreeSet::new(),
            auto_opaque_fns: BTreeSet::new(),
            no_auto_opaque_fns: BTreeSet::new(),
            uninterpreted_rec_fns: BTreeSet::new(),
            adt_registry: Arc::new(SmtAdtRegistry::default()),
            adt_vars: BTreeMap::new(),
            var_type_names: BTreeMap::new(),
            vars: BTreeMap::new(),
            old_roots: BTreeSet::new(),
            immutable_vars: BTreeSet::new(),
            uint64_vars: BTreeSet::new(),
            int_var_kinds: BTreeMap::new(),
            elem_int_kinds: BTreeMap::new(),
            map_vars: BTreeSet::new(),
            non_reflexive_eq_vars: BTreeSet::new(),
            trait_uf_decls: BTreeMap::new(),
            trait_method_uf_map: BTreeMap::new(),
            trait_law_axioms: Vec::new(),
            ptr_width_bits: crate::IntRangeDomain::VALUE_PTR_WIDTH_BITS,
            array_elem_sorts: BTreeMap::new(),
            const_ints: Arc::new(BTreeMap::new()),
            const_int_kinds: Arc::new(BTreeMap::new()),
            bitfields: Arc::new(BTreeMap::new()),
            premises: Vec::new(),
            goal: "true".into(),
            raw_premises: Vec::new(),
            raw_bindings: Vec::new(),
            raw_goal: None,
            rlimit: 500_000,
            speculative: false,
            opt_only_prescreen: false,
            allow_concrete_probe: true,
            need_model: true,
            dropped_premise: false,
            skip_z3_on_weakened_sat: false,
        }
    }

    /// Runs the 100%-sound, zero-Z3 concrete counterexample probe over pure Int/Bool queries.
    /// Returns `None` whenever any premise was dropped or outside the pure Int/Bool fragment.
    pub fn try_probe_counterexample(&self) -> Option<BTreeMap<String, String>> {
        if !self.non_reflexive_eq_vars.is_empty() || !self.trait_uf_decls.is_empty() {
            return None;
        }
        probe::try_probe_smt_counterexample(self)
    }

    pub fn with_type_aliases(
        mut self,
        type_aliases: impl Into<Arc<BTreeMap<String, TypeAliasDecl>>>,
    ) -> Self {
        self.type_aliases = type_aliases.into();
        self
    }

    pub fn with_pure_fn_overloads(
        mut self,
        pure_fn_overloads: impl Into<Arc<BTreeMap<String, Vec<String>>>>,
    ) -> Self {
        self.pure_fn_overloads = pure_fn_overloads.into();
        self
    }

    pub fn with_pure_methods(
        mut self,
        pure_methods: impl Into<Arc<BTreeMap<(String, String), Vec<String>>>>,
    ) -> Self {
        self.pure_methods = pure_methods.into();
        self
    }

    pub fn with_precomputed_sorts(
        mut self,
        float_fns: Arc<BTreeMap<String, SmtSort>>,
        fn_param_sorts: Arc<BTreeMap<String, Vec<SmtSort>>>,
    ) -> Self {
        self.precomputed_float_fns = Some(float_fns);
        self.precomputed_fn_param_sorts = Some(fn_param_sorts);
        self
    }

    pub fn with_revealed_fns(mut self, revealed: BTreeSet<String>) -> Self {
        self.revealed_fns = revealed;
        self
    }

    pub fn with_uninterpreted_rec_fns(mut self, rec_fns: BTreeSet<String>) -> Self {
        self.uninterpreted_rec_fns = rec_fns;
        self
    }

    pub fn with_adt_registry(mut self, adt_registry: Arc<SmtAdtRegistry>) -> Self {
        self.adt_registry = adt_registry;
        self
    }

    pub fn with_const_ints(mut self, const_ints: impl Into<Arc<BTreeMap<String, i64>>>) -> Self {
        self.const_ints = const_ints.into();
        self
    }

    pub fn with_const_int_kinds(
        mut self,
        const_int_kinds: impl Into<Arc<BTreeMap<String, taut_syntax::ScalarKind>>>,
    ) -> Self {
        self.const_int_kinds = const_int_kinds.into();
        self
    }

    pub fn with_bitfields(
        mut self,
        bitfields: impl Into<Arc<BTreeMap<String, taut_syntax::layout::BitfieldLayout>>>,
    ) -> Self {
        self.bitfields = bitfields.into();
        self
    }

    pub fn with_ptr_width_bits(mut self, ptr_width_bits: u8) -> Self {
        self.ptr_width_bits = if ptr_width_bits == 32 { 32 } else { 64 };
        self
    }

    pub fn mark_old_root(&mut self, name: impl Into<String>) {
        self.old_roots.insert(name.into());
    }

    pub fn mark_immutable_var(&mut self, name: impl Into<String>) {
        self.immutable_vars.insert(name.into());
    }

    pub fn mark_uint64_var(&mut self, name: impl Into<String>) {
        let k = name.into();
        self.int_var_kinds.insert(k.clone(), taut_syntax::ScalarKind::U64);
        self.uint64_vars.insert(k);
    }

    pub fn set_int_var_kind(&mut self, name: impl Into<String>, kind: taut_syntax::ScalarKind) {
        let k = name.into();
        if kind == taut_syntax::ScalarKind::U64 {
            self.uint64_vars.insert(k.clone());
        }
        self.int_var_kinds.insert(k, kind);
    }

    pub fn declare_adt(&mut self, name: impl Into<String>, enum_name: impl Into<String>) {
        let n = name.into();
        let e = enum_name.into();
        self.var_type_names.insert(n.clone(), e.clone());
        self.adt_vars.insert(n, e);
    }

    pub fn declare_var_type_name(&mut self, name: impl Into<String>, type_name: impl Into<String>) {
        self.var_type_names.insert(name.into(), type_name.into());
    }

    pub fn clear_raw_goal(&mut self) {
        self.raw_goal = None;
    }

    pub fn set_elem_int_kind(&mut self, name: impl Into<String>, kind: taut_syntax::ScalarKind) {
        self.elem_int_kinds.insert(name.into(), kind);
    }

    pub fn set_array_elem_sort(&mut self, name: impl Into<String>, sort: SmtArrayElemSort) {
        self.array_elem_sorts.insert(name.into(), sort);
    }
}

mod adt;
mod auto_opaque;
mod batch;
pub mod budget;
mod bv;
mod call_canon;
mod encode;
mod probe;
mod query;
mod real_abs;
mod shrink;
mod slice;
pub mod spacer_chc;
mod taut_lean_ground;
mod taut_lean_smt;
pub mod telemetry;
mod vacuity;
mod z3_driver;

pub use adt::*;
pub use auto_opaque::auto_summary_stats;
pub use batch::{BatchSolveOpts, Z3BatchSession, check_smt_batch};
pub use budget::{AutoBudgetConfig, AutoBudgetSnapshot, auto_budget_snapshot};
pub use encode::*;
pub use real_abs::try_prove_bounded_ieee_real_abstraction;
pub use taut_lean_smt::{
    SmtEngineMode, SmtEngineStats, active_smt_engine, opt_prescreen_skipped_count, smt_engine_stats,
};
pub use telemetry::{
    SmtTelemetryRecord, SmtTelemetrySummary, flush_smt_telemetry, is_telemetry_enabled,
    smt_telemetry_summary, summarize_records,
};
pub use z3_driver::{
    run_z3_oneshot, shutdown_z3_pool, solve_raw_smtlib, z3_pool_stats, z3_query_stats,
};
use z3_driver::*;
