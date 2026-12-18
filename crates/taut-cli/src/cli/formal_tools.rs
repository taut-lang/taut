//! Thin native CLI driver for Phase A / S1 / S5 formal engines (`D-75` Pure-Taut-First):
//!   - `--trust-report` / `--trust-report-json <path>` -> Pure-Taut `packages/taut-kernel/trust_report.taut`
//!   - `--spec-mutate` -> Pure-Taut `packages/taut-kernel/spec_mutate.taut` + in-memory verifier overlays
//!   - `--autoharness` -> `taut_verify::run_autoharness` (zero AST sprawl in `taut-cli`, `H15`)

use super::pure_tools::ensure_pure_tool_bin;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};
use taut_syntax::Program;
use taut_verify::{
    AutoharnessOptions, AutoharnessReport, CheckConfig, CheckReport, TrustReportOptions,
    check_program_with_config, extract_trust_cone_raw, run_autoharness,
};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

struct TempFileGuard(PathBuf);

impl TempFileGuard {
    fn write(prefix: &str, ext: &str, content: &str) -> Result<Self, String> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "taut_{}_{}_{}_{}.{}",
            prefix,
            std::process::id(),
            nanos,
            seq,
            ext
        ));
        fs::write(&path, content.as_bytes())
            .map_err(|e| format!("failed to write temp file `{}`: {}", path.display(), e))?;
        Ok(Self(path))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn run_kernel_tool(bin: &Path, args: &[&str]) -> Result<String, String> {
    let out = Command::new(bin)
        .args(args)
        .output()
        .map_err(|e| format!("failed to execute Pure-Taut `taut-kernel` (`{}`): {}", bin.display(), e))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        return Err(format!(
            "Pure-Taut `taut-kernel {:?}` exited with {}: {}{}",
            args,
            out.status,
            stderr.trim(),
            if stdout.trim().is_empty() {
                String::new()
            } else {
                format!(" | {}", stdout.trim())
            }
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

pub(crate) struct TrustReportOutputs {
    pub(crate) table: String,
    pub(crate) json: String,
}

/// Computes the 3D Trust-Cone Health Receipt via Pure-Taut `packages/taut-kernel/trust_report.taut`.
pub(crate) fn run_trust_report_via_pure_taut(
    prog: &Program,
    report: &CheckReport,
    opts: &TrustReportOptions,
) -> Result<TrustReportOutputs, String> {
    let raw = extract_trust_cone_raw(prog, report, opts);
    let raw_json = raw.to_json_string();
    let tmp = TempFileGuard::write("trust_raw", "json", &raw_json)?;
    let bin = ensure_pure_tool_bin("taut-kernel", "TAUT_KERNEL_BIN")?;
    let p_str = tmp.path().to_string_lossy().to_string();
    let table = run_kernel_tool(&bin, &["trust-report", &p_str])?;
    let json = run_kernel_tool(&bin, &["trust-report", &p_str, "--json"])?;
    Ok(TrustReportOutputs { table, json })
}

struct GeneratedMutant {
    file: String,
    fn_name: String,
    line: usize,
    op: String,
    original: String,
    mutated: String,
    mutated_source: String,
}

fn decode_generated_mutants(raw_json: &str) -> Result<Vec<GeneratedMutant>, String> {
    let val: serde_json::Value =
        serde_json::from_str(raw_json).map_err(|e| format!("invalid JSON: {}", e))?;
    let arr = val
        .get("mutants")
        .and_then(|v| v.as_array())
        .ok_or_else(|| "missing `mutants` array".to_string())?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let get_s = |k: &str| {
            item.get(k)
                .and_then(|v| v.as_str())
                .unwrap_or_default()
                .to_string()
        };
        out.push(GeneratedMutant {
            file: get_s("file"),
            fn_name: get_s("fn_name"),
            line: item.get("line").and_then(|v| v.as_u64()).unwrap_or(1) as usize,
            op: get_s("op"),
            original: get_s("original"),
            mutated: get_s("mutated"),
            mutated_source: get_s("mutated_source"),
        });
    }
    Ok(out)
}

pub(crate) struct SpecMutateOutputs {
    pub(crate) table: String,
    pub(crate) json: String,
    pub(crate) score_pct_tenths: usize,
    pub(crate) killed: usize,
    pub(crate) survived: usize,
    pub(crate) has_weak_specs: bool,
}

fn is_test_source_path(p: &str) -> bool {
    let norm = p.replace('\\', "/");
    let fname = norm.rsplit('/').next().unwrap_or(&norm);
    fname.ends_with("_test.taut") || fname.ends_with("_test.taut.md")
}

/// Runs S1 Specification Mutation Testing (`--spec-mutate`):
///   1. Generates deterministic mutants for every `ensures`-bearing function via Pure-Taut
///      `packages/taut-kernel/spec_mutate.taut` (`spec-mutate-gen`);
///   2. Verifies each mutant in-memory via `load_package_with_overlays` + `bypass_fn_cache: true`;
///   3. Scores & formats killed vs survived contracts via Pure-Taut `taut-kernel spec-mutate-score`.
pub(crate) fn run_spec_mutate_via_pure_taut(
    target_file: &str,
    prog: &Program,
    include_std: bool,
    include_tests: bool,
) -> Result<SpecMutateOutputs, String> {
    let bin = ensure_pure_tool_bin("taut-kernel", "TAUT_KERNEL_BIN")?;

    let mut candidate_files: Vec<PathBuf> = Vec::new();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    for src in &prog.source_files {
        if src.is_empty() || src == "<input>" {
            continue;
        }
        if !include_std && taut_verify::canonical_std_rel_path(src).is_some() {
            continue;
        }
        if !include_tests && is_test_source_path(src) {
            continue;
        }
        let pb = PathBuf::from(src);
        if pb.is_file() {
            let canon = fs::canonicalize(&pb).unwrap_or(pb);
            if seen.insert(canon.clone()) {
                candidate_files.push(canon);
            }
        }
    }
    if candidate_files.is_empty() {
        let p = PathBuf::from(target_file);
        if p.is_file() {
            candidate_files.push(fs::canonicalize(&p).unwrap_or(p));
        }
    }

    let load_mode = if include_tests {
        taut_pkg::LoadMode::Test
    } else {
        taut_pkg::LoadMode::Production
    };
    let target_path = Path::new(target_file);
    let mut outcome_entries: Vec<serde_json::Value> = Vec::new();
    let mut next_id = 1usize;

    for src_path in &candidate_files {
        let src_str = src_path.to_string_lossy().to_string();
        let display_name = src_path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(&src_str)
            .to_string();
        let gen_json = run_kernel_tool(
            &bin,
            &["spec-mutate-gen", &src_str, "--file", &display_name],
        )?;
        let mutants = decode_generated_mutants(&gen_json).map_err(|e| {
            format!(
                "failed to decode `taut-kernel spec-mutate-gen` output for `{}`: {}",
                display_name, e
            )
        })?;

        for m in mutants {
            let mut overlays = BTreeMap::new();
            overlays.insert(src_path.clone(), m.mutated_source);
            taut_pkg::clear_parsed_ast_cache();
            let loaded = taut_pkg::load_package_with_overlays(
                target_path,
                load_mode,
                &BTreeMap::new(),
                &overlays,
            );
            taut_pkg::clear_parsed_ast_cache();

            let (verdict, detail) = match loaded {
                Err(parse_err) => ("parse_error", format!("parse/load error: {}", parse_err)),
                Ok(mut_prog) => {
                    let mut cfg = CheckConfig::for_cli();
                    cfg.bypass_fn_cache = true;
                    let rep = check_program_with_config(&mut_prog, cfg);
                    if !rep.ok {
                        let first_diag = rep
                            .diagnostics
                            .first()
                            .map(|d| format!("[{}] {}", d.code, d.message))
                            .unwrap_or_else(|| "verifier rejected mutant".to_string());
                        ("killed", first_diag)
                    } else {
                        (
                            "survived",
                            "verifier accepted mutated body — weak/under-specified ensures"
                                .to_string(),
                        )
                    }
                }
            };

            outcome_entries.push(serde_json::json!({
                "id": next_id,
                "file": m.file,
                "fn_name": m.fn_name,
                "line": m.line,
                "op": m.op,
                "original": m.original,
                "mutated": m.mutated,
                "verdict": verdict,
                "detail": detail,
            }));
            next_id += 1;
        }
    }

    let outcomes_payload = serde_json::json!({
        "target": target_file,
        "outcomes": outcome_entries,
    })
    .to_string();
    let tmp = TempFileGuard::write("spec_mutate_outcomes", "json", &outcomes_payload)?;
    let p_str = tmp.path().to_string_lossy().to_string();
    let table = run_kernel_tool(&bin, &["spec-mutate-score", &p_str])?;
    let json = run_kernel_tool(&bin, &["spec-mutate-score", &p_str, "--json"])?;

    let parsed: serde_json::Value = serde_json::from_str(&json).unwrap_or_default();
    let score_pct_tenths = parsed
        .get("score_pct_tenths")
        .and_then(|v| v.as_u64())
        .unwrap_or(1000) as usize;
    let killed = parsed
        .get("killed")
        .and_then(|v| v.as_u64())
        .unwrap_or(0) as usize;
    let survived = parsed
        .get("survived")
        .and_then(|v| v.as_u64())
        .unwrap_or(0) as usize;
    let has_weak_specs = parsed
        .get("has_weak_specs")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);

    Ok(SpecMutateOutputs {
        table,
        json,
        score_pct_tenths,
        killed,
        survived,
        has_weak_specs,
    })
}

/// Runs S5 Automatic Symbolic Harness Verification (`--autoharness`).
pub(crate) fn run_autoharness_cli(prog: &Program, opts: &AutoharnessOptions) -> AutoharnessReport {
    run_autoharness(prog, opts)
}

pub(crate) struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub(crate) fn create(prefix: &str) -> Result<Self, String> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "taut_{}_{}_{}_{}",
            prefix,
            std::process::id(),
            nanos,
            seq,
        ));
        fs::create_dir_all(&path)
            .map_err(|e| format!("failed to create temp dir `{}`: {}", path.display(), e))?;
        Ok(Self(path))
    }

    pub(crate) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Debug, Clone)]
pub(crate) struct ParanoidAuditSummary {
    pub(crate) kernel_total: usize,
    pub(crate) kernel_verified: usize,
    pub(crate) dep_total: usize,
    pub(crate) dep_verified: usize,
    pub(crate) dep_theorems: usize,
}

impl ParanoidAuditSummary {
    pub(crate) fn render_line(&self) -> String {
        if self.dep_total > 0 {
            format!(
                "Paranoid Dual-Kernel Audit: PASS (Rust `taut-kernel-v1` == Pure-Taut `taut-kernel`: {}/{} kernel cert(s), {}/{} dep cert(s) [{} theorem(s)])",
                self.kernel_verified,
                self.kernel_total,
                self.dep_verified,
                self.dep_total,
                self.dep_theorems,
            )
        } else {
            format!(
                "Paranoid Dual-Kernel Audit: PASS (Rust `taut-kernel-v1` == Pure-Taut `taut-kernel`: {}/{} kernel cert(s), {}/{} dep cert(s))",
                self.kernel_verified, self.kernel_total, self.dep_verified, self.dep_total
            )
        }
    }

    pub(crate) fn to_receipt(&self) -> taut_verify::ParanoidAuditReceipt {
        taut_verify::ParanoidAuditReceipt {
            ok: true,
            kernel_total: self.kernel_total,
            kernel_verified: self.kernel_verified,
            dep_total: self.dep_total,
            dep_verified: self.dep_verified,
            dep_theorems: self.dep_theorems,
        }
    }

    pub(crate) fn to_json_value(&self) -> serde_json::Value {
        serde_json::json!({
            "ok": true,
            "rust_kernel": "taut-kernel-v1",
            "pure_taut_kernel": "packages/taut-kernel",
            "kernel_total": self.kernel_total,
            "kernel_verified": self.kernel_verified,
            "dep_total": self.dep_total,
            "dep_verified": self.dep_verified,
            "dep_theorems": self.dep_theorems,
        })
    }
}

fn verify_bundle_with_pure_taut_kernel(
    bin: &Path,
    bundle_path: &Path,
    expected_total: usize,
    expected_verified: usize,
    label: &str,
) -> Result<(), String> {
    let p_str = bundle_path.to_string_lossy().to_string();
    let stdout = run_kernel_tool(bin, &["verify", &p_str, "--json"]).map_err(|e| {
        format!(
            "paranoid dual-kernel disagreement on {} (`{}`): Pure-Taut `taut-kernel` rejected bundle accepted by Rust kernel: {}",
            label,
            bundle_path.display(),
            e
        )
    })?;
    let val: serde_json::Value = serde_json::from_str(&stdout).map_err(|e| {
        format!(
            "paranoid audit failed to parse Pure-Taut `taut-kernel --json` output for {}: {} (raw: {})",
            label,
            e,
            stdout.trim()
        )
    })?;
    let ok = val.get("ok").and_then(|v| v.as_bool()).unwrap_or(false);
    let total = val.get("total").and_then(|v| v.as_u64()).unwrap_or(usize::MAX as u64) as usize;
    let verified = val
        .get("verified")
        .and_then(|v| v.as_u64())
        .unwrap_or(usize::MAX as u64) as usize;
    if !ok || total != expected_total || verified != expected_verified {
        return Err(format!(
            "paranoid dual-kernel disagreement on {}: Rust verified {}/{} vs Pure-Taut ok={} {}/{} (error: {})",
            label,
            expected_verified,
            expected_total,
            ok,
            verified,
            total,
            val.get("error").and_then(|v| v.as_str()).unwrap_or("")
        ));
    }
    Ok(())
}

/// Runs S3 `--paranoid` Dual-Kernel Cross-Check on a proof directory:
/// independently verifies every `kernel_proofs.json` and `dep_kernel_proofs.json` bundle
/// through BOTH the Rust `taut-prove::proof_kernel` / `dep_kernel` AND the Pure-Taut
/// `packages/taut-kernel/` reference kernel, failing closed on ANY rejection or count mismatch!
pub(crate) fn run_paranoid_dual_kernel_audit_dir(dir: &Path) -> Result<ParanoidAuditSummary, String> {
    let kp_path = dir.join("kernel_proofs.json");
    let dp_path = dir.join("dep_kernel_proofs.json");
    let has_kp = kp_path.is_file();
    let has_dp = dp_path.is_file();
    if !has_kp && !has_dp {
        return Err(format!(
            "paranoid audit: neither `kernel_proofs.json` nor `dep_kernel_proofs.json` found in `{}`",
            dir.display()
        ));
    }

    let mut summary = ParanoidAuditSummary {
        kernel_total: 0,
        kernel_verified: 0,
        dep_total: 0,
        dep_verified: 0,
        dep_theorems: 0,
    };
    let mut pure_bin: Option<PathBuf> = None;

    if has_kp {
        let rust_rep = taut_verify::verify_proof_certificates_dir(dir, "kernel")?;
        if !rust_rep.ok {
            return Err(format!(
                "paranoid audit: Rust `taut-kernel-v1` rejected `kernel_proofs.json` ({}/{} verified): {}",
                rust_rep.verified,
                rust_rep.total,
                rust_rep.failed.join("; ")
            ));
        }
        summary.kernel_total = rust_rep.total;
        summary.kernel_verified = rust_rep.verified;
        if rust_rep.total > 0 {
            let bin = match &pure_bin {
                Some(b) => b.clone(),
                None => {
                    let b = ensure_pure_tool_bin("taut-kernel", "TAUT_KERNEL_BIN")?;
                    pure_bin = Some(b.clone());
                    b
                }
            };
            verify_bundle_with_pure_taut_kernel(
                &bin,
                &kp_path,
                rust_rep.total,
                rust_rep.verified,
                "kernel_proofs.json",
            )?;
        }
    }

    if has_dp {
        let rust_dep = taut_verify::verify_proof_certificates_dir(dir, "dep-kernel")?;
        if !rust_dep.ok {
            return Err(format!(
                "paranoid audit: Rust `dep-kernel` rejected `dep_kernel_proofs.json` ({}/{} verified): {}",
                rust_dep.verified,
                rust_dep.total,
                rust_dep.failed.join("; ")
            ));
        }
        summary.dep_total = rust_dep.total;
        summary.dep_verified = rust_dep.verified;
        if let Ok(raw_dp) = std::fs::read_to_string(&dp_path)
            && let Ok(bundle) =
                serde_json::from_str::<taut_verify::dep_kernel::DepKernelCertBundle>(&raw_dp)
        {
            summary.dep_theorems = bundle
                .decls
                .iter()
                .filter(|d| {
                    matches!(
                        d,
                        taut_verify::dep_kernel::KernelDecl::Def(def) if def.is_theorem
                    )
                })
                .count();
        }
        if rust_dep.total > 0 {
            let bin = match pure_bin.as_ref() {
                Some(b) => b.clone(),
                None => ensure_pure_tool_bin("taut-kernel", "TAUT_KERNEL_BIN")?,
            };
            verify_bundle_with_pure_taut_kernel(
                &bin,
                &dp_path,
                rust_dep.total,
                rust_dep.verified,
                "dep_kernel_proofs.json",
            )?;
        }
    }

    Ok(summary)
}

/// Audits standalone `--lean <file.lean>` files via native `taut-lean` (and optional official
/// `lean` cross-check), returning `(all_ok, optional_pins_report)`.
pub(crate) fn run_standalone_taut_lean_audit(
    lean_files: &[PathBuf],
    strict_zero: bool,
    cross_check_lean: bool,
    root_dir: Option<&PathBuf>,
    scan_paths: &[PathBuf],
    strict_wired: bool,
) -> Result<(bool, Option<taut_verify::pins::PinsAuditReport>), String> {
    let mut ok = true;
    for lf in lean_files {
        let t0 = std::time::Instant::now();
        match taut_verify::verify_standalone_lean_file_with_taut_lean(lf, &[], strict_zero) {
            Ok(res) => {
                println!(
                    "Taut Native `taut-lean` Auditor (`{}`): PASS (mode={}, decls={}, thms={}, axioms={:?}, {:.1}ms)",
                    lf.display(),
                    res.mode,
                    res.decls,
                    res.thms,
                    res.transitive_axioms,
                    t0.elapsed().as_secs_f64() * 1000.0
                );
            }
            Err(e) => {
                eprintln!("  FAILED `{}` (`taut-lean`): {}", lf.display(), e);
                ok = false;
            }
        }
    }
    let mut pins_report = None;
    if cross_check_lean {
        let rdir = root_dir.cloned().unwrap_or_else(|| {
            std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
        });
        let opts = taut_verify::pins::PinsAuditOptions {
            pins_file: rdir.join("verify/pins.txt"),
            root_dir: rdir,
            scan_paths: scan_paths.to_vec(),
            update_pins: false,
            lean_files: lean_files.to_vec(),
            run_lean: true,
            strict_wired,
        };
        let rep = taut_verify::pins::run_pins_audit(&opts)?;
        println!(
            "Taut Cross-Check Lean 4 Kernel Auditor: {} ({} Lean 4 file(s) audited)",
            if rep.ok { "PASS" } else { "FAIL" },
            rep.lean4_audits.len()
        );
        for e in &rep.errors {
            eprintln!("  {}", e);
        }
        if !rep.ok {
            ok = false;
        }
        pins_report = Some(rep);
    }
    Ok((ok, pins_report))
}
