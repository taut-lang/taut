//! Fail-closed Lean 4 certificate and live-kernel auditor (`taut verify-proofs --solver lean4`).
//!
//! Strips Lean 4 comments (`-- ...` and nested `/- ... -/`), verifies SHA-256 manifest integrity
//! and forbidden-token absence, and (when `lean` is available or `require_kernel == true`)
//! elaborates every manifest theorem against its exact signature and audits `#print axioms`!

use super::*;

/// Strips Lean 4 line comments (`-- ...`) and arbitrarily nested block comments
/// (`/- ... /- ... -/ ... -/`) while preserving string literals (`"..."`) and newlines.
pub(super) fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;
    while i < n {
        if block_depth > 0 {
            if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                out.push_str("  ");
                i += 2;
            } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                out.push_str("  ");
                i += 2;
            } else if bytes[i] == b'\n' {
                out.push('\n');
                i += 1;
            } else {
                // Skip UTF-8 char cleanly without splitting multi-byte sequences
                let ch_len = src[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
                out.push(' ');
                i += ch_len;
            }
            continue;
        }
        if in_string {
            if bytes[i] == b'\\' && i + 1 < n {
                let ch_len = src[i + 1..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
                out.push_str(&src[i..i + 1 + ch_len]);
                i += 1 + ch_len;
                continue;
            }
            if bytes[i] == b'"' {
                in_string = false;
                out.push('"');
                i += 1;
                continue;
            }
            let ch_len = src[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
            out.push_str(&src[i..i + ch_len]);
            i += ch_len;
            continue;
        }
        if bytes[i] == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
        } else if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            out.push_str("  ");
            i += 2;
        } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < n && bytes[i] != b'\n' {
                let ch_len = src[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
                i += ch_len;
            }
        } else {
            let ch_len = src[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
            out.push_str(&src[i..i + ch_len]);
            i += ch_len;
        }
    }
    out
}

/// Converts a manifest `obl.lean_statement` (`theorem <name> [binders...] : <prop>`) into its
/// standalone Lean 4 proposition type (`∀ [binders...], <prop>` or `<prop>`) for live kernel
/// elaboration checking.
fn statement_to_lean_prop_type(lean_statement: &str, expected_thm_name: &str) -> Option<String> {
    let s = lean_statement.trim();
    let rest = s.strip_prefix("theorem")?;
    if !rest.starts_with(char::is_whitespace) {
        return None;
    }
    let rest = rest.trim_start();
    let after_name = rest.strip_prefix(expected_thm_name)?;
    if !after_name.is_empty()
        && !after_name.starts_with(char::is_whitespace)
        && !after_name.starts_with(':')
    {
        return None;
    }
    // Find the top-level `:` separating binders from the theorem's proposition type.
    let mut depth = 0usize;
    let mut in_str = false;
    let mut esc = false;
    let mut colon_idx = None;
    for (idx, ch) in after_name.char_indices() {
        if in_str {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ':' if depth == 0 => {
                colon_idx = Some(idx);
                break;
            }
            _ => {}
        }
    }
    let cidx = colon_idx?;
    let binders = after_name[..cidx].trim();
    let prop = after_name[cidx + 1..].trim();
    if prop.is_empty() {
        return None;
    }
    if binders.is_empty() {
        Some(prop.to_string())
    } else {
        Some(format!("∀ {}, {}", binders, prop))
    }
}

pub(super) fn contains_unsound_lean_token(src: &str) -> Option<&'static str> {
    const FORBIDDEN: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "implemented_by",
        "extern",
        "native_decide",
    ];
    let stripped = strip_lean_comments(src);
    for line in stripped.lines() {
        let mut word = String::new();
        for ch in line.chars() {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                word.push(ch);
            } else if !word.is_empty() {
                if let Some(&bad) = FORBIDDEN.iter().find(|&&f| f == word.as_str()) {
                    return Some(bad);
                }
                word.clear();
            }
        }
        if !word.is_empty()
            && let Some(&bad) = FORBIDDEN.iter().find(|&&f| f == word.as_str())
        {
            return Some(bad);
        }
    }
    None
}

/// Fail-closed auditor for exported Lean 4 proof directories (`taut verify-proofs <dir> --solver lean4`).
///
/// Runs static integrity/soundness checks (manifest SHA-256, theorem-statement match, forbidden
/// unsound tokens) and invokes the Lean 4 kernel (`lean`) when available. Any non-`NotFound`
/// kernel launch error (permission denied, exec format, I/O error) fails closed immediately; pass
/// `require_kernel = true` (via `verify_lean4_certificates_dir_with_opts` or `--require-lean-kernel`
/// / `--solver lean4-kernel`) to fail closed even when `lean` is absent from `PATH`.
pub fn verify_lean4_certificates_dir(dir: &Path) -> Result<ProofAuditReport, String> {
    verify_lean4_certificates_dir_with_opts(dir, false)
}

/// Fail-closed Lean 4 certificate auditor with explicit `require_kernel` control.
/// When `require_kernel == true`, missing or unlaunchable `lean` binary ALWAYS returns `Err`
/// instead of falling back to `lean4-static-auditor`.
pub fn verify_lean4_certificates_dir_with_opts(
    dir: &Path,
    require_kernel: bool,
) -> Result<ProofAuditReport, String> {
    let lean_bin = std::env::var_os("TAUT_LEAN_BIN")
        .unwrap_or_else(|| std::ffi::OsString::from("lean"));
    verify_lean4_certificates_dir_inner(dir, require_kernel, &lean_bin)
}

pub(super) fn verify_lean4_certificates_dir_inner(
    dir: &Path,
    require_kernel: bool,
    lean_bin: &std::ffi::OsStr,
) -> Result<ProofAuditReport, String> {
    let manifest_path = dir.join("lean4_manifest.json");
    let raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("failed to read `{}`: {}", manifest_path.display(), e))?;
    let manifest: Lean4Manifest = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid lean4_manifest.json: {}", e))?;
    if manifest.format != LEAN4_BRIDGE_FORMAT {
        return Err(format!(
            "unsupported lean4 manifest format `{}` (expected `{}`)",
            manifest.format, LEAN4_BRIDGE_FORMAT
        ));
    }

    let total = manifest.obligations.len();
    let mut verified = 0usize;
    let mut failed: Vec<String> = Vec::new();

    let certs_path = dir.join("lean4_certs.json");
    if certs_path.is_file() {
        let craw = fs::read_to_string(&certs_path)
            .map_err(|e| format!("failed to read `{}`: {}", certs_path.display(), e))?;
        let bundle: Lean4CertBundle = serde_json::from_str(&craw)
            .map_err(|e| format!("invalid lean4_certs.json: {}", e))?;
        if bundle.format != LEAN4_BRIDGE_FORMAT {
            return Err(format!(
                "unsupported lean4 cert bundle format `{}`",
                bundle.format
            ));
        }
        let cert_map: BTreeMap<&str, &Lean4ProofCert> = bundle
            .certs
            .iter()
            .map(|c| (c.obligation_id.as_str(), c))
            .collect();

        for obl in &manifest.obligations {
            let expected_stmt_sha = sha256_hex(&obl.lean_statement);
            if expected_stmt_sha != obl.statement_sha256 {
                failed.push(format!(
                    "{}: manifest statement_sha256 tampered",
                    obl.obligation_id
                ));
                continue;
            }
            let Some(cert) = cert_map.get(obl.obligation_id.as_str()) else {
                failed.push(format!(
                    "{}: missing Lean 4 proof certificate",
                    obl.obligation_id
                ));
                continue;
            };
            if cert.lean_theorem_name != obl.lean_theorem_name {
                failed.push(format!(
                    "{}: theorem name mismatch (`{}` != `{}`)",
                    obl.obligation_id, cert.lean_theorem_name, obl.lean_theorem_name
                ));
                continue;
            }
            if cert.statement_sha256 != obl.statement_sha256 {
                failed.push(format!(
                    "{}: certificate statement_sha256 mismatch (stale or tampered theorem)",
                    obl.obligation_id
                ));
                continue;
            }
            let expected_proof_sha = compute_lean4_proof_sha256(
                &cert.obligation_id,
                &cert.lean_theorem_name,
                &cert.statement_sha256,
                &cert.proof_script,
            );
            if cert.proof_sha256 != expected_proof_sha {
                failed.push(format!(
                    "{}: certificate proof_sha256 integrity mismatch",
                    obl.obligation_id
                ));
                continue;
            }
            if cert.proof_script.trim().is_empty() {
                failed.push(format!(
                    "{}: empty Lean 4 proof script",
                    obl.obligation_id
                ));
                continue;
            }
            if let Some(bad) = contains_unsound_lean_token(&cert.proof_script) {
                failed.push(format!(
                    "{}: unsound Lean 4 token `{}` forbidden in verified certificate",
                    obl.obligation_id, bad
                ));
                continue;
            }
            verified += 1;
        }
        if require_kernel {
            return Err(
                "`--require-lean-kernel` requires Lean 4 kernel execution of the `.lean` spec, not static `lean4_certs.json` audit alone"
                    .to_string(),
            );
        }
        return Ok(ProofAuditReport {
            solver: "lean4-cert-auditor".to_string(),
            total,
            verified,
            failed: failed.clone(),
            ok: failed.is_empty(),
        });
    }

    let spec_path = dir.join(&manifest.spec_file);
    let lean_src = fs::read_to_string(&spec_path)
        .map_err(|e| format!("failed to read `{}`: {}", spec_path.display(), e))?;
    let lean_no_comments = strip_lean_comments(&lean_src);
    if let Some(bad) = contains_unsound_lean_token(&lean_no_comments) {
        failed.push(format!(
            "{}: contains forbidden incomplete/unsound Lean 4 token `{}`",
            manifest.spec_file, bad
        ));
    }
    let mut expected_kernel_checks: Vec<(String, String, String)> = Vec::new();
    let has_module_ns = !manifest.module_name.is_empty()
        && lean_no_comments.contains(&format!("namespace {}", manifest.module_name));
    for obl in &manifest.obligations {
        let expected_stmt_sha = sha256_hex(&obl.lean_statement);
        if expected_stmt_sha != obl.statement_sha256 {
            failed.push(format!(
                "{}: manifest statement_sha256 tampered",
                obl.obligation_id
            ));
            continue;
        }
        if !lean_no_comments.contains(&obl.lean_statement) {
            failed.push(format!(
                "{}: theorem statement missing, commented out, or modified in `{}`",
                obl.obligation_id, manifest.spec_file
            ));
            continue;
        }
        let Some(prop_ty) = statement_to_lean_prop_type(&obl.lean_statement, &obl.lean_theorem_name)
        else {
            failed.push(format!(
                "{}: unparseable Lean 4 theorem signature `{}`",
                obl.obligation_id, obl.lean_statement
            ));
            continue;
        };
        let thm_ref = if has_module_ns {
            format!("{}.{}", manifest.module_name, obl.lean_theorem_name)
        } else {
            obl.lean_theorem_name.clone()
        };
        expected_kernel_checks.push((obl.obligation_id.clone(), thm_ref, prop_ty));
        if failed.is_empty() {
            verified += 1;
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    let mut solver_name = "lean4-static-auditor".to_string();
    #[cfg(target_arch = "wasm32")]
    let solver_name = {
        if require_kernel {
            return Err(
                "Lean 4 kernel verification (`--require-lean-kernel`) is unavailable on wasm32"
                    .to_string(),
            );
        }
        "lean4-static-auditor".to_string()
    };

    #[cfg(not(target_arch = "wasm32"))]
    if failed.is_empty() && (total > 0 || require_kernel) {
        static AUDIT_TMP_COUNTER: std::sync::atomic::AtomicU64 =
            std::sync::atomic::AtomicU64::new(0);
        struct TempFileGuard(std::path::PathBuf);
        impl Drop for TempFileGuard {
            fn drop(&mut self) {
                let _ = fs::remove_file(&self.0);
            }
        }
        // Build a verification wrapper appending live elaborated type assertions + `#print axioms`
        // for every manifest obligation so commented-out, weakened, or axiom-polluted theorems fail
        // inside the Lean 4 kernel itself!
        let mut audit_lean = String::with_capacity(lean_src.len() + 1024);
        audit_lean.push_str(&lean_src);
        if !audit_lean.ends_with('\n') {
            audit_lean.push('\n');
        }
        if !expected_kernel_checks.is_empty() {
            audit_lean.push_str("\nnamespace __TautLean4KernelAudit\n");
            audit_lean.push_str("set_option linter.unusedVariables false\n");
            if has_module_ns {
                audit_lean.push_str(&format!("open {}\n", manifest.module_name));
            }
            for (i, (_obl_id, thm_ref, prop_ty)) in expected_kernel_checks.iter().enumerate() {
                audit_lean.push_str(&format!(
                    "private theorem __audit_obl_{} : ({}) := @{}\n#print axioms {}\n",
                    i, prop_ty, thm_ref, thm_ref
                ));
            }
            audit_lean.push_str("end __TautLean4KernelAudit\n");
        }
        let seq = AUDIT_TMP_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let tmp_audit_path = std::env::temp_dir().join(format!(
            "taut_lean4_audit_{}_{}.lean",
            std::process::id(),
            seq
        ));
        fs::write(&tmp_audit_path, &audit_lean).map_err(|e| {
            format!(
                "failed to write temporary Lean 4 kernel audit file `{}`: {}",
                tmp_audit_path.display(),
                e
            )
        })?;
        let _guard = TempFileGuard(tmp_audit_path.clone());

        match std::process::Command::new(lean_bin)
            .arg(&tmp_audit_path)
            .output()
        {
            Ok(out) => {
                solver_name = "lean4-kernel".to_string();
                let stdout = String::from_utf8_lossy(&out.stdout);
                let stderr = String::from_utf8_lossy(&out.stderr);
                if !out.status.success() {
                    verified = 0;
                    failed.push(format!(
                        "lean4 kernel rejected `{}`:\nstdout:\n{}\nstderr:\n{}",
                        manifest.spec_file, stdout, stderr
                    ));
                } else if !expected_kernel_checks.is_empty() {
                    // Validate `#print axioms` output for EVERY expected obligation theorem!
                    // Note: Lean 4 pretty-prints long axiom lists across multiple lines
                    // (`'<thm>' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]`).
                    const ALLOWED_AXIOMS: &[&str] =
                        &["propext", "Classical.choice", "Quot.sound"];
                    let mut clean_thms: BTreeSet<String> = BTreeSet::new();
                    let mut normalized_lines: Vec<String> = Vec::new();
                    for raw_line in stdout.lines() {
                        let trimmed = raw_line.trim();
                        if trimmed.starts_with('\'') || normalized_lines.is_empty() {
                            normalized_lines.push(trimmed.to_string());
                        } else if let Some(last) = normalized_lines.last_mut()
                            && last.contains("depends on axioms: [")
                            && !last.contains(']')
                        {
                            last.push(' ');
                            last.push_str(trimmed);
                        } else {
                            normalized_lines.push(trimmed.to_string());
                        }
                    }
                    for trimmed in &normalized_lines {
                        if let Some(rest) = trimmed.strip_prefix('\'')
                            && let Some(end_q) = rest.find('\'')
                        {
                            let thm = &rest[..end_q];
                            let tail = rest[end_q + 1..].trim();
                            if tail == "does not depend on any axioms" {
                                clean_thms.insert(thm.to_string());
                            } else if let Some(ax_body) = tail
                                .strip_prefix("depends on axioms: [")
                                .and_then(|s| s.strip_suffix(']'))
                            {
                                let bad_axioms: Vec<&str> = ax_body
                                    .split(',')
                                    .map(|a| a.trim())
                                    .filter(|a| !a.is_empty() && !ALLOWED_AXIOMS.contains(a))
                                    .collect();
                                if bad_axioms.is_empty() {
                                    clean_thms.insert(thm.to_string());
                                } else {
                                    failed.push(format!(
                                        "lean4 kernel axiom audit rejected `{}`: forbidden axiom(s) [{}]",
                                        thm,
                                        bad_axioms.join(", ")
                                    ));
                                }
                            }
                        }
                    }
                    for (obl_id, thm_ref, _) in &expected_kernel_checks {
                        if !clean_thms.contains(thm_ref) {
                            failed.push(format!(
                                "{}: lean4 kernel `#print axioms` did not certify `{}`",
                                obl_id, thm_ref
                            ));
                        }
                    }
                    if !failed.is_empty() {
                        verified = 0;
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && !require_kernel => {
                // `lean` is absent from PATH and caller did not require kernel replay;
                // explicitly label as `lean4-static-auditor` (never `lean4-kernel`).
            }
            Err(e) => {
                // Fail closed on any non-NotFound kernel launch error (permission denied,
                // exec format error, broken shim, I/O error) OR whenever `require_kernel` is set.
                return Err(format!(
                    "failed to launch Lean 4 kernel (`{}`) for `{}`: {}",
                    lean_bin.to_string_lossy(),
                    manifest.spec_file,
                    e
                ));
            }
        }
    }

    Ok(ProofAuditReport {
        solver: solver_name,
        total,
        verified,
        failed: failed.clone(),
        ok: failed.is_empty(),
    })
}
