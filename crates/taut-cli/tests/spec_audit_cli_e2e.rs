use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn temp_taut_file(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("taut_spec_audit_cli_{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    fs::write(&path, src).unwrap();
    path
}

#[test]
fn cli_check_help_lists_audit_specs() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let out = Command::new(taut_bin)
        .args(["check", "--help"])
        .output()
        .expect("run taut check --help");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("--audit-specs"),
        "expected `--audit-specs` in `taut check --help`, got:\n{}",
        stdout
    );
    assert!(
        stdout.contains("--strict"),
        "expected `--strict` in `taut check --help`, got:\n{}",
        stdout
    );
}

#[test]
fn cli_unique_result_enforced_by_default_and_audited_with_table_and_json() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let weak_rr = temp_taut_file(
        "round_robin_weak.taut",
        r#"
import std.verify

@verify.unique_result
pub fn pick_slot_weak(start Int, k Int, n Int) Int
    requires n > 0 && start >= 0 && k >= 0
    ensures 0 <= result && result < n
{
    0
}

@verify.unique_result
pub fn pick_slot_pinned(start Int, k Int, n Int) Int
    requires n > 0 && start >= 0 && k >= 0
    ensures 0 <= result && result < n
    ensures result == (start + k) % n
{
    (start + k) % n
}
"#,
    );

    // 1. Plain `taut check` MUST enforce `@verify.unique_result` without `--audit-specs`.
    let plain = Command::new(taut_bin)
        .args(["check", weak_rr.to_str().unwrap()])
        .output()
        .expect("run plain taut check");
    assert!(!plain.status.success(), "weak `@verify.unique_result` must fail plain `taut check`");
    let combined_plain = format!(
        "{}\n{}",
        String::from_utf8_lossy(&plain.stdout),
        String::from_utf8_lossy(&plain.stderr)
    );
    assert!(
        combined_plain.contains("E0461"),
        "expected E0461 in plain `taut check`, got:\n{}",
        combined_plain
    );
    assert!(
        combined_plain.contains("result_a") && combined_plain.contains("result_b"),
        "expected concrete 2-output counterexample in plain `taut check`, got:\n{}",
        combined_plain
    );

    // 2. `taut check --audit-specs` prints summary table with exact category labels.
    let audit = Command::new(taut_bin)
        .args(["check", "--audit-specs", weak_rr.to_str().unwrap()])
        .output()
        .expect("run taut check --audit-specs");
    assert!(!audit.status.success());
    let stdout = String::from_utf8_lossy(&audit.stdout);
    for label in [
        "=== Spec Sufficiency Audit",
        "unsat_preconditions",
        "unrealizable_postconditions",
        "non_unique_results",
        "redundant_clauses",
        "unreachable_branches",
        "unknown",
    ] {
        assert!(
            stdout.contains(label),
            "expected `{}` in `--audit-specs` output:\n{}",
            label,
            stdout
        );
    }

    // 3. `taut check --audit-specs --json` emits structured JSON under `spec_audit`.
    let json_out = Command::new(taut_bin)
        .args(["check", "--audit-specs", "--json", weak_rr.to_str().unwrap()])
        .output()
        .expect("run taut check --audit-specs --json");
    assert!(!json_out.status.success());
    let parsed: serde_json::Value =
        serde_json::from_slice(&json_out.stdout).expect("valid JSON output");
    let sa = &parsed["spec_audit"];
    assert_eq!(sa["schema_version"], 1);
    assert_eq!(sa["summary"]["non_unique_results"], 1);
    assert_eq!(sa["summary"]["unsat_preconditions"], 0);
    assert_eq!(sa["summary"]["unrealizable_postconditions"], 0);
    assert_eq!(sa["summary"]["unknown"], 0);
    let findings = sa["findings"].as_array().expect("findings array");
    assert!(
        findings.iter().any(|f| {
            f["fn_name"] == "pick_slot_weak"
                && f["kind"] == "non_unique_result"
                && f["counterexample"]["result_a"].is_string()
                && f["counterexample"]["result_b"].is_string()
        }),
        "expected pick_slot_weak counterexample in JSON findings: {}",
        sa
    );

    let _ = fs::remove_file(&weak_rr);
}

#[test]
fn cli_audit_specs_strict_gates_warnings_and_passes_clean_spec() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let warn_file = temp_taut_file(
        "audit_warnings.taut",
        r#"
pub fn redundant_and_dead(x UInt8) Int
    requires x >= 0
    ensures result >= 0
{
    if x > 10 {
        if x < 5 {
            return 99
        }
    }
    x.as(Int)
}
"#,
    );

    // Non-strict `--audit-specs` passes exit code 0 while reporting findings.
    let non_strict = Command::new(taut_bin)
        .args(["check", "--audit-specs", "--json", warn_file.to_str().unwrap()])
        .output()
        .expect("run --audit-specs");
    assert!(
        non_strict.status.success(),
        "non-strict `--audit-specs` should exit 0 for warning-only file: {}",
        String::from_utf8_lossy(&non_strict.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&non_strict.stdout).unwrap();
    assert_eq!(parsed["spec_audit"]["summary"]["redundant_clauses"], 1);
    assert_eq!(parsed["spec_audit"]["summary"]["unreachable_branches"], 1);

    // `--audit-specs --strict` MUST exit non-zero on warning findings.
    let strict = Command::new(taut_bin)
        .args(["check", "--audit-specs", "--strict", warn_file.to_str().unwrap()])
        .output()
        .expect("run --audit-specs --strict");
    assert!(
        !strict.status.success(),
        "`--audit-specs --strict` must fail when audit findings exist"
    );

    // Clean sharp spec passes `--audit-specs --strict` with exit code 0.
    let clean_file = temp_taut_file(
        "audit_clean.taut",
        r#"
import std.verify

@verify.unique_result
pub fn pick_slot_pinned(start Int, k Int, n Int) Int
    requires n > 0 && start >= 0 && k >= 0
    ensures result == (start + k) % n
{
    (start + k) % n
}
"#,
    );
    let clean_strict = Command::new(taut_bin)
        .args(["check", "--audit-specs", "--strict", clean_file.to_str().unwrap()])
        .output()
        .expect("run --audit-specs --strict on clean file");
    assert!(
        clean_strict.status.success(),
        "clean pinned spec should pass `--audit-specs --strict`, stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&clean_strict.stdout),
        String::from_utf8_lossy(&clean_strict.stderr)
    );

    let _ = fs::remove_file(&warn_file);
    let _ = fs::remove_file(&clean_file);
}
