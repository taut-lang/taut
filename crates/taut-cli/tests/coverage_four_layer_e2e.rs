use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn taut_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_taut"))
}

fn temp_test_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_cov_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_taut(args: &[&str], cwd: &Path) -> std::process::Output {
    Command::new(taut_bin())
        .current_dir(cwd)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .args(args)
        .output()
        .expect("spawn taut")
}

#[test]
fn test_four_backend_coverage_parity_mir_jit_aot_kova() {
    let dir = temp_test_dir("4backend");
    let src_path = dir.join("calc.taut");
    let src = r#"
pub fn evaluate(x Int, flag Bool) Int {
    ghost {
        let shadow = x + 100
    }
    if x > 0 && flag {
        var total = 0
        var i = 0
        while i < x {
            total = total + i
            i = i + 1
        }
        return total
    } else {
        match x {
            0 => 10,
            1 => 20,
            _ => 30,
        }
    }
}

pub fn unused_prod(a Int) Int {
    a * 2
}

@test
fn test_evaluate_paths() {
    assert evaluate(3, true) == 3
    assert evaluate(0, false) == 10
    assert evaluate(-2, true) == 30
}
"#;
    fs::write(&src_path, src).expect("write calc.taut");

    let mut backends = vec!["mir", "aot"];
    #[cfg(feature = "jit")]
    backends.push("jit");
    if taut_kova::is_kova_available() {
        backends.push("kova");
    }

    let mut baseline_json: Option<serde_json::Value> = None;
    let mut baseline_lcov: Option<String> = None;

    for b in &backends {
        let json_out = dir.join(format!("cov_{}.json", b));
        let lcov_out = dir.join(format!("cov_{}.info", b));
        let out = run_taut(
            &[
                "test",
                src_path.to_str().unwrap(),
                "--backend",
                b,
                "--coverage",
                "--coverage-format",
                "json",
                "--coverage-out",
                json_out.to_str().unwrap(),
                "--lcov-out",
                lcov_out.to_str().unwrap(),
            ],
            &dir,
        );
        assert!(
            out.status.success(),
            "backend={} failed:\nstdout:\n{}\nstderr:\n{}",
            b,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let jtxt = fs::read_to_string(&json_out).expect("read json");
        let jval: serde_json::Value = serde_json::from_str(&jtxt).expect("parse json");
        let lcov = fs::read_to_string(&lcov_out).expect("read lcov");

        // Verify pure Codecov-compatible LCOV records.
        assert!(lcov.contains("TN:"), "missing TN: in {}", b);
        assert!(lcov.contains("SF:"), "missing SF: in {}", b);
        assert!(lcov.contains("FN:"), "missing FN: in {}", b);
        assert!(lcov.contains("FNDA:3,evaluate"), "expected 3 hits on evaluate in {}:\n{}", b, lcov);
        assert!(lcov.contains("FNDA:0,unused_prod"), "expected 0 hits on unused_prod in {}:\n{}", b, lcov);
        assert!(!lcov.contains("test_evaluate_paths"), "@test wrapper leaked into LCOV in {}", b);
        assert!(lcov.contains("FNF:2\nFNH:1\n"), "unexpected FNF/FNH in {}:\n{}", b, lcov);
        assert!(lcov.contains("BRDA:"), "missing BRDA: in {}", b);
        assert!(lcov.contains("BRF:"), "missing BRF: in {}", b);
        assert!(lcov.contains("BRH:"), "missing BRH: in {}", b);
        assert!(lcov.contains("DA:"), "missing DA: in {}", b);
        assert!(lcov.contains("LF:"), "missing LF: in {}", b);
        assert!(lcov.contains("LH:"), "missing LH: in {}", b);
        assert!(lcov.contains("end_of_record\n"), "missing end_of_record in {}", b);
        // Zero ghost lines in DA (line 4 is `let shadow = x + 100`).
        assert!(!lcov.contains("\nDA:4,"), "ghost line 4 leaked into LCOV in {}", b);
        // Zero formal-proof pollution in LCOV.
        assert!(!lcov.contains("L0Fast") && !lcov.contains("Lean4") && !lcov.contains("Formal"));

        if let Some(ref base_j) = baseline_json {
            assert_eq!(
                &jval, base_j,
                "4-backend coverage JSON mismatch between baseline and `{}`",
                b
            );
        } else {
            baseline_json = Some(jval);
        }
        if let Some(ref base_l) = baseline_lcov {
            assert_eq!(
                &lcov, base_l,
                "4-backend LCOV mismatch between baseline and `{}`",
                b
            );
        } else {
            baseline_lcov = Some(lcov);
        }
    }

    // Fail-closed threshold gates on `taut test --coverage`:
    let fail_line = run_taut(
        &[
            "test",
            src_path.to_str().unwrap(),
            "--backend=mir",
            "--coverage",
            "--min-line",
            "99.5",
        ],
        &dir,
    );
    assert!(
        !fail_line.status.success(),
        "expected --min-line 99.5 to fail closed"
    );
    assert!(
        String::from_utf8_lossy(&fail_line.stderr).contains("--min-line"),
        "expected clear --min-line diagnostic"
    );

    let fail_branch = run_taut(
        &[
            "test",
            src_path.to_str().unwrap(),
            "--backend=mir",
            "--coverage",
            "--min-branch",
            "99.5",
        ],
        &dir,
    );
    assert!(
        !fail_branch.status.success(),
        "expected --min-branch 99.5 to fail closed"
    );

    let pass_gates = run_taut(
        &[
            "test",
            src_path.to_str().unwrap(),
            "--backend=mir",
            "--coverage",
            "--min-line",
            "50",
            "--min-branch",
            "50",
        ],
        &dir,
    );
    assert!(
        pass_gates.status.success(),
        "expected reasonable gates to pass: {}",
        String::from_utf8_lossy(&pass_gates.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_formal_coverage_d53_and_gates() {
    let dir = temp_test_dir("formal_d53");
    let src_path = dir.join("formal_mod.taut");
    let src = r#"
import std.verify

extern "C" fn ext_probe(x Int) Int

pub pure fn clamped_double(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 0 && result <= 200
{
    x + x
}

pub fn plain_inc(x Int) Int {
    x + 1
}

@verify.opaque
pub pure fn opaque_step(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    x + 1
}

pub fn raw_call(x Int) Int {
    unsafe {
        ext_probe(x)
    }
}
"#;
    fs::write(&src_path, src).expect("write formal_mod.taut");

    let json_out = dir.join("formal.json");
    let md_out = dir.join("formal.md");

    let out = run_taut(
        &[
            "check",
            src_path.to_str().unwrap(),
            "--formal-coverage",
            "--formal-coverage-format",
            "json",
            "--formal-coverage-out",
            json_out.to_str().unwrap(),
        ],
        &dir,
    );
    assert!(
        out.status.success(),
        "taut check --formal-coverage failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let jtxt = fs::read_to_string(&json_out).expect("read formal.json");
    // Strict D-53 non-conflation: zero `total_proved` field anywhere!
    assert!(
        !jtxt.contains("\"total_proved\""),
        "D-53 violation: found conflated total_proved in formal coverage JSON"
    );
    let jval: serde_json::Value = serde_json::from_str(&jtxt).expect("parse formal JSON");
    assert_eq!(jval["d53_non_conflating"], serde_json::json!(true));
    assert_eq!(jval["functional_spec_summary"]["total_functions"], 4);
    assert_eq!(jval["functional_spec_summary"]["functional_spec_proved"], 2);
    assert_eq!(jval["functional_spec_summary"]["safety_only_proved"], 1);
    assert_eq!(jval["functional_spec_summary"]["unverified"], 1);
    assert_eq!(jval["trust_boundary_summary"]["unsafe_blocks"], 1);
    assert_eq!(jval["trust_boundary_summary"]["extern_decls"], 1);
    assert_eq!(jval["trust_boundary_summary"]["extern_calls"], 1);
    assert_eq!(jval["trust_boundary_summary"]["verify_opaque"], 1);

    for cat in [
        "bounds",
        "overflow",
        "div0",
        "match_exhaustive",
        "linear",
        "assert",
        "precondition",
        "postcondition",
        "invariant",
    ] {
        let c = &jval["safety_by_category"][cat];
        assert!(c.is_object(), "missing safety category `{}`", cat);
        assert!(c["proved_l0_fast"].is_number());
        assert!(c["proved_l1_smt"].is_number());
        assert!(c["proved_lean4"].is_number());
        assert!(c["unknown"].is_number());
        assert!(c["runtime_checked"].is_number());
    }

    let md_run = run_taut(
        &[
            "check",
            src_path.to_str().unwrap(),
            "--formal-coverage",
            "--formal-coverage-format",
            "markdown",
            "--formal-coverage-out",
            md_out.to_str().unwrap(),
        ],
        &dir,
    );
    assert!(md_run.status.success());
    let md = fs::read_to_string(&md_out).expect("read formal.md");
    assert!(md.contains("D-53"));
    assert!(md.contains("| Category | L0Fast | L1-SMT (Z3) | Lean 4 | Unknown | Runtime Checked |"));
    assert!(md.contains("Trust Boundary Surface"));

    // Fail-closed gate: `--fail-on-unproved-unsafe` MUST exit non-zero on `raw_call`.
    let fail_unsafe = run_taut(
        &[
            "check",
            src_path.to_str().unwrap(),
            "--formal-coverage",
            "--fail-on-unproved-unsafe",
        ],
        &dir,
    );
    assert!(
        !fail_unsafe.status.success(),
        "expected --fail-on-unproved-unsafe to fail closed"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_unified_coverage_all_4_ci_outputs_and_risk_matrix() {
    let dir = temp_test_dir("unified_4layer");
    let src_path = dir.join("risk_demo.taut");
    let src = r#"
pub pure fn proved_and_hit(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 0
{
    x + 1
}

pub pure fn spec_only_pure(x Int) Int
    requires x >= 1 && x <= 50
    ensures result >= 2
{
    x + 1
}

pub fn tested_unsafe_wrap(x Int) Int {
    unsafe {
        x + 2
    }
}

pub fn untested_blind_spot(x Int) Int {
    if x > 5 { x + 1 } else { x - 1 }
}

pub fn untested_unsafe_spot(x Int) Int {
    unsafe {
        x * 3
    }
}

@test
fn test_risk_demo() {
    assert proved_and_hit(10) == 11
    assert tested_unsafe_wrap(4) == 6
}
"#;
    fs::write(&src_path, src).expect("write risk_demo.taut");

    let lcov_out = dir.join("out.lcov");
    let sarif_out = dir.join("out.sarif");
    let md_out = dir.join("out.md");
    let html_out = dir.join("out.html");
    let json_out = dir.join("out.json");
    let badge_out = dir.join("badge.json");

    let out = run_taut(
        &[
            "coverage",
            src_path.to_str().unwrap(),
            "--backend=mir",
            "--lcov-out",
            lcov_out.to_str().unwrap(),
            "--sarif-out",
            sarif_out.to_str().unwrap(),
            "--md-out",
            md_out.to_str().unwrap(),
            "--html-out",
            html_out.to_str().unwrap(),
            "--json-out",
            json_out.to_str().unwrap(),
            "--badge-out",
            badge_out.to_str().unwrap(),
        ],
        &dir,
    );
    assert!(
        out.status.success(),
        "taut coverage failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // 1. Pure LCOV
    let lcov = fs::read_to_string(&lcov_out).expect("read lcov");
    assert!(lcov.contains("FNDA:1,proved_and_hit"));
    assert!(lcov.contains("FNDA:0,untested_blind_spot"));
    assert!(lcov.contains("end_of_record\n"));

    // 2. Valid SARIF v2.1.0
    let sarif: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&sarif_out).expect("read sarif"))
            .expect("parse sarif");
    assert_eq!(sarif["version"], "2.1.0");
    let results = sarif["runs"][0]["results"].as_array().expect("sarif results array");
    assert!(
        results.iter().any(|r| r["ruleId"] == "TAUT-COV-001"),
        "expected TAUT-COV-001 P0 blind spot in SARIF"
    );
    assert!(
        results.iter().any(|r| r["ruleId"] == "TAUT-COV-002"),
        "expected TAUT-COV-002 untested unsafe in SARIF"
    );

    // 3. Markdown summary with 4-quadrant table + D-53 table + P0 blind spots
    let md = fs::read_to_string(&md_out).expect("read md");
    assert!(md.contains("4-Quadrant Risk Matrix"));
    assert!(md.contains("`blind_spot`"));
    assert!(md.contains("`tested_only`"));
    assert!(md.contains("`verified_and_tested`"));
    assert!(md.contains("`spec_proved`"));
    assert!(md.contains("P0 Blind Spots"));
    assert!(md.contains("untested_blind_spot"));

    // 4. Self-contained zero-CDN dual-gutter HTML
    let html = fs::read_to_string(&html_out).expect("read html");
    assert!(html.starts_with("<!DOCTYPE html>"));
    assert!(!html.contains("https://cdn.") && !html.contains("<script src="));
    assert!(html.contains("gutter-dyn"));
    assert!(html.contains("gutter-fv"));
    assert!(html.contains("b-Spec"));
    assert!(html.contains("b-Unsafe"));

    // 5. Shields.io badge JSON
    let badge: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&badge_out).expect("read badge"))
            .expect("parse badge");
    assert_eq!(badge["schemaVersion"], 1);
    assert_eq!(badge["label"], "Formal Safety");
    let bmsg = badge["message"].as_str().unwrap();
    assert!(bmsg.contains("L0:") && bmsg.contains("Z3:") && bmsg.contains("Lean:"));

    // 6. Unified JSON with all 4 quadrants populated and strict D-53 compliance
    let ujson_txt = fs::read_to_string(&json_out).expect("read unified json");
    assert!(!ujson_txt.contains("\"total_proved\""));
    let ujson: serde_json::Value = serde_json::from_str(&ujson_txt).expect("parse unified json");
    assert_eq!(ujson["d53_non_conflating"], true);
    assert_eq!(ujson["risk_matrix"]["counts"]["verified_and_tested"], 1);
    assert_eq!(ujson["risk_matrix"]["counts"]["spec_proved"], 1);
    assert_eq!(ujson["risk_matrix"]["counts"]["tested_only"], 1);
    assert_eq!(ujson["risk_matrix"]["counts"]["blind_spot"], 2);

    // 7. Fail-closed `--fail-on-untested-unsafe` gate
    let fail_gate = run_taut(
        &[
            "coverage",
            src_path.to_str().unwrap(),
            "--backend=mir",
            "--fail-on-untested-unsafe",
        ],
        &dir,
    );
    assert!(
        !fail_gate.status.success(),
        "expected --fail-on-untested-unsafe to fail closed on untested_unsafe_spot"
    );
    assert!(
        String::from_utf8_lossy(&fail_gate.stderr).contains("untested `unsafe`/FFI"),
        "expected clear untested unsafe error message"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_coverage_diff_base_patch_slicing_and_gates() {
    let dir = temp_test_dir("diff_base");
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(&dir)
            .args(args)
            .output()
            .expect("spawn git");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };

    git(&["init"]);
    git(&["config", "user.email", "ci@taut-lang.org"]);
    git(&["config", "user.name", "Taut CI"]);

    let lib_path = dir.join("lib.taut");
    let base_src = r#"
pub fn base_add(a Int, b Int) Int {
    a + b
}

@test
fn test_base() {
    assert base_add(2, 3) == 5
}
"#;
    fs::write(&lib_path, base_src).expect("write base lib.taut");
    git(&["add", "lib.taut"]);
    git(&["commit", "-m", "initial commit"]);

    // Patch 1: add an untested function -> patch line coverage < 90% -> MUST FAIL CLOSED!
    let patch_untested = r#"
pub fn base_add(a Int, b Int) Int {
    a + b
}

pub fn newly_added_untested(x Int) Int {
    let y = x + 1
    y * 2
}

@test
fn test_base() {
    assert base_add(2, 3) == 5
}
"#;
    fs::write(&lib_path, patch_untested).expect("write patched lib.taut");

    let md_out = dir.join("patch.md");
    let json_out = dir.join("patch.json");
    let fail_patch = run_taut(
        &[
            "coverage",
            lib_path.to_str().unwrap(),
            "--backend=mir",
            "--diff-base",
            "HEAD",
            "--min-patch-line",
            "90",
            "--md-out",
            md_out.to_str().unwrap(),
            "--json-out",
            json_out.to_str().unwrap(),
        ],
        &dir,
    );
    assert!(
        !fail_patch.status.success(),
        "expected --min-patch-line 90 to fail closed on untested patch lines"
    );
    let pj: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&json_out).expect("read patch json"))
            .expect("parse patch json");
    assert_eq!(pj["patch"]["changed_files"], 1);
    assert!(pj["patch"]["changed_exec_lines_found"].as_u64().unwrap() >= 2);
    assert_eq!(pj["patch"]["changed_exec_lines_hit"], 0);
    assert_eq!(pj["patch"]["patch_blind_spots"].as_array().unwrap().len(), 1);
    let pmd = fs::read_to_string(&md_out).expect("read patch md");
    assert!(pmd.contains("Patch Diff Delta (`--diff-base HEAD`)"));

    // Patch 2: cover the newly added function -> patch line coverage == 100% -> MUST PASS!
    let patch_tested = r#"
pub fn base_add(a Int, b Int) Int {
    a + b
}

pub fn newly_added_untested(x Int) Int {
    let y = x + 1
    y * 2
}

@test
fn test_base() {
    assert base_add(2, 3) == 5
    assert newly_added_untested(4) == 10
}
"#;
    fs::write(&lib_path, patch_tested).expect("write tested lib.taut");

    let pass_patch = run_taut(
        &[
            "coverage",
            lib_path.to_str().unwrap(),
            "--backend=mir",
            "--diff-base",
            "HEAD",
            "--min-patch-line",
            "90",
            "--json-out",
            json_out.to_str().unwrap(),
        ],
        &dir,
    );
    assert!(
        pass_patch.status.success(),
        "expected covered patch to pass --min-patch-line 90:\n{}\n{}",
        String::from_utf8_lossy(&pass_patch.stdout),
        String::from_utf8_lossy(&pass_patch.stderr)
    );
    let pj2: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&json_out).expect("read patch json 2"))
            .expect("parse patch json 2");
    assert_eq!(pj2["patch"]["patch_line_pct"], 100.0);
    assert_eq!(pj2["patch"]["patch_blind_spots"].as_array().unwrap().len(), 0);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_multifile_pkg_excludes_test_file_and_tracks_for_loop_branches() {
    let dir = temp_test_dir("multifile_for");
    let pkg_dir = dir.join("arith");
    fs::create_dir_all(&pkg_dir).expect("mkdir arith");

    let prod_src = r#"
pub fn sum_range(n Int) Int {
    var acc = 0
    for i in 0..n {
        acc = acc + i
    }
    acc
}

pub fn or_short(a Bool, b Bool) Bool {
    a || b
}
"#;
    let test_src = r#"
fn helper_only_in_test(x Int) Int {
    x + 1
}

@test
fn test_sum_and_or() {
    assert sum_range(0) == 0
    assert sum_range(4) == 6
    assert or_short(true, false) == true
    assert helper_only_in_test(1) == 2
}
"#;
    fs::write(pkg_dir.join("arith.taut"), prod_src).expect("write arith.taut");
    fs::write(pkg_dir.join("arith_test.taut"), test_src).expect("write arith_test.taut");

    let lcov_out = dir.join("arith.lcov");
    let html_out = dir.join("arith.html");
    let out = run_taut(
        &[
            "test",
            pkg_dir.to_str().unwrap(),
            "--backend=mir",
            "--coverage",
            "--coverage-format",
            "html",
            "--coverage-out",
            html_out.to_str().unwrap(),
            "--lcov-out",
            lcov_out.to_str().unwrap(),
        ],
        &dir,
    );
    assert!(
        out.status.success(),
        "multifile test --coverage failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let lcov = fs::read_to_string(&lcov_out).expect("read arith.lcov");
    assert!(lcov.contains("arith.taut"));
    assert!(
        !lcov.contains("arith_test.taut") && !lcov.contains("helper_only_in_test"),
        "*_test.taut file must be excluded from production LCOV:\n{}",
        lcov
    );
    assert!(lcov.contains("FNDA:2,sum_range"));
    assert!(lcov.contains("FNDA:1,or_short"));
    // `for i in 0..n` entered 4 times (on n=4), completed 2 times (n=0 and n=4).
    // `a || b` took short-circuit arm once and never took rhs arm (1 of 2 branches hit).
    assert!(lcov.contains("BRF:4\nBRH:3\n"), "unexpected for/or branch counts:\n{}", lcov);

    let html = fs::read_to_string(&html_out).expect("read arith.html");
    assert!(html.starts_with("<!DOCTYPE html>"));
    assert!(html.contains("sum_range"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_unknown_obligation_triggers_sarif_and_max_unknown_gate() {
    let dir = temp_test_dir("unknown_gate");
    let src_path = dir.join("undet.taut");
    let src = r#"
pub fn unknown_oracle(x Int) Int {
    x + 1
}

pub fn check_undet(x Int) Int
    ensures result == unknown_oracle(x)
{
    x + 1
}
"#;
    fs::write(&src_path, src).expect("write undet.taut");

    let fc_json = dir.join("fc.json");
    let check_out = run_taut(
        &[
            "check",
            src_path.to_str().unwrap(),
            "--formal-coverage",
            "--formal-coverage-format",
            "json",
            "--formal-coverage-out",
            fc_json.to_str().unwrap(),
            "--max-unknown",
            "0",
        ],
        &dir,
    );
    assert!(
        !check_out.status.success(),
        "expected V1005 unknown obligation to fail closed under --max-unknown 0"
    );
    assert!(
        String::from_utf8_lossy(&check_out.stderr).contains("--max-unknown"),
        "expected --max-unknown gate message, got:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let fc: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&fc_json).expect("read fc.json"))
            .expect("parse fc.json");
    assert!(fc["total_unknown"].as_u64().unwrap() >= 1);

    let sarif_out = dir.join("undet.sarif");
    let badge_out = dir.join("undet_badge.json");
    let cov_out = run_taut(
        &[
            "coverage",
            src_path.to_str().unwrap(),
            "--backend=mir",
            "--sarif-out",
            sarif_out.to_str().unwrap(),
            "--badge-out",
            badge_out.to_str().unwrap(),
            "--max-unknown",
            "0",
        ],
        &dir,
    );
    assert!(!cov_out.status.success());
    let sarif: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&sarif_out).expect("read sarif"))
            .expect("parse sarif");
    let results = sarif["runs"][0]["results"].as_array().unwrap();
    assert!(
        results.iter().any(|r| r["ruleId"] == "TAUT-COV-003"),
        "expected TAUT-COV-003 unknown formal obligation in SARIF"
    );
    let badge: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&badge_out).expect("read badge"))
            .expect("parse badge");
    assert_eq!(badge["color"], "red");

    let _ = fs::remove_dir_all(&dir);
}
