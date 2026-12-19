//! Phase 4.3 Wave 1 (P0-3) E2E Tests:
//! Opt-in `--audit-specs --probe-degenerate` Degenerate-Implementation Probing.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn temp_taut_file(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_wave1_p0_probe_degenerate_{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    fs::write(&path, src).unwrap();
    path
}

#[test]
fn cli_check_help_lists_probe_degenerate() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let out = Command::new(taut_bin)
        .args(["check", "--help"])
        .output()
        .expect("run taut check --help");
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("--probe-degenerate"),
        "expected `--probe-degenerate` in `taut check --help`, got:\n{}",
        stdout
    );
}

#[test]
fn bend2_sort2_weak_catches_identity_and_swap_with_witness_and_strengthened_passes_strict() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");

    // 1. Weak Bend 2 symmetric `sort2` spec (sum preservation only):
    //    real sort implementation passes `taut check`, yet `--probe-degenerate` proves
    //    `id(a, b)` and `swap(b, a)` also satisfy the contract AND exhibits a concrete
    //    distinguishing input (e.g. a > b where impl=(b, a) != id=(a, b)).
    let weak_sort2 = temp_taut_file(
        "bend2_sort2_weak.taut",
        r#"
pub pure fn sort2(a Int, b Int) (Int, Int)
    requires 0 <= a && a <= 100 && 0 <= b && b <= 100
    ensures result.0 + result.1 == a + b
{
    if a <= b { (a, b) } else { (b, a) }
}
"#,
    );

    let weak_json_out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            "--audit-specs",
            "--probe-degenerate",
            "--json",
            weak_sort2.to_str().unwrap(),
        ])
        .output()
        .expect("run --audit-specs --probe-degenerate --json");
    assert!(
        weak_json_out.status.success(),
        "non-strict `--probe-degenerate` should exit 0 on verified file; stderr: {}",
        String::from_utf8_lossy(&weak_json_out.stderr)
    );
    let parsed: serde_json::Value =
        serde_json::from_slice(&weak_json_out.stdout).expect("valid JSON");
    let sa = &parsed["spec_audit"];
    let degs = sa["degenerate_allowed"]
        .as_array()
        .expect("degenerate_allowed array");
    assert_eq!(sa["summary"]["unsat_preconditions"], 0);
    assert_eq!(sa["summary"]["unknown"], 0);
    assert!(
        sa["summary"]["degenerate_allowed"].as_u64().unwrap() >= 2,
        "expected >= 2 degenerate findings (id + swap), got: {}",
        sa
    );

    let id_finding = degs
        .iter()
        .find(|d| d["fn_name"] == "sort2" && d["candidate"] == "id(a, b)")
        .unwrap_or_else(|| panic!("expected `id(a, b)` finding, got: {}", sa));
    assert_eq!(id_finding["candidate_kind"], "identity");
    assert!(
        id_finding["message"]
            .as_str()
            .unwrap()
            .contains("contract also allows degenerate implementation `id(a, b)`"),
        "unexpected message: {}",
        id_finding["message"]
    );
    let witness = &id_finding["distinguishing_witness"];
    assert!(
        witness.is_object(),
        "expected concrete distinguishing witness for sort2 vs id(a, b), got: {}",
        id_finding
    );
    let wa: i64 = witness["inputs"]["a"].as_str().unwrap().parse().unwrap();
    let wb: i64 = witness["inputs"]["b"].as_str().unwrap().parse().unwrap();
    assert!(
        (0..=100).contains(&wa) && (0..=100).contains(&wb) && wa > wb,
        "distinguishing witness for sort2 vs id(a, b) must satisfy 0 <= b < a <= 100, got: {}",
        witness
    );
    assert_eq!(
        witness["impl_output"].as_str().unwrap(),
        format!("({}, {})", wb, wa)
    );
    assert_eq!(
        witness["degenerate_output"].as_str().unwrap(),
        format!("({}, {})", wa, wb)
    );

    let swap_finding = degs
        .iter()
        .find(|d| d["fn_name"] == "sort2" && d["candidate"] == "swap(b, a)")
        .unwrap_or_else(|| panic!("expected `swap(b, a)` finding, got: {}", sa));
    assert_eq!(swap_finding["candidate_kind"], "swap");
    assert!(swap_finding["distinguishing_witness"].is_object());

    // Sum-only spec must still reject const((0, 0)), proj(a, a), and proj(b, b).
    for rejected in ["const((0, 0))", "proj(a, a)", "proj(b, b)"] {
        assert!(
            !degs.iter().any(|d| d["candidate"] == rejected),
            "sum-only sort2 spec should reject `{}`, got: {}",
            rejected,
            sa
        );
    }

    // With `--strict`, weak sort2 MUST fail closed (exit 1).
    let weak_strict = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            "--audit-specs",
            "--probe-degenerate",
            "--strict",
            weak_sort2.to_str().unwrap(),
        ])
        .output()
        .expect("run weak sort2 --strict");
    assert!(
        !weak_strict.status.success(),
        "weak sort2 MUST fail `--audit-specs --probe-degenerate --strict`"
    );
    let weak_table = String::from_utf8_lossy(&weak_strict.stdout);
    assert!(weak_table.contains("degenerate_allowed"));
    assert!(weak_table.contains("id(a, b)"));
    assert!(weak_table.contains("distinguishing input:"));

    // 2. Strengthened Bend 2 `sort2` spec (ordered + permutation):
    //    rejects ALL degenerate candidates (`id`, `swap`, `const((0, 0))`, `proj(a, a)`, `proj(b, b)`)
    //    and exits 0 under `--audit-specs --probe-degenerate --strict`!
    let strong_sort2 = temp_taut_file(
        "bend2_sort2_strong.taut",
        r#"
pub pure fn sort2(a Int, b Int) (Int, Int)
    requires 0 <= a && a <= 100 && 0 <= b && b <= 100
    ensures result.0 <= result.1
    ensures (result.0 == a && result.1 == b) || (result.0 == b && result.1 == a)
{
    if a <= b { (a, b) } else { (b, a) }
}
"#,
    );
    let strong_strict = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            "--audit-specs",
            "--probe-degenerate",
            "--strict",
            strong_sort2.to_str().unwrap(),
        ])
        .output()
        .expect("run strong sort2 --strict");
    assert!(
        strong_strict.status.success(),
        "strengthened sort2 MUST pass `--audit-specs --probe-degenerate --strict`!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&strong_strict.stdout),
        String::from_utf8_lossy(&strong_strict.stderr)
    );

    let _ = fs::remove_file(&weak_sort2);
    let _ = fs::remove_file(&strong_sort2);
}

#[test]
fn constant_zero_round_robin_and_clamp_counterexamples() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");

    // Weak range-only round-robin spec allows `const(0)`.
    let weak_rr = temp_taut_file(
        "rr_weak_probe.taut",
        r#"
pub pure fn pick_slot_weak(start Int, k Int, n Int) Int
    requires start >= 0 && k >= 0 && n >= 1
    ensures 0 <= result && result < n
{
    (start + k) % n
}
"#,
    );
    let out_weak = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            "--audit-specs",
            "--probe-degenerate",
            "--strict",
            "--json",
            weak_rr.to_str().unwrap(),
        ])
        .output()
        .expect("run weak rr probe");
    assert!(
        !out_weak.status.success(),
        "weak range-only round-robin MUST fail `--probe-degenerate --strict`"
    );
    let parsed: serde_json::Value = serde_json::from_slice(&out_weak.stdout).unwrap();
    let degs = parsed["spec_audit"]["degenerate_allowed"]
        .as_array()
        .unwrap();
    let c0 = degs
        .iter()
        .find(|d| d["fn_name"] == "pick_slot_weak" && d["candidate"] == "const(0)")
        .unwrap_or_else(|| panic!("expected `const(0)` finding, got: {}", parsed["spec_audit"]));
    assert_eq!(c0["candidate_kind"], "constant");
    assert!(
        c0["distinguishing_witness"].is_object(),
        "expected distinguishing witness vs `(start + k) % n`, got: {}",
        c0
    );
    assert_eq!(c0["distinguishing_witness"]["degenerate_output"], "0");
    assert_ne!(c0["distinguishing_witness"]["impl_output"], "0");

    // Strengthened round-robin + exact clamp specs reject all degenerate candidates and exit 0.
    let strong_rr = temp_taut_file(
        "rr_strong_probe.taut",
        r#"
pub pure fn pick_slot_strong(start Int, k Int, n Int) Int
    requires start >= 0 && k >= 0 && n >= 1
    ensures result == (start + k) % n
{
    (start + k) % n
}

pub pure fn clamp_strong(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures (x < lo && result == lo) || (x > hi && result == hi) || (lo <= x && x <= hi && result == x)
{
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}
"#,
    );
    let out_strong = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            "--audit-specs",
            "--probe-degenerate",
            "--strict",
            strong_rr.to_str().unwrap(),
        ])
        .output()
        .expect("run strong rr+clamp probe");
    assert!(
        out_strong.status.success(),
        "strengthened round-robin & clamp MUST pass `--probe-degenerate --strict`!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_strong.stdout),
        String::from_utf8_lossy(&out_strong.stderr)
    );

    let _ = fs::remove_file(&weak_rr);
    let _ = fs::remove_file(&strong_rr);
}

#[test]
fn list_identity_and_empty_seq_counterexamples() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");

    let list_weak = temp_taut_file(
        "list_weak_probe.taut",
        r#"
pub pure fn sort_len_only(xs List[Int]) List[Int]
    ensures len(result) == len(xs)
{
    xs
}

pub pure fn filter_missing_len(xs List[Int]) List[Int]
    ensures forall i in 0..len(result) { result[i] >= 0 }
{
    []
}
"#,
    );
    let out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            "--audit-specs",
            "--probe-degenerate",
            "--json",
            list_weak.to_str().unwrap(),
        ])
        .output()
        .expect("run list weak probe");
    assert!(
        out.status.success(),
        "non-strict probe on verified list file should exit 0; stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let degs = parsed["spec_audit"]["degenerate_allowed"]
        .as_array()
        .unwrap();

    // `sort_len_only` allows `id(xs)` and rejects `empty_seq`.
    assert!(
        degs.iter()
            .any(|d| d["fn_name"] == "sort_len_only" && d["candidate"] == "id(xs)"),
        "expected `id(xs)` allowed on sort_len_only, got: {}",
        parsed["spec_audit"]
    );
    assert!(
        !degs
            .iter()
            .any(|d| d["fn_name"] == "sort_len_only" && d["candidate"] == "empty_seq"),
        "`sort_len_only` preserves length so `empty_seq` must be rejected, got: {}",
        parsed["spec_audit"]
    );

    // `filter_missing_len` allows `empty_seq` and rejects `id(xs)`.
    assert!(
        degs.iter()
            .any(|d| d["fn_name"] == "filter_missing_len" && d["candidate"] == "empty_seq"),
        "expected `empty_seq` allowed on filter_missing_len, got: {}",
        parsed["spec_audit"]
    );
    assert!(
        !degs
            .iter()
            .any(|d| d["fn_name"] == "filter_missing_len" && d["candidate"] == "id(xs)"),
        "`filter_missing_len` requires non-negative elements so `id(xs)` must be rejected, got: {}",
        parsed["spec_audit"]
    );

    let _ = fs::remove_file(&list_weak);
}

#[test]
fn relational_multi_solution_opt_in_preserved_and_neutral_diagnostic() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");

    let rel_file = temp_taut_file(
        "relational_picker.taut",
        r#"
pub pure fn pick_any_valid_slot(n Int) Int
    requires n >= 1
    ensures 0 <= result && result < n
{
    0
}
"#,
    );

    // 1. Plain `taut check --audit-specs --strict` (WITHOUT `--probe-degenerate`) MUST exit 0!
    let plain_strict = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            "--audit-specs",
            "--strict",
            rel_file.to_str().unwrap(),
        ])
        .output()
        .expect("run plain --audit-specs --strict");
    assert!(
        plain_strict.status.success(),
        "plain `--audit-specs --strict` MUST NOT fail on legitimate relational multi-solution spec!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&plain_strict.stdout),
        String::from_utf8_lossy(&plain_strict.stderr)
    );

    // 2. Opt-in `--audit-specs --probe-degenerate` (without `--strict`) exits 0 and emits
    //    neutral domain-author-judgment wording (never falsely claims spec is wrong).
    let opt_in = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            "--audit-specs",
            "--probe-degenerate",
            rel_file.to_str().unwrap(),
        ])
        .output()
        .expect("run opt-in --probe-degenerate");
    assert!(opt_in.status.success());
    let stdout = String::from_utf8_lossy(&opt_in.stdout);
    assert!(
        stdout.contains("contract also allows degenerate implementation `const(0)`"),
        "expected neutral degenerate diagnostic, got:\n{}",
        stdout
    );
    assert!(
        stdout.contains("domain author judgment required"),
        "expected honest domain-author-judgment phrasing, got:\n{}",
        stdout
    );

    let _ = fs::remove_file(&rel_file);
}

#[test]
fn vacuous_precondition_never_emits_degenerate_allowed() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");

    let vac_file = temp_taut_file(
        "vacuous_precond.taut",
        r#"
pub pure fn impossible_req(x Int) Int
    requires x > 0 && x < 0
    ensures result == x + 1
{
    0
}
"#,
    );

    let out = Command::new(taut_bin)
        .env("TAUT_NO_CACHE", "1")
        .args([
            "check",
            "--audit-specs",
            "--probe-degenerate",
            "--json",
            vac_file.to_str().unwrap(),
        ])
        .output()
        .expect("run vacuous probe");
    // Normal check fails with E0460 on contradictory requires + ensures.
    assert!(!out.status.success());
    let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let sa = &parsed["spec_audit"];
    assert_eq!(
        sa["summary"]["unsat_preconditions"], 1,
        "vacuous precondition must be caught as unsat_precondition: {}",
        sa
    );
    assert_eq!(
        sa["summary"]["degenerate_allowed"], 0,
        "vacuous precondition MUST NEVER emit bogus degenerate_allowed finding: {}",
        sa
    );
    assert!(
        sa.get("degenerate_allowed")
            .and_then(|v| v.as_array())
            .is_none_or(|a| a.is_empty()),
        "degenerate_allowed array must be empty for vacuous precondition: {}",
        sa
    );

    let _ = fs::remove_file(&vac_file);
}
