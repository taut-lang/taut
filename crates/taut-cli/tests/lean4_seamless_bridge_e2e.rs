use std::fs;
use std::path::Path;
use std::process::Command;

fn has_live_lean4() -> bool {
    Command::new("lean")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn run_taut_in(dir: &Path, cache_dir: &Path, args: &[&str]) -> std::process::Output {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    Command::new(taut_bin)
        .current_dir(dir)
        .env("TAUT_CACHE_DIR", cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .args(args)
        .output()
        .expect("spawn taut CLI")
}

#[test]
fn lean4_bridge_inline_and_reverse_feedback_to_caller_e2e() {
    if !has_live_lean4() {
        eprintln!("SKIP: `lean` binary not found on PATH");
        return;
    }
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_bridge_inline_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let pkg_dir = tmp.join("math_pkg");
    let cache_dir = tmp.join("cache");
    fs::create_dir_all(&pkg_dir).unwrap();

    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"math_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("main.taut"),
        r#"import std.verify

@verify.lean(by = "grind")
pub pure fn square_sum_identity(x Int, y Int) Int
    ensures result == x * x + 2 * x * y + y * y
{
    (x + y) * (x + y)
}

@verify.lean(by = "exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)")
pub pure fn cube_nonneg(n Int) Int
    requires n >= 0
    ensures result >= 0
{
    n * n * n
}

// Unannotated caller: automatically inherits Lean-certified postconditions via reverse feedback
// into L0Fast / L1-Z3 without invoking Lean 4 on the caller!
pub pure fn caller_uses_lean_lemmas(a Int, b Int) Int
    requires a >= 0 && b >= 0
    ensures result == a * a + 2 * a * b + b * b + 1
{
    let s = square_sum_identity(a, b)
    let c = cube_nonneg(a)
    assert c >= 0
    s + 1
}
"#,
    )
    .unwrap();

    // Run 1: zero-arg `taut check` inside package directory -> MISS + live Lean 4 certification!
    let out1 = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let stdout1 = String::from_utf8_lossy(&out1.stdout);
    let stderr1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        out1.status.success(),
        "zero-arg `taut check` with inline @verify.lean + reverse-feedback caller failed:\nstdout:\n{}\nstderr:\n{}",
        stdout1,
        stderr1
    );
    assert!(
        stdout1.contains("2 Lean4") && stdout1.contains("cache=MISS"),
        "expected 2 Lean4 proofs and cache=MISS on cold run:\n{}",
        stdout1
    );

    // Persistent `lean_certs` directory must contain signed certs for both Lean-proved functions.
    let cert_count = fs::read_dir(cache_dir.join("lean_certs"))
        .expect("lean_certs dir created")
        .flatten()
        .filter(|e| e.path().extension().and_then(|s| s.to_str()) == Some("json"))
        .count();
    assert_eq!(
        cert_count, 2,
        "expected exactly 2 persistent lean_certs entries"
    );

    // Run 2: unchanged re-run -> instant whole-program cache HIT (0 ms Lean invocation)!
    let out2 = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    assert!(
        out2.status.success() && stdout2.contains("cache=HIT"),
        "expected cache=HIT on unchanged re-run:\nstdout:\n{}\nstderr:\n{}",
        stdout2,
        String::from_utf8_lossy(&out2.stderr)
    );

    // Run 3: edit ONLY the caller (add a comment/new pure fn) -> `verify_v*` misses,
    // `lean_certs` still hits in 0 ms for both `@verify.lean` functions!
    let mut main_src = fs::read_to_string(pkg_dir.join("main.taut")).unwrap();
    main_src.push_str("\npub pure fn extra_helper(k Int) Int ensures result == k + 2 { k + 2 }\n");
    fs::write(pkg_dir.join("main.taut"), main_src).unwrap();
    let out3 = run_taut_in(&pkg_dir, &cache_dir, &["check", "--json"]);
    assert!(
        out3.status.success(),
        "incremental edit to unrelated fn failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out3.stdout),
        String::from_utf8_lossy(&out3.stderr)
    );
    let rep_json: serde_json::Value =
        serde_json::from_slice(&out3.stdout).expect("parse check --json");
    let proofs = rep_json["proofs"].as_array().unwrap();
    assert!(
        proofs.iter().any(|p| p["obligation"]
            .as_str()
            .is_some_and(|s| s.contains("Lean4 certified") && s.contains("square_sum_identity"))),
        "expected Lean4 certified proof record for square_sum_identity: {:?}",
        proofs
    );
    assert!(
        proofs.iter().any(|p| p["obligation"]
            .as_str()
            .is_some_and(|s| !s.contains("Lean4 certified") && s.contains("caller_uses_lean_lemmas"))),
        "expected caller_uses_lean_lemmas to be discharged by L0Fast/L1-Z3 via reverse feedback: {:?}",
        proofs
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_bridge_external_scaffold_incremental_and_anti_split_brain_e2e() {
    if !has_live_lean4() {
        eprintln!("SKIP: `lean` binary not found on PATH");
        return;
    }
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_bridge_ext_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let pkg_dir = tmp.join("codec_pkg");
    let cache_dir = tmp.join("cache");
    fs::create_dir_all(&pkg_dir).unwrap();

    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"codec_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let valid_taut_src = r#"import std.verify

@verify.lean(proof = "proofs/codec_lemmas.lean", theorem = "sq_diff_identity")
pub pure fn sq_diff(a Int, b Int) Int
    ensures result == a * a - b * b
{
    (a + b) * (a - b)
}

pub pure fn caller_sq_diff(x Int, y Int) Int
    ensures result == x * x - y * y + 10
{
    sq_diff(x, y) + 10
}
"#;
    let taut_file = pkg_dir.join("codec.taut");
    fs::write(&taut_file, valid_taut_src).unwrap();

    // 1. Zero-arg `taut prove --lean` scaffolds `.taut/lean/codec_pkg/TautSpec.lean` & `proofs/codec_lemmas.lean`
    let scaf = run_taut_in(&pkg_dir, &cache_dir, &["prove", "--lean"]);
    let scaf_out = String::from_utf8_lossy(&scaf.stdout);
    let scaf_err = String::from_utf8_lossy(&scaf.stderr);
    assert!(
        scaf.status.success(),
        "`taut prove --lean` scaffolding failed:\nstdout:\n{}\nstderr:\n{}",
        scaf_out,
        scaf_err
    );
    assert!(
        scaf_out.contains("[SCAFFOLDED]"),
        "expected [SCAFFOLDED] output:\n{}",
        scaf_out
    );
    let spec_file = pkg_dir
        .join(".taut")
        .join("lean")
        .join("codec_pkg")
        .join("TautSpec.lean");
    let proof_file = pkg_dir.join("proofs").join("codec_lemmas.lean");
    assert!(spec_file.is_file(), "TautSpec.lean must be generated");
    assert!(proof_file.is_file(), "proofs/codec_lemmas.lean must be scaffolded");
    let spec_txt = fs::read_to_string(&spec_file).unwrap();
    assert!(
        spec_txt.contains("AUTO-GENERATED BY taut prove --lean; DO NOT EDIT")
            && spec_txt.contains("namespace TautObligation")
            && spec_txt.contains("def sq_diff_ensures"),
        "TautSpec.lean missing TautObligation definitions:\n{}",
        spec_txt
    );
    let skel_txt = fs::read_to_string(&proof_file).unwrap();
    assert!(
        skel_txt.contains("theorem sq_diff_identity : TautObligation.sq_diff_ensures := by"),
        "scaffolded proof skeleton missing theorem signature:\n{}",
        skel_txt
    );

    // 2. Unfilled `sorry` skeleton MUST fail closed under `taut check`!
    let check_sorry = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    assert!(
        !check_sorry.status.success(),
        "`taut check` MUST fail closed while scaffolded proof contains `sorry`!"
    );
    let sorry_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&check_sorry.stdout),
        String::from_utf8_lossy(&check_sorry.stderr)
    );
    assert!(
        sorry_combined.contains("E0752") && sorry_combined.contains("sorry"),
        "expected E0752 mentioning sorry:\n{}",
        sorry_combined
    );

    // 3. Fill real zero-sorry Lean 4 proof -> Run 1 `taut check` MISS -> live Lean 4 PASS!
    let valid_lean_proof = r#"import TautSpec
open TautSpec_codec

theorem sq_diff_identity : TautObligation.sq_diff_ensures := by
  unfold TautObligation.sq_diff_ensures TautObligation.sq_diff_ensures_0 sq_diff
  intro a b
  simp only [Int.add_mul, Int.mul_sub]
  rw [Int.mul_comm b a]
  omega
"#;
    fs::write(&proof_file, valid_lean_proof).unwrap();

    let check_pass1 = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let pass1_out = String::from_utf8_lossy(&check_pass1.stdout);
    assert!(
        check_pass1.status.success() && pass1_out.contains("1 Lean4") && pass1_out.contains("cache=MISS"),
        "expected live Lean 4 PASS (cache=MISS):\nstdout:\n{}\nstderr:\n{}",
        pass1_out,
        String::from_utf8_lossy(&check_pass1.stderr)
    );

    // Re-running `taut prove --lean` must NOT overwrite user proof and must report [CACHED]!
    let prove_again = run_taut_in(&pkg_dir, &cache_dir, &["prove", "--lean"]);
    let prove_out = String::from_utf8_lossy(&prove_again.stdout);
    assert!(
        prove_again.status.success() && prove_out.contains("[CACHED]"),
        "`taut prove --lean` on filled proof should hit cache:\nstdout:\n{}\nstderr:\n{}",
        prove_out,
        String::from_utf8_lossy(&prove_again.stderr)
    );
    assert_eq!(
        fs::read_to_string(&proof_file).unwrap(),
        valid_lean_proof,
        "`taut prove --lean` must preserve 100% of existing user-written proofs"
    );

    // 4. Re-run `taut check` unchanged -> CACHE HIT!
    let check_hit = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let hit_out = String::from_utf8_lossy(&check_hit.stdout);
    assert!(
        check_hit.status.success() && hit_out.contains("cache=HIT"),
        "expected cache=HIT on unchanged re-run:\nstdout:\n{}\nstderr:\n{}",
        hit_out,
        String::from_utf8_lossy(&check_hit.stderr)
    );

    // 5. Anti-split-brain: edit `.taut` spec (break contract) -> `taut check` MUST fail closed!
    let broken_taut = valid_taut_src.replace(
        "ensures result == a * a - b * b",
        "ensures result == a * a + b * b",
    );
    fs::write(&taut_file, broken_taut).unwrap();
    let check_broken_spec = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    assert!(
        !check_broken_spec.status.success(),
        "editing .taut spec to break contract MUST immediately fail closed (zero split-brain)!"
    );

    // Restore valid `.taut` -> passes again!
    fs::write(&taut_file, valid_taut_src).unwrap();
    let check_restored = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    assert!(check_restored.status.success(), "restored valid spec should pass");

    // 6a. Edit `.lean` proof to inject `sorry` WITHOUT touching `.taut` -> cache invalidates & FAILS CLOSED!
    let sorry_proof = r#"import TautSpec
open TautSpec_codec

theorem sq_diff_identity : TautObligation.sq_diff_ensures := by
  sorry
"#;
    fs::write(&proof_file, sorry_proof).unwrap();
    let check_tampered_sorry = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    assert!(
        !check_tampered_sorry.status.success(),
        "injecting `sorry` into .lean file MUST invalidate cache & fail closed!"
    );

    // 6b. Edit `.lean` proof to inject a custom `axiom` WITHOUT touching `.taut` -> FAILS CLOSED!
    let axiom_proof = r#"import TautSpec
open TautSpec_codec

axiom fake_truth : TautObligation.sq_diff_ensures
theorem sq_diff_identity : TautObligation.sq_diff_ensures := fake_truth
"#;
    fs::write(&proof_file, axiom_proof).unwrap();
    let check_tampered_axiom = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    assert!(
        !check_tampered_axiom.status.success(),
        "injecting custom `axiom` into .lean file MUST invalidate cache & fail closed!"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_bridge_receipt_cleanliness_unsafe_rejection_and_help_e2e() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let help_out = Command::new(taut_bin)
        .args(["prove", "--help"])
        .output()
        .expect("run taut prove --help");
    let help_str = String::from_utf8_lossy(&help_out.stdout);
    assert!(
        help_out.status.success()
            && help_str.contains("--lean")
            && help_str.contains("--workspace")
            && help_str.contains("--fn"),
        "`taut prove --help` missing expected flags:\n{}",
        help_str
    );

    if !has_live_lean4() {
        eprintln!("SKIP live Lean 4 checks: `lean` binary not found on PATH");
        return;
    }

    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_bridge_receipt_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let pkg_dir = tmp.join("clean_pkg");
    let cache_dir = tmp.join("cache");
    fs::create_dir_all(&pkg_dir).unwrap();

    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"clean_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg_dir.join("main.taut"),
        r#"import std.verify

@verify.lean(by = "omega")
pub pure fn double_nonneg(x Int) Int
    requires x >= 0
    ensures result >= x
{
    x + x
}
"#,
    )
    .unwrap();

    let receipt_path = tmp.join("receipt.json");
    let chk = run_taut_in(
        &pkg_dir,
        &cache_dir,
        &["check", "--receipt-out", receipt_path.to_str().unwrap()],
    );
    assert!(
        chk.status.success(),
        "clean @verify.lean receipt check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
    let rec_raw = fs::read_to_string(&receipt_path).expect("read receipt.json");
    let receipt: taut_verify::VerificationReceipt =
        serde_json::from_str(&rec_raw).expect("parse VerificationReceipt");
    assert!(
        taut_verify::verify_receipt_integrity(&receipt).is_ok(),
        "receipt integrity check must pass"
    );
    assert_eq!(
        receipt.verdict,
        taut_verify::ReceiptVerdict::ProvedClean,
        "valid @verify.lean program must produce PROVED_CLEAN receipt: {:?}",
        receipt
    );
    assert!(
        receipt.taint_reasons.is_empty(),
        "valid @verify.lean receipt must have 0 taint: {:?}",
        receipt.taint_reasons
    );
    assert!(
        receipt.assumptions.is_empty(),
        "Lean4-certified proofs must NOT pollute assumptions with uncertified Z3 taint: {:?}",
        receipt.assumptions
    );
    assert_eq!(
        receipt.proof_summary.lean4_certified, 1,
        "expected lean4_certified == 1 in receipt"
    );

    // Negative control: `unsafe` inside `@verify.lean` MUST fail closed!
    let unsafe_file = tmp.join("unsafe_lean.taut");
    fs::write(
        &unsafe_file,
        r#"import std.verify

@verify.lean(by = "omega")
pub pure fn sneaky_unsafe(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    unsafe { x }
}
"#,
    )
    .unwrap();
    let bad_unsafe = run_taut_in(
        &tmp,
        &cache_dir,
        &["check", unsafe_file.to_str().unwrap()],
    );
    assert!(
        !bad_unsafe.status.success(),
        "`@verify.lean` containing `unsafe {{ ... }}` MUST fail closed!"
    );
    let bad_msg = format!(
        "{}\n{}",
        String::from_utf8_lossy(&bad_unsafe.stdout),
        String::from_utf8_lossy(&bad_unsafe.stderr)
    );
    assert!(
        bad_msg.contains("E0752") || bad_msg.contains("unsafe"),
        "expected E0752/unsafe rejection diagnostic:\n{}",
        bad_msg
    );

    // Negative control 2: `extern "C"` dependency inside `@verify.lean` MUST fail closed!
    let extern_file = tmp.join("extern_lean.taut");
    fs::write(
        &extern_file,
        r#"import std.verify

extern "C" fn c_mystery(x Int) Int

@verify.lean(by = "omega")
pub pure fn call_c_bad(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    c_mystery(x)
}
"#,
    )
    .unwrap();
    let bad_extern = run_taut_in(
        &tmp,
        &cache_dir,
        &["check", extern_file.to_str().unwrap()],
    );
    assert!(
        !bad_extern.status.success(),
        "`@verify.lean` calling `extern \"C\"` MUST fail closed!"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_bridge_workspace_zero_arg_auto_discovery_e2e() {
    if !has_live_lean4() {
        eprintln!("SKIP: `lean` binary not found on PATH");
        return;
    }
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_bridge_ws_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let ws_dir = tmp.join("ws");
    let pkg_a = ws_dir.join("pkg_a");
    let pkg_b = ws_dir.join("pkg_b");
    let cache_dir = tmp.join("cache");
    fs::create_dir_all(&pkg_a).unwrap();
    fs::create_dir_all(&pkg_b).unwrap();

    fs::write(
        ws_dir.join("taut.toml"),
        "[workspace]\nmembers = [\"pkg_a\", \"pkg_b\"]\n",
    )
    .unwrap();
    fs::write(
        pkg_a.join("taut.toml"),
        "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg_b.join("taut.toml"),
        "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    fs::write(
        pkg_a.join("lib.taut"),
        r#"import std.verify

@verify.lean(by = "grind")
pub pure fn triple_sq(x Int) Int
    ensures result == 3 * x * x
{
    x * x + x * x + x * x
}
"#,
    )
    .unwrap();
    fs::write(
        pkg_b.join("lib.taut"),
        r#"import std.verify

@verify.lean(by = "split <;> omega")
pub pure fn abs_nonneg(x Int) Int
    ensures result >= 0
{
    if x < 0 { 0 - x } else { x }
}
"#,
    )
    .unwrap();

    // Zero-arg `taut prove --lean` from workspace root discovers BOTH `pkg_a` and `pkg_b`!
    let p1 = run_taut_in(&ws_dir, &cache_dir, &["prove", "--lean"]);
    let p1_out = String::from_utf8_lossy(&p1.stdout);
    assert!(
        p1.status.success()
            && p1_out.contains("triple_sq")
            && p1_out.contains("abs_nonneg")
            && p1_out.contains("2 verified"),
        "zero-arg workspace `taut prove --lean` failed:\nstdout:\n{}\nstderr:\n{}",
        p1_out,
        String::from_utf8_lossy(&p1.stderr)
    );

    // Zero-arg `taut check` from workspace root hits the warm `lean_certs` cache across both members!
    let c1 = run_taut_in(&ws_dir, &cache_dir, &["check"]);
    let c1_out = String::from_utf8_lossy(&c1.stdout);
    assert!(
        c1.status.success() && c1_out.contains("pkg_a") && c1_out.contains("pkg_b"),
        "zero-arg workspace `taut check` failed:\nstdout:\n{}\nstderr:\n{}",
        c1_out,
        String::from_utf8_lossy(&c1.stderr)
    );

    // Second zero-arg `taut prove --lean` reports 2 cached, 0 fresh!
    let p2 = run_taut_in(&ws_dir, &cache_dir, &["prove", "--lean"]);
    let p2_out = String::from_utf8_lossy(&p2.stdout);
    assert!(
        p2.status.success() && p2_out.contains("2 cached, 0 fresh"),
        "second workspace `taut prove --lean` should be 100% cached:\nstdout:\n{}\nstderr:\n{}",
        p2_out,
        String::from_utf8_lossy(&p2.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}
