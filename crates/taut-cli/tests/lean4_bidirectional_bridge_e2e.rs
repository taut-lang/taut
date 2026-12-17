use serde_json::{Value, json};
use std::fs;
use std::io::{BufRead, BufReader, Cursor, Write};
use std::path::Path;
use std::process::{Command, Stdio};

fn has_live_lean4() -> bool {
    Command::new("lean")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
        && Command::new("lake")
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

fn frame_lsp(msg: &Value) -> Vec<u8> {
    let body = serde_json::to_string(msg).unwrap();
    format!("Content-Length: {}\r\n\r\n{}", body.len(), body).into_bytes()
}

fn parse_lsp_messages(bytes: &[u8]) -> Vec<Value> {
    let mut cur = Cursor::new(bytes);
    let mut out = Vec::new();
    loop {
        let mut content_len: Option<usize> = None;
        loop {
            let mut line = String::new();
            let n = cur.read_line(&mut line).unwrap_or(0);
            if n == 0 {
                return out;
            }
            let trimmed = line.trim();
            if trimmed.is_empty() {
                break;
            }
            if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
                content_len = rest.trim().parse::<usize>().ok();
            }
        }
        let Some(len) = content_len else {
            return out;
        };
        let mut body = vec![0u8; len];
        if std::io::Read::read_exact(&mut cur, &mut body).is_err() {
            return out;
        }
        if let Ok(v) = serde_json::from_slice::<Value>(&body) {
            out.push(v);
        }
    }
}

fn run_lsp_session(cwd: &Path, cache_dir: &Path, messages: &[Value]) -> Vec<Value> {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let mut child = Command::new(taut_bin)
        .current_dir(cwd)
        .env("TAUT_CACHE_DIR", cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn `taut lsp`");

    {
        let stdin = child.stdin.as_mut().expect("lsp stdin");
        for m in messages {
            stdin.write_all(&frame_lsp(m)).expect("write lsp frame");
        }
        stdin.flush().expect("flush lsp stdin");
    }
    let output = child.wait_with_output().expect("wait `taut lsp`");
    assert!(
        output.status.success(),
        "`taut lsp` exited non-zero: stderr=\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut rdr = BufReader::new(Cursor::new(&output.stdout));
    let mut raw = Vec::new();
    std::io::Read::read_to_end(&mut rdr, &mut raw).unwrap();
    parse_lsp_messages(&raw)
}

fn response_by_id<'a>(msgs: &'a [Value], id: u64) -> &'a Value {
    msgs.iter()
        .find(|m| m.get("id").and_then(|v| v.as_u64()) == Some(id))
        .unwrap_or_else(|| panic!("missing LSP response with id={} in {:?}", id, msgs))
}

#[test]
fn bidirectional_lean4_sync_receipt_caller_feedback_and_fault_injection_e2e() {
    if !has_live_lean4() {
        eprintln!("SKIP: `lean` / `lake` not found on PATH");
        return;
    }
    let tmp = std::env::temp_dir().join(format!(
        "taut_bidir_lean4_e2e_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let pkg_dir = tmp.join("algebra_pkg");
    let cache_dir = tmp.join("cache");
    fs::create_dir_all(&pkg_dir).unwrap();

    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"algebra_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    // Nonlinear modular number-theory theorems that Z3 NIA returns `Unknown` (V1005) on:
    // 1. Consecutive-triple divisibility: `n * (n + 1) * (n + 2) % 6 == 0` (`@verify.lean`)
    // 2. Fermat's Little Theorem (p = 5): `(n^5 - n) % 5 == 0` (`@verify.lean`)
    // Proved in Lean 4 via `taut lean sync` and fed back into an unannotated caller via
    // `.taut/lean4_receipt.json` (`ProofTier::Lean4Verified`).
    let main_src = r#"import std.verify

@verify.lean("proofs/lean4/MyProofs.lean#cube_div6_thm")
pub pure fn cube_div6(n Int) Int
    requires n >= 0
    ensures result % 6 == 0
{
    n * (n + 1) * (n + 2)
}

@verify.lean("proofs/lean4/MyProofs.lean#fermat5_thm")
pub pure fn fermat5(n Int) Int
    requires n >= 0
    ensures result % 5 == 0
{
    n * n * n * n * n - n
}

pub pure fn caller_uses_lean4(n Int) Int
    requires n >= 0
    ensures result % 6 == 0
{
    let a = cube_div6(n)
    let b = fermat5(n)
    assert b % 5 == 0
    a + 6
}

pub fn main() Int {
    caller_uses_lean4(7)
}
"#;
    let main_file = pkg_dir.join("main.taut");
    fs::write(&main_file, main_src).unwrap();

    // 0. Before `taut lean sync` (no receipt), Z3 returns Unknown -> `taut check` MUST fail closed with E0766!
    let pre_chk = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let pre_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&pre_chk.stdout),
        String::from_utf8_lossy(&pre_chk.stderr)
    );
    assert!(
        !pre_chk.status.success() && pre_combined.contains("E0766"),
        "pre-sync `taut check` MUST fail closed with E0766:\n{}",
        pre_combined
    );

    // 1. Run `taut lean sync` -> auto-creates `lean-toolchain`, `lakefile.toml`, `TautSpecDefs.lean`,
    //    and scaffolds `proofs/lean4/MyProofs.lean` without creating a forged receipt.
    let scaf = run_taut_in(&pkg_dir, &cache_dir, &["lean", "sync"]);
    let scaf_out = String::from_utf8_lossy(&scaf.stdout);
    let scaf_err = String::from_utf8_lossy(&scaf.stderr);
    assert!(
        scaf.status.success() && scaf_out.contains("[SCAFFOLDED]"),
        "`taut lean sync` initial scaffold failed:\nstdout:\n{}\nstderr:\n{}",
        scaf_out,
        scaf_err
    );
    let lean_dir = pkg_dir.join("proofs").join("lean4");
    assert_eq!(
        fs::read_to_string(lean_dir.join("lean-toolchain")).unwrap().trim(),
        "leanprover/lean4:v4.36.0"
    );
    assert!(lean_dir.join("lakefile.toml").is_file());
    let spec_defs_path = lean_dir.join("TautSpecDefs.lean");
    let spec_defs = fs::read_to_string(&spec_defs_path).unwrap();
    assert!(
        spec_defs.contains("def cube_div6_ensures")
            && spec_defs.contains("abbrev taut_obl_cube_div6_ensures")
            && spec_defs.contains("def fermat5_ensures")
            && spec_defs.contains("abbrev taut_obl_fermat5_ensures"),
        "TautSpecDefs.lean missing expected obligations:\n{}",
        spec_defs
    );
    let proof_file = lean_dir.join("MyProofs.lean");
    assert!(proof_file.is_file(), "MyProofs.lean must be scaffolded");
    let receipt_path = pkg_dir.join(".taut").join("lean4_receipt.json");
    assert!(
        !receipt_path.exists(),
        "receipt MUST NOT be written while scaffolded stubs contain `sorry`"
    );

    // `--check` mode MUST fail closed on unproved `sorry` stubs!
    let chk_sorry_sync = run_taut_in(&pkg_dir, &cache_dir, &["lean", "sync", "--check"]);
    assert!(
        !chk_sorry_sync.status.success(),
        "`taut lean sync --check` MUST fail closed on `sorry` stubs"
    );

    // 2. Write real zero-`sorry` Lean 4 proofs (one using `TautObligation.*`, one using `taut_obl_*`)
    let valid_lean_proof = r#"import TautSpecDefs
open TautSpec_main

theorem cube_div6_thm : TautObligation.cube_div6_ensures := by
  unfold TautObligation.cube_div6_ensures TautObligation.cube_div6_ensures_0 cube_div6
  intro n _
  have h : n = 6 * (n / 6) + n % 6 := by omega
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  generalize n / 6 = q at h
  generalize n % 6 = r at h hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> subst h <;> grind

theorem fermat5_thm : taut_obl_fermat5_ensures := by
  unfold taut_obl_fermat5_ensures TautObligation.fermat5_ensures TautObligation.fermat5_ensures_0 fermat5
  intro n _
  have h : n = 5 * (n / 5) + n % 5 := by omega
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  generalize n / 5 = q at h
  generalize n % 5 = r at h hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> subst h <;> grind
"#;
    fs::write(&proof_file, valid_lean_proof).unwrap();

    // Run `taut lean sync` -> compiles via `lake build`, runs kernel type-equality + `#print axioms`,
    // and seals `.taut/lean4_receipt.json` atomically!
    let sync_ok = run_taut_in(&pkg_dir, &cache_dir, &["lean", "sync"]);
    let sync_out = String::from_utf8_lossy(&sync_ok.stdout);
    let sync_err = String::from_utf8_lossy(&sync_ok.stderr);
    assert!(
        sync_ok.status.success()
            && sync_out.contains("[VERIFIED]")
            && sync_out.contains("[RECEIPT]")
            && sync_out.contains("2 verified, 0 scaffolded, 0 failed"),
        "`taut lean sync` failed:\nstdout:\n{}\nstderr:\n{}",
        sync_out,
        sync_err
    );
    assert!(receipt_path.is_file(), ".taut/lean4_receipt.json must be created");
    assert_eq!(
        fs::read_to_string(&proof_file).unwrap(),
        valid_lean_proof,
        "`taut lean sync` must NEVER overwrite existing user proofs"
    );

    let receipt = taut_verify::load_and_validate_lean4_receipt(&receipt_path)
        .expect("valid sealed taut-lean4-receipt-v1");
    assert_eq!(receipt.format, "taut-lean4-receipt-v1");
    assert_eq!(receipt.entries.len(), 2);
    assert!(receipt.entries.iter().all(|e| e.axioms_clean && e.kernel_type_checked));

    // `taut lean sync --check` & `taut lean status` MUST pass cleanly!
    let ci_chk = run_taut_in(&pkg_dir, &cache_dir, &["lean", "sync", "--check"]);
    assert!(
        ci_chk.status.success(),
        "`taut lean sync --check` failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ci_chk.stdout),
        String::from_utf8_lossy(&ci_chk.stderr)
    );
    let status_ok = run_taut_in(&pkg_dir, &cache_dir, &["lean", "status"]);
    let status_ok_out = String::from_utf8_lossy(&status_ok.stdout);
    assert!(
        status_ok.status.success()
            && status_ok_out.contains("[VERIFIED]")
            && status_ok_out.contains("verified=2, pending=0"),
        "`taut lean status` failed:\nstdout:\n{}\nstderr:\n{}",
        status_ok_out,
        String::from_utf8_lossy(&status_ok.stderr)
    );

    // 3. Positive: `taut check` discharges BOTH via `[OK:Lean4]` (`ProofTier::Lean4Verified`) AND
    //    feeds their verified `ensures` into `caller_uses_lean4`!
    let chk1 = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let chk1_out = String::from_utf8_lossy(&chk1.stdout);
    let chk1_err = String::from_utf8_lossy(&chk1.stderr);
    assert!(
        chk1.status.success()
            && chk1_out.contains("[OK:Lean4]")
            && chk1_out.contains("2 Lean4")
            && chk1_out.contains("caller_uses_lean4"),
        "expected `[OK:Lean4]` and caller reverse-feedback PASS:\nstdout:\n{}\nstderr:\n{}",
        chk1_out,
        chk1_err
    );

    // Warm cache hit check + `--json` & `--receipt-out` transparency check
    let chk2 = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let chk2_out = String::from_utf8_lossy(&chk2.stdout);
    assert!(
        chk2.status.success() && chk2_out.contains("cache=HIT"),
        "expected warm cache=HIT on unchanged re-run:\n{}",
        chk2_out
    );

    let chk_json = run_taut_in(&pkg_dir, &cache_dir, &["check", "--json"]);
    assert!(chk_json.status.success(), "check --json failed");
    let rep_val: Value = serde_json::from_slice(&chk_json.stdout).expect("parse check --json");
    let proofs = rep_val["proofs"].as_array().unwrap();
    let lean4_tiers = proofs
        .iter()
        .filter(|p| p["tier"].as_str() == Some("Lean4Verified"))
        .count();
    assert_eq!(
        lean4_tiers, 2,
        "expected 2 ProofTier::Lean4Verified entries in --json output: {:?}",
        proofs
    );

    let ver_receipt_path = tmp.join("verify_receipt.json");
    let chk_rec = run_taut_in(
        &pkg_dir,
        &cache_dir,
        &["check", "--receipt-out", ver_receipt_path.to_str().unwrap()],
    );
    assert!(chk_rec.status.success());
    let ver_rec: taut_verify::VerificationReceipt =
        serde_json::from_str(&fs::read_to_string(&ver_receipt_path).unwrap()).unwrap();
    assert_eq!(ver_rec.verdict, taut_verify::ReceiptVerdict::ProvedClean);
    assert_eq!(ver_rec.proof_summary.lean4_certified, 2);

    // 4. Negative #1 (Tampered/Drifted Taut body WITH WARM CACHE) -> MUST fail closed with E0766!
    let drifted_taut = main_src.replace(
        "n * (n + 1) * (n + 2)",
        "n * (n + 1) * (n + 2) + 1",
    );
    fs::write(&main_file, &drifted_taut).unwrap();
    let neg_taut = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let neg_taut_msg = format!(
        "{}\n{}",
        String::from_utf8_lossy(&neg_taut.stdout),
        String::from_utf8_lossy(&neg_taut.stderr)
    );
    assert!(
        !neg_taut.status.success() && neg_taut_msg.contains("E0766"),
        "Negative #1: editing Taut body MUST invalidate warm cache and fail closed with E0766:\n{}",
        neg_taut_msg
    );
    fs::write(&main_file, main_src).unwrap();
    assert!(run_taut_in(&pkg_dir, &cache_dir, &["check"]).status.success());

    // 5. Negative #2 (Tampered/Drifted `.lean` file & `sorry` injection WITH WARM CACHE) -> E0766!
    let tampered_lean = valid_lean_proof.replace("grind", "sorry");
    fs::write(&proof_file, &tampered_lean).unwrap();
    let neg_lean = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let neg_lean_msg = format!(
        "{}\n{}",
        String::from_utf8_lossy(&neg_lean.stdout),
        String::from_utf8_lossy(&neg_lean.stderr)
    );
    assert!(
        !neg_lean.status.success() && neg_lean_msg.contains("E0766"),
        "Negative #2: injecting `sorry` / editing `.lean` MUST invalidate warm cache and fail closed with E0766:\n{}",
        neg_lean_msg
    );
    fs::write(&proof_file, valid_lean_proof).unwrap();
    assert!(run_taut_in(&pkg_dir, &cache_dir, &["check"]).status.success());

    // 6. Negative #2b (Tampered `TautSpecDefs.lean` & tampered `.taut/lean4_receipt.json`) -> E0766!
    fs::write(&spec_defs_path, format!("{}\n-- tampered\n", spec_defs)).unwrap();
    let neg_defs = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let neg_defs_msg = format!(
        "{}\n{}",
        String::from_utf8_lossy(&neg_defs.stdout),
        String::from_utf8_lossy(&neg_defs.stderr)
    );
    assert!(
        !neg_defs.status.success() && neg_defs_msg.contains("E0766"),
        "tampering TautSpecDefs.lean MUST fail closed with E0766:\n{}",
        neg_defs_msg
    );
    fs::write(&spec_defs_path, &spec_defs).unwrap();

    let raw_receipt = fs::read_to_string(&receipt_path).unwrap();
    let tampered_receipt = raw_receipt.replace("\"axioms_clean\": true", "\"axioms_clean\": false");
    fs::write(&receipt_path, &tampered_receipt).unwrap();
    let neg_rec = run_taut_in(&pkg_dir, &cache_dir, &["check"]);
    let neg_rec_msg = format!(
        "{}\n{}",
        String::from_utf8_lossy(&neg_rec.stdout),
        String::from_utf8_lossy(&neg_rec.stderr)
    );
    assert!(
        !neg_rec.status.success() && neg_rec_msg.contains("E0766"),
        "tampering .taut/lean4_receipt.json MUST fail closed with E0766:\n{}",
        neg_rec_msg
    );

    // 7. `taut verify-proofs <pkg_dir> --solver lean4` regenerates `.taut/lean4_receipt.json` cleanly!
    fs::remove_file(&receipt_path).unwrap();
    let vp_out = run_taut_in(
        &pkg_dir,
        &cache_dir,
        &["verify-proofs", pkg_dir.to_str().unwrap(), "--solver", "lean4"],
    );
    assert!(
        vp_out.status.success() && receipt_path.is_file(),
        "`taut verify-proofs <pkg> --solver lean4` must regenerate receipt:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&vp_out.stdout),
        String::from_utf8_lossy(&vp_out.stderr)
    );
    assert!(
        run_taut_in(&pkg_dir, &cache_dir, &["check"]).status.success(),
        "`taut check` must pass after `taut verify-proofs --solver lean4`"
    );

    // 8. Negative #3 (Wrong theorem type cheating: `theorem fake : True := trivial` pinned to
    //    nontrivial `ensures`) -> Lean 4 kernel MUST reject `taut lean sync` fail-closed!
    let cheat_dir = tmp.join("cheat_pkg");
    let cheat_lean_dir = cheat_dir.join("proofs").join("lean4");
    fs::create_dir_all(&cheat_lean_dir).unwrap();
    fs::write(
        cheat_dir.join("taut.toml"),
        "[package]\nname = \"cheat_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        cheat_dir.join("main.taut"),
        r#"import std.verify

@verify.lean("proofs/lean4/Cheat.lean#fake")
pub pure fn cube_claim(a Int, b Int) Int
    ensures result == a * a * a + 3 * a * a * b + 3 * a * b * b + b * b * b
{
    (a + b) * (a + b) * (a + b)
}
"#,
    )
    .unwrap();
    fs::write(
        cheat_lean_dir.join("Cheat.lean"),
        "import TautSpecDefs\n\ntheorem fake : True := trivial\n",
    )
    .unwrap();
    let cheat_sync = run_taut_in(&cheat_dir, &cache_dir, &["lean", "sync"]);
    let cheat_msg = format!(
        "{}\n{}",
        String::from_utf8_lossy(&cheat_sync.stdout),
        String::from_utf8_lossy(&cheat_sync.stderr)
    );
    assert!(
        !cheat_sync.status.success(),
        "Negative #3: pinning `theorem fake : True := trivial` MUST be rejected by Lean 4 kernel:\n{}",
        cheat_msg
    );
    assert!(
        !cheat_dir.join(".taut").join("lean4_receipt.json").exists(),
        "failed kernel type-equality audit MUST NOT write `.taut/lean4_receipt.json`"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lsp_bidirectional_lean4_goto_def_hover_and_code_action_e2e() {
    if !has_live_lean4() {
        eprintln!("SKIP: `lean` / `lake` not found on PATH");
        return;
    }
    let tmp = std::env::temp_dir().join(format!(
        "taut_bidir_lean4_lsp_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let pkg_dir = tmp.join("lsp_pkg");
    let cache_dir = tmp.join("cache");
    let lean_dir = pkg_dir.join("proofs").join("lean4");
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"lsp_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let src = r#"import std.verify

@verify.lean("proofs/lean4/NavProofs.lean#sq_cube_thm")
pub pure fn sq_cube(a Int, b Int) Int
    ensures result == a * a * a + 3 * a * a * b + 3 * a * b * b + b * b * b
{
    (a + b) * (a + b) * (a + b)
}

pub pure fn unannotated_hard(a Int, b Int) Int
    ensures result == a * a * a + 3 * a * a * b + 3 * a * b * b + b * b * b
{
    (a + b) * (a + b) * (a + b)
}
"#;
    let src_path = pkg_dir.join("main.taut");
    fs::write(&src_path, src).unwrap();

    let lean_src = r#"import TautSpecDefs
open TautSpec_main

-- comment mentioning theorem sq_cube_thm (must be ignored by goto-definition)
theorem helper_zero : (0 : Int) = 0 := rfl

theorem sq_cube_thm : TautObligation.sq_cube_ensures := by
  unfold TautObligation.sq_cube_ensures TautObligation.sq_cube_ensures_0 sq_cube
  intro a b
  grind
"#;
    let proof_path = lean_dir.join("NavProofs.lean");
    fs::write(&proof_path, lean_src).unwrap();

    let canon_src = fs::canonicalize(&src_path).unwrap();
    let canon_proof = fs::canonicalize(&proof_path).unwrap();
    let uri = format!("file://{}", canon_src.display());
    let expected_proof_uri = format!("file://{}", canon_proof.display());

    let attr_line = src
        .lines()
        .position(|l| l.contains("@verify.lean(\"proofs/lean4/NavProofs.lean#sq_cube_thm\")"))
        .unwrap();
    let attr_str_col = src
        .lines()
        .nth(attr_line)
        .unwrap()
        .find("NavProofs.lean#sq_cube_thm")
        .unwrap()
        + 16; // inside `sq_cube_thm`
    let expected_thm_line = lean_src
        .lines()
        .position(|l| l.starts_with("theorem sq_cube_thm"))
        .unwrap() as u64;
    let hard_body_line = src
        .lines()
        .enumerate()
        .filter(|(_, l)| l.contains("(a + b) * (a + b) * (a + b)"))
        .last()
        .unwrap()
        .0;

    let build_reqs = || {
        vec![
            json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "rootUri": format!("file://{}", pkg_dir.display()) } }),
            json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }),
            json!({
                "jsonrpc": "2.0", "method": "textDocument/didOpen",
                "params": { "textDocument": { "uri": uri, "languageId": "taut", "version": 1, "text": src } }
            }),
            // id 2: go-to-definition on `"proofs/lean4/NavProofs.lean#sq_cube_thm"`
            json!({
                "jsonrpc": "2.0", "id": 2, "method": "textDocument/definition",
                "params": { "textDocument": { "uri": uri }, "position": { "line": attr_line, "character": attr_str_col } }
            }),
            // id 3: hover on `@verify.lean("proofs/lean4/NavProofs.lean#sq_cube_thm")`
            json!({
                "jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
                "params": { "textDocument": { "uri": uri }, "position": { "line": attr_line, "character": attr_str_col } }
            }),
            // id 4: codeAction on `V1004` / `E0766` for `unannotated_hard`
            json!({
                "jsonrpc": "2.0", "id": 4, "method": "textDocument/codeAction",
                "params": {
                    "textDocument": { "uri": uri },
                    "range": {
                        "start": { "line": hard_body_line, "character": 0 },
                        "end": { "line": hard_body_line, "character": 30 }
                    },
                    "context": {
                        "diagnostics": [{
                            "code": "V1004",
                            "range": {
                                "start": { "line": hard_body_line, "character": 4 },
                                "end": { "line": hard_body_line, "character": 25 }
                            },
                            "message": "ensures unknown"
                        }]
                    }
                }
            }),
            json!({ "jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": null }),
            json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
        ]
    };

    // Phase 1: Before `taut lean sync` -> goto-def ALREADY jumps to exact `theorem sq_cube_thm`,
    // hover reports missing/stale receipt, and codeAction offers unified `@verify.lean(...)` quickfix!
    let resp_pre = run_lsp_session(&pkg_dir, &cache_dir, &build_reqs());
    let def_loc = &response_by_id(&resp_pre, 2)["result"];
    assert_eq!(
        def_loc["uri"].as_str(),
        Some(expected_proof_uri.as_str()),
        "goto-definition must jump to NavProofs.lean, got: {:?}",
        def_loc
    );
    assert_eq!(
        def_loc["range"]["start"]["line"].as_u64(),
        Some(expected_thm_line),
        "goto-definition must land on exact `theorem sq_cube_thm` line (ignoring comments), got: {:?}",
        def_loc
    );

    let hover_pre = response_by_id(&resp_pre, 3)["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown on @verify.lean");
    assert!(
        hover_pre.contains("Receipt missing/stale") && hover_pre.contains("taut lean sync"),
        "expected missing/stale receipt hover before sync, got:\n{}",
        hover_pre
    );

    let acts = response_by_id(&resp_pre, 4)["result"].as_array().unwrap();
    let sync_act = acts
        .iter()
        .find(|a| {
            a["title"].as_str()
                == Some("Add @verify.lean(...) and discharge via Lean 4 (taut lean sync)")
        })
        .unwrap_or_else(|| panic!("missing unified lean sync code action: {:?}", acts));
    let new_text = sync_act["edit"]["changes"][&uri][0]["newText"]
        .as_str()
        .unwrap();
    assert!(
        new_text.contains("@verify.lean(\"proofs/lean4/") && new_text.contains("#unannotated_hard_proved\")"),
        "unexpected unified code action edit: {:?}",
        new_text
    );

    // Phase 2: Run `taut lean sync` -> fresh LSP hover shows `Lean 4 Kernel Verified [0 sorry, axioms clean]`!
    let sync_res = run_taut_in(&pkg_dir, &cache_dir, &["lean", "sync"]);
    assert!(
        sync_res.status.success(),
        "taut lean sync failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&sync_res.stdout),
        String::from_utf8_lossy(&sync_res.stderr)
    );
    let resp_post = run_lsp_session(&pkg_dir, &cache_dir, &build_reqs());
    let hover_post = response_by_id(&resp_post, 3)["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown on synced @verify.lean");
    assert!(
        hover_post.contains("Lean 4 Kernel Verified [0 sorry, axioms clean]"),
        "expected verified Lean 4 hover after sync, got:\n{}",
        hover_post
    );

    // Phase 3: Tamper `.lean` file -> hover immediately reverts to stale!
    fs::write(&proof_path, lean_src.replace("grind", "sorry")).unwrap();
    let resp_stale = run_lsp_session(&pkg_dir, &cache_dir, &build_reqs());
    let hover_stale = response_by_id(&resp_stale, 3)["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown on stale @verify.lean");
    assert!(
        hover_stale.contains("Receipt missing/stale")
            && !hover_stale.contains("Lean 4 Kernel Verified"),
        "tampering .lean file MUST revert hover to stale:\n{}",
        hover_stale
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn r1_p1_soundness_regressions_e2e() {
    if !has_live_lean4() {
        eprintln!("SKIP: `lean` / `lake` not found on PATH");
        return;
    }
    let tmp = std::env::temp_dir().join(format!(
        "taut_r1_p1_regs_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let cache_dir = tmp.join("cache");

    // -------------------------------------------------------------------------
    // P1-1: Custom `lakefile.toml` with `srcDir = "alt"` MUST fall back to
    // single-source inline audit of the exact hashed files (never compiling a
    // decoy `alt/MyProofs.lean` instead of `proofs/lean4/MyProofs.lean`!).
    // -------------------------------------------------------------------------
    {
        let pkg = tmp.join("p1_1_srcdir");
        let lean_dir = pkg.join("proofs").join("lean4");
        let alt_dir = lean_dir.join("alt");
        fs::create_dir_all(&alt_dir).unwrap();
        fs::write(
            pkg.join("taut.toml"),
            "[package]\nname = \"p1_1_srcdir\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(
            pkg.join("main.taut"),
            r#"import std.verify

@verify.lean("proofs/lean4/MyProofs.lean#cube_div6_thm")
pub pure fn cube_div6(n Int) Int
    requires n >= 0
    ensures result % 6 == 0
{
    n * (n + 1) * (n + 2)
}

pub fn main() Int { cube_div6(3) }
"#,
        )
        .unwrap();
        fs::write(lean_dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            lean_dir.join("lakefile.toml"),
            "name = \"custom_proofs\"\nversion = \"0.1.0\"\nsrcDir = \"alt\"\n\n[[lean_lib]]\nname = \"TautSpecDefs\"\n\n[[lean_lib]]\nname = \"MyProofs\"\n",
        )
        .unwrap();
        // Decoy valid proof placed ONLY under `alt/` while the real hashed file `proofs/lean4/MyProofs.lean`
        // has a wrong proof (`True := trivial`). If Lake built `alt/` it would falsely succeed!
        let valid_proof = r#"import TautSpecDefs
open TautSpec_main

theorem cube_div6_thm : TautObligation.cube_div6_ensures := by
  unfold TautObligation.cube_div6_ensures TautObligation.cube_div6_ensures_0 cube_div6
  intro n _
  have h : n = 6 * (n / 6) + n % 6 := by omega
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  generalize n / 6 = q at h
  generalize n % 6 = r at h hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> subst h <;> grind
"#;
        fs::write(alt_dir.join("MyProofs.lean"), valid_proof).unwrap();
        fs::write(
            alt_dir.join("TautSpecDefs.lean"),
            "namespace TautSpec_main\ndef cube_div6 (n : Int) : Int := n * (n + 1) * (n + 2)\nend TautSpec_main\nnamespace TautObligation\ndef cube_div6_ensures_0 : Prop := ∀ n : Int, n ≥ 0 → TautSpec_main.cube_div6 n % 6 = 0\ndef cube_div6_ensures : Prop := cube_div6_ensures_0\nend TautObligation\n",
        )
        .unwrap();
        fs::write(
            lean_dir.join("MyProofs.lean"),
            "import TautSpecDefs\ntheorem cube_div6_thm : True := trivial\n",
        )
        .unwrap();

        let bad_sync = run_taut_in(&pkg, &cache_dir, &["lean", "sync"]);
        assert!(
            !bad_sync.status.success(),
            "P1-1: custom `srcDir` MUST NOT let decoy `alt/MyProofs.lean` pass when hashed `proofs/lean4/MyProofs.lean` is wrong:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&bad_sync.stdout),
            String::from_utf8_lossy(&bad_sync.stderr)
        );

        // Now write the REAL proof to `proofs/lean4/MyProofs.lean` -> inline fallback MUST succeed!
        fs::write(lean_dir.join("MyProofs.lean"), valid_proof).unwrap();
        let ok_sync = run_taut_in(&pkg, &cache_dir, &["lean", "sync"]);
        assert!(
            ok_sync.status.success(),
            "P1-1: custom `srcDir` inline fallback MUST succeed on real proof:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&ok_sync.stdout),
            String::from_utf8_lossy(&ok_sync.stderr)
        );
        let ok_chk = run_taut_in(&pkg, &cache_dir, &["check"]);
        assert!(
            ok_chk.status.success()
                && String::from_utf8_lossy(&ok_chk.stdout).contains("[OK:Lean4]"),
            "P1-1: `taut check` must pass with [OK:Lean4]:\n{}",
            String::from_utf8_lossy(&ok_chk.stdout)
        );
    }

    // -------------------------------------------------------------------------
    // P1-2: `--fn` filter preserves untouched receipt entries, AND multi-target
    // sync across two separate targets sharing one `.taut/lean4_receipt.json`
    // accumulates all entries without clobbering.
    // -------------------------------------------------------------------------
    {
        let ws = tmp.join("p1_2_merge");
        let lean_dir = ws.join("proofs").join("lean4");
        fs::create_dir_all(&lean_dir).unwrap();
        // Standalone `.taut` files (no `taut.toml`) so `a.taut` and `b.taut` load as two
        // distinct `Program`s that share `<ws>/.taut/lean4_receipt.json` and `<ws>/proofs/lean4/`.
        fs::write(
            ws.join("a.taut"),
            r#"import std.verify

@verify.lean("proofs/lean4/ProofA.lean#cube_div6_thm")
pub pure fn cube_div6(n Int) Int
    requires n >= 0
    ensures result % 6 == 0
{
    n * (n + 1) * (n + 2)
}

@verify.lean("proofs/lean4/ProofA.lean#fermat5_thm")
pub pure fn fermat5(n Int) Int
    requires n >= 0
    ensures result % 5 == 0
{
    n * n * n * n * n - n
}
"#,
        )
        .unwrap();
        fs::write(
            ws.join("b.taut"),
            r#"import std.verify

@verify.lean("proofs/lean4/ProofB.lean#pair_div2_thm")
pub pure fn pair_div2(n Int) Int
    requires n >= 0
    ensures result % 2 == 0
{
    n * (n + 1)
}
"#,
        )
        .unwrap();
        fs::write(
            lean_dir.join("ProofA.lean"),
            r#"import TautSpecDefs
open TautSpec_a

theorem cube_div6_thm : TautObligation.cube_div6_ensures := by
  unfold TautObligation.cube_div6_ensures TautObligation.cube_div6_ensures_0 cube_div6
  intro n _
  have h : n = 6 * (n / 6) + n % 6 := by omega
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  generalize n / 6 = q at h
  generalize n % 6 = r at h hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> subst h <;> grind

theorem fermat5_thm : TautObligation.fermat5_ensures := by
  unfold TautObligation.fermat5_ensures TautObligation.fermat5_ensures_0 fermat5
  intro n _
  have h : n = 5 * (n / 5) + n % 5 := by omega
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  generalize n / 5 = q at h
  generalize n % 5 = r at h hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> subst h <;> grind
"#,
        )
        .unwrap();
        fs::write(
            lean_dir.join("ProofB.lean"),
            r#"import TautSpecDefs
open TautSpec_b

theorem pair_div2_thm : TautObligation.pair_div2_ensures := by
  unfold TautObligation.pair_div2_ensures TautObligation.pair_div2_ensures_0 pair_div2
  intro n _
  have h : n = 2 * (n / 2) + n % 2 := by omega
  have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
  generalize n / 2 = q at h
  generalize n % 2 = r at h hr
  rcases hr with rfl | rfl <;> subst h <;> grind
"#,
        )
        .unwrap();

        // Multi-target sync across `a.taut` + `b.taut` sharing one `.taut/lean4_receipt.json`
        let sync_both = run_taut_in(&ws, &cache_dir, &["lean", "sync", "a.taut", "b.taut"]);
        assert!(
            sync_both.status.success(),
            "P1-2: multi-target sync failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&sync_both.stdout),
            String::from_utf8_lossy(&sync_both.stderr)
        );
        let receipt_path = ws.join(".taut").join("lean4_receipt.json");
        let rec = taut_verify::load_and_validate_lean4_receipt(&receipt_path).unwrap();
        let names: Vec<&str> = rec.entries.iter().map(|e| e.fn_name.as_str()).collect();
        assert_eq!(
            names,
            vec!["cube_div6", "fermat5", "pair_div2"],
            "P1-2: multi-target sync must accumulate ALL 3 functions without clobbering"
        );
        assert!(
            run_taut_in(&ws, &cache_dir, &["lean", "sync", "a.taut", "b.taut", "--check"])
                .status
                .success(),
            "P1-2: multi-target `--check` must pass"
        );

        // Filtered `--fn cube_div6` sync MUST preserve `fermat5` AND `pair_div2` in receipt!
        let sync_one = run_taut_in(&ws, &cache_dir, &["lean", "sync", "a.taut", "--fn", "cube_div6"]);
        assert!(
            sync_one.status.success(),
            "P1-2: `--fn cube_div6` sync failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&sync_one.stdout),
            String::from_utf8_lossy(&sync_one.stderr)
        );
        let rec_after = taut_verify::load_and_validate_lean4_receipt(&receipt_path).unwrap();
        let names_after: Vec<&str> = rec_after.entries.iter().map(|e| e.fn_name.as_str()).collect();
        assert_eq!(
            names_after,
            vec!["cube_div6", "fermat5", "pair_div2"],
            "P1-2: `--fn` sync MUST preserve untouched entries in `.taut/lean4_receipt.json`"
        );
        assert!(
            run_taut_in(&ws, &cache_dir, &["lean", "sync", "a.taut", "--fn", "cube_div6", "--check"])
                .status
                .success(),
            "P1-2: `--fn cube_div6 --check` must pass"
        );
        assert!(run_taut_in(&ws, &cache_dir, &["check", "a.taut"]).status.success());
        assert!(run_taut_in(&ws, &cache_dir, &["check", "b.taut"]).status.success());
    }

    // -------------------------------------------------------------------------
    // P1-3: Multi-module `import TautSpecDefs HelperA HelperB` + warm cache invalidation
    // EVEN when `receipt.spec_defs_path` is empty!
    // -------------------------------------------------------------------------
    {
        let pkg = tmp.join("p1_3_multi_import");
        let lean_dir = pkg.join("proofs").join("lean4");
        fs::create_dir_all(&lean_dir).unwrap();
        fs::write(
            pkg.join("taut.toml"),
            "[package]\nname = \"p1_3_multi_import\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(
            pkg.join("main.taut"),
            r#"import std.verify

@verify.lean("proofs/lean4/MultiImp.lean#cube_div6_thm")
pub pure fn cube_div6(n Int) Int
    requires n >= 0
    ensures result % 6 == 0
{
    n * (n + 1) * (n + 2)
}

pub fn main() Int { cube_div6(5) }
"#,
        )
        .unwrap();
        fs::write(lean_dir.join("HelperA.lean"), "theorem helper_a : (0 : Int) = 0 := rfl\n")
            .unwrap();
        let helper_c_path = lean_dir.join("HelperC.lean");
        let helper_c_src = r#"theorem helper_c_div6 (n : Int) : n * (n + 1) * (n + 2) % 6 = 0 := by
  have h : n = 6 * (n / 6) + n % 6 := by omega
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  generalize n / 6 = q at h
  generalize n % 6 = r at h hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> subst h <;> grind
"#;
        fs::write(&helper_c_path, helper_c_src).unwrap();
        fs::write(
            lean_dir.join("HelperB.lean"),
            "import HelperC\ntheorem helper_b_div6 (n : Int) : n * (n + 1) * (n + 2) % 6 = 0 := helper_c_div6 n\n",
        )
        .unwrap();
        fs::write(
            lean_dir.join("MultiImp.lean"),
            "import TautSpecDefs\nimport HelperA\nimport HelperB\nopen TautSpec_main\n\ntheorem cube_div6_thm : TautObligation.cube_div6_ensures := by\n  unfold TautObligation.cube_div6_ensures TautObligation.cube_div6_ensures_0 cube_div6\n  intro n _\n  exact helper_b_div6 n\n",
        )
        .unwrap();

        let sync_res = run_taut_in(&pkg, &cache_dir, &["lean", "sync"]);
        assert!(
            sync_res.status.success(),
            "P1-3: transitive helper import sync failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&sync_res.stdout),
            String::from_utf8_lossy(&sync_res.stderr)
        );
        let receipt_path = pkg.join(".taut").join("lean4_receipt.json");
        let mut rec = taut_verify::load_and_validate_lean4_receipt(&receipt_path).unwrap();
        let imp_paths: Vec<&str> = rec.entries[0]
            .imported_lean_files
            .iter()
            .map(|(p, _)| p.as_str())
            .collect();
        assert_eq!(
            imp_paths,
            vec![
                "proofs/lean4/HelperA.lean",
                "proofs/lean4/HelperB.lean",
                "proofs/lean4/HelperC.lean",
            ],
            "P1-3: all direct & transitive helper modules must be hashed in receipt"
        );

        // Reseal receipt with empty `spec_defs_path` to test `db.rs` hashing of `imported_lean_files`
        // outside `if !rec.spec_defs_path.is_empty()`!
        rec.spec_defs_path.clear();
        rec.spec_defs_sha256.clear();
        taut_verify::seal_lean4_receipt(&mut rec);
        taut_verify::write_lean4_receipt_atomic(&receipt_path, &rec).unwrap();

        let warm1 = run_taut_in(&pkg, &cache_dir, &["check"]);
        assert!(warm1.status.success());
        let warm2 = run_taut_in(&pkg, &cache_dir, &["check"]);
        assert!(
            warm2.status.success() && String::from_utf8_lossy(&warm2.stdout).contains("cache=HIT"),
            "expected warm cache hit before helper tamper:\n{}",
            String::from_utf8_lossy(&warm2.stdout)
        );

        // Edit transitive `HelperC.lean` -> MUST invalidate warm cache even with empty `spec_defs_path` & fail E0766!
        fs::write(&helper_c_path, format!("{}\n-- modified helper\n", helper_c_src)).unwrap();
        let after_tamper = run_taut_in(&pkg, &cache_dir, &["check"]);
        let tamper_msg = format!(
            "{}\n{}",
            String::from_utf8_lossy(&after_tamper.stdout),
            String::from_utf8_lossy(&after_tamper.stderr)
        );
        assert!(
            !after_tamper.status.success() && tamper_msg.contains("E0766"),
            "P1-3: editing transitive HelperC.lean MUST invalidate warm cache (even with empty spec_defs_path) and fail closed with E0766:\n{}",
            tamper_msg
        );
    }

    // -------------------------------------------------------------------------
    // P1-5: Early `return` consistency:
    //  (a) `@verify.lean("...lean#...")` with early `return` + valid receipt PASSES `[OK:Lean4]`.
    //  (b) `@verify.lean("...lean#...")` with NO receipt & violating early `return` FAILS CLOSED `E0766`
    //      (never silently skipping early-return `ensures`!).
    // -------------------------------------------------------------------------
    {
        let pkg = tmp.join("p1_5_early_ret");
        let lean_dir = pkg.join("proofs").join("lean4");
        fs::create_dir_all(&lean_dir).unwrap();
        fs::write(
            pkg.join("taut.toml"),
            "[package]\nname = \"p1_5_early_ret\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(
            pkg.join("main.taut"),
            r#"import std.verify

@verify.lean("proofs/lean4/EarlyRet.lean#pin_early_thm")
pub pure fn pin_early(n Int) Int
    requires n >= 0
    ensures result % 6 == 0
{
    return n * (n + 1) * (n + 2)
}

pub fn main() Int { pin_early(4) }
"#,
        )
        .unwrap();
        fs::write(
            lean_dir.join("EarlyRet.lean"),
            r#"import TautSpecDefs
open TautSpec_main

theorem pin_early_thm : TautObligation.pin_early_ensures := by
  unfold TautObligation.pin_early_ensures TautObligation.pin_early_ensures_0 pin_early
  intro n _
  have h : n = 6 * (n / 6) + n % 6 := by omega
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  generalize n / 6 = q at h
  generalize n % 6 = r at h hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> subst h <;> grind
"#,
        )
        .unwrap();

        let sync_res = run_taut_in(&pkg, &cache_dir, &["lean", "sync"]);
        assert!(
            sync_res.status.success(),
            "P1-5a: early-return @verify.lean sync failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&sync_res.stdout),
            String::from_utf8_lossy(&sync_res.stderr)
        );
        let chk_pin = run_taut_in(&pkg, &cache_dir, &["check"]);
        let chk_pin_out = String::from_utf8_lossy(&chk_pin.stdout);
        assert!(
            chk_pin.status.success() && chk_pin_out.contains("[OK:Lean4]"),
            "P1-5a: early-return @verify.lean with valid receipt MUST pass with [OK:Lean4]:\nstdout:\n{}\nstderr:\n{}",
            chk_pin_out,
            String::from_utf8_lossy(&chk_pin.stderr)
        );

        // P1-5b: `@verify.lean("...")` with NO receipt and violating early `return` + valid tail
        // MUST FAIL CLOSED with `E0766` (must NOT skip early-return `ensures`!).
        let bad_pkg = tmp.join("p1_5_bad_early");
        fs::create_dir_all(&bad_pkg).unwrap();
        fs::write(
            bad_pkg.join("taut.toml"),
            "[package]\nname = \"p1_5_bad_early\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(
            bad_pkg.join("main.taut"),
            r#"import std.verify

@verify.lean("proofs/lean4/Missing.lean#missing_thm")
pub pure fn bad_early_with_tail(n Int) Int
    requires n >= 0
    ensures result % 6 == 0
{
    if n == 0 {
        return 1
    }
    0
}

@verify.lean("proofs/lean4/Missing.lean#missing_thm2")
pub pure fn bad_early_only(n Int) Int
    requires n >= 0
    ensures result % 6 == 0
{
    return n * (n + 1) * (n + 2)
}

pub fn main() Int { bad_early_with_tail(1) + bad_early_only(1) }
"#,
        )
        .unwrap();
        let chk_bad = run_taut_in(&bad_pkg, &cache_dir, &["check"]);
        let chk_bad_msg = format!(
            "{}\n{}",
            String::from_utf8_lossy(&chk_bad.stdout),
            String::from_utf8_lossy(&chk_bad.stderr)
        );
        let e0766_count = chk_bad_msg.matches("E0766").count();
        assert!(
            !chk_bad.status.success() && e0766_count >= 2,
            "P1-5b: `@verify.lean` without receipt MUST check early `return` ensures and emit E0766 for BOTH functions (got count={}):\n{}",
            e0766_count,
            chk_bad_msg
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
