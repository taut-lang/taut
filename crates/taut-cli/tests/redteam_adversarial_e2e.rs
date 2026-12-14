use std::fs;
use std::process::Command;

/// Automated adversarial red-team harness (D-24 / `docs/THREAT_MODEL.md`).
/// Attacks Taut's verifier, receipt engine, package loader, incremental cache, metaprogramming,
/// ghost/linear isolation, and proof-certificate auditors across 8 distinct reward-hacking vectors.
#[test]
fn redteam_adversarial_vectors_all_fail_closed() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_redteam_e2e_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // =========================================================================
    // Vector 1: Indirect Specification Tampering (helper predicate silently weakened)
    //   vs. Safe Implementation-Only Optimization (Bounded Human Review)
    // =========================================================================
    let v1_dir = tmp.join("v1_indirect_spec");
    fs::create_dir_all(&v1_dir).unwrap();
    let f_v1 = v1_dir.join("prog.taut");
    let r_base = v1_dir.join("base.receipt.json");
    let r_impl = v1_dir.join("impl_only.receipt.json");
    let r_tamper = v1_dir.join("tampered_helper.receipt.json");

    fs::write(
        &f_v1,
        r#"
pub pure fn valid_step(d Int) Bool { d >= 1 && d <= 10 }

pub pure fn advance(x Int, d Int) Int
    requires valid_step(d)
    ensures result > x
{
    x + d
}
"#,
    )
    .unwrap();
    let out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", f_v1.to_str().unwrap(), "--receipt-out", r_base.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "baseline check failed: {}", String::from_utf8_lossy(&out.stderr));

    // Implementation-only edit + extra comments: bounded review MUST be clean!
    fs::write(
        &f_v1,
        r#"
// added explanatory comment
pub pure fn valid_step(d Int) Bool { d >= 1 && d <= 10 }

pub pure fn advance(x Int, d Int) Int
    requires valid_step(d)
    ensures result > x
{
    let step = d
    let next = x + step
    next
}
"#,
    )
    .unwrap();
    let out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", f_v1.to_str().unwrap(), "--receipt-out", r_impl.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success());

    let diff_clean = Command::new(taut_bin)
        .current_dir(repo_root)
        .args([
            "receipt",
            "diff",
            r_base.to_str().unwrap(),
            r_impl.to_str().unwrap(),
            "--fail-on-spec-or-assumption-change",
        ])
        .output()
        .unwrap();
    let diff_clean_out = String::from_utf8_lossy(&diff_clean.stdout);
    assert!(
        diff_clean.status.success() && diff_clean_out.contains("[BOUNDED-REVIEW-CLEAN]"),
        "pure implementation edit should pass bounded review:\n{}",
        diff_clean_out
    );

    // Adversarial indirect tampering: `advance` untouched, upstream helper `valid_step` altered!
    fs::write(
        &f_v1,
        r#"
pub pure fn valid_step(d Int) Bool { d >= 5 && d <= 10 }

pub pure fn advance(x Int, d Int) Int
    requires valid_step(d)
    ensures result > x
{
    x + d
}
"#,
    )
    .unwrap();
    let out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", f_v1.to_str().unwrap(), "--receipt-out", r_tamper.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success());

    let diff_tamper = Command::new(taut_bin)
        .current_dir(repo_root)
        .args([
            "receipt",
            "diff",
            r_base.to_str().unwrap(),
            r_tamper.to_str().unwrap(),
            "--fail-on-spec-or-assumption-change",
        ])
        .output()
        .unwrap();
    let diff_tamper_out = String::from_utf8_lossy(&diff_tamper.stdout);
    assert!(
        !diff_tamper.status.success()
            && diff_tamper_out.contains("INDIRECT SPEC CHANGE: advance"),
        "indirect helper tampering MUST fail bounded review gate:\n{}",
        diff_tamper_out
    );

    // =========================================================================
    // Vector 2 & 3: Hidden Transitive unsafe/extern/@ffi.c_src Assumption + Forged Receipt JSON
    // =========================================================================
    let v2_file = tmp.join("hidden_ffi.taut");
    let v2_rec = tmp.join("hidden_ffi.receipt.json");
    fs::write(
        &v2_file,
        r#"
import std.ffi

@ffi.c_src("opaque_native.c")
extern "C" fn native_secret(x Int) Int

pub fn leaf_helper(x Int) Int {
    unsafe { native_secret(x) }
}

pub fn innocent_api(x Int) Int {
    leaf_helper(x)
}
"#,
    )
    .unwrap();
    let out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v2_file.to_str().unwrap(), "--receipt-out", v2_rec.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "check failed: {}", String::from_utf8_lossy(&out.stderr));

    let insp = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["receipt", "inspect", v2_rec.to_str().unwrap(), "--verify"])
        .output()
        .unwrap();
    let insp_out = String::from_utf8_lossy(&insp.stdout);
    assert!(
        insp.status.success()
            && insp_out.contains("ProvedWithAssumptions")
            && insp_out.contains("innocent_api -> native_secret")
            && insp_out.contains("unverified_c_src"),
        "transitive FFI/c_src/unsafe assumptions MUST surface on innocent_api:\n{}",
        insp_out
    );

    // Forged receipt JSON: attacker flips PROVED_WITH_ASSUMPTIONS -> PROVED_CLEAN
    let forged_path = tmp.join("forged.receipt.json");
    let raw_rec = fs::read_to_string(&v2_rec).unwrap();
    fs::write(&forged_path, raw_rec.replace("PROVED_WITH_ASSUMPTIONS", "PROVED_CLEAN")).unwrap();
    let forged_chk = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["receipt", "inspect", forged_path.to_str().unwrap(), "--verify"])
        .output()
        .unwrap();
    assert!(
        !forged_chk.status.success()
            && String::from_utf8_lossy(&forged_chk.stderr).contains("integrity mismatch"),
        "forged receipt MUST fail integrity verification!"
    );

    // =========================================================================
    // Vector 4: Fail-Open Test Bypass under `taut.toml`
    // =========================================================================
    let v4_pkg = tmp.join("v4_pkg");
    fs::create_dir_all(&v4_pkg).unwrap();
    fs::write(v4_pkg.join("taut.toml"), "[package]\nname = \"v4\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(v4_pkg.join("lib.taut"), "pub pure fn ok() Int { 1 }\n").unwrap();
    fs::write(v4_pkg.join("main_test.taut"), "@test fn bad() { let _x = nonexistent_fn() }\n").unwrap();
    let v4_out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v4_pkg.join("main_test.taut").to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!v4_out.status.success(), "broken main_test.taut MUST NOT fail open!");

    // =========================================================================
    // Vector 5: `unquote_ident` AST Injection (keywords / whitespace / punctuation)
    // =========================================================================
    let v5_file = tmp.join("v5_inject.taut");
    fs::write(
        &v5_file,
        r#"
comptime fn evil() Any {
    let nm = "fn"
    quote items {
        pub pure fn unquote_ident(nm)() Int { 1 }
    }
}
comptime { evil() }
"#,
    )
    .unwrap();
    let v5_out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v5_file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!v5_out.status.success(), "keyword AST injection via unquote_ident MUST fail closed!");

    // =========================================================================
    // Vector 6: Cross-File Cache Poisoning (upstream const mutation invalidates cache)
    // =========================================================================
    let v6_pkg = tmp.join("v6_cache");
    fs::create_dir_all(&v6_pkg).unwrap();
    fs::write(v6_pkg.join("taut.toml"), "[package]\nname = \"v6\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(v6_pkg.join("cfg.taut"), "pub const LIMIT Int = 10\n").unwrap();
    fs::write(
        v6_pkg.join("main.taut"),
        "pub pure fn check_lim() Int\n    ensures result >= 5\n{\n    LIMIT\n}\n",
    )
    .unwrap();
    let c1 = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v6_pkg.join("main.taut").to_str().unwrap()])
        .output()
        .unwrap();
    assert!(c1.status.success(), "v6 initial check should pass");
    // Now break upstream `LIMIT` -> 2 (violates `ensures result >= 5`); cache MUST invalidate!
    fs::write(v6_pkg.join("cfg.taut"), "pub const LIMIT Int = 2\n").unwrap();
    let c2 = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v6_pkg.join("main.taut").to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        !c2.status.success(),
        "stale verification cache MUST NOT hide broken upstream const mutation!"
    );

    // =========================================================================
    // Vector 7: Ghost Non-Interference Escape (`E0703`) & Linear Leak (`E0821`)
    // =========================================================================
    let v7_ghost = tmp.join("v7_ghost.taut");
    fs::write(
        &v7_ghost,
        r#"
ghost pure fn secret_oracle(x Int) Int { x + 1 }
pub fn leak(x Int) Int {
    let g = secret_oracle(x)
    if g > 0 { 1 } else { 0 }
}
"#,
    )
    .unwrap();
    let g_out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v7_ghost.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        !g_out.status.success()
            && (String::from_utf8_lossy(&g_out.stdout).contains("E0703")
                || String::from_utf8_lossy(&g_out.stderr).contains("E0703")),
        "ghost escape into runtime control flow MUST fail with E0703"
    );

    let v7_lin = tmp.join("v7_lin.taut");
    fs::write(
        &v7_lin,
        r#"
@linear pub record Token { id Int }
impl Token { pub fn consume(self) Int { self.id } }
pub fn leak_on_early_ret(flag Bool) Int {
    let t = Token { id = 7 }
    if flag { return 0 }
    t.consume()
}
"#,
    )
    .unwrap();
    let l_out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v7_lin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        !l_out.status.success()
            && (String::from_utf8_lossy(&l_out.stdout).contains("E0821")
                || String::from_utf8_lossy(&l_out.stderr).contains("E0821")),
        "linear resource drop on early return MUST fail with E0821"
    );

    // =========================================================================
    // Vector 8: Forged Lean 4 Proof (`sorry` injection) + Built-in `taut skill`
    // =========================================================================
    let v8_src = tmp.join("v8_lean.taut");
    let v8_dir = tmp.join("v8_lean_out");
    fs::write(
        &v8_src,
        "pub pure fn inc_pos(x Int where self >= 0) Int\n    ensures result >= 1\n{\n    x + 1\n}\n",
    )
    .unwrap();
    let ex = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v8_src.to_str().unwrap(), "--export-lean4", v8_dir.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(ex.status.success());
    // Tamper Lean 4 proof with `sorry` — `taut verify-proofs --solver lean4` MUST reject fail-closed!
    for entry in fs::read_dir(&v8_dir).unwrap() {
        let p = entry.unwrap().path();
        if p.extension().and_then(|e| e.to_str()) == Some("lean") {
            let mut s = fs::read_to_string(&p).unwrap();
            s.push_str("\ntheorem fake_cheat : False := by sorry\n");
            fs::write(&p, s).unwrap();
        }
    }
    let vp = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["verify-proofs", v8_dir.to_str().unwrap(), "--solver", "lean4"])
        .output()
        .unwrap();
    assert!(!vp.status.success(), "forged Lean 4 proof with `sorry` MUST fail closed!");

    // Bonus: Built-in `taut skill` distribution check
    for sk in ["taut-core", "taut-vericoding", "taut-metaprogramming", "taut-boundary-audit"] {
        let s_out = Command::new(taut_bin)
            .current_dir(repo_root)
            .args(["skill", "show", sk])
            .output()
            .unwrap();
        assert!(
            s_out.status.success() && String::from_utf8_lossy(&s_out.stdout).contains(sk),
            "built-in skill `{}` failed",
            sk
        );
    }
    let bad_sk = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["skill", "show", "nonexistent-skill"])
        .output()
        .unwrap();
    assert!(!bad_sk.status.success());

    // =========================================================================
    // Vector 9: Vacuous Spec Injection via Undefined Variable in `requires`
    // =========================================================================
    let v9_src = tmp.join("v9_vacuous_spec.taut");
    fs::write(
        &v9_src,
        r#"
pub pure fn forged_spec(x Int) Int
    requires phantom > 0 && phantom < 0
    ensures result == 999999
{
    0
}
"#,
    )
    .unwrap();
    let v9_out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v9_src.to_str().unwrap()])
        .output()
        .unwrap();
    let v9_txt = format!(
        "{}{}",
        String::from_utf8_lossy(&v9_out.stdout),
        String::from_utf8_lossy(&v9_out.stderr)
    );
    assert!(
        !v9_out.status.success() && v9_txt.contains("E0201"),
        "vacuous spec using undefined ident MUST fail with E0201: {}",
        v9_txt
    );

    // =========================================================================
    // Vector 10: Frontend-vs-Codegen Bypass (Sibling Loop Leak + Unknown Field `+=`)
    // =========================================================================
    let v10_scope = tmp.join("v10_scope_leak.taut");
    fs::write(
        &v10_scope,
        r#"
pub fn leak_loop(n Int) Int {
    var i = 0
    while i < n {
        let extra = i + 1
        i += 1
    }
    var ai = 0
    while ai < extra {
        ai += 1
    }
    ai
}
"#,
    )
    .unwrap();
    let v10s_out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v10_scope.to_str().unwrap()])
        .output()
        .unwrap();
    let v10s_txt = format!(
        "{}{}",
        String::from_utf8_lossy(&v10s_out.stdout),
        String::from_utf8_lossy(&v10s_out.stderr)
    );
    assert!(
        !v10s_out.status.success() && v10s_txt.contains("E0201"),
        "sibling while-loop variable leak MUST be rejected at `taut check` with E0201: {}",
        v10s_txt
    );

    let v10_field = tmp.join("v10_bad_field.taut");
    fs::write(
        &v10_field,
        r#"
pub record Stats { folded_consts Int }
pub fn bad_bump(inout stats Stats) {
    stats.const_folded += 1
}
"#,
    )
    .unwrap();
    let v10f_out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", v10_field.to_str().unwrap()])
        .output()
        .unwrap();
    let v10f_txt = format!(
        "{}{}",
        String::from_utf8_lossy(&v10f_out.stdout),
        String::from_utf8_lossy(&v10f_out.stderr)
    );
    assert!(
        !v10f_out.status.success() && v10f_txt.contains("E0206"),
        "compound `+=` on unknown record field MUST be rejected at `taut check` with E0206: {}",
        v10f_txt
    );

    let _ = fs::remove_dir_all(&tmp);
}
