use std::fs;
use std::process::{Command, Stdio};

#[test]
fn round3_monotonic_push_loop_len_file_private_and_cli_e2e() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_round3_e2e_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // =========================================================================
    // 1. L0 Monotonic List Length Lower Bound in Push-Only Loops (`E0430`)
    // =========================================================================
    let push_ok = tmp.join("push_loop_ok.taut");
    fs::write(
        &push_ok,
        r#"
pub fn conformance_while(seed Int where self >= 0 && self <= 1000) Int {
    var pool List[Int32] = [0i32, 1i32, 2i32]
    var rng = seed
    var step = 0
    var acc = 0
    while step < 12 {
        let idx = rng % len(pool)
        acc += pool[idx].as!(Int)
        if step % 2 == 0 {
            pool.push((step + 3).as!(Int32))
        }
        rng = (rng + 7) % 997
        step += 1
    }
    acc + (seed % len(pool))
}

pub fn conformance_for(seed Int where self >= 0 && self <= 1000) Int {
    var pool List[Int32] = [10i32, 20i32]
    var acc = 0
    for step in 0..8 {
        let idx = (seed + step) % len(pool)
        acc += pool[idx].as!(Int)
        pool.push(step.as!(Int32))
    }
    acc + (seed % len(pool))
}

pub fn main() Int {
    conformance_while(5) + conformance_for(3)
}
"#,
    )
    .unwrap();
    let out_ok = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", push_ok.to_str().unwrap()])
        .output()
        .expect("check push_loop_ok");
    assert!(
        out_ok.status.success(),
        "push-only while/for loop MUST preserve len(pool) >= pre_lo (no E0430):\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_ok.stdout),
        String::from_utf8_lossy(&out_ok.stderr)
    );

    // Negative control A: loop calls `pool.pop()` -> MUST fail closed with E0430!
    let push_pop_bad = tmp.join("push_pop_bad.taut");
    fs::write(
        &push_pop_bad,
        r#"
pub fn shrink_loop_bad(seed Int where self >= 0 && self <= 1000) Int {
    var pool List[Int32] = [0i32, 1i32, 2i32]
    var step = 0
    var acc = 0
    while step < 12 {
        acc += seed % len(pool)
        discard pool.pop()
        step += 1
    }
    acc
}
"#,
    )
    .unwrap();
    let out_pop = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", push_pop_bad.to_str().unwrap()])
        .output()
        .expect("check push_pop_bad");
    let pop_stderr = String::from_utf8_lossy(&out_pop.stderr);
    assert!(
        !out_pop.status.success() && pop_stderr.contains("E0430"),
        "loop with `pool.pop()` MUST fail closed with E0430:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_pop.stdout),
        pop_stderr
    );

    // Negative control B: empty initial list `[]` -> MUST still fail closed with E0430!
    let empty_bad = tmp.join("empty_loop_bad.taut");
    fs::write(
        &empty_bad,
        r#"
pub fn empty_loop_bad(seed Int where self >= 0 && self <= 1000) Int {
    var pool List[Int32] = []
    var step = 0
    var acc = 0
    while step < 4 {
        acc += seed % len(pool)
        pool.push(1i32)
        step += 1
    }
    acc
}
"#,
    )
    .unwrap();
    let out_empty = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", empty_bad.to_str().unwrap()])
        .output()
        .expect("check empty_loop_bad");
    let empty_stderr = String::from_utf8_lossy(&out_empty.stderr);
    assert!(
        !out_empty.status.success() && empty_stderr.contains("E0430"),
        "empty initial list MUST still fail closed with E0430:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_empty.stdout),
        empty_stderr
    );

    // =========================================================================
    // 2. D-26 Directory-as-Package Isolation & Shared Package-Private Helpers
    // =========================================================================
    //   1. Separate directory packages (`aarch64/`, `riscv32/`, `xtensa/`) isolate private
    //      helpers `rule`/`TAG` and `pub fn` cleanly with zero E0202.
    //   2. Files inside the SAME directory share one package namespace (Go-style): a sibling file
    //      uses private helpers directly without `import`, while duplicate definitions inside the
    //      same directory fail closed with E0202.
    let target_ws = tmp.join("target_ws");
    fs::create_dir_all(target_ws.join("aarch64")).unwrap();
    fs::create_dir_all(target_ws.join("riscv32")).unwrap();
    fs::create_dir_all(target_ws.join("xtensa")).unwrap();
    fs::write(
        target_ws.join("taut.toml"),
        "[package]\nname = \"target_ws\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        target_ws.join("aarch64/common.taut"),
        "const TAG Int = 10\npure fn rule(x Int) Int { x + TAG }\n",
    )
    .unwrap();
    fs::write(
        target_ws.join("aarch64/encode.taut"),
        "pub pure fn encode(x Int) Int { rule(x) }\n",
    )
    .unwrap();
    fs::write(
        target_ws.join("riscv32/riscv32.taut"),
        "const TAG Int = 200\npure fn rule(x Int) Int { x * 2 + TAG }\npub pure fn encode(x Int) Int { rule(x) }\n",
    )
    .unwrap();
    fs::write(
        target_ws.join("xtensa/xtensa.taut"),
        "const TAG Int = 3000\npure fn rule(x Int) Int { x * 3 + TAG }\npub pure fn encode(x Int) Int { rule(x) }\n",
    )
    .unwrap();
    fs::write(
        target_ws.join("main.taut"),
        r#"
import aarch64
import riscv32
import xtensa

pub fn main() Int {
    let a = aarch64.encode(1)
    let r = riscv32.encode(2)
    let x = xtensa.encode(3)
    print(a + r + x)
    0
}
"#,
    )
    .unwrap();
    let pkg_check = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", target_ws.to_str().unwrap()])
        .output()
        .expect("check multi-package target_ws");
    assert!(
        pkg_check.status.success(),
        "separate directory packages with same private `rule`/`TAG` & `pub fn encode` must NOT collide:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&pkg_check.stdout),
        String::from_utf8_lossy(&pkg_check.stderr)
    );
    // Execute to prove each directory package resolved its OWN private `rule`/`TAG` and `pub fn encode`:
    // (1+10) + (2*2+200) + (3*3+3000) = 11 + 204 + 3009 = 3224!
    let pkg_run = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["run", target_ws.to_str().unwrap()])
        .output()
        .expect("run target_ws");
    let pkg_run_out = String::from_utf8_lossy(&pkg_run.stdout);
    assert!(
        pkg_run.status.success() && pkg_run_out.contains("3224"),
        "expected each package's `encode`/`rule`/`TAG` to sum to 3224:\nstdout={}\nstderr={}",
        pkg_run_out,
        String::from_utf8_lossy(&pkg_run.stderr)
    );

    // Negative control: two files in the SAME directory defining identical `pub pure fn rule`
    // share one package namespace under D-26 and MUST fail closed with E0202!
    let pub_dup_pkg = tmp.join("pub_dup_pkg");
    fs::create_dir_all(&pub_dup_pkg).unwrap();
    fs::write(
        pub_dup_pkg.join("taut.toml"),
        "[package]\nname = \"pub_dup_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(pub_dup_pkg.join("a.taut"), "pub pure fn rule(x Int) Int { x + 1 }\n").unwrap();
    fs::write(pub_dup_pkg.join("b.taut"), "pub pure fn rule(x Int) Int { x + 2 }\n").unwrap();
    fs::write(
        pub_dup_pkg.join("main.taut"),
        "pub fn main() Int { rule(10) }\n",
    )
    .unwrap();
    let pub_dup = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", pub_dup_pkg.to_str().unwrap()])
        .output()
        .expect("check unqualified ambiguous pub_dup_pkg");
    let pub_dup_err = String::from_utf8_lossy(&pub_dup.stderr);
    assert!(
        !pub_dup.status.success() && pub_dup_err.contains("E0202"),
        "unqualified ambiguous call to cross-module `pub fn` MUST fail closed with E0202:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&pub_dup.stdout),
        pub_dup_err
    );

    // Negative control: same file declaring duplicate private `fn rule` MUST still fail with E0202!
    let same_file_dup = tmp.join("same_file_dup.taut");
    fs::write(
        &same_file_dup,
        "pure fn rule(x Int) Int { x + 1 }\npure fn rule(x Int) Int { x + 2 }\n",
    )
    .unwrap();
    let same_dup = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", same_file_dup.to_str().unwrap()])
        .output()
        .expect("check same_file_dup");
    let same_dup_err = String::from_utf8_lossy(&same_dup.stderr);
    assert!(
        !same_dup.status.success() && same_dup_err.contains("E0202"),
        "duplicate private `fn` in SAME file MUST still fail with E0202:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&same_dup.stdout),
        same_dup_err
    );

    // =========================================================================
    // 3. CLI Multi-File `taut check a.taut b.taut` + Unix `SIGPIPE` Handling
    // =========================================================================
    let good_a = tmp.join("good_a.taut");
    let good_b = tmp.join("good_b.taut");
    fs::write(&good_a, "pub pure fn fa(x Int) Int { x }\n").unwrap();
    fs::write(&good_b, "pub pure fn fb(x Int) Int { x }\n").unwrap();

    // Multi-file check: both pass
    let multi_ok = Command::new(taut_bin)
        .args(["check", good_a.to_str().unwrap(), good_b.to_str().unwrap()])
        .output()
        .expect("multi-file check ok");
    let multi_ok_out = String::from_utf8_lossy(&multi_ok.stdout);
    assert!(
        multi_ok.status.success()
            && multi_ok_out.contains("good_a.taut")
            && multi_ok_out.contains("good_b.taut"),
        "multi-file `taut check` must check ALL positional files:\nstdout={}\nstderr={}",
        multi_ok_out,
        String::from_utf8_lossy(&multi_ok.stderr)
    );

    // Multi-file check: second file fails -> MUST exit non-zero (never silently ignored!)
    let multi_fail = Command::new(taut_bin)
        .args(["check", good_a.to_str().unwrap(), empty_bad.to_str().unwrap()])
        .output()
        .expect("multi-file check fail");
    let multi_fail_err = String::from_utf8_lossy(&multi_fail.stderr);
    assert!(
        !multi_fail.status.success() && multi_fail_err.contains("E0430"),
        "multi-file `taut check` MUST report error in 2nd file:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&multi_fail.stdout),
        multi_fail_err
    );

    // Unknown option -> exit 2 (not silently ignored)
    let bad_flag = Command::new(taut_bin)
        .args(["check", "--no-such-flag", good_a.to_str().unwrap()])
        .output()
        .expect("unknown flag check");
    assert_eq!(bad_flag.status.code(), Some(2));

    // Unix SIGPIPE: closing downstream pipe early must NOT emit a Rust `Broken pipe` panic!
    #[cfg(unix)]
    {
        use std::io::Read;
        let mut child = Command::new(taut_bin)
            .args(["audit-completeness", "--json"])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn taut audit-completeness --json");
        let mut stdout = child.stdout.take().unwrap();
        let mut buf = [0u8; 32];
        let _ = stdout.read(&mut buf);
        // Immediately close the read end of the pipe!
        drop(stdout);
        let output = child.wait_with_output().expect("wait child");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !stderr.contains("panicked") && !stderr.contains("Broken pipe"),
            "closing downstream pipe must NOT trigger Rust Broken pipe panic, got stderr:\n{}",
            stderr
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
