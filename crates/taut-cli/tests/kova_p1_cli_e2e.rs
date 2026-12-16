use std::fs;
use std::process::Command;

#[test]
fn kova_p1_cli_help_quiet_std_check_and_std_cache_reuse() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_kova_p1_cli_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. Universal `-h` / `--help` across all subcommands (must exit 0!)
    for args in [
        &["build", "--help"][..],
        &["build", "-h"][..],
        &["check", "--help"][..],
        &["run", "--help"][..],
        &["test", "--help"][..],
        &["fmt", "--help"][..],
        &["audit-completeness", "--help"][..],
        &["pkg", "--help"][..],
        &["help", "build"][..],
    ] {
        let out = Command::new(taut_bin)
            .args(args)
            .output()
            .expect("invoke taut help");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.contains("USAGE:"),
            "`taut {:?}` failed: status={:?} stdout={} stderr={}",
            args,
            out.status,
            stdout,
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let build_help = Command::new(taut_bin)
        .args(["build", "--help"])
        .output()
        .unwrap();
    let build_help_out = String::from_utf8_lossy(&build_help.stdout);
    assert!(
        build_help_out.contains("--no-runtime") && build_help_out.contains("--lib"),
        "expected --no-runtime in `taut build --help`, got:\n{}",
        build_help_out
    );

    // 2. Quiet `std/` proof output by default vs `--verbose-std` + cross-file `std/` cache!
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let user_a = tmp.join("user_a.taut");
    let user_b = tmp.join("user_b.taut");
    fs::write(
        &user_a,
        r#"
import std.time

pub fn build_arena(n Int) Int
    requires n >= 0
{
    var xs List[Int32] = []
    var i = 0
    while i < n {
        xs.push(i.as!(Int32))
        i += 1
    }
    let t0 = time.monotonic_ns()
    var sum = 0
    var j = 0
    while j < n {
        sum += xs[j].as!(Int)
        j += 1
    }
    sum + (if t0 >= 0 { 0 } else { 1 })
}
"#,
    )
    .unwrap();
    fs::write(
        &user_b,
        r#"
import std.time

pub fn build_arena_b(n Int) Int
    requires n >= 0
{
    var ys List[Int32] = []
    for i in 0..n {
        ys.push(i.as!(Int32))
    }
    let t1 = time.monotonic_ns()
    var acc = 0
    var k = 0
    while k < n {
        acc += ys[k].as!(Int)
        k += 1
    }
    acc + (if t1 >= 0 { 0 } else { 1 })
}
"#,
    )
    .unwrap();

    // Default `taut check` MUST fold std/ proof lines into 1 summary line!
    let chk_quiet = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", user_a.to_str().unwrap()])
        .output()
        .expect("run taut check quiet");
    let quiet_out = String::from_utf8_lossy(&chk_quiet.stdout);
    assert!(
        chk_quiet.status.success() && quiet_out.contains("PASS"),
        "quiet `taut check` failed:\nstdout={}\nstderr={}",
        quiet_out,
        String::from_utf8_lossy(&chk_quiet.stderr)
    );
    let quiet_ok_lines = quiet_out
        .lines()
        .filter(|l| l.trim_start().starts_with("[OK:"))
        .count();
    assert!(
        quiet_ok_lines <= 10,
        "expected quiet `taut check` to suppress std/ proof spam (<= 10 user [OK:] lines), got {} lines:\n{}",
        quiet_ok_lines,
        quiet_out
    );
    assert!(
        quiet_out.contains("std/ proof(s) verified; pass --verbose-std to list"),
        "expected folded std/ summary line in quiet `taut check`, got:\n{}",
        quiet_out
    );

    // `--verbose-std` MUST expand all std/ proofs and omit the folded notice!
    let chk_verbose = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", "--verbose-std", user_a.to_str().unwrap()])
        .output()
        .expect("run taut check --verbose-std");
    let verbose_out = String::from_utf8_lossy(&chk_verbose.stdout);
    let verbose_ok_lines = verbose_out
        .lines()
        .filter(|l| l.trim_start().starts_with("[OK:"))
        .count();
    assert!(
        chk_verbose.status.success()
            && verbose_ok_lines > quiet_ok_lines
            && !verbose_out.contains("pass --verbose-std to list"),
        "expected --verbose-std to expand std/ proofs (verbose={} vs quiet={}):\n{}",
        verbose_ok_lines,
        quiet_ok_lines,
        verbose_out
    );

    // Checking a brand-new second user file `user_b.taut` importing `std.time` MUST pass & reuse std cache!
    let chk_b = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", user_b.to_str().unwrap()])
        .output()
        .expect("run taut check user_b");
    let b_out = String::from_utf8_lossy(&chk_b.stdout);
    assert!(
        chk_b.status.success()
            && b_out.contains("PASS")
            && b_out.contains("bounds-check elided"),
        "expected user_b `for i in 0..n {{ ys.push(...) }}` to elide post-loop bounds check:\nstdout={}\nstderr={}",
        b_out,
        String::from_utf8_lossy(&chk_b.stderr)
    );

    // 3. `taut.toml` `min_taut_version` fail-closed via CLI!
    let pkg_dir = tmp.join("future_pkg");
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"future_pkg\"\nversion = \"0.1.0\"\nmin_taut_version = \"99.0.0\"\n",
    )
    .unwrap();
    fs::write(pkg_dir.join("main.taut"), "pub fn main() Int { 0 }\n").unwrap();
    let chk_future = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["check", pkg_dir.to_str().unwrap()])
        .output()
        .expect("run taut check on future_pkg");
    let future_err = String::from_utf8_lossy(&chk_future.stderr);
    assert!(
        !chk_future.status.success() && future_err.contains("min_taut_version"),
        "expected fail-closed min_taut_version rejection, got status={:?} stderr={}",
        chk_future.status,
        future_err
    );

    let _ = fs::remove_dir_all(&tmp);
}
