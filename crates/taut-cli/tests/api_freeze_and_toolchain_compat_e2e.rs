//! End-to-end tests for `D-70`:
//! 1. `taut api dump` determinism & live `std/` verification against repo `api/taut0.6.txt`.
//! 2. `taut api check` breaking negative controls + live Z3 Liskov contract verification
//!    (strengthened `requires` rejected, relaxed `requires` accepted, weakened `ensures` rejected,
//!    strengthened `ensures` accepted, `--require-next`, `api/except.txt`).
//! 3. `taut.toml` 3-axis compatibility (`taut` / `toolchain` / `[compat]`), forward-compat,
//!    and fail-closed `E0236` stdlib API version ceiling enforcement.
//! 4. Bundled `~/.taut/toolchains/` discovery, `taut toolchain <list|current|path>`, and
//!    `TAUT_TOOLCHAIN=auto` / pinned re-exec with co-located `std/`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

fn taut_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_taut"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn unique_tmp(name: &str) -> PathBuf {
    static CTR: AtomicU64 = AtomicU64::new(0);
    let n = CTR.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!(
        "taut_d70_e2e_{}_{}_{}",
        name,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).unwrap();
    p
}

fn run_taut(args: &[&str], envs: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(taut_bin());
    cmd.args(args)
        .env("TAUT_TOOLCHAIN", "local")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1");
    for (k, v) in envs {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn taut")
}

#[test]
fn d70_api_dump_is_deterministic_and_repo_baseline_passes_check() {
    let tmp = unique_tmp("dump_det");
    let root = repo_root();
    let std_dir = root.join("std");
    let api_dir = root.join("api");
    let dump1 = tmp.join("d1.txt");
    let dump2 = tmp.join("d2.txt");

    let o1 = run_taut(
        &[
            "api",
            "dump",
            "--std-dir",
            std_dir.to_str().unwrap(),
            "--out",
            dump1.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        o1.status.success(),
        "taut api dump #1 failed:\n{}",
        String::from_utf8_lossy(&o1.stderr)
    );
    let o2 = run_taut(
        &[
            "api",
            "dump",
            "--std-dir",
            std_dir.to_str().unwrap(),
            "--out",
            dump2.to_str().unwrap(),
        ],
        &[],
    );
    assert!(o2.status.success());

    let s1 = fs::read_to_string(&dump1).unwrap();
    let s2 = fs::read_to_string(&dump2).unwrap();
    assert_eq!(s1, s2, "`taut api dump` output must be byte-identical");
    assert!(
        s1.lines().filter(|l| l.starts_with("pkg ")).count() > 2000,
        "expected full stdlib API dump (>2000 symbols)"
    );

    // Live check against repo `api/` (both normal and `--require-next` + `--json`).
    let chk = run_taut(
        &[
            "api",
            "check",
            "--api-dir",
            api_dir.to_str().unwrap(),
            "--std-dir",
            std_dir.to_str().unwrap(),
            "--require-next",
            "--json",
        ],
        &[],
    );
    assert!(
        chk.status.success(),
        "repo `taut api check --require-next` failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
    let json: serde_json::Value =
        serde_json::from_slice(&chk.stdout).expect("valid JSON from taut api check");
    assert_eq!(json["ok"], true);
    assert_eq!(json["violations"].as_array().unwrap().len(), 0);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn d70_api_check_catches_all_breaks_and_proves_liskov_via_z3() {
    let tmp = unique_tmp("liskov");
    let std_dir = tmp.join("std");
    let api_dir = tmp.join("api");
    fs::create_dir_all(std_dir.join("demo")).unwrap();
    fs::create_dir_all(api_dir.join("next")).unwrap();
    fs::write(api_dir.join("except.txt"), "# exceptions\n").unwrap();

    let baseline_src = r#"
pub record Boxed {
    pub val Int
    pub tag Int
}

@linear
pub record Lease {
    id Int
}

@mem.no_heap
pub pure fn bounded_inc(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    x + 1
}

pub pure fn keep_me(a Int) Int {
    a
}
"#;
    fs::write(std_dir.join("demo/demo.taut"), baseline_src).unwrap();

    // Dump baseline `api/taut0.6.txt`.
    let dump = run_taut(
        &[
            "api",
            "dump",
            "--std-dir",
            std_dir.to_str().unwrap(),
            "--out",
            api_dir.join("taut0.6.txt").to_str().unwrap(),
        ],
        &[],
    );
    assert!(dump.status.success());

    let run_chk = |extra: &[&str]| -> (bool, serde_json::Value) {
        let mut args = vec![
            "api",
            "check",
            "--api-dir",
            api_dir.to_str().unwrap(),
            "--std-dir",
            std_dir.to_str().unwrap(),
            "--json",
        ];
        args.extend_from_slice(extra);
        let out = run_taut(&args, &[]);
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
            panic!(
                "invalid json ({}): stdout={}\nstderr={}",
                e,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            )
        });
        (out.status.success(), v)
    };

    // 0. Exact baseline passes.
    let (ok, j) = run_chk(&["--require-next"]);
    assert!(ok, "baseline must pass: {}", j);

    // 1. VALID Liskov evolution via Z3:
    //    - rename `x` -> `n`
    //    - relax `requires` (`n >= 0` -> `n >= -5`)
    //    - strengthen `ensures` (`result >= 0` -> `result >= 1`)
    fs::write(
        std_dir.join("demo/demo.taut"),
        baseline_src
            .replace("fn bounded_inc(x Int) Int", "fn bounded_inc(n Int) Int")
            .replace("requires x >= 0", "requires n >= -5")
            .replace("ensures result >= 0", "ensures result >= 1")
            .replace("x + 1", "n + 1"),
    )
    .unwrap();
    let (ok, j) = run_chk(&[]);
    assert!(
        ok,
        "Liskov-valid relaxed requires + strengthened ensures must PASS via Z3: {}",
        j
    );
    assert!(
        j["liskov_smt_checks"].as_u64().unwrap_or(0) >= 2,
        "expected >= 2 live Z3 Liskov entailment checks, got: {}",
        j
    );

    // 2. BREAK: tightened `requires` (`x >= 0` -> `x >= 1`) must FAIL via Z3!
    fs::write(
        std_dir.join("demo/demo.taut"),
        baseline_src.replace("requires x >= 0", "requires x >= 1"),
    )
    .unwrap();
    let (ok, j) = run_chk(&[]);
    assert!(!ok, "tightened requires must fail closed");
    assert!(
        j["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v["kind"] == "liskov-strengthened-requires"),
        "expected liskov-strengthened-requires, got: {}",
        j
    );

    // 3. BREAK: weakened `ensures` (`result >= 0` -> `result >= -1`) must FAIL via Z3!
    fs::write(
        std_dir.join("demo/demo.taut"),
        baseline_src.replace("ensures result >= 0", "ensures result >= -1"),
    )
    .unwrap();
    let (ok, j) = run_chk(&[]);
    assert!(!ok, "weakened ensures must fail closed");
    assert!(
        j["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v["kind"] == "liskov-weakened-ensures"),
        "expected liskov-weakened-ensures, got: {}",
        j
    );

    // 4. BREAK: removed symbol + hidden D-63 `pub` field (`tag` made package-private!) + dropped @linear + dropped pure/@mem.no_heap.
    let broken_all = r#"
pub record Boxed {
    pub val Int
    tag Int
}

pub record Lease {
    id Int
}

pub fn bounded_inc(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    x + 1
}
"#;
    fs::write(std_dir.join("demo/demo.taut"), broken_all).unwrap();
    let (ok, j) = run_chk(&[]);
    assert!(!ok);
    let kinds: Vec<&str> = j["violations"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v["kind"].as_str())
        .collect();
    assert!(kinds.contains(&"removed-symbol"), "missing removed-symbol in {:?}", kinds);
    assert!(kinds.contains(&"record-incompatible"), "missing record-incompatible in {:?}", kinds);
    assert!(kinds.contains(&"guarantee-dropped"), "missing guarantee-dropped in {:?}", kinds);

    // 5. BREAK: changed parameter type (`keep_me(a Int)` -> `keep_me(a Text)`).
    fs::write(
        std_dir.join("demo/demo.taut"),
        baseline_src.replace("fn keep_me(a Int) Int", "fn keep_me(a Text) Int"),
    )
    .unwrap();
    let (ok, j) = run_chk(&[]);
    assert!(!ok);
    assert!(
        j["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v["kind"] == "signature-changed"),
        "expected signature-changed, got: {}",
        j
    );

    // 6. `--require-next`: new public API passes normal check, fails `--require-next` until staged with `#<id>`.
    let with_new = format!(
        "{}\npub pure fn new_helper(v Int) Int {{ v }}\n",
        baseline_src
    );
    fs::write(std_dir.join("demo/demo.taut"), &with_new).unwrap();
    let (ok, _) = run_chk(&[]);
    assert!(ok, "new additive API must pass non-strict check");
    let (ok, j) = run_chk(&["--require-next"]);
    assert!(!ok, "unregistered new API must fail `--require-next`");
    assert!(
        j["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v["kind"] == "unregistered-new-api"),
        "got: {}",
        j
    );

    // Add to `api/next/777.txt` WITHOUT trailing `#<id>` -> fails with `missing-next-tag`.
    fs::write(
        api_dir.join("next/777.txt"),
        "pkg std.demo, fn new_helper(v Int) Int pure\n",
    )
    .unwrap();
    let (ok, j) = run_chk(&["--require-next"]);
    assert!(!ok, "missing `#<id>` tag in api/next must fail `--require-next`");
    assert!(
        j["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v["kind"] == "missing-next-tag"),
        "got: {}",
        j
    );

    // Add trailing `#D-70` tag -> PASSES `--require-next`!
    fs::write(
        api_dir.join("next/777.txt"),
        "pkg std.demo, fn new_helper(v Int) Int pure #D-70\n",
    )
    .unwrap();
    let (ok, j) = run_chk(&["--require-next"]);
    assert!(ok, "tagged api/next entry must pass `--require-next`: {}", j);

    // 7. `api/except.txt`: removing `keep_me` passes ONLY once exempted in `api/except.txt`.
    let _ = fs::remove_file(api_dir.join("next/777.txt"));
    let without_keep = baseline_src.replace("pub pure fn keep_me(a Int) Int {\n    a\n}\n", "");
    fs::write(std_dir.join("demo/demo.taut"), &without_keep).unwrap();
    let (ok, _) = run_chk(&[]);
    assert!(!ok, "unexempted removal must fail");

    fs::write(
        api_dir.join("except.txt"),
        "pkg std.demo, fn keep_me(a Int) Int pure #D-70\n",
    )
    .unwrap();
    let (ok, j) = run_chk(&[]);
    assert!(ok, "exempted removal must pass: {}", j);
    assert_eq!(j["exceptions_applied"], 1);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn d70_taut_toml_three_axis_compat_e0236_ceiling_and_compat_strict_overflow() {
    let tmp = unique_tmp("e0236");
    let root = repo_root();
    let std_dir = root.join("std");
    let api_dir = tmp.join("api");
    fs::create_dir_all(&api_dir).unwrap();

    // Synthesize a two-version `api/` dir:
    // - `taut0.5.txt`: introduces `std.core.clamp_non_neg`
    // - `taut0.6.txt`: introduces `std.core.signum_int`
    fs::write(
        api_dir.join("taut0.5.txt"),
        "pkg std.core, fn clamp_non_neg(n Int) NonNegative pure @mem.no_heap ensures result >= 0\n",
    )
    .unwrap();
    fs::write(
        api_dir.join("taut0.6.txt"),
        "pkg std.core, fn signum_int(n Int) Int pure @mem.no_heap ensures -1 <= result && result <= 1\n",
    )
    .unwrap();

    let pkg_dir = tmp.join("app");
    fs::create_dir_all(&pkg_dir).unwrap();
    let app_src = r#"import std.core

pub fn main() Unit {
    let a = core.clamp_non_neg(5)
    let b = core.signum_int(a)
    discard b
}
"#;
    fs::write(pkg_dir.join("main.taut"), app_src).unwrap();

    // 1. Package declares `taut = "0.5"`, calls `core.signum_int` (introduced in 0.6) -> E0236!
    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\ntaut = \"0.5\"\n",
    )
    .unwrap();
    let out_fail = run_taut(
        &["check", pkg_dir.to_str().unwrap()],
        &[
            ("TAUT_STD_DIR", std_dir.to_str().unwrap()),
            ("TAUT_API_DIR", api_dir.to_str().unwrap()),
        ],
    );
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out_fail.stdout),
        String::from_utf8_lossy(&out_fail.stderr)
    );
    assert!(
        !out_fail.status.success() && combined.contains("E0236") && combined.contains("signum_int"),
        "expected fail-closed E0236 for std.core.signum_int under taut=\"0.5\", got:\n{}",
        combined
    );

    // 2. Package declares `taut = "0.5"` and calls ONLY `core.clamp_non_neg` -> PASSES!
    fs::write(
        pkg_dir.join("main.taut"),
        "import std.core\npub fn main() Unit { discard core.clamp_non_neg(5) }\n",
    )
    .unwrap();
    let out_ok_05 = run_taut(
        &["check", pkg_dir.to_str().unwrap()],
        &[
            ("TAUT_STD_DIR", std_dir.to_str().unwrap()),
            ("TAUT_API_DIR", api_dir.to_str().unwrap()),
        ],
    );
    assert!(
        out_ok_05.status.success(),
        "forward-compat taut=\"0.5\" using 0.5 API must PASS:\n{}",
        String::from_utf8_lossy(&out_ok_05.stderr)
    );

    // 3. Bumping manifest to `taut = "0.6"` allows `core.signum_int` -> PASSES!
    fs::write(pkg_dir.join("main.taut"), app_src).unwrap();
    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\ntaut = \"0.6\"\n",
    )
    .unwrap();
    let out_ok_06 = run_taut(
        &["check", pkg_dir.to_str().unwrap()],
        &[
            ("TAUT_STD_DIR", std_dir.to_str().unwrap()),
            ("TAUT_API_DIR", api_dir.to_str().unwrap()),
        ],
    );
    assert!(
        out_ok_06.status.success(),
        "taut=\"0.6\" using 0.6 API must PASS:\n{}",
        String::from_utf8_lossy(&out_ok_06.stderr)
    );

    // 4. Declaring `taut = "0.9"` exceeds active toolchain (0.6.1) -> fails closed!
    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\ntaut = \"0.9\"\n",
    )
    .unwrap();
    let out_too_new = run_taut(
        &["check", pkg_dir.to_str().unwrap()],
        &[
            ("TAUT_STD_DIR", std_dir.to_str().unwrap()),
            ("TAUT_API_DIR", api_dir.to_str().unwrap()),
        ],
    );
    assert!(
        !out_too_new.status.success(),
        "manifest requiring taut=\"0.9\" must fail closed on 0.6.1"
    );

    // 5. Unified D-08: `--strict-overflow` is removed and rejected as an unknown CLI option.
    let ovf_dir = tmp.join("ovf_pkg");
    fs::create_dir_all(&ovf_dir).unwrap();
    fs::write(
        ovf_dir.join("main.taut"),
        "pub fn add_unbounded(a Int, b Int) Int { a + b }\npub fn main() Unit { discard add_unbounded(1, 2) }\n",
    )
    .unwrap();
    fs::write(
        ovf_dir.join("taut.toml"),
        "[package]\nname = \"ovf_pkg\"\nversion = \"0.1.0\"\ntaut = \"0.6\"\n",
    )
    .unwrap();
    let ovf_default = run_taut(
        &["check", ovf_dir.to_str().unwrap()],
        &[("TAUT_STD_DIR", std_dir.to_str().unwrap())],
    );
    assert!(
        ovf_default.status.success(),
        "default unified D-08 check should pass (runtime trap emitted for unproved overflow):\n{}",
        String::from_utf8_lossy(&ovf_default.stderr)
    );
    let ovf_removed_flag = run_taut(
        &["check", "--strict-overflow", ovf_dir.to_str().unwrap()],
        &[("TAUT_STD_DIR", std_dir.to_str().unwrap())],
    );
    assert!(
        !ovf_removed_flag.status.success()
            && String::from_utf8_lossy(&ovf_removed_flag.stderr).contains("unknown option"),
        "removed `--strict-overflow` flag MUST be rejected as unknown option, got:\n{}",
        String::from_utf8_lossy(&ovf_removed_flag.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn d70_bundled_toolchains_cli_and_auto_reexec_with_colocated_std() {
    let tmp = unique_tmp("tc_reexec");
    let tc_root = tmp.join("toolchains");
    let tc_090 = tc_root.join("taut-0.9.0");
    let tc_bin_dir = tc_090.join("bin");
    let tc_std_dir = tc_090.join("share/taut/std");
    let tc_api_dir = tc_090.join("share/taut/api");
    fs::create_dir_all(&tc_bin_dir).unwrap();
    fs::create_dir_all(tc_std_dir.join("core")).unwrap();
    fs::create_dir_all(&tc_api_dir).unwrap();

    let exe_name = if cfg!(windows) { "taut.exe" } else { "taut" };
    let tc_bin = tc_bin_dir.join(exe_name);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::write(
            &tc_bin,
            "#!/bin/sh\necho \"REEXEC_OK reexec=$TAUT_TOOLCHAIN_REEXEC std=$TAUT_STD_DIR args=$*\"\n",
        )
        .unwrap();
        let mut perms = fs::metadata(&tc_bin).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&tc_bin, perms).unwrap();
    }
    #[cfg(not(unix))]
    {
        fs::write(&tc_bin, b"stub").unwrap();
    }

    // 1. `taut toolchain list --json` & `taut toolchain path 0.9.0` & `taut toolchain current --json`.
    let list_out = run_taut(
        &["toolchain", "list", "--json"],
        &[("TAUT_TOOLCHAINS_DIR", tc_root.to_str().unwrap())],
    );
    assert!(list_out.status.success());
    let list_json: serde_json::Value = serde_json::from_slice(&list_out.stdout).unwrap();
    let installed = list_json["installed"].as_array().unwrap();
    assert_eq!(installed.len(), 1);
    assert_eq!(installed[0]["tag"], "taut0.9.0");
    assert_eq!(installed[0]["std_dir"], tc_std_dir.display().to_string());

    let path_ok = run_taut(
        &["toolchain", "path", "0.9.0"],
        &[("TAUT_TOOLCHAINS_DIR", tc_root.to_str().unwrap())],
    );
    assert!(path_ok.status.success());
    assert_eq!(
        String::from_utf8_lossy(&path_ok.stdout).trim(),
        tc_bin.display().to_string()
    );

    let path_miss = run_taut(
        &["toolchain", "path", "9.9.9"],
        &[("TAUT_TOOLCHAINS_DIR", tc_root.to_str().unwrap())],
    );
    assert!(!path_miss.status.success());

    let cur_out = run_taut(
        &["toolchain", "current", "--json"],
        &[("TAUT_TOOLCHAINS_DIR", tc_root.to_str().unwrap())],
    );
    assert!(cur_out.status.success());
    let cur_json: serde_json::Value = serde_json::from_slice(&cur_out.stdout).unwrap();
    assert_eq!(cur_json["mode"], "local");

    // 2. Startup `TAUT_TOOLCHAIN=auto` & `TAUT_TOOLCHAIN=taut0.9.0` re-exec with co-located `std/`.
    #[cfg(unix)]
    {
        let pkg_dir = tmp.join("needs_090");
        fs::create_dir_all(&pkg_dir).unwrap();
        fs::write(
            pkg_dir.join("taut.toml"),
            "[package]\nname = \"needs_090\"\nversion = \"0.1.0\"\ntaut = \"0.6\"\ntoolchain = \"taut0.9.0\"\n",
        )
        .unwrap();
        fs::write(pkg_dir.join("main.taut"), "pub fn main() Unit {}\n").unwrap();

        let auto_out = Command::new(taut_bin())
            .args(["check", pkg_dir.to_str().unwrap()])
            .env("TAUT_TOOLCHAIN", "auto")
            .env("TAUT_TOOLCHAINS_DIR", tc_root.to_str().unwrap())
            .output()
            .expect("spawn taut auto");
        assert!(
            auto_out.status.success(),
            "TAUT_TOOLCHAIN=auto re-exec failed:\n{}",
            String::from_utf8_lossy(&auto_out.stderr)
        );
        let auto_stdout = String::from_utf8_lossy(&auto_out.stdout);
        assert!(
            auto_stdout.contains("REEXEC_OK")
                && auto_stdout.contains("reexec=1")
                && auto_stdout.contains(&format!("std={}", tc_std_dir.display())),
            "expected co-located bundled std re-exec, got:\n{}",
            auto_stdout
        );

        let pin_out = Command::new(taut_bin())
            .args(["check", pkg_dir.to_str().unwrap()])
            .env("TAUT_TOOLCHAIN", "taut0.9.0")
            .env("TAUT_TOOLCHAINS_DIR", tc_root.to_str().unwrap())
            .output()
            .expect("spawn taut pinned");
        assert!(pin_out.status.success());
        let pin_stdout = String::from_utf8_lossy(&pin_out.stdout);
        assert!(
            pin_stdout.contains("REEXEC_OK")
                && pin_stdout.contains(&format!("std={}", tc_std_dir.display())),
            "expected pinned re-exec, got:\n{}",
            pin_stdout
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
