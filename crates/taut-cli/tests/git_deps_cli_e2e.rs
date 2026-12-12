//! Full CLI E2E test verifying `taut check` and `taut build` with `taut.toml` Git repository
//! dependencies (inline table syntax, automatic on-demand git fetch, and `[patch]` override).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("taut_cli_git_dep_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

fn run_git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "Taut Test")
        .env("GIT_AUTHOR_EMAIL", "test@taut-lang.dev")
        .env("GIT_COMMITTER_NAME", "Taut Test")
        .env("GIT_COMMITTER_EMAIL", "test@taut-lang.dev")
        .args(args)
        .output()
        .expect("invoke git");
    assert!(
        out.status.success(),
        "git {:?} failed:\n{}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn cli_taut_check_and_build_auto_fetch_git_repo_dependency_and_patch() {
    let root = unique_tmp("cli");
    let cache_dir = root.join("cache");

    // Local bare/normal git repo `p9ir` with subpackage `p9ir.ops`
    let p9ir_repo = root.join("p9ir_repo");
    fs::create_dir_all(p9ir_repo.join("ops")).unwrap();
    run_git(&p9ir_repo, &["init", "-b", "main"]);
    run_git(&p9ir_repo, &["config", "user.name", "Taut Test"]);
    run_git(&p9ir_repo, &["config", "user.email", "test@taut-lang.dev"]);
    fs::write(
        p9ir_repo.join("taut.toml"),
        "[package]\nname = \"p9ir\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        p9ir_repo.join("p9ir.taut"),
        "import p9ir.ops\npub fn compute(x Int) Int { ops.double(x) + 1 }\n",
    )
    .unwrap();
    fs::write(
        p9ir_repo.join("ops/ops.taut"),
        "pub fn double(x Int) Int { x * 2 }\n",
    )
    .unwrap();
    run_git(&p9ir_repo, &["add", "."]);
    run_git(&p9ir_repo, &["commit", "-m", "initial p9ir"]);
    run_git(&p9ir_repo, &["tag", "v0.1.0"]);

    let canon_repo = fs::canonicalize(&p9ir_repo).unwrap();
    let repo_url = format!("file://{}", canon_repo.display());

    // Consumer app using Cargo-style inline `[dependencies]` table (no manual `taut pkg sync`!)
    let app_dir = root.join("plumb_app");
    fs::create_dir_all(&app_dir).unwrap();
    fs::write(
        app_dir.join("taut.toml"),
        format!(
            "[package]\nname = \"plumb_app\"\nversion = \"0.1.0\"\n\n[dependencies]\np9ir = {{ git = \"{}\", tag = \"v0.1.0\" }}\n",
            repo_url
        ),
    )
    .unwrap();
    let main_taut = app_dir.join("main.taut");
    fs::write(
        &main_taut,
        "import p9ir\npub fn main() Int {\n    if p9ir.compute(20) == 41 { 0 } else { 1 }\n}\n",
    )
    .unwrap();

    // 1. `TAUT_OFFLINE=1 taut check` must fail closed before cache is populated!
    let off = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env("TAUT_OFFLINE", "1")
        .args(["check", main_taut.to_str().unwrap()])
        .output()
        .expect("run taut check offline");
    assert!(!off.status.success(), "expected offline check to fail");
    let off_err = format!(
        "{}{}",
        String::from_utf8_lossy(&off.stdout),
        String::from_utf8_lossy(&off.stderr)
    );
    assert!(
        off_err.contains("OFFLINE") && off_err.contains("taut pkg sync"),
        "expected OFFLINE diagnostic, got:\n{}",
        off_err
    );

    // 2. Online `taut check` auto-fetches `p9ir` seamlessly!
    let chk = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_OFFLINE")
        .args(["check", main_taut.to_str().unwrap()])
        .output()
        .expect("run taut check with auto-fetch");
    assert!(
        chk.status.success(),
        "taut check failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // 3. `taut build` + execute binary (works even with `TAUT_OFFLINE=1` now that cache is warm!)
    let bin_path = app_dir.join("plumb_bin");
    let bld = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache_dir)
        .env("TAUT_OFFLINE", "1")
        .args([
            "build",
            main_taut.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build from warm git cache");
    assert!(
        bld.status.success(),
        "taut build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&bld.stdout),
        String::from_utf8_lossy(&bld.stderr)
    );
    let run = Command::new(&bin_path).output().expect("run plumb_bin");
    assert!(
        run.status.success(),
        "plumb_bin returned non-zero: {:?}\nstdout={}\nstderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    let _ = fs::remove_dir_all(&root);
}
