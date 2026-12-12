//! Offline-safe end-to-end tests for `taut.toml` Git repository module dependencies.
//!
//! Uses local `file://` git repositories in temp dirs (zero network access required):
//! - Inline table syntax in `[dependencies]` and `[patch]` (`git`, `branch`, `tag`, `rev`, `subdir`, `path`, `"version"`)
//! - Collision-free `cache/git/{dep_name}-{url_hash8}-{ref_slug}` cache layout & atomic clone
//! - Automatic on-demand Git fetch during `load_program_with_imports` (zero manual `taut pkg sync`!)
//! - Transitive Git dependency resolution (app -> git dep A -> subpackage + git dep B)
//! - `[patch]` local path override taking top priority over remote git dependency
//! - `taut.lock` commit pinning & verification across branch advancement
//! - Fail-closed `TAUT_OFFLINE=1` and `subdir = "../escape"` traversal rejection

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use taut_pkg::{
    TautManifest, audit_package, generate_lockfile, git_url_hash8, load_program_with_imports,
    validate_safe_subdir, verify_lockfile,
};

// Serialize tests mutating process-wide `TAUT_CACHE_DIR` / `TAUT_OFFLINE`.
static ENV_LOCK: Mutex<()> = Mutex::new(());

struct EnvGuard {
    saved: Vec<(&'static str, Option<String>)>,
}

impl EnvGuard {
    fn set(pairs: &[(&'static str, Option<&str>)]) -> Self {
        let mut saved = Vec::with_capacity(pairs.len());
        for &(k, v) in pairs {
            saved.push((k, std::env::var(k).ok()));
            unsafe {
                match v {
                    Some(val) => std::env::set_var(k, val),
                    None => std::env::remove_var(k),
                }
            }
        }
        Self { saved }
    }
}

impl Drop for EnvGuard {
    fn drop(&mut self) {
        for (k, prev) in &self.saved {
            unsafe {
                match prev {
                    Some(v) => std::env::set_var(k, v),
                    None => std::env::remove_var(k),
                }
            }
        }
    }
}

fn unique_tmp(tag: &str) -> PathBuf {
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "taut_git_deps_{}_{}_{}",
        tag,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

fn run_git(dir: &Path, args: &[&str]) -> String {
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
        "git {:?} in `{}` failed:\nstdout={}\nstderr={}",
        args,
        dir.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn file_url(dir: &Path) -> String {
    let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    format!("file://{}", canon.display())
}

fn init_git_repo(dir: &Path) {
    fs::create_dir_all(dir).expect("mkdir repo");
    run_git(dir, &["init", "-b", "main"]);
    run_git(dir, &["config", "user.name", "Taut Test"]);
    run_git(dir, &["config", "user.email", "test@taut-lang.dev"]);
}

fn fn_return_int(prog: &taut_syntax::Program, fn_name: &str) -> Option<i64> {
    for item in &prog.items {
        if let taut_syntax::ast::Item::Fn(f) = item {
            if f.name == fn_name || f.name.ends_with(&format!("__{}", fn_name)) {
                if let Some(tail) = &f.body.tail {
                    if let taut_syntax::ast::ExprKind::Int(v) = tail.kind {
                        return Some(v);
                    }
                }
            }
        }
    }
    None
}

#[test]
fn parses_inline_tables_and_section_syntax_for_dependencies_and_patches() {
    let src = r#"
[package]
name = "plumb"
version = "0.2.0"

[dependencies]
p9ir = { git = "https://github.com/taut-lang/p9ir.git", rev = "abc1234" }
p9ir_br = { git = "https://github.com/taut-lang/p9ir.git", branch = "main" }
p9ir_tag = {
    git = "https://github.com/taut-lang/p9ir.git",
    tag = "v0.1.0",
    subdir = "subpkg",
}
local_mod = { path = "../local_mod" }
reg_mod = "0.1.0"

[dependencies.legacy_sec]
git = "https://github.com/taut-lang/legacy.git"
tag = "v1.2.3"
subdir = "crates/core"

[patch]
p9ir = { path = "../p9ir" }
"#;
    let m = TautManifest::parse(src, PathBuf::from("/tmp/plumb")).expect("parse manifest");
    assert_eq!(m.name, "plumb");

    let p9ir = &m.dependencies["p9ir"];
    assert_eq!(p9ir.git.as_deref(), Some("https://github.com/taut-lang/p9ir.git"));
    assert_eq!(p9ir.rev.as_deref(), Some("abc1234"));
    assert_eq!(p9ir.branch, None);
    assert_eq!(p9ir.tag, None);

    let p9ir_br = &m.dependencies["p9ir_br"];
    assert_eq!(p9ir_br.branch.as_deref(), Some("main"));
    assert_eq!(p9ir_br.rev, None);

    let p9ir_tag = &m.dependencies["p9ir_tag"];
    assert_eq!(p9ir_tag.tag.as_deref(), Some("v0.1.0"));
    assert_eq!(p9ir_tag.subdir.as_deref(), Some("subpkg"));

    assert_eq!(m.dependencies["local_mod"].path, "../local_mod");
    assert_eq!(m.dependencies["reg_mod"].version.as_deref(), Some("0.1.0"));

    let legacy = &m.dependencies["legacy_sec"];
    assert_eq!(legacy.tag.as_deref(), Some("v1.2.3"));
    assert_eq!(legacy.subdir.as_deref(), Some("crates/core"));

    assert_eq!(m.patches["p9ir"].path, "../p9ir");

    // Fail-closed subdir validation
    assert!(validate_safe_subdir("subpkg/nested").is_ok());
    assert!(validate_safe_subdir("../escape").is_err());
    assert!(validate_safe_subdir("/etc/passwd").is_err());
    assert!(validate_safe_subdir("a/../b").is_err());
}

#[test]
fn git_deps_auto_fetch_branch_tag_rev_subdir_patch_transitive_lock_and_offline() {
    let _guard = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let root = unique_tmp("e2e");
    let cache_dir = root.join("cache");
    let _env = EnvGuard::set(&[
        ("TAUT_CACHE_DIR", Some(cache_dir.to_str().unwrap())),
        ("TAUT_OFFLINE", None),
    ]);

    // 1. Create transitive leaf git repo `leafdep`
    let leaf_repo = root.join("repos/leafdep");
    init_git_repo(&leaf_repo);
    fs::write(
        leaf_repo.join("taut.toml"),
        "[package]\nname = \"leafdep\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(leaf_repo.join("leaf.taut"), "pub fn leaf_val() Int { 100 }\n").unwrap();
    run_git(&leaf_repo, &["add", "."]);
    run_git(&leaf_repo, &["commit", "-m", "leaf v0.1.0"]);
    let leaf_url = file_url(&leaf_repo);

    // 2. Create primary git repo `p9ir` with:
    //    - v0.1.0 (tag `v0.1.0` + commit `sha_v1`): returns 10, has `subpkg/` returning 7, has `ir/` subpkg,
    //      and depends transitively on `leafdep`!
    //    - main (commit #2 `sha_v2`): returns 20, `subpkg/` returns 77.
    let p9ir_repo = root.join("repos/p9ir");
    init_git_repo(&p9ir_repo);
    fs::create_dir_all(p9ir_repo.join("ir")).unwrap();
    fs::create_dir_all(p9ir_repo.join("subpkg")).unwrap();
    fs::write(
        p9ir_repo.join("taut.toml"),
        format!(
            "[package]\nname = \"p9ir\"\nversion = \"0.1.0\"\n\n[dependencies]\nleafdep = {{ git = \"{}\", branch = \"main\" }}\n",
            leaf_url
        ),
    )
    .unwrap();
    fs::write(
        p9ir_repo.join("p9ir.taut"),
        "import p9ir.ir\nimport leafdep\npub fn p9_ver() Int { 10 }\npub fn p9_combined() Int { ir.ir_magic() + leafdep.leaf_val() + p9_ver() }\n",
    )
    .unwrap();
    fs::write(p9ir_repo.join("ir/ir.taut"), "pub fn ir_magic() Int { 5 }\n").unwrap();
    fs::write(
        p9ir_repo.join("subpkg/taut.toml"),
        "[package]\nname = \"subpkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(p9ir_repo.join("subpkg/sub.taut"), "pub fn sub_val() Int { 7 }\n").unwrap();
    run_git(&p9ir_repo, &["add", "."]);
    run_git(&p9ir_repo, &["commit", "-m", "v0.1.0"]);
    let sha_v1 = run_git(&p9ir_repo, &["rev-parse", "HEAD"]);
    run_git(&p9ir_repo, &["tag", "v0.1.0"]);

    // Second commit on `main`
    fs::write(
        p9ir_repo.join("p9ir.taut"),
        "import p9ir.ir\nimport leafdep\npub fn p9_ver() Int { 20 }\npub fn p9_combined() Int { ir.ir_magic() + leafdep.leaf_val() + p9_ver() }\n",
    )
    .unwrap();
    fs::write(p9ir_repo.join("subpkg/sub.taut"), "pub fn sub_val() Int { 77 }\n").unwrap();
    run_git(&p9ir_repo, &["add", "."]);
    run_git(&p9ir_repo, &["commit", "-m", "v0.2.0 on main"]);
    let sha_v2 = run_git(&p9ir_repo, &["rev-parse", "HEAD"]);
    assert_ne!(sha_v1, sha_v2);
    let p9ir_url = file_url(&p9ir_repo);

    // 3. Create a SECOND distinct git repo with the SAME dep name `p9ir` to verify collision-free url_hash8!
    let alt_repo = root.join("repos/p9ir_alt");
    init_git_repo(&alt_repo);
    fs::write(
        alt_repo.join("taut.toml"),
        "[package]\nname = \"p9ir\"\nversion = \"0.9.0\"\n",
    )
    .unwrap();
    fs::write(alt_repo.join("alt.taut"), "pub fn alt_val() Int { 999 }\n").unwrap();
    run_git(&alt_repo, &["add", "."]);
    run_git(&alt_repo, &["commit", "-m", "alt main"]);
    let alt_url = file_url(&alt_repo);
    assert_ne!(git_url_hash8(&p9ir_url), git_url_hash8(&alt_url));

    // 4. Test auto-fetch WITHOUT manual `taut pkg sync` for:
    //    - `branch = "main"` (gets v2 = 20, plus transitive `ir` = 5 and `leafdep` = 100!)
    //    - `tag = "v0.1.0", subdir = "subpkg"` (gets v1 sub_val = 7!)
    //    - `rev = "<sha_v1>"` (gets v1 p9_ver = 10!)
    let app_dir = root.join("app_main");
    fs::create_dir_all(&app_dir).unwrap();
    fs::write(
        app_dir.join("taut.toml"),
        format!(
            "[package]\nname = \"app_main\"\nversion = \"0.1.0\"\n\n[dependencies]\np9_main = {{ git = \"{}\", branch = \"main\" }}\np9_sub_v1 = {{ git = \"{}\", tag = \"v0.1.0\", subdir = \"subpkg\" }}\np9_rev_v1 = {{ git = \"{}\", rev = \"{}\" }}\n",
            p9ir_url, p9ir_url, p9ir_url, sha_v1
        ),
    )
    .unwrap();
    fs::write(
        app_dir.join("main.taut"),
        "import p9_main\nimport p9_sub_v1\nimport p9_rev_v1\npub fn main() Int { p9_main.p9_combined() + p9_sub_v1.sub_val() + p9_rev_v1.p9_ver() }\n",
    )
    .unwrap();

    let prog = load_program_with_imports(&app_dir.join("main.taut"))
        .expect("auto-fetch git deps (branch + tag/subdir + rev + transitive) must succeed");
    // Verify cache paths follow collision-free `cache/git/{dep_name}-{url_hash8}-{ref_slug}`!
    let expected_h8 = git_url_hash8(&p9ir_url);
    assert!(
        cache_dir
            .join("git")
            .join(format!("p9_main-{}-main", expected_h8))
            .is_dir(),
        "expected salted cache dir for p9_main"
    );
    assert!(
        cache_dir
            .join("git")
            .join(format!("p9_sub_v1-{}-v0.1.0", expected_h8))
            .join("subpkg")
            .is_dir(),
        "expected salted cache dir + subdir for p9_sub_v1"
    );
    assert!(
        cache_dir
            .join("git")
            .join(format!("p9_rev_v1-{}-{}", expected_h8, sha_v1))
            .is_dir(),
        "expected salted cache dir for p9_rev_v1"
    );
    // Verify `p9_sub_v1` loaded v0.1.0 (`sub_val() == 7`), NOT main's 77!
    assert_eq!(fn_return_int(&prog, "sub_val"), Some(7));
    // Verify `leafdep` transitive dep loaded (`leaf_val() == 100`) and `ir_magic() == 5`!
    assert_eq!(fn_return_int(&prog, "leaf_val"), Some(100));
    assert_eq!(fn_return_int(&prog, "ir_magic"), Some(5));

    // Verify collision-free second app with the SAME dep name `p9_main` pointing to `alt_url`!
    let app_alt = root.join("app_alt");
    fs::create_dir_all(&app_alt).unwrap();
    fs::write(
        app_alt.join("taut.toml"),
        format!(
            "[package]\nname = \"app_alt\"\nversion = \"0.1.0\"\n\n[dependencies]\np9_main = {{ git = \"{}\", branch = \"main\" }}\n",
            alt_url
        ),
    )
    .unwrap();
    fs::write(
        app_alt.join("main.taut"),
        "import p9_main\npub fn main() Int { p9_main.alt_val() }\n",
    )
    .unwrap();
    let prog_alt = load_program_with_imports(&app_alt.join("main.taut"))
        .expect("same dep name from different git URL must not collide in cache");
    assert_eq!(fn_return_int(&prog_alt, "alt_val"), Some(999));

    // 5. Test `[patch]` inline table local path override takes top priority over git dep!
    let local_override = root.join("local_p9_override");
    fs::create_dir_all(&local_override).unwrap();
    fs::write(
        local_override.join("taut.toml"),
        "[package]\nname = \"p9ir\"\nversion = \"0.99.0\"\n",
    )
    .unwrap();
    fs::write(
        local_override.join("p9.taut"),
        "pub fn p9_ver() Int { 12345 }\n",
    )
    .unwrap();
    let app_patched = root.join("app_patched");
    fs::create_dir_all(&app_patched).unwrap();
    fs::write(
        app_patched.join("taut.toml"),
        format!(
            "[package]\nname = \"app_patched\"\nversion = \"0.1.0\"\n\n[dependencies]\np9_dep = {{ git = \"{}\", branch = \"main\" }}\n\n[patch]\np9_dep = {{ path = \"../local_p9_override\" }}\n",
            p9ir_url
        ),
    )
    .unwrap();
    fs::write(
        app_patched.join("main.taut"),
        "import p9_dep\npub fn main() Int { p9_dep.p9_ver() }\n",
    )
    .unwrap();
    let prog_patched = load_program_with_imports(&app_patched.join("main.taut"))
        .expect("[patch] inline path override must resolve local co-dev repo");
    assert_eq!(fn_return_int(&prog_patched, "p9_ver"), Some(12345));

    // 6. Test `taut.lock` commit pinning:
    //    Generate `taut.lock` on `app_lock` pointing to `branch = "main"` (currently `sha_v2`),
    //    then advance `p9ir` `main` to `sha_v3` (returning 30), clear cache, and reload `app_lock`!
    //    Because `taut.lock` pins `sha_v2`, `app_lock` MUST check out `sha_v2` (20, NOT 30) and pass `verify_lockfile`!
    let app_lock = root.join("app_lock");
    fs::create_dir_all(&app_lock).unwrap();
    fs::write(
        app_lock.join("taut.toml"),
        format!(
            "[package]\nname = \"app_lock\"\nversion = \"0.1.0\"\n\n[dependencies]\np9_pin = {{ git = \"{}\", branch = \"main\" }}\n",
            p9ir_url
        ),
    )
    .unwrap();
    fs::write(
        app_lock.join("main.taut"),
        "import p9_pin\npub fn main() Int { p9_pin.p9_ver() }\n",
    )
    .unwrap();
    let _ = load_program_with_imports(&app_lock.join("main.taut")).expect("initial fetch for lock");
    let (lock_txt, locked_n) = generate_lockfile(&app_lock).expect("generate taut.lock");
    assert!(locked_n >= 2 && lock_txt.contains(&sha_v2), "lock:\n{}", lock_txt);
    fs::write(app_lock.join("taut.lock"), &lock_txt).unwrap();
    assert!(verify_lockfile(&app_lock).is_ok(), "verify_lockfile must pass immediately after lock");
    let audit = audit_package(&app_lock).expect("audit app_lock");
    assert!(audit.ok, "audit failed: {:?}", audit.errors);

    // Advance upstream `p9ir` `main` to commit #3 (`p9_ver() == 30`) and wipe cache!
    fs::write(
        p9ir_repo.join("p9ir.taut"),
        "import p9ir.ir\nimport leafdep\npub fn p9_ver() Int { 30 }\npub fn p9_combined() Int { ir.ir_magic() + leafdep.leaf_val() + p9_ver() }\n",
    )
    .unwrap();
    run_git(&p9ir_repo, &["add", "."]);
    run_git(&p9ir_repo, &["commit", "-m", "v0.3.0 on main"]);
    let _ = fs::remove_dir_all(&cache_dir);

    let prog_pinned = load_program_with_imports(&app_lock.join("main.taut"))
        .expect("re-fetch with taut.lock must pin exact locked commit");
    assert_eq!(
        fn_return_int(&prog_pinned, "p9_ver"),
        Some(20),
        "taut.lock must pin sha_v2 (20), NOT new main tip (30)!"
    );
    assert!(
        verify_lockfile(&app_lock).is_ok(),
        "verify_lockfile must pass on fresh cache hydrated from taut.lock"
    );

    // 7. Test `TAUT_OFFLINE=1` fail-closed behavior on uncached git dep!
    let _ = fs::remove_dir_all(&cache_dir);
    let _offline_env = EnvGuard::set(&[("TAUT_OFFLINE", Some("1"))]);
    let offline_err = load_program_with_imports(&app_lock.join("main.taut"))
        .expect_err("TAUT_OFFLINE=1 on uncached git dep must fail closed");
    assert!(
        offline_err.contains("OFFLINE") && offline_err.contains("taut pkg sync"),
        "expected actionable OFFLINE diagnostic, got: {}",
        offline_err
    );

    // 8. Test `subdir = "../escape"` traversal fails closed on load!
    let app_bad_sub = root.join("app_bad_sub");
    fs::create_dir_all(&app_bad_sub).unwrap();
    fs::write(
        app_bad_sub.join("taut.toml"),
        format!(
            "[package]\nname = \"app_bad_sub\"\nversion = \"0.1.0\"\n\n[dependencies]\np9_bad = {{ git = \"{}\", branch = \"main\", subdir = \"../escape\" }}\n",
            p9ir_url
        ),
    )
    .unwrap();
    fs::write(
        app_bad_sub.join("main.taut"),
        "import p9_bad\npub fn main() Int { 0 }\n",
    )
    .unwrap();
    let sub_err = load_program_with_imports(&app_bad_sub.join("main.taut"))
        .expect_err("subdir traversal must fail closed");
    assert!(sub_err.contains("FAIL-CLOSED"), "got: {}", sub_err);

    let _ = fs::remove_dir_all(&root);
}
