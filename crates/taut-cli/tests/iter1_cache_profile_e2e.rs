use std::fs;
use std::process::Command;

#[test]
fn iter1_cache_warmup_std_and_profile_compile_e2e() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_iter1_e2e_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let iso_cache = tmp.join("cache");

    // 1. `--help` coverage for `cache warmup-std` and `--profile-compile`
    for (args, needle) in [
        (&["cache", "--help"][..], "warmup-std"),
        (&["check", "--help"][..], "--profile-compile"),
        (&["build", "--help"][..], "--profile-compile"),
    ] {
        let out = Command::new(taut_bin)
            .args(args)
            .output()
            .expect("run help");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.contains(needle),
            "`taut {:?}` missing `{}`:\nstdout={}\nstderr={}",
            args,
            needle,
            stdout,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. `taut cache warmup-std time ffi --dir <iso_cache>` pre-populates `std_*.{bin,json}` proof cache
    let warm = Command::new(taut_bin)
        .current_dir(repo_root)
        .args([
            "cache",
            "warmup-std",
            "time",
            "ffi",
            "--dir",
            iso_cache.to_str().unwrap(),
        ])
        .output()
        .expect("run taut cache warmup-std");
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm.status.success() && warm_out.contains("Warmed std/ proof cache:"),
        "`taut cache warmup-std` failed:\nstdout={}\nstderr={}",
        warm_out,
        String::from_utf8_lossy(&warm.stderr)
    );
    let fn_cache_dir = iso_cache.join("verify");
    let std_cached_count = walk_std_json_count(&fn_cache_dir);
    assert!(
        std_cached_count > 0,
        "expected warmed std_*.{{bin,json}} entries under `{}`, got 0 (stdout={})",
        fn_cache_dir.display(),
        warm_out
    );

    // 3. `taut check --profile-compile` using the warmed isolated cache
    let app_file = tmp.join("profile_app.taut");
    fs::write(
        &app_file,
        r#"
import std.time

pub pure fn fib_step(a Int where self >= 0 && self <= 1000, b Int where self >= 0 && self <= 1000) Int
    ensures result >= 0
{
    a + b
}

pub fn main() Int {
    let t = time.monotonic_ns()
    let v = fib_step(19, 23)
    if t >= 0 { v } else { 0 }
}
"#,
    )
    .unwrap();

    let chk = Command::new(taut_bin)
        .current_dir(repo_root)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .env("TAUT_CACHE_DIR", &iso_cache)
        .args(["check", app_file.to_str().unwrap(), "--profile-compile"])
        .output()
        .expect("run taut check --profile-compile");
    let chk_out = String::from_utf8_lossy(&chk.stdout);
    assert!(
        chk.status.success()
            && chk_out.contains("PASS")
            && chk_out.contains("=== Compile Profile")
            && chk_out.contains("load + parse + expand")
            && chk_out.contains("verify (L0 + L1)")
            && chk_out.contains("total"),
        "`taut check --profile-compile` failed:\nstdout={}\nstderr={}",
        chk_out,
        String::from_utf8_lossy(&chk.stderr)
    );

    // 4. `taut build --profile-compile` builds, prints all compile phases, and runs binary
    let out_bin = tmp.join("profile_app_bin");
    let bld = Command::new(taut_bin)
        .current_dir(repo_root)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .env("TAUT_CACHE_DIR", &iso_cache)
        .args([
            "build",
            app_file.to_str().unwrap(),
            "-o",
            out_bin.to_str().unwrap(),
            "--profile-compile",
        ])
        .output()
        .expect("run taut build --profile-compile");
    let bld_out = String::from_utf8_lossy(&bld.stdout);
    let has_backend_phases = (bld_out.contains("KIR emit") && bld_out.contains("kova compile"))
        || (bld_out.contains("LLVM IR emit") && bld_out.contains("clang + link"));
    assert!(
        bld.status.success()
            && bld_out.contains("=== Compile Profile")
            && bld_out.contains("load + parse + expand")
            && bld_out.contains("verify (L0 + L1)")
            && bld_out.contains("SSA MIR lower")
            && has_backend_phases
            && bld_out.contains("total"),
        "`taut build --profile-compile` failed:\nstdout={}\nstderr={}",
        bld_out,
        String::from_utf8_lossy(&bld.stderr)
    );

    let run = Command::new(&out_bin).output().expect("run built binary");
    assert!(
        run.status.success(),
        "built binary failed: {:?}",
        run
    );

    let _ = fs::remove_dir_all(&tmp);
}

fn walk_std_json_count(dir: &std::path::Path) -> usize {
    let mut n = 0usize;
    if let Ok(rd) = fs::read_dir(dir) {
        for ent in rd.flatten() {
            let p = ent.path();
            if p.is_dir() {
                n += walk_std_json_count(&p);
            } else if p.file_name().and_then(|s| s.to_str()).is_some_and(|s| {
                s.starts_with("std_") && (s.ends_with(".bin") || s.ends_with(".json"))
            }) {
                n += 1;
            }
        }
    }
    n
}
