//! End-to-end Perceus RC soundness (`live=0`) regression suite for `DEF-182`.
//!
//! Verifies that passing fresh heap-allocated `Text` (e.g. `f"{dir}/..."`) to
//! read-only non-escaping `std.os.fs` / `sys_fs_*` wrappers (`fs.mkdir_all`,
//! `fs.is_dir`, `fs.is_file`, `fs.stat`, `fs.read_dir`, `fs.read`, `fs.write`,
//! `fs.rename`, `fs.remove_file`, `fs.remove_dir_all`, plus `fs.write_bytes` /
//! `fs.read_bytes`) reclaims every temporary `Text` with `live=0` on BOTH
//! `--backend kova` (`O0` & `O2`) AND `--backend aot`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repo root")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_def182_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn def182_kova_sys_fs_read_only_text_temps_live_zero_parity() {
    if !taut_kova::is_kova_available() {
        eprintln!(
            "skipping def182_kova_sys_fs_read_only_text_temps_live_zero_parity: kova not available"
        );
        return;
    }

    let dir = temp_dir("matrix");
    let src_path = dir.join("def182_fs_test.taut");
    let work_root = dir.join("fs_sandbox");
    let work_root_str = work_root.to_string_lossy().replace('\\', "/");

    let src = format!(
        r#"
import std.os.fs

@test
fn test_def182_fs_lifecycle_heap_text_temps_live_zero() {{
    let root = "{work_root_str}/lifecycle"
    let sub = f"{{root}}/nested"
    let file_a = f"{{sub}}/a.txt"
    let file_b = f"{{sub}}/b.txt"

    assert fs.mkdir_all(f"{{root}}/nested")
    assert fs.is_dir(f"{{root}}/nested")
    assert !fs.is_file(f"{{root}}/nested")

    let wrote = fs.write(f"{{sub}}/a.txt", f"hello-{{40 + 2}}")
    assert wrote.is_ok()
    assert fs.is_file(f"{{sub}}/a.txt")
    assert !fs.is_dir(f"{{sub}}/a.txt")

    let st = fs.stat(f"{{sub}}/a.txt")
    assert st.exists && st.is_file && !st.is_dir && st.size == 8

    let entries = fs.read_dir(f"{{root}}/nested")
    assert len(entries) == 1 && entries[0] == "a.txt"

    let content = fs.read(f"{{sub}}/a.txt").unwrap_or("")
    assert content == "hello-42"

    assert fs.rename(f"{{sub}}/a.txt", f"{{sub}}/b.txt")
    assert !fs.is_file(file_a) && fs.is_file(file_b)

    assert fs.remove_file(f"{{sub}}/b.txt")
    assert !fs.is_file(f"{{sub}}/b.txt")
    assert fs.remove_dir_all(f"{{root}}")
    assert !fs.is_dir(f"{{root}}")
}}

@test
fn test_def182_fs_bytes_and_missing_paths_live_zero() {{
    let root = "{work_root_str}/bytes_case"
    assert fs.mkdir_all(f"{{root}}/bin")
    let raw = Bytes.from_text(f"bin-{{7 * 6}}")
    let wb = fs.write_bytes(f"{{root}}/bin/data.bin", raw)
    assert wb.is_ok()
    let rb = fs.read_bytes(f"{{root}}/bin/data.bin")
    assert rb.is_ok()
    assert !fs.is_file(f"{{root}}/bin/does_not_exist.bin")
    assert !fs.is_dir(f"{{root}}/bin/does_not_exist_dir")
    assert fs.remove_file(f"{{root}}/bin/data.bin")
    assert fs.remove_dir_all(f"{{root}}")
}}
"#
    );
    fs::write(&src_path, src).expect("write def182_fs_test.taut");

    for (backend, opt) in [("kova", "O0"), ("kova", "O2"), ("aot", "O0")] {
        let _ = fs::remove_dir_all(&work_root);
        let mut cmd = Command::new(taut_bin());
        cmd.current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CHECK_LEAKS", "1")
            .arg("test")
            .arg(&src_path)
            .arg("--backend")
            .arg(backend)
            .arg("--opt")
            .arg(opt);
        let out = cmd.output().expect("run taut test for DEF-182");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-182 failed on backend={backend} opt={opt}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("2 passed; 0 failed"),
            "DEF-182 expected 2 passed on backend={backend} opt={opt}:\n{stdout}"
        );
        let mut checked = 0usize;
        for line in stdout.lines().filter(|l| l.contains("test test_def182_")) {
            assert!(
                line.contains("live=0"),
                "DEF-182 leak detected on backend={backend} opt={opt}: {line}"
            );
            checked += 1;
        }
        assert_eq!(
            checked, 2,
            "DEF-182 expected 2 test result lines on backend={backend} opt={opt}:\n{stdout}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
