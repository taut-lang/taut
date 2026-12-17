//! End-to-end regression tests for `DEF-202`:
//! Aligns `rt_checked_alloc_bytes` in `packages/taut-rt/core/verified_math.taut` with
//! `MAX_LIST_CAP` (`268_435_456`) so Pure-Taut RT `List[T]` growth past `1_048_576` elements
//! (`taut_list_push` & `taut_list_extend` realloc path) succeeds cleanly with `live=0` instead
//! of aborting with `SIGABRT`.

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
    let dir = std::env::temp_dir().join(format!("taut_def202_e2e_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn def202_rt_checked_alloc_bytes_unit_tests() {
    let root = repo_root();
    let std_dir = root.join("std");
    let core_pkg = root.join("packages/taut-rt/core");

    // 1. MIR interpreter (direct pure verification of `verified_math_test.taut`)
    let mir = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .env_remove("TAUT_RT_LEGACY_C_PAL")
        .args(["test", "--backend", "mir", core_pkg.to_str().unwrap()])
        .output()
        .expect("run taut test --backend mir packages/taut-rt/core");
    let mir_out = String::from_utf8_lossy(&mir.stdout);
    let mir_err = String::from_utf8_lossy(&mir.stderr);
    assert!(
        mir.status.success() && mir_out.contains("test result: ok. 1 passed; 0 failed"),
        "DEF-202 MIR unit test failed:\nstdout={mir_out}\nstderr={mir_err}"
    );

    // 2. Cranelift JIT (`live=0`)
    #[cfg(feature = "jit")]
    {
        let jit = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env_remove("TAUT_RT_LEGACY_C_PAL")
            .args(["test", "--backend", "jit", core_pkg.to_str().unwrap()])
            .output()
            .expect("run taut test --backend jit packages/taut-rt/core");
        let jit_out = String::from_utf8_lossy(&jit.stdout);
        let jit_err = String::from_utf8_lossy(&jit.stderr);
        assert!(
            jit.status.success()
                && jit_out.contains("test result: ok. 1 passed; 0 failed")
                && jit_out.contains("live=0"),
            "DEF-202 JIT unit test failed:\nstdout={jit_out}\nstderr={jit_err}"
        );
    }

    // 3. Kova (`live=0`, when available)
    if taut_kova::is_kova_available() {
        let kova = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env_remove("TAUT_RT_LEGACY_C_PAL")
            .args(["test", "--backend", "kova", core_pkg.to_str().unwrap()])
            .output()
            .expect("run taut test --backend kova packages/taut-rt/core");
        let kova_out = String::from_utf8_lossy(&kova.stdout);
        let kova_err = String::from_utf8_lossy(&kova.stderr);
        assert!(
            kova.status.success()
                && kova_out.contains("test result: ok. 1 passed; 0 failed")
                && kova_out.contains("live=0"),
            "DEF-202 Kova unit test failed:\nstdout={kova_out}\nstderr={kova_err}"
        );
    }
}

#[test]
fn def202_pure_rt_list_grows_past_1_1m_zero_leak() {
    let dir = temp_dir("list_1m");
    let src_path = dir.join("list_grow_def202_test.taut");
    let src = r#"
import std.testing

@test
fn test_list_grow_past_1_1m_push_and_extend_def202() {
    // 1. Push past 1,048,576 elements (triggers 1M -> 2M realloc in `rt_list_push`)
    var xs List[Int] = []
    var i = 0
    while i < 1100005 {
        xs.push(i)
        i += 1
    }
    testing.assert_eq_int(len(xs), 1100005, "len after 1,100,005 pushes")
    testing.assert_eq_int(xs[0], 0, "first elem")
    testing.assert_eq_int(xs[1048575], 1048575, "elem at old 1M-1 boundary")
    testing.assert_eq_int(xs[1048576], 1048576, "elem at old 1M boundary")
    testing.assert_eq_int(xs[1100004], 1100004, "last elem")

    // 2. Extend past 1,048,576 elements (triggers `rt_list_extend` realloc path)
    var chunk List[Int] = []
    var k = 0
    while k < 100000 {
        chunk.push(k + 1)
        k += 1
    }
    var big List[Int] = []
    var r = 0
    while r < 12 {
        big.extend(chunk)
        r += 1
    }
    testing.assert_eq_int(len(big), 1200000, "len after 12x100k extends")
    testing.assert_eq_int(big[0], 1, "extend first")
    testing.assert_eq_int(big[1048576], (1048576 % 100000) + 1, "extend past 1M")
    testing.assert_eq_int(big[1199999], 100000, "extend last")
}
"#;
    fs::write(&src_path, src).expect("write DEF-202 list growth test source");

    let root = repo_root();
    let std_dir = root.join("std");

    // 1. Default Pure-Taut RT LLVM AOT (`live=0`, previously SIGABRT at 1,048,577th push)
    let aot = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .env_remove("TAUT_RT_LEGACY_C_PAL")
        .args(["test", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run taut test --backend aot (default Pure-Taut RT)");
    let aot_out = String::from_utf8_lossy(&aot.stdout);
    let aot_err = String::from_utf8_lossy(&aot.stderr);
    assert!(
        aot.status.success()
            && aot_out.contains("test result: ok. 1 passed; 0 failed")
            && aot_out.contains("live=0"),
        "DEF-202 Pure-Taut RT LLVM AOT list >1.1M failed:\nstdout={aot_out}\nstderr={aot_err}"
    );

    // 2. Default Pure-Taut RT Kova (`live=0`, when available)
    if taut_kova::is_kova_available() {
        let kova = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env_remove("TAUT_RT_LEGACY_C_PAL")
            .args(["test", "--backend", "kova", src_path.to_str().unwrap()])
            .output()
            .expect("run taut test --backend kova (default Pure-Taut RT)");
        let kova_out = String::from_utf8_lossy(&kova.stdout);
        let kova_err = String::from_utf8_lossy(&kova.stderr);
        assert!(
            kova.status.success()
                && kova_out.contains("test result: ok. 1 passed; 0 failed")
                && kova_out.contains("live=0"),
            "DEF-202 Pure-Taut RT Kova list >1.1M failed:\nstdout={kova_out}\nstderr={kova_err}"
        );
    }

    // 3. Cranelift JIT parity (`live=0`)
    #[cfg(feature = "jit")]
    {
        let jit = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .env_remove("TAUT_RT_LEGACY_C_PAL")
            .args(["test", "--backend", "jit", src_path.to_str().unwrap()])
            .output()
            .expect("run taut test --backend jit");
        let jit_out = String::from_utf8_lossy(&jit.stdout);
        let jit_err = String::from_utf8_lossy(&jit.stderr);
        assert!(
            jit.status.success()
                && jit_out.contains("test result: ok. 1 passed; 0 failed")
                && jit_out.contains("live=0"),
            "DEF-202 JIT list >1.1M failed:\nstdout={jit_out}\nstderr={jit_err}"
        );
    }

    // 4. Legacy C11 fallback parity (`TAUT_RT_LEGACY_C_PAL=1`, `live=0`)
    let legacy = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .env("TAUT_RT_LEGACY_C_PAL", "1")
        .args(["test", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run taut test --backend aot (TAUT_RT_LEGACY_C_PAL=1)");
    let legacy_out = String::from_utf8_lossy(&legacy.stdout);
    let legacy_err = String::from_utf8_lossy(&legacy.stderr);
    assert!(
        legacy.status.success()
            && legacy_out.contains("test result: ok. 1 passed; 0 failed")
            && legacy_out.contains("live=0"),
        "DEF-202 Legacy C11 fallback list >1.1M failed:\nstdout={legacy_out}\nstderr={legacy_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}
