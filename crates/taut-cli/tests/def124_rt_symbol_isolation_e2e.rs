//! End-to-end linker-isolation regression tests for `DEF-124` and `D-74` Wave 2.
//!
//! Verifies that user code defining types and `pub fn` methods whose names intentionally match
//! internal Pure-Taut runtime helper types (`ObjPtr`, `RawAddr`, `PalAddr`, `SyncAddr` with
//! `is_null`, `addr`, `offset`) compiles, links, and runs cleanly across BOTH `--backend aot`
//! (LLVM) and `--backend kova` with `live=0` and zero symbol clashes, and that `--lib static
//! --no-runtime` exports ONLY `@ffi.export` symbols.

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
    let dir = std::env::temp_dir().join(format!("taut_def124_e2e_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn def124_user_objptr_methods_no_runtime_symbol_clash() {
    let dir = temp_dir("objptr_clash");
    let src_path = dir.join("objptr_user.taut");
    // Deliberately collides with the exact helper names previously leaked by `core_abi`, `pal_*`,
    // and `sync_abi` (`ObjPtr.{is_null,addr}`, `RawAddr.{is_null,addr,offset}`,
    // `PalAddr.{is_null,addr}`, `SyncAddr.{is_null,addr}`), while exercising Core + Sync + PAL
    // runtime units simultaneously.
    let src = r#"
import std.os.env

@distinct
pub type RawAddr = Int

impl RawAddr {
    pub fn is_null(self) Bool { self.raw() == 0 }
    pub fn addr(self) Int { self.raw() + 100 }
    pub fn offset(self, n Int) RawAddr { RawAddr.from(self.raw() + n) }
}

pub record ObjPtr {
    pub raw Int
}

impl ObjPtr {
    pub fn is_null(self) Bool { self.raw == 0 }
    pub fn addr(self) Int { self.raw + 200 }
}

pub record PalAddr {
    pub raw Int
}

impl PalAddr {
    pub fn is_null(self) Bool { self.raw == 0 }
    pub fn addr(self) Int { self.raw + 300 }
}

pub record SyncAddr {
    pub raw Int
}

impl SyncAddr {
    pub fn is_null(self) Bool { self.raw == 0 }
    pub fn addr(self) Int { self.raw + 400 }
}

fn exercise_all() Int {
    let r = RawAddr.from(7).offset(5)
    let o = ObjPtr { raw = 11 }
    let p = PalAddr { raw = 13 }
    let s = SyncAddr { raw = 17 }
    assert(!r.is_null())
    assert(!o.is_null())
    assert(!p.is_null())
    assert(!s.is_null())
    assert(RawAddr.from(0).is_null())
    assert(ObjPtr { raw = 0 }.is_null())

    // Touch Core ABI (`Bytes`), Sync ABI (`Mutex`), and OS PAL (`Env.get`) so all 3 runtime units link!
    var b = Bytes.with_capacity(16)
    b.push(42 as UInt8)
    let m = Mutex.new(10)
    m.set(m.get() + b.len())
    let _env_probe = env.Env.get("TAUT_DEF124_UNSET_ENV_PROBE")

    r.addr() + o.addr() + p.addr() + s.addr() + m.get()
}

@test
fn test_def124_user_objptr_isolation() {
    // (12 + 100) + (11 + 200) + (13 + 300) + (17 + 400) + 11 = 112 + 211 + 313 + 417 + 11 = 1064
    assert(exercise_all() == 1064)
}

pub fn main() Int {
    let total = exercise_all()
    print(f"def124_ok={total}")
    if total == 1064 { 0 } else { 1 }
}
"#;
    fs::write(&src_path, src).expect("write test source");

    let root = repo_root();
    let std_dir = root.join("std");

    // 1. LLVM AOT test (`live=0`, zero duplicate symbol clash)
    let aot_test = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .args(["test", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run taut test --backend aot");
    let aot_out = String::from_utf8_lossy(&aot_test.stdout);
    let aot_err = String::from_utf8_lossy(&aot_test.stderr);
    assert!(
        aot_test.status.success(),
        "DEF-124 LLVM AOT test failed:\nstdout={aot_out}\nstderr={aot_err}"
    );
    assert!(
        aot_out.contains("live=0"),
        "DEF-124 LLVM AOT test expected live=0:\nstdout={aot_out}\nstderr={aot_err}"
    );

    // 2. LLVM AOT executable build + run
    let aot_bin = dir.join(if cfg!(windows) { "prog_aot.exe" } else { "prog_aot" });
    let aot_bld = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            aot_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build LLVM AOT binary");
    assert!(
        aot_bld.status.success(),
        "DEF-124 LLVM AOT build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&aot_bld.stdout),
        String::from_utf8_lossy(&aot_bld.stderr)
    );
    let aot_run = Command::new(&aot_bin).output().expect("run AOT binary");
    assert!(
        aot_run.status.success()
            && String::from_utf8_lossy(&aot_run.stdout).contains("def124_ok=1064"),
        "DEF-124 LLVM AOT run mismatch: status={:?} stdout={}",
        aot_run.status,
        String::from_utf8_lossy(&aot_run.stdout)
    );

    // 3. Kova AOT test + build + run (when Kova is installed on host)
    if taut_kova::is_kova_available() {
        let kova_test = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .args(["test", "--backend", "kova", src_path.to_str().unwrap()])
            .output()
            .expect("run taut test --backend kova");
        let kova_out = String::from_utf8_lossy(&kova_test.stdout);
        let kova_err = String::from_utf8_lossy(&kova_test.stderr);
        assert!(
            kova_test.status.success(),
            "DEF-124 Kova test failed:\nstdout={kova_out}\nstderr={kova_err}"
        );
        assert!(
            kova_out.contains("test result: ok. 1 passed; 0 failed")
                && !kova_out.contains("leak"),
            "DEF-124 Kova test expected 1 passed with 0 leaks:\nstdout={kova_out}\nstderr={kova_err}"
        );

        let kova_bin = dir.join(if cfg!(windows) { "prog_kova.exe" } else { "prog_kova" });
        let kova_bld = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--backend",
                "kova",
                "--opt",
                "O2",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build Kova binary");
        assert!(
            kova_bld.status.success(),
            "DEF-124 Kova build failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&kova_bld.stdout),
            String::from_utf8_lossy(&kova_bld.stderr)
        );
        let kova_run = Command::new(&kova_bin).output().expect("run Kova binary");
        assert!(
            kova_run.status.success()
                && String::from_utf8_lossy(&kova_run.stdout).contains("def124_ok=1064"),
            "DEF-124 Kova run mismatch: status={:?} stdout={}",
            kova_run.status,
            String::from_utf8_lossy(&kova_run.stdout)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def124_staticlib_no_runtime_exports_only_ffi_exports() {
    let dir = temp_dir("staticlib_iso");
    let src_path = dir.join("mylib.taut");
    let src = r#"
import std.ffi

pub record ObjPtr {
    pub raw Int
}

impl ObjPtr {
    pub fn is_null(self) Bool { self.raw == 0 }
    pub fn addr(self) Int { self.raw + 1 }
}

@ffi.export
pub fn mylib_check(x Int) Int {
    let p = ObjPtr { raw = x }
    if p.is_null() { 0 } else { p.addr() }
}
"#;
    fs::write(&src_path, src).expect("write mylib.taut");

    let root = repo_root();
    let std_dir = root.join("std");
    let llvm_lib = dir.join("libmylib_llvm.a");

    let bld = Command::new(taut_bin())
        .current_dir(&root)
        .env("TAUT_STD_DIR", &std_dir)
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "--lib",
            "static",
            "--no-runtime",
            "-o",
            llvm_lib.to_str().unwrap(),
        ])
        .output()
        .expect("build LLVM staticlib");
    assert!(
        bld.status.success(),
        "LLVM --lib static --no-runtime failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&bld.stdout),
        String::from_utf8_lossy(&bld.stderr)
    );

    #[cfg(unix)]
    {
        let nm = Command::new("nm")
            .args(["-gU", llvm_lib.to_str().unwrap()])
            .output()
            .expect("run nm -gU on LLVM staticlib");
        assert!(nm.status.success());
        let stdout = String::from_utf8_lossy(&nm.stdout);
        assert!(
            stdout.contains("mylib_check"),
            "expected exported mylib_check in LLVM staticlib:\n{stdout}"
        );
        assert!(
            !stdout.contains("ObjPtr") && !stdout.contains("taut_fn_"),
            "DEF-124: LLVM staticlib leaked non-@ffi.export symbols:\n{stdout}"
        );
    }

    if taut_kova::is_kova_available() {
        let kova_lib = dir.join("libmylib_kova.a");
        let kbld = Command::new(taut_bin())
            .current_dir(&root)
            .env("TAUT_STD_DIR", &std_dir)
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--backend",
                "kova",
                "--opt",
                "O2",
                "--lib",
                "static",
                "--no-runtime",
                "-o",
                kova_lib.to_str().unwrap(),
            ])
            .output()
            .expect("build Kova staticlib");
        assert!(
            kbld.status.success(),
            "Kova --lib static --no-runtime failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&kbld.stdout),
            String::from_utf8_lossy(&kbld.stderr)
        );
        #[cfg(unix)]
        {
            let nm = Command::new("nm")
                .args(["-gU", kova_lib.to_str().unwrap()])
                .output()
                .expect("run nm -gU on Kova staticlib");
            assert!(nm.status.success());
            let stdout = String::from_utf8_lossy(&nm.stdout);
            assert!(
                stdout.contains("mylib_check"),
                "expected exported mylib_check in Kova staticlib:\n{stdout}"
            );
            assert!(
                !stdout.contains("ObjPtr") && !stdout.contains("taut_fn_"),
                "DEF-124: Kova staticlib leaked non-@ffi.export symbols:\n{stdout}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
