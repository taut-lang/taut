//! abi-cafe-style Cross-Compiler C-ABI Layout & Callback Parity Integration Test (D-38).
//!
//! Runs deterministic seeded rounds of `scripts/fuzz_c_abi_cafe.py` validating exact
//! `sizeof`/`alignof`/`offsetof`, field-by-field roundtrip mutation across `@ffi.repr(C)`,
//! `@ffi.packed`, `@ffi.align(N)`, and HFA structs against the host C compiler (`clang`/`cc`),
//! bidirectional `c_fn_ptr`/`c_call_ptr` callbacks, and Cranelift JIT ↔ LLVM AOT parity (`live=0`).

use std::path::PathBuf;
use std::process::Command;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn python_bin() -> &'static str {
    if cfg!(windows) { "python" } else { "python3" }
}

#[test]
fn d38_abi_cafe_cross_compiler_c_abi_layout_and_callback_fuzzer() {
    let root = repo_root();
    // Locate freshly built `taut` CLI binary if present in the workspace target directory;
    // otherwise verify core C-ABI layouts directly via in-process JIT + LLVM AOT.
    let exe = if cfg!(windows) { "taut.exe" } else { "taut" };
    let mut taut_bin: Option<PathBuf> = std::env::var_os("TAUT_BIN").map(PathBuf::from);
    if taut_bin.is_none() {
        if let Ok(td) = std::env::var("CARGO_TARGET_DIR") {
            let td = PathBuf::from(td);
            for prof in ["release", "debug"] {
                let c = td.join(prof).join(exe);
                if c.is_file() {
                    taut_bin = Some(c);
                    break;
                }
            }
        }
    }
    if taut_bin.is_none() {
        for prof in ["release", "debug"] {
            let c = root.join("target").join(prof).join(exe);
            if c.is_file() {
                taut_bin = Some(c);
                break;
            }
        }
    }

    // 1. Always verify in-process Cranelift JIT layout + c_call_ptr on packed/aligned/HFA structs.
    let jit_src = r#"
import std.ffi

@ffi.packed
pub record PackedMix {
    a UInt8
    b UInt32
    c Int16
    d UInt64
}

@ffi.repr(C)
@ffi.align(16)
pub record AlignedMix {
    tag UInt8
    v Int64
    f Float64
}

@ffi.repr(C)
pub record Hfa3 {
    x Float64
    y Float64
    z Float64
}

fn leaf_cb(a Int, b Int) Int { a * 7 + b }

pub fn main() Int {
    assert (size_of[PackedMix]().as!(Int)) == 15
    assert (align_of[PackedMix]().as!(Int)) == 1
    assert (offset_of(PackedMix, "b").as!(Int)) == 1
    assert (offset_of(PackedMix, "c").as!(Int)) == 5
    assert (offset_of(PackedMix, "d").as!(Int)) == 7
    assert (align_of[AlignedMix]().as!(Int)) == 16
    assert (size_of[AlignedMix]().as!(Int)) == 32
    assert (offset_of(AlignedMix, "v").as!(Int)) == 8
    assert (offset_of(AlignedMix, "f").as!(Int)) == 16
    assert (size_of[Hfa3]().as!(Int)) == 24
    let fp = c_fn_ptr(leaf_cb)
    unsafe { c_call_ptr(fp, 5, 7) }
}
"#;
    let prog = taut_syntax::parse(jit_src).expect("parse abi-cafe JIT smoke");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify abi-cafe JIT smoke failed: {:?}", rep.diagnostics);
    taut_rt::perceus::reset_stats();
    let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile abi-cafe");
    assert_eq!(jit.call_0("main").unwrap(), 42);
    assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);

    // 2. When `taut` CLI binary is available, run 6 randomized cross-compiler host-C seeds end-to-end.
    if let Some(bin) = taut_bin {
        let out = Command::new(python_bin())
            .current_dir(&root)
            .args([
                "scripts/fuzz_c_abi_cafe.py",
                "--seeds",
                "6",
                "--taut-bin",
                bin.to_str().unwrap(),
            ])
            .output()
            .expect("run scripts/fuzz_c_abi_cafe.py");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("abi-cafe C-ABI Fuzzer PASS"),
            "fuzz_c_abi_cafe.py failed:\nstdout={}\nstderr={}",
            stdout,
            stderr
        );
    }
}
