//! Structural Cross-Target Object & ABI Verification (Android AArch64 ELF64 + Windows ARM64/x86_64 COFF).
//!
//! Verifies real machine-code object emission, ELF64/COFF header machine architectures,
//! `@ffi.export` symbol presence, and Kotlin/JNI binding generation.

use std::fs;
use std::path::Path;
use std::process::Command;
use taut_llvm::llvm_aot::{BuildOptions, OutputKind, compile_with_options};
use taut_llvm::targets::resolve_target;
use taut_syntax::{ExprKind, Item, Program, parse};
use taut_verify::check_program;

fn emit_kotlin_via_pure_polyglot(prog: &Program, package_name: &str) -> String {
    use sha2::{Digest, Sha256};
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let poly_dir = repo_root.join("packages/taut-polyglot");
    let entry = poly_dir.join("main.taut");
    let mut files: Vec<_> = fs::read_dir(&poly_dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.extension().and_then(|s| s.to_str()) == Some("taut")
                && !p.file_name().and_then(|s| s.to_str()).unwrap_or("").ends_with("_test.taut")
        })
        .collect();
    files.sort();
    let mut hasher = Sha256::new();
    hasher.update(env!("CARGO_PKG_VERSION").as_bytes());
    hasher.update(std::env::consts::OS.as_bytes());
    hasher.update(std::env::consts::ARCH.as_bytes());
    for f in &files {
        hasher.update(f.file_name().unwrap().to_string_lossy().as_bytes());
        hasher.update(fs::read(f).unwrap());
    }
    let digest = format!("{:x}", hasher.finalize());
    let ext = if cfg!(windows) { ".exe" } else { "" };
    let cache_dir = taut_syntax::cache::cache_root().join("pure_tools");
    let _ = fs::create_dir_all(&cache_dir);
    let tool_bin = cache_dir.join(format!("taut-polyglot_test_{}{}", &digest[..16], ext));
    if !tool_bin.is_file() {
        let p = taut_pkg::load_package(&entry, taut_pkg::LoadMode::Production)
            .expect("load packages/taut-polyglot/main.taut");
        let rep = check_program(&p);
        assert!(rep.ok, "verify packages/taut-polyglot failed: {:?}", rep.diagnostics);
        let tmp_bin = cache_dir.join(format!(
            "taut-polyglot_test_{}_tmp_{}{}",
            &digest[..16],
            std::process::id(),
            ext
        ));
        let mut opts = BuildOptions::default();
        opts.opt_level = "O1".into();
        opts.apply_verified_mir(&rep.mir);
        compile_with_options(&p, &tmp_bin, &opts).expect("compile packages/taut-polyglot");
        if fs::rename(&tmp_bin, &tool_bin).is_err() {
            let _ = fs::remove_file(&tmp_bin);
        }
    }
    let fn_json: Vec<serde_json::Value> = prog
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(f) if (f.is_pub || f.attrs.iter().any(|a| a.name == "ffi.export")) && !f.is_ghost && !f.is_test => {
                let csym = f
                    .attrs
                    .iter()
                    .find(|a| a.name == "ffi.export")
                    .and_then(|a| a.args.first())
                    .and_then(|a| match &a.value.kind {
                        ExprKind::Str(s) if !s.trim().is_empty() => Some(s.clone()),
                        _ => None,
                    })
                    .unwrap_or_else(|| f.name.clone());
                let params: Vec<serde_json::Value> = f
                    .params
                    .iter()
                    .map(|p| serde_json::json!({ "name": p.name, "type": p.ty.display_name(), "is_inout": p.is_inout }))
                    .collect();
                Some(serde_json::json!({
                    "name": f.name,
                    "c_symbol": csym,
                    "is_async": f.is_async,
                    "is_pure": f.is_pure,
                    "params": params,
                    "return_type": f.ret_ty.as_ref().map(|t| t.display_name()).unwrap_or_else(|| "Unit".into()),
                }))
            }
            _ => None,
        })
        .collect();
    let run_dir = std::env::temp_dir().join(format!("taut_cross_kt_{}", std::process::id()));
    let _ = fs::remove_dir_all(&run_dir);
    fs::create_dir_all(&run_dir).unwrap();
    let abi_p = run_dir.join("abi.json");
    let out_d = run_dir.join("out");
    fs::write(
        &abi_p,
        serde_json::to_string_pretty(&serde_json::json!({
            "abi_version": 1,
            "module": "cross_abi",
            "functions": fn_json,
            "records": [],
            "c_structs": [],
            "enums": [],
        }))
        .unwrap(),
    )
    .unwrap();
    let out = Command::new(&tool_bin)
        .args([
            "--abi",
            abi_p.to_str().unwrap(),
            "--target",
            "kotlin",
            "--kotlin-pkg",
            package_name,
            "--out",
            out_d.to_str().unwrap(),
        ])
        .output()
        .expect("run Pure-Taut taut-polyglot");
    assert!(
        out.status.success(),
        "taut-polyglot kotlin failed: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let kt = fs::read_to_string(out_d.join("CrossAbi.kt")).unwrap();
    let _ = fs::remove_dir_all(&run_dir);
    kt
}

fn has_clang() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn bytes_contain_ascii(haystack: &[u8], needle: &str) -> bool {
    let nb = needle.as_bytes();
    haystack.windows(nb.len()).any(|w| w == nb)
}

#[test]
fn cross_target_android_aarch64_elf64_and_windows_coff_abi_headers_and_symbols() {
    if !has_clang() {
        return;
    }
    let src = r#"
import std.ffi

@ffi.export
pub pure fn taut_cross_add(a Int, b Int) Int {
    a + b
}

@ffi.export
pub pure fn taut_cross_mul_f32(x Float32, y Float32) Float32 {
    x * y
}
"#;
    let prog = parse(src).expect("parse cross-target FFI program");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Kotlin/Android JNI bindings check (via Pure-Taut `packages/taut-polyglot`)
    let kt = emit_kotlin_via_pure_polyglot(&prog, "com.taut.mobile");
    assert!(
        kt.contains("package com.taut.mobile")
            && kt.contains("taut_cross_add")
            && kt.contains("taut_cross_mul_f32"),
        "Kotlin bindings missing expected package/exports:\n{}",
        kt
    );

    let tmp_dir = std::env::temp_dir().join(format!("taut_cross_abi_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();

    // 2. Android AArch64 ELF64 object (EM_AARCH64 = 183 = 0x00B7)
    let android_obj = tmp_dir.join("android_aarch64.o");
    let android_opts = BuildOptions {
        opt_level: "O2".into(),
        output_kind: OutputKind::Object,
        resolved_target: Some(resolve_target("aarch64-linux-android").expect("android target")),
        ..Default::default()
    };
    compile_with_options(&prog, &android_obj, &android_opts).expect("compile Android AArch64 ELF64");
    let elf = fs::read(&android_obj).expect("read Android ELF64");
    assert!(elf.len() >= 64, "ELF64 object too small");
    assert_eq!(&elf[0..4], b"\x7fELF", "invalid ELF magic");
    assert_eq!(elf[4], 2, "expected ELFCLASS64");
    let e_machine = u16::from_le_bytes([elf[18], elf[19]]);
    assert_eq!(e_machine, 183, "expected EM_AARCH64 (183), got {}", e_machine);
    assert!(
        bytes_contain_ascii(&elf, "taut_cross_add"),
        "Android ELF64 missing exported symbol `taut_cross_add`"
    );

    // 3. Windows ARM64 COFF object (IMAGE_FILE_MACHINE_ARM64 = 0xAA64)
    let win_arm_obj = tmp_dir.join("win_arm64.obj");
    let win_arm_opts = BuildOptions {
        opt_level: "O2".into(),
        output_kind: OutputKind::Object,
        resolved_target: Some(resolve_target("aarch64-pc-windows-msvc").expect("win arm64 target")),
        ..Default::default()
    };
    compile_with_options(&prog, &win_arm_obj, &win_arm_opts).expect("compile Windows ARM64 COFF");
    let coff_arm = fs::read(&win_arm_obj).expect("read Windows ARM64 COFF");
    assert!(coff_arm.len() >= 20, "COFF object too small");
    let m_arm = u16::from_le_bytes([coff_arm[0], coff_arm[1]]);
    assert_eq!(
        m_arm, 0xAA64,
        "expected IMAGE_FILE_MACHINE_ARM64 (0xAA64), got 0x{:04X}",
        m_arm
    );
    assert!(
        bytes_contain_ascii(&coff_arm, "taut_cross_add"),
        "Windows ARM64 COFF missing exported symbol `taut_cross_add`"
    );

    // 4. Windows x86_64 COFF object (IMAGE_FILE_MACHINE_AMD64 = 0x8664)
    let win_x64_obj = tmp_dir.join("win_x64.obj");
    let win_x64_opts = BuildOptions {
        opt_level: "O2".into(),
        output_kind: OutputKind::Object,
        resolved_target: Some(resolve_target("x86_64-pc-windows-msvc").expect("win x64 target")),
        ..Default::default()
    };
    compile_with_options(&prog, &win_x64_obj, &win_x64_opts).expect("compile Windows x64 COFF");
    let coff_x64 = fs::read(&win_x64_obj).expect("read Windows x64 COFF");
    assert!(coff_x64.len() >= 20, "COFF object too small");
    let m_x64 = u16::from_le_bytes([coff_x64[0], coff_x64[1]]);
    assert_eq!(
        m_x64, 0x8664,
        "expected IMAGE_FILE_MACHINE_AMD64 (0x8664), got 0x{:04X}",
        m_x64
    );
    assert!(
        bytes_contain_ascii(&coff_x64, "taut_cross_add"),
        "Windows x64 COFF missing exported symbol `taut_cross_add`"
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn x86_32bit_hosted_ir_and_coff_elf_objects() {
    if !has_clang() {
        return;
    }
    let src = r#"
import std.ffi

extern "C" fn c_copy_len(n USize, delta ISize) USize

@ffi.export
pub pure fn x86_text_and_usize(a Text, b Text, n USize) Int {
    let eq = if a == b { 1 } else { 0 }
    let s = a ++ b
    eq + len(s) + (n.as!(Int))
}

pub fn call_ext(n USize, d ISize) USize {
    unsafe { c_copy_len(n, d) }
}
"#;
    let prog = parse(src).expect("parse 32-bit x86 ABI program");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let tmp_dir = std::env::temp_dir().join(format!("taut_x86_32_abi_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();

    // 1. Verify LLVM IR for both linux-x86 and windows-x86 uses 32-bit size_t/ssize_t!
    for tname in ["linux-x86", "windows-x86"] {
        let target = resolve_target(tname).expect("resolve 32-bit x86 target");
        let opts = BuildOptions {
            opt_level: "O2".into(),
            output_kind: OutputKind::Object,
            resolved_target: Some(target),
            ..Default::default()
        };
        let ir = taut_llvm::llvm_aot::emit_llvm_ir_with_build_options(&prog, &opts)
            .unwrap_or_else(|e| panic!("emit IR for {}: {}", tname, e));
        assert!(
            ir.contains("declare i32 @memcmp(ptr, ptr, i32)"),
            "{}: expected 32-bit @memcmp(ptr, ptr, i32) in IR",
            tname
        );
        assert!(
            !ir.contains("declare i32 @memcmp(ptr, ptr, i64)"),
            "{}: must not emit 64-bit @memcmp on 32-bit target",
            tname
        );
        assert!(
            ir.contains("declare void @llvm.memcpy.p0.p0.i32(ptr, ptr, i32, i1)"),
            "{}: expected 32-bit @llvm.memcpy.p0.p0.i32 in IR",
            tname
        );
        assert!(
            ir.contains("declare i32 @c_copy_len(i32, i32)"),
            "{}: expected USize/ISize extern ABI to lower to i32, IR excerpt:\n{}",
            tname,
            ir.lines().filter(|l| l.contains("c_copy_len")).collect::<Vec<_>>().join("\n")
        );
    }

    // 2. Real Linux i686 ELF32 object (EM_386 = 3)
    let elf32_obj = tmp_dir.join("linux_x86.o");
    let linux_opts = BuildOptions {
        opt_level: "O2".into(),
        output_kind: OutputKind::Object,
        resolved_target: Some(resolve_target("linux-x86").unwrap()),
        ..Default::default()
    };
    compile_with_options(&prog, &elf32_obj, &linux_opts).expect("compile linux-x86 ELF32");
    let elf32 = fs::read(&elf32_obj).expect("read linux-x86 ELF32");
    assert_eq!(&elf32[0..4], b"\x7fELF");
    assert_eq!(elf32[4], 1, "expected ELFCLASS32");
    assert_eq!(u16::from_le_bytes([elf32[18], elf32[19]]), 3, "expected EM_386 (3)");

    // 3. Real Windows i686 COFF object (IMAGE_FILE_MACHINE_I386 = 0x014C)
    let win32_obj = tmp_dir.join("windows_x86.obj");
    let win_opts = BuildOptions {
        opt_level: "O2".into(),
        output_kind: OutputKind::Object,
        resolved_target: Some(resolve_target("windows-x86").unwrap()),
        ..Default::default()
    };
    compile_with_options(&prog, &win32_obj, &win_opts).expect("compile windows-x86 COFF");
    let coff32 = fs::read(&win32_obj).expect("read windows-x86 COFF");
    assert_eq!(
        u16::from_le_bytes([coff32[0], coff32[1]]),
        0x014C,
        "expected IMAGE_FILE_MACHINE_I386 (0x014C)"
    );

    // 4. Static library archiver works cleanly (`ar` / `llvm-ar` fallback)
    let static_lib = tmp_dir.join("libx86_test.a");
    let static_opts = BuildOptions {
        opt_level: "O1".into(),
        output_kind: OutputKind::StaticLib,
        resolved_target: Some(resolve_target("linux-x86").unwrap()),
        ..Default::default()
    };
    compile_with_options(&prog, &static_lib, &static_opts).expect("build static archive");
    let ar_bytes = fs::read(&static_lib).expect("read .a archive");
    assert!(ar_bytes.starts_with(b"!<arch>\n"), "invalid static archive header");

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn extern_fn_collision_isolation_formal_e0202_and_rc_audit() {
    // 1. Formal same-package E0202: `extern "C" fn open` vs `fn open` MUST fail closed!
    let same_pkg_conflict = r#"
extern "C" fn open(path Ptr[UInt8], flags Int32) Int32
pub fn open(x Int) Int { x + 1 }
pub fn main() Int { open(1) }
"#;
    let p1 = parse(same_pkg_conflict).expect("parse same-pkg conflict");
    let r1 = check_program(&p1);
    assert!(
        !r1.ok && r1.diagnostics.iter().any(|d| d.code == "E0202"),
        "expected E0202 for same-package extern fn vs fn collision, got: {:?}",
        r1.diagnostics
    );

    // 2. Formal same-package E0202: incompatible duplicate `extern "C" fn` signatures MUST fail closed!
    let dup_extern_conflict = r#"
extern "C" fn dup_sym(x Int32) Int32
extern "C" fn dup_sym(x Int64) Int64
pub fn main() Int { 0 }
"#;
    let p2 = parse(dup_extern_conflict).expect("parse dup extern conflict");
    let r2 = check_program(&p2);
    assert!(
        !r2.ok && r2.diagnostics.iter().any(|d| d.code == "E0202"),
        "expected E0202 for conflicting duplicate extern fn signatures, got: {:?}",
        r2.diagnostics
    );

    // 3. Cross-package collision isolation: user `extern "C" fn open(...) Int32` + `import std.os.fs`
    //    MUST NOT emit `@__tn_rc_dec` on the integer fd, MUST preserve `@open` link symbol, and MUST pass `rc_audit`!
    let tmp_dir = std::env::temp_dir().join(format!("taut_ext_collide_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();
    let main_taut = tmp_dir.join("main.taut");
    fs::write(
        &main_taut,
        r#"
import std.os.fs

extern "C" fn open(path Ptr[UInt8], flags Int32) Int32
extern "C" fn close(fd Int32) Int32

pub fn probe_fd(p Ptr[UInt8]) Int32 {
    let exists = fs.exists("/nonexistent_taut_path")
    let fd = unsafe { open(p, 0.as(Int32)) }
    if fd >= (0.as(Int32)) {
        discard unsafe { close(fd) }
    }
    if exists { fd } else { fd }
}
"#,
    )
    .unwrap();
    let loaded = taut_pkg::load_program_with_imports(&main_taut).expect("load cross-pkg extern collision");
    let rep = check_program(&loaded);
    assert!(
        rep.ok,
        "expected cross-pkg extern `open` + `import std.os.fs` to verify cleanly, got: {:?}",
        rep.diagnostics
    );
    let mut opts = BuildOptions::default();
    opts.apply_verified_mir(&rep.mir);
    let ir = taut_llvm::llvm_aot::emit_llvm_ir_with_build_options(&loaded, &opts)
        .expect("emit LLVM IR for isolated extern fn");
    assert!(
        ir.contains("declare i32 @open(ptr, i32)"),
        "expected unmangled C symbol `declare i32 @open(ptr, i32)` in IR"
    );
    let probe_fn_ir = ir
        .split("define internal i64 @taut_fn_probe_fd(")
        .nth(1)
        .and_then(|rest| rest.split("\n}\n").next())
        .expect("find taut_fn_probe_fd IR");
    assert!(
        probe_fn_ir.contains("call i32 @open("),
        "probe_fd must call `@open`, got:\n{}",
        probe_fn_ir
    );
    assert!(
        !probe_fn_ir.contains("__tn_rc_dec"),
        "probe_fd must NEVER call `__tn_rc_dec` on scalar Int32 fd! IR:\n{}",
        probe_fn_ir
    );
    let rc_rep = taut_llvm::translation_validation::audit_llvm_ir_rc_balance(&ir);
    assert!(rc_rep.ok, "rc_audit failed: {:?}", rc_rep.violations);
    let _ = fs::remove_dir_all(&tmp_dir);
}
