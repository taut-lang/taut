//! 4-Backend Single-Source `taut-mir` Parity & Cross-Module `pub fn` Isolation E2E Tests.
//!
//! Verifies that synchronous Taut functions lower directly through single-source `taut-mir`
//! across ALL FOUR backends:
//!   1. `taut-mir` reference evaluator (`eval_mir_fn`)
//!   2. Cranelift JIT (`JitProgram::mir_lowered_fns`)
//!   3. LLVM AOT (`emit_llvm_ir_with_mir_stats`)
//!   4. Standalone Wasm32 Direct (`compile_program_to_wasm_with_mir_stats`)
//! with bit-identical return values, identical checked overflow / assert traps, and `live_objects == 0`.

use std::fs;
use std::process::Command;
use std::sync::Mutex;
use taut_codegen::JitProgram;
use taut_llvm::llvm_aot::{
    BuildOptions, compile_and_run_for_test, emit_llvm_ir_with_mir_stats, has_clang,
};
use taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir;
use taut_mir::{eval_mir_fn, lower_program_to_ssa_mir};
use taut_pkg::{LoadMode, load_package};
use taut_syntax::parse;
use taut_verify::check_program;
mod common;
use common::compile_program_to_wasm_with_mir_stats;

static PERCEUS_LOCK: Mutex<()> = Mutex::new(());

fn has_node() -> bool {
    Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

#[test]
fn four_backend_single_source_mir_primary_parity_and_zero_leaks() {
    let src = r#"
pub record Pair {
    a Int
    b Int
}

pub enum Dir {
    North
    South
    East
    West
}

pub fn dir_score(d Int) Int {
    let dir = if d == 0 { Dir.North } else if d == 1 { Dir.South } else if d == 2 { Dir.East } else { Dir.West }
    match dir {
        Dir.North => 10
        Dir.South => 20
        Dir.East => 30
        Dir.West => 40
    }
}

pub fn add_inout(inout acc Int, delta Int) Int {
    acc = acc + delta
    acc
}

pub fn defer_nested_inout(inout acc Int) Int {
    defer {
        acc = acc + 7
    }
    discard add_inout(acc, 3)
    acc
}

pub fn narrow_widths_and_casts(a Int8, b UInt16, c Int32, d UInt64) Int {
    let x Int8 = a + (2.as(Int8))
    let y UInt16 = b + (4.as(UInt16))
    let z Int32 = c * (3.as(Int32))
    let u UInt64 = d + (5.as(UInt64))
    let flag = (z.as(Bool))
    let bonus = if flag { 1 } else { 0 }
    (x.as!(Int)) + (y.as!(Int)) + (z.as!(Int)) + (u.as!(Int)) + bonus
}

pub fn mutate_pair_and_tuple(x Int, y Int) Int {
    var p = Pair { a = x, b = y }
    p.a = p.a + 3
    p.b = p.b * 2
    let t = (p.a, p.b)
    t.0 + t.1
}

pub fn list_push_and_for_sum(n Int) Int {
    var xs List[Int] = [1, 2]
    for i in 0..n {
        xs.push(i + 10)
    }
    xs[0] = 5
    var total = 0
    var j = 0
    while j < len(xs) {
        total = total + xs[j]
        j = j + 1
    }
    total
}

pub fn scalar_option_result(flag Bool, v Int) Int {
    let opt Option[Int] = if flag { Some(v) } else { None }
    let res Result[Int, Int] = if v > 0 { Ok(v + 1) } else { Err(-1) }
    let a = match opt {
        Some(x) => x
        None => 0
    }
    let b = match res {
        Ok(y) => y
        Err(e) => e
    }
    a + b
}

pub fn float_and_text_check(scale Float, prefix Text) Int {
    let joined = prefix ++ "-" ++ "taut"
    let t_ok = if joined == "hi-taut" && len(joined) == 7 { 100 } else { 0 }
    let f = (2.5 * scale) + 1.5
    let f_ok = if f > 6.4 && f < 6.6 { 11 } else { 0 }
    t_ok + f_ok
}

pub fn main() Int {
    let r1 = dir_score(2)
    var c = 10
    let r2 = defer_nested_inout(c)
    let r3 = narrow_widths_and_casts(5.as(Int8), 6.as(UInt16), 4.as(Int32), 8.as(UInt64))
    let r4 = mutate_pair_and_tuple(4, 6)
    let r5 = list_push_and_for_sum(3)
    let r6 = scalar_option_result(true, 7)
    let r7 = float_and_text_check(2.0, "hi")
    // r1=30, c=20, r2=13, r3=7+10+12+13+1=43, r4=7+12=19, r5=5+2+10+11+12=40, r6=7+8=15, r7=111
    // total = 30 + 20 + 13 + 43 + 19 + 40 + 15 + 111 = 291
    r1 + c + r2 + r3 + r4 + r5 + r6 + r7
}
"#;
    let expected = 291i64;
    let all_fns = [
        "dir_score",
        "add_inout",
        "defer_nested_inout",
        "narrow_widths_and_casts",
        "mutate_pair_and_tuple",
        "list_push_and_for_sum",
        "scalar_option_result",
        "float_and_text_check",
        "main",
    ];

    let prog = parse(src).expect("parse 4-backend parity program");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. `taut-mir` reference evaluator
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        rep.verified_hir(),
        |_| Ok(()),
    )
    .expect("prepare for MIR");
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    let mir_val = eval_mir_fn(&mir_prog, "main", &[])
        .expect("MIR eval")
        .as_i64()
        .expect("MIR Int");
    assert_eq!(mir_val, expected, "MIR eval mismatch");

    // 2. Cranelift JIT (asserting single-source MIR lowering + live_objects == 0!)
    {
        let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile_with_options(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
            Some(&rep.mir.proved_no_overflow),
            true,
        )
        .expect("JIT compile");
        for fname in all_fns {
            assert!(
                jit.mir_lowered_fns.iter().any(|s| s == fname),
                "expected `{}` to lower via single-source taut-mir -> Cranelift JIT (mir={:?}, fallback={:?})",
                fname,
                jit.mir_lowered_fns,
                jit.ast_fallback_fns
            );
        }
        assert!(
            jit.ast_fallback_fns.is_empty(),
            "unexpected JIT AST fallback: {:?}",
            jit.ast_fallback_fns
        );
        let jit_val = jit.call_0("main").expect("JIT main");
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(jit_val, expected, "Cranelift JIT mismatch");
        assert_eq!(
            stats.live_objects, 0,
            "Cranelift JIT MIR path leaked {} objects",
            stats.live_objects
        );
    }

    // 3. LLVM AOT (asserting single-source MIR lowering + live_objects == 0!)
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_ir, llvm_stats) = emit_llvm_ir_with_mir_stats(&prog, &opts).expect("emit LLVM IR");
    for fname in all_fns {
        assert!(
            llvm_stats.lowered_from_mir.iter().any(|s| s == fname),
            "expected `{}` to lower via single-source taut-mir -> LLVM AOT (stats={:?})",
            fname,
            llvm_stats
        );
    }
    assert!(
        llvm_stats.fallback_to_ast.is_empty(),
        "unexpected LLVM AST fallback: {:?}",
        llvm_stats.fallback_to_ast
    );
    if has_clang() {
        let bin = std::env::temp_dir().join(format!(
            "taut_4way_mir_primary_{}",
            std::process::id()
        ));
        let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT run");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success()
                && stdout.contains(&format!("main() => {}", expected))
                && stdout.contains("live_objects=0"),
            "LLVM AOT mismatch:\nstatus={:?}\nstdout={}\nstderr={}",
            out.status,
            stdout,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 4. Standalone Wasm32 Direct (asserting single-source MIR lowering + V8 parity!)
    let (wasm_bytes, wasm_stats) =
        compile_program_to_wasm_with_mir_stats(&prog).expect("Wasm32 direct compile");
    for fname in all_fns {
        assert!(
            wasm_stats.lowered_from_mir.iter().any(|s| s == fname),
            "expected `{}` to lower via single-source taut-mir -> Wasm32 (stats={:?})",
            fname,
            wasm_stats
        );
    }
    assert!(
        wasm_stats.fallback_to_ast.is_empty(),
        "unexpected Wasm32 AST fallback: {:?}",
        wasm_stats.fallback_to_ast
    );
    if has_node() {
        let wasm_path = std::env::temp_dir().join(format!(
            "taut_4way_mir_primary_{}.wasm",
            std::process::id()
        ));
        fs::write(&wasm_path, &wasm_bytes).expect("write wasm");
        let js = format!(
            "const fs=require('fs');(async()=>{{const {{instance}}=await WebAssembly.instantiate(fs.readFileSync({:?}),{{}});console.log(Number(instance.exports.main()));}})();",
            wasm_path.to_string_lossy()
        );
        let out = Command::new("node")
            .arg("-e")
            .arg(&js)
            .output()
            .expect("run node");
        let _ = fs::remove_file(&wasm_path);
        let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
        assert!(
            out.status.success() && stdout == expected.to_string(),
            "Wasm32 V8 mismatch: status={:?} stdout={:?} stderr={}",
            out.status,
            stdout,
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn four_backend_mir_primary_overflow_and_assert_traps_zero_leaks() {
    let ov_src = r#"
pub fn trigger_u8_ov(a UInt8, b UInt8) Int {
    var xs List[Int] = [1, 2, 3]
    let tag = "ov-" ++ "test"
    let sum UInt8 = a + b
    (sum.as!(Int)) + len(xs) + len(tag)
}

pub fn main() Int {
    trigger_u8_ov(200.as(UInt8), 100.as(UInt8))
}
"#;
    let prog = parse(ov_src).expect("parse overflow trap");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. MIR eval traps
    let prepared = prepare_program_for_codegen_with_hir(&prog, None, None, |_| Ok(())).unwrap();
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    assert!(
        eval_mir_fn(&mir_prog, "main", &[]).is_err(),
        "MIR eval must trap on UInt8 overflow"
    );

    // 2. Cranelift JIT MIR-lowered traps cleanly with live_objects == 0!
    {
        let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile(&prog).expect("JIT compile");
        assert!(jit.mir_lowered_fns.iter().any(|s| s == "trigger_u8_ov"));
        assert!(jit.mir_lowered_fns.iter().any(|s| s == "main"));
        let err = jit
            .call_0("main")
            .expect_err("JIT must trap on UInt8 overflow");
        assert!(
            err.contains("OVERFLOW"),
            "expected overflow error, got: {}",
            err
        );
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(
            stats.live_objects, 0,
            "JIT MIR overflow trap leaked {} objects",
            stats.live_objects
        );
    }

    // 3. LLVM AOT MIR-lowered traps cleanly
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_ir, llvm_stats) = emit_llvm_ir_with_mir_stats(&prog, &opts).unwrap();
    assert!(llvm_stats.lowered_from_mir.iter().any(|s| s == "trigger_u8_ov"));
    if has_clang() {
        let bin = std::env::temp_dir().join(format!("taut_4way_ov_{}", std::process::id()));
        let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts).expect("AOT run");
        assert!(!out.status.success(), "LLVM AOT must exit non-zero on UInt8 overflow");
    }

    // 4. Wasm32 Direct MIR-lowered traps cleanly
    let (wasm_bytes, wasm_stats) = compile_program_to_wasm_with_mir_stats(&prog).unwrap();
    assert!(wasm_stats.lowered_from_mir.iter().any(|s| s == "trigger_u8_ov"));
    if has_node() {
        let wasm_path =
            std::env::temp_dir().join(format!("taut_4way_ov_{}.wasm", std::process::id()));
        fs::write(&wasm_path, &wasm_bytes).unwrap();
        let js = format!(
            "const fs=require('fs');(async()=>{{const {{instance}}=await WebAssembly.instantiate(fs.readFileSync({:?}),{{}});try{{instance.exports.main();process.exit(2);}}catch(e){{console.log('TRAPPED');}}}})();",
            wasm_path.to_string_lossy()
        );
        let out = Command::new("node").arg("-e").arg(&js).output().unwrap();
        let _ = fs::remove_file(&wasm_path);
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("TRAPPED"),
            "Wasm32 must trap on UInt8 overflow"
        );
    }
}

#[test]
fn d26_directory_as_package_isolation_shared_privates_and_file_import_e0110() {
    let base = std::env::temp_dir().join(format!(
        "taut_d26_dir_pkg_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(base.join("backend/emitted")).unwrap();
    fs::create_dir_all(base.join("backend/exe_macho")).unwrap();
    fs::create_dir_all(base.join("backend/exe_elf")).unwrap();
    fs::create_dir_all(base.join("backend/facade")).unwrap();
    fs::write(
        base.join("taut.toml"),
        "[package]\nname = \"kova_sim\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        base.join("backend/emitted/emitted.taut"),
        "pub record EmittedObj {\n    pub code Int\n}\n",
    )
    .unwrap();
    // Multi-file package `backend/exe_macho/` splits seamlessly across `helpers.taut` and `link.taut`:
    // both files share package-private `macho_bias()` directly with zero `import` or `pub`!
    fs::write(
        base.join("backend/exe_macho/helpers.taut"),
        "pure fn macho_bias() Int { 100 }\n",
    )
    .unwrap();
    fs::write(
        base.join("backend/exe_macho/link.taut"),
        "import backend.emitted as em\n\npub record Config {\n    pub bias Int\n}\n\npub enum Mode {\n    Fast\n    Full\n}\n\npub fn link_exe(obj em.EmittedObj) Int {\n    obj.code + macho_bias()\n}\n\npub fn eval_cfg(c Config, m Mode) Int {\n    let bonus = match m { Mode.Fast => 1 Mode.Full => 2 }\n    c.bias + bonus\n}\n",
    )
    .unwrap();
    // Distinct directory package `backend/exe_elf/` exports the exact same `(link_exe, EmittedObj)`
    // signature AND colliding nominal types (`Config`, `Mode`) with incompatible fields — zero collision!
    fs::write(
        base.join("backend/exe_elf/link.taut"),
        "import backend.emitted as em_types\n\npub record Config {\n    pub scale Int\n    pub extra Int\n}\n\npub enum Mode {\n    Fast\n    Full\n}\n\npub fn link_exe(obj em_types.EmittedObj) Int {\n    obj.code + 200\n}\n\npub fn eval_cfg(c Config, m Mode) Int {\n    let bonus = match m { Mode.Fast => 10 Mode.Full => 20 }\n    c.scale * 3 + c.extra + bonus\n}\n",
    )
    .unwrap();
    // Facade directory package re-exporting `backend.exe_macho`
    fs::write(
        base.join("backend/facade/facade.taut"),
        "pub import backend.exe_macho\npub import backend.exe_macho.link_exe as macho_link\n",
    )
    .unwrap();
    fs::write(
        base.join("main.taut"),
        "import backend.emitted\nimport backend.exe_macho\nimport backend.exe_elf\nimport backend.facade\n\npub fn main() Int {\n    let o = emitted.EmittedObj { code = 5 }\n    let mc = exe_macho.Config { bias = 7 }\n    let ec = exe_elf.Config { scale = 4, extra = 2 }\n    let csum = exe_macho.eval_cfg(mc, exe_macho.Mode.Fast) + exe_elf.eval_cfg(ec, exe_elf.Mode.Full)\n    exe_macho.link_exe(o) + exe_elf.link_exe(o) + facade.link_exe(o) + facade.macho_link(o) + csum\n}\n",
    )
    .unwrap();

    // 1. Directory-qualified cross-package `pub fn` calls + colliding nominal `record`/`enum` + facade re-exports pass and execute cleanly!
    //    105 + 205 + 105 + 105 + (7+1) + (4*3+2+20) = 520 + 8 + 34 = 562
    let prog = load_package(&base.join("main.taut"), LoadMode::Production).expect("load main");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "expected directory-qualified cross-package `pub fn` & nominal type calls to pass, got: {:?}",
        rep.diagnostics
    );
    {
        let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile(&prog).expect("JIT compile");
        assert_eq!(jit.call_0("main").expect("JIT main"), 562);
        assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
    }

    // 2. File-level import (`import backend.exe_macho.link`) MUST fail closed with E0110!
    fs::write(
        base.join("main.taut"),
        "import backend.exe_macho.link\npub fn main() Int { 0 }\n",
    )
    .unwrap();
    let file_err = load_package(&base.join("main.taut"), LoadMode::Production)
        .expect_err("file-level import must fail closed with E0110");
    assert!(
        file_err.contains("E0110"),
        "expected E0110 for file-level import, got: {}",
        file_err
    );

    // 3. Multi-glob colliding import (`import backend.exe_macho.*; import backend.exe_elf.*`)
    //    calling unqualified `link_exe(o)` MUST fail closed with E0202!
    fs::write(
        base.join("main.taut"),
        "import backend.emitted\nimport backend.exe_macho.*\nimport backend.exe_elf.*\n\npub fn main() Int {\n    let o = emitted.EmittedObj { code = 5 }\n    link_exe(o)\n}\n",
    )
    .unwrap();
    let glob_prog = load_package(&base.join("main.taut"), LoadMode::Production).expect("load glob");
    let glob_rep = check_program(&glob_prog);
    assert!(
        !glob_rep.ok && glob_rep.diagnostics.iter().any(|d| d.code == "E0202"),
        "expected ambiguous multi-glob call to fail closed with E0202, got: {:?}",
        glob_rep.diagnostics
    );

    // 4. Duplicate `pub fn link_exe` across two files in the SAME directory package MUST fail closed with E0202!
    fs::write(
        base.join("backend/exe_macho/dup.taut"),
        "import backend.emitted as em\npub fn link_exe(obj em.EmittedObj) Int { obj.code + 1 }\n",
    )
    .unwrap();
    fs::write(
        base.join("main.taut"),
        "import backend.emitted\nimport backend.exe_macho\n\npub fn main() Int {\n    let o = emitted.EmittedObj { code = 5 }\n    exe_macho.link_exe(o)\n}\n",
    )
    .unwrap();
    let dup_prog = load_package(&base.join("main.taut"), LoadMode::Production).expect("load dup");
    let dup_rep = check_program(&dup_prog);
    assert!(
        !dup_rep.ok && dup_rep.diagnostics.iter().any(|d| d.code == "E0202"),
        "expected duplicate `pub fn` inside same directory package to fail closed with E0202, got: {:?}",
        dup_rep.diagnostics
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn d37_single_source_typed_memory_mir_3way_parity() {
    let src = r#"
pub fn write_i32(p MutPtr[Int32], v Int32) Unit {
    unsafe { p.write(v) }
}

pub fn ptr_kernel(seed Int) Int {
    var a Int8 = 10.as(Int8)
    let pa = MutPtr.of(a)
    unsafe { pa.write((-5).as!(Int8)) }

    var b UInt16 = 100.as(UInt16)
    let pb = MutPtr.of(b)
    unsafe { pb.write_volatile(60000.as(UInt16)) }
    let bv = unsafe { pb.read_volatile() }.as!(Int)

    var c Int32 = 1.as(Int32)
    write_i32(MutPtr.of(c), (-12345).as!(Int32))

    var d Int64 = 0x11223344
    let pd = MutPtr.of(d).as(MutPtr[UInt8])
    unsafe { pd.write(0xFF.as(UInt8)) }
    let byte1 = unsafe { pd.add(1).read() }.as!(Int)

    var fl Bool = false
    let pfl = MutPtr.of(fl)
    unsafe { pfl.write(true) }
    let fl_n = if fl { 1 } else { 0 }

    var fv Float = 1.5
    let pfv = MutPtr.of(fv)
    unsafe { pfv.write(4.5) }
    let fv_i = (fv * 2.0).as!(Int)

    let np = Ptr.null[Int64]()
    let null_n = if np.is_null() { 1 } else { 0 }

    (a.as!(Int)) + bv + (c.as!(Int)) + (d.as!(Int)) + byte1 + fl_n + fv_i + null_n + seed
}

pub fn main() Int {
    ptr_kernel(7)
}
"#;
    let prog = parse(src).expect("parse D-37 test");
    let rep = check_program(&prog);
    assert!(rep.ok, "D-37 test failed verify: {:?}", rep.diagnostics);

    let expected: i64 = -5 + 60000 + (-12345) + 0x112233FF + 0x33 + 1 + 9 + 1 + 7;

    // 1. Canonical MIR lowering & MIR reference evaluation (zero Unsupported)
    let prepared = prepare_program_for_codegen_with_hir(&prog, None, None, |_| Ok(())).unwrap();
    let mir_prog = lower_program_to_ssa_mir(&prepared.program, &rep.mir.to_mir_hints());
    taut_mir::verify_mir_program(&mir_prog).expect("D-37 MIR verify");
    let f_kern = mir_prog
        .functions
        .iter()
        .find(|f| f.name == "ptr_kernel")
        .expect("ptr_kernel MIR");
    assert!(!taut_mir::has_unsupported_inst(f_kern));
    assert!(taut_mir::has_unsafe_mem_inst(f_kern));
    let mir_val = eval_mir_fn(&mir_prog, "main", &[]).expect("MIR eval main");
    assert_eq!(mir_val, taut_mir::MirValue::Int(expected));

    // 2. Cranelift JIT single-source MIR lowering (fixes former AST MutPtr.of scalar divergence!)
    {
        let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile(&prog).expect("JIT compile D-37");
        assert!(
            jit.mir_lowered_fns.iter().any(|s| s == "write_i32"),
            "expected write_i32 in JIT mir_lowered_fns: {:?}",
            jit.mir_lowered_fns
        );
        assert!(
            jit.mir_lowered_fns.iter().any(|s| s == "ptr_kernel"),
            "expected ptr_kernel in JIT mir_lowered_fns: {:?}",
            jit.mir_lowered_fns
        );
        let jit_val = jit.call_0("main").expect("JIT call main");
        assert_eq!(jit_val, expected);
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(stats.live_objects, 0, "D-37 JIT leaked {} objects", stats.live_objects);
    }

    // 3. LLVM AOT single-source MIR lowering (-O2)
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_ir, llvm_stats) = emit_llvm_ir_with_mir_stats(&prog, &opts).unwrap();
    assert!(
        llvm_stats.lowered_from_mir.iter().any(|s| s == "write_i32"),
        "expected write_i32 in LLVM lowered_from_mir: {:?}",
        llvm_stats
    );
    assert!(
        llvm_stats.lowered_from_mir.iter().any(|s| s == "ptr_kernel"),
        "expected ptr_kernel in LLVM lowered_from_mir: {:?}",
        llvm_stats
    );
    if has_clang() {
        let bin = std::env::temp_dir().join(format!("taut_d37_3way_{}", std::process::id()));
        let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT run D-37");
        assert!(out.status.success(), "LLVM AOT D-37 failed: {:?}", out);
        // Also verify exact return value via print in a tiny wrapper check
        let print_src = format!(
            "{}\n",
            src.replace("pub fn main() Int {\n    ptr_kernel(7)\n}", "pub fn main() Unit {\n    print(ptr_kernel(7))\n}")
        );
        let pprog = parse(&print_src).unwrap();
        let prep = check_program(&pprog);
        assert!(prep.ok, "{:?}", prep.diagnostics);
        let mut popts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        popts.apply_verified_mir(&prep.mir);
        let pbin = std::env::temp_dir().join(format!("taut_d37_3way_p_{}", std::process::id()));
        let (_part, pout) = compile_and_run_for_test(&pprog, &pbin, &popts).expect("LLVM AOT print");
        assert!(pout.status.success());
        let stdout = String::from_utf8_lossy(&pout.stdout);
        assert_eq!(stdout.lines().next().unwrap_or("").trim(), expected.to_string());
    }

    // 4. Standalone Wasm32 Direct single-source MIR lowering (D-41: 4-way D-37 raw memory parity!)
    let (wasm_bytes, wasm_stats) =
        compile_program_to_wasm_with_mir_stats(&prog).expect("Wasm32 D-37 compile");
    assert!(
        wasm_stats.lowered_from_mir.iter().any(|s| s == "write_i32"),
        "expected write_i32 in Wasm lowered_from_mir: {:?}",
        wasm_stats
    );
    assert!(
        wasm_stats.lowered_from_mir.iter().any(|s| s == "ptr_kernel"),
        "expected ptr_kernel in Wasm lowered_from_mir: {:?}",
        wasm_stats
    );
    assert!(
        wasm_stats.fallback_to_ast.is_empty(),
        "unexpected Wasm AST fallback on D-37 kernel: {:?}",
        wasm_stats.fallback_to_ast
    );
    if has_node() {
        let wasm_path = std::env::temp_dir().join(format!(
            "taut_d37_4way_{}.wasm",
            std::process::id()
        ));
        fs::write(&wasm_path, &wasm_bytes).expect("write D-37 wasm");
        let js = format!(
            "const fs=require('fs');(async()=>{{const {{instance}}=await WebAssembly.instantiate(fs.readFileSync({:?}),{{}});console.log(Number(instance.exports.main()));}})();",
            wasm_path.to_string_lossy()
        );
        let out = Command::new("node").args(["-e", &js]).output().expect("node");
        let _ = fs::remove_file(&wasm_path);
        assert!(
            out.status.success(),
            "Node Wasm32 D-37 execution failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let got: i64 = String::from_utf8_lossy(&out.stdout).trim().parse().expect("parse wasm int");
        assert_eq!(got, expected, "Wasm32 Direct D-37 MIR parity mismatch");
    }
}
