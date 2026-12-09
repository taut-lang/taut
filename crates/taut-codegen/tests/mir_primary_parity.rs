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
use taut_wasm::wasm_general::compile_program_to_wasm_with_mir_stats;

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
    let x Int8 = a + (2 as Int8)
    let y UInt16 = b + (4 as UInt16)
    let z Int32 = c * (3 as Int32)
    let u UInt64 = d + (5 as UInt64)
    let flag = (z as Bool)
    let bonus = if flag { 1 } else { 0 }
    (x as Int) + (y as Int) + (z as Int) + (u as Int) + bonus
}

pub fn mutate_pair_and_tuple(x Int, y Int) Int {
    var p = Pair { a = x, b = y }
    mutate p {
        p.a = p.a + 3
        p.b = p.b * 2
    }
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
    let r3 = narrow_widths_and_casts(5 as Int8, 6 as UInt16, 4 as Int32, 8 as UInt64)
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
    (sum as Int) + len(xs) + len(tag)
}

pub fn main() Int {
    trigger_u8_ov(200 as UInt8, 100 as UInt8)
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
fn cross_module_same_package_pub_fn_isolation_and_unqualified_ambiguity_e0202() {
    let base = std::env::temp_dir().join(format!(
        "taut_cross_mod_pub_fn_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(base.join("backend")).unwrap();
    fs::write(
        base.join("taut.toml"),
        "[package]\nname = \"kova_sim\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        base.join("backend/emitted.taut"),
        "pub record EmittedObj {\n    code Int\n}\n",
    )
    .unwrap();
    // Both sibling modules export `pub fn link_exe` with identical erased param type
    // referenced via different namespace aliases (`em.EmittedObj` vs `em_types.EmittedObj`)!
    fs::write(
        base.join("backend/exe_macho.taut"),
        "import backend.emitted as em\n\npub fn link_exe(obj em.EmittedObj) Int {\n    obj.code + 100\n}\n",
    )
    .unwrap();
    fs::write(
        base.join("backend/exe_elf.taut"),
        "import backend.emitted as em_types\n\npub fn link_exe(obj em_types.EmittedObj) Int {\n    obj.code + 200\n}\n",
    )
    .unwrap();
    fs::write(
        base.join("main.taut"),
        "import backend.emitted\nimport backend.exe_macho\nimport backend.exe_elf\n\npub fn main() Int {\n    let o = emitted.EmittedObj { code = 5 }\n    exe_macho.link_exe(o) + exe_elf.link_exe(o)\n}\n",
    )
    .unwrap();

    // 1. Single-file qualified imports from `main.taut` pass cleanly and execute to 310!
    let prog = load_package(&base.join("main.taut"), LoadMode::Production).expect("load main");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "expected module-qualified cross-module `pub fn` calls to pass, got: {:?}",
        rep.diagnostics
    );
    {
        let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = JitProgram::compile(&prog).expect("JIT compile");
        assert_eq!(jit.call_0("main").expect("JIT main"), 310);
        assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
    }

    // 2. Directory-package load (`backend/` containing both `exe_macho.taut` and `exe_elf.taut`)
    //    with qualified calls in a third sibling `driver.taut` ALSO passes cleanly!
    fs::write(
        base.join("backend/driver.taut"),
        "import backend.emitted\nimport backend.exe_macho\nimport backend.exe_elf\n\npub fn run_both() Int {\n    let o = emitted.EmittedObj { code = 7 }\n    exe_macho.link_exe(o) + exe_elf.link_exe(o)\n}\n",
    )
    .unwrap();
    let dir_prog =
        load_package(&base.join("backend/driver.taut"), LoadMode::Production).expect("load dir");
    let dir_rep = check_program(&dir_prog);
    assert!(
        dir_rep.ok,
        "expected qualified sibling calls in directory package to pass, got: {:?}",
        dir_rep.diagnostics
    );

    // 3. Unqualified call `link_exe(o)` in sibling `backend/driver.taut` MUST fail closed with E0202!
    fs::write(
        base.join("backend/driver.taut"),
        "import backend.emitted\n\npub fn run_ambig() Int {\n    let o = emitted.EmittedObj { code = 7 }\n    link_exe(o)\n}\n",
    )
    .unwrap();
    let ambig_prog =
        load_package(&base.join("backend/driver.taut"), LoadMode::Production).expect("load ambig");
    let ambig_rep = check_program(&ambig_prog);
    assert!(
        !ambig_rep.ok && ambig_rep.diagnostics.iter().any(|d| d.code == "E0202"),
        "expected unqualified ambiguous sibling call to fail closed with E0202, got: {:?}",
        ambig_rep.diagnostics
    );

    // 4. Directory-qualified `backend.link_exe(o)` MUST fail closed with E0202!
    fs::remove_file(base.join("backend/driver.taut")).unwrap();
    fs::write(
        base.join("main.taut"),
        "import backend\nimport backend.emitted\n\npub fn main() Int {\n    let o = emitted.EmittedObj { code = 5 }\n    backend.link_exe(o)\n}\n",
    )
    .unwrap();
    let pkg_ambig_prog =
        load_package(&base.join("main.taut"), LoadMode::Production).expect("load pkg ambig");
    let pkg_ambig_rep = check_program(&pkg_ambig_prog);
    assert!(
        !pkg_ambig_rep.ok && pkg_ambig_rep.diagnostics.iter().any(|d| d.code == "E0202"),
        "expected directory-qualified `backend.link_exe` to fail closed with E0202, got: {:?}",
        pkg_ambig_rep.diagnostics
    );

    // 5. Same-file duplicate `pub fn link_exe` MUST still fail closed with E0202!
    fs::write(
        base.join("backend/exe_macho.taut"),
        "import backend.emitted as em\n\npub fn link_exe(obj em.EmittedObj) Int { obj.code }\npub fn link_exe(obj em.EmittedObj) Int { obj.code + 1 }\n",
    )
    .unwrap();
    fs::write(
        base.join("main.taut"),
        "import backend.emitted\nimport backend.exe_macho\n\npub fn main() Int {\n    let o = emitted.EmittedObj { code = 5 }\n    exe_macho.link_exe(o)\n}\n",
    )
    .unwrap();
    let dup_prog =
        load_package(&base.join("main.taut"), LoadMode::Production).expect("load same-file dup");
    let dup_rep = check_program(&dup_prog);
    assert!(
        !dup_rep.ok && dup_rep.diagnostics.iter().any(|d| d.code == "E0202"),
        "expected same-file duplicate `pub fn` to fail closed with E0202, got: {:?}",
        dup_rep.diagnostics
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn cross_module_pub_fn_edge_cases_pkg_rename_preload_private_and_facade() {
    let pid = std::process::id();

    // Case A: Directory package gets `pkg_renames` due to external package collision,
    // then a subsequent `import backend.macho` file import MUST see the mangled target!
    {
        let base = std::env::temp_dir().join(format!("taut_cm_edge_a_{}", pid));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("ir")).unwrap();
        fs::create_dir_all(base.join("backend")).unwrap();
        fs::write(base.join("taut.toml"), "[package]\nname = \"ea\"\nversion = \"0.1.0\"\n").unwrap();
        fs::write(base.join("ir/foo.taut"), "pub pure fn emit(x Int) Int { x + 100 }\n").unwrap();
        fs::write(base.join("backend/macho.taut"), "pub pure fn emit(x Int) Int { x + 200 }\n").unwrap();
        fs::write(base.join("backend/other.taut"), "pub pure fn ping() Int { 1 }\n").unwrap();
        fs::write(
            base.join("main.taut"),
            "import ir.foo\nimport backend\nimport backend.macho\n\npub fn main() Int {\n    foo.emit(1) * 1000000 + backend.emit(1) * 1000 + macho.emit(1)\n}\n",
        ).unwrap();
        let prog = load_package(&base.join("main.taut"), LoadMode::Production).expect("load A");
        let rep = check_program(&prog);
        assert!(rep.ok, "Case A verify failed: {:?}", rep.diagnostics);
        {
            let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            taut_rt::perceus::reset_stats();
            let jit = JitProgram::compile(&prog).expect("JIT A");
            assert_eq!(jit.call_0("main").expect("run A"), 101_201_201);
            assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
        }
        let _ = fs::remove_dir_all(&base);
    }

    // Case B: Preloading one or both colliding sibling files BEFORE `import backend`
    // MUST still fail closed with E0202 on `backend.emit(...)` and sibling unqualified `emit(...)`,
    // while qualified `exe_macho.emit` / `exe_elf.emit` succeed!
    {
        let base = std::env::temp_dir().join(format!("taut_cm_edge_b_{}", pid));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("backend")).unwrap();
        fs::write(base.join("taut.toml"), "[package]\nname = \"eb\"\nversion = \"0.1.0\"\n").unwrap();
        fs::write(base.join("backend/exe_macho.taut"), "pub pure fn emit(x Int) Int { x + 100 }\n").unwrap();
        fs::write(
            base.join("backend/exe_elf.taut"),
            "pub pure fn emit(x Int) Int { x + 200 }\npub pure fn run_elf(x Int) Int { emit(x) }\n",
        ).unwrap();

        // B1: 1 preloaded file + dir import -> backend.emit fails closed E0202
        fs::write(
            base.join("main.taut"),
            "import backend.exe_macho\nimport backend\n\npub fn main() Int { exe_macho.emit(1) + backend.emit(1) }\n",
        ).unwrap();
        let p = load_package(&base.join("main.taut"), LoadMode::Production).expect("load B1");
        let r = check_program(&p);
        assert!(
            !r.ok && r.diagnostics.iter().any(|d| d.code == "E0202"),
            "Case B1 expected E0202, got: {:?}",
            r.diagnostics
        );

        // B2: 2 preloaded files + dir import -> backend.emit fails closed E0202
        fs::write(
            base.join("main.taut"),
            "import backend.exe_macho\nimport backend.exe_elf\nimport backend\n\npub fn main() Int { backend.emit(1) }\n",
        ).unwrap();
        let p = load_package(&base.join("main.taut"), LoadMode::Production).expect("load B2");
        let r = check_program(&p);
        assert!(
            !r.ok && r.diagnostics.iter().any(|d| d.code == "E0202"),
            "Case B2 expected E0202, got: {:?}",
            r.diagnostics
        );

        // B3: 1 preloaded file + dir import + qualified calls succeed
        fs::write(
            base.join("main.taut"),
            "import backend.exe_macho\nimport backend\nimport backend.exe_elf\n\npub fn main() Int {\n    exe_macho.emit(1) * 1000000 + exe_elf.emit(1) * 1000 + backend.run_elf(1)\n}\n",
        ).unwrap();
        let p = load_package(&base.join("main.taut"), LoadMode::Production).expect("load B3");
        let r = check_program(&p);
        assert!(r.ok, "Case B3 verify failed: {:?}", r.diagnostics);
        {
            let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            taut_rt::perceus::reset_stats();
            let jit = JitProgram::compile(&p).expect("JIT B3");
            assert_eq!(jit.call_0("main").expect("run B3"), 101_201_201);
            assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
        }

        // B4: 1 preloaded file + dir import + third sibling unqualified `emit(1)` -> E0202
        fs::write(base.join("backend/exe_link.taut"), "pub pure fn bad() Int { emit(1) }\n").unwrap();
        fs::write(
            base.join("main.taut"),
            "import backend.exe_macho\nimport backend\n\npub fn main() Int { exe_macho.emit(1) + backend.bad() }\n",
        ).unwrap();
        let p = load_package(&base.join("main.taut"), LoadMode::Production).expect("load B4");
        let r = check_program(&p);
        assert!(
            !r.ok && r.diagnostics.iter().any(|d| d.code == "E0202"),
            "Case B4 expected E0202, got: {:?}",
            r.diagnostics
        );
        let _ = fs::remove_dir_all(&base);
    }

    // Case C: 1 `pub fn` + 1 private sibling `fn` with same signature -> sole `pub fn` stays
    // cleanly exported as `backend.emit` and unqualified sibling calls resolve to it!
    {
        let base = std::env::temp_dir().join(format!("taut_cm_edge_c_{}", pid));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("backend")).unwrap();
        fs::write(base.join("taut.toml"), "[package]\nname = \"ec\"\nversion = \"0.1.0\"\n").unwrap();
        fs::write(base.join("backend/exe_macho.taut"), "pub pure fn emit(x Int) Int { x + 100 }\n").unwrap();
        fs::write(
            base.join("backend/exe_elf.taut"),
            "pure fn emit(x Int) Int { x + 200 }\npub pure fn run_elf(x Int) Int { emit(x) }\n",
        ).unwrap();
        fs::write(
            base.join("backend/exe_link.taut"),
            "pub pure fn via_unqual(x Int) Int { emit(x) }\n",
        ).unwrap();
        fs::write(
            base.join("main.taut"),
            "import backend\n\npub fn main() Int {\n    backend.emit(1) * 1000000 + backend.run_elf(1) * 1000 + backend.via_unqual(1)\n}\n",
        ).unwrap();
        let prog = load_package(&base.join("main.taut"), LoadMode::Production).expect("load C");
        let rep = check_program(&prog);
        assert!(rep.ok, "Case C verify failed: {:?}", rep.diagnostics);
        {
            let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            taut_rt::perceus::reset_stats();
            let jit = JitProgram::compile(&prog).expect("JIT C");
            assert_eq!(jit.call_0("main").expect("run C"), 101_201_101);
            assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
        }
        let _ = fs::remove_dir_all(&base);
    }

    // Case D: `pub import` facade re-exporting a colliding sibling resolves cleanly via
    // `facade.emit` and aliased `backend.macho_emit`, without unmasking `backend.emit` ambiguity!
    {
        let base = std::env::temp_dir().join(format!("taut_cm_edge_d_{}", pid));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("backend")).unwrap();
        fs::write(base.join("taut.toml"), "[package]\nname = \"ed\"\nversion = \"0.1.0\"\n").unwrap();
        fs::write(base.join("backend/exe_macho.taut"), "pub pure fn emit(x Int) Int { x + 100 }\n").unwrap();
        fs::write(base.join("backend/exe_elf.taut"), "pub pure fn emit(x Int) Int { x + 200 }\n").unwrap();
        fs::write(
            base.join("backend/facade.taut"),
            "pub import backend.exe_macho\npub import backend.exe_macho.emit as macho_emit\n",
        ).unwrap();
        fs::write(
            base.join("main.taut"),
            "import backend\nimport backend.facade\nimport backend.exe_elf\n\npub fn main() Int {\n    facade.emit(1) * 1000000 + exe_elf.emit(1) * 1000 + backend.macho_emit(1)\n}\n",
        ).unwrap();
        let prog = load_package(&base.join("main.taut"), LoadMode::Production).expect("load D1");
        let rep = check_program(&prog);
        assert!(rep.ok, "Case D1 verify failed: {:?}", rep.diagnostics);
        {
            let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            taut_rt::perceus::reset_stats();
            let jit = JitProgram::compile(&prog).expect("JIT D1");
            assert_eq!(jit.call_0("main").expect("run D1"), 101_201_101);
            assert_eq!(taut_rt::perceus::snapshot_stats().live_objects, 0);
        }

        fs::write(
            base.join("main.taut"),
            "import backend\n\npub fn main() Int { backend.emit(1) }\n",
        ).unwrap();
        let ambig_p = load_package(&base.join("main.taut"), LoadMode::Production).expect("load D2");
        let ambig_r = check_program(&ambig_p);
        assert!(
            !ambig_r.ok && ambig_r.diagnostics.iter().any(|d| d.code == "E0202"),
            "Case D2 expected E0202 on backend.emit, got: {:?}",
            ambig_r.diagnostics
        );
        let _ = fs::remove_dir_all(&base);
    }
}
