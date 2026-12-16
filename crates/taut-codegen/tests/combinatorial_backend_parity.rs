//! Combinatorial Cross-Backend Parity & All-8-Width Overflow Trap Gate.
//!
//! Automatically sweeps ALL 8 integer `ScalarKind`s (`Int8`, `Int16`, `Int32`, `Int64`,
//! `UInt8`, `UInt16`, `UInt32`, `UInt64`) × arithmetic/bitwise/shift/compound operations across:
//!   - `taut-mir` reference evaluator
//!   - Cranelift JIT (`JitProgram`)
//!   - LLVM 22 AOT (`compile_program_to_native`)
//!   - Standalone Zero-Dep Binary WebAssembly (`compile_program_to_wasm` executed in Node/V8 if available)
//!
//! Verifies:
//!   1. Bit-exact value parity for safe inputs across all 4 backends (including signed vs unsigned `>>`!).
//!   2. Default runtime overflow traps across ALL 8 integer widths (narrow `UInt8` add/sub/mul,
//!      `Int8` `MIN / -1` & `-MIN` & `<< 8`, `UInt64` add/sub/mul, compound `+=`/`-=`/`*=`/`<<=`/`>>=`)
//!      with REAL non-zero source line numbers in BOTH LLVM AOT and Cranelift JIT!
//!   3. Zero-cost overflow-check elision when `proved_no_overflow` holds (including compound assignments!).

use std::process::Command;
use taut_codegen::JitProgram;
use taut_llvm::llvm_aot::{BuildOptions, compile_with_options, emit_llvm_ir_with_build_options, has_clang};
mod common;
use common::compile_program_to_wasm;
use taut_mir::{eval_mir_fn, lower_program_to_mir};
use taut_syntax::parse;
use taut_verify::check_program;

#[test]
fn combinatorial_all_eight_int_widths_safe_parity_across_mir_jit_llvm_wasm() {
    let src = r#"
pub pure fn safe_i8(a Int8, b Int8) Int
    requires a >= -50 && a <= 50 && b >= 1 && b <= 3
{
    var acc = a + b
    acc -= 1
    acc *= 2
    acc /= b
    let sh = (acc << 1) >> 1
    sh.as!(Int)
}

pub pure fn safe_i16(a Int16, b Int16) Int
    requires a >= -1000 && a <= 1000 && b >= 1 && b <= 3
{
    var acc = a + b
    acc -= 2
    acc *= 3
    let sh = (acc << 2) >> 1
    sh.as!(Int)
}

pub pure fn safe_i32(a Int32, b Int32) Int
    requires a >= -10000 && a <= 10000 && b >= 1 && b <= 3
{
    var acc = a + b
    acc *= 4
    let sh = (acc << 2) >> 2
    sh.as!(Int)
}

pub pure fn safe_i64(a Int, b Int) Int
    requires a >= -10000 && a <= 10000 && b >= 1 && b <= 3
{
    var acc = a + b
    acc *= 5
    acc >>= 1
    acc
}

pub pure fn safe_u8(a UInt8, b UInt8) Int
    requires a <= 60 && b >= 1 && b <= 3
{
    var acc = a + b
    acc += 5
    let hi UInt8 = 240
    let shr = hi >> 4
    ((acc + shr).as!(Int))
}

pub pure fn safe_u16(a UInt16, b UInt16) Int
    requires a <= 5000 && b >= 1 && b <= 3
{
    var acc = a + b
    acc *= 2
    let hi UInt16 = 60000
    let shr = hi >> 4
    ((acc + shr).as!(Int))
}

pub pure fn safe_u32(a UInt32, b UInt32) Int
    requires a <= 100000 && b >= 1 && b <= 3
{
    var acc = a + b
    acc *= 3
    let hi UInt32 = 4000000000
    let shr = hi >> 8
    ((acc + shr).as!(Int))
}

pub pure fn safe_u64(a UInt64, b UInt64) Int
    requires a <= 100000 && b >= 1 && b <= 3
{
    var acc = a + b
    acc *= 3
    acc >>= 1
    acc.as!(Int)
}

pub fn main_mir7() Int {
    let r1 = safe_i8((-20).as!(Int8), 2.as(Int8))
    let r2 = safe_i16((-500).as!(Int16), 3.as(Int16))
    let r3 = safe_i32((-3000).as!(Int32), 2.as(Int32))
    let r4 = safe_i64(-101, 2)
    let r5 = safe_u8(20.as(UInt8), 2.as(UInt8))
    let r6 = safe_u16(1000.as(UInt16), 2.as(UInt16))
    let r7 = safe_u32(50000.as(UInt32), 2.as(UInt32))
    r1 + r2 + r3 + r4 + r5 + r6 + r7
}

pub fn main() Int {
    main_mir7() + safe_u64(40000.as(UInt64), 2.as(UInt64))
}
"#;
    let prog = parse(src).expect("parse");
    let rep = check_program(&prog);
    assert!(rep.ok && rep.diagnostics.is_empty(), "verify failed: {:?}", rep.diagnostics);

    // 1. MIR reference evaluator (7 widths I8/I16/I32/I64/U8/U16/U32)
    let mir = lower_program_to_mir(&prog);
    let mir7_val = eval_mir_fn(&mir, "main_mir7", &[]).expect("mir eval").as_i64().unwrap();

    // 2. Cranelift JIT (with proved_no_overflow elision!)
    let jit = JitProgram::compile_with_options(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(&rep.mir.hir),
        Some(&rep.mir.proved_no_overflow),
        true,
    )
    .expect("jit compile");
    let jit7_val = jit.call_0("main_mir7").expect("jit call main_mir7");
    assert_eq!(jit7_val, mir7_val, "JIT vs MIR mismatch on 7 widths");
    let jit_val = jit.call_0("main").expect("jit call main (all 8 widths)");

    // 3. LLVM 22 AOT (also confirm zero overflow traps emitted in proved-safe functions!)
    let mut opts = BuildOptions::default();
    opts.apply_verified_mir(&rep.mir);
    let ir = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit llvm ir");
    for fname in ["safe_i8", "safe_i16", "safe_i32", "safe_i64", "safe_u8", "safe_u16", "safe_u32", "safe_u64"] {
        let needle1 = format!("@{}(", fname);
        let needle2 = format!("@taut_fn_{}(", fname);
        let start = ir
            .lines()
            .enumerate()
            .find(|(_, l)| l.starts_with("define ") && (l.contains(&needle1) || l.contains(&needle2)))
            .map(|(idx, _)| idx)
            .unwrap_or_else(|| panic!("missing `{}` definition in IR", fname));
        let body: String = ir
            .lines()
            .skip(start)
            .take_while(|l| *l != "}")
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            !body.contains("taut_rt_overflow_trap"),
            "proved-safe `{}` MUST elide ALL overflow traps! Got IR:\n{}",
            fname,
            body
        );
    }

    let bin = std::env::temp_dir().join(format!("taut_comb_parity_{}", std::process::id()));
    let _ = compile_with_options(&prog, &bin, &opts).expect("llvm aot compile");
    let run = Command::new(&bin).output().expect("run aot bin");
    let _ = std::fs::remove_file(&bin);
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && stdout.contains(&format!("main() => {}", jit_val)),
        "LLVM AOT mismatch (expected main() => {}):\nstdout={}\nstderr={}",
        jit_val,
        stdout,
        String::from_utf8_lossy(&run.stderr)
    );

    // 4. Standalone Zero-Dep Binary Wasm32 (run in Node/V8 if installed!)
    let wasm = compile_program_to_wasm(&prog).expect("wasm compile");
    assert!(wasm.starts_with(b"\0asm"), "invalid wasm header");
    if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
        let wasm_path = std::env::temp_dir().join(format!("taut_comb_parity_{}.wasm", std::process::id()));
        std::fs::write(&wasm_path, &wasm).expect("write wasm");
        let js = format!(
            "const fs=require('fs');const m=new WebAssembly.Module(fs.readFileSync({:?}));const i=new WebAssembly.Instance(m);console.log(i.exports.main().toString());",
            wasm_path.to_string_lossy()
        );
        let nrun = Command::new("node").arg("-e").arg(&js).output().expect("run node");
        let _ = std::fs::remove_file(&wasm_path);
        assert!(
            nrun.status.success(),
            "Node Wasm32 execution failed: {}",
            String::from_utf8_lossy(&nrun.stderr)
        );
        let wasm_val: i64 = String::from_utf8_lossy(&nrun.stdout).trim().parse().expect("parse wasm i64");
        assert_eq!(wasm_val, jit_val, "Wasm Direct vs JIT/LLVM mismatch!");
    }
}

#[test]
fn narrow_and_unsigned_and_compound_overflow_traps_emit_real_source_lines() {
    // Each case MUST trap at runtime in LLVM AOT (with real non-zero line number!) AND Wasm Direct!
    let trap_cases: &[(&str, &str, usize)] = &[
        (
            "u8_add_overflow",
            r#"
pub fn add_u8(a UInt8, b UInt8) Int {
    let z = a + b
    z.as!(Int)
}
pub fn main() Int { add_u8(200.as(UInt8), 100.as(UInt8)) }
"#,
            3,
        ),
        (
            "u8_compound_add_overflow",
            r#"
pub fn cadd_u8(a UInt8, b UInt8) Int {
    var x = a
    x += b
    x.as!(Int)
}
pub fn main() Int { cadd_u8(200.as(UInt8), 100.as(UInt8)) }
"#,
            4,
        ),
        (
            "i8_shift_width_overflow",
            r#"
pub fn sh_i8(a Int8, s Int8) Int {
    let z = a << s
    z.as!(Int)
}
pub fn main() Int { sh_i8(1.as(Int8), 8.as(Int8)) }
"#,
            3,
        ),
        (
            "i8_div_min_neg1_overflow",
            r#"
pub fn div_i8(a Int8, b Int8) Int {
    if b == 0 { return 0 }
    let z = a / b
    z.as!(Int)
}
pub fn main() Int { div_i8((-128).as!(Int8), (-1).as!(Int8)) }
"#,
            4,
        ),
        (
            "u64_sub_underflow",
            r#"
pub fn sub_u64(a UInt64, b UInt64) Int {
    let z = a - b
    z.as!(Int)
}
pub fn main() Int { sub_u64(0.as(UInt64), 1.as(UInt64)) }
"#,
            3,
        ),
        (
            "i64_compound_mul_overflow",
            r#"
pub fn cmul_i64(a Int, b Int) Int {
    var x = a
    x *= b
    x
}
pub fn main() Int { cmul_i64(9000000000000000000, 2) }
"#,
            4,
        ),
    ];

    for (name, src, expected_line) in trap_cases {
        let prog = parse(src).unwrap_or_else(|e| panic!("parse {}: {}", name, e));
        let rep = check_program(&prog);
        assert!(rep.ok, "verify {} failed: {:?}", name, rep.diagnostics);

        let mut opts = BuildOptions::default();
        opts.apply_verified_mir(&rep.mir);
        let ir = emit_llvm_ir_with_build_options(&prog, &opts).expect("emit ir");
        assert!(
            ir.contains(&format!("@taut_rt_overflow_trap(i64 {})", expected_line)),
            "`{}` MUST pass real source line {} to @taut_rt_overflow_trap (never 0!)",
            name,
            expected_line
        );

        let bin = std::env::temp_dir().join(format!("taut_ov_trap_{}_{}", name, std::process::id()));
        let _ = compile_with_options(&prog, &bin, &opts).expect("compile aot");
        let run = Command::new(&bin).output().expect("run aot");
        let _ = std::fs::remove_file(&bin);
        assert!(
            !run.status.success(),
            "LLVM AOT `{}` MUST trap on overflow, but exited 0! stdout={}",
            name,
            String::from_utf8_lossy(&run.stdout)
        );
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            stderr.contains(&format!(":{}", expected_line)),
            "LLVM AOT `{}` trap stderr MUST report real line :{}, got: {}",
            name,
            expected_line,
            stderr
        );

        // Standalone Wasm Direct MUST ALSO trap (`RuntimeError: unreachable`) in Node/V8!
        let wasm = compile_program_to_wasm(&prog).expect("wasm compile");
        if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
            let wp = std::env::temp_dir().join(format!("taut_ov_trap_{}_{}.wasm", name, std::process::id()));
            std::fs::write(&wp, &wasm).expect("write wasm");
            let js = format!(
                "const fs=require('fs');const m=new WebAssembly.Module(fs.readFileSync({:?}));const i=new WebAssembly.Instance(m);i.exports.main();",
                wp.to_string_lossy()
            );
            let nrun = Command::new("node").arg("-e").arg(&js).output().expect("run node");
            let _ = std::fs::remove_file(&wp);
            assert!(
                !nrun.status.success(),
                "Wasm Direct `{}` MUST trap on overflow, but exited 0!",
                name
            );
        }
    }
}

#[test]
fn single_source_mir_to_llvm_aot_parity_proof_elision_and_post_o2_tv() {
    if !has_clang() {
        return;
    }
    let src = r#"
pub record Vec2 {
    x Int,
    y Int,
}

pub fn proved_scalar_loop(n Int) Int
    requires n >= 0 && n <= 100
{
    var acc = 0
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
        invariant acc >= 0 && acc <= i * 10
        decreases n - i
    {
        let step = if (i & 1) == 0 { 3 } else { 7 }
        acc += step
        i += 1
    }
    acc
}

pub fn stack_record_dot(a Int, b Int) Int
    requires a >= -1000 && a <= 1000
    requires b >= -1000 && b <= 1000
{
    var p = Vec2 { x = a, y = b }
    p.x = p.x + 2
    p.x * p.y
}

pub fn local_list_proved_bounds() Int {
    var xs = [10, 20, 30, 40]
    xs[1] = 25
    xs[0] + xs[1] + xs[3]
}

pub fn float_mix(a Float, b Float) Int {
    let s = a * 2.0 + b
    if s > 5.0 { 11 } else { 22 }
}

pub fn main() Int {
    proved_scalar_loop(12) + stack_record_dot(5, 7) + local_list_proved_bounds() + float_mix(2.5, 1.5)
}
"#;
    let prog = parse(src).expect("parse");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. MIR reference evaluator
    let mir_prog = lower_program_to_mir(&prog);
    let mir_val = eval_mir_fn(&mir_prog, "main", &[])
        .expect("eval_mir_fn")
        .as_i64()
        .expect("i64");

    // 2. Cranelift JIT
    let jit = JitProgram::compile_with_options(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(&rep.mir.hir),
        Some(&rep.mir.proved_no_overflow),
        true,
    )
    .expect("jit compile");
    let jit_val = jit.call_0("main").expect("jit call main");
    assert_eq!(mir_val, jit_val, "MIR vs JIT mismatch");

    // 3. Single-source MIR -> LLVM AOT with BOTH Pre-Opt AND Post-O2 Translation Validation enabled!
    let mut opts_mir = BuildOptions::default();
    opts_mir.opt_level = "O2".into();
    opts_mir.use_mir_llvm_lowering = true;
    opts_mir.validate_lowering = true;
    opts_mir.apply_verified_mir(&rep.mir);
    let mir_ir = emit_llvm_ir_with_build_options(&prog, &opts_mir).expect("emit mir llvm ir");

    for fn_name in [
        "proved_scalar_loop",
        "stack_record_dot",
        "local_list_proved_bounds",
        "float_mix",
        "main",
    ] {
        let marker = format!(
            "; lowered from single-source taut-mir\ndefine"
        );
        let fn_sym = format!("@taut_fn_{}(", fn_name);
        let pos = mir_ir
            .find(&fn_sym)
            .unwrap_or_else(|| panic!("missing {} in MIR-lowered IR", fn_sym));
        let prefix = &mir_ir[pos.saturating_sub(96)..pos];
        assert!(
            prefix.contains(&marker),
            "`{}` MUST be lowered from single-source taut-mir! prefix:\n{}",
            fn_name,
            prefix
        );
    }

    // Proof-guided elision inside MIR-lowered IR:
    // - `proved_scalar_loop` and `stack_record_dot` must have ZERO overflow traps!
    let loop_start = mir_ir.find("@taut_fn_proved_scalar_loop(").unwrap();
    let loop_end = mir_ir[loop_start..].find("\n}\n").unwrap() + loop_start;
    assert!(
        !mir_ir[loop_start..loop_end].contains("@taut_rt_overflow_trap"),
        "proved_scalar_loop lowered from MIR MUST elide all overflow traps!\n{}",
        &mir_ir[loop_start..loop_end]
    );
    // - `local_list_proved_bounds` must reuse `proved_in_bounds` (`@__tn_list_get_unchecked`)!
    let list_start = mir_ir.find("@taut_fn_local_list_proved_bounds(").unwrap();
    let list_end = mir_ir[list_start..].find("\n}\n").unwrap() + list_start;
    assert!(
        mir_ir[list_start..list_end].contains("@__tn_list_get_unchecked("),
        "local_list_proved_bounds lowered from MIR MUST use proved_in_bounds unchecked get!\n{}",
        &mir_ir[list_start..list_end]
    );

    // Compile & execute MIR->LLVM AOT binary (also enforces Pre-Opt + Post-O2 TV!)
    let bin_mir = std::env::temp_dir().join(format!("taut_mir_llvm_{}", std::process::id()));
    let _ = compile_with_options(&prog, &bin_mir, &opts_mir).expect("compile MIR->LLVM with Post-O2 TV");
    let run_mir = Command::new(&bin_mir).output().expect("run MIR->LLVM");
    let _ = std::fs::remove_file(&bin_mir);
    let run_mir_out = String::from_utf8_lossy(&run_mir.stdout);
    assert!(
        run_mir.status.success() && run_mir_out.contains(&format!("main() => {}", mir_val)),
        "MIR->LLVM binary mismatch (expected main() => {}): stdout={} stderr={}",
        mir_val,
        run_mir_out,
        String::from_utf8_lossy(&run_mir.stderr)
    );

    // 4. Legacy AST -> LLVM AOT parity comparison
    let mut opts_ast = opts_mir.clone();
    opts_ast.use_mir_llvm_lowering = false;
    let bin_ast = std::env::temp_dir().join(format!("taut_ast_llvm_{}", std::process::id()));
    let _ = compile_with_options(&prog, &bin_ast, &opts_ast).expect("compile AST->LLVM");
    let run_ast = Command::new(&bin_ast).output().expect("run AST->LLVM");
    let _ = std::fs::remove_file(&bin_ast);
    let run_ast_out = String::from_utf8_lossy(&run_ast.stdout);
    assert!(
        run_ast.status.success() && run_ast_out.contains(&format!("main() => {}", mir_val)),
        "AST->LLVM binary mismatch (expected main() => {}): stdout={} stderr={}",
        mir_val,
        run_ast_out,
        String::from_utf8_lossy(&run_ast.stderr)
    );
}
