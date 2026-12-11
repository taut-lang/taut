//! Kova Backend Bridge (`taut-mir` -> Kova KIR v0.1 -> `kova` Native/Cross/Wasm Codegen).
//!
//! Keeps Kova 100% language-agnostic by targeting only Kova's universal Ring 1 KIR text format
//! (`extern fn`, Block-Parameter SSA, explicit `.nsw`/`.ovf` arithmetic, `stack_slot`, `tailcall`).

pub mod analysis;
pub mod calls;
pub mod containers;
pub mod driver;
pub mod drop_ir;
pub mod ffi_bridge;
pub mod kbc;
pub mod lower;
pub mod lower_ops;
pub mod microkernel;
pub use taut_lower::kova_prep as prep;
pub mod reclaim;
pub mod record_cow;
pub mod ssa_opt;
pub mod translation_validation;
pub mod types;
pub mod validate;

pub use driver::{
    KovaBuildArtifact, KovaBuildOptions, KovaOutputKind, KovaRunResult, KovaTarget,
    build_test_harness_with_kova, compile_mir_with_kova, find_kova_binary, map_target_to_kova,
    prepare_ssa_mir_and_meta_for_kova, prepare_ssa_mir_for_kova, run_mir_with_kova,
    run_mir_with_kova_with_meta,
};
pub use ffi_bridge::{
    find_libkova_path, is_kova_available, is_static_libkova_linked, try_compile_file_ex_in_process,
    try_compile_file_in_process, try_jit_eval_0_in_process,
};
pub use kbc::encode_kir_text_to_kbc;
pub use lower::{KirEmitOptions, KirModuleOutput, emit_kir_from_mir};
pub use prep::{KovaProgramMeta, current_target_os_tag, extract_program_meta};
pub use translation_validation::{
    KirTranslationValidationReport, KirTvFnResult, KirTvStatus, validate_mir_to_kir,
};

#[cfg(test)]
mod tests {
    use super::*;

    fn lower_and_verify(src: &str) -> (taut_syntax::Program, taut_verify::CheckReport, taut_mir::MirProgram) {
        let prog = taut_syntax::parse(src).expect("parse taut source");
        let report = taut_verify::check_program(&prog);
        assert!(report.ok, "verify failed: {:?}", report.diagnostics);
        let mir = prepare_ssa_mir_for_kova(&prog, &report).expect("prepare ssa mir");
        (prog, report, mir)
    }

    #[test]
    fn kova_kir_lowers_proved_nsw_vs_checked_ovf_and_tailcall() {
        let src = r#"
pure fn sum_tail(n Int, acc Int) Int
    requires n >= 0 && n <= 1000 && acc >= 0 && acc <= 1000000 - n * 1000
{
    if n == 0 {
        acc
    } else {
        sum_tail(n - 1, acc + n)
    }
}

pub fn add_unchecked(a Int, b Int) Int {
    a + b
}

pub fn main() Int {
    sum_tail(100, 0)
}
"#;
        let (_prog, _report, mir) = lower_and_verify(src);
        let kir = emit_kir_from_mir(&mir, &KirEmitOptions::default()).expect("emit KIR");
        assert!(kir.kir_text.contains("module \"taut_mod\""), "{}", kir.kir_text);
        assert!(kir.kir_text.contains("tailcall @taut_fn_sum_tail("), "expected tailcall:\n{}", kir.kir_text);
        assert!(kir.nsw_ops > 0, "expected proved .nsw ops:\n{}", kir.kir_text);
        assert!(kir.ovf_ops > 0, "expected checked .ovf ops on unproved add:\n{}", kir.kir_text);
        assert!(kir.tailcalls >= 2, "expected >=2 tailcalls, got {}", kir.tailcalls);

        // If `kova` binary is installed on host, run full native AArch64 MAP_JIT & verify exact result!
        if find_kova_binary().is_ok() {
            let res = run_mir_with_kova(&mir, "test_sum_tail", true).expect("kova run");
            assert_eq!(res.exit_code, 0);
            assert!(res.stdout.contains("main() => 5050"), "got stdout: {}", res.stdout);
        }
    }

    #[test]
    fn kova_kir_emits_extern_print_and_executes_native_if_kova_present() {
        let src = r#"
pub fn main() Int {
    var acc = 0
    var i = 1
    while i <= 10 {
        acc = acc + i
        i = i + 1
    }
    print(acc)
    acc
}
"#;
        let (_prog, _report, mir) = lower_and_verify(src);
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "print_demo".into(),
                checked_overflow: true,
                rename_main_for_c_entry: true,
                root_fns: Some(vec!["main".into()]),
                meta: None,
            },
        )
        .expect("emit KIR with print");
        assert!(kir.kir_text.contains("extern fn @kova_rt_println_i64(i64) -> () cc(c)"));
        assert!(kir.kir_text.contains("fn @taut_main() -> (i64) cc(c)"));

        if find_kova_binary().is_ok() {
            let res = run_mir_with_kova(&mir, "print_demo", true).expect("kova run with print");
            assert_eq!(res.exit_code, 0);
            assert!(res.stdout.contains("55\n"), "stdout: {}", res.stdout);
            assert!(res.stdout.contains("main() => 55"), "stdout: {}", res.stdout);
        }
    }

    #[test]
    fn kova_kir_supports_float_text_records_tuples_enums_inout_and_10_args() {
        let src = r#"
record Vec2 {
    x Int
    y Int
}

enum Shape {
    Circle(Int),
    Square(Int),
}

fn bump(inout v Int, delta Int) {
    v = v + delta
}

fn sum10(a0 Int, a1 Int, a2 Int, a3 Int, a4 Int, a5 Int, a6 Int, a7 Int, a8 Int, a9 Int) Int {
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9
}

fn area(s Shape) Int {
    match s {
        Shape.Circle(r) => r * r * 3,
        Shape.Square(w) => w * w,
    }
}

pub fn main() Int {
    let f = 2.5 * 4.0 + 1.5
    print(f)
    print("Hello from Taut+Kova!")
    var acc = sum10(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
    bump(acc, 5)
    let p = Vec2 { x = 10, y = 20 }
    let t = (3, 7)
    let a = area(Shape.Circle(2))
    acc + p.x + p.y + t.0 + t.1 + a + (f as Int)
}
"#;
        let (_prog, _report, mir) = lower_and_verify(src);
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "full_lang".into(),
                checked_overflow: true,
                rename_main_for_c_entry: true,
                root_fns: Some(vec!["main".into()]),
                meta: None,
            },
        )
        .expect("emit full-language KIR");
        assert!(kir.has_rodata, "expected .rodata for string literal");
        assert!(kir.kir_text.contains("fmul.f64"), "{}", kir.kir_text);
        assert!(kir.kir_text.contains("sym_addr.ptr<as0>"), "{}", kir.kir_text);

        if find_kova_binary().is_ok() {
            let res = run_mir_with_kova(&mir, "full_lang", true).expect("kova run full_lang");
            assert_eq!(res.exit_code, 0);
            assert!(res.stdout.contains("11.500000\n"), "stdout: {}", res.stdout);
            assert!(res.stdout.contains("Hello from Taut+Kova!\n"), "stdout: {}", res.stdout);
            // 55 + 5 + 10 + 20 + 3 + 7 + 12 + 11 = 123
            assert!(res.stdout.contains("main() => 123"), "stdout: {}", res.stdout);
        }
    }

    #[test]
    fn kova_kir_supports_heap_list_bytes_text_impl_methods_and_switch() {
        let src = r#"
record BoxVal {
    v Int
}

impl BoxVal {
    fn doubled(self) Int {
        self.v * 2
    }
}

fn make_box(x Int) BoxVal {
    BoxVal { v = x + 1 }
}

fn dispatch_op(tag Int, x Int) Int {
    match tag {
        0 => x + 10
        1 => x * 3
        2 => x - 5
        3 => x * x
        _ => 99
    }
}

pub fn main() Int {
    var xs = [10, 20, 30]
    xs.push(40)
    xs[1] = 25
    let sum = xs[0] + xs[1] + xs[2] + xs[3]
    var bs = Bytes.new()
    bs.push_u32_le(0x12345678)
    let ok_b = if bs.read_u32_le(0) == 0x12345678 { 1 } else { 0 }
    let s = "hi" ++ "!"
    print(s)
    let ok_s = if s == "hi!" && len(s) == 3 { 1 } else { 0 }
    let b = make_box(5)
    let d = b.doubled()
    let sw = dispatch_op(0, 5) + dispatch_op(1, 5) + dispatch_op(2, 10) + dispatch_op(3, 4) + dispatch_op(9, 0)
    // sum=105, ok_b=1, ok_s=1, d=12, sw=15+15+5+16+99=150 => total=269
    sum + ok_b + ok_s + d + sw
}
"#;
        let (_prog, _report, mir) = lower_and_verify(src);
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "wave5_heap".into(),
                checked_overflow: true,
                rename_main_for_c_entry: true,
                root_fns: Some(vec!["main".into()]),
                meta: None,
            },
        )
        .expect("emit Wave 5 heap + switch KIR");
        assert!(kir.uses_taut_rt, "expected uses_taut_rt=true");
        assert!(kir.kir_text.contains("@kova_taut_list_new"), "{}", kir.kir_text);
        assert!(kir.kir_text.contains("@kova_taut_text_concat"), "{}", kir.kir_text);
        assert!(
            kir.switches >= 1 && kir.kir_text.contains("switch "),
            "expected native OP_SWITCH jump table in KIR:\n{}",
            kir.kir_text
        );

        if find_kova_binary().is_ok() {
            let res = run_mir_with_kova(&mir, "wave5_heap", true).expect("kova run wave5_heap");
            assert_eq!(res.exit_code, 0);
            assert!(res.stdout.contains("hi!\n"), "stdout: {}", res.stdout);
            assert!(res.stdout.contains("main() => 269"), "stdout: {}", res.stdout);
        }
    }

    #[test]
    fn kova_kir_supports_float_bits_closures_per_record_layouts_and_unsafe() {
        let src = r#"
record RecA {
    a Int
    shared Int
}

record RecB {
    x Int
    y Int
    shared Int
}

fn apply_fn(f fn(Int) Int, v Int) Int {
    f(v)
}

pub fn main() Int {
    // 1. Two distinct records sharing a field name `.shared` at DIFFERENT slots (1 vs 2) in List[T]!
    var as_list List[RecA] = []
    as_list.push(RecA { a = 10, shared = 77 })
    var bs_list List[RecB] = []
    bs_list.push(RecB { x = 1, y = 2, shared = 88 })
    let s_diff = as_list[0].shared + bs_list[0].shared

    // 2. Non-capturing & capturing closures via OP_SYM_ADDR + OP_CALL_INDIRECT
    let f1 = |k Int| k * 3
    let bias = 5
    let f2 = |k Int| k + bias
    let c_res = apply_fn(f1, 4) + apply_fn(f2, 6)

    // 3. IEEE-754 bit reinterpretation (`Float.from_bits` / `f64_to_bits` / `f32_to_bits`)
    let f_val = Float.from_bits(4607182418800017408) // 1.0f64
    let f_ok = if is_finite(f_val) && !float_is_nan(f_val) && f64_to_bits(f_val) == 4607182418800017408 {
        10
    } else {
        0
    }

    // 4. Verified `unsafe` block lowering
    let u_val = unsafe { 2 }
    // s_diff=165, c_res=12+11=23, f_ok=10, u_val=2 => total=200
    s_diff + c_res + f_ok + u_val
}
"#;
        let prog = taut_syntax::parse(src).expect("parse step7 taut source");
        let report = taut_verify::check_program(&prog);
        assert!(report.ok, "verify failed: {:?}", report.diagnostics);
        let (mir, meta) =
            prepare_ssa_mir_and_meta_for_kova(&prog, &report, None).expect("prepare ssa mir + meta");
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "step7_selfhost_feats".into(),
                checked_overflow: true,
                rename_main_for_c_entry: true,
                root_fns: Some(vec!["main".into()]),
                meta: Some(meta.clone()),
            },
        )
        .expect("emit Step 7 KIR");
        assert!(
            kir.kir_text.contains("call_indirect"),
            "expected indirect closure call:\n{}",
            kir.kir_text
        );
        assert!(
            kir.kir_text.contains("@kova_taut_f64_to_bits"),
            "expected float bitcast bridge:\n{}",
            kir.kir_text
        );

        if find_kova_binary().is_ok() {
            let out_bin = std::env::temp_dir().join(format!(
                "kova_step7_test_{}",
                std::process::id()
            ));
            let build_opts = KovaBuildOptions {
                module_name: "step7_selfhost_feats".into(),
                opt_level: "O2".into(),
                checked_overflow: true,
                output_kind: KovaOutputKind::Executable,
                print_return_value: true,
                meta: Some(meta),
                ..Default::default()
            };
            compile_mir_with_kova(&mir, &out_bin, &build_opts).expect("build step7 native binary");
            let out = std::process::Command::new(&out_bin)
                .output()
                .expect("execute step7 native binary");
            let _ = std::fs::remove_file(&out_bin);
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
            assert!(stdout.contains("main() => 200"), "stdout: {}", stdout);
        }
    }

    #[test]
    fn kova_kbc_binary_wire_encoder_and_in_process_libkova_ffi_parity() {
        let src = r#"
fn poly(x Int, y Int) Int {
    match x {
        0 => y + 10
        1 => y * 3
        2 => y - 7
        _ => x * y + 1
    }
}

pub fn main() Int {
    let f = (3.0 + 4.0) * 6.0
    print("kbc-wire-ok")
    poly(0, 5) + poly(1, 7) + poly(2, 20) + poly(5, 6) + (f as Int)
}
"#;
        let (_prog, _report, mir) = lower_and_verify(src);
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "kbc_parity".into(),
                checked_overflow: true,
                rename_main_for_c_entry: true,
                root_fns: Some(vec!["main".into()]),
                meta: None,
            },
        )
        .expect("emit KIR");
        let kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode .kbc");
        assert!(kbc.len() >= 16 && &kbc[0..4] == b"KBC\0", "bad KBC magic");
        assert!(
            kbc.len() < kir.kir_text.len(),
            "expected compact .kbc ({}) < .kir ({})",
            kbc.len(),
            kir.kir_text.len()
        );

        let kova_bin = find_kova_binary().ok();
        if find_libkova_path(kova_bin.as_deref()).is_some() {
            let pid = std::process::id();
            let tmp_kbc = std::env::temp_dir().join(format!("taut_kbc_test_{}.kbc", pid));
            let tmp_kir = std::env::temp_dir().join(format!("taut_kbc_test_{}.kir", pid));
            let out_ffi = std::env::temp_dir().join(format!("taut_kbc_ffi_{}.o", pid));
            let out_cli = std::env::temp_dir().join(format!("taut_kbc_cli_{}.o", pid));
            let out_rv64 = std::env::temp_dir().join(format!("taut_kbc_rv64_{}.o", pid));
            std::fs::write(&tmp_kbc, &kbc).expect("write kbc");
            std::fs::write(&tmp_kir, &kir.kir_text).expect("write kir");

            let n_ffi = try_compile_file_in_process(
                kova_bin.as_deref(),
                &tmp_kbc,
                "aarch64",
                "O2",
                &out_ffi,
            )
            .expect("libkova loaded")
            .expect("in-process aarch64 compile");
            assert!(n_ffi > 64);

            // Also verify RV64GC ELF64 compilation through in-process libkova!
            let n_rv64 = try_compile_file_in_process(
                kova_bin.as_deref(),
                &tmp_kbc,
                "riscv64",
                "O2",
                &out_rv64,
            )
            .expect("libkova loaded")
            .expect("in-process riscv64 compile");
            let rv_bytes = std::fs::read(&out_rv64).expect("read rv64 obj");
            assert_eq!(rv_bytes.len(), n_rv64);
            assert_eq!(&rv_bytes[0..5], b"\x7fELF\x02", "expected ELF64 header");
            assert_eq!(u16::from_le_bytes([rv_bytes[18], rv_bytes[19]]), 243, "expected EM_RISCV");

            if let Some(bin) = &kova_bin {
                let st = std::process::Command::new(bin)
                    .args(["compile", tmp_kir.to_str().unwrap(), "aarch64", out_cli.to_str().unwrap(), "-O2"])
                    .status()
                    .expect("run kova CLI");
                assert!(st.success());
                let b_ffi = std::fs::read(&out_ffi).expect("read ffi obj");
                let b_cli = std::fs::read(&out_cli).expect("read cli obj");
                assert_eq!(
                    b_ffi, b_cli,
                    "in-process libkova (.kbc) and CLI kova (.kir) must produce bit-identical Mach-O objects!"
                );
            }
            for p in [tmp_kbc, tmp_kir, out_ffi, out_cli, out_rv64] {
                let _ = std::fs::remove_file(p);
            }
        }
    }

    #[test]
    fn core_syscalls_readonly_purity_coverage_audit() {
        // Exhaustively audit every non-allocating, non-mutating scalar read builtin in
        // `CORE_SYSCALLS` so future stdlib read builtins can never silently lose `is_pure_readonly`
        // and trigger unpaired `@kova_taut_rc_inc` leaks in multi-package Kova builds.
        for spec in taut_lower::common::CORE_SYSCALLS {
            if spec.returns_rc || spec.returns_text || spec.c_symbol.is_empty() {
                continue;
            }
            let n = spec.taut_name;
            let must_be_ro = n.starts_with("bytes_read_")
                || n.starts_with("bytes_eq_")
                || matches!(
                    n,
                    "bytes_len"
                        | "bytes_get"
                        | "slice_len"
                        | "slice_get"
                        | "list_elem_stride"
                        | "text_len"
                        | "text_byte_at"
                        | "text_eq"
                        | "text_cmp"
                        | "text_starts_with"
                        | "text_ends_with"
                        | "text_contains"
                        | "text_index_of"
                        | "text_last_index_of"
                        | "text_hash"
                        | "simd_bytes_cmpeq_mask16"
                        | "simd_bytes_cmplt_mask16"
                        | "simd_bytes_cmpgt_mask16"
                );
            if must_be_ro {
                assert!(
                    types::is_readonly_builtin_name(n),
                    "CORE_SYSCALLS read builtin `{}` missing from `kova::types::is_readonly_builtin_name`!",
                    n
                );
                assert!(
                    types::is_readonly_rt_sym(spec.c_symbol),
                    "CORE_SYSCALLS read C symbol `{}` (for `{}`) missing from `kova::types::is_readonly_rt_sym`!",
                    spec.c_symbol,
                    n
                );
            }
        }
    }

    #[test]
    fn kova_mir_perceus_recursive_nested_record_drop_and_mvs_isolation() {
        let src = r#"
record Stream {
    buf Bytes
    tag Int
}
record HttpReq {
    code Int
    body Stream
}
fn make_req(i Int) HttpReq {
    let b = Bytes.filled(65536, (i & 127) as UInt8)
    let s = Stream { buf = b, tag = i }
    HttpReq { code = i + 1, body = s }
}
fn check_cow_isolation() Int {
    var r1 = make_req(7)
    var r2 = r1
    r2.body.buf[0] = 99u8
    r2.code = 555
    let orig_b = r1.body.buf[0] as Int
    let copy_b = r2.body.buf[0] as Int
    if orig_b == 7 && copy_b == 99 && r1.code == 8 && r2.code == 555 {
        1
    } else {
        0
    }
}
fn run_nested_loop(n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        let req = make_req(i)
        acc += req.body.buf[0] as Int
        i += 1
    }
    acc
}
pub fn main() Int {
    let ok = check_cow_isolation()
    let sum = run_nested_loop(1000)
    print(ok * 1000000 + sum)
    0
}
"#;
        let (prog, _report, mir) = lower_and_verify(src);
        let meta = extract_program_meta(&prog, current_target_os_tag(None));
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "nested_drop_test".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir");
        assert!(
            kir.kir_text.contains("fn @__kova_drop_rec_HttpReq("),
            "expected pure-KIR recursive drop helper for HttpReq"
        );
        assert!(
            kir.kir_text.contains("fn @__kova_drop_rec_Stream("),
            "expected pure-KIR recursive drop helper for nested Stream"
        );
        assert!(
            kir.kir_text.contains("call.void @__kova_drop_rec_Stream("),
            "HttpReq drop helper must recursively invoke Stream drop helper"
        );

        if find_kova_binary().is_ok() {
            let run =
                run_mir_with_kova_with_meta(&mir, "nested_drop_test", false, Some(meta))
                    .expect("run kova");
            // sum of (i & 127) for i in 0..1000:
            // 7 full cycles of 0..127 (7 * 8128 = 56896) + 0..103 (5356) = 62252
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            assert!(
                run.stdout.starts_with("1062252\n"),
                "expected 1062252 output, got: {:?}",
                run.stdout
            );
        }
    }
}
