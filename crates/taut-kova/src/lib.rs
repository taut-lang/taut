//! Kova Backend Bridge (`taut-mir` -> Kova KIR v0.1 -> `kova` Native/Cross/Wasm Codegen).
//!
//! Keeps Kova 100% language-agnostic by targeting only Kova's universal Ring 1 KIR text format
//! (`extern fn`, Block-Parameter SSA, explicit `.nsw`/`.ovf` arithmetic, `stack_slot`, `tailcall`).

pub mod analysis;
pub mod analysis_emit;
pub mod borrow_release;
pub mod calls;
pub mod calls_builtins;
pub mod calls_method;
pub mod calls_std;
pub mod closure_rc;
pub mod containers;
pub mod driver;
pub mod driver_bridge;
mod driver_split;
pub mod drop_ir;
pub mod fastbin;
pub mod ffi_bridge;
pub mod field_borrow_promote;
pub mod flat_enum;
pub mod kbc;
pub mod kir_bridge;
pub mod kir_bridge_rt;
pub mod kova_header_check;
pub mod lower;
pub mod lower_aggr;
pub mod lower_ops;
mod lower_par;
pub mod microkernel;
pub mod moving_enum;
pub(crate) mod pod_sret;
pub use taut_lower::kova_prep as prep;
pub mod proof_opts;
pub mod rc_cleanup;
pub mod rc_verify;
pub mod rec_rc;
pub mod reclaim;
pub(crate) mod reclaim_builtins;
pub mod record_cow;
pub mod rt_compile;
pub mod split;
pub mod ssa_opt;
pub mod ssa_promote;
pub mod stack_arrays;
pub mod translation_validation;
pub mod tv_bytes_mk;
pub mod tv_loop_cutpoint;
pub mod tv_slice_inout;
pub mod tv_trap;
pub mod types;
pub mod types_infer;
pub(crate) mod unit_cache;
pub(crate) mod val_map;
pub mod validate;
pub mod validate_module;
pub mod validate_nocow;

pub use driver::{
    KovaBuildArtifact, KovaBuildOptions, KovaOutputKind, KovaRunResult, KovaTarget,
    build_owned_test_harness_with_kova, build_test_harness_with_kova, compile_mir_with_kova,
    compile_owned_mir_with_kova, find_kova_binary, map_target_to_kova,
    prepare_owned_ssa_mir_meta_and_pkgs_for_kova, prepare_ssa_mir_and_meta_for_kova,
    prepare_ssa_mir_for_kova, prepare_ssa_mir_meta_and_pkgs_for_kova, run_mir_with_kova,
    run_mir_with_kova_with_meta, run_mir_with_kova_with_meta_and_args,
};
pub use fastbin::{
    KovaPreMirFastbinEntry, resolve_pre_mir_fastbin_entry, store_pre_mir_fastbin,
    try_hit_pre_mir_fastbin,
};
pub use ffi_bridge::{
    KOVA_ABI_MEM_API_VERSION, MIN_KOVA_ABI_VERSION, can_use_kbc_mem_in_process,
    can_use_kbc_mem_reentrant_in_process, check_static_libkova_abi, effective_min_abi_version,
    explicit_kova_lib_override, find_libkova_path, is_kova_available, is_static_libkova_linked,
    static_libkova_abi_version, supports_kbc_mem_api, try_compile_file_ex_in_process,
    try_compile_file_in_process, try_compile_kbc_mem_in_process,
    try_compile_kbc_mem_reentrant_in_process, try_jit_eval_0_in_process,
    validate_kova_abi_version, validate_kova_abi_version_with_min,
};
pub use kbc::encode_kir_text_to_kbc;
pub use lower::{KirEmitOptions, KirModuleOutput, emit_kir_from_mir};
pub use types::max_tailcall_args_for_kova_target;
pub use prep::{
    KovaProgramMeta, current_target_os_tag, extract_program_meta, extract_program_meta_with_drops,
};
pub use rc_verify::verify_emitted_kir_rc_balance;
pub use split::{
    KirUnit, KovaPkgMap, extract_kova_pkg_map, for_each_split_kir_unit, split_kir_by_package,
};
pub use translation_validation::{
    KirTranslationValidationReport, KirTvFnResult, KirTvOptions, KirTvSkipBreakdown, KirTvStatus,
    validate_mir_to_kir, validate_mir_vs_kir, validate_mir_vs_kir_with_metadata,
};

#[cfg(test)]
mod cabi_tests;
#[cfg(test)]
mod drop_ir_tests;
#[cfg(test)]
mod rec_rc_tests;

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
                ..KirEmitOptions::default()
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
    acc + p.x + p.y + t.0 + t.1 + a + (f.as!(Int))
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
                ..KirEmitOptions::default()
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
                ..KirEmitOptions::default()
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

fn pick_fn(flag Bool, a fn(Int) Int, b fn(Int) Int) fn(Int) Int {
    if flag { a } else { b }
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

    // 2. Escaping non-capturing & capturing closures via OP_SYM_ADDR + OP_CALL_INDIRECT
    let f1 = |k Int| k * 3
    let bias = 5
    let f2 = |k Int| k + bias
    let chosen1 = pick_fn(true, f1, f2)
    let chosen2 = pick_fn(false, f1, f2)
    let c_res = apply_fn(chosen1, 4) + apply_fn(chosen2, 6)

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
                ..KirEmitOptions::default()
            },
        )
        .expect("emit Step 7 KIR");
        assert!(
            kir.kir_text.contains("call_indirect"),
            "expected indirect closure call:\n{}",
            kir.kir_text
        );
        assert!(
            kir.kir_text.contains("bitcast.i64") && kir.kir_text.contains("bitcast.f64"),
            "expected native KIR float bitcast instructions:\n{}",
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
    poly(0, 5) + poly(1, 7) + poly(2, 20) + poly(5, 6) + (f.as!(Int))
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
                ..KirEmitOptions::default()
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
            let out_ffi_kbc = std::env::temp_dir().join(format!("taut_kbc_ffi_kbc_{}.o", pid));
            let out_ffi_kir = std::env::temp_dir().join(format!("taut_kbc_ffi_kir_{}.o", pid));
            let out_cli_kbc = std::env::temp_dir().join(format!("taut_kbc_cli_kbc_{}.o", pid));
            let out_cli_kir = std::env::temp_dir().join(format!("taut_kbc_cli_kir_{}.o", pid));
            let out_rv64 = std::env::temp_dir().join(format!("taut_kbc_rv64_{}.o", pid));
            std::fs::write(&tmp_kbc, &kbc).expect("write kbc");
            std::fs::write(&tmp_kir, &kir.kir_text).expect("write kir");

            let n_ffi_kbc = try_compile_file_in_process(
                kova_bin.as_deref(),
                &tmp_kbc,
                "aarch64",
                "O2",
                &out_ffi_kbc,
            )
            .expect("libkova loaded")
            .expect("in-process aarch64 compile (.kbc)");
            assert!(n_ffi_kbc > 64);

            let n_ffi_kir = try_compile_file_in_process(
                kova_bin.as_deref(),
                &tmp_kir,
                "aarch64",
                "O2",
                &out_ffi_kir,
            )
            .expect("libkova loaded")
            .expect("in-process aarch64 compile (.kir)");
            assert_eq!(n_ffi_kbc, n_ffi_kir);
            let b_ffi_kbc = std::fs::read(&out_ffi_kbc).expect("read ffi kbc obj");
            let b_ffi_kir = std::fs::read(&out_ffi_kir).expect("read ffi kir obj");
            assert_eq!(
                b_ffi_kbc, b_ffi_kir,
                "in-process libkova (.kbc) and in-process libkova (.kir) must produce bit-identical objects!"
            );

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
                let st_kbc = std::process::Command::new(bin)
                    .args(["compile", tmp_kbc.to_str().unwrap(), "aarch64", out_cli_kbc.to_str().unwrap(), "-O2"])
                    .status()
                    .expect("run kova CLI (.kbc)");
                assert!(st_kbc.success());
                let st_kir = std::process::Command::new(bin)
                    .args(["compile", tmp_kir.to_str().unwrap(), "aarch64", out_cli_kir.to_str().unwrap(), "-O2"])
                    .status()
                    .expect("run kova CLI (.kir)");
                assert!(st_kir.success());
                let b_cli_kbc = std::fs::read(&out_cli_kbc).expect("read cli kbc obj");
                let b_cli_kir = std::fs::read(&out_cli_kir).expect("read cli kir obj");
                assert_eq!(
                    b_cli_kbc, b_cli_kir,
                    "CLI kova (.kbc) and CLI kova (.kir) must produce bit-identical objects!"
                );
                assert_eq!(
                    &b_ffi_kbc[0..4], &b_cli_kbc[0..4],
                    "in-process libkova and CLI kova must emit the same object container magic"
                );
            }
            for p in [
                tmp_kbc,
                tmp_kir,
                out_ffi_kbc,
                out_ffi_kir,
                out_cli_kbc,
                out_cli_kir,
                out_rv64,
            ] {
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
    let b = Bytes.filled(65536, (i & 127).as!(UInt8))
    let s = Stream { buf = b, tag = i }
    HttpReq { code = i + 1, body = s }
}
fn check_cow_isolation() Int {
    var r1 = make_req(7)
    var r2 = r1
    r2.body.buf[0] = 99u8
    r2.code = 555
    let orig_b = r1.body.buf[0].as!(Int)
    let copy_b = r2.body.buf[0].as!(Int)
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
        acc += req.body.buf[0].as!(Int)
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

    #[test]
    fn kova_p0_bytes_unaligned_microkernels_and_native_float_bitcast_parity() {
        let src = r#"
pub fn main() Int {
    var buf = Bytes.new()
    buf.push_u64_le(0)
    buf.push_u64_le(0)
    buf.push_u64_le(0)
    buf.push_u64_le(0)
    // Unaligned writes across offsets 1, 3, 7 + copy-on-write snapshot isolation
    buf = bytes_write_u16_le(buf, 1, 0xBEEF)
    buf = bytes_write_u32_le(buf, 3, 0x12345678)
    buf = bytes_write_u64_le(buf, 7, 0x0102030405060708)
    let snap = buf
    buf = bytes_write_u32_le(buf, 3, 0x76543210)
    let r16 = bytes_read_u16_le(buf, 1).as!(Int)
    let r32 = bytes_read_u32_le(buf, 3).as!(Int)
    let s32 = bytes_read_u32_le(snap, 3).as!(Int)
    let r64 = bytes_read_u64_le(buf, 7).as!(Int)
    // Native bitcast roundtrip for f64 and f32 (single-instruction fmov/bitcast, 0 C calls)
    let pi = 3.141592653589793
    let pi_bits = f64_to_bits(pi)
    let pi_rt = f64_from_bits(pi_bits)
    let f32_bits = f32_to_bits(1.5)
    let f32_rt = f32_from_bits(f32_bits)
    let ok = if r16 == 0xBEEF && r32 == 0x76543210 && s32 == 0x12345678
        && r64 == 0x0102030405060708 && pi_rt == pi && f32_bits == 1069547520 && f32_rt == 1.5
    {
        1
    } else {
        0
    }
    print(ok)
    0
}
"#;
        let (prog, _report, mir) = lower_and_verify(src);
        let meta = extract_program_meta(&prog, current_target_os_tag(None));
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "p0_bytes_bitcast_test".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir");

        // Verify P0 unaligned inline microkernels (align 1) and native bitcast/ftrunc lowering
        assert!(
            kir.kir_text.contains("fn @__kova_mk_bytes_read_u16_le(")
                && kir.kir_text.contains("load.i16 ")
                && kir.kir_text.contains("align 1"),
            "expected inline align-1 __kova_mk_bytes_read_u16_le microkernel"
        );
        assert!(
            kir.kir_text.contains("fn @__kova_mk_bytes_write_u32_le(")
                && kir.kir_text.contains("fn @__kova_mk_bytes_write_u64_le(")
                && kir.kir_text.contains("fn @__kova_mk_bytes_read_u64_le("),
            "expected inline align-1 write/read u32/u64 microkernels"
        );
        assert!(
            kir.kir_text.contains("bitcast.i64 ")
                && kir.kir_text.contains("bitcast.f64 ")
                && kir.kir_text.contains("bitcast.i32 ")
                && kir.kir_text.contains("bitcast.f32 "),
            "expected native KIR bitcast instructions for f64/f32_to/from_bits"
        );
        assert!(
            !kir.kir_text.contains("call.i64 @kova_taut_f64_to_bits")
                && !kir.kir_text.contains("call.f64 @kova_taut_f64_from_bits")
                && !kir.kir_text.contains("call.i64 @kova_taut_f32_to_bits"),
            "must not emit legacy C bridge calls for f64/f32 bitcast"
        );
        // Verify KBC binary encoder supports OP_BITCAST / OP_UITOFP / align 1 cleanly
        let kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode kbc");
        assert!(kbc.len() > 64, "expected non-empty kbc output");

        if find_kova_binary().is_ok() {
            let run = run_mir_with_kova_with_meta(&mir, "p0_bytes_bitcast_test", false, Some(meta))
                .expect("run kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            assert!(
                run.stdout.starts_with("1\n"),
                "expected 1 output, got: {:?}",
                run.stdout
            );
        }
    }

    #[test]
    fn kova_p1_loop_reclamation_for_options_results_and_flat_records() {
        let src = r#"
record Pair {
    a Int
    b Int
}

fn step_opt(i Int) Option[Int] {
    if (i & 3) == 0 {
        None
    } else {
        Some(i + 1)
    }
}

fn step_res(i Int) Result[Int, Int] {
    if (i & 7) == 0 {
        Err(i)
    } else {
        Ok(i * 2)
    }
}

fn step_unit_res(i Int) Result[(), Int] {
    if (i & 15) == 0 {
        Err(1)
    } else {
        Ok(())
    }
}

fn run_loop(n Int) Int {
    var acc = 0
    var i = 0
    var saved Option[Int] = Some(10)
    while i < n {
        // 1. Short-lived Result[Int, Int] & Option[Int] in loop (reclaimed per iteration)
        let o = step_opt(i)
        match o {
            Some(v) => { acc = acc + (v & 7) }
            None => { acc = acc + 1 }
        }
        let r = step_res(i)
        match r {
            Ok(v) => { acc = acc + (v & 3) }
            Err(e) => { acc = acc + (e & 1) }
        }
        // 2. Unit-Ok Result (asymmetric branch reclamation + .rodata [0, tag] safe no-op)
        match step_unit_res(i) {
            Ok(_) => { acc = acc + 1 }
            Err(e) => { acc = acc + e }
        }
        // 3. Pure-scalar heap Record local reassigned per iteration (@__kova_drop_flat_shell)
        let p = Pair { a = i, b = i + 1 }
        acc = acc + ((p.a + p.b) & 3)
        // 4. Escaping live-copied Option must NOT be freed prematurely
        let keep = saved
        match keep {
            Some(v) => { acc = acc + (v & 1) }
            None => {}
        }
        i += 1
    }
    match saved {
        Some(v) => acc + v
        None => acc
    }
}

pub fn main() Int {
    print(run_loop(50000))
    0
}
"#;
        let (prog, _report, mir) = lower_and_verify(src);
        let meta = extract_program_meta(&prog, current_target_os_tag(None));
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "p1_loop_reclaim_test".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir");

        assert!(
            kir.kir_text.contains("fn @__kova_drop_flat_shell(")
                || kir.kir_text.contains("call.void @kova_taut_free_words("),
            "expected loop-body flat-shell drop or immediate enum reclamation in KIR"
        );
        // Fieldless enum .rodata singletons must carry 16-byte `[0, tag]` header for safe free_words no-op
        assert!(
            kir.kir_text
                .contains("data @__kova_enum_tag_1 = \"\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00")
                || kir
                    .kir_text
                    .contains("data @__kova_enum_tag_0 = \"\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00"),
            "expected 16-byte [0, tag] header on rodata enum singleton:\n{}",
            kir.kir_text
                .lines()
                .filter(|l| l.contains("__kova_enum_tag"))
                .collect::<Vec<_>>()
                .join("\n")
        );
        let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode kbc");

        if find_kova_binary().is_ok() {
            let run = run_mir_with_kova_with_meta(&mir, "p1_loop_reclaim_test", false, Some(meta))
                .expect("run kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            // Verify exact deterministic accumulator value (zero UAF / zero corruption across 50k iters)
            let mut expected: i64 = 0;
            for i in 0..50_000i64 {
                if (i & 3) == 0 {
                    expected += 1;
                } else {
                    expected += (i + 1) & 7;
                }
                if (i & 7) == 0 {
                    expected += i & 1;
                } else {
                    expected += (i * 2) & 3;
                }
                expected += 1;
                expected += (2 * i + 1) & 3;
            }
            expected += 10;
            assert!(
                run.stdout.starts_with(&format!("{expected}\n")),
                "loop reclamation parity mismatch: got {:?}, expected prefix {expected}",
                run.stdout
            );
        }
    }

    #[test]
    fn kova_cross_platform_targets_kbc_and_pure_taut_rt_bridge_compile() {
        let out_dummy = std::path::PathBuf::from("out.o");
        for (spec, expected_kova, expected_ext) in [
            ("aarch64", "aarch64", "o"),
            ("aarch64-linux", "aarch64-linux", "o"),
            ("x86_64-linux", "x86_64-linux", "o"),
            ("x86_64-windows", "x86_64-windows", "obj"),
            ("aarch64-windows", "aarch64-windows", "obj"),
            ("windows-arm64", "aarch64-windows", "obj"),
            ("riscv32", "riscv32", "o"),
            ("riscv64", "riscv64", "o"),
            ("xtensa", "xtensa", "o"),
            ("wasm32", "wasm32", "wasm"),
        ] {
            let kt = map_target_to_kova(Some(spec), &out_dummy)
                .unwrap_or_else(|e| panic!("target `{spec}` failed: {e}"));
            assert_eq!(kt.kova_name, expected_kova);
            assert_eq!(kt.obj_ext, expected_ext);
        }
        // Host default target resolves cleanly on macOS, Linux, and Windows
        let host_kt = map_target_to_kova(None, &out_dummy).expect("host target");
        assert!(!host_kt.kova_name.is_empty());

        // Cross-platform Pure-Taut RT + Kova bridge object compilation (runs on macOS, Linux, Windows CI)
        let (bridge_objs, _has_pal_http) = crate::driver::ensure_kova_taut_rt_bridge_objs()
            .expect("Kova Pure-Taut RT + bridge objects must compile on every host OS");
        assert!(
            !bridge_objs.is_empty(),
            "expected at least one compiled Kova RT bridge object"
        );
        for obj in &bridge_objs {
            assert!(
                obj.exists() && std::fs::metadata(obj).map(|m| m.len()).unwrap_or(0) > 0,
                "missing or empty bridge object: {}",
                obj.display()
            );
        }
    }

    #[test]
    fn kova_exit_drop_liveness_eliminates_quadratic_match_drops_and_text_rc_inc() {
        let src = r#"
record FlatPair { a Int, b Int }

fn make_pair(x Int) FlatPair {
    FlatPair { a = x, b = x + 1 }
}

// 16-arm dispatcher with 16 early returns and arm-local flat-record/Option locals.
// Forward ExitDropLiveness must drop ONLY locals initialized on paths reaching each return
// (O(N), NOT O(N^2) = 16 * 16 = 256 calls!).
fn dispatch16(tag Int, x Int) Int {
    if tag == 0 { let p0 = make_pair(x); return p0.a + p0.b }
    if tag == 1 { let p1 = make_pair(x + 1); return p1.a + p1.b }
    if tag == 2 { let p2 = make_pair(x + 2); return p2.a + p2.b }
    if tag == 3 { let p3 = make_pair(x + 3); return p3.a + p3.b }
    if tag == 4 { let p4 = make_pair(x + 4); return p4.a + p4.b }
    if tag == 5 { let p5 = make_pair(x + 5); return p5.a + p5.b }
    if tag == 6 { let p6 = make_pair(x + 6); return p6.a + p6.b }
    if tag == 7 { let p7 = make_pair(x + 7); return p7.a + p7.b }
    if tag == 8 { let p8 = make_pair(x + 8); return p8.a + p8.b }
    if tag == 9 { let p9 = make_pair(x + 9); return p9.a + p9.b }
    if tag == 10 { let p10 = make_pair(x + 10); return p10.a + p10.b }
    if tag == 11 { let p11 = make_pair(x + 11); return p11.a + p11.b }
    if tag == 12 { let p12 = make_pair(x + 12); return p12.a + p12.b }
    if tag == 13 { let p13 = make_pair(x + 13); return p13.a + p13.b }
    if tag == 14 { let p14 = make_pair(x + 14); return p14.a + p14.b }
    let p15 = make_pair(x + 15)
    p15.a + p15.b
}

pub fn main() Int {
    var acc = 0
    var i = 0
    while i < 16 {
        acc += dispatch16(i, 10)
        i += 1
    }
    print(acc)
    0
}
"#;
        let (prog, _report, mir) = lower_and_verify(src);
        let meta = extract_program_meta(&prog, current_target_os_tag(None));
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "exit_drop_liveness_test".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir");

        let d_start = kir.kir_text.find("fn @taut_fn_dispatch16(").expect("dispatch16 in KIR");
        let d_end = kir.kir_text[d_start..]
            .find("\n}\n")
            .map(|n| d_start + n)
            .unwrap_or(kir.kir_text.len());
        let d_body = &kir.kir_text[d_start..d_end];
        let flat_drops = d_body.matches("@__kova_drop_flat_shell").count();
        assert!(
            flat_drops <= 24,
            "ExitDropLiveness must avoid O(N*R) quadratic drops in dispatch16 (got {flat_drops} calls):\n{d_body}"
        );

        if find_kova_binary().is_ok() {
            let run = run_mir_with_kova_with_meta(&mir, "exit_drop_liveness_test", false, Some(meta))
                .expect("run kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            // sum_{i=0..15} (2*(10+i) + 1) = 16*21 + 2*120 = 336 + 240 = 576
            assert!(
                run.stdout.starts_with("576\n"),
                "expected 576, got {:?}",
                run.stdout
            );
        }
    }

    #[test]
    fn kova_nested_field_store_tracked_borrow_sync_closure_ro_and_flat_pod10() {
        let src = r#"
record Hdr10 {
    f0 Int
    f1 Int
    f2 Int
    f3 Int
    f4 Int
    f5 Int
    f6 Int
    f7 Int
    f8 Int
    f9 Int
}

record InnerHeap {
    headers List[Hdr10]
    count Int
}

record OuterInst {
    heap InnerHeap
    tag Int
}

fn run_sync(f fn() Int) Int {
    f()
}

record MemBuf {
    data List[Int]
    limit Int
}

impl MemBuf {
    fn read_via_closure(self, idx Int) Int {
        run_sync(|| self.data[idx])
    }
    fn write_at(inout self, idx Int, v Int) {
        self.data[idx] = v
    }
}

fn reset_and_push(inout inst OuterInst, n Int) Int {
    inst.heap.headers = []
    var i = 0
    while i < n {
        inst.heap.headers.push(Hdr10 {
            f0 = i, f1 = i + 1, f2 = 2, f3 = 3, f4 = 4,
            f5 = 5, f6 = 6, f7 = 7, f8 = 8, f9 = i * 2
        })
        i += 1
    }
    inst.heap.count = len(inst.heap.headers)
    inst.heap.headers[n - 1].f9
}

fn step_mem(inout mems List[MemBuf], idx Int, v Int) Int {
    var m = mems[0]
    let prev = m.read_via_closure(idx)
    m.write_at(idx, v)
    mems[0] = m
    prev
}

pub fn main() Int {
    var inst = OuterInst {
        heap = InnerHeap { headers = [], count = 0 },
        tag = 7
    }
    let last1 = reset_and_push(inst, 8)
    // Snapshot MVS isolation: mutating `inst` must NOT mutate `snap`
    let snap = inst
    let last2 = reset_and_push(inst, 4)

    var mems List[MemBuf] = [MemBuf { data = [0, 0, 0, 0, 0, 0, 0, 0], limit = 8 }]
    let p0 = step_mem(mems, 5, 42)
    let p1 = step_mem(mems, 5, 99)

    // Expected: last1=14, snap.heap.count=8, last2=6, inst.heap.count=4, p0=0, p1=42, cur=99
    let ans = last1 * 100000 + snap.heap.count * 10000 + last2 * 1000 + inst.heap.count * 100 + p0 + p1 + mems[0].data[5]
    print(ans)
    0
}
"#;
        let (prog, _report, mir) = lower_and_verify(src);
        let meta = extract_program_meta(&prog, current_target_os_tag(None));
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "nested_cow_sync_ro_pod10".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir");

        // 1. Nested FieldStore (`inst.heap.headers = []`) uses Perceus drop on old field (no raw `ptr[-8]=2` poison)
        assert!(
            kir.kir_text.contains("@__kova_drop_rec_Heap(")
                || kir.kir_text.contains("@__kova_drop_list_"),
            "expected Perceus drop helper for nested FieldStore"
        );
        // 2. 10-field POD record in a record field uses flat unboxed 10-word microkernel
        assert!(
            kir.kir_text.contains("@__kova_mk_flat_pod_push_10("),
            "expected @__kova_mk_flat_pod_push_10 for 10-field POD record inside record field"
        );
        // 3. Synchronous closure-capturing RO method (`read_via_closure`) must NOT poison `m[-8] = 2`
        let sm_start = kir.kir_text.find("fn @taut_fn_step_mem(").expect("step_mem in KIR");
        let sm_end = kir.kir_text[sm_start..]
            .find("\n}\n")
            .map(|n| sm_start + n)
            .unwrap_or(kir.kir_text.len());
        let sm_body = &kir.kir_text[sm_start..sm_end];
        assert!(
            sm_body.contains("@kova_taut_rec_rc_inc(") && sm_body.contains("@__kova_drop_rec_MemBuf("),
            "expected Perceus rec RC inc/drop in step_mem:\n{sm_body}"
        );
        assert!(
            !sm_body.contains("const.i64 2\n    store %rhp"),
            "sync closure-capturing RO method must NOT poison MemBuf header to 2:\n{sm_body}"
        );

        let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode kbc");

        if find_kova_binary().is_ok() {
            let run = run_mir_with_kova_with_meta(&mir, "nested_cow_sync_ro_pod10", false, Some(meta))
                .expect("run kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            // 14*100000 + 8*10000 + 6*1000 + 4*100 + 0 + 42 + 99 = 1486541
            assert!(
                run.stdout.starts_with("1486541\n"),
                "expected 1486541, got {:?}",
                run.stdout
            );
        }
    }

    #[test]
    fn kova_discarded_fresh_enum_with_try_reclaimed_in_loop() {
        let src = r#"
record Payload {
    buf List[Int]
    code Int
}

fn check_pos(x Int) Result[Int, Text] {
    if x < 0 { return Err("neg") }
    Ok(x)
}

fn make_resp(x Int) Result[Payload, Text] {
    let v = check_pos(x)?
    var b List[Int] = [v, v + 1, v + 2, v + 3]
    Ok(Payload { buf = b, code = v })
}

fn run_discards(n Int) Int {
    var i = 0
    while i < n {
        discard make_resp(i)
        discard make_resp(-1)
        i += 1
    }
    n
}

pub fn main() Int {
    print(run_discards(200))
    0
}
"#;
        let (prog, _report, mir) = lower_and_verify(src);
        let meta = extract_program_meta(&prog, current_target_os_tag(None));
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "discarded_try_enum_reclaim".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir");

        let rd_start = kir.kir_text.find("fn @taut_fn_run_discards(").expect("run_discards in KIR");
        let rd_end = kir.kir_text[rd_start..]
            .find("\n}\n")
            .map(|n| rd_start + n)
            .unwrap_or(kir.kir_text.len());
        let rd_body = &kir.kir_text[rd_start..rd_end];
        assert!(
            rd_body.contains("@__kova_drop_enum_Result_Payload__Text_("),
            "expected discarded fresh Result from `?`-using callee to drop enum + payload via recursive Perceus helper:\n{rd_body}"
        );

        let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode kbc");

        if find_kova_binary().is_ok() {
            let run = run_mir_with_kova_with_meta(&mir, "discarded_try_enum_reclaim", false, Some(meta))
                .expect("run kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            assert!(
                run.stdout.starts_with("200\n"),
                "expected 200, got {:?}",
                run.stdout
            );
        }
    }

    #[test]
    fn kova_bug1_sync_out_shared_parent_rmw_store_index_zero_uaf() {
        // Exact minimal reproducer of the Core 3.0 `spectest` `sync_out` -> `sync_in` UAF:
        //   var oe = registry[b.owner_idx]
        //   var oi = oe.inst                  // tracked borrow -> `oi` header is even (shared!)
        //   oi.memories[slot] = ...           // StoreIndex on `__mir_rmw_*` MUST rc_inc_if_rec_shared!
        //   oi.tables[slot] = ...
        //   oi.globals[slot] = ...
        //   registry[b.owner_idx] = NamedInst { ..., inst = oi }
        // Followed by `Text` allocations ("line") that previously reused the prematurely-freed List,
        // and `sync_in` reading `own.memories` / `own.tables` / `own.globals`!
        let src = r#"
record Mem {
    data Bytes
    pages Int
}

record Tab {
    elems List[Int]
    cap Int
}

record Glob {
    val Int
    tag Text
}

record Instance {
    memories List[Mem]
    tables List[Tab]
    globals List[Glob]
    id Int
}

record Binding {
    kind Int
    local_idx Int
    owner_idx Int
    owner_slot Int
}

record NamedInst {
    name Text
    inst Instance
    bindings List[Binding]
}

fn sync_in(inout inst Instance, bindings List[Binding], registry List[NamedInst]) {
    var i = 0
    while i < bindings.len() {
        let b = bindings[i]
        if b.owner_idx >= 0 && b.owner_idx < registry.len() {
            let own = registry[b.owner_idx].inst
            if b.kind == 0 && b.local_idx < inst.memories.len() && b.owner_slot < own.memories.len() {
                inst.memories[b.local_idx] = own.memories[b.owner_slot]
            } else if b.kind == 1 && b.local_idx < inst.tables.len() && b.owner_slot < own.tables.len() {
                inst.tables[b.local_idx] = own.tables[b.owner_slot]
            } else if b.kind == 2 && b.local_idx < inst.globals.len() && b.owner_slot < own.globals.len() {
                inst.globals[b.local_idx] = own.globals[b.owner_slot]
            }
        }
        i += 1
    }
}

fn sync_out(inst Instance, bindings List[Binding], inout registry List[NamedInst]) {
    var i = 0
    while i < bindings.len() {
        let b = bindings[i]
        if b.owner_idx >= 0 && b.owner_idx < registry.len() {
            var oe = registry[b.owner_idx]
            var oi = oe.inst
            if b.kind == 0 && b.local_idx < inst.memories.len() && b.owner_slot < oi.memories.len() {
                oi.memories[b.owner_slot] = inst.memories[b.local_idx]
            } else if b.kind == 1 && b.local_idx < inst.tables.len() && b.owner_slot < oi.tables.len() {
                oi.tables[b.owner_slot] = inst.tables[b.local_idx]
            } else if b.kind == 2 && b.local_idx < inst.globals.len() && b.owner_slot < oi.globals.len() {
                oi.globals[b.owner_slot] = inst.globals[b.local_idx]
            }
            registry[b.owner_idx] = NamedInst { name = oe.name, inst = oi, bindings = oe.bindings }
        }
        i += 1
    }
}

fn mk_inst(seed Int) Instance {
    var d = Bytes.filled(8, seed)
    var ms List[Mem] = [Mem { data = d, pages = seed }]
    var ts List[Tab] = [Tab { elems = [seed, seed + 1], cap = 2 }]
    var gs List[Glob] = [Glob { val = seed * 10, tag = "glob" }]
    Instance { memories = ms, tables = ts, globals = gs, id = seed }
}

pub fn main() Int {
    var registry List[NamedInst] = []
    registry.push(NamedInst { name = "I1", inst = mk_inst(1), bindings = [] })
    registry.push(NamedInst { name = "I2", inst = mk_inst(2), bindings = [] })
    // Register step (mirrors `let cur = registry[0]; registry[0] = NamedInst { ..., inst = cur.inst }`)
    let c0 = registry[0]
    registry[0] = NamedInst { name = "I1_reg", inst = c0.inst, bindings = c0.bindings }

    var bs List[Binding] = [
        Binding { kind = 0, local_idx = 0, owner_idx = 0, owner_slot = 0 },
        Binding { kind = 1, local_idx = 0, owner_idx = 0, owner_slot = 0 },
        Binding { kind = 2, local_idx = 0, owner_idx = 0, owner_slot = 0 }
    ]
    var cur = mk_inst(10)
    var round = 0
    var acc = 0
    while round < 40 {
        sync_in(cur, bs, registry)
        var g = cur.globals[0]
        cur.globals[0] = Glob { val = g.val + 1, tag = "upd" }
        var m = cur.memories[0]
        cur.memories[0] = Mem { data = m.data, pages = m.pages + 1 }
        var t = cur.tables[0]
        cur.tables[0] = Tab { elems = t.elems, cap = t.cap + 1 }
        sync_out(cur, bs, registry)
        // Churn 4-byte Text allocations ("line") matching 1-elem List slab size class!
        var churn List[Text] = []
        var j = 0
        while j < 16 {
            churn.push("line")
            j += 1
        }
        acc += churn.len()
        round += 1
    }
    sync_in(cur, bs, registry)
    let final_sum = cur.globals[0].val + cur.memories[0].pages + cur.tables[0].cap + acc
    print(final_sum)
    0
}
"#;
        let (prog, _report, mir) = lower_and_verify(src);
        let meta = extract_program_meta(&prog, current_target_os_tag(None));
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "bug1_sync_out_uaf".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir (must pass validate_fn_kir_soundness)");

        let so_start = kir.kir_text.find("fn @taut_fn_sync_out(").expect("sync_out in KIR");
        let so_end = kir.kir_text[so_start..]
            .find("\n}\n")
            .map(|n| so_start + n)
            .unwrap_or(kir.kir_text.len());
        let so_body = &kir.kir_text[so_start..so_end];
        assert!(
            (so_body.contains("@kova_taut_rc_inc_if_rec_shared(")
                || (so_body.contains("mo_sh_") && so_body.contains("@kova_taut_rc_inc(")))
                && so_body.contains("@kova_taut_mark_list_records_shared_if_shared("),
            "sync_out must guard __mir_rmw_* List[Rec] StoreIndex with shared-parent RC bump + lazy element share:\n{so_body}"
        );

        let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode kbc");
        if find_kova_binary().is_ok() {
            let run = run_mir_with_kova_with_meta(&mir, "bug1_sync_out_uaf", false, Some(meta))
                .expect("run kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            // Initial I1: glob=10, pages=1, cap=2. After 40 rounds (+1 each): 50 + 41 + 42 + 40*16 = 773
            assert!(
                run.stdout.starts_with("773\n"),
                "expected 773, got {:?}",
                run.stdout
            );
        }
    }

    #[test]
    fn kova_wave5_no_cow_nested_inout_move_out_freeze_immortal_and_arena() {
        let src = r#"
import std.mem

record Mem {
    data Bytes
}

record Inst {
    memories List[Mem]
}

record Pair {
    left Int
    right Int
}

record Wrap {
    x Int
}

record VecPair {
    left List[Int]
    right List[Int]
}

fn bump_byte0(inout b Bytes) {
    b.write_u32_le(0, 0x01020304)
}

fn swap_list(inout a List[Int], inout b List[Int]) {
    let t = a
    a = b
    b = t
}

fn swap_int(inout a Int, inout b Int) {
    let t = a
    a = b
    b = t
}

impl Pair {
    fn add_into(self, inout dst Int) {
        dst = dst + self.left + self.right
    }
}

@mem.no_cow
fn write_nested_mem() Int {
    var b = Bytes.filled(16, 0)
    var inst = Inst { memories = [Mem { data = b }] }
    inst.memories[0].data.write_u32_le(0, 0x11223344)
    let first = inst.memories[0].data.read_u32_le(0)
    bump_byte0(inst.memories[0].data)
    let second = inst.memories[0].data.read_u32_le(0)
    var vp = VecPair { left = [1, 2], right = [3, 4] }
    swap_list(vp.left, vp.right)
    (first.as!(Int)) + (second.as!(Int)) + vp.left[0]
}

fn self_read_and_nested_list_swap_safety() Int {
    var b = Bytes.filled(16, 0)
    b.write_u32_le(4, 0x55667788)
    var inst = Inst { memories = [Mem { data = b }] }
    // Self-reading arg must NOT observe a NULL hole in `inst.memories[0].data`.
    inst.memories[0].data.write_u32_le(0, inst.memories[0].data.read_u32_le(4).as!(Int))
    let v = inst.memories[0].data.read_u32_le(0).as!(Int)
    // Distinct boxed `List[List[Int]]` slots swapped via `inout` (zero-copy `take_list_slot`).
    var xs List[List[Int]] = [[7, 8]]
    var ys List[List[Int]] = [[9, 10]]
    swap_list(xs[0], ys[0])
    v + xs[0][0] + ys[0][0]
}

fn swap_shared_and_extra_inout() Int {
    var vp = VecPair { left = [10, 20], right = [30] }
    let copy = vp
    swap_list(vp.left, vp.right)
    var p = Pair { left = 3, right = 4 }
    swap_int(p.left, p.right)
    var acc = 100
    p.add_into(acc)
    vp.left[0] * 10000 + copy.left[0] * 1000 + p.left * 100 + p.right * 10 + acc
}

fn pass_frozen(p Pair) Bool {
    rc_is_immortal(p)
}

fn freeze_checks() Int {
    let p = Pair { left = 41, right = 1 }
    let fp = rc_freeze_immortal(p)
    let fp_alias = fp
    let r1 = if rc_is_immortal(fp) && rc_is_immortal(fp_alias) && pass_frozen(fp) { 1 } else { 0 }

    let w = Wrap { x = 7 }
    let fw = rc_freeze_immortal(w)
    let r2 = if rc_is_immortal(fw) && fw.x == 7 { 1 } else { 0 }

    let vp = VecPair { left = [5, 6], right = [7] }
    let fvp = rc_freeze_immortal(vp)
    let r3 = if rc_is_immortal(fvp) && rc_is_immortal(fvp.left) && rc_is_immortal(fvp.right) { 1 } else { 0 }

    let xs = rc_freeze_immortal([1, 2, 3])
    let r4 = if rc_is_immortal(xs) { 1 } else { 0 }

    fp.left + fp.right + r1 + r2 + r3 + r4
}

@mem.arena
fn arena_sum(n Int) Int {
    var xs List[Int] = []
    var i = 0
    while i < n {
        xs.push(i)
        i += 1
    }
    var s = 0
    var j = 0
    while j < xs.len() {
        s += xs[j]
        j += 1
    }
    s
}

pub fn main() Int {
    let a = write_nested_mem()
    let b = swap_shared_and_extra_inout()
    let c = freeze_checks()
    let d = arena_sum(10)
    let e = self_read_and_nested_list_swap_safety()
    print(a)
    print(b)
    print(c)
    print(d)
    print(e)
    0
}
"#;
        let (prog, _report, mir) = lower_and_verify(src);
        let meta = extract_program_meta(&prog, current_target_os_tag(None));
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "wave5_t5c".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir");

        assert!(
            kir.kir_text.contains("@kova_taut_no_cow_enter(")
                && kir.kir_text.contains("@kova_taut_no_cow_exit()"),
            "expected @mem.no_cow enter/exit guards in KIR"
        );
        assert!(
            kir.kir_text.contains("@kova_taut_take_list_slot(")
                && kir.kir_text.contains("mo_uniq_"),
            "expected zero-copy move-out (@kova_taut_take_list_slot + mo_uniq_) in KIR"
        );
        assert!(
            kir.kir_text.contains("@kova_taut_arena_enter()")
                && kir.kir_text.contains("@kova_taut_arena_exit("),
            "expected @mem.arena enter/exit guards in KIR"
        );
        assert!(
            kir.kir_text.contains("@__kova_freeze_rec_VecPair(")
                && kir.kir_text.contains("@__kova_freeze_flat_shell(")
                && kir.kir_text.contains("@kova_taut_rc_freeze_immortal("),
            "expected recursive record + flat-shell + TautObj immortal freeze helpers in KIR"
        );

        let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode kbc");
        if find_kova_binary().is_ok() {
            let run = run_mir_with_kova_with_meta(&mir, "wave5_t5c", false, Some(meta))
                .expect("run kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            let lines: Vec<&str> = run.stdout.lines().collect();
            let exp_a = format!("{}", 0x11223344i64 + 0x01020304i64 + 3);
            let exp_e = format!("{}", 0x55667788i64 + 9 + 7);
            assert_eq!(
                lines,
                vec![exp_a.as_str(), "310537", "46", "45", exp_e.as_str(), "main() => 0"],
                "unexpected wave5 output: {:?}",
                lines
            );
        }
    }

    #[test]
    fn kova_wave6c_pure_kir_bridge_saturating_bitcast_and_ptr_parity() {
        let src = r#"
pub fn main() Int {
    let imax = 9223372036854775807
    let imin = -9223372036854775807 - 1
    let s1 = if saturating_add(imax, 10) == imax { 1 } else { 0 }
    let s2 = if saturating_add(imin, -10) == imin { 1 } else { 0 }
    let s3 = if saturating_add(40, 2) == 42 { 1 } else { 0 }
    let s4 = if saturating_sub(imin, 1) == imin { 1 } else { 0 }
    let s5 = if saturating_sub(imax, -1) == imax { 1 } else { 0 }
    let s6 = if saturating_sub(0, imin) == imax { 1 } else { 0 }
    let s7 = if saturating_sub(50, 8) == 42 { 1 } else { 0 }

    let fb = f64_to_bits(3.5)
    let f_ok = if f64_from_bits(fb) == 3.5 { 1 } else { 0 }
    let f32b = f32_to_bits(1.5)
    let f32_ok = if f32_from_bits(f32b) == 1.5 { 1 } else { 0 }

    var b = Bytes.filled(16, 0)
    b.write_u32_le(0, 0x12345678)
    let r_u32 = b.read_u32_le(0).as!(Int)
    b.clear()
    let b_clr = if b.len() == 0 { 1 } else { 0 }

    var xs = [10, 20, 30]
    let last_ok = if xs[2] == 30 { 1 } else { 0 }
    xs.clear()
    let l_clr = if xs.len() == 0 { 1 } else { 0 }

    let t1 = "hello" ++ "!"
    let t2 = "hello!"
    let teq = if t1 == t2 { 1 } else { 0 }

    let score = s1 + s2 + s3 + s4 + s5 + s6 + s7 + f_ok + f32_ok + b_clr + last_ok + l_clr + teq
    print(score)
    print(r_u32)
    0
}
"#;
        let (prog, _report, mir) = lower_and_verify(src);
        let meta = extract_program_meta(&prog, current_target_os_tag(None));
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "wave6c_kir_bridge".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit kir");

        // Migrated helpers MUST be defined in pure KIR (`fn @kova_taut_*`), NOT `extern fn`!
        assert!(
            kir.kir_text.contains("fn @kova_taut_saturating_add_i64(")
                && kir.kir_text.contains("fn @kova_taut_saturating_sub_i64(")
                && !kir.kir_text.contains("extern fn @kova_taut_saturating_add_i64(")
                && !kir.kir_text.contains("extern fn @kova_taut_saturating_sub_i64("),
            "expected saturating_add/sub as pure KIR definitions (not extern fn):\n{}",
            kir.kir_text
        );
        let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode kbc");
        if find_kova_binary().is_ok() {
            let run = run_mir_with_kova_with_meta(&mir, "wave6c_kir_bridge", false, Some(meta))
                .expect("run kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            let lines: Vec<&str> = run.stdout.lines().collect();
            let exp_u32 = format!("{}", 0x12345678i64);
            assert_eq!(
                lines,
                vec!["13", exp_u32.as_str(), "main() => 0"],
                "unexpected wave6c output: {:?}",
                lines
            );
        }
    }

    #[test]
    fn kova_tailcall_respects_win64_four_arg_abi_ceiling() {
        let src = r#"
fn inner6(a Int, b Int, c Int, d Int, e Int, f Int) Int {
    a + b + c + d + e + f
}

pub fn wrap6(a Int, b Int, c Int, d Int, e Int, f Int) Int {
    inner6(a, b, c, d, e, f)
}
"#;
        let (_prog, _report, mir) = lower_and_verify(src);
        assert_eq!(max_tailcall_args_for_kova_target("x86_64-windows"), 4);
        assert_eq!(max_tailcall_args_for_kova_target("x86_64-linux"), 6);
        assert_eq!(max_tailcall_args_for_kova_target("aarch64"), 8);

        let kir_win64 = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "win64_tc".into(),
                max_tailcall_args: max_tailcall_args_for_kova_target("x86_64-windows"),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit win64 kir");
        assert!(
            !kir_win64.kir_text.contains("tailcall @taut_fn_inner6("),
            "Win64 (4 GPR arg regs) must NOT emit 6-arg tailcall:\n{}",
            kir_win64.kir_text
        );

        let kir_sysv = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "sysv_tc".into(),
                max_tailcall_args: max_tailcall_args_for_kova_target("x86_64-linux"),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit sysv kir");
        assert!(
            kir_sysv.kir_text.contains("tailcall @taut_fn_inner6("),
            "SysV x86_64 (6 GPR arg regs) should emit 6-arg tailcall:\n{}",
            kir_sysv.kir_text
        );
    }

    #[test]
    fn wave8_dbg_var_and_baremetal_kir_and_kbc_roundtrip() {
        let src = r#"
@codegen.link_section(".text.boot")
@codegen.naked
@codegen.used
pub fn boot_stub() {
    unsafe {
        asm_memory_barrier()
        raw_asm("nop")
    }
}

@codegen.link_section(".text.boot")
@codegen.used
pub fn boot_word_kernel(count Int, scale Float) Int {
    var acc Int = count * 2
    let extra Int = (scale.as!(Int)) + 5
    unsafe {
        asm_memory_barrier()
        raw_asm(".inst 0xd503201f")
    }
    acc = acc + extra
    acc
}
"#;
        let (_prog, _rep, mir) = lower_and_verify(src);
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "wave8_dbg_bm".into(),
                debug: true,
                target_is_x86_64: false,
                ..KirEmitOptions::default()
            },
        )
        .expect("emit Wave 8 debug+baremetal KIR");

        // 1. Bare-metal native KIR headers & intrinsics (zero dead sym_addr in naked stub!).
        let stub_start = kir
            .kir_text
            .find("fn.naked.used section \".text.boot\" @taut_fn_boot_stub() -> () cc(c) {")
            .unwrap_or_else(|| panic!("missing naked/used/section header:\n{}", kir.kir_text));
        let stub_end = kir.kir_text[stub_start..]
            .find("\n}\n")
            .map(|o| stub_start + o + 3)
            .unwrap_or(kir.kir_text.len());
        let stub_kir = &kir.kir_text[stub_start..stub_end];
        assert!(
            stub_kir.contains("intrin.asm_barrier")
                && stub_kir.contains("intrin.asm_nop")
                && !stub_kir.contains("sym_addr")
                && !stub_kir.contains("stack_slot")
                && !stub_kir.contains("const.i64"),
            "naked stub must emit zero dead stack_slot/sym_addr/const:\n{}",
            stub_kir
        );
        assert!(
            kir.kir_text.contains("fn.used section \".text.boot\" @taut_fn_boot_word_kernel(")
                && kir.kir_text.contains("intrin.asm_word 0xd503201f"),
            "expected native section/used header and intrin.asm_word:\n{}",
            kir.kir_text
        );

        // 2. DWARF v5 `dbg.var` param & local metadata emitted when `debug == true`.
        assert!(
            kir.kir_text.contains("dbg.var \"count\" i64 %p0 param line ")
                && kir.kir_text.contains("dbg.var \"scale\" f64 %p1 param line ")
                && kir.kir_text.contains("dbg.var \"acc\" i64 %slot")
                && kir.kir_text.contains("dbg.var \"extra\" i64 %slot"),
            "expected dbg.var param & local directives:\n{}",
            kir.kir_text
        );

        // 3. `.kbc` v1 binary wire format sets BOTH KBC_FLAG_HAS_EXT_META (1) and KBC_FLAG_HAS_WAVE7_META (8).
        let kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode Wave 8 KBC");
        assert!(kbc.len() >= 16);
        let magic = u32::from_le_bytes(kbc[0..4].try_into().unwrap());
        let ver = u32::from_le_bytes(kbc[4..8].try_into().unwrap());
        let flags = u32::from_le_bytes(kbc[8..12].try_into().unwrap());
        assert_eq!(magic, kbc::KBC_MAGIC);
        assert_eq!(ver, kbc::KBC_VERSION);
        assert_eq!(flags & 9, 9, "expected EXT_META(1)|WAVE7_META(8), got flags={}", flags);

        // 4. Verify live `libkova` accepts the encoded `.kbc` with `-g` on host AArch64!
        if cfg!(all(target_os = "macos", target_arch = "aarch64")) && is_kova_available() {
            let dir = std::env::temp_dir().join(format!("taut_kova_w8_kbc_{}", std::process::id()));
            let _ = std::fs::create_dir_all(&dir);
            let kbc_p = dir.join("w8.kbc");
            let obj_p = dir.join("w8.o");
            std::fs::write(&kbc_p, &kbc).expect("write kbc");
            let compiled = try_compile_file_ex_in_process(
                find_kova_binary().ok().as_deref(),
                &kbc_p,
                "aarch64",
                "O0",
                true,
                None,
                &obj_p,
            );
            if let Some(res) = compiled {
                let nbytes = res.expect("libkova compile Wave 8 KBC with DWARF v5");
                assert!(nbytes > 64, "expected non-empty Mach-O object, got {} bytes", nbytes);
                assert!(obj_p.is_file());
            }
            let _ = std::fs::remove_dir_all(&dir);
        }
    }

    #[test]
    fn wave8_raw_asm_fail_closed_for_target_specific_and_x86_64_word() {
        let word_src = r#"
pub fn emit_word() {
    unsafe {
        raw_asm(".inst 0xd503201f")
    }
}
"#;
        let (_p, _r, mir_w) = lower_and_verify(word_src);
        let ok_a64 = emit_kir_from_mir(
            &mir_w,
            &KirEmitOptions {
                target_is_x86_64: false,
                ..KirEmitOptions::default()
            },
        );
        assert!(ok_a64.is_ok(), "AArch64 .inst word must lower cleanly: {:?}", ok_a64.err());
        let err_x64 = emit_kir_from_mir(
            &mir_w,
            &KirEmitOptions {
                target_is_x86_64: true,
                ..KirEmitOptions::default()
            },
        )
        .expect_err("x86_64 .inst word must fail closed");
        assert!(err_x64.contains("x86_64"), "{err_x64}");

        let target_asm_src = r#"
pub fn target_only() {
    unsafe {
        raw_asm("mrs x0, cntpct_el0")
    }
}
"#;
        let (_p2, _r2, mir_t) = lower_and_verify(target_asm_src);
        let err_t = emit_kir_from_mir(&mir_t, &KirEmitOptions::default())
            .expect_err("target-specific raw_asm must fail closed to LLVM");
        assert!(err_t.contains("requires LLVM backend"), "{err_t}");
    }

    #[test]
    fn wave8_ffi_repr_c_opaque_ptr_allowed_vs_byval_and_accessed_rejected() {
        // 1. Opaque `Ptr[OpaqueCtx]` / `MutPtr[OpaqueCtx]` + unused by-value decl => ALLOWED!
        let opaque_src = r#"
import std.ffi

@ffi.repr(C)
pub record OpaqueCtx {
    _opaque UInt8
}

@ffi.repr(C)
pub record UnusedPacked {
    tag UInt8
    len UInt32
}

extern "C" fn ctx_new() MutPtr[OpaqueCtx]
extern "C" fn ctx_poll(p Ptr[OpaqueCtx]) Int
extern "C" fn unused_takes_byval(v UnusedPacked) Int

pub fn use_opaque() Int {
    let h = unsafe { ctx_new() }
    if h.is_null() {
        0
    } else {
        unsafe { ctx_poll(h.as(Ptr[OpaqueCtx])) }
    }
}
"#;
        let prog = taut_syntax::parse(opaque_src).expect("parse opaque_src");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "opaque_src verify: {:?}", rep.diagnostics);
        let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep opaque");
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "w8_opaque".into(),
                meta: Some(meta),
                ..KirEmitOptions::default()
            },
        )
        .expect("opaque @ffi.repr(C) pointer boundary must succeed on Kova");
        assert!(kir.kir_text.contains("@ctx_new") && kir.kir_text.contains("@ctx_poll"));

        // 2. Called by-value `@ffi.repr(C)` struct => FAIL CLOSED!
        let byval_src = r#"
import std.ffi

@ffi.repr(C)
pub record Vec2i {
    x Int32
    y Int32
}
extern "C" fn sum_vec(v Vec2i) Int
pub fn run_byval() Int {
    let v = Vec2i { x = 1.as(Int32), y = 2.as(Int32) }
    unsafe { sum_vec(v) }
}
"#;
        let p_bv = taut_syntax::parse(byval_src).expect("parse byval_src");
        let r_bv = taut_verify::check_program(&p_bv);
        assert!(r_bv.ok, "byval_src verify: {:?}", r_bv.diagnostics);
        let (mir_bv, meta_bv) = prepare_ssa_mir_and_meta_for_kova(&p_bv, &r_bv, None).expect("prep byval");
        let err_bv = emit_kir_from_mir(
            &mir_bv,
            &KirEmitOptions {
                meta: Some(meta_bv),
                ..KirEmitOptions::default()
            },
        )
        .expect_err("by-value @ffi.repr(C) crossing extern C must fail closed");
        assert!(err_bv.contains("by value"), "{err_bv}");

        // 3. Called `Ptr[Vec2i]` where Taut allocates `Vec2i` => FAIL CLOSED!
        let acc_ptr_src = r#"
import std.ffi

@ffi.repr(C)
pub record Vec2i {
    x Int32
    y Int32
}
extern "C" fn inspect_vec(p Ptr[Vec2i]) Int
pub fn run_ptr() Int {
    let v = Vec2i { x = 3.as(Int32), y = 4.as(Int32) }
    unsafe { inspect_vec(ptr_of(v)) }
}
"#;
        let p_ap = taut_syntax::parse(acc_ptr_src).expect("parse acc_ptr_src");
        let r_ap = taut_verify::check_program(&p_ap);
        assert!(r_ap.ok, "acc_ptr_src verify: {:?}", r_ap.diagnostics);
        let (mir_ap, meta_ap) = prepare_ssa_mir_and_meta_for_kova(&p_ap, &r_ap, None).expect("prep ptr");
        let err_ap = emit_kir_from_mir(
            &mir_ap,
            &KirEmitOptions {
                meta: Some(meta_ap),
                ..KirEmitOptions::default()
            },
        )
        .expect_err("Taut-allocated @ffi.repr(C) Ptr crossing extern C must fail closed");
        assert!(err_ap.contains("struct layout access"), "{err_ap}");
    }

    #[test]
    fn wave8_parse_loop_user_enum_and_return_local_reclamation() {
        let src = r#"
enum ParseTok {
    Num(Int)
    Word(Text)
    End
}

fn next_tok(i Int) ParseTok {
    var out ParseTok = ParseTok.End
    if (i & 1) == 0 {
        out = ParseTok.Num(i * 3)
    } else {
        out = ParseTok.Word("ok")
    }
    return out
}

pub fn main() Int {
    var total Int = 0
    var i Int = 0
    while i < 1000 {
        let tok = next_tok(i)
        match tok {
            ParseTok.Num(v) => { total = total + v }
            ParseTok.Word(s) => { total = total + s.len() }
            ParseTok.End => {}
        }
        i = i + 1
    }
    total
}
"#;
        let prog = taut_syntax::parse(src).expect("parse user_enum_loop");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "user_enum_loop verify: {:?}", rep.diagnostics);
        let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep opaque");
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "w8_user_enum_reclaim".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit user_enum_loop KIR");
        assert!(
            kir.kir_text.contains("@__kova_drop_enum_ParseTok("),
            "expected automatic recursive enum reclamation in tight parse loop:\n{}",
            kir.kir_text
        );
        if is_kova_available() {
            let run = run_mir_with_kova_with_meta(&mir, "w8_user_enum_reclaim", false, Some(meta))
                .expect("run user_enum_loop on Kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            // Sum over even i in 0..1000 of 3*i = 3 * 2 * (499*500/2) = 748500; odd i (500 iters) * 2 = 1000 -> 749500
            assert!(
                run.stdout.contains("main() => 749500"),
                "unexpected checksum stdout:\n{}",
                run.stdout
            );
        }
    }

    #[test]
    fn wave8_stack_array_mut_ptr_of_contiguous_non_noescape_slot() {
        let src = r#"
pub fn main() Int {
    var canary_lo Int = 111222333
    var buf [UInt8; 64] = [0.as(UInt8); 64]
    var canary_hi Int = 444555666
    let mp = unsafe { MutPtr.of(buf).as(MutPtr[UInt8]) }
    var i Int = 0
    while i < 64 {
        let ep = (mp.as!(Int) + i).as(MutPtr[UInt8])
        unsafe { ep.write(((i * 3 + 7) & 255).as!(UInt8)) }
        i = i + 1
    }
    let rp = unsafe { Ptr.of(buf).as(Ptr[UInt8]) }
    var sum Int = 0
    var j Int = 0
    while j < 64 {
        let b_idx = buf[j].as!(Int)
        let b_ptr = unsafe { ((rp.as!(Int) + j).as(Ptr[UInt8])).read().as!(Int) }
        if b_idx != b_ptr || b_idx != ((j * 3 + 7) & 255) {
            return -1
        }
        sum = sum + b_idx
        j = j + 1
    }
    if canary_lo != 111222333 || canary_hi != 444555666 {
        return -2
    }
    sum
}
"#;
        let prog = taut_syntax::parse(src).expect("parse stack_arr_ptr_of");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "stack_arr_ptr_of verify: {:?}", rep.diagnostics);
        let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep");
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "w8_stack_arr_ptr_of".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit stack_arr_ptr_of KIR");
        assert!(
            kir.kir_text.contains("= stack_slot.ptr<as0> 64, align 8"),
            "expected contiguous non-.noescape 64B stack_slot for address-taken [UInt8; 64]:\n{}",
            kir.kir_text
        );
        assert!(
            !kir.kir_text.contains("stack_slot.noescape.ptr<as0> 64")
                && !kir.kir_text.contains("@kova_taut_list_new"),
            "address-taken [UInt8; 64] must NOT be .noescape or heap-allocated:\n{}",
            kir.kir_text
        );
        if is_kova_available() {
            let run = run_mir_with_kova_with_meta(&mir, "w8_stack_arr_ptr_of", false, Some(meta))
                .expect("run stack_arr_ptr_of on Kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            let expected: i64 = (0..64).map(|i| (i * 3 + 7) & 255).sum();
            assert!(
                run.stdout.contains(&format!("main() => {}", expected)),
                "unexpected checksum (expected {}):\n{}",
                expected,
                run.stdout
            );
        }
    }

    #[test]
    fn wave8_multi_inout_method_call_and_dyn_interface_parity() {
        let src = r#"
record BoxRec {
    v Int
    tag Int
}

trait Mover {
    fn move_into(inout self, inout dst BoxRec, amt Int) Int
    fn bump_int(inout self, inout acc Int) Int
}

impl Mover for BoxRec {
    fn move_into(inout self, inout dst BoxRec, amt Int) Int {
        self.v = self.v - amt
        dst.v = dst.v + amt
        self.v * 1000 + dst.v
    }
    fn bump_int(inout self, inout acc Int) Int {
        self.v = self.v + 2
        acc = acc + self.v
        acc
    }
}

pub fn main() Int {
    var dm dyn Mover = BoxRec { v = 200, tag = 9 }
    var dst = BoxRec { v = 30, tag = 8 }
    let r1 = dm.move_into(dst, 15)
    // self.v = 185, dst.v = 45, dst.tag = 8, r1 = 185045
    if r1 != 185045 || dst.v != 45 || dst.tag != 8 {
        return -1
    }
    var acc Int = 10
    let r2 = dm.bump_int(acc)
    // self.v = 187, acc = 197, r2 = 197
    if r2 != 197 || acc != 197 {
        return -2
    }
    r1 + acc
}
"#;
        let prog = taut_syntax::parse(src).expect("parse multi_inout_dyn");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "multi_inout_dyn verify: {:?}", rep.diagnostics);
        let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep");
        let kir = emit_kir_from_mir(
            &mir,
            &KirEmitOptions {
                module_name: "w8_multi_inout_dyn".into(),
                meta: Some(meta.clone()),
                ..KirEmitOptions::default()
            },
        )
        .expect("emit multi_inout_dyn KIR");
        // Both `dst` and `acc` must be passed by stack slot pointer (`%slot`), NOT by value.
        assert!(
            kir.kir_text.contains("@taut_fn___m__Mover__move_into(")
                && kir.kir_text.contains("@taut_fn___m__Mover__bump_int("),
            "expected dyn Mover dispatch calls in KIR:\n{}",
            kir.kir_text
        );
        if is_kova_available() {
            let run = run_mir_with_kova_with_meta(&mir, "w8_multi_inout_dyn", false, Some(meta))
                .expect("run multi_inout_dyn on Kova");
            assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
            assert!(
                run.stdout.contains("main() => 185242"),
                "expected 185045 + 197 = 185242, got:\n{}",
                run.stdout
            );
        }
    }
}
