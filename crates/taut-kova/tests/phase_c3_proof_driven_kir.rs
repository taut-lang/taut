//! Phase C Part 3 tests: Proof-Driven Kova KIR Optimizations (`assume.precond` + KBC v1 + DEF-145 guards).

use taut_kova::{
    KirEmitOptions, KovaBuildOptions, KovaOutputKind, compile_mir_with_kova,
    emit_kir_from_mir, encode_kir_text_to_kbc, find_kova_binary, find_libkova_path,
    prepare_ssa_mir_and_meta_for_kova, try_compile_file_in_process,
};

fn verify_and_prepare(src: &str) -> (taut_mir::MirProgram, taut_kova::prep::KovaProgramMeta) {
    let prog = taut_syntax::parse(src).expect("parse Taut");
    let report = taut_verify::check_program(&prog);
    assert!(
        report.ok,
        "verification failed: {:?}",
        report.diagnostics
    );
    prepare_ssa_mir_and_meta_for_kova(&prog, &report, None).expect("prepare Kova MIR + meta")
}

#[test]
fn phase_c3_emits_precond_assumes_encodes_kbc_and_folds_dead_branches() {
    let src = r#"
pub alias Percent = Int where 0 <= self && self <= 100
pub alias NonZero = Int where self != 0

pure fn clamped_eval(p Percent, d NonZero, k Int) Int
    requires k >= 10 && k <= 50
{
    let guard = if p < 0 { 999999 } else if k > 100 { 888888 } else { p + k }
    guard + (1000 / d)
}

pub fn main() Int {
    clamped_eval(42, 5, 20)
}
"#;
    let (mir, meta) = verify_and_prepare(src);
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "phase_c3_precond".into(),
            checked_overflow: true,
            rename_main_for_c_entry: true,
            root_fns: Some(vec!["main".into()]),
            meta: Some(meta.clone()),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR");

    // 1. Verify `assume.precond` emitted for `Percent` (2 bounds), `NonZero` (1 != 0), and `k` (2 bounds) = 5.
    assert!(
        kir.precond_assumes >= 5,
        "expected >= 5 `assume.precond` instructions, got {}:\n{}",
        kir.precond_assumes,
        kir.kir_text
    );
    assert!(
        kir.kir_text.contains("assume.precond %__pre_ge_"),
        "missing lower-bound assume.precond:\n{}",
        kir.kir_text
    );
    assert!(
        kir.kir_text.contains("assume.precond %__pre_le_"),
        "missing upper-bound assume.precond:\n{}",
        kir.kir_text
    );
    assert!(
        kir.kir_text.contains("assume.precond %__pre_ne_"),
        "missing nonzero assume.precond:\n{}",
        kir.kir_text
    );

    // 2. Verify KBC v1 binary encoder handles `OP_ASSUME` + `FLAG_PRECOND` cleanly and matches text KIR bit-for-bit.
    let kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode .kbc with assume.precond");
    assert!(kbc.len() >= 16 && &kbc[0..4] == b"KBC\0");

    let kova_bin = find_kova_binary().ok();
    if find_libkova_path(kova_bin.as_deref()).is_some() {
        let pid = std::process::id();
        let tmp_kir = std::env::temp_dir().join(format!("taut_c3_{}.kir", pid));
        let tmp_kbc = std::env::temp_dir().join(format!("taut_c3_{}.kbc", pid));
        let out_kir = std::env::temp_dir().join(format!("taut_c3_kir_{}.o", pid));
        let out_kbc = std::env::temp_dir().join(format!("taut_c3_kbc_{}.o", pid));
        std::fs::write(&tmp_kir, &kir.kir_text).expect("write kir");
        std::fs::write(&tmp_kbc, &kbc).expect("write kbc");

        let n1 = try_compile_file_in_process(kova_bin.as_deref(), &tmp_kir, "aarch64", "O2", &out_kir)
            .expect("libkova")
            .expect("compile .kir");
        let n2 = try_compile_file_in_process(kova_bin.as_deref(), &tmp_kbc, "aarch64", "O2", &out_kbc)
            .expect("libkova")
            .expect("compile .kbc");
        assert_eq!(n1, n2);
        assert_eq!(
            std::fs::read(&out_kir).expect("read kir obj"),
            std::fs::read(&out_kbc).expect("read kbc obj"),
            "KBC and KIR containing assume.precond must compile to bit-identical object code"
        );
        let _ = std::fs::remove_file(&tmp_kir);
        let _ = std::fs::remove_file(&tmp_kbc);
        let _ = std::fs::remove_file(&out_kir);
        let _ = std::fs::remove_file(&out_kbc);
    }

    // 3. Verify real `kova opt -O2` consumes `assume.precond` and folds the impossible `999999` / `888888` dead branches!
    if let Some(bin) = &kova_bin {
        let pid = std::process::id();
        let tmp_kir = std::env::temp_dir().join(format!("taut_c3_opt_{}.kir", pid));
        std::fs::write(&tmp_kir, &kir.kir_text).expect("write kir");
        let opt_out = std::process::Command::new(bin)
            .args(["opt", tmp_kir.to_str().unwrap(), "-O2"])
            .output()
            .expect("run kova opt");
        let _ = std::fs::remove_file(&tmp_kir);
        assert!(
            opt_out.status.success(),
            "kova opt failed: {}",
            String::from_utf8_lossy(&opt_out.stderr)
        );
        let opt_kir = String::from_utf8_lossy(&opt_out.stdout);
        assert!(
            !opt_kir.contains("999999") && !opt_kir.contains("888888"),
            "expected Kova VRP/DomProp to fold dead branches proven impossible by `assume.precond`:\n{}",
            opt_kir
        );

        // 4. Live execution check at `-O2` (`42 + 20 + 200 = 262`)
        let out_bin = std::env::temp_dir().join(format!(
            "taut_c3_exec_{}{}",
            pid,
            if cfg!(windows) { ".exe" } else { "" }
        ));
        let build = compile_mir_with_kova(
            &mir,
            &out_bin,
            &KovaBuildOptions {
                module_name: "phase_c3_exec".into(),
                opt_level: "O2".into(),
                checked_overflow: true,
                output_kind: KovaOutputKind::Executable,
                print_return_value: true,
                force_run_stats_main: true,
                meta: Some(meta),
                ..Default::default()
            },
        )
        .expect("build executable with Kova -O2");
        assert!(build.binary_bytes > 0);
        let run = std::process::Command::new(&out_bin).output().expect("exec");
        let _ = std::fs::remove_file(&out_bin);
        assert!(run.status.success(), "stderr: {}", String::from_utf8_lossy(&run.stderr));
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(stdout.contains("main() => 262"), "unexpected stdout: {}", stdout);
    }
}

#[test]
fn phase_c3_def145_negative_controls_forbid_unsound_precond_assumes() {
    let src = r#"
import std.ffi

@ffi.export
pub fn ffi_entry(x Int) Int
    requires x >= 0 && x <= 10
{
    if x < 0 { 111 } else { x }
}

unsafe fn unsafe_entry(x Int) Int
    requires x >= 0 && x <= 10
{
    if x < 0 { 222 } else { x }
}

pure fn u64_unbounded_hi(u UInt64) Int
    requires u >= 10u64
{
    if u >= 10u64 { 1 } else { 0 }
}

pub pure fn pub_helper(x Int) Int
    requires x >= 0 && x <= 10
{
    if x < 0 { 333 } else { x }
}

pub fn main() Int {
    let hi UInt64 = 9223372036854775813u64
    let a = u64_unbounded_hi(hi)
    let u = unsafe { unsafe_entry(4) }
    let b = ffi_entry(3) + u + pub_helper(5)
    a * 100 + b
}
"#;
    let (mir, meta) = verify_and_prepare(src);

    // 1. Default executable mode: ONLY `pub_helper` (2 assumes) gets `assume.precond`!
    //    `ffi_entry` (@ffi.export), `unsafe_entry` (`unsafe fn`), and `u64_unbounded_hi` (UInt64 without `<= i64::MAX`)
    //    MUST NOT emit any `assume.precond`!
    assert!(
        !meta.fn_entry_param_ranges.contains_key("ffi_entry"),
        "@ffi.export must never trust entry contracts"
    );
    assert!(
        !meta.fn_entry_param_ranges.contains_key("unsafe_entry"),
        "unsafe fn must never trust entry contracts"
    );
    assert!(
        !meta.fn_entry_param_ranges.contains_key("u64_unbounded_hi"),
        "UInt64 without explicit <= i64::MAX upper bound must never emit signed assume.precond (DEF-145)"
    );
    assert!(
        meta.fn_entry_param_ranges.contains_key("pub_helper"),
        "verified pub_helper should extract entry range"
    );

    // 2. `--lib` export mode (`lib_export_mode = true`) MUST ALSO suppress `pub fn` entry contracts!
    let kir_lib = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "phase_c3_lib".into(),
            checked_overflow: true,
            rename_main_for_c_entry: true,
            root_fns: Some(vec!["main".into()]),
            meta: Some(meta.clone()),
            lib_export_mode: true,
            ..KirEmitOptions::default()
        },
    )
    .expect("emit lib KIR");
    assert_eq!(
        kir_lib.precond_assumes, 0,
        "lib_export_mode must suppress pub fn entry assumes:\n{}",
        kir_lib.kir_text
    );

    // 3. Live execution on `UInt64 = 2^63 + 5` at `-O2` MUST return `1 * 100 + 3 + 4 + 5 = 112`!
    if find_kova_binary().is_ok() {
        let pid = std::process::id();
        let out_bin = std::env::temp_dir().join(format!(
            "taut_c3_u64_{}{}",
            pid,
            if cfg!(windows) { ".exe" } else { "" }
        ));
        compile_mir_with_kova(
            &mir,
            &out_bin,
            &KovaBuildOptions {
                module_name: "phase_c3_u64".into(),
                opt_level: "O2".into(),
                checked_overflow: true,
                output_kind: KovaOutputKind::Executable,
                print_return_value: true,
                force_run_stats_main: true,
                meta: Some(meta),
                ..Default::default()
            },
        )
        .expect("build u64 high-bit test");
        let run = std::process::Command::new(&out_bin).output().expect("exec u64");
        let _ = std::fs::remove_file(&out_bin);
        assert!(run.status.success(), "stderr: {}", String::from_utf8_lossy(&run.stderr));
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(stdout.contains("main() => 112"), "unexpected stdout: {}", stdout);
    }
}
