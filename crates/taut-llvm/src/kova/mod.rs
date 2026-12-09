//! Kova Backend Bridge (`taut-mir` -> Kova KIR v0.1 -> `kova` Native/Cross/Wasm Codegen).
//!
//! Keeps Kova 100% language-agnostic by targeting only Kova's universal Ring 1 KIR text format
//! (`extern fn`, Block-Parameter SSA, explicit `.nsw`/`.ovf` arithmetic, `stack_slot`, `tailcall`).

pub mod driver;
pub mod lower;

pub use driver::{
    KovaBuildArtifact, KovaBuildOptions, KovaOutputKind, KovaRunResult, KovaTarget,
    compile_mir_with_kova, find_kova_binary, map_target_to_kova, prepare_ssa_mir_for_kova,
    run_mir_with_kova,
};
pub use lower::{KirEmitOptions, KirModuleOutput, emit_kir_from_mir};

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
        assert!(kir.kir_text.contains("tailcall @sum_tail("), "expected tailcall:\n{}", kir.kir_text);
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
    fn kova_kir_fails_closed_on_unsupported_float() {
        let src = r#"
pub fn fadd(a Float, b Float) Float {
    a + b
}
"#;
        let (_prog, _report, mir) = lower_and_verify(src);
        let err = emit_kir_from_mir(&mir, &KirEmitOptions::default())
            .expect_err("Float must fail closed on KIR v0.1");
        assert!(err.contains("Float"), "unexpected err: {}", err);
    }
}
