//! Shared backend-agnostic lowering passes, canonical ABI layouts, overflow RC bitmaps,
//! and unified ownership/POD plans for Taut.
//!
//! Consumed identically by Cranelift JIT (`taut-codegen`), LLVM AOT (`taut-llvm`),
//! and LLVM WASM32 (`taut-llvm::wasm_llvm`), keeping zero dependency on Cranelift,
//! LLVM, or GPU shader compilers (`naga`).

pub mod async_cfg;
pub mod common;
pub mod coverage;
pub mod kova_prep;
pub mod layout;
pub mod linear_graph;
pub mod lower_interfaces;
pub mod ownership;

pub use common::*;
pub use layout::{
    EnumVariantLayout, FieldLayout, FnMeta, LayoutTable, RcBitmap, RecordLayout,
};
pub use ownership::OwnershipPlan;

#[cfg(test)]
mod tests {
    use super::*;
    use taut_mir::{MirProofHints, MirValue, eval_mir_fn, lower_program_to_ssa_mir, verify_mir_program};

    #[test]
    fn wave5_lower_nested_inout_projection_and_rc_freeze_syscalls() {
        let freeze_spec = lookup_core_syscall("rc_freeze_immortal").expect("rc_freeze_immortal spec");
        assert_eq!(freeze_spec.c_symbol, "taut_rc_freeze_immortal");
        assert_eq!(freeze_spec.arity, 1);
        assert!(freeze_spec.returns_rc);

        let check_spec = lookup_core_syscall("rc_is_immortal").expect("rc_is_immortal spec");
        assert_eq!(check_spec.c_symbol, "taut_rc_is_immortal");
        assert_eq!(check_spec.arity, 1);
        assert!(!check_spec.returns_rc);

        let src = r#"
pub record Mem {
    data Bytes
}

pub record Inst {
    memories List[Mem]
}

pub record Pair {
    left  Int
    right Int
}

pub fn swap[T](inout a T, inout b T) {
    let t = a
    a = b
    b = t
}

pub fn bump(inout b Bytes) {
    b.write_u32_le(0, 99)
}

pub fn run_test() Int {
    var p = Pair { left = 11, right = 22 }
    let copy = p
    swap(p.left, p.right)

    var inst = Inst { memories = [Mem { data = Bytes.filled(8, 0) }] }
    inst.memories[0].data.write_u32_le(0, 7)
    let v1 = inst.memories[0].data.read_u32_le(0)
    bump(inst.memories[0].data)
    let v2 = inst.memories[0].data.read_u32_le(0)

    p.left * 1000 + copy.left * 100 + v1 * 10 + v2
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let lowered = lower_interfaces::prepare_program_for_codegen(&prog)
            .expect("prepare_program_for_codegen")
            .program;
        let mir = lower_program_to_ssa_mir(&lowered, &MirProofHints::default());
        verify_mir_program(&mir).expect("lowered nested inout MIR must pass static verifier");
        let res = eval_mir_fn(&mir, "run_test", &[]).expect("eval lowered nested inout program");
        assert_eq!(res, MirValue::Int(22 * 1000 + 11 * 100 + 7 * 10 + 99));
    }
}
