//! Shared backend-agnostic lowering passes, canonical ABI layouts, overflow RC bitmaps,
//! and unified ownership/POD plans for Taut.
//!
//! Consumed identically by Cranelift JIT (`taut-codegen`), LLVM AOT (`taut-llvm`),
//! and LLVM WASM32 (`taut-llvm::wasm_llvm`), keeping zero dependency on Cranelift,
//! LLVM, or GPU shader compilers (`naga`).

pub mod async_cfg;
pub mod common;
pub mod coverage;
pub mod gpu_bridge;
pub mod gpu_bundle_json;
pub mod kova_prep;
pub mod layout;
pub mod linear_graph;
pub mod lower_interfaces;
pub mod mir_prep;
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

    #[test]
    fn def58_distinct_const_field_index_call_tuple_and_alias_raw_erasure() {
        let src = r#"
@derive(Eq, Ord)
pub type HeaderTypeId = Int

pub alias AliasHeaderId = HeaderTypeId

pub type PairId = (Int, Int)

pub const NO_HEADER_TYPE HeaderTypeId = HeaderTypeId.new(-1)
pub const ALIAS_HEADER AliasHeaderId = HeaderTypeId.new(3)

impl HeaderTypeId {
    pub pure fn is_none(self) Bool {
        self.raw() < 0
    }
    pub pure fn bumped(self) Int {
        self.raw() + 10
    }
}

pub record Slot {
    id HeaderTypeId
}

pub pure fn make_id(v Int) HeaderTypeId {
    HeaderTypeId.new(v)
}

pub pure fn pass_int(v Int) Int {
    v * 2
}

pub fn run_def58() Int {
    let c_raw = NO_HEADER_TYPE.raw()
    let c_arg = pass_int(NO_HEADER_TYPE.raw())
    let c_method = if NO_HEADER_TYPE.is_none() { NO_HEADER_TYPE.bumped() } else { 0 }
    let ctor_raw = HeaderTypeId.new(5).raw()
    let alias_raw = ALIAS_HEADER.raw()
    let s = Slot { id = HeaderTypeId.new(7) }
    let field_raw = s.id.raw()
    let xs = [NO_HEADER_TYPE, HeaderTypeId.new(11)]
    let list_idx_raw = xs[1].raw()
    let arr = [HeaderTypeId.new(13), NO_HEADER_TYPE]
    let arr_idx_raw = arr[0].raw()
    let call_raw = make_id(17).raw()
    let pair = (NO_HEADER_TYPE, 19)
    let tup_idx_raw = pair.0.raw()
    let (da, _) = (HeaderTypeId.new(23), 0)
    let destruct_raw = da.raw()
    let pid = PairId.new((29, 31))
    let tuple_distinct_raw = pid.raw().0 + pid.raw().1
    let eq_bonus = if NO_HEADER_TYPE == HeaderTypeId.new(-1) { 1 } else { 0 }
    c_raw + c_arg + c_method + ctor_raw + alias_raw + field_raw + list_idx_raw + arr_idx_raw + call_raw + tup_idx_raw + destruct_raw + tuple_distinct_raw + eq_bonus
}
"#;
        let prog = taut_syntax::parse(src).expect("parse def58");
        let lowered = lower_interfaces::prepare_program_for_codegen(&prog)
            .expect("prepare_program_for_codegen")
            .program;
        let lingering = lower_interfaces::find_lingering_distinct_raw_calls(
            &lowered,
            &std::collections::BTreeSet::new(),
        );
        assert!(
            lingering.is_empty(),
            "DEF-58: expected 0 lingering `.raw()` calls after Pass 4.4, found: {:?}",
            lingering
        );
        let mir = lower_program_to_ssa_mir(&lowered, &MirProofHints::default());
        verify_mir_program(&mir).expect("lowered DEF-58 MIR must pass static verifier");
        let res = eval_mir_fn(&mir, "run_def58", &[]).expect("eval lowered DEF-58 program");
        // (-1) + (-2) + 9 + 5 + 3 + 7 + 11 + 13 + 17 + (-1) + 23 + (29 + 31) + 1 = 145
        assert_eq!(res, MirValue::Int(145));
    }

    #[test]
    fn r30_generic_alias_refinement_try_cast_collects_inner_predicates() {
        let src = r#"
pub alias Id[T] = T
pub alias Positive = Int where self > 0

pub fn check_cast(x Int) Int {
    match x.as?(Id[Positive]) {
        Some(v) => v,
        None => -999,
    }
}

pub fn run_test() Int {
    let bad = check_cast(-1)
    let ok = check_cast(7)
    bad * 10 + ok
}
"#;
        let prog = taut_syntax::parse(src).expect("parse r30 cast");
        let lowered = lower_interfaces::prepare_program_for_codegen(&prog)
            .expect("prepare_program_for_codegen")
            .program;
        let mir = lower_program_to_ssa_mir(&lowered, &MirProofHints::default());
        verify_mir_program(&mir).expect("lowered r30 cast MIR must pass verifier");
        let res = eval_mir_fn(&mir, "run_test", &[]).expect("eval r30 cast");
        // (-1) as? Id[Positive] MUST fail at runtime (-999), while 7 MUST succeed (7)!
        assert_eq!(res, MirValue::Int(-999 * 10 + 7));
    }
}
