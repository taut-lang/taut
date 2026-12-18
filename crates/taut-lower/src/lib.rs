//! Shared backend-agnostic lowering passes, canonical ABI layouts, overflow RC bitmaps,
//! and unified ownership/POD plans for Taut.
//!
//! Consumed identically by Cranelift JIT (`taut-codegen`), LLVM AOT (`taut-llvm`),
//! and LLVM WASM32 (`taut-llvm::wasm_llvm`), keeping zero dependency on Cranelift,
//! LLVM, or GPU shader compilers (`naga`).

pub mod async_cfg;
pub mod async_frame_opt;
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
    CAbiArch, CAbiLeafKind, CAbiScalarClass, CAbiStructClass, EnumVariantLayout, FieldLayout,
    FnMeta, LayoutTable, RcBitmap, RecordLayout, c_struct_layout_of_ty, classify_c_struct_abi,
    collect_c_abi_leaves,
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

    #[test]
    fn r1a_hir_expr_type_drives_async_cfg_rc_and_niche_slots() {
        let src = r#"
@layout.niche(0)
pub type NonZero = Int where self != 0

pub async fn worker() Int {
    let label = fetch_label().await
    let niche = fetch_niche().await
    0
}
"#;
        let mut prog = taut_syntax::parse(src).expect("parse async hir test");
        taut_syntax::assign_node_ids(&mut prog);
        let prep = lower_interfaces::prepare_program_for_codegen(&prog).expect("prepare");
        let layouts = LayoutTable::compute(&prep);
        let worker = prep
            .program
            .items
            .iter()
            .find_map(|i| match i {
                taut_syntax::Item::Fn(f) if f.name == "worker" => Some(f),
                _ => None,
            })
            .expect("worker fn");

        // Record `Text` on the first `await` inner call and `Option[NonZero]` on the second
        // into `VerifiedHir`, leaving `fn_ret_tys` empty so only HIR supplies those types.
        let mut hir = taut_syntax::VerifiedHir::default();
        let mut await_inners = Vec::new();
        for stmt in &worker.body.stmts {
            if let taut_syntax::Stmt::Let { value, .. } = stmt
                && let taut_syntax::ExprKind::Await(inner) = &value.kind
            {
                await_inners.push(inner.id);
            }
        }
        assert_eq!(await_inners.len(), 2);
        assert!(await_inners[0].is_valid() && await_inners[1].is_valid());
        hir.record_expr_type(await_inners[0], &named_ty("Text"));
        hir.record_expr_type(
            await_inners[1],
            &generic_ty("Option", vec![named_ty("NonZero")]),
        );

        let cfg = async_cfg::build_async_cfg_preempt_all_loops(
            worker,
            &layouts.alias_bases,
            &layouts.record_names,
            &layouts.enum_names,
            &layouts.enum_tags,
            &std::collections::BTreeMap::new(),
            Some(&layouts.layout_engine),
            Some(&hir),
        );
        assert!(
            cfg.rc_vars.contains("label"),
            "VerifiedHir `Text` expr_type must mark `label` as RC slot: {:?}",
            cfg.rc_vars
        );
        assert!(
            !cfg.rc_vars.contains("niche"),
            "VerifiedHir `Option[NonZero]` niche type must remain non-RC scalar slot: {:?}",
            cfg.rc_vars
        );

        // Also assert `NodeId::DUMMY` fails closed: a cloned worker with `NodeId::DUMMY`
        // must NOT inherit the `Text` HIR entry even if `hir` contains an entry for `DUMMY`.
        let mut dummy_worker = worker.clone();
        for stmt in &mut dummy_worker.body.stmts {
            if let taut_syntax::Stmt::Let { value, .. } = stmt {
                value.id = taut_syntax::NodeId::DUMMY;
                if let taut_syntax::ExprKind::Await(inner) = &mut value.kind {
                    inner.id = taut_syntax::NodeId::DUMMY;
                }
            }
        }
        hir.record_expr_type(taut_syntax::NodeId::DUMMY, &named_ty("Text"));
        let dummy_cfg = async_cfg::build_async_cfg_preempt_all_loops(
            &dummy_worker,
            &layouts.alias_bases,
            &layouts.record_names,
            &layouts.enum_names,
            &layouts.enum_tags,
            &std::collections::BTreeMap::new(),
            Some(&layouts.layout_engine),
            Some(&hir),
        );
        assert!(
            !dummy_cfg.rc_vars.contains("label"),
            "NodeId::DUMMY must fail closed and never match VerifiedHir.expr_type"
        );
    }

    #[test]
    fn r1a_def175_user_non_std_ffi_guard_preserved_in_mir_and_kova_prep() {
        let src = r#"
pub fn with_cstr(x Int, y Int) Int {
    x + y
}

pub fn run_test() Int {
    with_cstr(10, 32)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse def175 test");
        let prep_mir = lower_interfaces::prepare_program_for_codegen(&prog).expect("prepare");
        let layouts = LayoutTable::compute(&prep_mir);
        let mut mir_prog = prep_mir.program.clone();
        mir_prep::preprocess_program_for_mir_llvm(&mut mir_prog, &layouts, None);
        let mut kova_prog = prep_mir.program.clone();
        kova_prep::preprocess_program_for_kova(
            &mut kova_prog,
            &prep_mir.vtables,
            &prep_mir.dyn_interfaces,
        );

        for (label, p) in [("mir_prep", &mir_prog), ("kova_prep", &kova_prog)] {
            let run_fn = p
                .items
                .iter()
                .find_map(|i| match i {
                    taut_syntax::Item::Fn(f) if f.name == "run_test" => Some(f),
                    _ => None,
                })
                .expect("run_test");
            assert!(
                matches!(
                    run_fn.body.tail.as_deref().map(|e| &e.kind),
                    Some(taut_syntax::ExprKind::Call { callee, .. })
                        if matches!(&callee.kind, taut_syntax::ExprKind::Ident(n) if n == "with_cstr")
                ),
                "{label} must NOT rewrite user-defined non-std `with_cstr` call"
            );
        }
    }

    #[test]
    fn def227_unannotated_generic_channel_alias_and_fail_closed_mono() {
        // 1. Exact DEF-227 shape: unannotated `let ch1 = Channel[Text].bounded(64); let c1_rx = ch1;`
        //    must preserve `Channel[Text]` through lowering (even without VerifiedHir) and
        //    monomorphize `c1_rx.recv()` to `__m__Channel__recv__mono__Text`, NEVER `__mono__Int`.
        let src = r#"
impl[T] Channel[T] {
    pub fn recv(self) Option[T] {
        chan_recv(self)
    }
}

pub fn run_test() Int {
    let ch1 = Channel[Text].bounded(64)
    let c1_rx = ch1
    match c1_rx.recv() {
        Some(s) => len(s)
        None => 0
    }
}
"#;
        let mut prog = taut_syntax::parse(src).expect("parse def227");
        taut_syntax::assign_node_ids(&mut prog);
        let prep = lower_interfaces::prepare_program_for_codegen(&prog)
            .expect("lowering def227 repro must succeed");
        let fn_names: Vec<&str> = prep
            .program
            .items
            .iter()
            .filter_map(|it| match it {
                taut_syntax::Item::Fn(f) => Some(f.name.as_str()),
                _ => None,
            })
            .collect();
        assert!(
            fn_names.contains(&"__m__Channel__recv__mono__Text"),
            "expected `__m__Channel__recv__mono__Text`, got: {:?}",
            fn_names
        );
        assert!(
            !fn_names.contains(&"__m__Channel__recv__mono__Int"),
            "DEF-227 regression: generic arg silently defaulted to Int: {:?}",
            fn_names
        );

        // 2. Fail-closed guard: calling a generic function whose return type parameter `T`
        //    cannot be inferred from any argument or VerifiedHir MUST fail closed with an error
        //    rather than silently monomorphizing to `__mono__Int`.
        let bad_src = r#"
pub fn phantom_make[T]() Option[T] {
    None
}

pub fn run_bad() Int {
    match phantom_make() {
        Some(_) => 1
        None => 0
    }
}
"#;
        let mut bad_prog = taut_syntax::parse(bad_src).expect("parse bad_src");
        taut_syntax::assign_node_ids(&mut bad_prog);
        let err = lower_interfaces::prepare_program_for_codegen(&bad_prog)
            .expect_err("unresolved generic return type parameter must fail closed");
        assert!(
            err.contains("DEF-227 fail-closed"),
            "expected DEF-227 fail-closed diagnostic, got: {err}"
        );
    }
}
