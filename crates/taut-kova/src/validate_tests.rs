//! Unit Tests for `validate.rs` (MVS CoW, `load.invariant`, Record MVS, IEEE-754,
//! RC conservation, and Tracked-Borrow Record Header State Machine + Nested `FieldStore`).

use super::*;
use taut_mir::{BasicBlock, BlockId, BlockParam, MirType};

fn test_mir_fn(name: &str, params: Vec<(String, String)>, blocks: Vec<BasicBlock>) -> MirFunction {
    let param_types = vec![MirType::Any; params.len()];
    MirFunction {
        name: name.to_string(),
        params,
        param_types,
        inout_params: vec![],
        call_inout_writebacks: BTreeMap::new(),
        inout_move_out_loads: BTreeMap::new(),
        ret_ty: "Int".to_string(),
        ret_mir_ty: MirType::Int,
        is_arena: false,
        is_no_cow: false,
        is_fip: false,
        is_no_heap_alloc: false,
        is_checkfree: false,
        link_section: None,
        is_naked: false,
        is_used: false,
        blocks,
        loops: vec![],
        val_types: BTreeMap::new(),
        val_int_widths: BTreeMap::new(),
        val_lines: BTreeMap::new(),
        val_spans: BTreeMap::new(),
        inst_spans: BTreeMap::new(),
        term_spans: BTreeMap::new(),
        val_origins: BTreeMap::new(),
        proved_no_overflow_vals: BTreeSet::new(),
        text_cmp_vals: BTreeSet::new(),
        unit_enum_eq_vals: BTreeSet::new(),
        local_types: BTreeMap::new(),
        local_type_names: BTreeMap::new(),
        val_type_names: BTreeMap::new(),
        local_stack_arrays: BTreeMap::new(),
        val_stack_arrays: BTreeMap::new(),
        last_use_move_nodes: BTreeSet::new(),
        stack_promoted_locals: BTreeSet::new(),
        fbip_reuse_pairs: BTreeMap::new(),
        async_frame_vars: BTreeSet::new(),
        folded_constants: 0,
        dce_removed: 0,
    }
}

#[test]
fn validator_rejects_missing_rc_inc_after_block_param_merge() {
    let f = test_mir_fn(
        "test_phi_cow",
        vec![("envs".to_string(), "List[List[Box]]".to_string())],
        vec![
            BasicBlock {
                id: BlockId(0),
                label: "bb0".to_string(),
                params: vec![],
                insts: vec![
                    MirInst::LoadLocal {
                        dst: MirVal(0),
                        name: "envs".to_string(),
                        ty: MirType::Any,
                        is_last_use_move: false,
                        node_id: taut_syntax::NodeId(0),
                    },
                    MirInst::ConstInt { dst: MirVal(1), val: 0 },
                    MirInst::LoadIndex {
                        dst: MirVal(2),
                        target: MirVal(0),
                        index: MirVal(1),
                        proved_in_bounds: true,
                    },
                ],
                term: MirTerminator::Jump {
                    target: BlockId(1),
                    args: vec![MirVal(2)],
                },
            },
            BasicBlock {
                id: BlockId(1),
                label: "bb1".to_string(),
                params: vec![BlockParam {
                    val: MirVal(3),
                    ty: MirType::Any,
                }],
                insts: vec![
                    MirInst::StoreLocal {
                        name: "e1".to_string(),
                        val: MirVal(3),
                    },
                    MirInst::StoreIndex {
                        target: "e1".to_string(),
                        index: MirVal(1),
                        val: MirVal(1),
                        proved_in_bounds: true,
                    },
                ],
                term: MirTerminator::Return(Some(MirVal(1))),
            },
        ],
    );
    let emitted: Vec<&BasicBlock> = f.blocks.iter().collect();
    let sigs = BTreeMap::new();
    let mut val_ty_names = BTreeMap::new();
    val_ty_names.insert(MirVal(2), "List[Box]".to_string());
    val_ty_names.insert(MirVal(3), "List[Box]".to_string());
    let mut local_ty_names = BTreeMap::new();
    local_ty_names.insert("e1".to_string(), "List[Box]".to_string());
    let mut val_local_origin = BTreeMap::new();
    val_local_origin.insert(MirVal(0), "envs".to_string());
    let val_field_origin = BTreeMap::new();
    let escaping = BTreeSet::new();
    let live_copies = compute_live_local_copies(&f, &escaping, None, None, None, None);
    let empty_fe = crate::flat_enum::FlatEnumRegistry::default();
    let empty_fp = BTreeSet::new();
    let empty_layouts = LayoutTables::default();
    let mvs_cow = compute_mvs_cow_info(
        &f,
        &sigs,
        &val_ty_names,
        &val_local_origin,
        &val_field_origin,
        &escaping,
        &live_copies,
        &BTreeSet::new(),
        &BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        &empty_fp,
        &empty_fe,
        &empty_layouts,
        &empty_fp,
        None,
    );
    assert!(
        mvs_cow.val_borrowed_extract.contains(&MirVal(3)),
        "BlockParam %m3 must inherit borrowed COW taint from LoadIndex %m2"
    );

    let bad_kir = "fn @test_phi_cow(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            jmp bb1(%m2)\n\
        bb1(ptr<as0> %m3):\n\
            store %slot0, %m3, align 8\n\
            ret %m1\n\
        }\n";
    let err = validate_fn_kir_soundness(
        bad_kir,
        &f,
        &emitted,
        &sigs,
        &val_ty_names,
        &local_ty_names,
        &val_local_origin,
        &live_copies,
        &mvs_cow,
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        None,
        true,
        false,
    )
    .expect_err("validator MUST fail closed when BlockParam COW sink lacks rc_inc");
    assert!(err.contains("MVS/RC validation failed"), "unexpected err: {}", err);

    let good_kir = "fn @test_phi_cow(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            jmp bb1(%m2)\n\
        bb1(ptr<as0> %m3):\n\
            call.void @kova_taut_rc_inc(%m3)\n\
            store %slot0, %m3, align 8\n\
            ret %m1\n\
        }\n";
    validate_fn_kir_soundness(
        good_kir,
        &f,
        &emitted,
        &sigs,
        &val_ty_names,
        &local_ty_names,
        &val_local_origin,
        &live_copies,
        &mvs_cow,
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        None,
        true,
        false,
    )
    .expect("validator should accept properly rc_inc'd BlockParam");
}

#[test]
fn validator_rejects_load_invariant_aliased_with_mutable_call_arg() {
    let f = test_mir_fn("test_inv_alias", vec![], vec![]);
    let bad_kir = "fn @test_inv_alias() -> (i64) cc(c) {\n\
        entry():\n\
            %m8 = stack_slot.noescape.ptr<as0> 16, align 8\n\
            %c0 = const.i64 0\n\
            %p0 = ptr_add.ptr<as0> %m8, %c0\n\
            store %p0, %v0, align 8\n\
            %x = load.invariant.ptr<as0> %p0, align 8\n\
            call.void @taut_fn_bump_cow_box(%p0, %c0)\n\
            ret %c0\n\
        }\n";
    let err = validate_fn_kir_soundness(
        bad_kir,
        &f,
        &[],
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        &MvsCowInfo::default(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        None,
        false,
        false,
    )
    .expect_err("validator MUST reject load.invariant aliased with mutable call arg");
    assert!(err.contains("load.invariant"), "unexpected err: {}", err);
}

#[test]
fn validator_rejects_uncloned_aliased_field_store() {
    let f = test_mir_fn(
        "test_rec_mvs",
        vec![("funcs".to_string(), "List[KirFunc]".to_string())],
        vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![
                MirInst::LoadLocal {
                    dst: MirVal(0),
                    name: "funcs".to_string(),
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId(0),
                },
                MirInst::ConstInt { dst: MirVal(1), val: 0 },
                MirInst::LoadIndex {
                    dst: MirVal(2),
                    target: MirVal(0),
                    index: MirVal(1),
                    proved_in_bounds: true,
                },
                MirInst::StoreLocal {
                    name: "copy_f".to_string(),
                    val: MirVal(2),
                },
                MirInst::LoadLocal {
                    dst: MirVal(3),
                    name: "copy_f".to_string(),
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId(0),
                },
                MirInst::FieldStore {
                    dst: MirVal(4),
                    target: MirVal(3),
                    field: "name".to_string(),
                    val: MirVal(1),
                },
            ],
            term: MirTerminator::Return(Some(MirVal(1))),
        }],
    );
    let emitted: Vec<&BasicBlock> = f.blocks.iter().collect();
    let mut val_ty_names = BTreeMap::new();
    val_ty_names.insert(MirVal(2), "KirFunc".to_string());
    val_ty_names.insert(MirVal(3), "KirFunc".to_string());
    let mut val_local_origin = BTreeMap::new();
    val_local_origin.insert(MirVal(0), "funcs".to_string());
    val_local_origin.insert(MirVal(3), "copy_f".to_string());

    let bad_kir = "fn @test_rec_mvs(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            store %fptr, %m1, align 8\n\
            %m4 = freeze.ptr<as0> %m3\n\
            ret %m1\n\
        }\n";
    let err = validate_fn_kir_soundness(
        bad_kir,
        &f,
        &emitted,
        &BTreeMap::new(),
        &val_ty_names,
        &BTreeMap::new(),
        &val_local_origin,
        &BTreeSet::new(),
        &MvsCowInfo::default(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        None,
        true,
        false,
    )
    .expect_err("validator MUST reject uncloned aliased FieldStore fail-closed");
    assert!(err.contains("Record MVS validation failed"), "unexpected err: {}", err);

    let good_kir = "fn @test_rec_mvs(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            %cnw = const.i64 2\n\
            %rcl = call.ptr<as0> @kova_taut_alloc_words(%cnw)\n\
            store %fptr, %m1, align 8\n\
            %m4 = freeze.ptr<as0> %rcl\n\
            ret %m1\n\
        }\n";
    validate_fn_kir_soundness(
        good_kir,
        &f,
        &emitted,
        &BTreeMap::new(),
        &val_ty_names,
        &BTreeMap::new(),
        &val_local_origin,
        &BTreeSet::new(),
        &MvsCowInfo::default(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        None,
        true,
        false,
    )
    .expect("validator should accept cloned FieldStore backed by @kova_taut_alloc_words");
}

#[test]
fn validator_rejects_fcmp_one_and_spurious_rc_inc_before_readonly() {
    let f = test_mir_fn("test_checks_4_5", vec![], vec![]);
    let bad_fcmp = "fn @test_checks_4_5(f64, f64) -> (i1) cc(c) {\n\
        entry(f64 %p0, f64 %p1):\n\
            %m0 = fcmp.one.i1 %p0, %p1\n\
            ret %m0\n\
        }\n";
    let err4 = validate_fn_kir_soundness(
        bad_fcmp, &f, &[], &BTreeMap::new(), &BTreeMap::new(), &BTreeMap::new(),
        &BTreeMap::new(), &BTreeSet::new(), &MvsCowInfo::default(), &BTreeSet::new(),
        &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new(),
        &BTreeMap::new(), &BTreeSet::new(), None, false, false,
    )
    .expect_err("Check 4 MUST reject bare fcmp.one");
    assert!(err4.contains("IEEE-754 validation failed"), "unexpected: {}", err4);

    let bad_rc = "fn @test_checks_4_5(ptr<as0>, i64) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0, i64 %p1):\n\
            call.void @kova_taut_rc_inc(%p0)\n\
            %m0 = call.readonly.i64 @taut_fn___m__Bytes__read_u32_le(%p0, %p1)\n\
            ret %m0\n\
        }\n";
    let err5 = validate_fn_kir_soundness(
        bad_rc, &f, &[], &BTreeMap::new(), &BTreeMap::new(), &BTreeMap::new(),
        &BTreeMap::new(), &BTreeSet::new(), &MvsCowInfo::default(), &BTreeSet::new(),
        &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new(),
        &BTreeMap::new(), &BTreeSet::new(), None, true, false,
    )
    .expect_err("Check 5 MUST reject spurious rc_inc before scalar call.readonly");
    assert!(err5.contains("RC-conservation validation failed"), "unexpected: {}", err5);
}

#[test]
fn validator_enforces_tracked_borrow_state_machine_balance_and_clone_release() {
    let f = test_mir_fn("test_tracked_borrow_sm", vec![], vec![]);
    let run = |kir: &str| {
        validate_fn_kir_soundness(
            kir,
            &f,
            &[],
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            &MvsCowInfo::default(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            true,
            false,
        )
    };

    // Positive 1: borrow balanced by scope-exit `@__kova_drop_rec_*`
    let good_drop = "fn @test_tracked_borrow_sm(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            %slot0 = stack_slot.noescape.ptr<as0> 8, align 8\n\
            call.void @kova_taut_borrow_slot_rec(%p0)\n\
            store %slot0, %p0, align 8\n\
            %old = load.ptr<as0> %slot0, align 8\n\
            %z = const.i64 0\n\
            call.void @__kova_drop_rec_MemBuf(%old, %old, %z)\n\
            ret %z\n\
        }\n";
    run(good_drop).expect("balanced borrow + __kova_drop_rec_* must pass");

    // Positive 2: borrow balanced by CoW `rclone_slow_0_0` releasing original `%cur`
    let good_clone = "fn @test_tracked_borrow_sm(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            %slot0 = stack_slot.noescape.ptr<as0> 8, align 8\n\
            call.void @kova_taut_borrow_slot_rec(%p0)\n\
            store %slot0, %p0, align 8\n\
            %cur = load.ptr<as0> %slot0, align 8\n\
            br.cold %sh, rclone_slow_0_0(), rclone_done_0_0(%cur)\n\
        rclone_slow_0_0():\n\
            %nw = const.i64 2\n\
            %rcl = call.ptr<as0> @kova_taut_alloc_words(%nw)\n\
            store %slot0, %rcl, align 8\n\
            call.void @kova_taut_release_rec_borrow(%cur)\n\
            jmp rclone_done_0_0(%rcl)\n\
        rclone_done_0_0(ptr<as0> %u):\n\
            %z = const.i64 0\n\
            ret %z\n\
        }\n";
    run(good_clone).expect("balanced borrow + rclone_slow release of original ptr must pass");

    // Negative 1: orphaned `@kova_taut_borrow_slot_rec` with ZERO release/drop
    let bad_orphan = "fn @test_tracked_borrow_sm(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            %slot0 = stack_slot.noescape.ptr<as0> 8, align 8\n\
            call.void @kova_taut_borrow_slot_rec(%p0)\n\
            store %slot0, %p0, align 8\n\
            %z = const.i64 0\n\
            ret %z\n\
        }\n";
    let err1 = run(bad_orphan).expect_err("orphaned tracked borrow MUST fail closed");
    assert!(
        err1.contains("Tracked-Borrow validation failed") && err1.contains("no balancing"),
        "unexpected err1: {}",
        err1
    );

    // Negative 2: duplicate `@kova_taut_borrow_slot_rec(%p0)` in the same block
    let bad_dup = "fn @test_tracked_borrow_sm(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            call.void @kova_taut_borrow_slot_rec(%p0)\n\
            call.void @kova_taut_borrow_slot_rec(%p0)\n\
            call.void @kova_taut_release_rec_borrow(%p0)\n\
            %z = const.i64 0\n\
            ret %z\n\
        }\n";
    let err2 = run(bad_dup).expect_err("duplicate tracked borrow MUST fail closed");
    assert!(
        err2.contains("Tracked-Borrow validation failed") && err2.contains("duplicate"),
        "unexpected err2: {}",
        err2
    );

    // Negative 3: `rclone_slow` passes freshly cloned `%rcl` instead of original `%cur` to release
    let bad_wrong_rel = "fn @test_tracked_borrow_sm(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            %slot0 = stack_slot.noescape.ptr<as0> 8, align 8\n\
            call.void @kova_taut_borrow_slot_rec(%p0)\n\
            store %slot0, %p0, align 8\n\
            %cur = load.ptr<as0> %slot0, align 8\n\
            br.cold %sh, rclone_slow_0_0(), rclone_done_0_0(%cur)\n\
        rclone_slow_0_0():\n\
            %nw = const.i64 2\n\
            %rcl = call.ptr<as0> @kova_taut_alloc_words(%nw)\n\
            store %slot0, %rcl, align 8\n\
            call.void @kova_taut_release_rec_borrow(%rcl)\n\
            jmp rclone_done_0_0(%rcl)\n\
        rclone_done_0_0(ptr<as0> %u):\n\
            %old = load.ptr<as0> %slot0, align 8\n\
            %z = const.i64 0\n\
            call.void @__kova_drop_rec_MemBuf(%old, %old, %z)\n\
            ret %z\n\
        }\n";
    let err3 = run(bad_wrong_rel).expect_err("releasing cloned ptr MUST fail closed");
    assert!(
        err3.contains("Tracked-Borrow validation failed") && err3.contains("freshly cloned"),
        "unexpected err3: {}",
        err3
    );

    // Negative 4: `rclone_slow` overwrites tracked-borrow `%slot0` without releasing old borrow
    let bad_missing_rel = "fn @test_tracked_borrow_sm(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            %slot0 = stack_slot.noescape.ptr<as0> 8, align 8\n\
            call.void @kova_taut_borrow_slot_rec(%p0)\n\
            store %slot0, %p0, align 8\n\
            %cur = load.ptr<as0> %slot0, align 8\n\
            br.cold %sh, rclone_slow_0_0(), rclone_done_0_0(%cur)\n\
        rclone_slow_0_0():\n\
            %nw = const.i64 2\n\
            %rcl = call.ptr<as0> @kova_taut_alloc_words(%nw)\n\
            store %slot0, %rcl, align 8\n\
            jmp rclone_done_0_0(%rcl)\n\
        rclone_done_0_0(ptr<as0> %u):\n\
            %old = load.ptr<as0> %slot0, align 8\n\
            %z = const.i64 0\n\
            call.void @__kova_drop_rec_MemBuf(%old, %old, %z)\n\
            ret %z\n\
        }\n";
    let err4 = run(bad_missing_rel).expect_err("rclone_slow missing release MUST fail closed");
    assert!(
        err4.contains("Tracked-Borrow validation failed") && err4.contains("overwrote tracked-borrow slot"),
        "unexpected err4: {}",
        err4
    );

    // Negative 5: raw `ptr[-8] = 2` poisoning a tracked-borrowed record
    let bad_poison_tb = "fn @test_tracked_borrow_sm(ptr<as0>) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0):\n\
            call.void @kova_taut_borrow_slot_rec(%p0)\n\
            %rm8 = const.i64 -8\n\
            %rhp = ptr_add.ptr<as0> %p0, %rm8\n\
            %rc2 = const.i64 2\n\
            store %rhp, %rc2, align 8\n\
            call.void @kova_taut_release_rec_borrow(%p0)\n\
            %z = const.i64 0\n\
            ret %z\n\
        }\n";
    let err5 = run(bad_poison_tb).expect_err("poisoning tracked borrow to raw 2 MUST fail closed");
    assert!(
        err5.contains("Tracked-Borrow validation failed") && err5.contains("poisoned to raw `2`"),
        "unexpected err5: {}",
        err5
    );
}

#[test]
fn validator_enforces_nested_field_store_non_poisoning() {
    let f = test_mir_fn(
        "test_nested_fs",
        vec![("outer".to_string(), "OuterInst".to_string())],
        vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![
                MirInst::LoadLocal {
                    dst: MirVal(0),
                    name: "outer".to_string(),
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId(0),
                },
                MirInst::AllocRecord {
                    dst: MirVal(1),
                    record: "InnerHeap".to_string(),
                    fields: vec![],
                    stack_promoted: false,
                    reuse_from: None,
                },
                MirInst::FieldStore {
                    dst: MirVal(2),
                    target: MirVal(0),
                    field: "heap".to_string(),
                    val: MirVal(1),
                },
            ],
            term: MirTerminator::Return(Some(MirVal(2))),
        }],
    );
    let emitted: Vec<&BasicBlock> = f.blocks.iter().collect();
    let mut val_ty_names = BTreeMap::new();
    val_ty_names.insert(MirVal(0), "OuterInst".to_string());
    val_ty_names.insert(MirVal(1), "InnerHeap".to_string());
    val_ty_names.insert(MirVal(2), "OuterInst".to_string());
    let mut unique_recs = BTreeSet::new();
    unique_recs.insert("outer".to_string());
    let mut val_local_origin = BTreeMap::new();
    val_local_origin.insert(MirVal(0), "outer".to_string());

    let run = |kir: &str| {
        validate_fn_kir_soundness(
            kir,
            &f,
            &emitted,
            &BTreeMap::new(),
            &val_ty_names,
            &BTreeMap::new(),
            &val_local_origin,
            &BTreeSet::new(),
            &MvsCowInfo::default(),
            &BTreeSet::new(),
            &unique_recs,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            true,
            false,
        )
    };

    // Positive: Perceus RC nested FieldStore stores child record and drops old field cleanly.
    let good_kir = "fn @test_nested_fs(ptr<as0>) -> (ptr<as0>) cc(c) {\n\
        entry(ptr<as0> %m0):\n\
            %cnw = const.i64 2\n\
            %m1 = call.ptr<as0> @kova_taut_alloc_words(%cnw)\n\
            %foff = const.i64 0\n\
            %fptr = ptr_add.ptr<as0> %m0, %foff\n\
            %oldf = load.ptr<as0> %fptr, align 8\n\
            store %fptr, %m1, align 8\n\
            call.void @__kova_drop_rec_Inner(%oldf)\n\
            %m2 = freeze.ptr<as0> %m0\n\
            ret %m2\n\
        }\n";
    run(good_kir).expect("Perceus RC nested FieldStore must pass validation");
}

#[test]
fn validator_enforces_rmw_store_index_shared_parent_cow_guard() {
    // Models Bug 1 (`oi.memories[idx] = val` in `sync_out`):
    //   %m1 = FieldLoad %m0.memories  (List[Mem])
    //   StoreLocal __mir_rmw_0, %m1
    //   StoreIndex __mir_rmw_0[0] = %m2
    //   %m3 = LoadLocal __mir_rmw_0
    //   %m4 = FieldStore %m0.memories = %m3
    let f = test_mir_fn(
        "test_rmw_store_index",
        vec![
            ("oi".to_string(), "Instance".to_string()),
            ("elem".to_string(), "Mem".to_string()),
        ],
        vec![BasicBlock {
            id: BlockId(0),
            label: "entry".to_string(),
            params: vec![],
            insts: vec![
                MirInst::LoadLocal {
                    dst: MirVal(0),
                    name: "oi".to_string(),
                    ty: MirType::Any,
                    node_id: taut_syntax::NodeId::DUMMY,
                    is_last_use_move: false,
                },
                MirInst::FieldLoad {
                    dst: MirVal(1),
                    target: MirVal(0),
                    field: "memories".to_string(),
                    ty: MirType::Any,
                },
                MirInst::StoreLocal {
                    name: "__mir_rmw_0".to_string(),
                    val: MirVal(1),
                },
                MirInst::ConstInt {
                    dst: MirVal(2),
                    val: 0,
                },
                MirInst::LoadLocal {
                    dst: MirVal(3),
                    name: "elem".to_string(),
                    ty: MirType::Any,
                    node_id: taut_syntax::NodeId::DUMMY,
                    is_last_use_move: false,
                },
                MirInst::StoreIndex {
                    target: "__mir_rmw_0".to_string(),
                    index: MirVal(2),
                    val: MirVal(3),
                    proved_in_bounds: true,
                },
                MirInst::LoadLocal {
                    dst: MirVal(4),
                    name: "__mir_rmw_0".to_string(),
                    ty: MirType::Any,
                    node_id: taut_syntax::NodeId::DUMMY,
                    is_last_use_move: false,
                },
                MirInst::FieldStore {
                    dst: MirVal(5),
                    target: MirVal(0),
                    field: "memories".to_string(),
                    val: MirVal(4),
                },
            ],
            term: MirTerminator::Return(Some(MirVal(5))),
        }],
    );
    let emitted_blocks: Vec<&BasicBlock> = f.blocks.iter().collect();
    let mut val_ty_names = BTreeMap::new();
    val_ty_names.insert(MirVal(0), "Instance".to_string());
    val_ty_names.insert(MirVal(1), "List[Mem]".to_string());
    val_ty_names.insert(MirVal(3), "Mem".to_string());
    val_ty_names.insert(MirVal(4), "List[Mem]".to_string());
    val_ty_names.insert(MirVal(5), "Instance".to_string());
    let mut local_ty_names = BTreeMap::new();
    local_ty_names.insert("oi".to_string(), "Instance".to_string());
    local_ty_names.insert("elem".to_string(), "Mem".to_string());
    local_ty_names.insert("__mir_rmw_0".to_string(), "List[Mem]".to_string());
    let mut val_local_origin = BTreeMap::new();
    val_local_origin.insert(MirVal(0), "oi".to_string());
    val_local_origin.insert(MirVal(3), "elem".to_string());
    val_local_origin.insert(MirVal(4), "__mir_rmw_0".to_string());
    let mut val_field_origin = BTreeMap::new();
    val_field_origin.insert(MirVal(1), (MirVal(0), "memories".to_string()));
    let sigs = BTreeMap::new();
    let empty_s = BTreeSet::new();
    let empty_v = BTreeSet::new();
    let empty_m = BTreeMap::new();
    let empty_fe = crate::flat_enum::FlatEnumRegistry::default();
    let empty_layouts = LayoutTables::default();
    let mvs_cow = compute_mvs_cow_info(
        &f,
        &sigs,
        &val_ty_names,
        &val_local_origin,
        &val_field_origin,
        &empty_s,
        &empty_v,
        &empty_s,
        &BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        &empty_s,
        &empty_fe,
        &empty_layouts,
        &empty_s,
        None,
    );
    let run = |kir: &str| {
        validate_fn_kir_soundness(
            kir,
            &f,
            &emitted_blocks,
            &sigs,
            &val_ty_names,
            &local_ty_names,
            &val_local_origin,
            &empty_v,
            &mvs_cow,
            &empty_s,
            &empty_s,
            &empty_s,
            &empty_s,
            &empty_v,
            &empty_m,
            &empty_s,
            None,
            true,
            false,
        )
    };

    // Positive 1: guarded with `@kova_taut_rc_inc_and_share_list_if_rec_shared(%m0, %curp)`
    let good_single = "fn @test_rmw_store_index(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c) {\n\
        entry(ptr<as0> %m0, ptr<as0> %m3):\n\
            %slot0 = stack_slot.noescape.ptr<as0> 8, align 8\n\
            %foff = const.i64 8\n\
            %fptr = ptr_add.ptr<as0> %m0, %foff\n\
            %m1 = load.ptr<as0> %fptr, align 8\n\
            store %slot0, %m1, align 8\n\
            %curp = load.ptr<as0> %slot0, align 8\n\
            call.void @kova_taut_rc_inc_and_share_list_if_rec_shared(%m0, %curp)\n\
            %cnw = const.i64 2\n\
            %m5 = call.ptr<as0> @kova_taut_alloc_words(%cnw)\n\
            ret %m5\n\
        }\n";
    run(good_single).expect("guarded single-parent __mir_rmw_* StoreIndex must pass");

    // Positive 2: multi-ancestor guarded with `@kova_taut_rc_inc_if_any_rec_shared(%flag, %curp, %lr)`
    let good_multi = "fn @test_rmw_store_index(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c) {\n\
        entry(ptr<as0> %m0, ptr<as0> %m3):\n\
            %slot0 = stack_slot.noescape.ptr<as0> 8, align 8\n\
            %foff = const.i64 8\n\
            %fptr = ptr_add.ptr<as0> %m0, %foff\n\
            %m1 = load.ptr<as0> %fptr, align 8\n\
            store %slot0, %m1, align 8\n\
            %curp = load.ptr<as0> %slot0, align 8\n\
            %flag = const.i64 1\n\
            %lr = const.i64 1\n\
            call.void @kova_taut_rc_inc_if_any_rec_shared(%flag, %curp, %lr)\n\
            %cnw = const.i64 2\n\
            %m5 = call.ptr<as0> @kova_taut_alloc_words(%cnw)\n\
            ret %m5\n\
        }\n";
    run(good_multi).expect("guarded multi-ancestor __mir_rmw_* StoreIndex must pass");

    // Negative: unguarded `__mir_rmw_*` StoreIndex (exact Bug 1 pattern!) MUST fail closed!
    let bad_unguarded = "fn @test_rmw_store_index(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c) {\n\
        entry(ptr<as0> %m0, ptr<as0> %m3):\n\
            %slot0 = stack_slot.noescape.ptr<as0> 8, align 8\n\
            %foff = const.i64 8\n\
            %fptr = ptr_add.ptr<as0> %m0, %foff\n\
            %m1 = load.ptr<as0> %fptr, align 8\n\
            store %slot0, %m1, align 8\n\
            %curp = load.ptr<as0> %slot0, align 8\n\
            %cnw = const.i64 2\n\
            %m5 = call.ptr<as0> @kova_taut_alloc_words(%cnw)\n\
            ret %m5\n\
        }\n";
    let err = run(bad_unguarded).expect_err("unguarded __mir_rmw_* StoreIndex MUST fail closed");
    assert!(
        err.contains("StoreIndex on `__mir_rmw_*` COW container") && err.contains("missing shared-parent"),
        "unexpected err: {}",
        err
    );
}

#[test]
fn validator_enforces_cabi_narrow_int_and_bool_return_extension_def28() {
    let f = test_mir_fn(
        "test_cabi_narrow",
        vec![],
        vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![],
            term: MirTerminator::Return(None),
        }],
    );
    let emitted_blocks: Vec<&BasicBlock> = f.blocks.iter().collect();
    let sigs = BTreeMap::new();
    let val_ty_names = BTreeMap::new();
    let local_ty_names = BTreeMap::new();
    let val_local_origin = BTreeMap::new();
    let empty_s = BTreeSet::new();
    let empty_v = BTreeSet::new();
    let empty_m = BTreeMap::new();
    let mvs_cow = MvsCowInfo::default();

    let mut meta = KovaProgramMeta::default();
    meta.extern_fns.insert(
        "memcmp".to_string(),
        (
            vec!["Ptr[UInt8]".into(), "Ptr[UInt8]".into(), "Int".into()],
            Some("Int32".into()),
        ),
    );
    meta.extern_fns
        .insert("ret_u16".to_string(), (vec![], Some("UInt16".into())));
    meta.extern_fns
        .insert("ret_bool".to_string(), (vec![], Some("Bool".into())));

    let run = |kir: &str| {
        validate_fn_kir_soundness(
            kir,
            &f,
            &emitted_blocks,
            &sigs,
            &val_ty_names,
            &local_ty_names,
            &val_local_origin,
            &empty_v,
            &mvs_cow,
            &empty_s,
            &empty_s,
            &empty_s,
            &empty_s,
            &empty_v,
            &empty_m,
            &empty_s,
            Some(&meta),
            false,
            false,
        )
    };

    // Positive: properly truncated + extended signed i32, unsigned u16, and Bool
    let good = "fn @test_cabi_narrow(ptr<as0>, ptr<as0>, i64) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0, ptr<as0> %p1, i64 %p2):\n\
            %cabi_raw_0 = call.i64 @memcmp(%p0, %p1, %p2)\n\
            %cabi_tr_1 = trunc.i32 %cabi_raw_0\n\
            %m0 = sext.i64 %cabi_tr_1\n\
            %cabi_raw_2 = call.i64 @ret_u16()\n\
            %cabi_tr_3 = trunc.i16 %cabi_raw_2\n\
            %m1 = zext.i64 %cabi_tr_3\n\
            %cabi_raw_4 = call.i64 @ret_bool()\n\
            %cabi_tr_5 = trunc.i8 %cabi_raw_4\n\
            %cabi_u8_6 = zext.i64 %cabi_tr_5\n\
            %cabi_z_7 = const.i64 0\n\
            %m2 = icmp.ne.i1 %cabi_u8_6, %cabi_z_7\n\
            ret %m0\n\
        }\n";
    run(good).expect("valid narrow C-ABI extensions must pass");

    // Negative 1: bare `call.i64 @memcmp(...)` with no `trunc.i32` + `sext.i64` (exact DEF-28!)
    let bad_bare = "fn @test_cabi_narrow(ptr<as0>, ptr<as0>, i64) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0, ptr<as0> %p1, i64 %p2):\n\
            %m0 = call.i64 @memcmp(%p0, %p1, %p2)\n\
            ret %m0\n\
        }\n";
    let err1 = run(bad_bare).expect_err("bare call.i64 @memcmp MUST fail closed");
    assert!(err1.contains("DEF-28") && err1.contains("trunc.i32"), "err1: {}", err1);

    // Negative 2: wrong sign (`zext.i64` instead of `sext.i64` for signed `Int32`)
    let bad_sign = "fn @test_cabi_narrow(ptr<as0>, ptr<as0>, i64) -> (i64) cc(c) {\n\
        entry(ptr<as0> %p0, ptr<as0> %p1, i64 %p2):\n\
            %cabi_raw_0 = call.i64 @memcmp(%p0, %p1, %p2)\n\
            %cabi_tr_1 = trunc.i32 %cabi_raw_0\n\
            %m0 = zext.i64 %cabi_tr_1\n\
            ret %m0\n\
        }\n";
    let err2 = run(bad_sign).expect_err("wrong zext.i64 for Int32 MUST fail closed");
    assert!(err2.contains("DEF-28") && err2.contains("sext.i64"), "err2: {}", err2);

    // Negative 3: wrong width (`trunc.i8` instead of `trunc.i16` for `UInt16`)
    let bad_width = "fn @test_cabi_narrow() -> (i64) cc(c) {\n\
        entry():\n\
            %cabi_raw_0 = call.i64 @ret_u16()\n\
            %cabi_tr_1 = trunc.i8 %cabi_raw_0\n\
            %m0 = zext.i64 %cabi_tr_1\n\
            ret %m0\n\
        }\n";
    let err3 = run(bad_width).expect_err("wrong trunc.i8 for UInt16 MUST fail closed");
    assert!(err3.contains("DEF-28") && err3.contains("trunc.i16"), "err3: {}", err3);

    // Negative 4: bare `call.i1 @ret_bool()` without low-byte masking
    let bad_bool = "fn @test_cabi_narrow() -> (i1) cc(c) {\n\
        entry():\n\
            %m0 = call.i1 @ret_bool()\n\
            ret %m0\n\
        }\n";
    let err4 = run(bad_bool).expect_err("bare call.i1 @ret_bool MUST fail closed");
    assert!(err4.contains("DEF-28") && err4.contains("must be called with `.i64`"), "err4: {}", err4);
}

#[test]
fn validator_catches_extern_fn_arg_type_and_arity_mismatch_def75() {
    // Positive: user `extern fn @free(i64)` coexists cleanly with internal `extern fn @kova_taut_libc_free(ptr<as0>)`
    let good = "\
module \"def75_good\"
extern fn @free(i64) -> () cc(c)
extern fn @kova_taut_libc_free(ptr<as0>) -> () cc(c)

fn @taut_fn_free_buf(i64) -> () cc(c) {
entry(i64 %p0):
    call.void @free(%p0)
    ret
}

fn @kova_taut_free_words(ptr<as0>) -> () cc(c) {
entry(ptr<as0> %p):
    call.void @kova_taut_libc_free(%p)
    ret
}
";
    validate_module_extern_call_sigs(good).expect("distinct @free(i64) and @kova_taut_libc_free(ptr<as0>) must pass");

    // Negative 1 (exact DEF-75 collision): `extern fn @free(ptr<as0>)` called with `i64 %p0`
    let bad_ty = "\
module \"def75_bad_ty\"
extern fn @free(ptr<as0>) -> () cc(c)

fn @taut_fn_free_buf(i64) -> () cc(c) {
entry(i64 %p0):
    call.void @free(%p0)
    ret
}
";
    let err1 = validate_module_extern_call_sigs(bad_ty)
        .expect_err("extern arg type mismatch MUST fail closed");
    assert!(
        err1.contains("DEF-75") && err1.contains("@free") && err1.contains("`i64`") && err1.contains("`ptr<as0>`"),
        "unexpected err1: {}",
        err1
    );

    // Negative 2: extern arity mismatch
    let bad_arity = "\
module \"def75_bad_arity\"
extern fn @calloc(i64, i64) -> (i64) cc(c)

fn @taut_fn_alloc(i64) -> (i64) cc(c) {
entry(i64 %n):
    %r = call.i64 @calloc(%n)
    ret %r
}
";
    let err2 = validate_module_extern_call_sigs(bad_arity)
        .expect_err("extern arity mismatch MUST fail closed");
    assert!(
        err2.contains("DEF-75") && err2.contains("@calloc") && err2.contains("arity"),
        "unexpected err2: {}",
        err2
    );
}

#[test]
fn def135_match_immutable_enum_and_alias_passed_to_non_readonly_call() {
    let src = r#"
pub enum JsonVal {
    JNull
    JNum(Int)
    JObj(List[Int])
}

pub record Pair {
    pub a Int
    pub b Int
}

fn make_val(n Int) JsonVal {
    if n > 0 {
        JsonVal.JObj([n, n + 10])
    } else {
        JsonVal.JNull
    }
}

fn make_rec(n Int) Pair {
    Pair { a = n, b = n * 2 }
}

// Non-readonly helpers (allocate/mutate a local list so `is_pure_readonly == false`,
// forcing Kova KIR to emit non-`call.readonly` calls passing their argument pointer).
fn helper_val(v JsonVal) Int {
    var acc = [1]
    match v {
        JsonVal.JObj(xs) => {
            acc = push(acc, xs[0] + xs[1])
            acc[1]
        }
        JsonVal.JNum(x) => {
            acc = push(acc, x)
            acc[1]
        }
        JsonVal.JNull => 0
    }
}

fn helper_rec(p Pair) Int {
    var acc = [p.a]
    acc = push(acc, p.b)
    acc[0] + acc[1]
}

fn helper_list(xs List[Int]) Int {
    var acc = [0]
    acc = push(acc, xs[0] + xs[1])
    acc[1]
}

// 1. Exact DEF-135 reproducer: match immutable enum param, then pass to non-readonly helper.
fn inspect_param(root JsonVal) Int {
    match root {
        JsonVal.JObj(_) => {}
        _ => { return 0 }
    }
    helper_val(root)
}

// 2. Local variable match with payload extraction (`EnumTagEq` + `EnumFieldLoad`) + helper call.
fn inspect_local_and_payload(n Int) Int {
    let root = make_val(n)
    match root {
        JsonVal.JObj(xs) => {
            if len(xs) == 0 {
                return 0
            }
        }
        _ => { return 0 }
    }
    helper_val(root)
}

// 3. Aliased enum local (`let alias = root; match root; helper(alias)`).
fn inspect_aliased_enum(n Int) Int {
    let root = make_val(n)
    let alias = root
    match root {
        JsonVal.JObj(_) => {}
        _ => { return 0 }
    }
    helper_val(alias)
}

// 4. Aliased record local (`let r2 = r; r.a; helper_rec(r2)`).
fn inspect_aliased_rec(n Int) Int {
    let r = make_rec(n)
    let r2 = r
    let a = r.a
    a + helper_rec(r2)
}

// 5. Aliased list local (`let ys = xs; xs[0]; helper_list(ys)`).
fn inspect_aliased_list(n Int) Int {
    let xs = [n, n + 5]
    let ys = xs
    let first = xs[0]
    first + helper_list(ys)
}

// 6. Positive control: non-escaping immutable enum match MUST still emit `load.invariant.i64`.
fn pure_tag_score(v JsonVal) Int {
    match v {
        JsonVal.JObj(xs) => len(xs)
        JsonVal.JNum(x) => x
        JsonVal.JNull => 0
    }
}

pub fn main() Int {
    let v = make_val(7)
    let a = inspect_param(v)
    let b = inspect_local_and_payload(8)
    let c = inspect_aliased_enum(9)
    let d = inspect_aliased_rec(4)
    let e = inspect_aliased_list(6)
    let f = pure_tag_score(v)
    // a = 7+17 = 24, b = 8+18 = 26, c = 9+19 = 28, d = 4+(4+8) = 16, e = 6+(6+11) = 23, f = 2
    // total = 24 + 26 + 28 + 16 + 23 + 2 = 119
    a + b + c + d + e + f
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-135 test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "DEF-135 verify failed: {:?}", rep.diagnostics);
    let (mir, meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep DEF-135 MIR");
    let kir = crate::emit_kir_from_mir(
        &mir,
        &crate::KirEmitOptions {
            module_name: "def135_load_invariant_call_alias".into(),
            meta: Some(meta.clone()),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("DEF-135 KIR emission + fail-closed load.invariant validation MUST pass");

    // Positive control: `pure_tag_score` never passes `v` to a non-readonly call, so it keeps `load.invariant.i64`.
    let pure_fn_start = kir
        .kir_text
        .find("fn @taut_fn_pure_tag_score(")
        .expect("pure_tag_score emitted in KIR");
    let pure_fn_body = &kir.kir_text[pure_fn_start..];
    let pure_fn_end = pure_fn_body.find("\n}\n").unwrap_or(pure_fn_body.len());
    assert!(
        pure_fn_body[..pure_fn_end].contains("load.invariant.i64"),
        "non-escaping pure enum match should keep `load.invariant.i64`:\n{}",
        &pure_fn_body[..pure_fn_end]
    );

    if crate::is_kova_available() {
        let run = crate::run_mir_with_kova_with_meta(
            &mir,
            "def135_load_invariant_call_alias",
            false,
            Some(meta),
        )
        .expect("run DEF-135 on Kova native backend");
        assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
        assert!(
            run.stdout.contains("main() => 119"),
            "unexpected DEF-135 result (expected 119):\n{}",
            run.stdout
        );
    }
}

#[test]
fn def139_validator_rejects_stack_slot_tailcall_direct_transitive_bcast_and_escape() {
    // 1. Direct `stack_slot` pointer passed to `tailcall`.
    let bad_direct = "\
fn @bad_direct(i64) -> (i64) cc(c) {
entry(i64 %v):
    %slot0 = stack_slot.ptr<as0> 8, align 8
    store %slot0, %v, align 8
    tailcall @consume(%slot0)
}
";
    let e1 = validate_module_no_stack_slot_tailcall(bad_direct)
        .expect_err("direct stack_slot arg in tailcall MUST be rejected");
    assert!(e1.contains("DEF-139"), "unexpected error: {e1}");

    // 2. Transitive `ptr_add` from `stack_slot` (stack-allocated `agg_slot` record).
    let bad_agg = "\
fn @bad_agg(i64) -> (i64) cc(c) {
entry(i64 %v):
    %aggraw_0 = stack_slot.ptr<as0> 24, align 8
    %c8 = const.i64 8
    %m0 = ptr_add.ptr<as0> %aggraw_0, %c8
    store %m0, %v, align 8
    tailcall @sum_pair(%m0)
}
";
    let e2 = validate_module_no_stack_slot_tailcall(bad_agg)
        .expect_err("ptr_add-derived stack_slot arg in tailcall MUST be rejected");
    assert!(e2.contains("DEF-139"), "unexpected error: {e2}");

    // 3. Exact DEF-139 pattern: `stack_slot` cast through `%bcast` store/load to i64, then tailcall.
    let bad_bcast = "\
fn @taut_bytes_push_u32_le(i64, i64) -> (i64) cc(c) {
entry(i64 %b, i64 %v):
    %slot0 = stack_slot.ptr<as0> 8, align 8
    %bcast = stack_slot.ptr<as0> 8, align 8
    store %slot0, %v, align 8
    store %bcast, %slot0, align 8
    %pi = load.i64 %bcast, align 8
    %c4 = const.i64 4
    tailcall @rt_bytes_append_raw(%b, %pi, %c4)
}
";
    let e3 = validate_module_no_stack_slot_tailcall(bad_bcast)
        .expect_err("%bcast-cast stack_slot pointer in tailcall MUST be rejected");
    assert!(e3.contains("DEF-139"), "unexpected error: {e3}");

    // 4. Transitive through block parameter.
    let bad_phi = "\
fn @bad_phi(i64) -> (i64) cc(c) {
entry(i64 %v):
    %slot0 = stack_slot.ptr<as0> 8, align 8
    store %slot0, %v, align 8
    jmp merge(%slot0)
merge(ptr<as0> %p):
    tailcall @consume(%p)
}
";
    let e4 = validate_module_no_stack_slot_tailcall(bad_phi)
        .expect_err("block-param propagated stack_slot in tailcall MUST be rejected");
    assert!(e4.contains("DEF-139"), "unexpected error: {e4}");

    // 5. Indirect escape: stack slot address stored into non-local memory, then tailcall.
    let bad_escape = "\
fn @bad_escape(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %heap, i64 %v):
    %slot0 = stack_slot.ptr<as0> 8, align 8
    store %slot0, %v, align 8
    store %heap, %slot0, align 8
    tailcall @read_stashed(%heap)
}
";
    let e5 = validate_module_no_stack_slot_tailcall(bad_escape)
        .expect_err("escaped stack_slot address in fn with tailcall MUST be rejected");
    assert!(e5.contains("DEF-139"), "unexpected error: {e5}");

    // 6. Positive control: normal local / `-g` debug `stack_slot` storing/loading a scalar (never
    //    escaping its own address) MUST STILL ALLOW `tailcall`!
    let ok_scalar_slot = "\
fn @ok_tail(i64, i64) -> (i64) cc(c) {
entry(i64 %n, i64 %acc):
    %slot0 = stack_slot.ptr<as0> 8, align 8
    store %slot0, %n, align 8
    %cur = load.i64 %slot0, align 8
    %c1 = const.i64 1
    %next = sub.nsw.i64 %cur, %c1
    %acc2 = add.nsw.i64 %acc, %cur
    tailcall @ok_tail(%next, %acc2)
}
";
    validate_module_no_stack_slot_tailcall(ok_scalar_slot)
        .expect("non-escaping scalar stack_slot must allow tailcall");
}

#[test]
fn def139_lower_forbids_stack_slot_tailcall_and_bridge_delegates_u32_le() {
    let src = r#"
record Pair {
    a Int
    b Int
}

fn read_u64_ptr(p Ptr[Int]) Int {
    unsafe { ptr_read(p) }
}

fn read_mut_u64_ptr(p MutPtr[Int]) Int {
    unsafe { ptr_read(p.as(Ptr[Int])) }
}

fn sum_pair(p Pair) Int {
    p.a + p.b
}

pub fn tail_with_ptr_of(x Int) Int {
    let tmp = x + 7
    unsafe { read_u64_ptr(ptr_of(tmp)) }
}

pub fn tail_with_mut_ptr_of(x Int) Int {
    var tmp = x + 11
    unsafe { read_mut_u64_ptr(mut_ptr_of(tmp)) }
}

pub fn tail_with_stack_agg(x Int) Int {
    let p = Pair { a = x, b = x + 3 }
    sum_pair(p)
}

pub fn main() Int {
    tail_with_ptr_of(10) + tail_with_mut_ptr_of(20) + tail_with_stack_agg(30)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-139 lowering test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "DEF-139 verify failed: {:?}", rep.diagnostics);
    let (mir, meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep DEF-139 MIR");
    let kir = crate::emit_kir_from_mir(
        &mir,
        &crate::KirEmitOptions {
            module_name: "def139_lower_no_stack_tailcall".into(),
            meta: Some(meta),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("DEF-139 KIR emit + fail-closed validator MUST pass");

    for fn_name in [
        "taut_fn_tail_with_ptr_of",
        "taut_fn_tail_with_mut_ptr_of",
        "taut_fn_tail_with_stack_agg",
    ] {
        let marker = format!("fn @{fn_name}(");
        let start = kir
            .kir_text
            .find(&marker)
            .unwrap_or_else(|| panic!("expected `{marker}` in KIR:\n{}", kir.kir_text));
        let rest = &kir.kir_text[start..];
        let end = rest.find("\n}\n").unwrap_or(rest.len());
        let body = &rest[..end];
        assert!(
            !body.contains("tailcall "),
            "DEF-139: `{fn_name}` holds an escaping stack_slot and MUST NOT emit `tailcall`:\n{body}"
        );
    }

    // Verify `kova_taut_bytes_push_u32_le` delegates once to `@taut_bytes_push_u32_le` (H11)
    // instead of hand-inlining 4 `@taut_bytes_push` calls.
    let mut bridge_out = String::new();
    let mut extern_decls = BTreeMap::new();
    extern_decls.insert(
        "kova_taut_bytes_push_u32_le".to_string(),
        "extern fn @kova_taut_bytes_push_u32_le(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
    );
    crate::kir_bridge::emit_needed_kir_bridge_helpers(&mut extern_decls, &mut bridge_out);
    assert!(
        bridge_out.contains("call.i64 @taut_bytes_push_u32_le("),
        "expected kova_taut_bytes_push_u32_le to delegate to @taut_bytes_push_u32_le:\n{bridge_out}"
    );
    assert!(
        !bridge_out.contains("@taut_bytes_push("),
        "kova_taut_bytes_push_u32_le MUST NOT inline 4x @taut_bytes_push:\n{bridge_out}"
    );

    // Verify Pure-Taut RT `core_abi` emits ZERO `tailcall` in `taut_bytes_push_u*` helpers.
    let rt_kir = crate::rt_compile::compile_pure_rt_unit_to_kir(crate::rt_compile::KovaPureRtUnit::CoreAbi)
        .expect("compile Pure-Taut CoreAbi RT to KIR");
    validate_module_no_stack_slot_tailcall(&rt_kir)
        .expect("CoreAbi Pure-Taut RT KIR must pass DEF-139 stack-slot tailcall validator");
    for sym in [
        "taut_bytes_push_u16_le",
        "taut_bytes_push_u16_be",
        "taut_bytes_push_u32_le",
        "taut_bytes_push_u32_be",
        "taut_bytes_push_u64_le",
        "taut_bytes_push_u64_be",
    ] {
        let marker = format!("fn @{sym}(");
        let start = rt_kir
            .find(&marker)
            .unwrap_or_else(|| panic!("expected `{marker}` in CoreAbi RT KIR"));
        let rest = &rt_kir[start..];
        let end = rest.find("\n}\n").unwrap_or(rest.len());
        let body = &rest[..end];
        assert!(
            !body.contains("tailcall "),
            "DEF-139: Pure-Taut RT `{sym}` uses mut_ptr_of(tmp) and MUST NOT emit `tailcall`:\n{body}"
        );
    }
}

#[test]
fn def143_inout_local_call_and_method_forbid_tailcall_matching_validator() {
    // 1. Validator MUST still reject a synthetic KIR function that passes a local `stack_slot`
    //    to a user `inout` helper (`@taut_fn_bi_trim`) and then tail-calls `@taut_fn_py_int_val`.
    let bad_inout_tc = "\
fn @taut_fn_bi_make(i64, ptr<as0>) -> (i64) cc(c) {
entry(i64 %sign, ptr<as0> %limbs_in):
    %slot0 = stack_slot.noescape.ptr<as0> 8, align 8
    store %slot0, %limbs_in, align 8
    call.void @taut_fn_bi_trim(%slot0)
    %c0 = const.i64 0
    tailcall @taut_fn_py_int_val(%c0)
}
";
    let err = validate_module_no_stack_slot_tailcall(bad_inout_tc)
        .expect_err("DEF-143: user inout call on stack_slot + tailcall MUST remain rejected");
    assert!(err.contains("DEF-139"), "unexpected error: {err}");

    // 2. Positive control: non-capturing flat-POD read-copy microkernel (`__kova_mk_flat_pod_push*`)
    //    receiving a temporary `%pkbuf` stack slot MUST NOT falsely block `tailcall`.
    let ok_flat_pod_mk = "\
fn @ok_pod_push_tail(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %xs, i64 %v):
    %pkbuf = stack_slot.noescape.ptr<as0> 16, align 8
    store %pkbuf, %v, align 8
    %xs2 = call.ptr<as0> @__kova_mk_flat_pod_push_uniq_2(%xs, %pkbuf)
    tailcall @finish(%v)
}
";
    validate_module_no_stack_slot_tailcall(ok_flat_pod_mk)
        .expect("non-capturing __kova_mk_flat_pod_push microkernel must allow tailcall");

    // 3. End-to-end lowering regression reproducing exact `pivot` `@taut_fn_bi_make` pattern
    //    (`var` local passed to `inout` helper function AND `inout self` method, followed by
    //    early tail-position `return py_int_val(...)`).
    let src = r#"
record Acc {
    v Int
}

impl Acc {
    fn bump(inout self, d Int) {
        self.v = self.v + d
    }
}

fn py_int_val(n Int) Int {
    n * 2 + 1
}

fn bi_trim(inout limbs List[Int]) {
    while len(limbs) > 0 && limbs[len(limbs) - 1] == 0 {
        discard limbs.pop()
    }
}

pub fn bi_make(sign Int, limbs_in List[Int]) Int {
    var limbs = limbs_in
    bi_trim(limbs)
    let raw_n = len(limbs)
    if raw_n == 0 { return py_int_val(0) }
    if raw_n == 1 {
        let v = limbs[0]
        return py_int_val(if sign != 0 { -v } else { v })
    }
    raw_n
}

pub fn method_inout_then_tail(x Int) Int {
    var a = Acc { v = x }
    a.bump(5)
    if a.v > 10 { return py_int_val(a.v) }
    py_int_val(0)
}

pub fn main() Int {
    let xs List[Int] = [0, 0]
    bi_make(0, xs) + method_inout_then_tail(9)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-143 lowering test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "DEF-143 verify failed: {:?}", rep.diagnostics);
    let (mir, meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep DEF-143 MIR");
    let kir = crate::emit_kir_from_mir(
        &mir,
        &crate::KirEmitOptions {
            module_name: "def143_inout_no_stack_tailcall".into(),
            meta: Some(meta),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("DEF-143 KIR emit + fail-closed DEF-139 validator MUST pass");

    for fn_name in ["taut_fn_bi_make", "taut_fn_method_inout_then_tail"] {
        let marker = format!("fn @{fn_name}(");
        let start = kir
            .kir_text
            .find(&marker)
            .unwrap_or_else(|| panic!("expected `{marker}` in KIR:\n{}", kir.kir_text));
        let rest = &kir.kir_text[start..];
        let end = rest.find("\n}\n").unwrap_or(rest.len());
        let body = &rest[..end];
        assert!(
            !body.contains("tailcall "),
            "DEF-143: `{fn_name}` passes a local stack_slot to an `inout` call/method and MUST NOT emit `tailcall`:\n{body}"
        );
    }
}

#[test]
fn codex_r2_fresh_cow_plan_preserves_pre_trap_uses_and_memstore_and_non_dom_raw_ptr_joins() {
    use crate::borrow_release::plan_fresh_cow_drops;
    use crate::rc_cleanup::FreshCowTempPlan;

    // 1. Item 3 (P1): Trapping block reads fresh COW temp BEFORE `Trap`; predecessor MUST NOT drop
    //    it before branching, while the non-trapping dead sibling DOES get `on_branch_entry` drop.
    let f_trap = test_mir_fn(
        "trap_pre_use",
        vec![("cond".to_string(), "Bool".to_string())],
        vec![
            BasicBlock {
                id: BlockId(0),
                label: "bb0".to_string(),
                params: vec![],
                insts: vec![
                    MirInst::Call {
                        dst: MirVal(1),
                        callee: "Bytes.new".to_string(),
                        args: vec![],
                        ty: MirType::Any,
                    },
                    MirInst::LoadLocal {
                        dst: MirVal(2),
                        name: "cond".to_string(),
                        ty: MirType::Bool,
                        is_last_use_move: false,
                        node_id: taut_syntax::NodeId(0),
                    },
                ],
                term: MirTerminator::Branch {
                    cond: MirVal(2),
                    then_bb: BlockId(1),
                    then_args: vec![],
                    else_bb: BlockId(2),
                    else_args: vec![],
                },
            },
            BasicBlock {
                id: BlockId(1),
                label: "bb_trap".to_string(),
                params: vec![],
                insts: vec![
                    MirInst::Call {
                        dst: MirVal(3),
                        callee: "bytes_len".to_string(),
                        args: vec![MirVal(1)],
                        ty: MirType::Int,
                    },
                    MirInst::Trap {
                        reason: "boom".to_string(),
                    },
                ],
                term: MirTerminator::Unreachable,
            },
            BasicBlock {
                id: BlockId(2),
                label: "bb_ok".to_string(),
                params: vec![],
                insts: vec![MirInst::ConstInt {
                    dst: MirVal(4),
                    val: 0,
                }],
                term: MirTerminator::Return(Some(MirVal(4))),
            },
        ],
    );
    let mut cow_defs = BTreeMap::new();
    cow_defs.insert(MirVal(1), (BlockId(0), Some(0)));
    let mut plan = FreshCowTempPlan::default();
    plan_fresh_cow_drops(
        &f_trap,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &cow_defs,
        &BTreeSet::new(),
        None,
        &mut plan,
    );
    assert!(
        plan.after_inst.is_empty() && plan.before_term_cow_drops.is_empty(),
        "bb0 MUST NOT drop MirVal(1) before bb_trap's pre-trap use: {:?}",
        plan
    );
    assert!(
        !plan.on_branch_entry.contains_key(&BlockId(1)),
        "trapping block bb1 must not drop MirVal(1) on entry before reading it: {:?}",
        plan
    );
    assert_eq!(
        plan.on_branch_entry.get(&BlockId(2)),
        Some(&vec![MirVal(1)]),
        "non-trapping dead sibling bb2 MUST drop MirVal(1) on entry: {:?}",
        plan
    );

    // 2. Item 4 (P1): `MemStore { ptr, val }` storing a `bytes_ptr(v)` raw pointer MUST treat
    //    `v` as escaping (no premature drop right after `MemStore`).
    let f_mem = test_mir_fn(
        "memstore_raw_ptr",
        vec![("slot".to_string(), "MutPtr[Int]".to_string())],
        vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![
                MirInst::Call {
                    dst: MirVal(10),
                    callee: "Bytes.new".to_string(),
                    args: vec![],
                    ty: MirType::Any,
                },
                MirInst::Call {
                    dst: MirVal(11),
                    callee: "bytes_ptr".to_string(),
                    args: vec![MirVal(10)],
                    ty: MirType::Any,
                },
                MirInst::LoadLocal {
                    dst: MirVal(12),
                    name: "slot".to_string(),
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId(0),
                },
                MirInst::MemStore {
                    ptr: MirVal(12),
                    val: MirVal(11),
                    width_bytes: 8,
                    volatile: false,
                    is_float: false,
                },
                MirInst::ConstInt {
                    dst: MirVal(13),
                    val: 0,
                },
            ],
            term: MirTerminator::Return(Some(MirVal(13))),
        }],
    );
    let mut cow_defs_mem = BTreeMap::new();
    cow_defs_mem.insert(MirVal(10), (BlockId(0), Some(0)));
    let mut plan_mem = FreshCowTempPlan::default();
    plan_fresh_cow_drops(
        &f_mem,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &cow_defs_mem,
        &BTreeSet::new(),
        None,
        &mut plan_mem,
    );
    assert!(
        plan_mem.after_inst.is_empty() && plan_mem.before_term_cow_drops.is_empty(),
        "MemStore of derived raw ptr MUST suppress premature drop of owner MirVal(10): {:?}",
        plan_mem
    );

    // 3. Item 2 (P1): Branch-local `Bytes.new()` -> `bytes_ptr` flowing into non-dominated join
    //    `BlockParam` MUST NOT be dropped before the jump to the join!
    let f_join = test_mir_fn(
        "non_dom_raw_ptr_join",
        vec![
            ("cond".to_string(), "Bool".to_string()),
            ("other".to_string(), "Bytes".to_string()),
        ],
        vec![
            BasicBlock {
                id: BlockId(0),
                label: "bb0".to_string(),
                params: vec![],
                insts: vec![MirInst::LoadLocal {
                    dst: MirVal(20),
                    name: "cond".to_string(),
                    ty: MirType::Bool,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId(0),
                }],
                term: MirTerminator::Branch {
                    cond: MirVal(20),
                    then_bb: BlockId(1),
                    then_args: vec![],
                    else_bb: BlockId(2),
                    else_args: vec![],
                },
            },
            BasicBlock {
                id: BlockId(1),
                label: "bb_then".to_string(),
                params: vec![],
                insts: vec![
                    MirInst::Call {
                        dst: MirVal(21),
                        callee: "Bytes.new".to_string(),
                        args: vec![],
                        ty: MirType::Any,
                    },
                    MirInst::Call {
                        dst: MirVal(22),
                        callee: "bytes_ptr".to_string(),
                        args: vec![MirVal(21)],
                        ty: MirType::Any,
                    },
                ],
                term: MirTerminator::Jump {
                    target: BlockId(3),
                    args: vec![MirVal(22)],
                },
            },
            BasicBlock {
                id: BlockId(2),
                label: "bb_else".to_string(),
                params: vec![],
                insts: vec![
                    MirInst::LoadLocal {
                        dst: MirVal(23),
                        name: "other".to_string(),
                        ty: MirType::Any,
                        is_last_use_move: false,
                        node_id: taut_syntax::NodeId(0),
                    },
                    MirInst::Call {
                        dst: MirVal(24),
                        callee: "bytes_ptr".to_string(),
                        args: vec![MirVal(23)],
                        ty: MirType::Any,
                    },
                ],
                term: MirTerminator::Jump {
                    target: BlockId(3),
                    args: vec![MirVal(24)],
                },
            },
            BasicBlock {
                id: BlockId(3),
                label: "bb_join".to_string(),
                params: vec![BlockParam {
                    val: MirVal(25),
                    ty: MirType::Any,
                }],
                insts: vec![MirInst::MemLoad {
                    dst: MirVal(26),
                    ptr: MirVal(25),
                    width_bytes: 1,
                    signed: false,
                    volatile: false,
                    is_float: false,
                    is_bool: false,
                }],
                term: MirTerminator::Return(Some(MirVal(26))),
            },
        ],
    );
    let mut cow_defs_j = BTreeMap::new();
    cow_defs_j.insert(MirVal(21), (BlockId(1), Some(0)));
    let mut plan_j = FreshCowTempPlan::default();
    plan_fresh_cow_drops(
        &f_join,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &cow_defs_j,
        &BTreeSet::new(),
        None,
        &mut plan_j,
    );
    assert!(
        plan_j.carrier_slots.contains(&MirVal(21)),
        "branch-local raw-ptr temp MirVal(21) crossing join MUST use carrier slot: {:?}",
        plan_j
    );
    assert_eq!(
        plan_j.carrier_store_after_inst.get(&(BlockId(1), 0)),
        Some(&MirVal(21)),
        "bb_then MUST store MirVal(21) into carrier slot right after def: {:?}",
        plan_j
    );
    assert!(
        !plan_j.after_inst.contains_key(&(BlockId(1), 0))
            && !plan_j.after_inst.contains_key(&(BlockId(1), 1))
            && plan_j.before_term_cow_drops.is_empty()
            && plan_j.jump_edge_cow_drops.is_empty(),
        "bb_then MUST NOT prematurely drop MirVal(21) before bb_join reads bp MirVal(25): {:?}",
        plan_j
    );
    assert_eq!(
        plan_j.after_inst.get(&(BlockId(3), 0)),
        Some(&vec![MirVal(21)]),
        "bb_join MUST drop & zero carrier slot MirVal(21) right after MemLoad: {:?}",
        plan_j
    );

    // 4. Codex R3 #1 & #2: Raw-pointer forwarding wrappers (`id_ptr`) propagate provenance & stay
    //    pure without setting `uses_borrowed_cow_params`, while escaping wrappers (`store_and_ret`)
    //    set `raw_ptr_escape_param_mask`, clear `pure_raw_ptr_return_mask`, and suppress premature
    //    drop in callers.
    let f_id = test_mir_fn(
        "id_ptr",
        vec![("p".to_string(), "Ptr[UInt8]".to_string())],
        vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![MirInst::LoadLocal {
                dst: MirVal(1),
                name: "p".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            }],
            term: MirTerminator::Return(Some(MirVal(1))),
        }],
    );
    let f_esc = test_mir_fn(
        "store_and_ret",
        vec![
            ("b".to_string(), "Bytes".to_string()),
            ("slot".to_string(), "MutPtr[Int]".to_string()),
        ],
        vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![
                MirInst::LoadLocal {
                    dst: MirVal(1),
                    name: "b".to_string(),
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId(0),
                },
                MirInst::Call {
                    dst: MirVal(2),
                    callee: "bytes_ptr".to_string(),
                    args: vec![MirVal(1)],
                    ty: MirType::Any,
                },
                MirInst::LoadLocal {
                    dst: MirVal(3),
                    name: "slot".to_string(),
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId(0),
                },
                MirInst::MemStore {
                    ptr: MirVal(3),
                    val: MirVal(2),
                    width_bytes: 8,
                    volatile: false,
                    is_float: false,
                },
            ],
            term: MirTerminator::Return(Some(MirVal(2))),
        }],
    );
    let mut sigs = BTreeMap::new();
    sigs.insert(
        "id_ptr".to_string(),
        FnSig {
            kir_name: "id_ptr".to_string(),
            params: vec![KirScalar::Ptr],
            param_ty_names: vec!["Ptr[UInt8]".to_string()],
            inout_indices: BTreeSet::new(),
            ret: KirRet::Scalar(KirScalar::Ptr),
            ret_ty_name: "Ptr[UInt8]".to_string(),
            is_pure_readonly: false,
            non_escaping_ro_param_mask: 0,
            shell_non_escaping_ro_mask: 0,
            uses_borrowed_cow_params: false,
            raw_ptr_return_param_mask: 0,
            pure_raw_ptr_return_mask: 0,
            raw_ptr_escape_param_mask: 0,
            non_escaping_inplace_inout_param_mask: 0,
            pod_sret: None,
        },
    );
    sigs.insert(
        "store_and_ret".to_string(),
        FnSig {
            kir_name: "store_and_ret".to_string(),
            params: vec![KirScalar::Ptr, KirScalar::Ptr],
            param_ty_names: vec!["Bytes".to_string(), "MutPtr[Int]".to_string()],
            inout_indices: BTreeSet::new(),
            ret: KirRet::Scalar(KirScalar::Ptr),
            ret_ty_name: "Ptr[UInt8]".to_string(),
            is_pure_readonly: false,
            non_escaping_ro_param_mask: 0,
            shell_non_escaping_ro_mask: 0,
            uses_borrowed_cow_params: false,
            raw_ptr_return_param_mask: 0,
            pure_raw_ptr_return_mask: 0,
            raw_ptr_escape_param_mask: 0,
            non_escaping_inplace_inout_param_mask: 0,
            pod_sret: None,
        },
    );
    let inf_id = (
        BTreeMap::from([(MirVal(1), KirScalar::Ptr)]),
        BTreeMap::from([("p".to_string(), KirScalar::Ptr)]),
        BTreeMap::from([(MirVal(1), "Ptr[UInt8]".to_string())]),
        BTreeMap::from([("p".to_string(), "Ptr[UInt8]".to_string())]),
    );
    let inf_esc = (
        BTreeMap::from([
            (MirVal(1), KirScalar::Ptr),
            (MirVal(2), KirScalar::Ptr),
            (MirVal(3), KirScalar::Ptr),
        ]),
        BTreeMap::from([
            ("b".to_string(), KirScalar::Ptr),
            ("slot".to_string(), KirScalar::Ptr),
        ]),
        BTreeMap::from([
            (MirVal(1), "Bytes".to_string()),
            (MirVal(2), "Ptr[UInt8]".to_string()),
            (MirVal(3), "MutPtr[Int]".to_string()),
        ]),
        BTreeMap::from([
            ("b".to_string(), "Bytes".to_string()),
            ("slot".to_string(), "MutPtr[Int]".to_string()),
        ]),
    );
    crate::reclaim::compute_params_non_escaping_ro(
        &[&f_id, &f_esc],
        &[inf_id, inf_esc],
        &mut sigs,
        &BTreeSet::new(),
        &crate::flat_enum::FlatEnumRegistry::default(),
        None,
    );
    let sid = &sigs["id_ptr"];
    assert_eq!(sid.raw_ptr_return_param_mask, 1, "id_ptr must track raw_ptr_return: {:?}", sid);
    assert_eq!(sid.pure_raw_ptr_return_mask, 1, "id_ptr must be pure raw_ptr_return: {:?}", sid);
    assert_eq!(sid.raw_ptr_escape_param_mask, 0, "id_ptr must not escape: {:?}", sid);
    assert!(!sid.uses_borrowed_cow_params, "id_ptr must not flip uses_borrowed_cow_params");
    let sesc = &sigs["store_and_ret"];
    assert_eq!(sesc.raw_ptr_return_param_mask, 1, "store_and_ret returns raw ptr: {:?}", sesc);
    assert_eq!(sesc.pure_raw_ptr_return_mask, 0, "store_and_ret MUST NOT be pure: {:?}", sesc);
    assert_eq!(sesc.raw_ptr_escape_param_mask, 1, "store_and_ret MUST mark raw_ptr_escape: {:?}", sesc);
    assert!(!sesc.uses_borrowed_cow_params, "store_and_ret MUST NOT enable uses_borrowed_cow_params");

    // Caller calling `read(id_ptr(bytes_ptr(Bytes.new())))` MUST keep Bytes alive until after MemLoad.
    let f_call_id = test_mir_fn(
        "caller_id",
        vec![],
        vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![
                MirInst::Call {
                    dst: MirVal(30),
                    callee: "Bytes.new".to_string(),
                    args: vec![],
                    ty: MirType::Any,
                },
                MirInst::Call {
                    dst: MirVal(31),
                    callee: "bytes_ptr".to_string(),
                    args: vec![MirVal(30)],
                    ty: MirType::Any,
                },
                MirInst::Call {
                    dst: MirVal(32),
                    callee: "id_ptr".to_string(),
                    args: vec![MirVal(31)],
                    ty: MirType::Any,
                },
                MirInst::MemLoad {
                    dst: MirVal(33),
                    ptr: MirVal(32),
                    width_bytes: 1,
                    signed: false,
                    volatile: false,
                    is_float: false,
                    is_bool: false,
                },
            ],
            term: MirTerminator::Return(Some(MirVal(33))),
        }],
    );
    let mut cow_id = BTreeMap::new();
    cow_id.insert(MirVal(30), (BlockId(0), Some(0)));
    let mut plan_id = FreshCowTempPlan::default();
    plan_fresh_cow_drops(&f_call_id, &sigs, &BTreeMap::new(), &cow_id, &BTreeSet::new(), None, &mut plan_id);
    assert_eq!(
        plan_id.after_inst.get(&(BlockId(0), 3)),
        Some(&vec![MirVal(30)]),
        "caller_id MUST drop Bytes.new() AFTER MemLoad (ii=3), not after id_ptr (ii=2): {:?}",
        plan_id
    );

    // Caller calling `store_and_ret(Bytes.new(), slot)` MUST suppress premature drop even if
    // `uses_borrowed_cow_params` is forced true on the callee.
    let mut sigs_borrowed = sigs.clone();
    sigs_borrowed.get_mut("store_and_ret").unwrap().uses_borrowed_cow_params = true;
    let f_call_esc = test_mir_fn(
        "caller_esc",
        vec![("slot".to_string(), "MutPtr[Int]".to_string())],
        vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![
                MirInst::Call {
                    dst: MirVal(40),
                    callee: "Bytes.new".to_string(),
                    args: vec![],
                    ty: MirType::Any,
                },
                MirInst::LoadLocal {
                    dst: MirVal(41),
                    name: "slot".to_string(),
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId(0),
                },
                MirInst::Call {
                    dst: MirVal(42),
                    callee: "store_and_ret".to_string(),
                    args: vec![MirVal(40), MirVal(41)],
                    ty: MirType::Any,
                },
                MirInst::MemLoad {
                    dst: MirVal(43),
                    ptr: MirVal(42),
                    width_bytes: 1,
                    signed: false,
                    volatile: false,
                    is_float: false,
                    is_bool: false,
                },
            ],
            term: MirTerminator::Return(Some(MirVal(43))),
        }],
    );
    let mut cow_esc = BTreeMap::new();
    cow_esc.insert(MirVal(40), (BlockId(0), Some(0)));
    let mut plan_esc = FreshCowTempPlan::default();
    plan_fresh_cow_drops(&f_call_esc, &sigs_borrowed, &BTreeMap::new(), &cow_esc, &BTreeSet::new(), None, &mut plan_esc);
    assert!(
        plan_esc.after_inst.is_empty() && plan_esc.before_term_cow_drops.is_empty(),
        "escaping raw-ptr wrapper MUST suppress premature drop even with uses_borrowed_cow_params: {:?}",
        plan_esc
    );

    // 5. Codex R4 #1: Resolved FnSig escape mask MUST take precedence over name-based `__as_ptr`
    //    classification in both `raw_ptr_escapes_in_call` and `plan_fresh_cow_drops`!
    let mut sigs_named = sigs.clone();
    let mut leak_as_ptr_sig = sigs["store_and_ret"].clone();
    leak_as_ptr_sig.kir_name = "leak__as_ptr".to_string();
    sigs_named.insert("leak__as_ptr".to_string(), leak_as_ptr_sig);
    let f_call_named = test_mir_fn(
        "caller_named_as_ptr",
        vec![("slot".to_string(), "MutPtr[Int]".to_string())],
        vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![
                MirInst::Call {
                    dst: MirVal(50),
                    callee: "Bytes.new".to_string(),
                    args: vec![],
                    ty: MirType::Any,
                },
                MirInst::Call {
                    dst: MirVal(51),
                    callee: "bytes_ptr".to_string(),
                    args: vec![MirVal(50)],
                    ty: MirType::Any,
                },
                MirInst::LoadLocal {
                    dst: MirVal(52),
                    name: "slot".to_string(),
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId(0),
                },
                MirInst::Call {
                    dst: MirVal(53),
                    callee: "leak__as_ptr".to_string(),
                    args: vec![MirVal(51), MirVal(52)],
                    ty: MirType::Any,
                },
                MirInst::MemLoad {
                    dst: MirVal(54),
                    ptr: MirVal(53),
                    width_bytes: 1,
                    signed: false,
                    volatile: false,
                    is_float: false,
                    is_bool: false,
                },
            ],
            term: MirTerminator::Return(Some(MirVal(54))),
        }],
    );
    assert!(
        crate::borrow_release::raw_ptr_escapes_in_call(
            &f_call_named.blocks[0].insts[3],
            MirVal(51),
            &sigs_named,
            &BTreeMap::new(),
        ),
        "resolved escape mask on `leak__as_ptr` MUST override name-based `__as_ptr` classification"
    );
    let mut cow_named = BTreeMap::new();
    cow_named.insert(MirVal(50), (BlockId(0), Some(0)));
    let mut plan_named = FreshCowTempPlan::default();
    plan_fresh_cow_drops(&f_call_named, &sigs_named, &BTreeMap::new(), &cow_named, &BTreeSet::new(), None, &mut plan_named);
    assert!(
        plan_named.after_inst.is_empty() && plan_named.before_term_cow_drops.is_empty(),
        "escaping `leak__as_ptr` MUST suppress premature drop of MirVal(50): {:?}",
        plan_named
    );
}

#[test]
fn validator_rejects_rc_inc_paired_with_unique_local_list_push() {
    let f = test_mir_fn(
        "test_uniq_push_rc_inc",
        vec![],
        vec![BasicBlock {
            id: BlockId(0),
            label: "entry".into(),
            params: vec![],
            insts: vec![
                MirInst::LoadLocal {
                    dst: MirVal(1),
                    name: "xs".into(),
                    ty: MirType::Any,
                    is_last_use_move: false,
                    node_id: taut_syntax::NodeId::DUMMY,
                },
                MirInst::ConstInt { dst: MirVal(2), val: 7 },
                MirInst::Call {
                    dst: MirVal(3),
                    callee: "push".into(),
                    args: vec![MirVal(1), MirVal(2)],
                    ty: MirType::Any,
                },
            ],
            term: MirTerminator::Return(None),
        }],
    );
    let emitted = vec![&f.blocks[0]];
    let mut val_ty_names = BTreeMap::new();
    val_ty_names.insert(MirVal(1), "List[Int]".into());
    let mut val_local_origin = BTreeMap::new();
    val_local_origin.insert(MirVal(1), "xs".into());
    let mut live_copies = BTreeSet::new();
    live_copies.insert(MirVal(1));
    let mut uniq_lists = BTreeSet::new();
    uniq_lists.insert("xs".into());
    let run = |kir: &str| {
        validate_fn_kir_soundness(
            kir, &f, &emitted, &BTreeMap::new(), &val_ty_names, &BTreeMap::new(),
            &val_local_origin, &live_copies, &MvsCowInfo::default(), &uniq_lists,
            &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new(),
            &BTreeMap::new(), &BTreeSet::new(), None, true, false,
        )
    };
    let good_kir = "fn @test_uniq_push_rc_inc() -> () cc(c) {\n\
        entry():\n\
            %m3 = call.ptr<as0> @__kova_mk_list_push_i64_uniq(%m1, %m2)\n\
            ret\n\
        }\n";
    run(good_kir).expect("unique_local_lists `*_uniq` push without rc_inc MUST pass");
    let bad_kir = "fn @test_uniq_push_rc_inc() -> () cc(c) {\n\
        entry():\n\
            call.void @kova_taut_rc_inc(%m1)\n\
            %m3 = call.ptr<as0> @__kova_mk_list_push_i64_uniq(%m1, %m2)\n\
            ret\n\
        }\n";
    let err = run(bad_kir).expect_err("pairing rc_inc with unique_local_lists push MUST fail closed");
    assert!(err.contains("unique_local_lists"), "unexpected err: {err}");
}

#[test]
fn validate_c_repr_extern_boundaries_word_aligned_vs_packed_subword() {
    let make_caller = |rec: &str, ext: &str| {
        test_mir_fn("caller", vec![], vec![BasicBlock {
            id: BlockId(0), label: "entry".into(), params: vec![],
            insts: vec![
                MirInst::ConstInt { dst: MirVal(1), val: 0 },
                MirInst::ConstInt { dst: MirVal(2), val: 1 },
                MirInst::AllocRecord {
                    dst: MirVal(3), record: rec.into(),
                    fields: vec![("a".into(), MirVal(1)), ("b".into(), MirVal(2))],
                    stack_promoted: false, reuse_from: None,
                },
                MirInst::Call { dst: MirVal(4), callee: "ptr_of".into(), args: vec![MirVal(3)], ty: MirType::Any },
                MirInst::Call { dst: MirVal(5), callee: ext.into(), args: vec![MirVal(4)], ty: MirType::Int },
            ],
            term: MirTerminator::Return(Some(MirVal(5))),
        }])
    };
    let f_ts = make_caller("PalTimespec16", "nanosleep");
    let mut meta_ts = KovaProgramMeta::default();
    meta_ts.c_repr_records.insert("PalTimespec16".into());
    meta_ts.record_fields.insert("PalTimespec16".into(), vec![("sec".into(), "Int".into()), ("nsec".into(), "Int".into())]);
    meta_ts.extern_fns.insert("nanosleep".into(), (vec!["Ptr[PalTimespec16]".into()], Some("CInt".into())));
    validate_c_repr_extern_boundaries(&[&f_ts], &meta_ts, false)
        .expect("64-bit word-aligned `@ffi.repr(C)` Ptr boundary MUST pass on Kova");
    assert!(validate_c_repr_extern_boundaries(&[&f_ts], &meta_ts, true).is_err(), "wasm32 MUST fail closed");
    let mut meta_byval = meta_ts.clone();
    meta_byval.extern_fns.insert("nanosleep".into(), (vec!["PalTimespec16".into()], Some("CInt".into())));
    assert!(validate_c_repr_extern_boundaries(&[&f_ts], &meta_byval, false).is_err(), "by-value MUST fail closed");
    let mut meta_packed = meta_ts.clone();
    meta_packed.packed_or_aligned_c_records.insert("PalTimespec16".into());
    assert!(validate_c_repr_extern_boundaries(&[&f_ts], &meta_packed, false).is_err(), "@ffi.packed/@ffi.align MUST fail closed");

    let f_sub = make_caller("SubwordStruct", "c_consume_subword");
    let mut meta_sub = KovaProgramMeta::default();
    meta_sub.c_repr_records.insert("SubwordStruct".into());
    meta_sub.record_fields.insert("SubwordStruct".into(), vec![("a".into(), "UInt8".into()), ("b".into(), "Int32".into())]);
    meta_sub.extern_fns.insert("c_consume_subword".into(), (vec!["Ptr[SubwordStruct]".into()], Some("CInt".into())));
    assert!(validate_c_repr_extern_boundaries(&[&f_sub], &meta_sub, false).is_err(), "sub-word `@ffi.repr(C)` MUST fail closed");
}
