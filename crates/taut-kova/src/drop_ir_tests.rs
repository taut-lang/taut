use super::*;

#[test]
fn kova_flat_pod_stack_unpack_loop_zero_flat_shell_drops_and_noescape_sroa() {
    let src = r#"
record RegOp5 {
    op UInt16
    dst UInt16
    a UInt16
    b UInt16
    imm Int64
}

fn make_heap_op(i Int) RegOp5 {
    RegOp5 { op = 1u16, dst = 0u16, a = 1u16, b = 2u16, imm = (i as Int64) }
}

// Hot register-interpreter-style loop: mutates `inout regs` while reading multi-block
// flat-POD `ins = ops[pc]` (5 scalar fields, 0 RC fields) and a non-escaping stack `RegOp5`.
// Must emit ZERO `@__kova_drop_flat_shell` calls and ZERO escaping uses of `%flraw_`/`%aggraw_`!
fn run_pod_loop(inout regs List[Int], ops List[RegOp5], iters Int) Int {
    var pc = 0
    var step = 0
    while step < iters {
        let ins = ops[pc]
        let op = ins.op
        let tmp = RegOp5 { op = op, dst = ins.dst, a = ins.a, b = ins.b, imm = ins.imm }
        pc += 1
        if pc >= len(ops) {
            pc = 0
        }
        if op == 0u16 {
            return regs[tmp.a as Int]
        } else if op == 1u16 {
            regs[ins.dst as Int] = regs[ins.a as Int] + (ins.imm as Int)
        } else if op == 2u16 {
            regs[ins.dst as Int] = regs[ins.a as Int] + regs[ins.b as Int]
        } else {
            regs[ins.dst as Int] = regs[ins.a as Int] ^ (tmp.imm as Int)
        }
        step += 1
    }
    regs[0]
}

// Soundness guard: a loop receiving heap-allocated `RegOp5` shells from a callee MUST STILL
// emit `@__kova_drop_flat_shell` so heap shells are reclaimed every iteration (`live_objects=0`).
fn run_heap_shell_loop(n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        let h = make_heap_op(i)
        acc += (h.imm as Int) + (h.op as Int)
        i += 1
    }
    acc
}

pub fn main() Int {
    var regs = [1, 2, 3, 4]
    let ops = [
        RegOp5 { op = 1u16, dst = 0u16, a = 0u16, b = 0u16, imm = 5i64 },
        RegOp5 { op = 2u16, dst = 0u16, a = 0u16, b = 1u16, imm = 0i64 },
        RegOp5 { op = 3u16, dst = 0u16, a = 0u16, b = 0u16, imm = 3i64 },
    ]
    let r1 = run_pod_loop(regs, ops, 30)
    let r2 = run_heap_shell_loop(200)
    r1 + r2
}
"#;
    let prog = taut_syntax::parse(src).expect("parse pod_loop");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "pod_loop verify: {:?}", rep.diagnostics);
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep");
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "flat_pod_stack_sroa_test".into(),
            meta: Some(meta.clone()),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit pod_loop KIR");

    let slice_fn = |fname: &str| -> &str {
        let start = kir
            .kir_text
            .find(&format!("fn @{}(", fname))
            .unwrap_or_else(|| panic!("missing `{fname}` in KIR"));
        let end = kir.kir_text[start..]
            .find("\n}\n")
            .map(|n| start + n)
            .unwrap_or(kir.kir_text.len());
        &kir.kir_text[start..end]
    };

    // 1. Hot flat-POD stack-unpack loop: ZERO `@__kova_drop_flat_shell` calls & ZERO calls escaping stack slots!
    let pod_body = slice_fn("taut_fn_run_pod_loop");
    assert_eq!(
        pod_body.matches("@__kova_drop_flat_shell").count(),
        0,
        "stack-only flat-POD loop must emit 0 @__kova_drop_flat_shell calls:\n{pod_body}"
    );
    for line in pod_body.lines() {
        let trimmed = line.trim();
        let is_stack_ptr = trimmed.contains("ptr_add.ptr<as0> %flraw_")
            || trimmed.contains("ptr_add.ptr<as0> %aggraw_");
        if is_stack_ptr {
            let lhs = trimmed.split_whitespace().next().unwrap_or("");
            if lhs.starts_with('%') {
                for call_line in pod_body.lines() {
                    let ct = call_line.trim();
                    if ct.contains("call.") {
                        let escaped = ct
                            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '%')
                            .any(|tok| tok == lhs);
                        assert!(
                            !escaped,
                            "stack slot ptr `{lhs}` must not escape into call `{ct}`:\n{pod_body}"
                        );
                    }
                }
            }
        }
    }

    // 2. Heap-allocated flat-shell loop: MUST retain `@__kova_drop_flat_shell` reclamation!
    let heap_body = slice_fn("taut_fn_run_heap_shell_loop");
    assert!(
        heap_body.contains("@__kova_drop_flat_shell("),
        "heap-allocated flat-shell loop must still reclaim shells via @__kova_drop_flat_shell:\n{heap_body}"
    );

    if is_kova_available() {
        let run = run_mir_with_kova_with_meta(&mir, "flat_pod_stack_sroa_test", false, Some(meta))
            .expect("run pod_loop on Kova");
        assert_eq!(run.exit_code, 0, "stdout: {}", run.stdout);
        if run.stdout.contains("live_objects=") {
            assert!(
                run.stdout.contains("live_objects=0"),
                "expected live_objects=0, got:\n{}",
                run.stdout
            );
        }
        // Expected r1 (10 cycles of 3 ops starting at regs[0]=1, regs[1]=2):
        // r2 = sum_{i=0..200} (i + 1) = 200*201/2 = 20100.
        let mut r = 1i64;
        for _ in 0..10 {
            r += 5;
            r += 2;
            r ^= 3;
        }
        let expected = r + 20100;
        assert!(
            run.stdout.contains(&format!("main() => {expected}")),
            "expected main() => {expected}, got:\n{}",
            run.stdout
        );
    }
}

#[test]
fn codex_r6_multi_field_store_chain_swap_and_suppressed_reclaim_guards() {
    use crate::drop_ir::RecordDropGraph;
    use crate::flat_enum::FlatEnumRegistry;
    use crate::rec_rc::compute_rec_rc_plan;
    use crate::reclaim::FreeableEnumPlan;
    use crate::record_cow::prune_unreclaimed_cow_field_store_moves;
    use crate::types::{KirScalar, LayoutTables};
    use crate::validate::MvsCowInfo;
    use std::collections::{BTreeMap, BTreeSet};
    use taut_mir::perceus::{MirOwnKind, MirPerceusPlan};
    use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirType, MirVal};

    let mk_fn = |name: &str, insts: Vec<MirInst>| MirFunction {
        name: name.to_string(),
        params: vec![],
        param_types: vec![],
        inout_params: vec![],
        call_inout_writebacks: BTreeMap::new(),
        inout_move_out_loads: BTreeMap::new(),
        ret_ty: "Unit".to_string(),
        ret_mir_ty: MirType::Unit,
        is_arena: false,
        is_no_cow: false,
        is_fip: false,
        is_no_heap_alloc: false,
        is_checkfree: false,
        link_section: None,
        is_naked: false,
        is_used: false,
        blocks: vec![BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts,
            term: MirTerminator::Return(None),
        }],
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
    };

    let mut layouts = LayoutTables::default();
    layouts.record_fields.insert(
        "Pair".to_string(),
        vec![
            ("a".to_string(), "Text".to_string()),
            ("b".to_string(), "Text".to_string()),
        ],
    );
    let mut perceus = MirPerceusPlan::default();
    perceus
        .overwrite_drop_locals
        .insert("r".to_string(), MirOwnKind::OwnedRecord("Pair".to_string()));
    perceus
        .exit_drop_locals
        .insert("r".to_string(), MirOwnKind::OwnedRecord("Pair".to_string()));

    let mut val_tys = BTreeMap::new();
    let mut val_ty_names = BTreeMap::new();
    let mut local_ty_names = BTreeMap::new();
    local_ty_names.insert("r".to_string(), "Pair".to_string());
    local_ty_names.insert("s1".to_string(), "Text".to_string());
    local_ty_names.insert("s2".to_string(), "Text".to_string());
    for (v, tn) in [
        (0u32, "Pair"),
        (1, "Text"),
        (2, "Text"),
        (3, "Pair"),
        (4, "Pair"),
        (10, "Pair"),
        (11, "Text"),
        (12, "Text"),
        (13, "Pair"),
        (14, "Pair"),
    ] {
        val_tys.insert(MirVal(v), KirScalar::Ptr);
        val_ty_names.insert(MirVal(v), tn.to_string());
    }
    let sigs = BTreeMap::new();
    let mvs_cow = MvsCowInfo::default();
    let freeable_enum = FreeableEnumPlan::default();
    let empty_set = BTreeSet::new();
    let empty_strs = BTreeSet::new();
    let empty_inline: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    let empty_agg: BTreeMap<MirVal, String> = BTreeMap::new();
    let drop_graph = RecordDropGraph::default();
    let flat_enums = FlatEnumRegistry::default();

    // Direct MIR 2-step `FieldStore` chain:
    //   %0 = LoadLocal(r); %1 = LoadLocal(s1); %2 = LoadLocal(s2);
    //   %3 = FieldStore(%0, a, %1); %4 = FieldStore(%3, b, %2); StoreLocal(r, %4)
    let f_chain = mk_fn(
        "f_chain",
        vec![
            MirInst::LoadLocal {
                dst: MirVal(0),
                name: "r".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            },
            MirInst::LoadLocal {
                dst: MirVal(1),
                name: "s1".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            },
            MirInst::LoadLocal {
                dst: MirVal(2),
                name: "s2".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            },
            MirInst::FieldStore {
                dst: MirVal(3),
                target: MirVal(0),
                field: "a".to_string(),
                val: MirVal(1),
            },
            MirInst::FieldStore {
                dst: MirVal(4),
                target: MirVal(3),
                field: "b".to_string(),
                val: MirVal(2),
            },
            MirInst::StoreLocal {
                name: "r".to_string(),
                val: MirVal(4),
            },
        ],
    );
    // (A) Both FieldStore sites reclaimable -> Step 5b authorizes in-place consumption!
    let mut reclaim_both = BTreeSet::new();
    reclaim_both.insert(MirVal(3));
    reclaim_both.insert(MirVal(4));
    let plan_ok = compute_rec_rc_plan(
        &f_chain, &sigs, &val_tys, &val_ty_names, &local_ty_names, &perceus, &mvs_cow,
        &freeable_enum, &empty_set, &reclaim_both, &empty_set, &empty_set, &empty_set,
        &empty_set, &empty_inline, &empty_agg, &empty_set, &drop_graph, &layouts, &empty_strs,
        &empty_strs, &flat_enums, None, true,
    );
    assert!(
        plan_ok.inplace_unmanaged_field_stores.contains(&(BlockId(0), 3))
            && plan_ok.inplace_unmanaged_store_locals.contains(&(BlockId(0), 5)),
        "valid 2-step FieldStore chain MUST enter inplace_unmanaged_field_stores"
    );

    // (B) Second FieldStore (%4) suppressed from `field_store_reclaim_sites` -> rejected from
    //     Step 5b, pruned from `dead_move_zero_sites`, AND intermediate `%3` MUST NOT be consumed
    //     in `owned_single_move_vals` (must be dropped via `post_inst_drops` right after inst 4
    //     so `%3`'s copied `b` reference never leaks — Codex R7 #1!).
    let mut reclaim_first_only = BTreeSet::new();
    reclaim_first_only.insert(MirVal(3));
    let plan_suppressed = compute_rec_rc_plan(
        &f_chain, &sigs, &val_tys, &val_ty_names, &local_ty_names, &perceus, &mvs_cow,
        &freeable_enum, &empty_set, &reclaim_first_only, &empty_set, &empty_set, &empty_set,
        &empty_set, &empty_inline, &empty_agg, &empty_set, &drop_graph, &layouts, &empty_strs,
        &empty_strs, &flat_enums, None, true,
    );
    assert!(
        plan_suppressed.inplace_unmanaged_field_stores.is_empty(),
        "suppressed COW reclaim on 2nd chained FieldStore MUST disable Step 5b"
    );
    assert!(
        !plan_suppressed.owned_single_move_vals.contains(&MirVal(3)),
        "intermediate FieldStore %3 feeding suppressed 2nd FieldStore MUST NOT be single-move consumed"
    );
    assert!(
        plan_suppressed
            .after_inst
            .get(&(BlockId(0), 4))
            .is_some_and(|ds| ds.contains(&MirVal(3))),
        "intermediate FieldStore %3 MUST be dropped after suppressed 2nd FieldStore inst 4: {:?}",
        plan_suppressed.after_inst
    );
    let mut dmz = BTreeSet::new();
    dmz.insert(MirVal(0));
    let mut val_local_origin = BTreeMap::new();
    val_local_origin.insert(MirVal(0), "r".to_string());
    prune_unreclaimed_cow_field_store_moves(
        &f_chain, &mut dmz, &val_local_origin, &mvs_cow, &local_ty_names, &val_tys, &val_ty_names,
        &reclaim_first_only, &layouts, &empty_strs, None, true,
    );
    assert!(
        !dmz.contains(&MirVal(0)),
        "suppressed COW reclaim on 2nd chained FieldStore MUST prune dead_move_zero_sites"
    );

    // (B2) Unmanaged `inout` record param with suppressed COW FieldStore MUST also reject Step 5b
    //      fail-closed (Codex R7 #2!).
    let mut f_inout = f_chain.clone();
    f_inout.params = vec![("r".to_string(), "Pair".to_string())];
    f_inout.param_types = vec![MirType::Any];
    f_inout.inout_params = vec![0];
    let empty_perceus = MirPerceusPlan::default();
    let plan_inout_suppressed = compute_rec_rc_plan(
        &f_inout, &sigs, &val_tys, &val_ty_names, &local_ty_names, &empty_perceus, &mvs_cow,
        &freeable_enum, &empty_set, &reclaim_first_only, &empty_set, &empty_set, &empty_set,
        &empty_set, &empty_inline, &empty_agg, &empty_set, &drop_graph, &layouts, &empty_strs,
        &empty_strs, &flat_enums, None, true,
    );
    assert!(
        plan_inout_suppressed.inplace_unmanaged_field_stores.is_empty(),
        "unmanaged inout record param with suppressed COW FieldStore MUST disable Step 5b"
    );

    // (C) Direct MIR 2-step FieldStore swap (`%11 = r.b; %12 = r.a; %13 = FieldStore(%10, a, %11);
    //     %14 = FieldStore(%13, b, %12); StoreLocal(r, %14)`): `%12` stays live after inst 3 -> rejected!
    let f_swap = mk_fn(
        "f_swap",
        vec![
            MirInst::LoadLocal {
                dst: MirVal(10),
                name: "r".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            },
            MirInst::FieldLoad {
                dst: MirVal(11),
                target: MirVal(10),
                field: "b".to_string(),
                ty: MirType::Any,
            },
            MirInst::FieldLoad {
                dst: MirVal(12),
                target: MirVal(10),
                field: "a".to_string(),
                ty: MirType::Any,
            },
            MirInst::FieldStore {
                dst: MirVal(13),
                target: MirVal(10),
                field: "a".to_string(),
                val: MirVal(11),
            },
            MirInst::FieldStore {
                dst: MirVal(14),
                target: MirVal(13),
                field: "b".to_string(),
                val: MirVal(12),
            },
            MirInst::StoreLocal {
                name: "r".to_string(),
                val: MirVal(14),
            },
        ],
    );
    let mut reclaim_swap = BTreeSet::new();
    reclaim_swap.insert(MirVal(13));
    reclaim_swap.insert(MirVal(14));
    let plan_swap = compute_rec_rc_plan(
        &f_swap, &sigs, &val_tys, &val_ty_names, &local_ty_names, &perceus, &mvs_cow,
        &freeable_enum, &empty_set, &reclaim_swap, &empty_set, &empty_set, &empty_set,
        &empty_set, &empty_inline, &empty_agg, &empty_set, &drop_graph, &layouts, &empty_strs,
        &empty_strs, &flat_enums, None, true,
    );
    assert!(
        plan_swap.inplace_unmanaged_field_stores.is_empty(),
        "overlapping Ptr FieldLoad live across 2-step FieldStore swap MUST disable Step 5b"
    );
}
