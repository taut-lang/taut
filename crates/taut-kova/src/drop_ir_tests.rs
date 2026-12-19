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
    RegOp5 { op = 1u16, dst = 0u16, a = 1u16, b = 2u16, imm = (i.as!(Int64)) }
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
            return regs[tmp.a.as!(Int)]
        } else if op == 1u16 {
            regs[ins.dst.as!(Int)] = regs[ins.a.as!(Int)] + (ins.imm.as!(Int))
        } else if op == 2u16 {
            regs[ins.dst.as!(Int)] = regs[ins.a.as!(Int)] + regs[ins.b.as!(Int)]
        } else {
            regs[ins.dst.as!(Int)] = regs[ins.a.as!(Int)] ^ (tmp.imm.as!(Int))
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
        acc += (h.imm.as!(Int)) + (h.op.as!(Int))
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
        &empty_set, &empty_inline, &empty_agg, &empty_set, &empty_set, &drop_graph, &layouts, &empty_strs,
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
        &empty_set, &empty_inline, &empty_agg, &empty_set, &empty_set, &drop_graph, &layouts, &empty_strs,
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
        &empty_set, &empty_inline, &empty_agg, &empty_set, &empty_set, &drop_graph, &layouts, &empty_strs,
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
        &empty_set, &empty_inline, &empty_agg, &empty_set, &empty_set, &drop_graph, &layouts, &empty_strs,
        &empty_strs, &flat_enums, None, true,
    );
    assert!(
        plan_swap.inplace_unmanaged_field_stores.is_empty(),
        "overlapping Ptr FieldLoad live across 2-step FieldStore swap MUST disable Step 5b"
    );

    // (D) Codex R8 #1: Multi-use intermediate `%3` with a later owning sink `Return(Some(%3))`
    //     after suppressed 2nd FieldStore `%4` at inst 4 MUST record `(bb0, 4)` in
    //     `suppressed_field_store_sites` so `lower_aggr` emits protective `rec_rc_inc` + clone!
    let mut f_ret3 = f_chain.clone();
    f_ret3.ret_ty = "Pair".to_string();
    f_ret3.blocks[0].term = MirTerminator::Return(Some(MirVal(3)));
    let plan_ret3 = compute_rec_rc_plan(
        &f_ret3, &sigs, &val_tys, &val_ty_names, &local_ty_names, &perceus, &mvs_cow,
        &freeable_enum, &empty_set, &reclaim_first_only, &empty_set, &empty_set, &empty_set,
        &empty_set, &empty_inline, &empty_agg, &empty_set, &empty_set, &drop_graph, &layouts, &empty_strs,
        &empty_strs, &flat_enums, None, true,
    );
    assert!(
        plan_ret3.suppressed_field_store_sites.contains(&(BlockId(0), 4)),
        "suppressed 2nd FieldStore at inst 4 MUST be recorded in suppressed_field_store_sites even when %3 has later Return sink: {:?}",
        plan_ret3.suppressed_field_store_sites
    );

    // (E) Codex R8 #4: Raw pointer derived from COW `FieldLoad(r, buf)` stored into a local,
    //     reloaded (`LoadLocal`), passed through `__mir_to_int` conversion `Call` + `BinOp("Add")`,
    //     and used in `MemLoad` AFTER `StoreLocal(r, new_r)` MUST promote the COW `FieldLoad`!
    let mut layouts_buf = LayoutTables::default();
    layouts_buf.record_fields.insert(
        "Holder".to_string(),
        vec![("buf".to_string(), "Bytes".to_string())],
    );
    let f_raw = mk_fn(
        "f_raw_reload_conv",
        vec![
            MirInst::LoadLocal {
                dst: MirVal(20),
                name: "r".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            },
            MirInst::FieldLoad {
                dst: MirVal(21),
                target: MirVal(20),
                field: "buf".to_string(),
                ty: MirType::Any,
            },
            MirInst::Call {
                dst: MirVal(22),
                callee: "bytes_ptr".to_string(),
                args: vec![MirVal(21)],
                ty: MirType::Any,
            },
            MirInst::StoreLocal {
                name: "p_slot".to_string(),
                val: MirVal(22),
            },
            MirInst::LoadLocal {
                dst: MirVal(23),
                name: "p_slot".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            },
            MirInst::Call {
                dst: MirVal(24),
                callee: "__mir_to_int".to_string(),
                args: vec![MirVal(23)],
                ty: MirType::Int,
            },
            MirInst::ConstInt {
                dst: MirVal(25),
                val: 1,
            },
            MirInst::BinOp {
                dst: MirVal(26),
                op: "Add".to_string(),
                lhs: MirVal(24),
                rhs: MirVal(25),
                proved_no_overflow: true,
                proved_nonzero_div: false,
                ty: MirType::Int,
            },
            MirInst::AllocRecord {
                dst: MirVal(27),
                record: "Holder".to_string(),
                fields: vec![],
                stack_promoted: false,
                reuse_from: None,
            },
            MirInst::StoreLocal {
                name: "r".to_string(),
                val: MirVal(27),
            },
            MirInst::MemLoad {
                dst: MirVal(28),
                ptr: MirVal(26),
                width_bytes: 1,
                signed: false,
                volatile: false,
                is_float: false,
                is_bool: false,
            },
        ],
    );
    let mut raw_val_tys = BTreeMap::new();
    raw_val_tys.insert(MirVal(20), KirScalar::Ptr);
    raw_val_tys.insert(MirVal(21), KirScalar::Ptr);
    raw_val_tys.insert(MirVal(22), KirScalar::Ptr);
    raw_val_tys.insert(MirVal(23), KirScalar::Ptr);
    raw_val_tys.insert(MirVal(24), KirScalar::I64);
    raw_val_tys.insert(MirVal(25), KirScalar::I64);
    raw_val_tys.insert(MirVal(26), KirScalar::I64);
    raw_val_tys.insert(MirVal(27), KirScalar::Ptr);
    raw_val_tys.insert(MirVal(28), KirScalar::I64);
    let mut raw_val_ty_names = BTreeMap::new();
    raw_val_ty_names.insert(MirVal(20), "Holder".to_string());
    raw_val_ty_names.insert(MirVal(21), "Bytes".to_string());
    raw_val_ty_names.insert(MirVal(27), "Holder".to_string());
    let mut raw_local_ty_names = BTreeMap::new();
    raw_local_ty_names.insert("r".to_string(), "Holder".to_string());
    let mut raw_origin = BTreeMap::new();
    raw_origin.insert(MirVal(20), "r".to_string());
    let mut raw_mvs_cow = MvsCowInfo::default();
    raw_mvs_cow.val_borrowed_extract.insert(MirVal(21));
    crate::record_cow::promote_conflicting_cow_field_loads(
        &f_raw, &layouts_buf, &sigs, &raw_val_tys, &raw_val_ty_names, &raw_local_ty_names,
        &raw_origin, &empty_set, &empty_set, &empty_strs, &BTreeMap::new(), &mut raw_mvs_cow,
        &empty_strs, None, true,
    );
    assert!(
        raw_mvs_cow.promoted_cow_field_loads.contains(&MirVal(21))
            && !raw_mvs_cow.val_borrowed_extract.contains(&MirVal(21)),
        "raw-ptr derived from FieldLoad(r, buf) across StoreLocal->LoadLocal->__mir_to_int->Add MUST promote MirVal(21): {:?}",
        raw_mvs_cow.promoted_cow_field_loads
    );

    // (F) Codex R9 #1: 2-hop temporary-slot chain (`__io_val_2 -> __mir_inout_1 -> o`) mutating
    //     a nested place while a COW `FieldLoad` rooted at `o` stays live MUST transitively
    //     resolve to `o` and promote the `o`-rooted COW `FieldLoad`!
    let mut layouts_nested = LayoutTables::default();
    layouts_nested.record_fields.insert(
        "Outer".to_string(),
        vec![("mid".to_string(), "Mid".to_string())],
    );
    layouts_nested.record_fields.insert(
        "Mid".to_string(),
        vec![("leaf".to_string(), "Leaf".to_string())],
    );
    layouts_nested.record_fields.insert(
        "Leaf".to_string(),
        vec![("tag".to_string(), "Text".to_string())],
    );
    let mut f_2hop = mk_fn(
        "f_2hop_inout_chain",
        vec![
            MirInst::LoadLocal {
                dst: MirVal(30),
                name: "o".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            },
            MirInst::FieldLoad {
                dst: MirVal(31),
                target: MirVal(30),
                field: "mid".to_string(),
                ty: MirType::Any,
            },
            MirInst::FieldLoad {
                dst: MirVal(32),
                target: MirVal(31),
                field: "leaf".to_string(),
                ty: MirType::Any,
            },
            MirInst::FieldLoad {
                dst: MirVal(33),
                target: MirVal(32),
                field: "tag".to_string(),
                ty: MirType::Any,
            },
            // Hop 1: `__mir_inout_1 <- o.mid`
            MirInst::StoreLocal {
                name: "__mir_inout_1".to_string(),
                val: MirVal(31),
            },
            MirInst::LoadLocal {
                dst: MirVal(34),
                name: "__mir_inout_1".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            },
            MirInst::FieldLoad {
                dst: MirVal(35),
                target: MirVal(34),
                field: "leaf".to_string(),
                ty: MirType::Any,
            },
            // Hop 2: `__io_val_2 <- __mir_inout_1.leaf`
            MirInst::StoreLocal {
                name: "__io_val_2".to_string(),
                val: MirVal(35),
            },
            MirInst::LoadLocal {
                dst: MirVal(36),
                name: "__io_val_2".to_string(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId(0),
            },
            // Call mutates `__io_val_2` via `call_inout_writebacks` while `%33` (`o.mid.leaf.tag`) is live!
            MirInst::Call {
                dst: MirVal(37),
                callee: "replace_leaf".to_string(),
                args: vec![MirVal(36)],
                ty: MirType::Unit,
            },
            MirInst::Call {
                dst: MirVal(38),
                callee: "use_tag".to_string(),
                args: vec![MirVal(33)],
                ty: MirType::Unit,
            },
        ],
    );
    f_2hop
        .call_inout_writebacks
        .insert(MirVal(37), vec![(0, "__io_val_2".to_string())]);
    let mut hop_val_tys = BTreeMap::new();
    let mut hop_val_ty_names = BTreeMap::new();
    for (v, tn) in [
        (30u32, "Outer"),
        (31, "Mid"),
        (32, "Leaf"),
        (33, "Text"),
        (34, "Mid"),
        (35, "Leaf"),
        (36, "Leaf"),
    ] {
        hop_val_tys.insert(MirVal(v), KirScalar::Ptr);
        hop_val_ty_names.insert(MirVal(v), tn.to_string());
    }
    let mut hop_local_ty_names = BTreeMap::new();
    hop_local_ty_names.insert("o".to_string(), "Outer".to_string());
    let mut hop_origin = BTreeMap::new();
    hop_origin.insert(MirVal(30), "o".to_string());
    hop_origin.insert(MirVal(34), "__mir_inout_1".to_string());
    hop_origin.insert(MirVal(36), "__io_val_2".to_string());
    let mut hop_mvs_cow = MvsCowInfo::default();
    hop_mvs_cow.val_borrowed_extract.insert(MirVal(33));
    crate::record_cow::promote_conflicting_cow_field_loads(
        &f_2hop, &layouts_nested, &sigs, &hop_val_tys, &hop_val_ty_names, &hop_local_ty_names,
        &hop_origin, &empty_set, &empty_set, &empty_strs, &BTreeMap::new(), &mut hop_mvs_cow,
        &empty_strs, None, true,
    );
    assert!(
        hop_mvs_cow.promoted_cow_field_loads.contains(&MirVal(33))
            && !hop_mvs_cow.val_borrowed_extract.contains(&MirVal(33)),
        "2-hop temp-slot chain `__io_val_2 -> __mir_inout_1 -> o` MUST transitively promote o-rooted FieldLoad MirVal(33): {:?}",
        hop_mvs_cow.promoted_cow_field_loads
    );
}

#[test]
fn def175_closure_rc_mask_and_callee_owns_cow_param_symmetry() {
    use crate::types::{FnSig, KirRet, KirScalar};
    use std::collections::BTreeSet;

    // 1. `FnSig::callee_owns_cow_param` must fail closed on RO, borrowed, inout, non-Ptr,
    //    raw-ptr-returning, and raw-ptr-escaping parameters (single source of truth across
    //    `drop_ir.rs`, `calls.rs`, `calls_method.rs`, `rc_cleanup.rs`, and `validate.rs`).
    let mut sig = FnSig {
        kir_name: "taut_fn_helper".to_string(),
        params: vec![KirScalar::Ptr, KirScalar::I64],
        ret: KirRet::Scalar(KirScalar::I64),
        inout_indices: BTreeSet::new(),
        param_ty_names: vec!["Bytes".to_string(), "Int".to_string()],
        ret_ty_name: "Int".to_string(),
        is_pure_readonly: false,
        non_escaping_ro_param_mask: 0,
        shell_non_escaping_ro_mask: 0,
        uses_borrowed_cow_params: false,
        raw_ptr_return_param_mask: 0,
        pure_raw_ptr_return_mask: 0,
        raw_ptr_escape_param_mask: 0,
        non_escaping_inplace_inout_param_mask: 0,
        pod_sret: None,
    };
    assert!(sig.callee_owns_cow_param(0), "owned Ptr param must be callee-owned");
    assert!(!sig.callee_owns_cow_param(1), "scalar I64 param is never callee-owned COW");

    let mut s_esc = sig.clone();
    s_esc.raw_ptr_escape_param_mask = 1;
    assert!(!s_esc.callee_owns_cow_param(0), "raw-ptr-escaping param must be caller-owned");

    let mut s_ret = sig.clone();
    s_ret.raw_ptr_return_param_mask = 1;
    assert!(!s_ret.callee_owns_cow_param(0), "raw-ptr-returning param must be caller-owned");

    let mut s_ro = sig.clone();
    s_ro.non_escaping_ro_param_mask = 1;
    assert!(!s_ro.callee_owns_cow_param(0), "RO param must be caller-owned");

    sig.uses_borrowed_cow_params = true;
    assert!(!sig.callee_owns_cow_param(0), "borrowed-param convention must be caller-owned");

    // 2. MIR -> KIR emission: closure capturing scalar + `Bytes` + `Text` must populate
    //    `clo->rc_mask` (offset +32) with ONLY the `TautObj*` capture bits, AND must drop
    //    the temporary `TAG_CLOSURE` handle (`@kova_taut_rc_dec`) after `with_bytes_slice`.
    let src = r#"
record Pair {
    a Int
    b Int
}

extern "C" fn strlen(s Ptr[UInt8]) Int

fn with_bytes_slice[R](buf Bytes, f fn(Ptr[UInt8], Int) R) R {
    f(bytes_ptr(buf), len(buf))
}

fn c_text_len(s Text) Int {
    unsafe { strlen(text_cstr_ptr(s)) }
}

pub fn exercise_closure_and_extern(n Int) Int {
    var b = bytes_new(8)
    b = bytes_push(b, 7)
    let tag = "t_" ++ int_to_text(n)
    let p = Pair { a = n, b = 3 }
    let r1 = with_bytes_slice(b, |ptr, nlen| {
        discard ptr
        nlen + len(tag) + p.a + p.b
    })
    let r2 = c_text_len("v_" ++ int_to_text(n))
    r1 + r2
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-175 test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "DEF-175 verify failed: {:?}", rep.diagnostics);
    let (mir, meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep DEF-175 MIR");
    let kir = crate::emit_kir_from_mir(
        &mir,
        &crate::KirEmitOptions {
            module_name: "def175_closure_and_extern".into(),
            meta: Some(meta),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("DEF-175 KIR emit");

    let ex_start = kir
        .kir_text
        .find("fn @taut_fn_exercise_closure_and_extern(")
        .expect("expected exercise_closure_and_extern in KIR");
    let ex_rest = &kir.kir_text[ex_start..];
    let ex_end = ex_rest.find("\n}\n").unwrap_or(ex_rest.len());
    let ex_body = &ex_rest[..ex_end];
    assert!(
        ex_body.contains("call.ptr<as0> @kova_taut_closure_alloc_tagged(")
            && ex_body.contains("@__kova_drop_clo_0")
            && ex_body.contains("const.i64 32")
            && ex_body.contains("call.void @kova_taut_rc_dec("),
        "DEF-175: closure capturing `Pair` + `Text` must allocate tagged closure with `@__kova_drop_clo_0`, write rc_mask (+32) for `Text`, and drop via @kova_taut_rc_dec:\n{ex_body}"
    );
    assert!(
        !ex_body.contains("%aggraw_"),
        "DEF-175: record `Pair` captured by closure MUST NOT be stack-promoted into `agg_slots`:\n{ex_body}"
    );
    assert!(
        kir.kir_text.contains("fn @__kova_drop_clo_0(i64) -> (i64) cc(c)")
            && kir.kir_text.contains("call.void @__kova_drop_flat_shell("),
        "DEF-175: generated `@__kova_drop_clo_0` must drop captured `Pair` via `@__kova_drop_flat_shell`:\n{}",
        kir.kir_text
    );

    let cl_start = kir
        .kir_text
        .find("fn @taut_fn_c_text_len(")
        .expect("expected c_text_len in KIR");
    let cl_rest = &kir.kir_text[cl_start..];
    let cl_end = cl_rest.find("\n}\n").unwrap_or(cl_rest.len());
    let cl_body = &cl_rest[..cl_end];
    assert!(
        cl_body.contains("call.void @kova_taut_rc_dec("),
        "DEF-175: extern \"C\" wrapper `c_text_len` must own and drop its `Text` param after C call:\n{cl_body}"
    );
}

#[test]
fn def176_forced_clone_field_store_prunes_field_rmw_guards_and_prevents_double_free() {
    // Reproduces Carve `finalize_record_decl` (`DEF-176`): an `inout` record with a live
    // borrowed sibling field (`tag`) across a `List[Item]` field push whose value expression
    // contains a short-circuit `&&` (crossing basic blocks). Because `RecRcPlan` refuses
    // `inplace_unmanaged_field_stores` (forcing `emit_rec_rc_inc` + clone + drop of old parent),
    // `prune_forced_clone_field_rmw_guards` MUST prune `field_rmw_guarded_parent` so `push`
    // emits an unconditional `@kova_taut_rc_inc` rather than `@kova_taut_rc_inc_if_rec_shared`.
    let src = r#"
record Item {
    name Text
    flag Bool
    val Int
}

record State {
    items List[Item]
    tag Text
    flags List[Bool]
}

fn has_flag(s State, idx Int) Bool {
    if idx >= 0 && idx < len(s.flags) { s.flags[idx] } else { false }
}

pub fn push_with_live_borrow(inout s State, idx Int, cond Bool) Int {
    let keep = s.tag
    s.items.push(Item {
        name = "g_" ++ int_to_text(idx),
        flag = has_flag(s, idx) && cond,
        val = idx + 10,
    })
    len(keep) + len(s.items)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-176 test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "DEF-176 verify failed: {:?}", rep.diagnostics);
    let (mir, meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep DEF-176 MIR");
    let kir = crate::emit_kir_from_mir(
        &mir,
        &crate::KirEmitOptions {
            module_name: "def176_forced_clone_field_rmw".into(),
            meta: Some(meta),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("DEF-176 KIR emit");

    let start = kir
        .kir_text
        .find("fn @taut_fn_push_with_live_borrow(")
        .expect("expected push_with_live_borrow in KIR");
    let rest = &kir.kir_text[start..];
    let end = rest.find("\n}\n").unwrap_or(rest.len());
    let body = &rest[..end];
    // Whenever `push_with_live_borrow` forces a record clone + drop of old parent (`__kova_drop_rec_State`),
    // it MUST NOT guard the list push with `@kova_taut_rc_inc_if_rec_shared` (which leaves rc==1 and
    // causes `@__kova_drop_rec_State` to free the live mutated list out from under the cloned parent!).
    if body.contains("@__kova_drop_rec_State(") {
        assert!(
            !body.contains("@kova_taut_rc_inc_if_rec_shared("),
            "DEF-176: forced-clone FieldStore MUST prune `field_rmw_guarded_parent` and emit unconditional `@kova_taut_rc_inc`:\n{body}"
        );
        assert!(
            body.contains("call.void @kova_taut_rc_inc("),
            "DEF-176: expected unconditional `@kova_taut_rc_inc` before list push:\n{body}"
        );
    }
}

#[test]
fn def175_def176_r2_p0_p1_soundness_unit_gates() {
    // Verifies:
    // 1. P0-1: `fn(Int) Text` return type inferred & dropped in `apply_len`; `fn(Bytes) Ptr[UInt8]`
    //    and `fn(MutPtr[Int], Bytes) Int` fail closed and do NOT prematurely drop `Bytes`.
    // 2. P0-3: User-defined `fn with_bytes_slice` outside `std/ffi/ffi.taut` is NOT in
    //    `meta.std_ffi_scoped_view_fns` and MUST NOT drop its `Bytes` arg inside `with_bytes_slice`.
    // 3. P1-1: `extern "C"` with `MutPtr` out-param sets `raw_ptr_escaped_non_ret` (no premature drop).
    // 4. P1-2: Closure & `Cell` capturing `List[Item]` emit `@kova_taut_{closure,cell}_alloc_tagged`
    //    with `@__kova_drop_{clo,cell}_*` delegating to `@__kova_drop_list_Item`.
    // 5. P1-3: `AddrOfLocal` before `FieldLoad` prevents field-RMW guard on intervening call.
    let src = r#"
record Item {
    name Text
    val Int
}

record Holder {
    items List[Item]
    tag Int
}

extern "C" fn c_stash_ptr(slot MutPtr[Int], p Ptr[UInt8]) Int

pub fn apply_len(f fn(Int) Text, x Int) Int {
    len(f(x))
}

pub fn read_via_fn(f fn(Bytes) Ptr[UInt8]) Int {
    let p = f(bytes_filled(8, 77))
    unsafe { ptr_read(p).as!(Int) }
}

pub fn stash_via_fn(f fn(MutPtr[Int], Bytes) Int, slot MutPtr[Int]) Int {
    discard f(slot, bytes_filled(8, 66))
    unsafe { ptr_read(ptr_read(slot.as(Ptr[Int])).as(Ptr[UInt8])).as!(Int) }
}

pub fn with_bytes_slice(b Bytes, f fn(Ptr[UInt8], Int) Ptr[UInt8]) Ptr[UInt8] {
    f(bytes_ptr(b), len(b))
}

pub fn c_stash_wrapper(slot MutPtr[Int], b Bytes) Int {
    unsafe { c_stash_ptr(slot, bytes_ptr(b)) }
}

pub fn capture_list_and_cell(n Int) Int {
    let xs List[Item] = [Item { name = "a_" ++ int_to_text(n), val = n }]
    var mut_xs List[Item] = [Item { name = "b_" ++ int_to_text(n), val = n + 1 }]
    let f = |k Int| {
        mut_xs = [Item { name = "c_" ++ int_to_text(k), val = k }]
        len(xs) + len(mut_xs)
    }
    f(n + 2)
}

fn touch_ptr(p MutPtr[Holder]) Item {
    discard p
    Item { name = "z", val = 1 }
}

pub fn push_after_addr_of(inout h Holder) Int {
    let sp = unsafe { mut_ptr_of(h) }
    h.items.push(touch_ptr(sp))
    len(h.items)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse R2 soundness unit test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "R2 soundness verify failed: {:?}", rep.diagnostics);
    let (mir, meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep R2 MIR");
    assert!(
        !meta.std_ffi_scoped_view_fns.contains("with_bytes_slice"),
        "P0-3: user-defined `with_bytes_slice` MUST NOT be registered in std_ffi_scoped_view_fns"
    );
    let kir = crate::emit_kir_from_mir(
        &mir,
        &crate::KirEmitOptions {
            module_name: "r2_soundness_gates".into(),
            meta: Some(meta.clone()),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("R2 KIR emit");

    let fn_body = |name: &str| -> &str {
        let marker = format!("fn @taut_fn_{name}(");
        let start = kir
            .kir_text
            .find(&marker)
            .unwrap_or_else(|| panic!("missing `{marker}` in KIR"));
        let rest = &kir.kir_text[start..];
        let end = rest.find("\n}\n").unwrap_or(rest.len());
        &rest[..end]
    };

    // P0-1: `apply_len` must drop the returned `Text` via `@kova_taut_rc_dec`.
    let apply_body = fn_body("apply_len");
    assert!(
        apply_body.contains("call.void @kova_taut_rc_dec("),
        "P0-1: apply_len(fn(Int) Text) must drop returned Text:\n{apply_body}"
    );
    // P0-1: `read_via_fn` and `stash_via_fn` MUST NOT drop `Bytes` right after `call_indirect` before reading!
    for fname in ["read_via_fn", "stash_via_fn"] {
        let b = fn_body(fname);
        let ci = b.find("call_indirect.").expect("expected call_indirect");
        let after_ci = &b[ci..];
        assert!(
            !after_ci.contains("call.void @kova_taut_rc_dec("),
            "P0-1: `{fname}` MUST NOT prematurely drop Bytes argument:\n{b}"
        );
    }
    // P0-3: user `with_bytes_slice` MUST NOT drop `b`!
    let wbs_body = fn_body("with_bytes_slice");
    assert!(
        !wbs_body.contains("call.void @kova_taut_rc_dec("),
        "P0-3: user-defined `with_bytes_slice` returning Ptr MUST NOT drop `b`:\n{wbs_body}"
    );
    // P1-1: `c_stash_wrapper` (extern "C" with MutPtr) MUST NOT drop `b`!
    let csw_body = fn_body("c_stash_wrapper");
    assert!(
        !csw_body.contains("call.void @kova_taut_rc_dec("),
        "P1-1: extern \"C\" wrapper with MutPtr out-param MUST NOT drop `b`:\n{csw_body}"
    );
    // P1-2: `capture_list_and_cell` emits tagged closure + tagged cell delegating to `@__kova_drop_list_Item`.
    let clc_body = fn_body("capture_list_and_cell");
    assert!(
        clc_body.contains("@kova_taut_closure_alloc_tagged(")
            && clc_body.contains("@kova_taut_cell_alloc_tagged("),
        "P1-2: expected tagged closure & tagged cell allocation:\n{clc_body}"
    );
    assert!(
        kir.kir_text.contains("@__kova_drop_list_Item("),
        "P1-2: expected `@__kova_drop_list_Item` in generated closure/cell destructors"
    );
    // P1-3: Perf Pass #1 evaluates `touch_ptr(sp)` BEFORE loading `h.items`, so the normal MIR has
    // zero intervening call between `FieldLoad(h, "items")` and `push`. Verify that ordering AND
    // stress-test `local_mutated_between_cfg` (`AddrOfLocal` soundness gate) on the adversarial MIR
    // where `LoadLocal(h)` + `FieldLoad(h, "items")` precede the intervening `touch_ptr(sp)` call.
    let paa_body = fn_body("push_after_addr_of");
    let tp_pos = paa_body
        .find("@taut_fn_touch_ptr(")
        .expect("P1-3: expected call to touch_ptr");
    let push_pos = paa_body
        .find("@__kova_mk_list_push_ptr(")
        .expect("P1-3: expected call to __kova_mk_list_push_ptr");
    assert!(
        tp_pos < push_pos,
        "P1-3: expected touch_ptr before push:\n{paa_body}"
    );
    let mut adv_mir = mir.clone();
    for f in &mut adv_mir.functions {
        if f.name == "push_after_addr_of" {
            let bb = &mut f.blocks[0];
            let tp_idx = bb
                .insts
                .iter()
                .position(|i| matches!(i, taut_mir::MirInst::Call { callee, .. } if callee == "touch_ptr"))
                .expect("find touch_ptr call in push_after_addr_of MIR");
            let fl_idx = bb
                .insts
                .iter()
                .position(|i| matches!(i, taut_mir::MirInst::FieldLoad { field, .. } if field == "items"))
                .expect("find FieldLoad(h, items) in push_after_addr_of MIR");
            assert!(
                tp_idx < fl_idx,
                "Perf Pass #1 should place touch_ptr before FieldLoad(h, items)"
            );
            let fl_target = match &bb.insts[fl_idx] {
                taut_mir::MirInst::FieldLoad { target, .. } => *target,
                _ => unreachable!(),
            };
            let ll_idx = bb
                .insts
                .iter()
                .position(|i| matches!(i, taut_mir::MirInst::LoadLocal { dst, .. } if *dst == fl_target))
                .expect("find LoadLocal(h) before FieldLoad(h, items)");
            let fl_inst = bb.insts.remove(fl_idx);
            let ll_inst = bb.insts.remove(ll_idx);
            bb.insts.insert(tp_idx, fl_inst);
            bb.insts.insert(tp_idx, ll_inst);
        }
    }
    let adv_kir = crate::emit_kir_from_mir(
        &adv_mir,
        &crate::KirEmitOptions {
            module_name: "r2_soundness_gates_p1_3_adv".into(),
            meta: Some(meta),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("P1-3 adversarial KIR emit");
    let paa_adv_start = adv_kir
        .kir_text
        .find("fn @taut_fn_push_after_addr_of(")
        .expect("missing adversarial push_after_addr_of");
    let paa_adv_rest = &adv_kir.kir_text[paa_adv_start..];
    let paa_adv_body = &paa_adv_rest[..paa_adv_rest.find("\n}\n").unwrap_or(paa_adv_rest.len())];
    assert!(
        !paa_adv_body.contains("@kova_taut_rc_inc_if_rec_shared("),
        "P1-3: `AddrOfLocal` on `h` MUST disable field-RMW guard across intervening call:\n{paa_adv_body}"
    );

    // P0-2: Direct MIR test of `get_ptr_and_replace(owner, inout owner)` where arg 0 aliases
    // the `inout` param AND callee returns a raw ptr derived from arg 0: MUST NOT emit
    // `@kova_taut_rc_dec` immediately after `call.ptr<as0> @taut_fn_get_ptr_and_replace`!
    let p02_src = r#"
pub fn get_ptr_and_replace(b Bytes, inout owner Bytes) Ptr[UInt8] {
    owner = bytes_filled(4, 0)
    bytes_ptr(b)
}
pub fn caller_placeholder() Int {
    var owner = bytes_filled(8, 77)
    let alias = bytes_filled(8, 55)
    let p = get_ptr_and_replace(alias, owner)
    unsafe { ptr_read(p).as!(Int) }
}
"#;
    let p02_prog = taut_syntax::parse(p02_src).expect("parse P0-2 test");
    let p02_rep = taut_verify::check_program(&p02_prog);
    assert!(p02_rep.ok, "P0-2 verify failed: {:?}", p02_rep.diagnostics);
    let (mut p02_mir, p02_meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&p02_prog, &p02_rep, None).expect("prep P0-2 MIR");
    // Rewrite `LoadLocal { name: "alias" }` -> `LoadLocal { name: "owner" }` in `caller_placeholder`
    // so arg 0 directly aliases `inout` arg 1 (`owner`) at MIR level!
    for f in &mut p02_mir.functions {
        if f.name == "caller_placeholder" {
            for bb in &mut f.blocks {
                for inst in &mut bb.insts {
                    if let taut_mir::MirInst::LoadLocal { name, .. } = inst
                        && name == "alias"
                    {
                        *name = "owner".to_string();
                    }
                }
            }
        }
    }
    let p02_kir = crate::emit_kir_from_mir(
        &p02_mir,
        &crate::KirEmitOptions {
            module_name: "p02_inout_alias_raw_ptr".into(),
            meta: Some(p02_meta),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("P0-2 KIR emit");
    let cp_start = p02_kir
        .kir_text
        .find("fn @taut_fn_caller_placeholder(")
        .expect("missing caller_placeholder");
    let cp_rest = &p02_kir.kir_text[cp_start..];
    let cp_body = &cp_rest[..cp_rest.find("\n}\n").unwrap_or(cp_rest.len())];
    let call_pos = cp_body
        .find("@taut_fn_get_ptr_and_replace(")
        .expect("missing call to get_ptr_and_replace");
    let read_pos = cp_body
        .find("load.i8")
        .or_else(|| cp_body.find("@kova_taut_ptr_read_u8("))
        .expect("missing pointer read after get_ptr_and_replace");
    let between = &cp_body[call_pos..read_pos];
    assert!(
        !between.contains("call.void @kova_taut_rc_dec("),
        "P0-2: MUST NOT emit post-call `@kova_taut_rc_dec` between `get_ptr_and_replace(owner, owner)` and pointer dereference:\n{cp_body}"
    );
}

#[test]
fn def175_r3_safe_load_index_inout_alias_and_mt_closure_share_unit_gates() {
    // 1. R3 P0-3: Untraced `LoadIndex` (`xs[0]`, `val_borrowed_extract`) passed alongside `inout xs`
    //    to BOTH 100% safe `clear_and_len(s, inout xs)` (MUST rc_inc before AND rc_dec after for
    //    zero UAF + live=0!) and raw-ptr-returning `get_ptr_and_clear(b, inout bs)` (MUST rc_inc
    //    before and MUST NOT rc_dec before pointer dereference!).
    let src = r#"
pub fn clear_and_len(s Text, inout xs List[Text]) Int {
    xs = []
    len(s)
}

pub fn get_ptr_and_clear(b Bytes, inout bs List[Bytes]) Ptr[UInt8] {
    bs = []
    bytes_ptr(b)
}

pub fn test_safe_and_raw(n Int) Int {
    var xs List[Text] = ["hello_" ++ int_to_text(n)]
    var other_xs List[Text] = ["world_" ++ int_to_text(n)]
    let a = clear_and_len(other_xs[0], xs)
    var bs List[Bytes] = [bytes_filled(8, 77)]
    var other_bs List[Bytes] = [bytes_filled(8, 88)]
    let p = get_ptr_and_clear(other_bs[0], bs)
    a + (unsafe { ptr_read(p).as!(Int) })
}
"#;
    let prog = taut_syntax::parse(src).expect("parse R3 P0-3 test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "R3 P0-3 verify failed: {:?}", rep.diagnostics);
    let (mut mir, meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep R3 P0-3 MIR");
    // Rewrite `other_xs` -> `xs` and `other_bs` -> `bs` at MIR level so `xs[0]` / `bs[0]` directly
    // alias `inout xs` / `inout bs` as untraced `LoadIndex` extracts!
    for f in &mut mir.functions {
        if f.name == "test_safe_and_raw" {
            for bb in &mut f.blocks {
                for inst in &mut bb.insts {
                    if let taut_mir::MirInst::LoadLocal { name, .. } = inst {
                        if name == "other_xs" {
                            *name = "xs".to_string();
                        } else if name == "other_bs" {
                            *name = "bs".to_string();
                        }
                    }
                }
            }
        }
    }
    let kir = crate::emit_kir_from_mir(
        &mir,
        &crate::KirEmitOptions {
            module_name: "r3_p03_load_index_inout".into(),
            meta: Some(meta),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("R3 P0-3 KIR emit");
    let start = kir
        .kir_text
        .find("fn @taut_fn_test_safe_and_raw(")
        .expect("missing test_safe_and_raw");
    let rest = &kir.kir_text[start..];
    let body = &rest[..rest.find("\n}\n").unwrap_or(rest.len())];
    let cl_pos = body
        .find("@taut_fn_clear_and_len(")
        .expect("missing clear_and_len call");
    let gpc_pos = body
        .find("@taut_fn_get_ptr_and_clear(")
        .expect("missing get_ptr_and_clear call");
    let read_pos = body[gpc_pos..]
        .find("load.i8")
        .or_else(|| body[gpc_pos..].find("@kova_taut_ptr_read_u8("))
        .map(|off| gpc_pos + off)
        .expect("missing pointer load after get_ptr_and_clear");
    assert!(
        body[..cl_pos].contains("call.void @kova_taut_rc_inc("),
        "R3 P0-3: safe `clear_and_len(xs[0], xs)` MUST emit `@kova_taut_rc_inc` on untraced `xs[0]` before call:\n{body}"
    );
    assert!(
        body[cl_pos..gpc_pos].contains("call.void @kova_taut_rc_dec("),
        "R3 P0-3: safe `clear_and_len(xs[0], xs)` MUST release anti-aliasing `+1` after call for live=0:\n{body}"
    );
    assert!(
        body[cl_pos..gpc_pos].contains("call.void @kova_taut_rc_inc("),
        "R3 P0-3: `get_ptr_and_clear(bs[0], bs)` MUST emit `@kova_taut_rc_inc` on untraced `bs[0]` before call:\n{body}"
    );
    assert!(
        !body[gpc_pos..read_pos].contains("call.void @kova_taut_rc_dec("),
        "R3 P0-3: `get_ptr_and_clear(bs[0], bs)` MUST NOT drop `bs[0]` before pointer dereference:\n{body}"
    );

    // 2. R3 P1-2: Cross-thread closure capturing `List[Item]` + `Item` + `Option[Text]` emits
    //    freeze helpers (`__kova_freeze_list_Item`, `__kova_freeze_rec_Item`, `__kova_freeze_enum_0`)
    //    before publishing into a thread-spawned closure.
    let mt_src = r#"
record Item {
    name Text
    val Int
}

pub fn spawn_custom(n Int) Int {
    let xs List[Item] = [Item { name = "x_" ++ int_to_text(n), val = n }]
    let rec = Item { name = "r_" ++ int_to_text(n), val = n + 1 }
    let opt Option[Text] = Some("o_" ++ int_to_text(n))
    let f = || {
        let ol = match opt { Some(s) => len(s), None => 0 }
        len(xs) + rec.val + ol
    }
    thread_spawn(f)
}

pub fn spawn_var_cell_list(n Int) Int {
    var xs List[Item] = [Item { name = "v_" ++ int_to_text(n), val = n }]
    let f = || {
        if n < 0 { xs = [] }
        len(xs) + len(xs[0].name)
    }
    thread_spawn(f)
}
"#;
    let mt_prog = taut_syntax::parse(mt_src).expect("parse R3 P1-2 test");
    let mt_rep = taut_verify::check_program(&mt_prog);
    assert!(mt_rep.ok, "R3 P1-2 verify failed: {:?}", mt_rep.diagnostics);
    let (mt_mir, mt_meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&mt_prog, &mt_rep, None).expect("prep R3 P1-2 MIR");
    let mt_kir = crate::emit_kir_from_mir(
        &mt_mir,
        &crate::KirEmitOptions {
            module_name: "r3_p12_mt_closure_share".into(),
            meta: Some(mt_meta),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("R3 P1-2 KIR emit");
    let mt_start = mt_kir
        .kir_text
        .find("fn @taut_fn_spawn_custom(")
        .expect("missing spawn_custom");
    let mt_rest = &mt_kir.kir_text[mt_start..];
    let mt_body = &mt_rest[..mt_rest.find("\n}\n").unwrap_or(mt_rest.len())];
    assert!(
        mt_body.contains("call.void @__kova_freeze_list_Item(")
            && mt_body.contains("call.void @__kova_freeze_rec_Item(")
            && mt_body.contains("call.void @__kova_freeze_enum_"),
        "R3 P1-2: cross-thread closure capturing List[Item]/Item/Option[Text] must freeze custom captures:\n{mt_body}"
    );
    let cell_start = mt_kir
        .kir_text
        .find("fn @taut_fn_spawn_var_cell_list(")
        .expect("missing spawn_var_cell_list");
    let cell_rest = &mt_kir.kir_text[cell_start..];
    let cell_body = &cell_rest[..cell_rest.find("\n}\n").unwrap_or(cell_rest.len())];
    assert!(
        cell_body.contains("kova_taut_cell_alloc_tagged")
            && cell_body.contains("call.void @__kova_freeze_list_Item("),
        "R4 P1: cross-thread closure capturing var `Cell[List[Item]]` must freeze payload at +40:\n{cell_body}"
    );
}

#[test]
fn exit_epilogue_drops_avoid_quadratic_sdrop_cfg_explosion_while_overwrites_keep_cold_guard() {
    let src = r#"
pub fn multi_exit_managed(k Int) Int {
    var a List[Int] = [1, 2]
    var b List[Int] = [3, 4]
    var c List[Int] = [5, 6]
    if k == 0 { return len(a) }
    if k == 1 { return len(b) }
    if k == 2 { return len(c) }
    if k == 3 {
        a = [7, 8, 9]
        return len(a) + len(b)
    }
    len(a) + len(b) + len(c)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse multi_exit_managed");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
    let (mir, meta) =
        crate::prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None).expect("prep MIR");
    let kir = crate::emit_kir_from_mir(
        &mir,
        &crate::KirEmitOptions {
            module_name: "exit_sdrop_cfg_guard".into(),
            meta: Some(meta),
            ..crate::KirEmitOptions::default()
        },
    )
    .expect("emit KIR");
    let start = kir
        .kir_text
        .find("fn @taut_fn_multi_exit_managed(")
        .expect("missing multi_exit_managed");
    let rest = &kir.kir_text[start..];
    let body = &rest[..rest.find("\n}\n").unwrap_or(rest.len())];
    // Overwrite `a = [7, 8, 9]` keeps its 1 `sdrop_` cold guard, whereas the 5 return epilogues
    // (dropping 3 locals each = 15 drops) MUST emit straight-line `@kova_taut_rc_dec` calls
    // rather than 15 x 2 = 30 extra `sdrop_` basic blocks.
    let sdrop_done_blocks = body
        .lines()
        .filter(|l| {
            let t = l.trim();
            t.starts_with("sdrop_done_") && t.ends_with(':')
        })
        .count();
    assert_eq!(
        sdrop_done_blocks, 1,
        "expected exactly 1 overwrite sdrop_done_ block and 0 exit-epilogue sdrop blocks (got {sdrop_done_blocks}):\n{body}"
    );
    assert!(
        body.contains("call.void @kova_taut_rc_dec("),
        "expected managed slot drops in multi_exit_managed:\n{body}"
    );
}
