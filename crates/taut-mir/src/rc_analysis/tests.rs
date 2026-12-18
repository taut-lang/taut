//! Unit & fault-injection tests for `taut-mir::rc_analysis` & `verify_mir_rc_plan`.

use super::*;
use crate::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirType, MirVal, lower_program_to_mir};
use std::collections::{BTreeMap, BTreeSet};

struct SimpleTestHooks {
    fn_ret_rc: bool,
    rc_slots: BTreeSet<String>,
    rc_vals: BTreeSet<MirVal>,
    load_locals: BTreeMap<MirVal, String>,
    rmw_loads: BTreeSet<MirVal>,
    custom_drop_enums: BTreeSet<MirVal>,
}

impl SimpleTestHooks {
    fn from_mir(mfn: &MirFunction, reachable: &[usize], rc_slots: &[&str], fn_ret_rc: bool) -> Self {
        let rc_slot_set: BTreeSet<String> = rc_slots.iter().map(|s| s.to_string()).collect();
        let mut load_locals = BTreeMap::new();
        let mut rc_vals = BTreeSet::new();
        for &bi in reachable {
            for bp in &mfn.blocks[bi].params {
                if matches!(bp.ty, MirType::Any | MirType::Text) {
                    rc_vals.insert(bp.val);
                }
            }
            for inst in &mfn.blocks[bi].insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } => {
                        load_locals.insert(*dst, name.clone());
                        if rc_slot_set.contains(name) {
                            rc_vals.insert(*dst);
                        }
                    }
                    MirInst::AllocList { dst, .. }
                    | MirInst::AllocRecord { dst, .. }
                    | MirInst::AllocTuple { dst, .. }
                    | MirInst::AllocEnum { dst, .. }
                    | MirInst::FieldStore { dst, .. }
                    | MirInst::ConstText { dst, .. } => {
                        rc_vals.insert(*dst);
                    }
                    MirInst::FieldLoad { dst, ty, .. }
                    | MirInst::TupleLoad { dst, ty, .. }
                    | MirInst::EnumFieldLoad { dst, ty, .. } => {
                        if matches!(ty, MirType::Any | MirType::Text) {
                            rc_vals.insert(*dst);
                        }
                    }
                    MirInst::Call { dst, callee, .. } => {
                        if matches!(callee.as_str(), "push" | "list_push" | "bytes_new" | "str_concat") {
                            rc_vals.insert(*dst);
                        }
                    }
                    MirInst::BinOp { dst, op, .. } if op == "Concat" => {
                        rc_vals.insert(*dst);
                    }
                    _ => {}
                }
            }
        }
        Self {
            fn_ret_rc,
            rc_slots: rc_slot_set,
            rc_vals,
            load_locals,
            rmw_loads: BTreeSet::new(),
            custom_drop_enums: BTreeSet::new(),
        }
    }
}

impl MirRcHooks for SimpleTestHooks {
    fn fn_returns_rc(&self) -> bool {
        self.fn_ret_rc
    }
    fn is_slot_rc(&self, slot: &str) -> bool {
        self.rc_slots.contains(slot)
    }
    fn is_slot_fixed_array(&self, _slot: &str) -> bool {
        false
    }
    fn is_val_rc(&self, v: MirVal) -> bool {
        self.rc_vals.contains(&v)
    }
    fn is_val_fixed_array(&self, _v: MirVal) -> bool {
        false
    }
    fn is_mixed_discard_bp(&self, _v: MirVal) -> bool {
        false
    }
    fn load_local_name(&self, v: MirVal) -> Option<&str> {
        self.load_locals.get(&v).map(String::as_str)
    }
    fn load_local_names(&self) -> &BTreeMap<MirVal, String> {
        &self.load_locals
    }
    fn const_int_val(&self, _v: MirVal) -> Option<i64> {
        None
    }
    fn is_rmw_move_out_load(&self, dst: MirVal) -> bool {
        self.rmw_loads.contains(&dst)
    }
    fn is_fresh_field_load(&self, _dst: MirVal, _target: MirVal) -> bool {
        false
    }
    fn is_fresh_index_load(&self, _dst: MirVal, _target: MirVal, _index: MirVal) -> bool {
        false
    }
    fn call_returns_fresh_rc(&self, callee: &str, _args_len: usize, dst: MirVal) -> bool {
        matches!(callee, "push" | "list_push" | "bytes_new" | "str_concat")
            || self.rc_vals.contains(&dst)
    }
    fn is_consuming_first_arg_call(&self, callee: &str) -> bool {
        matches!(callee, "push" | "list_push" | "list_pop_shrink")
    }
    fn call_arg_is_slot_backed_inout(&self, _callee: &str, _arg_idx: usize) -> bool {
        false
    }
    fn alloc_record_field_is_rc(&self, _record: &str, _field: &str) -> bool {
        true
    }
    fn alloc_list_elem_is_rc(&self, _list_dst: MirVal, _elems: &[MirVal], elem_val: MirVal) -> bool {
        self.rc_vals.contains(&elem_val)
    }
    fn field_store_val_is_rc(&self, _target: MirVal, _field: &str) -> bool {
        true
    }
    fn store_index_takes_owned_elem(&self, _target_slot: &str, val: MirVal) -> bool {
        self.rc_vals.contains(&val)
    }
    fn store_index_slot_allows_move_out(&self, _target_slot: &str) -> bool {
        true
    }
    fn push_elem_is_rc(&self, _list_val: MirVal, elem_val: MirVal) -> bool {
        self.rc_vals.contains(&elem_val)
    }
    fn enum_val_has_custom_drop(&self, enum_val: MirVal) -> bool {
        self.custom_drop_enums.contains(&enum_val)
    }
}

#[test]
fn rc_plan_and_verifier_accept_valid_and_reject_fault_injections() {
    let src = r#"
fn push_and_return(flag Bool) List[Int] {
    var xs = [1, 2, 3]
    if flag {
        xs = push(xs, 4)
    }
    xs
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let mir = lower_program_to_mir(&prog);
    let mfn = mir
        .functions
        .iter()
        .find(|f| f.name == "push_and_return")
        .expect("push_and_return");
    let reachable = compute_reachable_rpo(mfn);
    let hooks = SimpleTestHooks::from_mir(mfn, &reachable, &["xs"], true);
    let cfg = MirRcConfig {
        params: vec![("flag".into(), false)],
        ..MirRcConfig::default()
    };
    let plan = analyze_mir_rc_plan(mfn, &reachable, &hooks, cfg)
        .expect("computed plan must satisfy all 9 RC invariants");
    verify_mir_rc_plan(mfn, &reachable, &plan)
        .expect("computed plan must satisfy all 9 RC invariants");
    assert!(
        !plan.slot_move_outs.is_empty() || !plan.move_sites.is_empty(),
        "expected move-out or move site for zero-CoW push/return"
    );

    // Fault 1: Double-move of a FreshOwned SSA value.
    let fresh_v = *plan
        .val_ownership
        .iter()
        .find(|(_, o)| **o == ValOwnership::FreshOwned)
        .expect("at least one FreshOwned value")
        .0;
    let mut bad1 = plan.clone();
    bad1.move_sites.insert((ConsumeSite::Inst(99, 0, 0), fresh_v));
    bad1.move_sites.insert((ConsumeSite::Inst(99, 1, 0), fresh_v));
    assert!(
        verify_mir_rc_plan(mfn, &reachable, &bad1).is_err(),
        "double-move must be rejected fail-closed"
    );

    // Fault 2: Conflicting move + inline drop on the same FreshOwned value.
    let mut bad2 = plan.clone();
    bad2.move_sites.insert((ConsumeSite::Inst(0, 0, 0), fresh_v));
    bad2.drops_after_inst.entry((0, 0)).or_default().push(fresh_v);
    assert!(
        verify_mir_rc_plan(mfn, &reachable, &bad2).is_err(),
        "move + drop conflict must be rejected fail-closed"
    );

    // Fault 3: Unaccounted FreshOwned value (leak).
    let mut bad3 = plan.clone();
    bad3.move_sites.retain(|(_, v)| *v != fresh_v);
    bad3.spilled_owned_slots.remove(&fresh_v);
    for vs in bad3.drops_after_inst.values_mut() {
        vs.retain(|v| *v != fresh_v);
    }
    for vs in bad3.drops_before_term.values_mut() {
        vs.retain(|v| *v != fresh_v);
    }
    assert!(
        verify_mir_rc_plan(mfn, &reachable, &bad3).is_err(),
        "leaked FreshOwned value must be rejected fail-closed"
    );

    // Fault 4: Moving out of a non-owned BorrowedParamRc slot.
    let mut bad4 = plan.clone();
    bad4.slot_ownership
        .insert("p_borrowed".into(), SlotOwnership::BorrowedParamRc);
    bad4.slot_move_outs
        .insert((ConsumeSite::Inst(0, 0, 0), fresh_v), "p_borrowed".into());
    assert!(
        verify_mir_rc_plan(mfn, &reachable, &bad4).is_err(),
        "moving out of BorrowedParamRc must be rejected fail-closed"
    );

    // Fault 5: Duplicate slot in exit_drop_slots.
    let mut bad5 = plan.clone();
    bad5.exit_drop_slots.push("xs".into());
    bad5.exit_drop_slots.push("xs".into());
    assert!(
        verify_mir_rc_plan(mfn, &reachable, &bad5).is_err(),
        "duplicate exit_drop_slots entry must be rejected fail-closed"
    );
}

#[test]
fn rmw_move_out_pass_c_rejects_preexisting_alias_and_accepts_disjoint_update() {
    // Clean `b.xs = push(b.xs, 7)` with zero alias observation -> Pass C accepts `FieldLoad(b, "xs")`.
    let clean_src = r#"
record BoxList {
    xs List[Int]
}
fn append_clean(inout b BoxList) Int {
    b.xs = push(b.xs, 7)
    len(b.xs)
}
"#;
    let prog = taut_syntax::parse(clean_src).expect("parse");
    let mir = lower_program_to_mir(&prog);
    let mfn = mir
        .functions
        .iter()
        .find(|f| f.name == "append_clean")
        .expect("append_clean");
    let reach = compute_reachable_rpo(mfn);
    let policy = RmwMoveOutPolicy {
        leaf_supported: &|inst, _| matches!(inst, MirInst::FieldLoad { .. }),
        is_consuming_first_arg: &|c| matches!(c, "push" | "list_push"),
        is_val_rc: &|_| true,
        override_val_local_origin: None,
        precomputed_use_counts: None,
        dedup_pass_a_per_block: false,
        enable_pass_c: true,
        enable_single_trap_chains: true,
    };
    let clean_res = find_rmw_move_out_loads(mfn, &reach, &policy);
    assert!(
        !clean_res.is_empty(),
        "clean `b.xs = push(b.xs, 7)` must qualify for zero-CoW RMW move-out"
    );

    // Pre-existing alias `let snap = b` passed into arg computation `push(b.xs, peek(snap))`
    // MUST be rejected fail-closed by `compute_local_alias_vals`!
    let aliased_src = r#"
record BoxList {
    xs List[Int]
}
fn peek(b BoxList) Int {
    len(b.xs)
}
fn append_aliased(inout b BoxList) Int {
    let snap = b
    b.xs = push(b.xs, peek(snap))
    len(b.xs)
}
"#;
    let prog2 = taut_syntax::parse(aliased_src).expect("parse");
    let mir2 = lower_program_to_mir(&prog2);
    let mfn2 = mir2
        .functions
        .iter()
        .find(|f| f.name == "append_aliased")
        .expect("append_aliased");
    let reach2 = compute_reachable_rpo(mfn2);
    let aliased_res = find_rmw_move_out_loads(mfn2, &reach2, &policy);
    assert!(
        aliased_res.is_empty(),
        "pre-existing alias observation during `b.xs = push(b.xs, peek(snap))` must reject RMW move-out, got {:?}",
        aliased_res
    );

    // Regression test for Codex R1 P1 #2:
    // Extracting an element `let t = b.xs[0]` and pushing it back via `b.xs = push(b.xs, t)`
    // MUST still qualify for zero-CoW Pass C move-out (element extraction does NOT alias `b`).
    let elem_push_src = r#"
record BoxText {
    xs List[Text]
}
fn dup_first(inout b BoxText) Int {
    let t = b.xs[0]
    b.xs = push(b.xs, t)
    len(b.xs)
}
"#;
    let prog3 = taut_syntax::parse(elem_push_src).expect("parse");
    let mir3 = lower_program_to_mir(&prog3);
    let mfn3 = mir3
        .functions
        .iter()
        .find(|f| f.name == "dup_first")
        .expect("dup_first");
    let reach3 = compute_reachable_rpo(mfn3);
    let elem_res = find_rmw_move_out_loads(mfn3, &reach3, &policy);
    assert!(
        !elem_res.is_empty(),
        "`let t = b.xs[0]; b.xs = push(b.xs, t)` must qualify for Pass C zero-CoW RMW move-out"
    );

    // Opaque wrapper call (`let w = wrap(b); let b2 = w.0`) MUST still be detected as an alias
    // of `b` so `b.xs = push(b.xs, b2.xs[0])` cannot observe a NULL hole in `b.xs`.
    let wrapped_src = r#"
record BoxText {
    xs List[Text]
}
fn wrap(b BoxText) (BoxText, Int) {
    (b, 1)
}
fn dup_via_wrapped_alias(inout b BoxText) Int {
    let w = wrap(b)
    let b2 = w.0
    b.xs = push(b.xs, b2.xs[0])
    len(b.xs)
}
"#;
    let prog4 = taut_syntax::parse(wrapped_src).expect("parse");
    let mir4 = lower_program_to_mir(&prog4);
    let mfn4 = mir4
        .functions
        .iter()
        .find(|f| f.name == "dup_via_wrapped_alias")
        .expect("dup_via_wrapped_alias");
    let reach4 = compute_reachable_rpo(mfn4);
    let wrapped_res = find_rmw_move_out_loads(mfn4, &reach4, &policy);
    assert!(
        wrapped_res.is_empty(),
        "opaque wrapper `let w = wrap(b); let b2 = w.0; b.xs = push(b.xs, b2.xs[0])` must reject Pass C move-out, got {:?}",
        wrapped_res
    );

    // Storing `b` into a list via `StoreIndex` (`xs[0] = b; let b2 = xs[0]`) MUST also mark `b2`
    // as an alias of `b`.
    let list_wrap_src = r#"
record BoxText {
    xs List[Text]
}
fn dup_via_list_slot(inout b BoxText, other BoxText) Int {
    var xs = [other]
    xs[0] = b
    let b2 = xs[0]
    b.xs = push(b.xs, b2.xs[0])
    len(b.xs)
}
"#;
    let prog5 = taut_syntax::parse(list_wrap_src).expect("parse");
    let mir5 = lower_program_to_mir(&prog5);
    let mfn5 = mir5
        .functions
        .iter()
        .find(|f| f.name == "dup_via_list_slot")
        .expect("dup_via_list_slot");
    let reach5 = compute_reachable_rpo(mfn5);
    let list_wrap_res = find_rmw_move_out_loads(mfn5, &reach5, &policy);
    assert!(
        list_wrap_res.is_empty(),
        "list-stored alias `xs[0] = b; let b2 = xs[0]; b.xs = push(b.xs, b2.xs[0])` must reject Pass C move-out, got {:?}",
        list_wrap_res
    );
}

#[test]
fn chk_dominators_handle_irreducible_cfg_accurately() {
    // Irreducible 2-entry loop: bb0 -> (bb1, bb2); bb1 <-> bb2; bb2 -> bb3 (return).
    let prog = taut_syntax::parse("fn irr() Unit { () }").expect("parse");
    let mut mir = lower_program_to_mir(&prog);
    let mut f = mir.functions.remove(0);
    f.blocks = vec![
        BasicBlock {
            id: BlockId(0),
            label: "bb0".into(),
            params: vec![],
            insts: vec![MirInst::ConstBool {
                dst: MirVal(1),
                val: true,
            }],
            term: MirTerminator::Branch {
                cond: MirVal(1),
                then_bb: BlockId(1),
                then_args: vec![],
                else_bb: BlockId(2),
                else_args: vec![],
            },
        },
        BasicBlock {
            id: BlockId(1),
            label: "bb1".into(),
            params: vec![],
            insts: vec![],
            term: MirTerminator::Jump {
                target: BlockId(2),
                args: vec![],
            },
        },
        BasicBlock {
            id: BlockId(2),
            label: "bb2".into(),
            params: vec![],
            insts: vec![],
            term: MirTerminator::Branch {
                cond: MirVal(1),
                then_bb: BlockId(1),
                then_args: vec![],
                else_bb: BlockId(3),
                else_args: vec![],
            },
        },
        BasicBlock {
            id: BlockId(3),
            label: "bb3".into(),
            params: vec![],
            insts: vec![],
            term: MirTerminator::Return(None),
        },
    ];
    let reach = compute_reachable_block_ids(&f);
    let doms = compute_exact_dominators(&f, &reach);
    assert_eq!(doms[&BlockId(0)], BTreeSet::from([BlockId(0)]));
    assert_eq!(doms[&BlockId(1)], BTreeSet::from([BlockId(0), BlockId(1)]));
    assert_eq!(doms[&BlockId(2)], BTreeSet::from([BlockId(0), BlockId(2)]));
    assert_eq!(
        doms[&BlockId(3)],
        BTreeSet::from([BlockId(0), BlockId(2), BlockId(3)])
    );
}

#[test]
fn def211_moving_tuple_loads_fresh_vs_borrowed_and_verifier() {
    let src = r#"
fn unpack_fresh() Int {
    let (a, b) = ([1, 2], [3, 4])
    len(a) + len(b)
}

fn unpack_borrowed() Int {
    let t = ([1, 2], [3, 4])
    let (a, b) = t
    len(a) + len(b) + len(t.0)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let mir = lower_program_to_mir(&prog);

    // 1. Fresh tuple destructuring promotes both `TupleLoad`s to `moving_tuple_loads`.
    let mfn_fresh = mir
        .functions
        .iter()
        .find(|f| f.name == "unpack_fresh")
        .expect("unpack_fresh");
    let reach_fresh = compute_reachable_rpo(mfn_fresh);
    let slots_fresh: Vec<&str> = mfn_fresh.local_types.keys().map(String::as_str).collect();
    let hooks_fresh = SimpleTestHooks::from_mir(mfn_fresh, &reach_fresh, &slots_fresh, false);
    let plan_fresh = analyze_mir_rc_plan(
        mfn_fresh,
        &reach_fresh,
        &hooks_fresh,
        MirRcConfig::default(),
    )
    .expect("fresh tuple plan must verify");
    let tloads_fresh: Vec<MirVal> = reach_fresh
        .iter()
        .flat_map(|&bi| mfn_fresh.blocks[bi].insts.iter())
        .filter_map(|i| match i {
            MirInst::TupleLoad { dst, .. } => Some(*dst),
            _ => None,
        })
        .collect();
    assert_eq!(tloads_fresh.len(), 2, "expected 2 TupleLoad insts in unpack_fresh");
    for &tl in &tloads_fresh {
        assert!(
            plan_fresh.moving_tuple_loads.contains(&tl),
            "expected %{:?} in moving_tuple_loads: {:?}",
            tl,
            plan_fresh.moving_tuple_loads
        );
        assert_eq!(
            plan_fresh.val_ownership.get(&tl),
            Some(&ValOwnership::FreshOwned)
        );
    }
    assert!(verify_mir_rc_plan(mfn_fresh, &reach_fresh, &plan_fresh).is_ok());

    // 2. Borrowed tuple local MUST NOT promote its `TupleLoad`s.
    let mfn_borr = mir
        .functions
        .iter()
        .find(|f| f.name == "unpack_borrowed")
        .expect("unpack_borrowed");
    let reach_borr = compute_reachable_rpo(mfn_borr);
    let slots_borr: Vec<&str> = mfn_borr.local_types.keys().map(String::as_str).collect();
    let hooks_borr = SimpleTestHooks::from_mir(mfn_borr, &reach_borr, &slots_borr, false);
    let mut plan_borr = analyze_mir_rc_plan(
        mfn_borr,
        &reach_borr,
        &hooks_borr,
        MirRcConfig::default(),
    )
    .expect("borrowed tuple plan must verify");
    assert!(
        plan_borr.moving_tuple_loads.is_empty(),
        "borrowed tuple must not populate moving_tuple_loads, got {:?}",
        plan_borr.moving_tuple_loads
    );
    assert!(verify_mir_rc_plan(mfn_borr, &reach_borr, &plan_borr).is_ok());

    // 3. Fault-injection: forcing a borrowed TupleLoad into `moving_tuple_loads` MUST fail Invariant 8.
    let bad_tl = reach_borr
        .iter()
        .flat_map(|&bi| mfn_borr.blocks[bi].insts.iter())
        .find_map(|i| match i {
            MirInst::TupleLoad { dst, .. } => Some(*dst),
            _ => None,
        })
        .expect("borrowed TupleLoad");
    plan_borr.moving_tuple_loads.insert(bad_tl);
    assert!(
        verify_mir_rc_plan(mfn_borr, &reach_borr, &plan_borr).is_err(),
        "Invariant 8 must reject borrowed TupleLoad in moving_tuple_loads"
    );
}

#[test]
fn def211_nested_record_field_assign_records_inout_move_out_loads() {
    let src = r#"
record Heap { headers List[Int] }
record Inst { heap Heap }
record Deep { inst Inst }

fn set_nested(inout d Deep) Int {
    d.inst.heap.headers = [7, 8, 9]
    len(d.inst.heap.headers)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let mir = lower_program_to_mir(&prog);
    let mfn = mir
        .functions
        .iter()
        .find(|f| f.name == "set_nested")
        .expect("set_nested");
    assert!(
        mfn.inout_move_out_loads.len() >= 2,
        "expected >= 2 move-out FieldLoads for 3-level nested write (d.inst.heap + writeback d.inst), got {:?}",
        mfn.inout_move_out_loads
    );
    assert!(
        mfn.inout_move_out_loads.values().any(|ancs| ancs.len() == 1),
        "expected 1 ancestor (`d`) for `d.inst.heap` move-out, got {:?}",
        mfn.inout_move_out_loads
    );
    assert!(
        mfn.inout_move_out_loads.values().any(|ancs| ancs.is_empty()),
        "expected 0 ancestors above `d` for writeback `d.inst` move-out, got {:?}",
        mfn.inout_move_out_loads
    );
}

#[test]
fn def211_loop_local_slot_move_out_across_if_branch_respects_liveness() {
    let src = r#"
record Box { xs List[Int] }

fn loop_dead_move(n Int) Int {
    var b = Box { xs = [] }
    var i = 0
    while i < n {
        let tmp = [i, i + 1]
        b.xs = tmp
        let k = if i % 2 == 0 { 1 } else { 2 }
        i += k
    }
    len(b.xs)
}

fn loop_live_no_move(n Int) Int {
    var b = Box { xs = [] }
    var keep = [1, 2]
    var i = 0
    while i < n {
        if i == 0 {
            b.xs = keep
        } else {
            b.xs = [len(keep)]
        }
        i += 1
    }
    len(b.xs) + len(keep)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let mir = lower_program_to_mir(&prog);

    let mfn_dead = mir
        .functions
        .iter()
        .find(|f| f.name == "loop_dead_move")
        .expect("loop_dead_move");
    let reach_dead = compute_reachable_rpo(mfn_dead);
    let rc_slots_dead: Vec<&str> = mfn_dead
        .local_types
        .keys()
        .filter(|n| n.starts_with("b") || n.starts_with("tmp"))
        .map(String::as_str)
        .collect();
    let hooks_dead = SimpleTestHooks::from_mir(mfn_dead, &reach_dead, &rc_slots_dead, false);
    let plan_dead = analyze_mir_rc_plan(mfn_dead, &reach_dead, &hooks_dead, MirRcConfig::default())
        .expect("loop_dead_move plan must verify");
    assert!(
        plan_dead
            .slot_move_outs
            .values()
            .any(|s| s.starts_with("tmp")),
        "expected `tmp` to be moved out in loop despite following `if/else`, got {:?}",
        plan_dead.slot_move_outs
    );
    assert!(verify_mir_rc_plan(mfn_dead, &reach_dead, &plan_dead).is_ok());

    let mfn_live = mir
        .functions
        .iter()
        .find(|f| f.name == "loop_live_no_move")
        .expect("loop_live_no_move");
    let reach_live = compute_reachable_rpo(mfn_live);
    let rc_slots_live: Vec<&str> = mfn_live
        .local_types
        .keys()
        .filter(|n| n.starts_with("b") || n.starts_with("keep"))
        .map(String::as_str)
        .collect();
    let hooks_live = SimpleTestHooks::from_mir(mfn_live, &reach_live, &rc_slots_live, false);
    let plan_live = analyze_mir_rc_plan(mfn_live, &reach_live, &hooks_live, MirRcConfig::default())
        .expect("loop_live_no_move plan must verify");
    assert!(
        !plan_live
            .slot_move_outs
            .values()
            .any(|s| s.starts_with("keep")),
        "live loop-carried `keep` must NOT be moved out, got {:?}",
        plan_live.slot_move_outs
    );
    assert!(verify_mir_rc_plan(mfn_live, &reach_live, &plan_live).is_ok());
}

#[test]
fn def213_moving_enum_loads_positive_and_negative_controls_plus_invariant9() {
    let src = r#"
enum Maybe {
    Some(List[Int])
    None
}

enum Pair {
    Two(List[Int], List[Int])
    Empty
}

fn fresh_enum_match() List[Int] {
    match Maybe.Some([1, 2]) {
        Maybe.Some(xs) => xs,
        Maybe.None => [],
    }
}

fn dead_local_match() List[Int] {
    let opt = Maybe.Some([3, 4])
    match opt {
        Maybe.Some(xs) => xs,
        Maybe.None => [],
    }
}

fn live_local_no_move() Int {
    let opt = Maybe.Some([5, 6])
    let xs = match opt {
        Maybe.Some(v) => v,
        Maybe.None => [],
    }
    let ys = match opt {
        Maybe.Some(v) => v,
        Maybe.None => [],
    }
    len(xs) + len(ys)
}

fn guarded_match_no_first_arm_move() List[Int] {
    match Maybe.Some([7, 8]) {
        Maybe.Some(xs) if len(xs) > 100 => xs,
        Maybe.Some(ys) => ys,
        Maybe.None => [],
    }
}

fn multi_payload_match() Int {
    match Pair.Two([1], [2, 3]) {
        Pair.Two(a, b) => len(a) + len(b),
        Pair.Empty => 0,
    }
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let mir = lower_program_to_mir(&prog);

    let run_plan = |fn_name: &str, fn_ret_rc: bool| {
        let mfn = mir
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap_or_else(|| panic!("missing fn `{fn_name}`"));
        let reach = compute_reachable_rpo(mfn);
        let rc_slots: Vec<&str> = mfn
            .local_types
            .iter()
            .filter(|(_, ty)| matches!(ty, MirType::Any | MirType::Text))
            .map(|(n, _)| n.as_str())
            .collect();
        let hooks = SimpleTestHooks::from_mir(mfn, &reach, &rc_slots, fn_ret_rc);
        let plan = analyze_mir_rc_plan(mfn, &reach, &hooks, MirRcConfig::default())
            .unwrap_or_else(|e| panic!("plan verify failed for `{fn_name}`: {e:?}"));
        verify_mir_rc_plan(mfn, &reach, &plan)
            .unwrap_or_else(|e| panic!("plan verify failed for `{fn_name}`: {e:?}"));
        (mfn, reach, plan)
    };

    // 1. Fresh temporary `AllocEnum` -> promoted to `moving_enum_loads`.
    let (_, _, plan_fresh) = run_plan("fresh_enum_match", true);
    assert!(
        !plan_fresh.moving_enum_loads.is_empty(),
        "fresh_enum_match must promote EnumFieldLoad into moving_enum_loads"
    );

    // 2. Dead owned local `opt` -> promoted to `moving_enum_loads`.
    let (_, _, plan_dead) = run_plan("dead_local_match", true);
    assert!(
        !plan_dead.moving_enum_loads.is_empty(),
        "dead_local_match must promote EnumFieldLoad into moving_enum_loads"
    );

    // 3. Multi-payload `Pair.Two(a, b)` -> BOTH index 0 and index 1 promoted!
    let (_, _, plan_pair) = run_plan("multi_payload_match", false);
    assert_eq!(
        plan_pair.moving_enum_loads.len(),
        2,
        "multi_payload_match must promote both payload fields, got {:?}",
        plan_pair.moving_enum_loads
    );

    // 4. Negative control: live local `opt` matched twice -> first match MUST NOT move!
    let (mfn_live, _, plan_live) = run_plan("live_local_no_move", false);
    let enum_loads_live: Vec<MirVal> = mfn_live
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| match i {
            MirInst::EnumFieldLoad { dst, .. } => Some(*dst),
            _ => None,
        })
        .collect();
    assert!(
        enum_loads_live.len() >= 2,
        "expected >= 2 EnumFieldLoads in live_local_no_move"
    );
    assert!(
        !plan_live.moving_enum_loads.contains(&enum_loads_live[0]),
        "first match on live local `opt` must NOT be in moving_enum_loads, got {:?}",
        plan_live.moving_enum_loads
    );

    // 5. Negative control: match guard fallthrough -> arm 1 MUST NOT move, arm 2 CAN move,
    //    AND injecting arm 1 into `moving_enum_loads` MUST fail Invariant 9!
    let (mfn_guard, reach_guard, mut plan_guard) = run_plan("guarded_match_no_first_arm_move", true);
    let guard_loads: Vec<MirVal> = reach_guard
        .iter()
        .flat_map(|&bi| mfn_guard.blocks[bi].insts.iter())
        .filter_map(|i| match i {
            MirInst::EnumFieldLoad { dst, .. } => Some(*dst),
            _ => None,
        })
        .collect();
    assert_eq!(guard_loads.len(), 2, "expected 2 EnumFieldLoads in guarded match");
    assert!(
        !plan_guard.moving_enum_loads.contains(&guard_loads[0]),
        "guarded arm 1 with fallback arm 2 reading same index must NOT be in moving_enum_loads"
    );
    assert!(
        plan_guard.moving_enum_loads.contains(&guard_loads[1]),
        "final fallback arm 2 with no subsequent re-read should be in moving_enum_loads"
    );
    // Fault-injection for Invariant 9: force arm 1 into moving_enum_loads -> MUST fail!
    plan_guard.moving_enum_loads.insert(guard_loads[0]);
    let errs = verify_mir_rc_plan(mfn_guard, &reach_guard, &plan_guard)
        .expect_err("Invariant 9 must reject guarded arm 1 re-read in moving_enum_loads");
    assert!(
        errs.iter()
            .any(|e| e.message.contains("has reachable re-read") || e.message.contains("not FreshOwned")),
        "unexpected Invariant 9 errors: {errs:?}"
    );

    // 6. Negative control: enum with custom `impl Drop` MUST NEVER be in `moving_enum_loads`,
    //    AND fault-injecting it into `moving_enum_loads` MUST fail Invariant 9!
    let mfn_dead = mir
        .functions
        .iter()
        .find(|f| f.name == "dead_local_match")
        .expect("dead_local_match");
    let reach_dead = compute_reachable_rpo(mfn_dead);
    let rc_slots_dead: Vec<&str> = mfn_dead
        .local_types
        .iter()
        .filter(|(_, ty)| matches!(ty, MirType::Any | MirType::Text))
        .map(|(n, _)| n.as_str())
        .collect();
    let mut hooks_drop = SimpleTestHooks::from_mir(mfn_dead, &reach_dead, &rc_slots_dead, true);
    let mut enum_targets_and_loads = Vec::new();
    for &bi in &reach_dead {
        for inst in &mfn_dead.blocks[bi].insts {
            if let MirInst::EnumFieldLoad { dst, target, .. } = inst {
                hooks_drop.custom_drop_enums.insert(*target);
                enum_targets_and_loads.push((*target, *dst));
            }
        }
    }
    assert!(!enum_targets_and_loads.is_empty());
    let mut plan_drop =
        analyze_mir_rc_plan(mfn_dead, &reach_dead, &hooks_drop, MirRcConfig::default())
            .expect("custom-Drop plan must verify");
    assert!(
        plan_drop.moving_enum_loads.is_empty(),
        "custom-Drop enum MUST NOT promote EnumFieldLoad into moving_enum_loads, got {:?}",
        plan_drop.moving_enum_loads
    );
    assert!(
        plan_drop
            .custom_drop_enum_vals
            .contains(&enum_targets_and_loads[0].0),
        "custom-Drop enum target must be recorded in plan.custom_drop_enum_vals"
    );
    verify_mir_rc_plan(mfn_dead, &reach_dead, &plan_drop)
        .expect("clean custom-Drop plan must satisfy Invariant 9");
    // Fault-injection: force custom-Drop EnumFieldLoad into moving_enum_loads -> MUST fail!
    plan_drop.moving_enum_loads.insert(enum_targets_and_loads[0].1);
    plan_drop
        .val_ownership
        .insert(enum_targets_and_loads[0].1, ValOwnership::FreshOwned);
    let drop_errs = verify_mir_rc_plan(mfn_dead, &reach_dead, &plan_drop)
        .expect_err("Invariant 9 MUST reject moving_enum_loads targeting a custom-Drop enum");
    assert!(
        drop_errs
            .iter()
            .any(|e| e.message.contains("with custom Drop impl")),
        "unexpected Invariant 9 custom-Drop errors: {drop_errs:?}"
    );
}

#[test]
fn release_mode_always_on_mir_rc_plan_verifier_rejects_all_9_invariants() {
    // Proves `plan_builder::finalize_verified_rc_plan` (the unconditional gate inside
    // `analyze_mir_rc_plan`) executes in BOTH debug AND `--release` (`!cfg!(debug_assertions)`)
    // builds and rejects injected violations across all 9 Perceus RC invariants fail-closed.
    use super::plan_builder::finalize_verified_rc_plan;

    let src = r#"
enum Maybe {
    Some(List[Int])
    None
}

fn rc_fixture(flag Bool) List[Int] {
    var xs = [1, 2, 3]
    if flag {
        xs = push(xs, 4)
    }
    let (a, _b) = ([10], [20])
    let c = match Maybe.Some(a) {
        Maybe.Some(v) => v,
        Maybe.None => [],
    }
    if len(c) > 0 {
        return c
    }
    xs
}
"#;
    let prog = taut_syntax::parse(src).expect("parse rc_fixture");
    let mir = lower_program_to_mir(&prog);
    let mfn = mir
        .functions
        .iter()
        .find(|f| f.name == "rc_fixture")
        .expect("rc_fixture");
    let reachable = compute_reachable_rpo(mfn);
    let rc_slots: Vec<&str> = mfn
        .local_types
        .keys()
        .filter(|n| n.as_str() != "flag")
        .map(String::as_str)
        .collect();
    let hooks = SimpleTestHooks::from_mir(mfn, &reachable, &rc_slots, true);
    let cfg = MirRcConfig {
        params: vec![("flag".into(), false)],
        ..MirRcConfig::default()
    };
    let clean_plan = analyze_mir_rc_plan(mfn, &reachable, &hooks, cfg)
        .expect("clean plan must satisfy all 9 Perceus RC invariants");

    let fresh_v = *clean_plan
        .val_ownership
        .iter()
        .find(|(_, o)| **o == ValOwnership::FreshOwned)
        .expect("at least one FreshOwned SSA value")
        .0;
    let non_fresh_v = mfn
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| crate::verify::inst_def(i).map(|(v, _)| v))
        .find(|v| clean_plan.val_ownership.get(v) != Some(&ValOwnership::FreshOwned))
        .expect("at least one non-FreshOwned SSA value");

    // Invariant 1: double-move of a FreshOwned SSA value.
    let mut inv1 = clean_plan.clone();
    inv1.move_sites.insert((ConsumeSite::Inst(77, 0, 0), fresh_v));
    inv1.move_sites.insert((ConsumeSite::Inst(77, 1, 0), fresh_v));
    let e1 = finalize_verified_rc_plan(mfn, &reachable, inv1)
        .expect_err("Inv 1 (double-move) MUST fail closed in release & debug");
    assert!(e1.iter().any(|e| e.message.contains("double-move")), "{e1:?}");

    // Invariant 2: move + inline drop conflict on the same FreshOwned SSA value.
    let mut inv2 = clean_plan.clone();
    inv2.move_sites.insert((ConsumeSite::Inst(0, 0, 0), fresh_v));
    inv2.drops_after_inst.entry((0, 0)).or_default().push(fresh_v);
    let e2 = finalize_verified_rc_plan(mfn, &reachable, inv2)
        .expect_err("Inv 2 (move + drop conflict) MUST fail closed in release & debug");
    assert!(
        e2.iter().any(|e| e.message.contains("conflicting dispositions")),
        "{e2:?}"
    );

    // Invariant 3: leaked FreshOwned SSA value (neither moved, spilled, nor dropped).
    let mut inv3 = clean_plan.clone();
    inv3.move_sites.retain(|(_, v)| *v != fresh_v);
    inv3.spilled_owned_slots.remove(&fresh_v);
    for vs in inv3.drops_after_inst.values_mut() {
        vs.retain(|v| *v != fresh_v);
    }
    for vs in inv3.drops_before_term.values_mut() {
        vs.retain(|v| *v != fresh_v);
    }
    let e3 = finalize_verified_rc_plan(mfn, &reachable, inv3)
        .expect_err("Inv 3 (leaked FreshOwned) MUST fail closed in release & debug");
    assert!(e3.iter().any(|e| e.message.contains("leak")), "{e3:?}");

    // Invariant 4: retain_on_def contains non-FreshOwned SSA value.
    let mut inv4 = clean_plan.clone();
    inv4.retain_on_def.insert(non_fresh_v);
    let e4 = finalize_verified_rc_plan(mfn, &reachable, inv4)
        .expect_err("Inv 4 (retain_on_def non-FreshOwned) MUST fail closed in release & debug");
    assert!(
        e4.iter().any(|e| e.message.contains("retain_on_def")),
        "{e4:?}"
    );

    // Invariant 5: drop_local_actions pointing to a non-DropLocal instruction.
    let mut inv5 = clean_plan.clone();
    inv5.drop_local_actions
        .insert((999, 999), DropLocalAction::Skip);
    let e5 = finalize_verified_rc_plan(mfn, &reachable, inv5)
        .expect_err("Inv 5 (invalid drop_local_actions) MUST fail closed in release & debug");
    assert!(
        e5.iter().any(|e| e.message.contains("drop_local_actions")),
        "{e5:?}"
    );

    // Invariant 6: slot_move_outs targeting a BorrowedParamRc slot.
    let mut inv6 = clean_plan.clone();
    inv6.slot_ownership
        .insert("p_borrowed".into(), SlotOwnership::BorrowedParamRc);
    inv6.slot_move_outs
        .insert((ConsumeSite::Inst(0, 0, 0), fresh_v), "p_borrowed".into());
    let e6 = finalize_verified_rc_plan(mfn, &reachable, inv6)
        .expect_err("Inv 6 (slot_move_outs on BorrowedParamRc) MUST fail closed in release & debug");
    assert!(
        e6.iter().any(|e| e.message.contains("slot_move_outs")),
        "{e6:?}"
    );

    // Invariant 7: duplicate slot in exit_drop_slots.
    let mut inv7 = clean_plan.clone();
    inv7.exit_drop_slots.push("xs".into());
    inv7.exit_drop_slots.push("xs".into());
    let e7 = finalize_verified_rc_plan(mfn, &reachable, inv7)
        .expect_err("Inv 7 (duplicate exit_drop_slots) MUST fail closed in release & debug");
    assert!(
        e7.iter().any(|e| e.message.contains("duplicate slot")),
        "{e7:?}"
    );

    // Invariant 8: invalid moving_tuple_loads entry (not a reachable TupleLoad).
    let mut inv8 = clean_plan.clone();
    inv8.moving_tuple_loads.insert(non_fresh_v);
    let e8 = finalize_verified_rc_plan(mfn, &reachable, inv8)
        .expect_err("Inv 8 (invalid moving_tuple_loads) MUST fail closed in release & debug");
    assert!(
        e8.iter().any(|e| e.message.contains("moving_tuple_loads")),
        "{e8:?}"
    );

    // Invariant 9: invalid moving_enum_loads entry (not a reachable EnumFieldLoad).
    let mut inv9 = clean_plan.clone();
    inv9.moving_enum_loads.insert(non_fresh_v);
    let e9 = finalize_verified_rc_plan(mfn, &reachable, inv9)
        .expect_err("Inv 9 (invalid moving_enum_loads) MUST fail closed in release & debug");
    assert!(
        e9.iter().any(|e| e.message.contains("moving_enum_loads")),
        "{e9:?}"
    );
}
