//! Structural KIR and runtime Perceus RC regression guards for:
//! - `DEF-199`: nested `inout` record move-out (`call_inout_writebacks` / `inout_slot`) must
//!   transfer `+1` ownership into `__mir_inout_*` / `__mir_rmw_*` with ZERO spurious
//!   `@kova_taut_rec_rc_inc` (preventing unconditional `rclone_slow` + O(N^2) CoW copies),
//!   while preserving CoW isolation when shared (`let snap = st`) or aliased (`self.a.merge(self.a)`).
//! - `DEF-201`: user-declared records/enums colliding with runtime handle names (e.g. `record Arena`)
//!   must never be misclassified by `is_cow_rc_ty` / `is_runtime_cow_handle_ty` as `TautObj*` handles.

use std::process::Command;

use super::*;

fn lower_and_prepare(src: &str) -> (taut_mir::MirProgram, KovaProgramMeta) {
    let prog = taut_syntax::parse(src).expect("parse taut source");
    let report = taut_verify::check_program(&prog);
    assert!(report.ok, "verify failed: {:?}", report.diagnostics);
    let (mir, meta) =
        prepare_ssa_mir_and_meta_for_kova(&prog, &report, None).expect("prepare ssa mir + meta");
    (mir, meta)
}

fn extract_kir_fn<'a>(kir: &'a str, fn_header_prefix: &str) -> &'a str {
    let start = kir
        .find(fn_header_prefix)
        .unwrap_or_else(|| panic!("missing `{fn_header_prefix}` in KIR:\n{kir}"));
    let rest = &kir[start..];
    let end = rest.find("\n}\n").map(|i| i + 3).unwrap_or(rest.len());
    &rest[..end]
}

fn parse_test_ok_metrics(stdout: &str) -> Vec<(usize, i64, i64, i64)> {
    stdout
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("@@TAUT_TEST_OK ")?;
            let mut parts = rest.split_whitespace();
            let idx: usize = parts.next()?.parse().ok()?;
            let dt_us: i64 = parts.next()?.parse().ok()?;
            let allocs: i64 = parts.next()?.parse().ok()?;
            let live: i64 = parts.next()?.parse().ok()?;
            Some((idx, dt_us, allocs, live))
        })
        .collect()
}

#[test]
fn def199_nested_inout_move_out_kir_has_no_spurious_rec_rc_inc() {
    let src = r#"
record Bucket {
    items List[Int]
    count Int
}

impl Bucket {
    fn push_val(inout self, x Int) {
        self.items.push(x)
        self.count = wrapping { self.count + 1 }
    }
}

record State {
    bucket Bucket
    tag    Int
}

impl State {
    fn add(inout self, x Int) {
        self.bucket.push_val(x)
    }
}

pub fn main() Int {
    var st = State { bucket = Bucket { items = [], count = 0 }, tag = 0 }
    st.add(7)
    st.bucket.count
}
"#;
    let (mir, meta) = lower_and_prepare(src);
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "def199_kir_guard".into(),
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR");

    let add_fn = extract_kir_fn(&kir.kir_text, "fn @taut_fn___m__State__add(");
    assert!(
        add_fn.contains("mo_uniq_") && add_fn.contains("mo_done_"),
        "expected move-out mo_uniq/mo_done blocks in State.add:\n{add_fn}"
    );
    let lines: Vec<&str> = add_fn.lines().collect();
    for (i, line) in lines.iter().enumerate() {
        if line.trim_start().starts_with("mo_done_") {
            let next_line = lines.get(i + 1).copied().unwrap_or("").trim();
            assert!(
                !next_line.contains("@kova_taut_rec_rc_inc("),
                "DEF-199 regression: spurious `@kova_taut_rec_rc_inc` right after `{}` destroys uniqueness and forces O(N^2) CoW:\n{}",
                line.trim(),
                add_fn
            );
        }
    }
    // Single-move transfer into `%slot0` must NOT emit a post-call drop of the moved-out register.
    let push_pos = add_fn
        .find("@taut_fn___m__Bucket__push_val(")
        .expect("call to Bucket.push_val");
    let after_push = &add_fn[push_pos..];
    let drop_count = after_push.matches("@__kova_drop_rec_Bucket(").count();
    assert_eq!(
        drop_count, 1,
        "expected only the FieldStore old-field drop (not a duplicate post-call moved-out drop) after Bucket.push_val:\n{add_fn}"
    );

    let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode KBC");
}

#[test]
fn def201_user_record_named_arena_kir_uses_record_rc_not_tautobj_rc() {
    let src = r#"
record Arena {
    items List[Int]
    count Int
}

impl Arena {
    fn push_val(inout self, x Int) {
        self.items.push(x)
        self.count = wrapping { self.count + 1 }
    }
}

record Holder {
    arena Arena
    id    Int
}

impl Holder {
    fn add(inout self, x Int) {
        self.arena.push_val(x)
    }
}

pub fn main() Int {
    var h = Holder { arena = Arena { items = [], count = 0 }, id = 1 }
    h.add(42)
    h.arena.count
}
"#;
    let (mir, meta) = lower_and_prepare(src);
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "def201_arena_guard".into(),
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR");

    let add_fn = extract_kir_fn(&kir.kir_text, "fn @taut_fn___m__Holder__add(");
    assert!(
        add_fn.contains("@__kova_drop_rec_Arena("),
        "DEF-201 regression: user `record Arena` must use `@__kova_drop_rec_Arena` (not `@kova_taut_rc_dec`):\n{add_fn}"
    );
    assert!(
        !add_fn.contains("@kova_taut_rc_dec("),
        "DEF-201 regression: user `record Arena` must NOT call `@kova_taut_rc_dec` in Holder.add:\n{add_fn}"
    );
    let mo_sh_pos = add_fn.find("\nmo_sh_").expect("mo_sh block label");
    let mo_sh_slice = &add_fn[mo_sh_pos..mo_sh_pos + 120.min(add_fn.len() - mo_sh_pos)];
    assert!(
        mo_sh_slice.contains("@kova_taut_rec_rc_inc("),
        "DEF-201 regression: user `record Arena` mo_sh must call `@kova_taut_rec_rc_inc` (not `@kova_taut_rc_inc`):\n{add_fn}"
    );
    let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode KBC");
}

#[test]
fn def199_and_def201_runtime_zero_cow_aliasing_shared_and_arena_o0_and_o3() {
    if find_kova_binary().is_err() && !is_kova_available() {
        return;
    }

    let src = r#"
record Bucket {
    items List[Int]
    count Int
}

impl Bucket {
    fn push_val(inout self, x Int) {
        self.items.push(x)
        self.count = wrapping { self.count + 1 }
    }

    fn merge(inout self, other Bucket) {
        var i = 0
        let n = other.items.len()
        while i < n {
            self.items.push(other.items[i])
            i = wrapping { i + 1 }
        }
        self.count = wrapping { self.count + other.count }
    }
}

record State {
    bucket Bucket
    tag    Int
}

impl State {
    fn add(inout self, x Int) {
        self.bucket.push_val(x)
    }

    fn double_self(inout self) {
        let snap = self.bucket
        self.bucket.merge(snap)
    }
}

record Arena {
    items List[Int]
    count Int
}

impl Arena {
    fn push_val(inout self, x Int) {
        self.items.push(x)
        self.count = wrapping { self.count + 1 }
    }
}

record Holder {
    arena Arena
    id    Int
}

impl Holder {
    fn add(inout self, x Int) {
        self.arena.push_val(x)
    }
}

pub fn test_unique_zero_cow_100k() {
    var st = State { bucket = Bucket { items = [], count = 0 }, tag = 0 }
    var i = 0
    while i < 100000 {
        st.add(i)
        i = wrapping { i + 1 }
    }
    assert st.bucket.count == 100000
    assert st.bucket.items.len() == 100000
    assert st.bucket.items[0] == 0
    assert st.bucket.items[99999] == 99999
}

pub fn test_shared_parent_cow_isolation() {
    var st = State { bucket = Bucket { items = [], count = 0 }, tag = 7 }
    let snap = st
    st.add(99)
    assert snap.bucket.count == 0
    assert snap.bucket.items.len() == 0
    assert st.bucket.count == 1
    assert st.bucket.items.len() == 1
    assert st.bucket.items[0] == 99
}

pub fn test_aliased_same_call_merge() {
    var st = State { bucket = Bucket { items = [], count = 0 }, tag = 3 }
    st.add(10)
    st.add(20)
    st.double_self()
    assert st.bucket.count == 4
    assert st.bucket.items.len() == 4
    assert st.bucket.items[0] == 10
    assert st.bucket.items[1] == 20
    assert st.bucket.items[2] == 10
    assert st.bucket.items[3] == 20
}

pub fn test_def201_user_record_arena() {
    var h = Holder { arena = Arena { items = [], count = 0 }, id = 1 }
    var i = 0
    while i < 1000 {
        h.add(i)
        i = wrapping { i + 1 }
    }
    assert h.arena.count == 1000
    assert h.arena.items.len() == 1000
    assert h.arena.items[0] == 0
    assert h.arena.items[999] == 999
}
"#;

    let (mir, meta) = lower_and_prepare(src);
    let test_fns = vec![
        "test_unique_zero_cow_100k".to_string(),
        "test_shared_parent_cow_isolation".to_string(),
        "test_aliased_same_call_merge".to_string(),
        "test_def201_user_record_arena".to_string(),
    ];

    let pid = std::process::id();
    for opt_level in ["O0", "O3"] {
        let out_bin = std::env::temp_dir().join(format!("taut_def199_201_{opt_level}_{pid}"));
        let opts = KovaBuildOptions {
            opt_level: opt_level.to_string(),
            meta: Some(meta.clone()),
            ..KovaBuildOptions::default()
        };
        let _art = build_test_harness_with_kova(&mir, &out_bin, &test_fns, &opts)
            .unwrap_or_else(|e| panic!("build Kova test harness -{opt_level} failed: {e}"));

        let output = Command::new(&out_bin)
            .output()
            .unwrap_or_else(|e| panic!("exec Kova test harness -{opt_level} failed: {e}"));
        let _ = std::fs::remove_file(&out_bin);

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success(),
            "DEF-199/201 harness (-{opt_level}) failed (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
            output.status
        );

        let metrics = parse_test_ok_metrics(&stdout);
        assert_eq!(
            metrics.len(),
            test_fns.len(),
            "expected {} test results at -{opt_level}, got {:?}\nstdout:\n{stdout}",
            test_fns.len(),
            metrics
        );

        // 0: test_unique_zero_cow_100k — MUST be O(N) with zero CoW copies (`allocs <= 25`, `live == 0`).
        let (_, dt_us, allocs_0, live_0) = metrics[0];
        assert_eq!(live_0, 0, "test_unique_zero_cow_100k (-{opt_level}) leaked {live_0} objects");
        assert!(
            allocs_0 <= 25,
            "DEF-199 O(N^2) CoW regression (-{opt_level}): 100k pushes made {allocs_0} allocs (expected <= 25, dt={dt_us}us)"
        );
        assert!(
            dt_us < 250_000,
            "DEF-199 perf regression (-{opt_level}): 100k pushes took {dt_us}us (expected < 250000us)"
        );

        // 1: test_shared_parent_cow_isolation
        let (_, _, _, live_1) = metrics[1];
        assert_eq!(live_1, 0, "test_shared_parent_cow_isolation (-{opt_level}) leaked {live_1} objects");

        // 2: test_aliased_same_call_merge
        let (_, _, _, live_2) = metrics[2];
        assert_eq!(live_2, 0, "test_aliased_same_call_merge (-{opt_level}) leaked {live_2} objects");

        // 3: test_def201_user_record_arena
        let (_, _, allocs_3, live_3) = metrics[3];
        assert_eq!(live_3, 0, "DEF-201 user `record Arena` (-{opt_level}) leaked {live_3} objects");
        assert!(
            allocs_3 <= 25,
            "DEF-201 user `record Arena` (-{opt_level}) triggered {allocs_3} CoW allocs (expected <= 25)"
        );
    }
}

#[test]
fn def226_nested_moving_match_critical_edge_trampoline_and_drop_audit_fault_injection() {
    // 1. Exact minimized `taut-lean` `Elaborator.tac_omega_ext` pattern:
    //    `match res { ResOk(DecProved(_, _)) => ..., _ => {} }`
    //    Outer `ResOk` payload (`Decision`) is extracted by `moving_enum_slot_unwraps` (`emo_uniq_`),
    //    then inner tag check branches to `bb_proved` vs shared fallback `bb_default` (`pred_count == 2`).
    //    `RecRcPlan` MUST schedule a `branch_edge_rec_drops` trampoline dropping `Decision` on the
    //    critical fallback edge so `DecDisproved(List[InnerProb])` never leaks!
    let src = r#"
record InnerProb {
    tags List[Int]
}

record InnerCert {
    steps List[Int]
}

enum Decision {
    DecProved(InnerProb, InnerCert)
    DecDisproved(List[InnerProb])
    DecUnknown
}

enum OuterRes {
    ResOk(Decision)
    ResErr(List[Int])
}

fn make_res(kind Int) OuterRes {
    if kind == 0 {
        OuterRes.ResOk(Decision.DecProved(InnerProb { tags = [1, 2] }, InnerCert { steps = [3] }))
    } else if kind == 1 {
        OuterRes.ResOk(Decision.DecDisproved([InnerProb { tags = [10, 20] }, InnerProb { tags = [30] }]))
    } else if kind == 2 {
        OuterRes.ResOk(Decision.DecUnknown)
    } else {
        OuterRes.ResErr([99])
    }
}

pub fn check_nested_fallthrough(kind Int) Int {
    let res = make_res(kind)
    match res {
        OuterRes.ResOk(Decision.DecProved(_, _)) => return 1
        _ => {}
    }
    0
}

pub fn main() Int {
    check_nested_fallthrough(0) + check_nested_fallthrough(1) + check_nested_fallthrough(2) + check_nested_fallthrough(3)
}
"#;
    let (mir, meta) = lower_and_prepare(src);
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "def226_crit_edge_guard".into(),
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("DEF-226 KIR emit + drop-coverage audit must succeed");

    let check_fn = extract_kir_fn(&kir.kir_text, "fn @taut_fn_check_nested_fallthrough(");
    assert!(
        check_fn.contains("emo_uniq_"),
        "expected moving-enum extraction `emo_uniq_` in check_nested_fallthrough:\n{check_fn}"
    );
    assert!(
        (check_fn.contains("br_rce_") || check_fn.contains("br_rct_"))
            && check_fn.contains("@__kova_drop_enum_Decision("),
        "DEF-226 regression: expected critical-edge branch trampoline dropping `Decision`:\n{check_fn}"
    );
    let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode KBC");

    // 2. Direct fail-closed unit + fault-injection audit of `verify_rec_rc_drop_coverage`:
    //    CFG: bb0 -> br(bb1, bb3); bb1 defines %v (AllocEnum), branches to bb2 (uses %v) and
    //    shared fallback bb3 (pred_count == 2, returns).
    use std::collections::{BTreeMap, BTreeSet};
    use taut_mir::{BasicBlock, BlockId, MirInst, MirTerminator, MirType, MirVal};

    let v_cond = MirVal(0);
    let v_inner = MirVal(1);
    let v_tag = MirVal(2);
    let v_fld = MirVal(3);
    let mut f = mir.functions[0].clone();
    f.name = "synthetic_crit_edge".to_string();
    f.blocks = vec![
        BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![MirInst::ConstBool {
                dst: v_cond,
                val: true,
            }],
            term: MirTerminator::Branch {
                cond: v_cond,
                then_bb: BlockId(1),
                then_args: vec![],
                else_bb: BlockId(3),
                else_args: vec![],
            },
        },
        BasicBlock {
            id: BlockId(1),
            label: "bb1".to_string(),
            params: vec![],
            insts: vec![
                MirInst::AllocEnum {
                    dst: v_inner,
                    enum_name: "Decision".to_string(),
                    variant: "DecDisproved".to_string(),
                    fields: vec![],
                },
                MirInst::EnumTagEq {
                    dst: v_tag,
                    target: v_inner,
                    variant: "DecProved".to_string(),
                },
            ],
            term: MirTerminator::Branch {
                cond: v_tag,
                then_bb: BlockId(2),
                then_args: vec![],
                else_bb: BlockId(3),
                else_args: vec![],
            },
        },
        BasicBlock {
            id: BlockId(2),
            label: "bb2".to_string(),
            params: vec![],
            insts: vec![MirInst::EnumFieldLoad {
                dst: v_fld,
                target: v_inner,
                index: 0,
                ty: MirType::Int,
            }],
            term: MirTerminator::Return(Some(v_fld)),
        },
        BasicBlock {
            id: BlockId(3),
            label: "bb3".to_string(),
            params: vec![],
            insts: vec![],
            term: MirTerminator::Return(None),
        },
    ];
    let reachable: BTreeSet<BlockId> = [BlockId(0), BlockId(1), BlockId(2), BlockId(3)]
        .into_iter()
        .collect();
    let trapping: BTreeSet<BlockId> = BTreeSet::new();
    let mut succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    succs.insert(BlockId(0), vec![BlockId(1), BlockId(3)]);
    succs.insert(BlockId(1), vec![BlockId(2), BlockId(3)]);
    succs.insert(BlockId(2), vec![]);
    succs.insert(BlockId(3), vec![]);
    let mut to_drop: BTreeMap<MirVal, (BlockId, Option<usize>)> = BTreeMap::new();
    to_drop.insert(v_inner, (BlockId(1), Some(0)));
    let mut all_uses: BTreeMap<MirVal, Vec<(BlockId, Option<usize>)>> = BTreeMap::new();
    all_uses.insert(v_inner, vec![(BlockId(1), Some(1)), (BlockId(2), Some(0))]);

    // Valid plan: drops in bb2 after inst 0 AND on critical branch edge bb1 -> bb3 (else arm).
    let mut plan = rec_rc::RecRcPlan::default();
    plan.after_inst.insert((BlockId(2), 0), vec![v_inner]);
    plan.branch_edge_rec_drops
        .insert(BlockId(1), (vec![], vec![v_inner]));
    rec_rc::verify_rec_rc_drop_coverage(&f, &reachable, &trapping, &succs, &to_drop, &all_uses, &plan)
        .expect("balanced critical-edge RecRcPlan must pass drop-coverage audit");

    // Fault-injection 1: missing critical-edge drop on bb1 -> bb3 MUST fail closed!
    let mut leaky_plan = rec_rc::RecRcPlan::default();
    leaky_plan.after_inst.insert((BlockId(2), 0), vec![v_inner]);
    let leak_err = rec_rc::verify_rec_rc_drop_coverage(
        &f,
        &reachable,
        &trapping,
        &succs,
        &to_drop,
        &all_uses,
        &leaky_plan,
    )
    .expect_err("audit MUST reject missing critical-edge drop on bb1 -> bb3");
    assert!(
        leak_err.contains("RecRcPlan leak"),
        "expected leak diagnostic, got: {leak_err}"
    );

    // Fault-injection 2: double-drop on bb2 entry + bb2 after_inst MUST fail closed!
    let mut dbl_plan = plan;
    dbl_plan.on_branch_entry.insert(BlockId(2), vec![v_inner]);
    let dbl_err = rec_rc::verify_rec_rc_drop_coverage(
        &f,
        &reachable,
        &trapping,
        &succs,
        &to_drop,
        &all_uses,
        &dbl_plan,
    )
    .expect_err("audit MUST reject double-drop of %v in bb2");
    assert!(
        dbl_err.contains("RecRcPlan double-drop"),
        "expected double-drop diagnostic, got: {dbl_err}"
    );
}

#[test]
fn b0_freeze_immortal_kir_has_no_spurious_drop_and_passes_rc_verify() {
    let src = r#"
pub record Frozen[T] {
    val T
}

impl[T] Frozen[T] {
    pub fn new(val T) Frozen[T] {
        rc_freeze_immortal(Frozen { val = val })
    }

    pub pure fn get(self) T {
        self.val
    }

    pub pure fn is_immortal(self) Bool {
        rc_is_immortal(self)
    }
}

pub record Item {
    pub a Text
    pub b Int
}

pub record Outer {
    pub tag   Text
    pub head  Item
    pub items List[Item]
}

pub enum Payload {
    Pair(Item, List[Int])
    Empty
}

fn freeze_borrowed_param(p Item) Item {
    rc_freeze_immortal(p)
}

fn freeze_borrowed_param_read_twice(p Item) Int {
    let a = rc_freeze_immortal(p).b
    a + p.b
}

fn freeze_list_items() List[Item] {
    rc_freeze_immortal([Item { a = "hi", b = 1 }])
}

fn freeze_list_ints() List[Int] {
    rc_freeze_immortal([10, 20, 30])
}

fn freeze_text(s Text) Text {
    rc_freeze_immortal(s ++ "_imm")
}

fn freeze_bytes() Bytes {
    var bs = Bytes.new()
    bs.push(65)
    rc_freeze_immortal(bs)
}

fn freeze_boxed_enum() Payload {
    rc_freeze_immortal(Payload.Pair(Item { a = "e", b = 5 }, [1, 2]))
}

fn freeze_used_twice_local() Int {
    let x = Item { a = "twice", b = 7 }
    let f = rc_freeze_immortal(x)
    let n = x.b
    let m = f.b
    n + m
}

fn freeze_conditional_local(cond Bool) Int {
    let x = Item { a = "cond", b = 9 }
    if cond {
        let f = rc_freeze_immortal(x)
        return f.b
    }
    0
}

pub fn main() Int {
    var xs List[Item] = []
    xs.push(Item { a = "hi", b = 1 })
    let f_list = Frozen.new(xs)
    let f_rec = Frozen.new(Item { a = "one", b = 2 })
    let f_outer = Frozen.new(Outer {
        tag = "out",
        head = Item { a = "hd", b = 3 },
        items = [Item { a = "sub", b = 4 }],
    })
    let bp = freeze_borrowed_param(Item { a = "bp", b = 5 })
    let br = freeze_borrowed_param_read_twice(Item { a = "br", b = 6 })
    let fl = freeze_list_items()
    let fi = freeze_list_ints()
    let ft = freeze_text("ok")
    let fb = freeze_bytes()
    let fe = freeze_boxed_enum()
    let fe_ok = if rc_is_immortal(fe) { 1 } else { 0 }
    let ut = freeze_used_twice_local()
    let c1 = freeze_conditional_local(true)
    let c0 = freeze_conditional_local(false)
    len(f_list.get())
        + f_rec.get().b
        + f_outer.get().head.b
        + bp.b
        + br
        + len(fl)
        + len(fi)
        + len(ft)
        + len(fb)
        + fe_ok
        + ut
        + c1
        + c0
}
"#;
    let (mir, meta) = lower_and_prepare(src);
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "b0_freeze_rc_guard".into(),
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("B0 freeze KIR emit + rc_verify must succeed");

    // 1. Frozen.new(List[Item]) — exact Gantry B0 reproducer: must freeze in place with ZERO drops!
    let fn_list = extract_kir_fn(&kir.kir_text, "fn @taut_fn___m__Frozen__new__mono__List__Item(");
    assert!(
        fn_list.contains("call.void @__kova_freeze_rec_Frozen__List__Item("),
        "expected recursive freeze helper in Frozen.new(List[Item]):\n{fn_list}"
    );
    assert!(
        !fn_list.contains("@__kova_drop_"),
        "B0 regression: spurious drop emitted in Frozen.new(List[Item]):\n{fn_list}"
    );
    // Transitive freeze chain: Frozen[List[Item]] -> List[Item] -> Item -> Text (`kova_taut_rc_freeze_immortal`).
    let fz_frozen_list = extract_kir_fn(&kir.kir_text, "fn @__kova_freeze_rec_Frozen__List__Item(");
    assert!(
        fz_frozen_list.contains("call.void @__kova_freeze_list_Item("),
        "Frozen[List[Item]] freeze helper must recursively freeze List[Item]:\n{fz_frozen_list}"
    );
    let fz_list_item = extract_kir_fn(&kir.kir_text, "fn @__kova_freeze_list_Item(");
    assert!(
        fz_list_item.contains("call.void @__kova_freeze_rec_Item("),
        "List[Item] freeze helper must recursively freeze Item elements:\n{fz_list_item}"
    );
    let fz_item = extract_kir_fn(&kir.kir_text, "fn @__kova_freeze_rec_Item(");
    assert!(
        fz_item.contains("@kova_taut_rc_freeze_immortal("),
        "Item freeze helper must recursively freeze Text field:\n{fz_item}"
    );

    // 2. Frozen.new(Item) — single heap record
    let fn_item = extract_kir_fn(&kir.kir_text, "fn @taut_fn___m__Frozen__new__mono__Item(");
    assert!(
        fn_item.contains("call.void @__kova_freeze_rec_Frozen__Item("),
        "expected recursive freeze helper in Frozen.new(Item):\n{fn_item}"
    );
    assert!(
        !fn_item.contains("@__kova_drop_"),
        "B0 regression: spurious drop emitted in Frozen.new(Item):\n{fn_item}"
    );

    // 3. Frozen.new(Outer) — nested heap record
    let fn_outer = extract_kir_fn(&kir.kir_text, "fn @taut_fn___m__Frozen__new__mono__Outer(");
    assert!(
        fn_outer.contains("call.void @__kova_freeze_rec_Frozen__Outer("),
        "expected recursive freeze helper in Frozen.new(Outer):\n{fn_outer}"
    );
    assert!(
        !fn_outer.contains("@__kova_drop_"),
        "B0 regression: spurious drop emitted in Frozen.new(Outer):\n{fn_outer}"
    );

    // 4. Borrowed parameter passed to rc_freeze_immortal — ZERO spurious drop or rec_rc_inc!
    let fn_bp = extract_kir_fn(&kir.kir_text, "fn @taut_fn_freeze_borrowed_param(");
    assert!(
        !fn_bp.contains("@__kova_drop_") && !fn_bp.contains("@kova_taut_rec_rc_inc("),
        "B0 regression: borrowed param freeze must not drop or retain:\n{fn_bp}"
    );
    let fn_br = extract_kir_fn(&kir.kir_text, "fn @taut_fn_freeze_borrowed_param_read_twice(");
    assert!(
        !fn_br.contains("@__kova_drop_") && !fn_br.contains("@kova_taut_rec_rc_inc("),
        "B0 regression: borrowed param read-twice freeze must not drop or retain:\n{fn_br}"
    );

    // 5. Direct List[Item] freeze — must use list freeze helper with ZERO spurious drop/rc_dec!
    let fn_fl = extract_kir_fn(&kir.kir_text, "fn @taut_fn_freeze_list_items(");
    assert!(
        fn_fl.contains("call.void @__kova_freeze_list_Item("),
        "expected @__kova_freeze_list_Item in freeze_list_items:\n{fn_fl}"
    );
    assert!(
        !fn_fl.contains("@__kova_drop_") && !fn_fl.contains("@kova_taut_rc_dec("),
        "B0 regression: spurious drop/rc_dec in freeze_list_items:\n{fn_fl}"
    );

    // 6. Boxed enum freeze — must use `@__kova_freeze_enum_*` (NOT `@kova_taut_rc_freeze_immortal`!)
    let fn_fe = extract_kir_fn(&kir.kir_text, "fn @taut_fn_freeze_boxed_enum(");
    assert!(
        fn_fe.contains("call.void @__kova_freeze_enum_"),
        "expected @__kova_freeze_enum_* in freeze_boxed_enum:\n{fn_fe}"
    );
    assert!(
        !fn_fe.contains("@kova_taut_rc_freeze_immortal(") && !fn_fe.contains("@__kova_drop_"),
        "boxed enum freeze must not treat ptr[-8] enum as TautObj or emit spurious drop:\n{fn_fe}"
    );

    verify_emitted_kir_rc_balance(&kir.kir_text)
        .expect("full emitted KIR must pass verify_emitted_kir_rc_balance");
    let _kbc = encode_kir_text_to_kbc(&kir.kir_text).expect("encode KBC");
}

#[test]
fn b0_rc_verify_negative_controls_still_reject_uaf_on_ret_and_freeze_ptr() {
    // Negative Control A: exact B0 bug shape — drop emitted after freeze helper BEFORE `ret`!
    let bad_ret_after_freeze_drop = r#"
fn @taut_fn_bad_frozen_new(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %p0):
    %nw = const.i64 1
    %hagg_2 = call.ptr<as0> @kova_taut_alloc_words(%nw)
    store %hagg_2, %p0, align 8
    call.void @__kova_freeze_rec_Frozen(%hagg_2)
    call.void @__kova_drop_rec_Frozen(%hagg_2)
    ret %hagg_2
}
"#;
    let err_a = verify_emitted_kir_rc_balance(bad_ret_after_freeze_drop)
        .expect_err("rc_verify MUST reject ret of already-dropped handle after freeze");
    assert!(
        err_a.contains("use-after-release") && err_a.contains("%hagg_2"),
        "expected use-after-release on %hagg_2, got: {err_a}"
    );

    // Negative Control B: `freeze.ptr<as0>` reading an already-released handle MUST fail closed!
    let bad_freeze_ptr_after_drop = r#"
fn @taut_fn_bad_freeze_ptr(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %p0):
    %nw = const.i64 1
    %hagg_2 = call.ptr<as0> @kova_taut_alloc_words(%nw)
    store %hagg_2, %p0, align 8
    call.void @__kova_drop_rec_Frozen(%hagg_2)
    %alias = freeze.ptr<as0> %hagg_2
    ret %alias
}
"#;
    let err_b = verify_emitted_kir_rc_balance(bad_freeze_ptr_after_drop)
        .expect_err("rc_verify MUST reject freeze.ptr<as0> of already-dropped handle");
    assert!(
        err_b.contains("use-after-release") && err_b.contains("%hagg_2"),
        "expected use-after-release on freeze.ptr<as0> %hagg_2, got: {err_b}"
    );

    // Negative Control C: `freeze.ptr<as0>` alias dropped and then returned MUST fail closed!
    let bad_drop_alias_then_ret = r#"
fn @taut_fn_bad_alias_drop_ret(ptr<as0>) -> (ptr<as0>) cc(c) {
entry(ptr<as0> %p0):
    %nw = const.i64 1
    %hagg_2 = call.ptr<as0> @kova_taut_alloc_words(%nw)
    store %hagg_2, %p0, align 8
    %alias = freeze.ptr<as0> %hagg_2
    call.void @__kova_drop_rec_Frozen(%alias)
    ret %alias
}
"#;
    let err_c = verify_emitted_kir_rc_balance(bad_drop_alias_then_ret)
        .expect_err("rc_verify MUST reject ret of dropped freeze.ptr<as0> alias");
    assert!(
        err_c.contains("use-after-release") && err_c.contains("%alias"),
        "expected use-after-release on %alias, got: {err_c}"
    );

    // Negative Control D: freeze helper invoked AFTER handle was already dropped MUST fail closed!
    let bad_freeze_after_drop = r#"
fn @taut_fn_bad_freeze_after_drop(ptr<as0>) -> () cc(c) {
entry(ptr<as0> %p0):
    %nw = const.i64 1
    %hagg_2 = call.ptr<as0> @kova_taut_alloc_words(%nw)
    store %hagg_2, %p0, align 8
    call.void @__kova_drop_rec_Frozen(%hagg_2)
    call.void @__kova_freeze_rec_Frozen(%hagg_2)
    ret
}
"#;
    let err_d = verify_emitted_kir_rc_balance(bad_freeze_after_drop)
        .expect_err("rc_verify MUST reject freeze call on already-dropped handle");
    assert!(
        err_d.contains("use-after-release") && err_d.contains("%hagg_2"),
        "expected use-after-release on freeze call %hagg_2, got: {err_d}"
    );

    // Negative Control E: conditional freeze drop-coverage audit (`verify_rec_rc_drop_coverage`)
    // CFG: bb0 defines %rec and branches to bb1 (freezes %rec & returns %f) vs bb2 (returns 0).
    // Valid plan drops %rec on bb2 entry and does NOT drop %rec in bb1; omitting bb2 drop MUST
    // fail closed with `RecRcPlan leak`, and dropping before freeze MUST fail with `freeze-after-drop`.
    use std::collections::{BTreeMap, BTreeSet};
    use taut_mir::{BasicBlock, BlockId, MirInst, MirTerminator, MirType, MirVal};

    let (mir_base, _) = lower_and_prepare("pub fn stub() Int { 0 }\n");
    let v_cond = MirVal(0);
    let v_rec = MirVal(1);
    let v_frz = MirVal(2);
    let mut f = mir_base.functions[0].clone();
    f.name = "synthetic_cond_freeze".to_string();
    f.blocks = vec![
        BasicBlock {
            id: BlockId(0),
            label: "bb0".to_string(),
            params: vec![],
            insts: vec![
                MirInst::ConstBool {
                    dst: v_cond,
                    val: true,
                },
                MirInst::AllocRecord {
                    dst: v_rec,
                    record: "Item".to_string(),
                    fields: vec![],
                    reuse_from: None,
                    stack_promoted: false,
                },
            ],
            term: MirTerminator::Branch {
                cond: v_cond,
                then_bb: BlockId(1),
                then_args: vec![],
                else_bb: BlockId(2),
                else_args: vec![],
            },
        },
        BasicBlock {
            id: BlockId(1),
            label: "bb1".to_string(),
            params: vec![],
            insts: vec![MirInst::Call {
                dst: v_frz,
                callee: "rc_freeze_immortal".to_string(),
                args: vec![v_rec],
                ty: MirType::Any,
            }],
            term: MirTerminator::Return(Some(v_frz)),
        },
        BasicBlock {
            id: BlockId(2),
            label: "bb2".to_string(),
            params: vec![],
            insts: vec![],
            term: MirTerminator::Return(None),
        },
    ];
    let reachable: BTreeSet<BlockId> = [BlockId(0), BlockId(1), BlockId(2)].into_iter().collect();
    let trapping: BTreeSet<BlockId> = BTreeSet::new();
    let mut succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    succs.insert(BlockId(0), vec![BlockId(1), BlockId(2)]);
    succs.insert(BlockId(1), vec![]);
    succs.insert(BlockId(2), vec![]);
    let mut to_drop: BTreeMap<MirVal, (BlockId, Option<usize>)> = BTreeMap::new();
    to_drop.insert(v_rec, (BlockId(0), Some(1)));
    let mut all_uses: BTreeMap<MirVal, Vec<(BlockId, Option<usize>)>> = BTreeMap::new();
    all_uses.insert(v_rec, vec![(BlockId(1), Some(0))]);

    // Valid conditional-freeze plan: drop only on non-freezing arm `bb2`.
    let mut ok_plan = rec_rc::RecRcPlan::default();
    ok_plan.on_branch_entry.insert(BlockId(2), vec![v_rec]);
    rec_rc::verify_rec_rc_drop_coverage(&f, &reachable, &trapping, &succs, &to_drop, &all_uses, &ok_plan)
        .expect("balanced conditional-freeze RecRcPlan must pass audit");

    // Fault-injection: omitting the drop on non-freezing arm `bb2` MUST fail closed!
    let leaky_plan = rec_rc::RecRcPlan::default();
    let leak_err = rec_rc::verify_rec_rc_drop_coverage(
        &f,
        &reachable,
        &trapping,
        &succs,
        &to_drop,
        &all_uses,
        &leaky_plan,
    )
    .expect_err("audit MUST reject missing drop on non-freezing branch bb2");
    assert!(
        leak_err.contains("RecRcPlan leak"),
        "expected leak diagnostic on non-freezing arm, got: {leak_err}"
    );

    // Fault-injection: dropping BEFORE freeze on `bb1` entry MUST fail closed!
    let mut fad_plan = ok_plan;
    fad_plan.on_branch_entry.insert(BlockId(1), vec![v_rec]);
    let fad_err = rec_rc::verify_rec_rc_drop_coverage(
        &f,
        &reachable,
        &trapping,
        &succs,
        &to_drop,
        &all_uses,
        &fad_plan,
    )
    .expect_err("audit MUST reject freeze-after-drop on bb1");
    assert!(
        fad_err.contains("RecRcPlan freeze-after-drop"),
        "expected freeze-after-drop diagnostic, got: {fad_err}"
    );
}
