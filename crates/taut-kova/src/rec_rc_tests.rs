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
