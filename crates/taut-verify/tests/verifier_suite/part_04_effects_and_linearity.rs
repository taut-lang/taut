use super::*;


    #[test]
    fn p0_gpu_kernel_truthful_proofs_barriers_and_race_rejection() {
        // 1. Legitimate kernels pass check_program and MUST NOT emit any false disjoint-write
        //    race-freedom proof label (only separate barrier-uniformity check proof).
        let ok_src = r#"
import std.nn.gpu
@gpu.kernel("elementwise")
pub pure fn ok_1d(x List[Float32], inout out List[Float32], n UInt32) {
    let i = gpu_global_id_x()
    if i < (n as Int) {
        out[i] = x[i]
    }
}

@gpu.kernel
pub fn ok_2d_and_tiled(a List[Float32], inout c List[Float32], m UInt32, n UInt32) {
    var tile = gpu_shared_f32(16)
    let lx = gpu_local_id_x()
    let ly = gpu_local_id_y()
    let row = gpu_group_id_y() * 4 + ly
    let col = gpu_group_id_x() * 4 + lx
    tile[ly * 4 + lx] = a[row * (n as Int) + col]
    discard gpu_barrier()
    if row < (m as Int) && col < (n as Int) {
        c[row * (n as Int) + col] = tile[ly * 4 + lx]
    }
}

@gpu.kernel
pub fn ok_uniform_return_and_group_barrier(inout out List[Float32], n UInt32) {
    if (n as Int) == 0 {
        return
    }
    if gpu_group_id_x() == 0 {
        discard gpu_barrier()
    }
    var x = gpu_global_id_x()
    x = 0
    if x == 0 {
        discard gpu_barrier()
    }
    var lane = gpu_local_id_x() as Int
    if (n as Int) == 0 {
        lane = 0
    } else {
        lane = 0
    }
    if lane == 0 {
        discard gpu_barrier()
    }
    let i = gpu_global_id_x()
    {
        let i = 0
        discard i
    }
    out[i] = 1.0 as Float32
}
"#;
        let ok_rep = check_program(&parse(ok_src).expect("parse ok gpu kernels"));
        assert!(ok_rep.ok, "valid kernels should pass, got {:?}", ok_rep.diagnostics);
        assert!(
            !ok_rep.proofs.iter().any(|p| {
                let o = p.obligation.to_lowercase();
                o.contains("disjoint-write")
            }),
            "MUST NOT emit false global disjoint-write proof label without grid bounds, got {:?}",
            ok_rep.proofs
        );
        assert!(
            ok_rep.proofs.iter().any(|p| {
                p.obligation.contains("E0845") && p.obligation.contains("ok_2d_and_tiled")
            }),
            "expected intra-workgroup shared-memory E0845 proof for `ok_2d_and_tiled`, got {:?}",
            ok_rep.proofs
        );
        assert!(
            !ok_rep.proofs.iter().any(|p| {
                p.obligation.contains("E0845") && p.obligation.contains("ok_1d")
            }),
            "kernel without shared memory must not emit E0845 proof, got {:?}",
            ok_rep.proofs
        );
        assert!(
            ok_rep.proofs.iter().any(|p| p.obligation.contains("barrier-uniformity")),
            "expected separate barrier-uniformity proof record, got {:?}",
            ok_rep.proofs
        );

        // 2. E0843: Known non-injective, constant-reassigned, workgroup-local-only, and
        //    cross-write-site colliding GPU writes MUST all be rejected!
        let race_cases: &[(&str, &str)] = &[
            (
                "const_zero",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_const(x List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    out[0] = x[i]
}
"#,
            ),
            (
                "mod_two",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_mod(x List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    out[i % 2] = x[i]
}
"#,
            ),
            (
                "div_two",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_div(x List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    out[i / 2] = x[i]
}
"#,
            ),
            (
                "scaled_div_two",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_scaled_div(x List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    out[(i / 2) * 2] = x[i]
}
"#,
            ),
            (
                "zero_mul_i",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_zero_mul(x List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    out[0 * i] = x[i]
}
"#,
            ),
            (
                "i_minus_i",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_sub_self(x List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    out[i - i] = x[i]
}
"#,
            ),
            (
                "reassigned_to_const",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_reassigned(x List[Float32], inout out List[Float32]) {
    var i = gpu_global_id_x()
    i = 0
    out[i] = x[0]
}
"#,
            ),
            (
                "local_id_cross_workgroup",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_lid(x List[Float32], inout out List[Float32]) {
    let lid = gpu_local_id_x()
    out[lid] = x[lid]
}
"#,
            ),
            (
                "cross_write_site_adjacent",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_cross_site(x List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    out[i] = x[i]
    out[i + 1] = x[i]
}
"#,
            ),
            (
                "cross_write_site_scaled",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_cross_scaled(x List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    out[i] = x[i]
    out[2 * i] = x[i]
}
"#,
            ),
            (
                "shadowed_inner_gid_leaves_outer_zero",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_shadow_outer_zero(x List[Float32], inout out List[Float32]) {
    let i = 0
    {
        let i = gpu_global_id_x()
        discard i
    }
    out[i] = x[0]
}
"#,
            ),
            (
                "nested_block_unused_gid_no_varid_collision",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_nested_block_write(inout out List[Float32]) {
    let idx Int = {
        let x = 0
        discard {
            let unused = gpu_global_id_x() as Int
            unused
        }
        x
    }
    out[idx] = 1.0 as Float32
}
"#,
            ),
            (
                "nested_block_direct_unused_gid_no_varid_collision",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_nested_block_write_direct(inout out List[Float32]) {
    let idx Int = {
        let x = 0
        {
            let unused = gpu_global_id_x() as Int
            discard unused
        }
        x
    }
    out[idx] = 1.0 as Float32
}
"#,
            ),
            (
                "assign_index_eval_before_rhs_mutation",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_assign_eval_order(inout out List[Float32]) {
    var i = 0
    out[i] = {
        i = gpu_global_id_x() as Int
        1.0 as Float32
    }
}
"#,
            ),
        ];
        for (name, src) in race_cases {
            let rep = check_program(&parse(src).unwrap_or_else(|e| panic!("parse {}: {}", name, e)));
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0843"),
                "race case `{}` MUST be rejected with E0843, got {:?}",
                name,
                rep.diagnostics
            );
        }

        // 3. E0842: Divergent barriers in `else if`, `match`, nested exprs, early `return`,
        //    and loop-divergent `break`/`return` MUST all be rejected!
        let barrier_cases: &[(&str, &str)] = &[
            (
                "else_if_barrier",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_else_if(inout out List[Float32], n UInt32) {
    let i = gpu_global_id_x()
    if (n as Int) == 0 {
        out[i] = 0.0 as Float32
    } else if i < (n as Int) {
        discard gpu_barrier()
        out[i] = 1.0 as Float32
    }
}
"#,
            ),
            (
                "match_barrier",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_match(inout out List[Float32]) {
    let i = gpu_global_id_x()
    match i {
        0 => {
            discard gpu_barrier()
        }
        _ => {}
    }
    out[i] = 1.0 as Float32
}
"#,
            ),
            (
                "nested_expr_barrier",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_nested(inout out List[Float32], n UInt32) {
    let i = gpu_global_id_x()
    let v Float32 = if i < (n as Int) {
        discard gpu_barrier()
        1.0 as Float32
    } else {
        0.0 as Float32
    }
    out[i] = v
}
"#,
            ),
            (
                "after_divergent_early_return",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_early_ret(inout out List[Float32], n UInt32) {
    let i = gpu_global_id_x()
    if i >= (n as Int) {
        return
    }
    discard gpu_barrier()
    out[i] = 1.0 as Float32
}
"#,
            ),
            (
                "loop_with_divergent_break",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_loop_break(inout out List[Float32]) {
    let i = gpu_global_id_x()
    var k = 0
    while k < 4 {
        discard gpu_barrier()
        if i == k {
            break
        }
        k += 1
    }
    out[i] = 1.0 as Float32
}
"#,
            ),
            (
                "loop_with_divergent_return",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_loop_ret(inout out List[Float32]) {
    let i = gpu_global_id_x()
    var k = 0
    while k < 4 {
        discard gpu_barrier()
        if i == k {
            return
        }
        k += 1
    }
    out[i] = 1.0 as Float32
}
"#,
            ),
            (
                "multi_iter_two_backedge_loop_divergence",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_two_backedge_loop(inout out List[Float32]) {
    let lane = gpu_local_id_x()
    var limit = 2
    var next_limit = 2
    var i = 0
    while i < limit {
        discard gpu_barrier()
        limit = next_limit
        next_limit = lane + 1
        i += 1
    }
    out[gpu_global_id_x()] = 1.0 as Float32
}
"#,
            ),
            (
                "multi_iter_four_hop_chain_divergence",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_four_hop_loop(inout out List[Float32]) {
    let lane = gpu_local_id_x()
    var a = 0
    var b = 0
    var c = 0
    var d = 0
    var k = 0
    while k < 8 {
        if a > 0 {
            discard gpu_barrier()
        }
        a = b
        b = c
        c = d
        d = lane
        k += 1
    }
    out[gpu_global_id_x()] = 1.0 as Float32
}
"#,
            ),
            (
                "continue_backedge_divergence",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_continue_backedge(inout out List[Float32]) {
    let lane = gpu_local_id_x()
    var x = 0
    var k = 0
    while k < 4 {
        if x > 0 {
            discard gpu_barrier()
        }
        if k == 1 {
            x = lane
            k += 1
            continue
        }
        x = 0
        k += 1
    }
    out[gpu_global_id_x()] = 1.0 as Float32
}
"#,
            ),
            (
                "shared_mem_tainted_barrier",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_shared_mem_taint(inout out List[Float32]) {
    var tile = gpu_shared_f32(16)
    let lane = gpu_local_id_x()
    tile[0] = lane as Float32
    if tile[0] > (0.0 as Float32) {
        discard gpu_barrier()
    }
    out[gpu_global_id_x()] = tile[0]
}
"#,
            ),
            (
                "unanalyzed_helper_cond_barrier",
                r#"
import std.nn.gpu
pure fn mystery(x Int) Int { x + 1 }

@gpu.kernel
pub fn bad_helper_cond_barrier(inout out List[Float32]) {
    if mystery(0) > 0 {
        discard gpu_barrier()
    }
    out[gpu_global_id_x()] = 1.0 as Float32
}
"#,
            ),
            (
                "shadow_let_in_both_if_else_branches",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn shadow_scope(flag UInt32) {
    let lane = gpu_local_id_x() as Int
    if flag == (0 as UInt32) {
        let lane = 0
    } else {
        let lane = 0
    }
    if lane == 0 {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "shadow_let_in_inner_block",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn shadow_block_scope() {
    let lane = gpu_local_id_x() as Int
    {
        let lane = 0
        discard lane
    }
    if lane == 0 {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "shadow_let_in_one_branch_assign_in_other",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn shadow_then_assign_else(flag UInt32) {
    var lane = gpu_local_id_x() as Int
    if flag == (0 as UInt32) {
        let lane = 0
        discard lane
    } else {
        lane = 0
    }
    if lane == 0 {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "shadow_for_binding_preserves_outer_lane",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn shadow_for_scope() {
    let lane = gpu_local_id_x() as Int
    for lane in 0..4 {
        discard lane
    }
    if lane == 0 {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "shadow_match_pattern_preserves_outer_lane",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn shadow_match_scope(flag UInt32) {
    let lane = gpu_local_id_x() as Int
    match flag as Int {
        lane => { discard lane }
    }
    if lane == 0 {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "divergent_branch_const_assign_outer_var",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn divergent_const_assign() {
    let lane = gpu_local_id_x() as Int
    var x = 0
    if lane == 0 {
        x = 1
    } else {
        x = 2
    }
    if x == 1 {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "block_expr_shadow_let_reading_outer_lane",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn block_expr_reads_outer_lane() {
    let lane = gpu_local_id_x() as Int
    let v = {
        let x = lane
        x
    }
    if v == 0 {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "nested_block_unused_zero_no_varid_collision",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_nested_block_barrier() {
    let v Int = {
        let x = gpu_local_id_x() as Int
        {
            let unused = 0
            discard unused
        }
        x
    }
    if v == 0 {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "nested_block_let_unused_zero_no_varid_collision",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_nested_block_let_barrier() {
    let v Int = {
        let x = gpu_local_id_x() as Int
        discard {
            let unused = 0
            unused
        }
        x
    }
    if v == 0 {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "opaque_diff_not_simplified_to_zero",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_opaque_sub_barrier(a List[Float32]) {
    let lane = gpu_local_id_x() as Int
    let d = a[lane] - a[lane + 1]
    if d == (0.0 as Float32) {
        discard gpu_barrier()
    }
}
"#,
            ),
            (
                "short_circuit_and_divergent_barrier",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_short_circuit_barrier() {
    let lane = gpu_local_id_x() as Int
    discard (lane == 0) && {
        discard gpu_barrier()
        true
    }
}
"#,
            ),
            (
                "short_circuit_and_divergent_mutation",
                r#"
import std.nn.gpu
@gpu.kernel
pub fn bad_short_circuit_mutation() {
    let lane = gpu_local_id_x() as Int
    var x = 0
    discard (lane == 0) && {
        x = 1
        true
    }
    if x == 1 {
        discard gpu_barrier()
    }
}
"#,
            ),
        ];
        for (name, src) in barrier_cases {
            let rep = check_program(&parse(src).unwrap_or_else(|e| panic!("parse {}: {}", name, e)));
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0842"),
                "barrier case `{}` MUST be rejected with E0842, got {:?}",
                name,
                rep.diagnostics
            );
            assert!(
                !rep.proofs.iter().any(|p| p.obligation.contains("barrier-uniformity")),
                "barrier case `{}` MUST NOT emit barrier-uniformity proof, got {:?}",
                name,
                rep.proofs
            );
        }

        // 3b. Positive control: block expression shadowing `lane = 0` produces a uniform `v == 0`.
        let uniform_shadow_block = r#"
import std.nn.gpu
@gpu.kernel
pub fn ok_shadow_block_expr(inout out List[Float32]) {
    let lane = gpu_local_id_x() as Int
    let v Int = {
        let lane = 0
        lane
    }
    if v == 0 {
        discard gpu_barrier()
    }
    out[gpu_global_id_x()] = lane as Float32
}
"#;
        let ok_sb = check_program(&parse(uniform_shadow_block).expect("parse ok_shadow_block_expr"));
        assert!(
            ok_sb.ok && ok_sb.proofs.iter().any(|p| p.obligation.contains("barrier-uniformity")),
            "expected shadowed constant block expr to pass E0842 with barrier-uniformity proof, got diags={:?} proofs={:?}",
            ok_sb.diagnostics,
            ok_sb.proofs
        );

        // 4. Unanalyzed callee inside `@gpu.kernel`: MUST NOT falsely claim `workgroup-uniform barriers`.
        let unproved_src = r#"
import std.nn.gpu
pure fn helper_scale(x Float32) Float32 { x * (2.0 as Float32) }

@gpu.kernel
pub fn unproved_helper_kernel(x List[Float32], inout out List[Float32]) {
    let i = gpu_global_id_x()
    out[i] = helper_scale(x[i])
}
"#;
        let unproved_rep = check_program(&parse(unproved_src).expect("parse unproved helper kernel"));
        assert!(
            !unproved_rep
                .proofs
                .iter()
                .any(|p| p.obligation.contains("barrier-uniformity")),
            "kernel with unanalyzed callee MUST NOT claim workgroup-uniform barriers, got {:?}",
            unproved_rep.proofs
        );
    }


    #[test]
    fn proves_list_filled_and_push_loop_ensures_lengths_and_rejects_false_postcondition() {
        let ok_src = r#"
pub pure fn fill_zeros(m Int, n Int) List[Float]
    requires m > 0 && n > 0
    ensures len(result) == m * n
{
    let total = m * n
    var out = list_filled(total, 0.0)
    var i = 0
    while i < total {
        out[i] = 1.0
        i += 1
    }
    out
}

pub pure fn map_scale(x List[Float], s Float) List[Float]
    ensures len(result) == len(x)
{
    let n = len(x)
    var out List[Float] = []
    var i = 0
    while i < n
        invariant i >= 0 && i <= n && len(out) == i
    {
        out = push(out, x[i] * s)
        i += 1
    }
    out
}

pub pure fn chain_scale(x List[Float]) List[Float]
    ensures len(result) == len(x)
{
    let y = map_scale(x, 2.0)
    map_scale(y, 0.5)
}
"#;
        let ok_rep = check_program(&parse(ok_src).expect("parse ok list length ensures"));
        assert!(
            ok_rep.ok,
            "expected list_filled, push-loop, and chained list-length ensures to verify cleanly, got {:?}",
            ok_rep.diagnostics
        );

        let bad_src = r#"
pub pure fn wrong_len(x List[Float]) List[Float]
    ensures len(result) == len(x) + 1
{
    let n = len(x)
    var out List[Float] = []
    var i = 0
    while i < n
        invariant i >= 0 && i <= n && len(out) == i
    {
        out = push(out, x[i])
        i += 1
    }
    out
}
"#;
        let bad_rep = check_program(&parse(bad_src).expect("parse bad list length ensures"));
        assert!(
            !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "V1004" || d.code == "V1005"),
            "false `len(result) == len(x) + 1` postcondition MUST be rejected, got {:?}",
            bad_rep.diagnostics
        );
    }


    #[test]
    fn p1_fairness_liveness_none_wf_sf_parameter_scope_and_self_loop_soundness() {
        // 1. Direct regression for `check_liveness_leads_to` on an infinite self-loop in ¬goal
        //    (previously falsely passed under reverse-BFS `AG EF Q`!).
        let self_loop_res = check_liveness_leads_to(
            "SelfLoopInPending",
            0i64,
            |&s| s == 0,
            |&s| s == 1,
            |&s| {
                if s == 0 {
                    vec![("RetrySelf".into(), 0), ("Finish".into(), 1)]
                } else {
                    vec![]
                }
            },
        );
        assert!(
            !self_loop_res.passed,
            "infinite self-loop `0 -> 0` in ¬goal MUST fail liveness: {:?}",
            self_loop_res
        );
        assert!(
            self_loop_res.counterexample_trace.iter().any(|x| x == "RetrySelf"),
            "counterexample must exhibit the self-loop edge: {:?}",
            self_loop_res.counterexample_trace
        );

        // 2. 3-way `None` vs `WF` vs `SF` separation on a Crash/Recover/Finish StateMachine
        //    (exact match to TLA+ `Pending <-> Crashed`, `Finish` enabled only in `Pending`):
        //    - None: fails with `<STUTTER>`
        //    - WF(Recover) + WF(Finish): fails with cycle `[Crash, Recover]` (Finish not continuously enabled!)
        //    - WF(Recover) + SF(Finish): PROVED ExhaustiveInModel!
        let wf_sf_src = r#"
import std.verify
enum Phase { Pending, Crashed, Done }
enum Ev { Crash, Recover, Finish }
enum Rej { Disabled }

record RetryJob {
    phase Phase
}

pure fn is_pending(p Phase) Bool {
    match p { Pending => true, _ => false }
}

pure fn is_crashed(p Phase) Bool {
    match p { Crashed => true, _ => false }
}

pure fn is_done(s RetryJob) Bool {
    match s.phase { Done => true, _ => false }
}

impl RetryJob {
    pure fn step(self, ev Ev) Result[RetryJob, Rej] {
        match ev {
            Crash => if is_pending(self.phase) { Ok(RetryJob { phase = Crashed }) } else { Err(Disabled) }
            Recover => if is_crashed(self.phase) { Ok(RetryJob { phase = Pending }) } else { Err(Disabled) }
            Finish => if is_pending(self.phase) { Ok(RetryJob { phase = Done }) } else { Err(Disabled) }
        }
    }
}

pure fn init_job() RetryJob { RetryJob { phase = Pending } }
pure fn job_events() List[Ev] { [Crash, Recover, Finish] }

@verify.model_check(
    init = init_job,
    events = job_events,
    eventually = [is_done],
    expect_violation = "eventually::is_done"
)
pure fn check_unfair_fails_stutter() Bool { true }

@verify.model_check(
    init = init_job,
    events = job_events,
    eventually = [is_done],
    weak_fair = [Recover, Finish],
    expect_violation = "eventually::is_done"
)
pure fn check_wf_still_starves_finish_via_crash_cycle() Bool { true }

@verify.model_check(
    init = init_job,
    events = job_events,
    eventually = [is_done],
    weak_fair = [Recover],
    strong_fair = [Finish]
)
pure fn check_sf_proves_liveness() Bool { true }
"#;
        let wf_sf_prog = parse(wf_sf_src).expect("parse wf_sf_src");
        let wf_sf_rep = check_program(&wf_sf_prog);
        assert!(
            wf_sf_rep.ok,
            "3-way None/WF/SF program must verify cleanly: {:?}",
            wf_sf_rep.diagnostics
        );
        let mc = check_program_protocols(&wf_sf_prog);
        assert!(mc.ok, "3-way None/WF/SF modelcheck failed: {:?}", mc.cases);
        let c_unfair = mc.cases.iter().find(|c| c.case_name == "check_unfair_fails_stutter").unwrap();
        assert_eq!(c_unfair.verdict, ModelCheckVerdict::CounterexampleFound);
        assert!(c_unfair.counterexample_cycle_events.is_empty(), "unfair must fail via stuttering");
        assert!(c_unfair.counterexample_trace.contains(&"<STUTTER>".to_string()));

        let c_wf = mc.cases.iter().find(|c| c.case_name == "check_wf_still_starves_finish_via_crash_cycle").unwrap();
        assert_eq!(c_wf.verdict, ModelCheckVerdict::CounterexampleFound);
        assert!(
            c_wf.counterexample_cycle_events.contains(&"Crash".to_string())
                && c_wf.counterexample_cycle_events.contains(&"Recover".to_string()),
            "WF must find concrete [Crash, Recover] lasso cycle, got {:?}",
            c_wf.counterexample_cycle_events
        );

        let c_sf = mc.cases.iter().find(|c| c.case_name == "check_sf_proves_liveness").unwrap();
        assert_eq!(c_sf.verdict, ModelCheckVerdict::ExhaustiveInModel);
        assert!(c_sf.passed);

        // 3. Existential `WF(∃ x: Step(x))` (`weak_fair = [Step]`) vs
        //    Universal `∀ x: WF(Step(x))` (`weak_fair = [each(Step)]`) parameter-scope separation!
        let param_src = r#"
import std.verify
enum TaskEv { Step(Int), Reset1 }
enum TaskRej { Nope }

record TwoTasks {
    t1 Bool
    t2 Bool
}

impl TwoTasks {
    pure fn step(self, ev TaskEv) Result[TwoTasks, TaskRej] {
        match ev {
            Step(id) => {
                if id == 1 && !self.t1 && !self.t2 {
                    Ok(TwoTasks { t1 = true, t2 = self.t2 })
                } else if id == 2 && !self.t2 {
                    Ok(TwoTasks { t1 = self.t1, t2 = true })
                } else {
                    Err(Nope)
                }
            }
            Reset1 => {
                if self.t1 && !self.t2 {
                    Ok(TwoTasks { t1 = false, t2 = self.t2 })
                } else {
                    Err(Nope)
                }
            }
        }
    }
}

pure fn init_tasks() TwoTasks { TwoTasks { t1 = false, t2 = false } }
pure fn task_events() List[TaskEv] { [Step(1), Step(2), Reset1] }
pure fn task2_done(s TwoTasks) Bool { s.t2 }

@verify.model_check(
    init = init_tasks,
    events = task_events,
    eventually = [task2_done],
    weak_fair = [Step, Reset1],
    expect_violation = "eventually::task2_done"
)
pure fn existential_wf_allows_task2_starvation() Bool { true }

@verify.model_check(
    init = init_tasks,
    events = task_events,
    eventually = [task2_done],
    weak_fair = [each(Step)]
)
pure fn universal_wf_proves_task2_progress() Bool { true }
"#;
        let param_prog = parse(param_src).expect("parse param_src");
        let param_rep = check_program(&param_prog);
        assert!(
            param_rep.ok,
            "existential vs universal WF program failed: {:?}",
            param_rep.diagnostics
        );
        let pmc = check_program_protocols(&param_prog);
        assert!(pmc.ok, "existential vs universal WF modelcheck failed: {:?}", pmc.cases);
        let c_ex = pmc.cases.iter().find(|c| c.case_name == "existential_wf_allows_task2_starvation").unwrap();
        assert_eq!(c_ex.verdict, ModelCheckVerdict::CounterexampleFound);
        assert!(
            c_ex.counterexample_cycle_events.contains(&"Step(1)".to_string())
                && c_ex.counterexample_cycle_events.contains(&"Reset1".to_string()),
            "existential WF must starve Step(2) via [Step(1), Reset1] cycle: {:?}",
            c_ex.counterexample_cycle_events
        );
        let c_univ = pmc.cases.iter().find(|c| c.case_name == "universal_wf_proves_task2_progress").unwrap();
        assert_eq!(c_univ.verdict, ModelCheckVerdict::ExhaustiveInModel);
        assert!(c_univ.passed);

        // 4. Fail-closed on typo / unknown fairness target -> Unknown + E0951!
        let bad_fair_src = r#"
import std.verify
enum MiniEv { Go }
enum MiniRej { No }
record Mini { done Bool }
impl Mini {
    pure fn step(self, ev MiniEv) Result[Mini, MiniRej] {
        match ev { Go => if !self.done { Ok(Mini { done = true }) } else { Err(No) } }
    }
}
pure fn mini_init() Mini { Mini { done = false } }
pure fn mini_evs() List[MiniEv] { [Go] }
pure fn mini_done(m Mini) Bool { m.done }

@verify.model_check(init = mini_init, events = mini_evs, eventually = [mini_done], weak_fair = [TypoAction])
pure fn bad_fair_check() Bool { true }
"#;
        let bad_fair_prog = parse(bad_fair_src).expect("parse bad_fair_src");
        let bad_fair_mc = check_program_protocols(&bad_fair_prog);
        assert!(!bad_fair_mc.ok);
        assert_eq!(bad_fair_mc.cases[0].verdict, ModelCheckVerdict::Unknown);
        let bad_fair_v = check_program(&bad_fair_prog);
        assert!(
            !bad_fair_v.ok && bad_fair_v.diagnostics.iter().any(|d| d.code == "E0951"),
            "unknown fairness target must fail closed with E0951: {:?}",
            bad_fair_v.diagnostics
        );
    }


    #[test]
    fn p0_modelcheck_negative_control_vs_fault_traversed_semantics() {
        // 1. Exact user repro: standalone `@verify.model_check(..., expect_violation = "non_neg")`
        //    with NO paired baseline and Init ALREADY violating `non_neg` (0 steps executed).
        //    `expect_violation` accurately means "found specified counterexample", so
        //    `passed == true` AND `fault_traversed == None` (NEVER fabricated `Some(true)`!).
        let init_broken_standalone = r#"
import std.verify
enum Ev { Inc }
enum Rej { No }
record Counter { n Int }
impl Counter {
    pure fn step(self, ev Ev) Result[Counter, Rej] {
        match ev { Inc => Ok(Counter { n = self.n + 1 }) }
    }
}
pure fn bad_init() Counter { Counter { n = -1 } }
pure fn evs() List[Ev] { [Inc] }
pure fn non_neg(c Counter) Bool { c.n >= 0 }

@verify.model_check(init = bad_init, events = evs, invariants = [non_neg], expect_violation = "non_neg", max_states = 16)
pure fn only_negative_init_violates() Bool { true }
"#;
        let p1 = parse(init_broken_standalone).unwrap();
        let mc1 = check_program_protocols(&p1);
        assert!(mc1.ok, "standalone expect_violation finding Init violation must pass as expected-counterexample: {:?}", mc1.cases);
        let c1 = &mc1.cases[0];
        assert_eq!(c1.verdict, ModelCheckVerdict::CounterexampleFound);
        assert!(c1.passed);
        assert_eq!(c1.violated_invariant.as_deref(), Some("non_neg"));
        assert!(c1.counterexample_events.is_empty(), "0 steps executed at Init");
        assert_eq!(
            c1.fault_traversed, None,
            "standalone expect_violation without paired baseline MUST NOT claim fault_traversed=Some(true)"
        );

        // 2. Paired `baseline = safe_base` where mutated Init ALREADY violates `non_neg` (0 steps!):
        //    MUST FAIL with `fault_traversed == Some(false)` because no fault step was ever traversed!
        let paired_init_broken = r#"
import std.verify
enum Ev { Inc, FaultDec }
enum Rej { No }
record Counter { n Int }
impl Counter {
    pure fn step(self, ev Ev) Result[Counter, Rej] {
        match ev {
            Inc => if self.n < 2 { Ok(Counter { n = self.n + 1 }) } else { Err(No) }
            FaultDec => Ok(Counter { n = self.n - 1 })
        }
    }
}
pure fn good_init() Counter { Counter { n = 0 } }
pure fn bad_init() Counter { Counter { n = -1 } }
pure fn safe_evs() List[Ev] { [Inc] }
pure fn fault_evs() List[Ev] { [Inc, FaultDec] }
pure fn non_neg(c Counter) Bool { c.n >= 0 }

@verify.model_check(init = good_init, events = safe_evs, invariants = [non_neg], max_states = 16)
pure fn safe_base() Bool { true }

@verify.model_check(baseline = safe_base, init = bad_init, events = fault_evs, invariants = [non_neg], expect_violation = "non_neg", max_states = 16)
pure fn paired_bad_init_0_steps() Bool { true }
"#;
        let p2 = parse(paired_init_broken).unwrap();
        let mc2 = check_program_protocols(&p2);
        assert!(!mc2.ok, "paired negative control violating at Init (0 steps) MUST fail");
        let c2 = mc2.cases.iter().find(|c| c.case_name == "paired_bad_init_0_steps").unwrap();
        assert_eq!(c2.verdict, ModelCheckVerdict::CounterexampleFound);
        assert!(!c2.passed);
        assert_eq!(c2.fault_traversed, Some(false));
        assert!(!check_program(&p2).ok, "taut check must fail closed");

        // 3. Paired `baseline = safe_base, fault_action = UnusedFault` where a DIFFERENT action breaks `non_neg`:
        //    MUST FAIL with `fault_traversed == Some(false)` because `UnusedFault` was never executed!
        let paired_wrong_fault = r#"
import std.verify
enum Ev { Inc, OtherBug, UnusedFault }
enum Rej { No }
record Counter { n Int }
impl Counter {
    pure fn step(self, ev Ev) Result[Counter, Rej] {
        match ev {
            Inc => if self.n < 2 { Ok(Counter { n = self.n + 1 }) } else { Err(No) }
            OtherBug => Ok(Counter { n = -5 })
            UnusedFault => if self.n == 99 { Ok(Counter { n = -9 }) } else { Err(No) }
        }
    }
}
pure fn good_init() Counter { Counter { n = 0 } }
pure fn safe_evs() List[Ev] { [Inc] }
pure fn bug_evs() List[Ev] { [Inc, OtherBug, UnusedFault] }
pure fn non_neg(c Counter) Bool { c.n >= 0 }

@verify.model_check(init = good_init, events = safe_evs, invariants = [non_neg], max_states = 16)
pure fn safe_base() Bool { true }

@verify.model_check(baseline = safe_base, fault_action = UnusedFault, init = good_init, events = bug_evs, invariants = [non_neg], expect_violation = "non_neg", max_states = 16)
pure fn paired_unhit_fault_action() Bool { true }
"#;
        let p3 = parse(paired_wrong_fault).unwrap();
        let mc3 = check_program_protocols(&p3);
        assert!(!mc3.ok);
        let c3 = mc3.cases.iter().find(|c| c.case_name == "paired_unhit_fault_action").unwrap();
        assert!(!c3.passed);
        assert_eq!(c3.fault_traversed, Some(false));

        // 4. Paired `baseline = capped_base` where baseline hits state budget (`Unknown`):
        //    paired fault MUST fail closed with `Unknown` and `fault_traversed == Some(false)`!
        let paired_unknown_base = r#"
import std.verify
enum Ev { Inc, FaultDec }
enum Rej { No }
record Counter { n Int }
impl Counter {
    pure fn step(self, ev Ev) Result[Counter, Rej] {
        match ev {
            Inc => if self.n < 10 { Ok(Counter { n = self.n + 1 }) } else { Err(No) }
            FaultDec => Ok(Counter { n = self.n - 1 })
        }
    }
}
pure fn good_init() Counter { Counter { n = 0 } }
pure fn safe_evs() List[Ev] { [Inc] }
pure fn fault_evs() List[Ev] { [Inc, FaultDec] }
pure fn non_neg(c Counter) Bool { c.n >= 0 }

@verify.model_check(init = good_init, events = safe_evs, invariants = [non_neg], max_states = 2)
pure fn capped_base() Bool { true }

@verify.model_check(baseline = capped_base, fault_action = FaultDec, init = good_init, events = fault_evs, invariants = [non_neg], expect_violation = "non_neg", max_states = 16)
pure fn paired_against_incomplete_base() Bool { true }
"#;
        let p4 = parse(paired_unknown_base).unwrap();
        let mc4 = check_program_protocols(&p4);
        assert!(!mc4.ok);
        let c4 = mc4.cases.iter().find(|c| c.case_name == "paired_against_incomplete_base").unwrap();
        assert_eq!(c4.verdict, ModelCheckVerdict::Unknown);
        assert!(!c4.passed);
        assert_eq!(c4.fault_traversed, Some(false));

        // 5. Valid paired baseline (`ExhaustiveInModel` PASS) + genuine fault step hit:
        //    PASSES with `fault_traversed == Some(true)`!
        let paired_valid = paired_unknown_base.replace("max_states = 2", "max_states = 32");
        let p5 = parse(&paired_valid).unwrap();
        let mc5 = check_program_protocols(&p5);
        assert!(mc5.ok, "valid paired baseline + fault must pass: {:?}", mc5.cases);
        let c5 = mc5.cases.iter().find(|c| c.case_name == "paired_against_incomplete_base").unwrap();
        assert_eq!(c5.verdict, ModelCheckVerdict::CounterexampleFound);
        assert!(c5.passed);
        assert_eq!(c5.fault_traversed, Some(true));
        assert_eq!(c5.counterexample_events, vec!["FaultDec".to_string()]);
    }


    #[test]
    fn executable_state_machine_and_lock_lattice_repo_examples_verify_cleanly() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let prog = taut_pkg::load_package(
            &repo_root.join("examples/protocols/fenced_lease.taut"),
            taut_pkg::LoadMode::Production,
        )
        .expect("load fenced_lease.taut");
        let vrep = check_program(&prog);
        assert!(vrep.ok, "fenced_lease.taut must pass check_program: {:?}", vrep.diagnostics);
        let mc = check_program_protocols(&prog);
        assert!(mc.ok, "fenced_lease.taut must pass modelcheck: {:?}", mc.cases);
        assert!(mc.cases.len() >= 4, "expected lock lattice + state machine cases, got {:?}", mc.cases);
    }


    #[test]
    fn ghost_field_ever_settled_non_interference_and_modelcheck() {
        // 1. Contextual syntax disambiguation: ordinary records & impls need zero annotations,
        //    and even an ordinary field literally named `ghost Int` parses with `is_ghost == false`.
        let compat_src = r#"
pub record LegacyNamedGhost {
    ghost Int
    other Bool
}
pub fn use_legacy(r LegacyNamedGhost) Int {
    if r.other { r.ghost + 1 } else { r.ghost }
}
"#;
        let compat_prog = parse(compat_src).expect("parse field literally named ghost");
        let rec = compat_prog
            .items
            .iter()
            .find_map(|it| match it {
                taut_syntax::Item::Record(r) => Some(r),
                _ => None,
            })
            .unwrap();
        assert_eq!(rec.fields[0].name, "ghost");
        assert!(!rec.fields[0].is_ghost);
        let compat_rep = check_program(&compat_prog);
        assert!(compat_rep.ok, "legacy field named `ghost` must pass: {:?}", compat_rep.diagnostics);

        // 2. Real industrial protocol `examples/protocols/effect_budget_protocol.taut` with
        //    `ghost ever_settled Bool`: zero extra annotations on `impl StateMachine` or `record`,
        //    model checker still explores all 1,846 safe states AND catches reopen settled bug!
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let eb_path = repo_root.join("examples/protocols/effect_budget_protocol.taut");
        let eb_prog = taut_pkg::load_package(&eb_path, taut_pkg::LoadMode::Production)
            .expect("load effect_budget_protocol.taut");
        let eb_rec = eb_prog
            .items
            .iter()
            .find_map(|it| match it {
                taut_syntax::Item::Record(r) if r.name == "EffectBudget" => Some(r),
                _ => None,
            })
            .expect("EffectBudget record");
        assert_eq!(eb_rec.fields.len(), 17);
        assert_eq!(
            eb_rec.fields.iter().filter(|f| f.is_ghost).map(|f| f.name.as_str()).collect::<Vec<_>>(),
            vec!["ever_settled"]
        );
        let eb_rep = check_program(&eb_prog);
        assert!(eb_rep.ok, "effect_budget_protocol.taut failed verification: {:?}", eb_rep.diagnostics);
        let eb_mc = check_program_protocols(&eb_prog);
        assert!(eb_mc.ok, "effect_budget_protocol.taut modelcheck failed: {:?}", eb_mc.cases);
        let safe_case = eb_mc
            .cases
            .iter()
            .find(|c| c.case_name == "verify_effect_budget_safe")
            .unwrap();
        assert_eq!(safe_case.verdict, ModelCheckVerdict::ExhaustiveInModel);
        assert_eq!(safe_case.states_explored, 1846);
        let reopen_case = eb_mc
            .cases
            .iter()
            .find(|c| c.case_name == "verify_effect_budget_reopen_settled_bug_caught")
            .unwrap();
        assert!(reopen_case.passed);
        assert_eq!(reopen_case.verdict, ModelCheckVerdict::CounterexampleFound);
        assert_eq!(
            reopen_case.violated_invariant.as_deref(),
            Some("settled_reservation_never_reopens")
        );
        assert_eq!(reopen_case.fault_traversed, Some(true));

        // 3. Allowed pure ghost patterns: multi-step ghost local flowing strictly to ghost field
        //    + `ghost { assert ... }` + `@verify.model_check` invariant reading ghost field.
        let allowed_src = r#"
pub record Ledger {
    settled Bool
    hold Int
    ghost ever_settled Bool
}
pub pure fn inv_no_reopen(s Ledger) Bool {
    if s.ever_settled { s.settled && s.hold == 0 } else { true }
}
pub pure fn init_ledger() Ledger {
    Ledger { settled = false, hold = 20, ever_settled = false }
}
pub pure fn settle(s Ledger) Ledger {
    let next_ever = s.ever_settled || true
    var next = s
    mutate next {
        next.settled = true
        next.hold = 0
        next.ever_settled = next_ever
    }
    ghost {
        assert next.ever_settled
    }
    next
}
"#;
        let allowed_prog = parse(allowed_src).expect("parse allowed ghost patterns");
        // Note: `inv_no_reopen` is NOT registered in `@verify.model_check` here, so test BOTH:
        // (a) unregistered `inv_no_reopen` MUST be rejected as a production function leaking ghost!
        let unreg_diags = taut_verify::ghost::check_ghost_field_non_interference(&allowed_prog);
        assert!(
            unreg_diags.iter().any(|d| d.code == "E0703" && d.message.contains("inv_no_reopen")),
            "unregistered pure fn returning ghost-dependent value must be rejected with E0703, got: {:?}",
            unreg_diags
        );
        // (b) When `inv_no_reopen` IS registered in `@verify.model_check`, it is allowed as spec-only!
        let allowed_with_mc = format!(
            "{allowed_src}\n@verify.model_check(init = init_ledger, invariants = [inv_no_reopen])\npub pure fn check_l() Bool {{ true }}\n"
        );
        let allowed_mc_prog = parse(&allowed_with_mc).expect("parse allowed with @verify.model_check");
        let allowed_diags = taut_verify::ghost::check_ghost_field_non_interference(&allowed_mc_prog);
        assert!(
            allowed_diags.is_empty(),
            "valid pure ghost update + @verify.model_check invariant must have 0 E0703 diagnostics, got: {:?}",
            allowed_diags
        );

        // 4. Non-interference negative controls: EVERY attempt for `ever_settled` to affect
        //    production branches, loops, non-ghost writes, return values, or effects MUST fail with E0703!
        let base_rec = r#"
import std.verify
pub record Ledger {
    settled Bool
    hold Int
    ghost ever_settled Bool
}
pub pure fn inv_no_reopen(s Ledger) Bool {
    if s.ever_settled { s.settled && s.hold == 0 } else { true }
}
pub pure fn init_ledger() Ledger {
    Ledger { settled = false, hold = 20, ever_settled = false }
}
@verify.model_check(init = init_ledger, invariants = [inv_no_reopen])
pub pure fn spec_reg() Bool { true }
"#;
        let bad_cases: &[(&str, &str)] = &[
            (
                "production if branch on ghost field",
                r#"
pub fn bad_branch(s Ledger) Int {
    if s.ever_settled { 1 } else { 0 }
}
"#,
            ),
            (
                "production if statement mutating non-ghost field under ghost guard",
                r#"
pub fn bad_guard_write(s Ledger) Ledger {
    var next = s
    if s.ever_settled {
        mutate next {
            next.hold = 0
        }
    }
    next
}
"#,
            ),
            (
                "direct write of ghost field into non-ghost field",
                r#"
pub fn bad_direct_write(s Ledger) Ledger {
    var next = s
    mutate next {
        next.settled = s.ever_settled
    }
    next
}
"#,
            ),
            (
                "ghost field flowing into non-ghost RecordLit field",
                r#"
pub fn bad_record_lit(s Ledger) Ledger {
    Ledger { settled = s.ever_settled, hold = s.hold, ever_settled = s.ever_settled }
}
"#,
            ),
            (
                "indirect taint via local variable into production branch and write",
                r#"
pub fn bad_indirect_taint(s Ledger) Ledger {
    let flag = s.ever_settled
    let h = if flag { 0 } else { s.hold }
    var next = s
    mutate next {
        next.hold = h
    }
    next
}
"#,
            ),
            (
                "production match branch on ghost field",
                r#"
pub fn bad_match(s Ledger) Int {
    match s.ever_settled {
        true => 1
        false => 0
    }
}
"#,
            ),
            (
                "production while loop conditioned on ghost field",
                r#"
pub fn bad_while(s Ledger) Int {
    var i = 0
    while s.ever_settled && i < 1 {
        i += 1
    }
    i
}
"#,
            ),
            (
                "production main calling spec-only ghost-observing invariant in branch",
                r#"
pub fn main() Int {
    let s = init_ledger()
    if inv_no_reopen(s) { 1 } else { 0 }
}
"#,
            ),
            (
                "impure side-effecting call inside ghost field update",
                r#"
pub fn impure_side_effect() Bool {
    discard print(1)
    true
}
pub fn bad_impure_ghost_write(s Ledger) Ledger {
    var next = s
    mutate next {
        next.ever_settled = impure_side_effect()
    }
    next
}
"#,
            ),
            (
                "runtime assert depending on ghost field",
                r#"
pub fn bad_runtime_assert(s Ledger) Int {
    assert !s.ever_settled
    0
}
"#,
            ),
        ];

        for (label, snippet) in bad_cases {
            let full = format!("{base_rec}\n{snippet}");
            let p = parse(&full).unwrap_or_else(|e| panic!("parse failed for `{label}`: {e}"));
            let rep = check_program(&p);
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0703"),
                "non-interference negative control `{label}` MUST be rejected with E0703, got ok={} diags={:?}",
                rep.ok,
                rep.diagnostics
            );
        }
    }


    #[test]
    fn unified_state_machine_and_ghost_non_interference_across_repo() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();

        for rel in [
            "examples/protocols/fenced_lease.taut",
            "examples/dast_os_kernel/kernel_v2.taut",
        ] {
            let prog = taut_pkg::load_package(
                &repo_root.join(rel),
                taut_pkg::LoadMode::Production,
            )
            .unwrap_or_else(|e| panic!("load {rel}: {e}"));
            let mc = check_program_protocols(&prog);
            assert!(mc.ok, "modelcheck failed for {rel}: {:?}", mc.cases);
        }

        // `@ghost` field non-interference on executable `StateMachine` (`E0703`)
        let ghost_ok = parse(r#"
import std.verify
pub enum Ev { Settle, Reopen }
pub enum Rej { Already }
pub record Hist {
    settled Bool
    hold Int
    ghost ever_settled Bool
}
pub pure fn init_h() Hist { Hist { settled = false, hold = 20, ever_settled = false } }
pub pure fn safe_evs(s Hist) List[Ev] { [Settle] }
pub pure fn fault_evs(s Hist) List[Ev] { [Settle, Reopen] }
pub pure fn settled_never_reopens(s Hist) Bool { !s.ever_settled || (s.settled && s.hold == 0) }
@verify.model_check(name = "safe", init = init_h, events = safe_evs, invariants = [settled_never_reopens], max_states = 32)
@verify.model_check(name = "fault_reopen", baseline = safe, fault_action = Reopen, init = init_h, events = fault_evs, invariants = [settled_never_reopens], expect_violation = "settled_never_reopens", max_states = 32)
impl StateMachine for Hist {
    type Event = Ev
    type Rejection = Rej
    pub pure fn step(self, ev Ev) Result[Hist, Rej] {
        match ev {
            Settle => if !self.settled { Ok(Hist { settled = true, hold = 0, ever_settled = true }) } else { Err(Already) }
            Reopen => if self.settled { Ok(Hist { settled = false, hold = 20, ever_settled = self.ever_settled }) } else { Err(Already) }
        }
    }
}
"#).unwrap();
        let ok_rep = check_program(&ghost_ok);
        assert!(ok_rep.ok, "valid @ghost state machine must pass: {:?}", ok_rep.diagnostics);
        let ok_mc = check_program_protocols(&ghost_ok);
        assert!(ok_mc.ok && ok_mc.cases[1].fault_traversed == Some(true));

        let ghost_bad_guard = parse(r#"
pub record Hist {
    settled Bool
    ghost ever_settled Bool
}
pub pure fn leak_guard(s Hist) Hist {
    if !s.ever_settled { Hist { settled = true, ever_settled = true } } else { s }
}
"#).unwrap();
        let pbg_rep = check_program(&ghost_bad_guard);
        assert!(
            !pbg_rep.ok && pbg_rep.diagnostics.iter().any(|d| d.code == "E0703"),
            "branching on @ghost field MUST fail with E0703, got: {:?}",
            pbg_rep.diagnostics
        );

        let ghost_bad_write = parse(r#"
pub record Hist {
    settled Bool
    ghost ever_settled Bool
}
pub pure fn leak_write(s Hist) Hist {
    Hist { settled = s.ever_settled, ever_settled = true }
}
"#).unwrap();
        let pbw_rep = check_program(&ghost_bad_write);
        assert!(
            !pbw_rep.ok && pbw_rep.diagnostics.iter().any(|d| d.code == "E0703"),
            "writing @ghost field into non-ghost field MUST fail with E0703, got: {:?}",
            pbw_rep.diagnostics
        );
    }


    #[test]
    fn smt_prunes_unreferenced_pure_fns_and_avoids_spurious_fp_rlimit() {
        let prog = parse(
            r#"
pub pure fn float_helper(x Float) Float {
    x + 1.0
}
pub pure fn int_helper(n Int) Int {
    n + 1
}
"#,
        )
        .unwrap();
        let mut pure_fns = std::collections::BTreeMap::new();
        for item in &prog.items {
            if let taut_syntax::Item::Fn(f) = item {
                pure_fns.insert(f.name.clone(), f.clone());
            }
        }
        // Pure integer query should NOT emit `float_helper`, should NOT emit unused float var `unused_f`,
        // and should stay at `:rlimit 500000` (`uses_ieee_fp() == false`).
        let mut q_int = smt::SmtQuery::new(pure_fns.clone());
        q_int.declare_int("n");
        q_int.declare_f64("unused_f");
        q_int.premises.push("(>= n 0)".into());
        q_int.goal = "(>= (int_helper n) 1)".into();
        assert!(!q_int.uses_ieee_fp(), "integer query with unreferenced float helpers must not enable IEEE FP mode");
        let rendered_int = q_int.render_smtlib().unwrap();
        assert!(rendered_int.contains("(set-option :rlimit 500000)"), "got:\n{}", rendered_int);
        assert!(rendered_int.contains("(define-fun int_helper"), "got:\n{}", rendered_int);
        assert!(!rendered_int.contains("(define-fun float_helper"), "got:\n{}", rendered_int);
        assert!(!rendered_int.contains("(declare-const unused_f"), "got:\n{}", rendered_int);
        assert_eq!(q_int.solve(), smt::SmtOutcome::Proved);

        // Query actually calling `float_helper` MUST enable IEEE FP mode and emit `float_helper`.
        let mut q_fp = smt::SmtQuery::new(pure_fns);
        q_fp.declare_f64("x");
        q_fp.goal = "(= (float_helper x) (float_helper x))".into();
        assert!(q_fp.uses_ieee_fp(), "query referencing float pure fn must enable IEEE FP mode");
        let rendered_fp = q_fp.render_smtlib().unwrap();
        assert!(rendered_fp.contains("(set-option :rlimit 5000000)"), "got:\n{}", rendered_fp);
        assert!(rendered_fp.contains("(define-fun float_helper"), "got:\n{}", rendered_fp);
        assert!(!rendered_fp.contains("(define-fun int_helper"), "got:\n{}", rendered_fp);
    }


    #[test]
    fn matmul_operator_named_default_args_and_callable_ctor_sugar() {
        // 1. `@` operator with `requires`/`ensures` compile-time shape verification + chained `(x @ w1) @ w2`
        //    + `X @ W` uppercase ident disambiguation alongside versioned record literal `Order@v1 { ... }`
        let matmul_ok = parse(r#"
pub type Positive = Int where self >= 1
pub record Mat {
    rows Positive
    cols Positive
}
pub type Matrix[R Int, C Int] = Mat where self.rows == R && self.cols == C

impl Mat {
    pub pure fn matmul(self, rhs Mat) Mat
        requires self.cols == rhs.rows
        ensures result.rows == self.rows && result.cols == rhs.cols
    {
        Mat { rows = self.rows, cols = rhs.cols }
    }
}

pub pure fn proj(X Matrix[4, 8], W Matrix[8, 2]) Matrix[4, 2] {
    X @ W
}

pub pure fn chain(x Matrix[4, 8], w1 Matrix[8, 6], w2 Matrix[6, 2]) Matrix[4, 2] {
    let mid Matrix[4, 6] = x @ w1
    let direct Matrix[4, 2] = (x @ w1) @ w2
    let via_mid Matrix[4, 2] = mid @ w2
    discard direct
    via_mid
}

pub record Order { id Int }
pub pure fn make_order() Order@v1 {
    Order@v1 { id = 7 }
}
"#).unwrap();
        let rep = check_program(&matmul_ok);
        assert!(rep.ok, "valid @ matmul + versioned literal must verify: {:?}", rep.diagnostics);

        // 2. Mismatched `Matrix[4, 8] @ Matrix[6, 2]` MUST fail closed with E0440
        let matmul_bad = parse(r#"
pub type Positive = Int where self >= 1
pub record Mat {
    rows Positive
    cols Positive
}
pub type Matrix[R Int, C Int] = Mat where self.rows == R && self.cols == C

impl Mat {
    pub pure fn matmul(self, rhs Mat) Mat
        requires self.cols == rhs.rows
        ensures result.rows == self.rows && result.cols == rhs.cols
    {
        Mat { rows = self.rows, cols = rhs.cols }
    }
}

pub pure fn bad_proj(x Matrix[4, 8], w Matrix[6, 2]) Matrix[4, 2] {
    x @ w
}
"#).unwrap();
        let bad_rep = check_program(&matmul_bad);
        assert!(
            !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0440"),
            "mismatched Matrix[4, 8] @ Matrix[6, 2] MUST emit E0440, got: {:?}",
            bad_rep.diagnostics
        );

        // 3. `@` on type without `matmul` method MUST emit E0205
        let matmul_undef = parse("pub pure fn f(a Int, b Int) Int { a @ b }\n").unwrap();
        let undef_rep = check_program(&matmul_undef);
        assert!(
            !undef_rep.ok && undef_rep.diagnostics.iter().any(|d| d.code == "E0205"),
            "Int @ Int MUST emit E0205, got: {:?}",
            undef_rep.diagnostics
        );

        // 4. Named call args, default param values, record ctor `Type(...)`, and callable `obj(...)` + `self.field(...)`
        let pythonic_ok = parse(r#"
pub type Pos = Int where self >= 1

pub pure fn sub_pair(a Int, b Int = 5) Int
    ensures result == a - b
{
    a - b
}

pub record Affine {
    scale Pos
    bias  Int
}

impl Affine {
    pub pure fn new(scale Pos, bias Int = 0) Affine {
        Affine { scale = scale, bias = bias }
    }

    pub pure fn call(self, x Int, extra Int = 1) Int {
        self.scale * x + self.bias + extra
    }
}

pub record Pipeline {
    layer Affine
}

impl Pipeline {
    pub pure fn run(self, x Int) Int {
        self.layer(x, extra=2)
    }
}

pub type Seven = Int where self == 7
pub type Five  = Int where self == 5

pub pure fn driver() Int {
    let r1 Seven = sub_pair(b=3, a=10)
    let r2 Five  = sub_pair(10)
    let f = Affine(3, bias=4)
    let f2 = Affine(bias=1, scale=2)
    let p = Pipeline { layer = f }
    r1 + r2 + f(10) + f2(5, extra=0) + p.run(2)
}
"#).unwrap();
        let py_rep = check_program(&pythonic_ok);
        assert!(py_rep.ok, "named/default args + ctor + callable must verify: {:?}", py_rep.diagnostics);

        // 5. Named/default argument error cases MUST fail closed
        for (label, bad_src, expected_code) in [
            ("unknown named arg", "pub pure fn f(a Int, b Int = 1) Int { a + b }\npub pure fn g() Int { f(1, c=2) }\n", "E0202"),
            ("duplicate arg", "pub pure fn f(a Int, b Int = 1) Int { a + b }\npub pure fn g() Int { f(1, a=2) }\n", "E0202"),
            ("positional after named", "pub pure fn f(a Int, b Int = 1) Int { a + b }\npub pure fn g() Int { f(a=1, 2) }\n", "E0202"),
            ("missing required arg", "pub pure fn f(a Int, b Int = 1) Int { a + b }\npub pure fn g() Int { f(b=2) }\n", "E0202"),
            ("inout param with default", "pub pure fn f(inout a Int = 1) Int { a }\n", "E0202"),
            ("default violates refinement", "pub type Pos = Int where self >= 1\npub pure fn f(x Pos = 0) Int { x }\n", "E0410"),
        ] {
            let p = parse(bad_src).unwrap();
            let r = check_program(&p);
            assert!(
                !r.ok && r.diagnostics.iter().any(|d| d.code == expected_code),
                "case `{}` must fail with {}, got: {:?}",
                label,
                expected_code,
                r.diagnostics
            );
        }
    }


    #[test]
    fn static_function_and_method_overloading_and_polymorphic_print() {
        // 1. Free function overloads by parameter type + arity, method overloads in `impl`,
        //    named + default args with overloads, L0/SMT contracts on resolved overloads,
        //    and built-in polymorphic `print(...)` on Int/Float/Bool/Text.
        let ok_prog = parse(r#"
pub pure fn abs(n Int) Int
    ensures result >= 0
{
    if n < 0 { -n } else { n }
}

pub pure fn abs(x Float) Float {
    if x < 0.0 { -x } else { x }
}

pub pure fn min(a Int, b Int) Int
    ensures result <= a && result <= b
{
    if a <= b { a } else { b }
}

pub pure fn min(a Float, b Float) Float {
    if a <= b { a } else { b }
}

pub pure fn max(a Int, b Int) Int
    ensures result >= a && result >= b
{
    if a >= b { a } else { b }
}

pub pure fn max(a Float, b Float) Float {
    if a >= b { a } else { b }
}

pub pure fn clamp(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub pure fn clamp(x Float, lo Float, hi Float) Float
    requires lo <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub pure fn sum(xs List[Int]) Int {
    var acc = 0
    var i = 0
    while i < len(xs) {
        acc += xs[i]
        i += 1
    }
    acc
}

pub pure fn sum(xs List[Float]) Float {
    var acc = 0.0
    var i = 0
    while i < len(xs) {
        acc += xs[i]
        i += 1
    }
    acc
}

pub record TensorBox {
    rows Int
    cols Int
    vals List[Float]
}

pub pure fn tensor(data List[Float]) TensorBox {
    TensorBox { rows = 1, cols = len(data), vals = data }
}

pub pure fn tensor(rows Int, cols Int, data List[Float]) TensorBox {
    TensorBox { rows = rows, cols = cols, vals = data }
}

pub record Scaler {
    factor Int
}

impl Scaler {
    pub pure fn scale(self, x Int, offset Int = 0) Int {
        self.factor * x + offset
    }

    pub pure fn scale(self, x Float, offset Float = 0.0) Float {
        int_to_float(self.factor) * x + offset
    }

    pub pure fn make(x Int) Scaler {
        Scaler { factor = x }
    }

    pub pure fn make(a Int, b Int) Scaler {
        Scaler { factor = a + b }
    }
}

pub type NonNeg = Int where self >= 0
pub type Clamped010 = Int where 0 <= self && self <= 10

pub fn driver() Int {
    let a NonNeg = abs(-7)
    let af Float = abs(-2.5)
    let m1 = min(10, 4)
    let m2 = max(10, 4)
    let mf = min(1.5, 2.5) + max(1.5, 2.5)
    let c Clamped010 = clamp(99, 0, 10)
    let cf = clamp(3.5, 0.0, 2.0)
    let si = sum([1, 2, 3, 4])
    let sf = sum([1.0, 2.5, 3.5])
    let t1 = tensor([1.0, 2.0, 3.0])
    let t2 = tensor(2, 2, [1.0, 2.0, 3.0, 4.0])
    let s1 = Scaler.make(3)
    let s2 = Scaler.make(1, 2)
    let v1 = s1.scale(5, offset=2)
    let v2 = s2.scale(2.5)
    print(a)
    print(af + mf + cf + sf + v2)
    print(true)
    print("hello taut")
    a + m1 + m2 + c + si + t1.cols + t2.rows + v1
}
"#).unwrap();
        let rep = check_program(&ok_prog);
        assert!(rep.ok, "overloading + polymorphic print must verify: {:?}", rep.diagnostics);

        // 2. Contract violation on resolved overload (`clamp(5, 10, 2)` violates `lo <= hi`) MUST emit E0440
        let bad_contract = parse(r#"
pub pure fn clamp(x Int, lo Int, hi Int) Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}
pub pure fn clamp(x Float, lo Float, hi Float) Float
    requires lo <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}
pub pure fn bad() Int {
    clamp(5, 10, 2)
}
"#).unwrap();
        let bc_rep = check_program(&bad_contract);
        assert!(
            !bc_rep.ok && bc_rep.diagnostics.iter().any(|d| d.code == "E0440"),
            "contract violation on resolved overload MUST emit E0440, got: {:?}",
            bc_rep.diagnostics
        );

        // 3. Negative controls: duplicate signature, no matching overload, ambiguous overload, bad print type/arity
        for (label, bad_src, expected_code) in [
            (
                "exact duplicate free fn signature",
                "pub pure fn dup(x Int) Int { x }\npub pure fn dup(y Int) Int { y + 1 }\n",
                "E0202",
            ),
            (
                "exact duplicate refinement-erased signature",
                "pub type Pos = Int where self >= 1\npub pure fn dup(x Int) Int { x }\npub pure fn dup(x Pos) Int { x }\n",
                "E0202",
            ),
            (
                "exact duplicate impl method signature",
                "pub record Boxed { v Int }\nimpl Boxed { pub pure fn f(self, x Int) Int { x }\npub pure fn f(self, y Int) Int { y } }\n",
                "E0202",
            ),
            (
                "no matching overload",
                "pub pure fn pick(x Int) Int { x }\npub pure fn pick(x Float) Float { x }\npub pure fn bad() Int { pick(true); 0 }\n",
                "E0202",
            ),
            (
                "ambiguous overload with default args",
                "pub pure fn amb(a Int, b Int = 1) Int { a + b }\npub pure fn amb(a Int, c Float = 1.0) Int { a }\npub pure fn bad() Int { amb(5) }\n",
                "E0202",
            ),
            (
                "ambiguous generic vs specialized overload",
                "pub pure fn pick[T](a T, b Int) Int { b }\npub pure fn pick[T](a Int, b T) Int { a }\npub pure fn bad() Int { pick(1, 2) }\n",
                "E0202",
            ),
            (
                "builtin print rejects unsupported record type",
                "pub record Foo { x Int }\npub fn bad() { print(Foo { x = 1 }) }\n",
                "E0205",
            ),
            (
                "builtin print rejects zero args",
                "pub fn bad() { print() }\n",
                "E0202",
            ),
        ] {
            let p = parse(bad_src).unwrap();
            let r = check_program(&p);
            assert!(
                !r.ok && r.diagnostics.iter().any(|d| d.code == expected_code),
                "case `{}` must fail with {}, got: {:?}",
                label,
                expected_code,
                r.diagnostics
            );
        }
    }


    #[test]
    fn strict_qualified_imports_variadic_functions_and_minimal_builtins() {
        // 1. Core global builtins stay intentionally minimal (<= 12) and math helpers stay out of builtins.
        let core = core_builtin_names();
        assert!(
            core.len() <= 12,
            "expected <= 12 core builtins, got {} ({:?})",
            core.len(),
            core
        );
        for non_builtin in [
            "min", "max", "round", "floor", "ceil", "abs", "clamp", "sqrt", "sum", "print_int",
        ] {
            assert!(
                builtin_tier(non_builtin).is_none(),
                "`{}` must live in std.math / library modules, not global builtins",
                non_builtin
            );
        }

        // 2. Variadic functions, methods, overload priority, multi-arg print, and per-element Z3 refinement proofs!
        let variadic_ok = r#"
pub type Positive = Int where self > 0

pub pure fn total(...xs Int) Int {
    var acc = 0
    for x in xs {
        acc = acc + x
    }
    acc
}

pub pure fn min_i(a Int, b Int) Int
    ensures result <= a && result <= b
{
    if a <= b { a } else { b }
}

pub pure fn min_i(first Int, ...rest Int) Int {
    var best = first
    for x in rest {
        if x < best { best = x }
    }
    best
}

pub pure fn pos_sum(...xs Positive) Int {
    var acc = 0
    for x in xs {
        acc = acc + x
    }
    acc
}

pub record Adder { base Int }
impl Adder {
    pub pure fn add_all(self, ...xs Int) Int {
        var acc = self.base
        for x in xs {
            acc = acc + x
        }
        acc
    }
}

pub fn demo() Int / io {
    let a = total()
    let b = total(1, 2, 3, 4)
    let m2 = min_i(10, 4)
    let m4 = min_i(10, 4, 9, 2)
    let ps = pos_sum(1, 2, 3)
    let adder = Adder { base = 100 }
    let m = adder.add_all(5, 6)
    print("results =", a, b, m2, m4, ps, m, true, 3.5)
    a + b + m2 + m4 + ps + m
}
"#;
        let rep = check_program(&parse(variadic_ok).unwrap());
        assert!(
            rep.ok,
            "variadic functions + multi-arg print must verify cleanly, got: {:?}",
            rep.diagnostics
        );

        // 3. Negative controls for variadics:
        //    (a) Refinement check MUST fire on EVERY variadic element (2nd arg `0` violates `Positive`!)
        let bad_ref = r#"
pub type Positive = Int where self > 0
pub pure fn pos_sum(...xs Positive) Int { len(xs) }
pub pure fn bad() Int { pos_sum(1, 0, 3) }
"#;
        let r_ref = check_program(&parse(bad_ref).unwrap());
        assert!(
            !r_ref.ok && r_ref.diagnostics.iter().any(|d| d.code == "E0410"),
            "variadic element violating Positive refinement must fail with E0410, got: {:?}",
            r_ref.diagnostics
        );

        //    (b) Variadic with leading required parameter rejects 0 args
        let bad_arity = r#"
pub pure fn min_i(first Int, ...rest Int) Int { first }
pub pure fn bad() Int { min_i() }
"#;
        let r_arity = check_program(&parse(bad_arity).unwrap());
        assert!(
            !r_arity.ok && r_arity.diagnostics.iter().any(|d| d.code == "E0202"),
            "min_i() with required first arg must fail with E0202, got: {:?}",
            r_arity.diagnostics
        );

        //    (c) Variadic rejects mismatched element type
        let bad_elem = r#"
pub pure fn total(...xs Int) Int { len(xs) }
pub pure fn bad() Int { total(1, "nope", 3) }
"#;
        let r_elem = check_program(&parse(bad_elem).unwrap());
        assert!(
            !r_elem.ok && r_elem.diagnostics.iter().any(|d| d.code == "E0205"),
            "variadic mismatched element type must fail with E0205, got: {:?}",
            r_elem.diagnostics
        );

        //    (d) Global `min` / `max` / `round` / `print_int` are NOT global builtins
        for call_src in [
            "pub pure fn bad() Int { min(1, 2) }",
            "pub pure fn bad() Int { max(1, 2) }",
            "pub pure fn bad() Float { round(3.7) }",
            "pub fn bad() { print_int(1) }",
        ] {
            let r = check_program(&parse(call_src).unwrap());
            assert!(
                !r.ok && r.diagnostics.iter().any(|d| d.code == "E0201"),
                "`{}` must fail with E0201 (not a global builtin), got: {:?}",
                call_src,
                r.diagnostics
            );
        }

        // 4. Strict default-qualified dotted imports (`import mod` -> `mod.sym` only; `E0108` on unqualified; `E0109` on legacy string path!)
        let tmp = std::env::temp_dir().join(format!("taut_strict_import_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        std::fs::write(
            tmp.join("helpers.taut"),
            r#"pub type Positive = Int where self > 0
pub pure fn double_pos(x Positive) Positive { x + x }
pub const BASE Positive = 10
pub record Pair { a Positive, b Int }
"#,
        )
        .unwrap();

        // (a) Qualified access passes!
        let ok_qual = tmp.join("ok_qual.taut");
        std::fs::write(
            &ok_qual,
            r#"import helpers
pub pure fn run() helpers.Positive {
    let x helpers.Positive = helpers.BASE
    let p = helpers.Pair { a = x, b = 1 }
    let q = helpers.Pair { ..p, b = 2 }
    helpers.double_pos(q.a)
}
"#,
        )
        .unwrap();
        let prog_qual = taut_pkg::load_package(&ok_qual, taut_pkg::LoadMode::Production).unwrap();
        let r_qual = check_program(&prog_qual);
        assert!(r_qual.ok, "qualified import must pass: {:?}", r_qual.diagnostics);

        // (b) Alias, selective `{...}`, and glob `.*` all pass!
        let ok_forms = tmp.join("ok_forms.taut");
        std::fs::write(
            &ok_forms,
            r#"import helpers as h
pub pure fn a() h.Positive { h.double_pos(h.BASE) }
"#,
        )
        .unwrap();
        let r_alias = check_program(&taut_pkg::load_package(&ok_forms, taut_pkg::LoadMode::Production).unwrap());
        assert!(r_alias.ok, "aliased import must pass: {:?}", r_alias.diagnostics);

        let ok_sel = tmp.join("ok_sel.taut");
        std::fs::write(
            &ok_sel,
            r#"import helpers.{Positive, double_pos}
pub pure fn a(x Positive) Positive { double_pos(x) }
"#,
        )
        .unwrap();
        let r_sel = check_program(&taut_pkg::load_package(&ok_sel, taut_pkg::LoadMode::Production).unwrap());
        assert!(r_sel.ok, "selective import must pass: {:?}", r_sel.diagnostics);

        let ok_glob = tmp.join("ok_glob.taut");
        std::fs::write(
            &ok_glob,
            r#"import helpers.*
pub pure fn a() Positive { double_pos(BASE) }
"#,
        )
        .unwrap();
        let r_glob = check_program(&taut_pkg::load_package(&ok_glob, taut_pkg::LoadMode::Production).unwrap());
        assert!(r_glob.ok, "glob import must pass: {:?}", r_glob.diagnostics);

        // (c) Unqualified access with `import helpers` MUST FAIL with E0108 (both fn AND type AND const)!
        for (label, body) in [
            ("unqualified fn", "import helpers\npub pure fn bad() Int { double_pos(1) }\n"),
            ("unqualified type", "import helpers\npub pure fn bad(x Positive) Int { x }\n"),
            ("unqualified const", "import helpers\npub pure fn bad() Int { BASE }\n"),
            ("unqualified record update", "import helpers\npub pure fn bad(p helpers.Pair) Int { let q = Pair { ..p, b = 2 }\nq.b }\n"),
            ("non-selected item", "import helpers.{Positive}\npub pure fn bad(x Positive) Int { double_pos(x) }\n"),
        ] {
            let f = tmp.join(format!("bad_{}.taut", label.replace(' ', "_")));
            std::fs::write(&f, body).unwrap();
            let prog = taut_pkg::load_package(&f, taut_pkg::LoadMode::Production).unwrap();
            let rep = check_program(&prog);
            assert!(
                !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0108"),
                "strict import case `{}` must fail with E0108, got: {:?}",
                label,
                rep.diagnostics
            );
        }

        // (d) Legacy string-path import `import "helpers.taut"` MUST FAIL with E0109!
        let bad_legacy = tmp.join("bad_legacy.taut");
        std::fs::write(&bad_legacy, "import \"helpers.taut\"\npub pure fn bad() Int { 1 }\n").unwrap();
        let err_legacy = taut_pkg::load_package(&bad_legacy, taut_pkg::LoadMode::Production).unwrap_err();
        assert!(
            err_legacy.contains("E0109"),
            "legacy string-path import must fail with E0109, got: {}",
            err_legacy
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }


    #[test]
    fn implicit_discard_must_use_and_linear_controls() {
        // 1. Positive controls:
        //    - Non-@must_use return values can be ignored cleanly in statements, Unit function tails
        //      (both omitted return type and explicit `Unit`), while/for/defer/if/match blocks.
        //    - `@must_use` types/functions/methods/externs & `Result[T, E]` can be handled or
        //      explicitly discarded via `discard <expr>` (or backwards-compat `let _ = <expr>`).
        //    - Contextual `discard` does NOT reserve `discard` as an identifier or function name.
        let ok_src = r#"
@must_use("check OS error code")
pub type Errno = Int

@must_use("status must be inspected")
pub record Status { code Int }

@must_use
pub enum IoFlag { Good, Bad }

pub type MyRes = Result[Int, Text]

@must_use("write count matters")
pub fn write_bytes(n Int) Int { n }

extern "C" {
    @must_use("check syscall rc")
    fn mock_sys_call(x Int) Int
}

pub interface Flusher {
    @must_use("flush errors must be checked")
    fn flush(self) Int
}

pub record Buf { sz Int }

impl Buf {
    @must_use
    pub fn reserve(self, n Int) Int { self.sz + n }
    pub fn len_val(self) Int { self.sz }
}

impl Flusher for Buf {
    fn flush(self) Int { self.sz }
}

pub fn make_text(tag Text) Text { "hello-" ++ tag }
pub fn make_int(x Int) Int { x + 1 }
pub fn fallible(ok Bool) Result[Int, Text] { if ok { Ok(42) } else { Err("boom") } }
pub fn get_errno() Errno { 0 }
pub fn get_status() Status { Status { code = 0 } }
pub fn get_flag() IoFlag { Good }
pub fn get_alias_res() MyRes { Ok(7) }

pub fn helper_implicit_unit_tail(x Int) {
    make_int(x)
    make_text("mid")
    make_text("tail")
}

pub fn helper_explicit_unit_tail(x Int) Unit {
    make_int(x)
    make_int(x + 2)
}

pub fn helper_discard_tail(b Buf, d dyn Flusher) Unit {
    discard fallible(true)
    discard get_errno()
    discard get_status()
    discard get_flag()
    discard get_alias_res()
    discard write_bytes(16)
    discard b.reserve(8)
    discard b.flush()
    discard d.flush()
    discard fallible(false)
    unsafe {
        discard mock_sys_call(1)
    }
    defer discard fallible(true)
    b.len_val()
    discard fallible(true)
}

pub fn discard(x Int) Int { x * 2 }

pub fn contextual_ident_ok(discard Int) Int {
    let a = discard + 1
    let b = discard - 1
    a + b
}

pub fn main() Int {
    helper_implicit_unit_tail(3)
    helper_explicit_unit_tail(4)
    let b = Buf { sz = 10 }
    helper_discard_tail(b, b)
    let v = discard(5) + contextual_ident_ok(3)
    let mut_i = {
        var acc = 0
        for i in 0..3 {
            make_int(i)
            acc += i
        }
        acc
    }
    v + mut_i
}
"#;
        let ok_prog = parse(ok_src).expect("parse implicit discard & @must_use positive controls");
        let ok_rep = check_program(&ok_prog);
        assert!(
            ok_rep.ok,
            "implicit discard & @must_use positive controls must pass, got: {:?}",
            ok_rep.diagnostics
        );

        // 2. Negative controls: ignoring any `@must_use` value or call MUST fail with E0822!
        let bad_cases: [(&str, &str, Option<&str>); 11] = [
            (
                "bare_result_stmt",
                r#"
fn f() Result[Int, Text] { Ok(1) }
pub fn main() Int { f(); 0 }
"#,
                Some("Result"),
            ),
            (
                "bare_result_unit_tail",
                r#"
fn f() Result[Int, Text] { Ok(1) }
fn g() { f() }
pub fn main() Int { g(); 0 }
"#,
                Some("Result"),
            ),
            (
                "bare_result_inside_if_block",
                r#"
fn f() Result[Int, Text] { Ok(1) }
pub fn main() Int {
    if true {
        let r = f()
        r
    }
    0
}
"#,
                Some("Result"),
            ),
            (
                "bare_result_alias",
                r#"
type MyRes = Result[Int, Text]
fn f() MyRes { Ok(1) }
pub fn main() Int { f(); 0 }
"#,
                Some("Result"),
            ),
            (
                "must_use_type_alias_errno",
                r#"
@must_use("must check errno")
type Errno = Int
fn sysc() Errno { 0 }
pub fn main() Int { sysc(); 0 }
"#,
                Some("must check errno"),
            ),
            (
                "must_use_record",
                r#"
@must_use("inspect status")
record Status { code Int }
fn check_it() Status { Status { code = 0 } }
pub fn main() Int { check_it(); 0 }
"#,
                Some("inspect status"),
            ),
            (
                "must_use_enum",
                r#"
@must_use
enum IoFlag { Good, Bad }
fn probe() IoFlag { Good }
pub fn main() Int { probe(); 0 }
"#,
                None,
            ),
            (
                "must_use_fn",
                r#"
@must_use("write count matters")
fn write_all(n Int) Int { n }
pub fn main() Int { write_all(12); 0 }
"#,
                Some("write count matters"),
            ),
            (
                "must_use_impl_method",
                r#"
record Buf { sz Int }
impl Buf {
    @must_use("reserve return")
    pub fn reserve(self, n Int) Int { self.sz + n }
}
pub fn main() Int {
    let b = Buf { sz = 1 }
    b.reserve(4)
    0
}
"#,
                Some("reserve return"),
            ),
            (
                "must_use_interface_inherited_and_dyn",
                r#"
interface Flusher {
    @must_use("check flush rc")
    fn flush(self) Int
}
record Buf { sz Int }
impl Flusher for Buf {
    fn flush(self) Int { self.sz }
}
pub fn main() Int {
    let b = Buf { sz = 1 }
    b.flush()
    0
}
"#,
                Some("check flush rc"),
            ),
            (
                "must_use_extern_fn",
                r#"
extern "C" {
    @must_use("check C rc")
    fn c_write_raw(x Int) Int
}
pub fn main() Int {
    unsafe { c_write_raw(1) }
    0
}
"#,
                Some("check C rc"),
            ),
        ];

        for (label, src, expected_note) in bad_cases {
            let prog = parse(src).unwrap_or_else(|e| panic!("parse {}: {}", label, e));
            let rep = check_program(&prog);
            let e0822 = rep.diagnostics.iter().find(|d| d.code == "E0822");
            assert!(
                !rep.ok && e0822.is_some(),
                "case `{}` MUST fail with E0822, got: {:?}",
                label,
                rep.diagnostics
            );
            if let Some(note_sub) = expected_note {
                let d = e0822.unwrap();
                let has_note = d.message.contains(note_sub)
                    || d.notes.iter().any(|n| n.contains(note_sub));
                assert!(
                    has_note,
                    "case `{}` E0822 should mention `{}`, got diag={:?}",
                    label, note_sub, d
                );
            }
        }

        // 3. `@linear` MUST remain stricter than `@must_use`: even `discard tok` MUST fail with E0821!
        let bad_linear_discard = r#"
@linear
pub record Token { id Int }

pub fn bad() Int {
    let tok = Token { id = 7 }
    discard tok
    0
}
"#;
        let lin_prog = parse(bad_linear_discard).expect("parse @linear discard negative control");
        let lin_rep = check_program(&lin_prog);
        assert!(
            !lin_rep.ok && lin_rep.diagnostics.iter().any(|d| d.code == "E0821"),
            "`discard` on `@linear` token MUST still fail with E0821, got: {:?}",
            lin_rep.diagnostics
        );
    }
