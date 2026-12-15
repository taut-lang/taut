use super::*;

#[test]
fn tv_round7_blocks_all_seven_codex_part_b_items() {
    let zero_prog = taut_syntax::parse("pub fn ret_zero() Int { 0 }\n").unwrap();
    let one_prog = taut_syntax::parse("pub fn ret_one() Int { 1 }\n").unwrap();
    let f7_prog = taut_syntax::parse("pub fn ret_7() Int { 7 }\n").unwrap();
    let f42_prog = taut_syntax::parse("pub fn ret_42() Int { 42 }\n").unwrap();

    // -------------------------------------------------------------------------
    // 1. Item #6: Conditional write to zero-initialized `taut_rc_alloc` slot
    //    (WITHOUT any explicit pre-call zero setter) MUST merge as `Ite(c, 1, 0)`,
    //    NEVER copying branch-local `enum_slots` unconditionally to return `1`!
    // -------------------------------------------------------------------------
    let cond_one_prog = taut_syntax::parse("pub fn cond_mut(c Int) Int { 1 }\n").unwrap();
    let cond_zero_prog = taut_syntax::parse("pub fn cond_mut(c Int) Int { 0 }\n").unwrap();
    let cond_real_prog =
        taut_syntax::parse("pub fn cond_mut(c Int) Int { if c != 0 { 1 } else { 0 } }\n").unwrap();
    let cond_mut_no_init_ir = r#"
define internal i64 @taut_fn_maybe_mut(i64 %arg_0, i64 %arg_1) {
entry:
  %nz = icmp ne i64 %arg_1, 0
  br i1 %nz, label %do_mut, label %done
do_mut:
  call void @__tn_slot_set_prim(i64 %arg_0, i64 0, i64 1)
  br label %done
done:
  ret i64 0
}
define i64 @taut_fn_cond_mut(i64 %arg_0) {
entry:
  %h = call i64 @taut_rc_alloc(i64 0, i64 1)
  %ign = call i64 @taut_fn_maybe_mut(i64 %h, i64 %arg_0)
  %v = call i64 @__tn_slot_get(i64 %h, i64 0)
  ret i64 %v
}
"#;
    let rep_cm_one =
        validate_program_lowering_with_opts(&cond_one_prog, cond_mut_no_init_ir, true).unwrap();
    assert!(
        !rep_cm_one.ok && rep_cm_one.failed == 1,
        "R7 Part B #6a: conditional write on zero-init `taut_rc_alloc` MUST NOT certify constant 1: {:?}",
        rep_cm_one
    );
    let rep_cm_zero =
        validate_program_lowering_with_opts(&cond_zero_prog, cond_mut_no_init_ir, true).unwrap();
    assert!(
        !rep_cm_zero.ok && rep_cm_zero.failed == 1,
        "R7 Part B #6b: conditional write on zero-init `taut_rc_alloc` MUST NOT certify constant 0: {:?}",
        rep_cm_zero
    );
    let rep_cm_real =
        validate_program_lowering_with_opts(&cond_real_prog, cond_mut_no_init_ir, true).unwrap();
    assert!(
        rep_cm_real.ok && rep_cm_real.proved == 1,
        "R7 Part B #6c: conditional write on zero-init `taut_rc_alloc` MUST prove `if c != 0 {{ 1 }} else {{ 0 }}`: {:?}",
        rep_cm_real
    );

    // -------------------------------------------------------------------------
    // 2. Item #8: Mixed scalar/aggregate store aliasing on the same alloca MUST
    //    invalidate overlapping aggregate/scalar state and fail closed!
    // -------------------------------------------------------------------------
    let mixed_scalar_clobbers_agg_ir = r#"
define i64 @taut_fn_ret_42() {
entry:
  %slot = alloca { i64, i1 }, align 8
  %a = insertvalue { i64, i1 } zeroinitializer, i64 42, 0
  store { i64, i1 } %a, ptr %slot
  store i64 7, ptr %slot, align 8
  %b = load { i64, i1 }, ptr %slot
  %v = extractvalue { i64, i1 } %b, 0
  ret i64 %v
}
"#;
    let rep_mixed_1 =
        validate_program_lowering_with_opts(&f42_prog, mixed_scalar_clobbers_agg_ir, true).unwrap();
    assert!(
        !rep_mixed_1.ok
            && rep_mixed_1.failed == 1
            && matches!(
                &rep_mixed_1.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("scalar-clobbered")
            ),
        "R7 Part B #8a: scalar store clobbering `{{ i64, i1 }}` alloca MUST fail closed (never retain 42): {:?}",
        rep_mixed_1
    );
    let mixed_gep_clobbers_agg_ir = r#"
define i64 @taut_fn_ret_42() {
entry:
  %slot = alloca { i64, i1 }, align 8
  %a = insertvalue { i64, i1 } zeroinitializer, i64 42, 0
  store { i64, i1 } %a, ptr %slot
  %p1 = getelementptr i64, ptr %slot, i64 1
  store i64 1, ptr %p1, align 8
  %b = load { i64, i1 }, ptr %slot
  %v = extractvalue { i64, i1 } %b, 0
  ret i64 %v
}
"#;
    let rep_mixed_gep =
        validate_program_lowering_with_opts(&f42_prog, mixed_gep_clobbers_agg_ir, true).unwrap();
    assert!(
        !rep_mixed_gep.ok && rep_mixed_gep.failed == 1,
        "R7 Part B #8b: GEP scalar store into aggregate alloca MUST invalidate aggregate slot: {:?}",
        rep_mixed_gep
    );
    let mixed_agg_clobbers_scalar_ir = r#"
define i64 @taut_fn_ret_7() {
entry:
  %slot = alloca { i64, i1 }, align 8
  store i64 7, ptr %slot, align 8
  %a = insertvalue { i64, i1 } zeroinitializer, i64 42, 0
  store { i64, i1 } %a, ptr %slot
  %v = load i64, ptr %slot, align 8
  ret i64 %v
}
"#;
    let rep_mixed_2 =
        validate_program_lowering_with_opts(&f7_prog, mixed_agg_clobbers_scalar_ir, true).unwrap();
    assert!(
        !rep_mixed_2.ok
            && rep_mixed_2.failed == 1
            && matches!(
                &rep_mixed_2.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("aggregate-clobbered")
            ),
        "R7 Part B #8c: aggregate store clobbering scalar alloca MUST fail closed (never retain 7): {:?}",
        rep_mixed_2
    );

    // -------------------------------------------------------------------------
    // 3. Item #9: Cutpoint MUST NOT skip arbitrary lines containing `@taut_preempt_flag`
    //    (e.g. `%"@taut_preempt_flag" = ptrtoint ptr poison to i64`), while still
    //    accepting canonical `load atomic i32, ptr @taut_preempt_flag monotonic`!
    // -------------------------------------------------------------------------
    let loop_src = r#"
pub fn loop_cnt(n Int) Int {
    var i = 0
    while i < n {
        i = i + 1
    }
    i
}
"#;
    let loop_prog = taut_syntax::parse(loop_src).unwrap();
    let loop_spoof_preempt_ir = r#"
define i64 @taut_fn_loop_cnt(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64
  %v_i_1 = alloca i64
  store i64 %arg_0, ptr %v_n_0
  store i64 0, ptr %v_i_1
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_1
  %nv = load i64, ptr %v_n_0
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %iv_b = load i64, ptr %v_i_1
  %inext = add i64 %iv_b, 1
  store i64 %inext, ptr %v_i_1
  %"@taut_preempt_flag" = ptrtoint ptr poison to i64
  store i64 %"@taut_preempt_flag", ptr %v_i_1
  br label %hdr
exit:
  %res = load i64, ptr %v_i_1
  ret i64 %res
}
"#;
    let rep_preempt_spoof =
        validate_program_lowering_with_opts(&loop_prog, loop_spoof_preempt_ir, false).unwrap();
    assert!(
        !rep_preempt_spoof.ok
            && rep_preempt_spoof.failed == 1
            && matches!(
                &rep_preempt_spoof.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("ptrtoint ptr poison")
            ),
        "R7 Part B #9a: quoted `%\"@taut_preempt_flag\" = ptrtoint ptr poison` MUST NOT be skipped: {:?}",
        rep_preempt_spoof
    );
    let loop_real_preempt_ir = r#"
define i64 @taut_fn_loop_cnt(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64
  %v_i_1 = alloca i64
  store i64 %arg_0, ptr %v_n_0
  store i64 0, ptr %v_i_1
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_1
  %nv = load i64, ptr %v_n_0
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %pf = load atomic i32, ptr @taut_preempt_flag monotonic, align 4
  %nz = icmp ne i32 %pf, 0
  br i1 %nz, label %preempt_slow, label %preempt_cont
preempt_slow:
  call void @taut_sched_preempt_point()
  br label %preempt_cont
preempt_cont:
  %iv_b = load i64, ptr %v_i_1
  %inext = add i64 %iv_b, 1
  store i64 %inext, ptr %v_i_1
  br label %hdr
exit:
  %res = load i64, ptr %v_i_1
  ret i64 %res
}
"#;
    let rep_preempt_real =
        validate_program_lowering_with_opts(&loop_prog, loop_real_preempt_ir, false).unwrap();
    assert!(
        rep_preempt_real.ok && rep_preempt_real.proved == 1,
        "R7 Part B #9b: canonical `load atomic i32, ptr @taut_preempt_flag` poll MUST still prove: {:?}",
        rep_preempt_real
    );

    // -------------------------------------------------------------------------
    // 4. Item #10: Quoted assignment destination embedding ` = call ... @llvm.sadd...`
    //    MUST split outside quotes so indirect `call i64 %fp()` is NEVER spoofed!
    // -------------------------------------------------------------------------
    let quoted_lhs_spoof_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %fp = inttoptr i64 0 to ptr
  %"x = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 0, i64 0)" = call i64 %fp()
  ret i64 0
}
"#;
    let rep_qlhs =
        validate_program_lowering_with_opts(&zero_prog, quoted_lhs_spoof_ir, true).unwrap();
    assert!(
        !rep_qlhs.ok && rep_qlhs.failed == 1,
        "R7 Part B #10: quoted LHS embedding `= call ... @llvm.sadd.with.overflow.i64` MUST fail closed: {:?}",
        rep_qlhs
    );

    // -------------------------------------------------------------------------
    // 5. Item #11A: Wide overflow intrinsic `@llvm.sadd.with.overflow.i128` (and
    //    `@llvm.smax.i128`) MUST fail closed with `TV_HARD_FAIL:` — NEVER clamped
    //    to 64-bit OR downgraded to `SkippedUnsupported` in Post-Opt!
    // -------------------------------------------------------------------------
    let sum_loop_src = r#"
pub fn sum_to(n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        acc = wrapping_add(acc, i)
        i = i + 1
    }
    acc
}
"#;
    let sum_loop_prog = taut_syntax::parse(sum_loop_src).unwrap();
    let pre_sum_ir = crate::llvm_aot::emit_llvm_ir_with_options(&sum_loop_prog, true).unwrap();
    let post_i128_ov_ir = r#"
define i64 @taut_fn_sum_to(i64 %arg_0) {
entry:
  %r = call { i128, i1 } @llvm.sadd.with.overflow.i128(i128 9223372036854775807, i128 1)
  %o = extractvalue { i128, i1 } %r, 1
  %pos = icmp sgt i64 %arg_0, 0
  %nm1 = sub i64 %arg_0, 1
  %prod = mul i64 %arg_0, %nm1
  %half = sdiv i64 %prod, 2
  %cf = select i1 %pos, i64 %half, i64 0
  %res = select i1 %o, i64 %cf, i64 99
  ret i64 %res
}
"#;
    let rep_i128_post = validate_post_opt_ir_with_opts(
        &sum_loop_prog,
        &pre_sum_ir,
        post_i128_ov_ir,
        "O2",
        "synthetic-i128-opt",
        true,
    )
    .unwrap();
    assert!(
        !rep_i128_post.ok
            && rep_i128_post.failed == 1
            && matches!(
                &rep_i128_post.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("exceeds BV64")
            ),
        "R7 Part B #11A: `@llvm.sadd.with.overflow.i128` MUST fail closed (`exceeds BV64`), never skip or clamp: {:?}",
        rep_i128_post
    );
    let i128_smax_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %m = call i128 @llvm.smax.i128(i128 0, i128 0)
  %t = trunc i128 %m to i64
  ret i64 %t
}
"#;
    let rep_i128_smax =
        validate_program_lowering_with_opts(&zero_prog, i128_smax_ir, true).unwrap();
    assert!(
        !rep_i128_smax.ok && rep_i128_smax.failed == 1,
        "R7 Part B #11A2: `@llvm.smax.i128` MUST fail closed: {:?}",
        rep_i128_smax
    );

    // -------------------------------------------------------------------------
    // 6. Item #11B: Contradictory `requires` in closed-form loop induction MUST
    //    NOT discharge vacuously against a bogus replacement `ret i64 99`!
    // -------------------------------------------------------------------------
    let vacuous_loop_src = r#"
fn sum_vac(n Int) Int requires n > 10 && n < 5 {
    var acc = 0
    var i = 0
    while i < n {
        acc = wrapping_add(acc, i)
        i = i + 1
    }
    acc
}
pub fn main(x Int) Int {
    sum_vac(x)
}
"#;
    let vacuous_prog = taut_syntax::parse(vacuous_loop_src).unwrap();
    let pre_vac_ir = crate::llvm_aot::emit_llvm_ir_with_options(&vacuous_prog, false).unwrap();
    let post_vac_bogus_ir = r#"
define internal i64 @taut_fn_sum_vac(i64 %arg_0) {
entry:
  ret i64 99
}
define i64 @taut_fn_main(i64 %arg_0) {
entry:
  %r = call i64 @taut_fn_sum_vac(i64 %arg_0)
  ret i64 %r
}
"#;
    let rep_vac = validate_post_opt_ir_with_opts(
        &vacuous_prog,
        &pre_vac_ir,
        post_vac_bogus_ir,
        "O2",
        "synthetic-vacuous-opt",
        false,
    )
    .unwrap();
    let sum_vac_res = rep_vac
        .functions
        .iter()
        .find(|f| f.fn_name == "sum_vac")
        .expect("sum_vac TV result");
    assert!(
        !rep_vac.ok
            && matches!(
                &sum_vac_res.status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("unsatisfiable")
            ),
        "R7 Part B #11B: contradictory `requires` in closed-form loop induction MUST fail closed, NEVER prove vacuously: {:?}",
        sum_vac_res
    );

    // -------------------------------------------------------------------------
    // 7. Item #11C: Narrow `UInt8` `wrapping_add` MUST truncate to 8-bit unsigned
    //    in BOTH bounded MIR TV and loop cutpoint (255 + 1 == 0, NOT 256)!
    // -------------------------------------------------------------------------
    let u8_wrap_prog =
        taut_syntax::parse("pub fn wadd_u8(a UInt8, b UInt8) UInt8 { wrapping_add(a, b) }\n")
            .unwrap();
    let u8_wrap_real_ir =
        crate::llvm_aot::emit_llvm_ir_with_options(&u8_wrap_prog, true).unwrap();
    let rep_u8_real =
        validate_program_lowering_with_opts(&u8_wrap_prog, &u8_wrap_real_ir, true).unwrap();
    assert!(
        rep_u8_real.ok && rep_u8_real.proved == 1,
        "R7 Part B #11C1: real emitted `UInt8` `wrapping_add` IR MUST prove equivalent: {:?}",
        rep_u8_real
    );
    let u8_wrap_buggy64_ir = r#"
define i64 @taut_fn_wadd_u8(i64 %arg_0, i64 %arg_1) {
entry:
  %s = add i64 %arg_0, %arg_1
  ret i64 %s
}
"#;
    let rep_u8_buggy =
        validate_program_lowering_with_opts(&u8_wrap_prog, u8_wrap_buggy64_ir, true).unwrap();
    assert!(
        !rep_u8_buggy.ok && rep_u8_buggy.failed == 1,
        "R7 Part B #11C2: un-truncated 64-bit `add` for `UInt8` `wrapping_add` (255+1=256 != 0) MUST fail: {:?}",
        rep_u8_buggy
    );
    let u8_loop_wrap_src = r#"
pub fn loop_u8_wrap(n Int) UInt8 {
    var acc UInt8 = 0 as UInt8
    var i = 0
    while i < n {
        acc = wrapping_add(acc, 1 as UInt8)
        i = i + 1
    }
    acc
}
"#;
    let u8_loop_prog = taut_syntax::parse(u8_loop_wrap_src).unwrap();
    let u8_loop_real_ir =
        crate::llvm_aot::emit_llvm_ir_with_options(&u8_loop_prog, false).unwrap();
    let rep_u8_loop_real =
        validate_program_lowering_with_opts(&u8_loop_prog, &u8_loop_real_ir, false).unwrap();
    assert!(
        rep_u8_loop_real.ok && rep_u8_loop_real.proved == 1,
        "R7 Part B #11C3: emitted `UInt8` `wrapping_add` loop MUST prove equivalent: {:?}",
        rep_u8_loop_real
    );
    let u8_loop_buggy_ir = r#"
define i64 @taut_fn_loop_u8_wrap(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64
  %v_acc_1 = alloca i64
  %v_i_2 = alloca i64
  store i64 %arg_0, ptr %v_n_0
  store i64 0, ptr %v_acc_1
  store i64 0, ptr %v_i_2
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_2
  %nv = load i64, ptr %v_n_0
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %av = load i64, ptr %v_acc_1
  %anext = add i64 %av, 1
  store i64 %anext, ptr %v_acc_1
  %iv_b = load i64, ptr %v_i_2
  %inext = add i64 %iv_b, 1
  store i64 %inext, ptr %v_i_2
  br label %hdr
exit:
  %res = load i64, ptr %v_acc_1
  ret i64 %res
}
"#;
    let rep_u8_loop_buggy =
        validate_program_lowering_with_opts(&u8_loop_prog, u8_loop_buggy_ir, false).unwrap();
    assert!(
        !rep_u8_loop_buggy.ok && rep_u8_loop_buggy.failed == 1,
        "R7 Part B #11C4: un-truncated 64-bit `add` in `UInt8` wrapping loop MUST fail: {:?}",
        rep_u8_loop_buggy
    );

    // -------------------------------------------------------------------------
    // 8. Item #12: `@.unit_enum.*` header words MUST be parsed from the actual
    //    global initializer (NEVER fabricated from the symbol name)!
    // -------------------------------------------------------------------------
    let ue_cap0_ir = r#"
@.unit_enum.0 = private constant { i64, i64, i64, i64, i64, i64 } { i64 -1, i64 0, i64 0, i64 0, i64 0, i64 0 }, align 8
define i64 @taut_fn_ret_one() {
entry:
  %cp = getelementptr i64, ptr @.unit_enum.0, i64 3
  %cap = load i64, ptr %cp
  ret i64 %cap
}
"#;
    let rep_ue_cap0_vs_1 =
        validate_program_lowering_with_opts(&one_prog, ue_cap0_ir, true).unwrap();
    assert!(
        !rep_ue_cap0_vs_1.ok && rep_ue_cap0_vs_1.failed == 1,
        "R7 Part B #12a: `@.unit_enum.0` with cap=0 in initializer MUST NOT certify equal to 1: {:?}",
        rep_ue_cap0_vs_1
    );
    let ue_cap0_zero_ir = ue_cap0_ir.replace("@taut_fn_ret_one", "@taut_fn_ret_zero");
    let rep_ue_cap0_vs_0 =
        validate_program_lowering_with_opts(&zero_prog, &ue_cap0_zero_ir, true).unwrap();
    assert!(
        rep_ue_cap0_vs_0.ok && rep_ue_cap0_vs_0.proved == 1,
        "R7 Part B #12b: `@.unit_enum.0` with cap=0 in initializer MUST prove equal to 0: {:?}",
        rep_ue_cap0_vs_0
    );
    let ue_missing_ir = r#"
define i64 @taut_fn_ret_one() {
entry:
  %cp = getelementptr i64, ptr @.unit_enum.7, i64 3
  %cap = load i64, ptr %cp
  ret i64 %cap
}
"#;
    let rep_ue_missing =
        validate_program_lowering_with_opts(&one_prog, ue_missing_ir, true).unwrap();
    assert!(
        !rep_ue_missing.ok && rep_ue_missing.failed == 1,
        "R7 Part B #12c: undeclared `@.unit_enum.7` MUST fail closed (never fabricate cap=1): {:?}",
        rep_ue_missing
    );

    // -------------------------------------------------------------------------
    // 9. Item #13: `unnamed_addr` provenance MUST survive `bitcast i64 <-> double`
    //    round-trips at >64 KiB GEP offsets, AND `switch` on a tainted scrutinee
    //    MUST fail closed!
    // -------------------------------------------------------------------------
    let bitcast_unnamed_ir = r#"
@"my unnamed" = private unnamed_addr constant [16 x i64] zeroinitializer, align 8
define i64 @taut_fn_ret_one() {
entry:
  %p = getelementptr i8, ptr @"my unnamed", i64 131072
  %a = ptrtoint ptr %p to i64
  %d = bitcast i64 %a to double
  %b = bitcast double %d to i64
  %cmp = icmp slt i64 %b, 0
  %r = zext i1 %cmp to i64
  ret i64 %r
}
"#;
    let rep_bc_u =
        validate_program_lowering_with_opts(&one_prog, bitcast_unnamed_ir, true).unwrap();
    assert!(
        !rep_bc_u.ok
            && rep_bc_u.failed == 1
            && matches!(
                &rep_bc_u.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("unnamed_addr")
            ),
        "R7 Part B #13a: `bitcast i64 <-> double` round-trip MUST preserve `unnamed_addr` taint: {:?}",
        rep_bc_u
    );
    let switch_unnamed_ir = r#"
@"my unnamed" = private unnamed_addr constant [16 x i64] zeroinitializer, align 8
define i64 @taut_fn_ret_one() {
entry:
  %a = ptrtoint ptr @"my unnamed" to i64
  switch i64 %a, label %def [
    i64 0, label %is_zero
  ]
is_zero:
  ret i64 0
def:
  ret i64 1
}
"#;
    let rep_sw_u =
        validate_program_lowering_with_opts(&one_prog, switch_unnamed_ir, true).unwrap();
    assert!(
        !rep_sw_u.ok
            && rep_sw_u.failed == 1
            && matches!(
                &rep_sw_u.functions[0].status,
                TvStatus::Mismatch { counterexample }
                    if counterexample.contains("switch") && counterexample.contains("unnamed_addr")
            ),
        "R7 Part B #13b: `switch` on `unnamed_addr` scrutinee MUST fail closed: {:?}",
        rep_sw_u
    );
    let loop_bitcast_unnamed_ir = r#"
@"my unnamed" = private unnamed_addr constant [16 x i64] zeroinitializer, align 8
define i64 @taut_fn_loop_cnt(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64
  %v_i_1 = alloca i64
  store i64 %arg_0, ptr %v_n_0
  store i64 0, ptr %v_i_1
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_1
  %nv = load i64, ptr %v_n_0
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %p = getelementptr i8, ptr @"my unnamed", i64 131072
  %a = ptrtoint ptr %p to i64
  %d = bitcast i64 %a to double
  %b = bitcast double %d to i64
  %lt = icmp slt i64 %b, 0
  %inc = zext i1 %lt to i64
  %iv_b = load i64, ptr %v_i_1
  %inext = add i64 %iv_b, %inc
  store i64 %inext, ptr %v_i_1
  br label %hdr
exit:
  %res = load i64, ptr %v_i_1
  ret i64 %res
}
"#;
    let rep_loop_bc_u =
        validate_program_lowering_with_opts(&loop_prog, loop_bitcast_unnamed_ir, false).unwrap();
    assert!(
        !rep_loop_bc_u.ok
            && rep_loop_bc_u.failed == 1
            && matches!(
                &rep_loop_bc_u.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("unnamed_addr")
            ),
        "R7 Part B #13c: `bitcast` round-trip in `loop_cutpoint` MUST preserve `unnamed_addr` taint: {:?}",
        rep_loop_bc_u
    );

    // -------------------------------------------------------------------------
    // 10. Exact `i65` SCEV soundness guard: `trunc nuw i65` MUST check bit 64 == 0
    //     (rejecting reachable bit-64 overflow poison) and `lshr i65 ..., 65` MUST
    //     fail closed!
    // -------------------------------------------------------------------------
    let i65_nuw_poison_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %a = zext i64 4294967296 to i65
  %b = zext i64 4294967296 to i65
  %p = mul i65 %a, %b
  %t = trunc nuw i65 %p to i64
  ret i64 %t
}
"#;
    let rep_i65_nuw =
        validate_program_lowering_with_opts(&zero_prog, i65_nuw_poison_ir, true).unwrap();
    assert!(
        !rep_i65_nuw.ok && rep_i65_nuw.failed == 1,
        "R7 Part B i65: `trunc nuw i65` with bit 64 == 1 MUST fail closed on poison: {:?}",
        rep_i65_nuw
    );
    let i65_bad_shift_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %a = zext i64 1 to i65
  %s = lshr i65 %a, 65
  %t = trunc i65 %s to i64
  ret i64 %t
}
"#;
    let rep_i65_sh =
        validate_program_lowering_with_opts(&zero_prog, i65_bad_shift_ir, true).unwrap();
    assert!(
        !rep_i65_sh.ok && rep_i65_sh.failed == 1,
        "R7 Part B i65: `lshr i65 ..., 65` MUST fail closed on shift-width poison: {:?}",
        rep_i65_sh
    );
}
