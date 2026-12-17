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
    //    (Uses `ptr %fp` param — NO `inttoptr i64 0` — so the quoted LHS spoof is
    //    the SOLE thing being tested!)
    // -------------------------------------------------------------------------
    let zero_fp_prog = taut_syntax::parse("pub fn ret_zero_fp(fp Int) Int { 0 }\n").unwrap();
    let quoted_lhs_spoof_ir = r#"
define i64 @taut_fn_ret_zero_fp(ptr %fp) {
entry:
  %"x = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 0, i64 0)" = call i64 %fp()
  ret i64 0
}
"#;
    let rep_qlhs =
        validate_program_lowering_with_opts(&zero_fp_prog, quoted_lhs_spoof_ir, true).unwrap();
    assert!(
        !rep_qlhs.ok
            && rep_qlhs.failed == 1
            && matches!(
                &rep_qlhs.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("call i64 %fp()")
            ),
        "R7 Part B #10: quoted LHS embedding `= call ... @llvm.sadd.with.overflow.i64` MUST reject `call i64 %fp()`: {:?}",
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
    var acc UInt8 = 0.as(UInt8)
    var i = 0
    while i < n {
        acc = wrapping_add(acc, 1.as(UInt8))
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

#[test]
fn tv_round8_blocks_all_seven_codex_part_b_items() {
    let zero_prog = taut_syntax::parse("pub fn ret_zero() Int { 0 }\n").unwrap();
    let one_prog = taut_syntax::parse("pub fn ret_one() Int { 1 }\n").unwrap();
    let seven_prog = taut_syntax::parse("pub fn ret_seven() Int { 7 }\n").unwrap();
    let fortytwo_prog = taut_syntax::parse("pub fn ret_42() Int { 42 }\n").unwrap();
    let cond_one_prog = taut_syntax::parse("pub fn cond_one(c Int) Int { 1 }\n").unwrap();
    let min_i64_prog =
        taut_syntax::parse("pub fn ret_min() Int { -9223372036854775807 - 1 }\n").unwrap();

    // -------------------------------------------------------------------------
    // #6a: Scalar `store` through `inttoptr` + `getelementptr` into payload word 5
    //      of a `taut_rc_alloc` object MUST update `enum_slots` so `__tn_slot_get`
    //      observes `7` (NEVER stale `0`!).
    // -------------------------------------------------------------------------
    let gep_store_slot_get_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %h = call i64 @taut_rc_alloc(i64 0, i64 1)
  %p = inttoptr i64 %h to ptr
  %q = getelementptr i64, ptr %p, i64 5
  store i64 7, ptr %q, align 8
  %v = call i64 @__tn_slot_get(i64 %h, i64 0)
  ret i64 %v
}
"#;
    let rep_6a_bad =
        validate_program_lowering_with_opts(&zero_prog, gep_store_slot_get_ir, true).unwrap();
    assert!(
        !rep_6a_bad.ok && rep_6a_bad.failed == 1,
        "R8 #6a: GEP scalar store into payload word 5 MUST NOT read stale 0: {:?}",
        rep_6a_bad
    );
    let gep_store_slot_get_ok_ir =
        gep_store_slot_get_ir.replace("@taut_fn_ret_zero", "@taut_fn_ret_seven");
    let rep_6a_ok =
        validate_program_lowering_with_opts(&seven_prog, &gep_store_slot_get_ok_ir, true).unwrap();
    assert!(
        rep_6a_ok.ok && rep_6a_ok.proved == 1,
        "R8 #6a: GEP scalar store into payload word 5 MUST prove equal to 7: {:?}",
        rep_6a_ok
    );

    // -------------------------------------------------------------------------
    // #6b: One-sided conditional write to mutable global `@g` in a callee (untouched
    //      on the else arm) MUST NOT be copied unconditionally across branch merge!
    // -------------------------------------------------------------------------
    let onesided_global_ir = r#"
@g = internal global i64 0

define internal i64 @taut_fn_helper_6b(i64 %c) {
entry:
  %nz = icmp ne i64 %c, 0
  br i1 %nz, label %then, label %else
then:
  store i64 1, ptr @g, align 8
  ret i64 0
else:
  ret i64 0
}

define i64 @taut_fn_cond_one(i64 %c) {
entry:
  %u = call i64 @taut_fn_helper_6b(i64 %c)
  %v = load i64, ptr @g, align 8
  ret i64 %v
}
"#;
    let rep_6b =
        validate_program_lowering_with_opts(&cond_one_prog, onesided_global_ir, true).unwrap();
    assert!(
        !rep_6b.ok
            && rep_6b.failed == 1
            && matches!(
                &rep_6b.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("invalidated slot")
            ),
        "R8 #6b: one-sided callee write to mutable global `@g` MUST NOT prove equal to 1: {:?}",
        rep_6b
    );

    // -------------------------------------------------------------------------
    // #8a: Quoted local alias `%"slot"` on a scalar `store` MUST invalidate `%slot`'s
    //      aggregate slot so a subsequent aggregate `load` fails closed!
    // -------------------------------------------------------------------------
    let quoted_slot_alias_ir = r#"
define i64 @taut_fn_ret_42() {
entry:
  %slot = alloca { i64, i1 }, align 8
  %a0 = insertvalue { i64, i1 } zeroinitializer, i64 42, 0
  store { i64, i1 } %a0, ptr %slot, align 8
  store i64 7, ptr %"slot", align 8
  %a1 = load { i64, i1 }, ptr %slot, align 8
  %v = extractvalue { i64, i1 } %a1, 0
  ret i64 %v
}
"#;
    let rep_8a =
        validate_program_lowering_with_opts(&fortytwo_prog, quoted_slot_alias_ir, true).unwrap();
    assert!(
        !rep_8a.ok
            && rep_8a.failed == 1
            && matches!(
                &rep_8a.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("scalar-clobbered")
            ),
        "R8 #8a: scalar store through quoted alias `%\"slot\"` MUST invalidate aggregate `%slot`: {:?}",
        rep_8a
    );

    // -------------------------------------------------------------------------
    // #8b: Interprocedural aggregate store into global `@g_agg` inside a callee MUST
    //      invalidate the caller's prior scalar slot at `@g_agg`!
    // -------------------------------------------------------------------------
    let callee_agg_clobber_ir = r#"
@g_agg = internal global { i64, i1 } zeroinitializer

define internal i64 @taut_fn_clobber_g() {
entry:
  %a0 = insertvalue { i64, i1 } zeroinitializer, i64 42, 0
  store { i64, i1 } %a0, ptr @g_agg, align 8
  ret i64 0
}

define i64 @taut_fn_ret_seven() {
entry:
  store i64 7, ptr @g_agg, align 8
  %u = call i64 @taut_fn_clobber_g()
  %v = load i64, ptr @g_agg, align 8
  ret i64 %v
}
"#;
    let rep_8b =
        validate_program_lowering_with_opts(&seven_prog, callee_agg_clobber_ir, true).unwrap();
    assert!(
        !rep_8b.ok
            && rep_8b.failed == 1
            && matches!(
                &rep_8b.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("aggregate-clobbered")
            ),
        "R8 #8b: callee aggregate store to `@g_agg` MUST invalidate caller scalar slot: {:?}",
        rep_8b
    );

    // -------------------------------------------------------------------------
    // #9: Non-safepoint load from `@taut_preempt_flag` returning its value MUST fail
    //     closed (NEVER folded to `0`!).
    // -------------------------------------------------------------------------
    let preempt_ret_ir = r#"
@taut_preempt_flag = external global i32

define i64 @taut_fn_ret_zero() {
entry:
  %p = load atomic i32, ptr @taut_preempt_flag monotonic, align 4
  %v = zext i32 %p to i64
  ret i64 %v
}
"#;
    let rep_9 = validate_program_lowering_with_opts(&zero_prog, preempt_ret_ir, true).unwrap();
    assert!(
        !rep_9.ok
            && rep_9.failed == 1
            && matches!(
                &rep_9.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("non-safepoint load")
            ),
        "R8 #9: non-safepoint load of `@taut_preempt_flag` MUST fail closed: {:?}",
        rep_9
    );

    // -------------------------------------------------------------------------
    // #10: `rc_audit` invoked inside `validate_program_lowering_with_opts` MUST catch
    //      double release even when a quoted LHS embeds `call void @__tn_rc_inc(...)`!
    // -------------------------------------------------------------------------
    let rc_spoof_prog = taut_syntax::parse("pub fn rc_spoof(h Int) Int { 0 }\n").unwrap();
    let rc_spoof_ir = r#"
declare void @__tn_rc_dec(i64)

define i64 @taut_fn_rc_spoof(i64 %h) {
entry:
  %"x = call void @__tn_rc_inc(i64 %h)" = add i64 0, 0
  call void @__tn_rc_dec(i64 %h)
  call void @__tn_rc_dec(i64 %h)
  ret i64 0
}
"#;
    let rep_10 =
        validate_program_lowering_with_opts(&rc_spoof_prog, rc_spoof_ir, true).unwrap();
    assert!(
        !rep_10.ok && rep_10.rc_audit.as_ref().is_some_and(|r| !r.ok),
        "R8 #10: RC audit MUST reject double release despite quoted LHS `@__tn_rc_inc`: {:?}",
        rep_10
    );

    // -------------------------------------------------------------------------
    // #11A-1: Aggregate `{ i128, i64 }` with field width > 64 MUST fail closed!
    // -------------------------------------------------------------------------
    let agg_i128_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %v = extractvalue { i128, i64 } zeroinitializer, 0
  %t = trunc i128 %v to i64
  ret i64 %t
}
"#;
    let rep_11a1 = validate_program_lowering_with_opts(&zero_prog, agg_i128_ir, true).unwrap();
    assert!(
        !rep_11a1.ok
            && rep_11a1.failed == 1
            && matches!(
                &rep_11a1.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("exceeds BV64")
            ),
        "R8 #11A-1: `extractvalue {{ i128, i64 }}` MUST fail closed: {:?}",
        rep_11a1
    );

    // -------------------------------------------------------------------------
    // #11A-2: `@llvm.umul.with.overflow.i40` (width 33..=63) MUST fail closed
    //         (NEVER fall through to 64-bit `MulOverflow`, which says `2^20 * 2^20`
    //         does not overflow!).
    // -------------------------------------------------------------------------
    let umul_i40_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %r = call { i40, i1 } @llvm.umul.with.overflow.i40(i40 1048576, i40 1048576)
  %o = extractvalue { i40, i1 } %r, 1
  %z = zext i1 %o to i64
  ret i64 %z
}
"#;
    let rep_11a2 = validate_program_lowering_with_opts(&zero_prog, umul_i40_ir, true).unwrap();
    assert!(
        !rep_11a2.ok
            && rep_11a2.failed == 1
            && matches!(
                &rep_11a2.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("33..=63")
            ),
        "R8 #11A-2: `@llvm.umul.with.overflow.i40` MUST fail closed: {:?}",
        rep_11a2
    );

    // -------------------------------------------------------------------------
    // #11A-3: `@llvm.abs.i64(INT_MIN, i1 true)` produces poison and MUST fail closed,
    //         while `i1 false` is well-defined and proves equal to `INT_MIN`!
    // -------------------------------------------------------------------------
    let abs_poison_ir = r#"
define i64 @taut_fn_ret_min() {
entry:
  %v = call i64 @llvm.abs.i64(i64 -9223372036854775808, i1 true)
  ret i64 %v
}
"#;
    let rep_11a3_bad =
        validate_program_lowering_with_opts(&min_i64_prog, abs_poison_ir, true).unwrap();
    assert!(
        !rep_11a3_bad.ok && rep_11a3_bad.failed == 1,
        "R8 #11A-3: `@llvm.abs.i64(INT_MIN, i1 true)` MUST fail closed on poison: {:?}",
        rep_11a3_bad
    );
    let abs_ok_ir = abs_poison_ir.replace("i1 true", "i1 false");
    let rep_11a3_ok = validate_program_lowering_with_opts(&min_i64_prog, &abs_ok_ir, true).unwrap();
    assert!(
        rep_11a3_ok.ok && rep_11a3_ok.proved == 1,
        "R8 #11A-3: `@llvm.abs.i64(INT_MIN, i1 false)` MUST prove equal to INT_MIN: {:?}",
        rep_11a3_ok
    );

    // -------------------------------------------------------------------------
    // #11A-4: Unsigned 64-bit decimal literal `9223372036854775808` (`2^63`) MUST
    //         parse as `0x8000000000000000` (NOT IEEE-754 f64 bits!).
    // -------------------------------------------------------------------------
    let u64_lit_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %a = zext i64 9223372036854775808 to i65
  %s = lshr i65 %a, 63
  %t = trunc i65 %s to i64
  ret i64 %t
}
"#;
    let rep_11a4_bad = validate_program_lowering_with_opts(&zero_prog, u64_lit_ir, true).unwrap();
    assert!(
        !rep_11a4_bad.ok && rep_11a4_bad.failed == 1,
        "R8 #11A-4: `9223372036854775808 >> 63` MUST be 1, NOT 0 (f64 fallback): {:?}",
        rep_11a4_bad
    );
    let u64_lit_ok_ir = u64_lit_ir.replace("@taut_fn_ret_zero", "@taut_fn_ret_one");
    let rep_11a4_ok =
        validate_program_lowering_with_opts(&one_prog, &u64_lit_ok_ir, true).unwrap();
    assert!(
        rep_11a4_ok.ok && rep_11a4_ok.proved == 1,
        "R8 #11A-4: `9223372036854775808 >> 63` MUST prove equal to 1: {:?}",
        rep_11a4_ok
    );

    // -------------------------------------------------------------------------
    // #12: Mutable `global` with `section "constant [6 x i64] zeroinitializer"`
    //      MUST NOT be parsed as a constant `[6 x i64] zeroinitializer`!
    // -------------------------------------------------------------------------
    let spoof_section_ir = r#"
@.unit_enum.7 = private global [6 x i64] [i64 -1, i64 7, i64 0, i64 1, i64 0, i64 0], section "constant [6 x i64] zeroinitializer"

define i64 @taut_fn_ret_zero() {
entry:
  %p = getelementptr i64, ptr @.unit_enum.7, i64 3
  %v = load i64, ptr %p, align 8
  ret i64 %v
}
"#;
    let rep_12 = validate_program_lowering_with_opts(&zero_prog, spoof_section_ir, true).unwrap();
    assert!(
        !rep_12.ok && rep_12.failed == 1,
        "R8 #12: `global` with `section \"constant ...\"` MUST NOT materialize as constant zeroinitializer: {:?}",
        rep_12
    );

    // -------------------------------------------------------------------------
    // #13a: Quoted local alias `%"p"` in `ptrtoint ptr %"p" to i64` MUST preserve
    //       `unnamed_addr` provenance across `bitcast` even at offset > 64 KiB!
    // -------------------------------------------------------------------------
    let quoted_ptr_unnamed_ir = r#"
@gu = private unnamed_addr constant [16 x i64] zeroinitializer

define i64 @taut_fn_ret_zero() {
entry:
  %p = getelementptr i8, ptr @gu, i64 131072
  %a = ptrtoint ptr %"p" to i64
  %f = bitcast i64 %a to double
  %b = bitcast double %f to i64
  %c = icmp slt i64 %b, 0
  %r = select i1 %c, i64 0, i64 1
  ret i64 %r
}
"#;
    let rep_13a =
        validate_program_lowering_with_opts(&zero_prog, quoted_ptr_unnamed_ir, true).unwrap();
    assert!(
        !rep_13a.ok
            && rep_13a.failed == 1
            && matches!(
                &rep_13a.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("unnamed_addr")
            ),
        "R8 #13a: `ptrtoint ptr %\"p\"` MUST preserve `unnamed_addr` provenance: {:?}",
        rep_13a
    );

    // -------------------------------------------------------------------------
    // #13b: `thread_local(localexec) unnamed_addr constant` MUST still be detected
    //       as `unnamed_addr` (parenthesized modifier MUST NOT stop scanning)!
    // -------------------------------------------------------------------------
    let tls_unnamed_ir = r#"
@gu = private thread_local(localexec) unnamed_addr constant [16 x i64] zeroinitializer

define i64 @taut_fn_ret_zero() {
entry:
  %a = ptrtoint ptr @gu to i64
  %c = icmp slt i64 %a, 0
  %r = select i1 %c, i64 0, i64 1
  ret i64 %r
}
"#;
    let rep_13b = validate_program_lowering_with_opts(&zero_prog, tls_unnamed_ir, true).unwrap();
    assert!(
        !rep_13b.ok
            && rep_13b.failed == 1
            && matches!(
                &rep_13b.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("unnamed_addr")
            ),
        "R8 #13b: `thread_local(localexec) unnamed_addr` MUST be detected as `unnamed_addr`: {:?}",
        rep_13b
    );
}

#[test]
fn tv_round9_blocks_all_ten_codex_part_b_items() {
    use super::llvm_eval::canon_llvm_local_sym;

    let zero_prog = taut_syntax::parse("pub fn ret_zero() Int { 0 }\n").unwrap();
    let id_prog = taut_syntax::parse("pub fn id(x Int) Int { x }\n").unwrap();
    let cond_one_prog = taut_syntax::parse("pub fn cond_one(c Int) Int { 1 }\n").unwrap();
    let cond_seven_prog = taut_syntax::parse("pub fn cond_seven(c Int) Int { 7 }\n").unwrap();
    let cond_two_prog = taut_syntax::parse("pub fn cond_two(c Int) Int { 2 }\n").unwrap();
    let cond_zero_prog = taut_syntax::parse("pub fn cond_zero(c Int) Int { 0 }\n").unwrap();

    // -------------------------------------------------------------------------
    // #4: Lossless `canon_llvm_local_sym` MUST distinguish unnamed `%0` from named
    //     `%"0"` AND preserve non-UTF-8 byte escapes `%"\FF"` != `%"\FE"`!
    // -------------------------------------------------------------------------
    assert_eq!(canon_llvm_local_sym("%slot"), "%slot");
    assert_eq!(canon_llvm_local_sym("%\"slot\""), "%slot");
    assert_eq!(canon_llvm_local_sym("%\"sl\\6Ft\""), "%slot");
    assert_ne!(canon_llvm_local_sym("%0"), canon_llvm_local_sym("%\"0\""));
    assert_eq!(canon_llvm_local_sym("%\"0\""), canon_llvm_local_sym("%\"\\30\""));
    assert_ne!(
        canon_llvm_local_sym("%\"\\FF\""),
        canon_llvm_local_sym("%\"\\FE\"")
    );
    let num_vs_named_ir = r#"
define i64 @taut_fn_id(i64 %0) {
entry:
  %"0" = add i64 0, 99
  ret i64 %0
}
"#;
    let rep_4 = validate_program_lowering_with_opts(&id_prog, num_vs_named_ir, true).unwrap();
    assert!(
        rep_4.ok && rep_4.proved == 1,
        "R9 #4: named `%\"0\" = 99` MUST NOT overwrite unnamed parameter `%0`: {:?}",
        rep_4
    );

    // -------------------------------------------------------------------------
    // #5: Module global named `@enum_counter` MUST NOT be mistaken for freshly
    //     allocated synthetic heap storage on a one-sided branch write!
    // -------------------------------------------------------------------------
    let enum_prefix_global_ir = r#"
@enum_counter = internal global i64 0

define internal i64 @taut_fn_helper_enum_prefix(i64 %c) {
entry:
  %nz = icmp ne i64 %c, 0
  br i1 %nz, label %then, label %else
then:
  store i64 1, ptr @enum_counter, align 8
  ret i64 0
else:
  ret i64 0
}

define i64 @taut_fn_cond_one(i64 %c) {
entry:
  %u = call i64 @taut_fn_helper_enum_prefix(i64 %c)
  %v = load i64, ptr @enum_counter, align 8
  ret i64 %v
}
"#;
    let rep_5 =
        validate_program_lowering_with_opts(&cond_one_prog, enum_prefix_global_ir, true).unwrap();
    assert!(
        !rep_5.ok && rep_5.failed == 1,
        "R9 #5: one-sided write to module global `@enum_counter` MUST NOT survive branch merge: {:?}",
        rep_5
    );

    // -------------------------------------------------------------------------
    // #6: One-sided conditional `enum_slots` write to a non-synthetic mutable
    //     global `@g_obj` MUST NOT survive branch merge and fool `__tn_slot_get`!
    // -------------------------------------------------------------------------
    let onesided_enum_slot_ir = r#"
@g_obj = internal global [8 x i64] zeroinitializer

define internal i64 @taut_fn_helper_g_obj(i64 %c) {
entry:
  %nz = icmp ne i64 %c, 0
  br i1 %nz, label %then, label %else
then:
  %h = ptrtoint ptr @g_obj to i64
  call void @__tn_slot_set_prim(i64 %h, i64 0, i64 7)
  ret i64 %h
else:
  ret i64 0
}

define i64 @taut_fn_cond_seven(i64 %c) {
entry:
  %u = call i64 @taut_fn_helper_g_obj(i64 %c)
  %h2 = ptrtoint ptr @g_obj to i64
  %v = call i64 @__tn_slot_get(i64 %h2, i64 0)
  ret i64 %v
}
"#;
    let rep_6 =
        validate_program_lowering_with_opts(&cond_seven_prog, onesided_enum_slot_ir, true).unwrap();
    assert!(
        !rep_6.ok && rep_6.failed == 1,
        "R9 #6: one-sided `enum_slots` write to `@g_obj` MUST NOT prove equal to 7: {:?}",
        rep_6
    );

    // -------------------------------------------------------------------------
    // #7: Callee / conditional branch mutating header word 1 (`tag`) or word 2
    //     (`len`) symbolically MUST propagate `enum_tags`/`list_lens` invalidation!
    // -------------------------------------------------------------------------
    let tag_inval_ir = r#"
define internal i64 @taut_fn_clobber_tag(i64 %h, i64 %c) {
entry:
  %nz = icmp ne i64 %c, 0
  br i1 %nz, label %then, label %else
then:
  %p = inttoptr i64 %h to ptr
  %q = getelementptr i64, ptr %p, i64 1
  store i64 %c, ptr %q, align 8
  ret i64 0
else:
  ret i64 0
}

define i64 @taut_fn_cond_seven(i64 %c) {
entry:
  %h = call i64 @taut_rc_alloc(i64 7, i64 2)
  %u = call i64 @taut_fn_clobber_tag(i64 %h, i64 %c)
  %t = call i64 @__tn_rc_tag(i64 %h)
  ret i64 %t
}
"#;
    let rep_7a =
        validate_program_lowering_with_opts(&cond_seven_prog, tag_inval_ir, true).unwrap();
    assert!(
        !rep_7a.ok && rep_7a.failed == 1,
        "R9 #7a: conditional symbolic write to tag word 1 MUST invalidate stale `enum_tags` (7): {:?}",
        rep_7a
    );
    let len_inval_ir = r#"
define internal i64 @taut_fn_clobber_len(i64 %h, i64 %c) {
entry:
  %p = inttoptr i64 %h to ptr
  %q = getelementptr i64, ptr %p, i64 2
  store i64 %c, ptr %q, align 8
  ret i64 0
}

define i64 @taut_fn_cond_two(i64 %c) {
entry:
  %h = call i64 @taut_rc_alloc(i64 7, i64 2)
  %u = call i64 @taut_fn_clobber_len(i64 %h, i64 %c)
  %l = call i64 @__tn_rc_len(i64 %h)
  ret i64 %l
}
"#;
    let rep_7b = validate_program_lowering_with_opts(&cond_two_prog, len_inval_ir, true).unwrap();
    assert!(
        !rep_7b.ok && rep_7b.failed == 1,
        "R9 #7b: callee symbolic write to len word 2 MUST invalidate stale `list_lens` (2): {:?}",
        rep_7b
    );

    // -------------------------------------------------------------------------
    // #8: Overlapping aggregate store at offset 1 (`{ i64 }`) MUST invalidate prior
    //     aggregate handle at offset 0 (`{ i64, i64 }`) on the same base!
    // -------------------------------------------------------------------------
    let overlap_agg_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %slot = alloca [2 x i64], align 8
  %a0 = insertvalue { i64, i64 } zeroinitializer, i64 0, 1
  store { i64, i64 } %a0, ptr %slot, align 8
  %p1 = getelementptr i64, ptr %slot, i64 1
  %b0 = insertvalue { i64 } zeroinitializer, i64 99, 0
  store { i64 } %b0, ptr %p1, align 8
  %a1 = load { i64, i64 }, ptr %slot, align 8
  %v = extractvalue { i64, i64 } %a1, 1
  ret i64 %v
}
"#;
    let rep_8 = validate_program_lowering_with_opts(&zero_prog, overlap_agg_ir, true).unwrap();
    assert!(
        !rep_8.ok && rep_8.failed == 1,
        "R9 #8: overlapping aggregate store at offset 1 MUST invalidate offset-0 aggregate handle: {:?}",
        rep_8
    );

    // -------------------------------------------------------------------------
    // #10: `thread_local (localexec) unnamed_addr constant` (space before `(`!)
    //      MUST still detect `unnamed_addr`!
    // -------------------------------------------------------------------------
    let tls_space_unnamed_ir = r#"
@gu = private thread_local (localexec) unnamed_addr constant [16 x i64] zeroinitializer

define i64 @taut_fn_ret_zero() {
entry:
  %a = ptrtoint ptr @gu to i64
  %c = icmp slt i64 %a, 0
  %r = select i1 %c, i64 0, i64 1
  ret i64 %r
}
"#;
    let rep_10 =
        validate_program_lowering_with_opts(&zero_prog, tls_space_unnamed_ir, true).unwrap();
    assert!(
        !rep_10.ok
            && rep_10.failed == 1
            && matches!(
                &rep_10.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("unnamed_addr")
            ),
        "R9 #10: `thread_local (localexec) unnamed_addr` with space MUST still be detected: {:?}",
        rep_10
    );

    // -------------------------------------------------------------------------
    // #11: Quoted SSA identifier `%"x[7, %entry]y"` inside a `phi` MUST NOT split
    //      on internal `[7, %entry]` and yield constant `7`!
    // -------------------------------------------------------------------------
    let quoted_phi_ir = r#"
define i64 @taut_fn_id(i64 %arg_0) {
entry:
  %"x[7, %entry]y" = add i64 %arg_0, 0
  br label %done
done:
  %v = phi i64 [ %"x[7, %entry]y", %entry ]
  ret i64 %v
}
"#;
    let rep_11 = validate_program_lowering_with_opts(&id_prog, quoted_phi_ir, true).unwrap();
    assert!(
        rep_11.ok && rep_11.proved == 1,
        "R9 #11: quote-aware `phi` MUST resolve `%\"x[7, %entry]y\"` to `%arg_0` (NOT 7): {:?}",
        rep_11
    );

    // -------------------------------------------------------------------------
    // #12: Symbolic-index `__tn_list_set_prim_unchecked` MUST update backing scalar
    //      `slots` coherently so `load i64` through `inttoptr + gep 5` observes the
    //      updated value (NOT stale `0`!)!
    // -------------------------------------------------------------------------
    let sym_slot_set_ir = r#"
define i64 @taut_fn_cond_zero(i64 %c) {
entry:
  %h = call i64 @taut_rc_alloc(i64 0, i64 2)
  call void @__tn_list_set_prim_unchecked(i64 %h, i64 %c, i64 99)
  %p = inttoptr i64 %h to ptr
  %q = getelementptr i64, ptr %p, i64 5
  %v = load i64, ptr %q, align 8
  ret i64 %v
}
"#;
    let rep_12 =
        validate_program_lowering_with_opts(&cond_zero_prog, sym_slot_set_ir, true).unwrap();
    assert!(
        !rep_12.ok && rep_12.failed == 1,
        "R9 #12: symbolic-index `__tn_list_set_prim_unchecked` MUST update backing `slots` (not stale 0): {:?}",
        rep_12
    );

    // -------------------------------------------------------------------------
    // #13: Loop cutpoint MUST check `agg_slot_handles` in BOTH directions and fail
    //      closed if the loop body invalidates a pre-loop aggregate slot!
    // -------------------------------------------------------------------------
    let loop_prog = taut_syntax::parse(
        r#"
pub fn loop_cnt(n Int) Int {
    var i = 0
    while i < n {
        i = i + 1
    }
    i
}
"#,
    )
    .unwrap();
    let loop_inval_agg_ir = r#"
define i64 @taut_fn_loop_cnt(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64
  %v_i_1 = alloca i64
  %agg_slot = alloca { i64, i1 }, align 8
  store i64 %arg_0, ptr %v_n_0
  store i64 0, ptr %v_i_1
  %a0 = insertvalue { i64, i1 } zeroinitializer, i64 42, 0
  store { i64, i1 } %a0, ptr %agg_slot, align 8
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_1
  %nv = load i64, ptr %v_n_0
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  store i64 7, ptr %agg_slot, align 8
  %iv_b = load i64, ptr %v_i_1
  %inext = add i64 %iv_b, 1
  store i64 %inext, ptr %v_i_1
  br label %hdr
exit:
  %res = load i64, ptr %v_i_1
  ret i64 %res
}
"#;
    let rep_13 =
        validate_program_lowering_with_opts(&loop_prog, loop_inval_agg_ir, true).unwrap();
    assert!(
        !rep_13.ok
            && rep_13.failed == 1
            && matches!(
                &rep_13.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("invalidates aggregate stack slot")
            ),
        "R9 #13: loop body invalidating pre-loop aggregate slot MUST fail closed: {:?}",
        rep_13
    );
}

#[test]
fn tv_round10_blocks_all_seven_codex_part_b_items() {
    let zero_prog = taut_syntax::parse("pub fn ret_zero() Int { 0 }\n").unwrap();
    let cond_one_prog = taut_syntax::parse("pub fn cond_one(c Int) Int { 1 }\n").unwrap();
    let cond_seven_prog = taut_syntax::parse("pub fn cond_seven(c Int) Int { 7 }\n").unwrap();
    let cond_zero_prog = taut_syntax::parse("pub fn cond_zero(c Int) Int { 0 }\n").unwrap();

    // -------------------------------------------------------------------------
    // #4: Disjoint `$heap_` namespace: a module global with the EXACT old synthetic
    //     name `@enum_6917529027641081856` MUST NOT collide with `taut_rc_alloc`!
    // -------------------------------------------------------------------------
    let exact_collision_ir = r#"
@enum_6917529027641081856 = internal global i64 0

define internal i64 @taut_fn_helper_exact_col(i64 %c) {
entry:
  %h = call i64 @taut_rc_alloc(i64 0, i64 1)
  %nz = icmp ne i64 %c, 0
  br i1 %nz, label %then, label %else
then:
  store i64 1, ptr @enum_6917529027641081856, align 8
  ret i64 %h
else:
  ret i64 %h
}

define i64 @taut_fn_cond_one(i64 %c) {
entry:
  %u = call i64 @taut_fn_helper_exact_col(i64 %c)
  %v = load i64, ptr @enum_6917529027641081856, align 8
  ret i64 %v
}
"#;
    let rep_4 =
        validate_program_lowering_with_opts(&cond_one_prog, exact_collision_ir, true).unwrap();
    assert!(
        !rep_4.ok && rep_4.failed == 1,
        "R10 #4: exact-name module global `@enum_6917529027641081856` MUST NOT collide with synthetic heap: {:?}",
        rep_4
    );

    // -------------------------------------------------------------------------
    // #5: Enum-slot fallback in `merge_branch_memories` MUST transfer `unnamed_addr_slots`
    //     taint into `unnamed_addr_enum_slots`!
    // -------------------------------------------------------------------------
    let enum_fallback_taint_ir = r#"
@gu = private unnamed_addr constant [8 x i64] zeroinitializer
@g_u = internal global [8 x i64] zeroinitializer

define internal i64 @taut_fn_helper_u_taint(i64 %c) {
entry:
  %nz = icmp ne i64 %c, 0
  br i1 %nz, label %then, label %else
then:
  %ht = ptrtoint ptr @g_u to i64
  call void @__tn_slot_set_prim(i64 %ht, i64 0, i64 0)
  ret i64 %ht
else:
  %addr = ptrtoint ptr @gu to i64
  %q = getelementptr i64, ptr @g_u, i64 5
  store i64 %addr, ptr %q, align 8
  %he = ptrtoint ptr @g_u to i64
  ret i64 %he
}

define i64 @taut_fn_cond_zero(i64 %c) {
entry:
  %h = call i64 @taut_fn_helper_u_taint(i64 %c)
  %v = call i64 @__tn_slot_get(i64 %h, i64 0)
  %lt = icmp slt i64 %v, 0
  %r = select i1 %lt, i64 0, i64 1
  ret i64 %r
}
"#;
    let rep_5 =
        validate_program_lowering_with_opts(&cond_zero_prog, enum_fallback_taint_ir, true).unwrap();
    assert!(
        !rep_5.ok
            && rep_5.failed == 1
            && matches!(
                &rep_5.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("unnamed_addr")
            ),
        "R10 #5: enum-slot scalar fallback MUST propagate `unnamed_addr` taint: {:?}",
        rep_5
    );

    // -------------------------------------------------------------------------
    // #6: `sync_sibling_alloc_state_from` MUST NOT leak a mutable global's `enum_tags`
    //     written on the `then` branch into the untouched `else` branch!
    // -------------------------------------------------------------------------
    let sibling_tag_leak_ir = r#"
@g_hdr = internal global [8 x i64] zeroinitializer

define internal i64 @taut_fn_helper_sib_tag(i64 %c) {
entry:
  %nz = icmp ne i64 %c, 0
  br i1 %nz, label %then, label %else
then:
  %ht = ptrtoint ptr @g_hdr to i64
  %p = inttoptr i64 %ht to ptr
  %q = getelementptr i64, ptr %p, i64 1
  store i64 7, ptr %q, align 8
  ret i64 %ht
else:
  ret i64 0
}

define i64 @taut_fn_cond_seven(i64 %c) {
entry:
  %u = call i64 @taut_fn_helper_sib_tag(i64 %c)
  %h = ptrtoint ptr @g_hdr to i64
  %t = call i64 @__tn_rc_tag(i64 %h)
  ret i64 %t
}
"#;
    let rep_6 =
        validate_program_lowering_with_opts(&cond_seven_prog, sibling_tag_leak_ir, true).unwrap();
    assert!(
        !rep_6.ok && rep_6.failed == 1,
        "R10 #6: sibling sync MUST NOT leak mutable global tag 7 into untouched branch: {:?}",
        rep_6
    );

    // -------------------------------------------------------------------------
    // #7: Compound pointer expression `store { i64 } %v, ptr getelementptr (...)`
    //     MUST fail closed (NEVER extract `"getelementptr"` as a bogus base!).
    // -------------------------------------------------------------------------
    let compound_ptr_ir = r#"
@g_cmp = internal global [2 x i64] zeroinitializer

define i64 @taut_fn_ret_zero() {
entry:
  %a0 = insertvalue { i64, i64 } zeroinitializer, i64 0, 1
  store { i64, i64 } %a0, ptr @g_cmp, align 8
  %b0 = insertvalue { i64 } zeroinitializer, i64 99, 0
  store { i64 } %b0, ptr getelementptr (i64, ptr @g_cmp, i64 1), align 8
  %a1 = load { i64, i64 }, ptr @g_cmp, align 8
  %v = extractvalue { i64, i64 } %a1, 1
  ret i64 %v
}
"#;
    let rep_7 = validate_program_lowering_with_opts(&zero_prog, compound_ptr_ir, true).unwrap();
    assert!(
        !rep_7.ok
            && rep_7.failed == 1
            && matches!(
                &rep_7.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("compound pointer expression")
            ),
        "R10 #7: compound `ptr getelementptr (...)` MUST fail closed: {:?}",
        rep_7
    );

    // -------------------------------------------------------------------------
    // #9: Derived aligned handle (`%h + 8`) passed to `__tn_slot_set_prim` MUST
    //     resolve its backing and invalidate overlapping aggregates; unresolved
    //     handle `12345` MUST fail closed!
    // -------------------------------------------------------------------------
    let derived_slot_set_ir = r#"
@g_drv = internal global [8 x i64] zeroinitializer

define i64 @taut_fn_ret_zero() {
entry:
  %a0 = insertvalue { i64, i64 } zeroinitializer, i64 0, 0
  store { i64, i64 } %a0, ptr @g_drv, align 8
  %h = ptrtoint ptr @g_drv to i64
  %h_off = add i64 %h, 8
  call void @__tn_slot_set_prim(i64 %h_off, i64 0, i64 99)
  %a1 = load { i64, i64 }, ptr @g_drv, align 8
  %v = extractvalue { i64, i64 } %a1, 0
  ret i64 %v
}
"#;
    let rep_9a =
        validate_program_lowering_with_opts(&zero_prog, derived_slot_set_ir, true).unwrap();
    assert!(
        !rep_9a.ok
            && rep_9a.failed == 1
            && matches!(
                &rep_9a.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("scalar-clobbered")
            ),
        "R10 #9a: derived aligned handle in `__tn_slot_set_prim` MUST invalidate overlapping aggregate: {:?}",
        rep_9a
    );
    let bogus_handle_slot_set_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  call void @__tn_slot_set_prim(i64 12345, i64 0, i64 99)
  ret i64 0
}
"#;
    let rep_9b =
        validate_program_lowering_with_opts(&zero_prog, bogus_handle_slot_set_ir, true).unwrap();
    assert!(
        !rep_9b.ok
            && rep_9b.failed == 1
            && matches!(
                &rep_9b.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("unresolved handle backing")
            ),
        "R10 #9b: unresolved constant handle in `__tn_slot_set_prim` MUST fail closed: {:?}",
        rep_9b
    );

    // -------------------------------------------------------------------------
    // #10: Symbolic choice between a 65-field object (field 64 uninitialized in TV's
    //      64-field init cap) and an object with field 64 set MUST fail closed
    //      on `__tn_slot_get(%sel, 64)` — NEVER fabricate `Const(0)`!
    // -------------------------------------------------------------------------
    let field65_partial_ir = r#"
define i64 @taut_fn_cond_zero(i64 %c) {
entry:
  %h65 = call i64 @taut_rc_alloc(i64 0, i64 65)
  %h2 = call i64 @taut_rc_alloc(i64 0, i64 65)
  call void @__tn_slot_set_prim(i64 %h2, i64 64, i64 0)
  %nz = icmp ne i64 %c, 0
  %sel = select i1 %nz, i64 %h65, i64 %h2
  %v = call i64 @__tn_slot_get(i64 %sel, i64 64)
  ret i64 %v
}
"#;
    let rep_10 =
        validate_program_lowering_with_opts(&cond_zero_prog, field65_partial_ir, true).unwrap();
    assert!(
        !rep_10.ok && rep_10.failed == 1,
        "R10 #10: missing 65th field on reachable arm of symbolic handle MUST fail closed (NEVER fabricate 0): {:?}",
        rep_10
    );
}

#[test]
fn tv_ci_fixes_vector_ops_inline_ptrtoint_and_clamp_and_mix_fast_discharge() {
    // 1. Positive: fixed-width vector `insertelement` + `and` (both LLVM 19+ `splat` and LLVM 18
    //    `<i64 c, ...>` literal) + `@llvm.vector.reduce.add.v4i64` proves bit-exact equivalence!
    let sum4_src = r#"
pub pure fn sum4(a Int, b Int, c Int, d Int) Int {
    wrapping {
        (a & 255) + (b & 255) + (c & 255) + (d & 255)
    }
}
"#;
    let sum4_prog = taut_syntax::parse(sum4_src).unwrap();
    for rhs_mask in ["splat (i64 255)", "<i64 255, i64 255, i64 255, i64 255>"] {
        let vec_ir = format!(
            r#"
define i64 @taut_fn_sum4(i64 %a, i64 %b, i64 %c, i64 %d) {{
entry:
  %v0 = insertelement <4 x i64> poison, i64 %a, i64 0
  %v1 = insertelement <4 x i64> %v0, i64 %b, i64 1
  %v2 = insertelement <4 x i64> %v1, i64 %c, i64 2
  %v3 = insertelement <4 x i64> %v2, i64 %d, i64 3
  %m = and <4 x i64> %v3, {rhs_mask}
  %s = call i64 @llvm.vector.reduce.add.v4i64(<4 x i64> %m)
  ret i64 %s
}}
"#
        );
        let rep = validate_program_lowering_with_opts(&sum4_prog, &vec_ir, false).unwrap();
        assert!(
            rep.ok && rep.proved == 1 && rep.failed == 0,
            "vector TV ({}) MUST prove equivalent: {:?}",
            rhs_mask,
            rep
        );
    }

    // 2. Negative: `vector.reduce.add.v4i64` reading an uninitialized `poison` lane MUST fail closed!
    let poison_reduce_ir = r#"
define i64 @taut_fn_sum4(i64 %a, i64 %b, i64 %c, i64 %d) {
entry:
  %v0 = insertelement <4 x i64> poison, i64 %a, i64 0
  %v1 = insertelement <4 x i64> %v0, i64 %b, i64 1
  %v2 = insertelement <4 x i64> %v1, i64 %c, i64 2
  %s = call i64 @llvm.vector.reduce.add.v4i64(<4 x i64> %v2)
  ret i64 %s
}
"#;
    let rep_pr = validate_program_lowering_with_opts(&sum4_prog, poison_reduce_ir, false).unwrap();
    assert!(
        !rep_pr.ok
            && rep_pr.failed == 1
            && matches!(
                &rep_pr.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("poison/undef lane 3")
            ),
        "vector reduction reading poison lane MUST fail closed: {:?}",
        rep_pr
    );

    // 3. Negative: `extractelement` reading a `poison` lane, out-of-bounds `insertelement`,
    //    and vector `sdiv` touching a `poison` lane MUST ALL fail closed!
    let zero_prog = taut_syntax::parse("pub pure fn ret_zero() Int { 0 }\n").unwrap();
    for (label, body, expected) in [
        (
            "extractelement poison lane",
            "  %v0 = insertelement <4 x i64> poison, i64 0, i64 0\n  %e = extractelement <4 x i64> %v0, i64 2\n  ret i64 %e",
            "poison/undef lane 2",
        ),
        (
            "oob insertelement",
            "  %v0 = insertelement <4 x i64> zeroinitializer, i64 0, i64 4\n  ret i64 0",
            "out-of-bounds lane index 4",
        ),
        (
            "vector sdiv poison divisor lane",
            "  %v0 = insertelement <2 x i64> poison, i64 10, i64 0\n  %q = sdiv <2 x i64> <i64 10, i64 10>, %v0\n  ret i64 0",
            "divides by poison/undef lane 1",
        ),
    ] {
        let ir = format!("define i64 @taut_fn_ret_zero() {{\nentry:\n{}\n}}\n", body);
        let rep = validate_program_lowering_with_opts(&zero_prog, &ir, true).unwrap();
        assert!(
            !rep.ok
                && rep.failed == 1
                && matches!(
                    &rep.functions[0].status,
                    TvStatus::Mismatch { counterexample } if counterexample.contains(expected)
                ),
            "{} MUST fail closed with `{}`: {:?}",
            label,
            expected,
            rep
        );
    }

    // 4. Negative: inline `store i64 ptrtoint (ptr poison to i64)` and `store i64 ptrtoint (ptr @gu to i64)`
    //    (`unnamed_addr`) MUST both fail closed!
    let inline_poison_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %p = alloca i64
  store i64 ptrtoint (ptr poison to i64), ptr %p
  ret i64 0
}
"#;
    let rep_ip = validate_program_lowering_with_opts(&zero_prog, inline_poison_ir, true).unwrap();
    assert!(
        !rep_ip.ok
            && rep_ip.failed == 1
            && matches!(
                &rep_ip.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("ptrtoint ptr poison")
            ),
        "inline `store i64 ptrtoint (ptr poison to i64)` MUST fail closed: {:?}",
        rep_ip
    );

    let inline_unnamed_ir = r#"
@gu = private unnamed_addr constant i64 0
define i64 @taut_fn_ret_zero() {
entry:
  %p = alloca i64
  store i64 ptrtoint (ptr @gu to i64), ptr %p
  %v = load i64, ptr %p
  ret i64 %v
}
"#;
    let rep_iu = validate_program_lowering_with_opts(&zero_prog, inline_unnamed_ir, true).unwrap();
    assert!(
        !rep_iu.ok
            && rep_iu.failed == 1
            && matches!(
                &rep_iu.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("unnamed_addr")
            ),
        "inline `store i64 ptrtoint (ptr @gu to i64)` MUST preserve `unnamed_addr` taint: {:?}",
        rep_iu
    );

    // 5. Performance regression: `clamp_and_mix` valid pre-opt TV must discharge cleanly and fast
    //    (was timing out at 30s on Linux CI Z3 prior to bool/negation canonicalization).
    let clamp_src = r#"
pub pure fn clamp_and_mix(a Int, b Int) Int {
    var x = (a + b) * 3 - (a ^ b)
    if x < 0 {
        x = -x + 1
    } else {
        x = x + 7
    }
    x
}
"#;
    let clamp_prog = taut_syntax::parse(clamp_src).unwrap();
    let clamp_ir = crate::llvm_aot::emit_llvm_ir_with_options(&clamp_prog, false).unwrap();
    let t0 = std::time::Instant::now();
    let rep_c = validate_program_lowering(&clamp_prog, &clamp_ir).unwrap();
    let elapsed = t0.elapsed();
    assert!(
        rep_c.ok && rep_c.proved == 1 && rep_c.failed == 0,
        "clamp_and_mix pre-opt TV must prove equivalent: {:?}",
        rep_c
    );
    assert!(
        elapsed < std::time::Duration::from_secs(5),
        "clamp_and_mix pre-opt TV regressed in latency: {:?}",
        elapsed
    );
}

#[test]
fn tv_round16_blocks_all_five_codex_part_b_items() {
    let zero_prog = taut_syntax::parse("pub pure fn ret_zero() Int { 0 }\n").unwrap();
    let one_prog = taut_syntax::parse("pub pure fn ret_one() Int { 1 }\n").unwrap();

    // -------------------------------------------------------------------------
    // P1-1: Vector ops MUST enforce `nsw`/`nuw`/`exact`/`disjoint` per-lane definedness
    //       (e.g. `sdiv exact` of `3 / 2` produces poison -> MUST fail closed!).
    // -------------------------------------------------------------------------
    let sdiv_exact_poison_ir = r#"
define i64 @taut_fn_ret_one() {
entry:
  %v = sdiv exact <2 x i64> <i64 3, i64 4>, <i64 2, i64 2>
  %e = extractelement <2 x i64> %v, i64 0
  ret i64 %e
}
"#;
    let rep_1a = validate_program_lowering_with_opts(&one_prog, sdiv_exact_poison_ir, true).unwrap();
    assert!(
        !rep_1a.ok && rep_1a.proved == 0 && rep_1a.failed == 1,
        "R16 P1-1: `sdiv exact` of 3 / 2 produces poison and MUST fail closed: {:?}",
        rep_1a
    );

    let or_disjoint_poison_ir = r#"
define i64 @taut_fn_ret_one() {
entry:
  %v = or disjoint <2 x i64> <i64 1, i64 2>, <i64 1, i64 0>
  %e = extractelement <2 x i64> %v, i64 0
  ret i64 %e
}
"#;
    let rep_1b = validate_program_lowering_with_opts(&one_prog, or_disjoint_poison_ir, true).unwrap();
    assert!(
        !rep_1b.ok && rep_1b.proved == 0 && rep_1b.failed == 1,
        "R16 P1-1: `or disjoint` on overlapping bits MUST fail closed: {:?}",
        rep_1b
    );

    let add_nsw_poison_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %v = add nsw <2 x i64> <i64 9223372036854775807, i64 0>, <i64 1, i64 0>
  %e = extractelement <2 x i64> %v, i64 0
  ret i64 %e
}
"#;
    let rep_1c = validate_program_lowering_with_opts(&zero_prog, add_nsw_poison_ir, true).unwrap();
    assert!(
        !rep_1c.ok && rep_1c.proved == 0 && rep_1c.failed == 1,
        "R16 P1-1: extracting overflowing `add nsw` lane 0 MUST fail closed: {:?}",
        rep_1c
    );
    // Unused poison lane 0 when extracting defined lane 1 IS valid per LLVM poison semantics (R17 P2-1)!
    let add_nsw_unused_poison_ir = add_nsw_poison_ir.replace("i64 0\n  ret", "i64 1\n  ret");
    let rep_1c_unused =
        validate_program_lowering_with_opts(&zero_prog, &add_nsw_unused_poison_ir, true).unwrap();
    assert!(
        rep_1c_unused.ok && rep_1c_unused.proved == 1,
        "R17 P2-1: extracting non-overflowing lane 1 when unused lane 0 overflows `add nsw` MUST prove: {:?}",
        rep_1c_unused
    );

    // Positive control: genuinely exact `sdiv exact` (4 / 2 == 2, 6 / 2 == 3) proves cleanly!
    let five_prog = taut_syntax::parse("pub pure fn ret_five() Int { 5 }\n").unwrap();
    let sdiv_exact_ok_ir = r#"
define i64 @taut_fn_ret_five() {
entry:
  %v = sdiv exact <2 x i64> <i64 4, i64 6>, <i64 2, i64 2>
  %s = call i64 @llvm.vector.reduce.add.v2i64(<2 x i64> %v)
  ret i64 %s
}
"#;
    let rep_1ok = validate_program_lowering_with_opts(&five_prog, sdiv_exact_ok_ir, true).unwrap();
    assert!(
        rep_1ok.ok && rep_1ok.proved == 1,
        "R16 P1-1 positive control (`sdiv exact` 4/2 + 6/2 == 5) must prove: {:?}",
        rep_1ok
    );

    // -------------------------------------------------------------------------
    // P1-2: Indirect call through data global `@taut_rc_inc = global i64 0` MUST NOT
    //       resolve to the runtime identity handler — MUST require verified fn in `llvm_fns`!
    // -------------------------------------------------------------------------
    let data_global_call_ir = r#"
@taut_rc_inc = global i64 0
define i64 @taut_fn_ret_zero() {
entry:
  %p = ptrtoint ptr @taut_rc_inc to i64
  %fp = inttoptr i64 %p to ptr
  %r = call i64 %fp(i64 0)
  ret i64 %r
}
"#;
    let rep_2 = validate_program_lowering_with_opts(&zero_prog, data_global_call_ir, true).unwrap();
    assert!(
        !rep_2.ok && rep_2.proved == 0 && rep_2.failed == 1,
        "R16 P1-2: indirect call via data global `@taut_rc_inc` MUST fail closed: {:?}",
        rep_2
    );

    // -------------------------------------------------------------------------
    // P1-3: Escaping synthetic `ptrtoint` addresses (`ret i64 ptrtoint (ptr @A to i64)` vs `@B`,
    //       XOR-obfuscated `ptrtoint`, arithmetic-to-zero `add %p, 4096`, and callee-smuggled `ptrtoint`)
    //       MUST fail closed, NEVER falsely certify Pre == Post or fold synthetic handle values!
    // -------------------------------------------------------------------------
    let pre_a_ir = r#"
@A = global i64 1
define i64 @taut_fn_ret_zero() {
entry:
  ret i64 ptrtoint (ptr @A to i64)
}
"#;
    let post_b_ir = r#"
@B = global i64 2
define i64 @taut_fn_ret_zero() {
entry:
  ret i64 ptrtoint (ptr @B to i64)
}
"#;
    let rep_3a = validate_post_opt_ir(&zero_prog, pre_a_ir, post_b_ir, "O2", "test").unwrap();
    assert!(
        !rep_3a.ok && rep_3a.failed >= 1 && rep_3a.proved_pre_vs_post_opt == 0,
        "R16 P1-3: `ret ptrtoint @A` vs `ret ptrtoint @B` MUST fail closed: {:?}",
        rep_3a
    );

    let pre_xor_ir = r#"
@A = global i64 1
define i64 @taut_fn_ret_zero() {
entry:
  %p = ptrtoint ptr @A to i64
  %x = xor i64 %p, 123
  ret i64 %x
}
"#;
    let post_xor_ir = r#"
@B = global i64 2
define i64 @taut_fn_ret_zero() {
entry:
  %p = ptrtoint ptr @B to i64
  %x = xor i64 %p, 123
  ret i64 %x
}
"#;
    let rep_3b = validate_post_opt_ir(&zero_prog, pre_xor_ir, post_xor_ir, "O2", "test").unwrap();
    assert!(
        !rep_3b.ok && rep_3b.failed >= 1 && rep_3b.proved_pre_vs_post_opt == 0,
        "R16 P1-3: `ret (ptrtoint @A ^ 123)` vs `@B` MUST fail closed: {:?}",
        rep_3b
    );

    let p2i_arith_cmp_ir = r#"
@A = global i64 1
define i64 @taut_fn_ret_one() {
entry:
  %p = ptrtoint ptr @A to i64
  %y = add i64 %p, 4096
  %c = icmp eq i64 %y, 0
  %r = zext i1 %c to i64
  ret i64 %r
}
"#;
    let rep_3c = validate_program_lowering_with_opts(&one_prog, p2i_arith_cmp_ir, true).unwrap();
    assert!(
        !rep_3c.ok && rep_3c.proved == 0 && rep_3c.failed == 1,
        "R16 P1-3: `icmp eq (add (ptrtoint @A), 4096), 0` MUST fail closed (never fold synthetic -4096): {:?}",
        rep_3c
    );

    let p2i_callee_smuggle_ir = r#"
@A = global i64 1
define internal i64 @taut_fn_id_p2i(i64 %x) {
entry:
  ret i64 %x
}
define i64 @taut_fn_ret_zero() {
entry:
  %p = ptrtoint ptr @A to i64
  %y = add i64 %p, 4096
  %r = call i64 @taut_fn_id_p2i(i64 %y)
  ret i64 %r
}
"#;
    let rep_3d =
        validate_program_lowering_with_opts(&zero_prog, p2i_callee_smuggle_ir, true).unwrap();
    assert!(
        !rep_3d.ok && rep_3d.proved == 0 && rep_3d.failed == 1,
        "R16 P1-3: callee-smuggled `add (ptrtoint @A), 4096` MUST stay tainted and fail closed at `ret`: {:?}",
        rep_3d
    );

    // -------------------------------------------------------------------------
    // P1-4: Inherent method `Foo.bar` MUST resolve authoritatively to `@taut_fn___m__Foo__bar`,
    //       NEVER falling back to unrelated free function `@taut_fn_Foo_bar`!
    // -------------------------------------------------------------------------
    let method_collide_src = r#"
pub record Foo { v Int }
impl Foo {
    pub pure fn bar(x Int) Int { x + 1 }
}
pub pure fn Foo_bar(x Int) Int { x + 1 }
"#;
    let method_collide_prog = taut_syntax::parse(method_collide_src).unwrap();
    // Case 4a: IR defines ONLY `@taut_fn_Foo_bar` (omitting `@taut_fn___m__Foo__bar`!):
    let missing_method_ir = r#"
define i64 @taut_fn_Foo_bar(i64 %x) {
entry:
  %r = add i64 %x, 1
  ret i64 %r
}
"#;
    let rep_4a =
        validate_program_lowering_with_opts(&method_collide_prog, missing_method_ir, false).unwrap();
    assert!(
        !rep_4a.ok && rep_4a.failed >= 1,
        "R16 P1-4a: missing `@taut_fn___m__Foo__bar` MUST NOT silently validate against `@taut_fn_Foo_bar`: {:?}",
        rep_4a
    );
    // Case 4b: IR defines BOTH `@taut_fn_Foo_bar` (correct `x + 1`) AND buggy `@taut_fn___m__Foo__bar` (`x + 99`):
    let wrong_method_ir = r#"
define i64 @taut_fn_Foo_bar(i64 %x) {
entry:
  %r = add i64 %x, 1
  ret i64 %r
}
define i64 @taut_fn___m__Foo__bar(i64 %x) {
entry:
  %r = add i64 %x, 99
  ret i64 %r
}
"#;
    let rep_4b =
        validate_program_lowering_with_opts(&method_collide_prog, wrong_method_ir, false).unwrap();
    assert!(
        !rep_4b.ok
            && rep_4b.failed == 1
            && rep_4b
                .functions
                .iter()
                .any(|f| f.fn_name == "Foo.bar" && matches!(f.status, TvStatus::Mismatch { .. })),
        "R16 P1-4b: `Foo.bar` MUST bind authoritatively to `@taut_fn___m__Foo__bar` and catch its `x + 99` bug: {:?}",
        rep_4b
    );

    // -------------------------------------------------------------------------
    // P1-5: `BvExpr::simplify` oversized shift constant folding MUST match SMT-LIB2 BV64
    //       semantics (`bvshl(1, 64) == 0`, NEVER `1` via `& 63`!).
    // -------------------------------------------------------------------------
    assert_eq!(
        BvExpr::Bin("bvshl", Box::new(BvExpr::Const(1)), Box::new(BvExpr::Const(64))).simplify(),
        BvExpr::Const(0),
        "R16 P1-5: bvshl(1, 64) MUST fold to 0 per SMT-LIB2 BV64"
    );
    assert_eq!(
        BvExpr::Bin("bvlshr", Box::new(BvExpr::Const(-1)), Box::new(BvExpr::Const(64))).simplify(),
        BvExpr::Const(0),
        "R16 P1-5: bvlshr(-1, 64) MUST fold to 0 per SMT-LIB2 BV64"
    );
    assert_eq!(
        BvExpr::Bin("bvashr", Box::new(BvExpr::Const(-5)), Box::new(BvExpr::Const(64))).simplify(),
        BvExpr::Const(-1),
        "R16 P1-5: bvashr(-5, 64) MUST fold to -1 per SMT-LIB2 BV64"
    );
    assert_eq!(
        BvExpr::Bin("bvashr", Box::new(BvExpr::Const(5)), Box::new(BvExpr::Const(64))).simplify(),
        BvExpr::Const(0),
        "R16 P1-5: bvashr(5, 64) MUST fold to 0 per SMT-LIB2 BV64"
    );
}

#[test]
fn tv_bvexpr_simplify_shifts_match_z3_exact_bv64_semantics() {
    // Formal Z3 self-check on the TV simplifier itself: across ALL 3 BV64 shift operations,
    // 7 representative operands, and 6 boundary shift widths (0, 1, 63, 64, 65, -1 -> 126 total cases),
    // `BvExpr::simplify()` MUST match Z3's exact SMT-LIB2 `QF_BV` shift semantics bit-for-bit!
    let operands: [i64; 7] = [0, 1, -1, 5, -5, i64::MIN, i64::MAX];
    let shift_amounts: [i64; 6] = [0, 1, 63, 64, 65, -1];
    for op in ["bvshl", "bvlshr", "bvashr"] {
        let mut conj = BvExpr::Const(1);
        for &a in &operands {
            for &b in &shift_amounts {
                let raw = BvExpr::Bin(op, Box::new(BvExpr::Const(a)), Box::new(BvExpr::Const(b)));
                let folded = raw.clone().simplify();
                assert!(
                    matches!(folded, BvExpr::Const(_)),
                    "constant `{op}({a}, {b})` should fold to Const, got {:?}",
                    folded
                );
                let eq = BvExpr::Cmp("eq", Box::new(raw), Box::new(folded));
                conj = BvExpr::Bin("bvand", Box::new(conj), Box::new(eq));
            }
        }
        let status = check_bv64_equivalence(0, &conj, &BvExpr::Const(1))
            .expect("Z3 shift simplifier self-check failed to run");
        assert!(
            matches!(status, TvStatus::ProvedEquivalent),
            "TV simplifier `{op}` disagreed with Z3 exact BV64 semantics on boundary shifts: {:?}",
            status
        );
    }
}
