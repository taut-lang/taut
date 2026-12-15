use super::llvm_ir_parse::{canon_llvm_global_sym, parse_all_llvm_fns};
use super::*;

#[test]
fn tv_round18_blocks_all_codex_r17_part_b1_and_b2_findings() {
    let zero_prog = taut_syntax::parse("pub pure fn ret_zero() Int { 0 }\n").unwrap();
    let one_prog = taut_syntax::parse("pub pure fn ret_one() Int { 1 }\n").unwrap();
    let three_prog = taut_syntax::parse("pub pure fn ret_three() Int { 3 }\n").unwrap();

    // -------------------------------------------------------------------------
    // Part B1 P2-1: Per-lane lazy poison semantics vs eager immediate UB
    // -------------------------------------------------------------------------
    // 1a. Exact Codex counterexample: unused `add nuw` overflow in lane 1 MUST NOT falsely reject
    //     extracting defined lane 0 (`1 + 2 == 3`)!
    let add_nuw_unused_lane1_ir = r#"
define i64 @taut_fn_ret_three() {
entry:
  %v = add nuw <2 x i64> <i64 1, i64 -1>, <i64 2, i64 1>
  %r = extractelement <2 x i64> %v, i32 0
  ret i64 %r
}
"#;
    let rep_b1_1a =
        validate_program_lowering_with_opts(&three_prog, add_nuw_unused_lane1_ir, true).unwrap();
    assert!(
        rep_b1_1a.ok && rep_b1_1a.proved == 1,
        "R17 B1 P2-1a: unused `add nuw` poison lane 1 must NOT falsely reject extracting lane 0 (== 3): {:?}",
        rep_b1_1a
    );
    // 1b. Extracting the overflowing lane 1 MUST fail closed!
    let add_nuw_used_lane1_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %v = add nuw <2 x i64> <i64 1, i64 -1>, <i64 2, i64 1>
  %r = extractelement <2 x i64> %v, i32 1
  ret i64 %r
}
"#;
    let rep_b1_1b =
        validate_program_lowering_with_opts(&zero_prog, add_nuw_used_lane1_ir, true).unwrap();
    assert!(
        !rep_b1_1b.ok && rep_b1_1b.proved == 0 && rep_b1_1b.failed == 1,
        "R17 B1 P2-1b: extracting overflowing `add nuw` lane 1 MUST fail closed: {:?}",
        rep_b1_1b
    );
    // 1c. Immediate UB (`sdiv` by 0 in lane 0) MUST STILL fail closed even if only lane 1 is extracted!
    let sdiv_ub_unused_lane0_ir = r#"
define i64 @taut_fn_ret_three() {
entry:
  %v = sdiv <2 x i64> <i64 1, i64 6>, <i64 0, i64 2>
  %r = extractelement <2 x i64> %v, i32 1
  ret i64 %r
}
"#;
    let rep_b1_1c =
        validate_program_lowering_with_opts(&three_prog, sdiv_ub_unused_lane0_ir, true).unwrap();
    assert!(
        !rep_b1_1c.ok && rep_b1_1c.proved == 0 && rep_b1_1c.failed == 1,
        "R17 B1 P2-1c: `sdiv` by 0 in lane 0 is immediate UB and MUST fail closed even when reading lane 1: {:?}",
        rep_b1_1c
    );

    // -------------------------------------------------------------------------
    // Part B1 P2-2: Qualified inherent method resolution (`rsplit_once('.')`)
    // -------------------------------------------------------------------------
    assert_eq!(resolve_llvm_fn_sym("Foo.bar"), "taut_fn___m__Foo__bar");
    assert_eq!(
        resolve_llvm_fn_sym("pkg.Foo.bar"),
        "taut_fn___m__pkg__Foo__bar"
    );
    assert_ne!(
        resolve_llvm_fn_sym("pkg.Foo.bar"),
        resolve_llvm_fn_sym("pkg.Foo_bar")
    );

    // -------------------------------------------------------------------------
    // Part B2 #1: `define` header with `prefix ptr @taut_fn_data personality ptr @"p()"`
    //             MUST NOT register data global `@taut_fn_data` as a callable function!
    // -------------------------------------------------------------------------
    let prefix_spoof_ir = r#"
@taut_fn_data = global i64 0
declare i32 @"p()"(...)

define i64 @other() prefix ptr @taut_fn_data personality ptr @"p()" {
entry:
  ret i64 0
}

define i64 @taut_fn_ret_zero() {
entry:
  %p = ptrtoint ptr @taut_fn_data to i64
  %fp = inttoptr i64 %p to ptr
  %r = call i64 %fp()
  ret i64 %r
}
"#;
    let parsed_fns = parse_all_llvm_fns(prefix_spoof_ir);
    assert!(
        !parsed_fns.contains_key("taut_fn_data"),
        "R17 B2 #1: data global `@taut_fn_data` in `prefix ptr` MUST NOT be registered in `parse_all_llvm_fns`: {:?}",
        parsed_fns.keys().collect::<Vec<_>>()
    );
    let rep_b2_1 =
        validate_program_lowering_with_opts(&zero_prog, prefix_spoof_ir, true).unwrap();
    assert!(
        !rep_b2_1.ok && rep_b2_1.proved == 0 && rep_b2_1.failed == 1,
        "R17 B2 #1: indirect call through data global `@taut_fn_data` MUST fail closed: {:?}",
        rep_b2_1
    );

    // -------------------------------------------------------------------------
    // Part B2 #2: Arithmetic forging another global's synthetic address (`H_A - 2^32 == H_B`)
    //             MUST fail closed in BOTH `icmp` AND `inttoptr`!
    // -------------------------------------------------------------------------
    let forge_icmp_ir = r#"
@A = global i64 1
@B = global i64 2

define i64 @taut_fn_ret_one() {
entry:
  %s = alloca i64, align 8
  %a = ptrtoint ptr @A to i64
  %b = ptrtoint ptr @B to i64
  %d = sub i64 %a, 4294967296
  store i64 %d, ptr %s, align 8
  %x = load i64, ptr %s, align 8
  %r = icmp eq i64 %x, %b
  %z = zext i1 %r to i64
  ret i64 %z
}
"#;
    let rep_b2_2a =
        validate_program_lowering_with_opts(&one_prog, forge_icmp_ir, true).unwrap();
    assert!(
        !rep_b2_2a.ok && rep_b2_2a.proved == 0 && rep_b2_2a.failed == 1,
        "R17 B2 #2a: `sub %a, 2^32` numerically equal to `H_B` MUST fail closed in `icmp`: {:?}",
        rep_b2_2a
    );

    let forge_inttoptr_arith_ir = r#"
@A = global i64 1
@B = constant [1 x i64] [i64 1]

define i64 @taut_fn_ret_one() {
entry:
  %a = ptrtoint ptr @A to i64
  %b = ptrtoint ptr @B to i64
  %d = sub i64 %a, 4294967296
  %p = inttoptr i64 %d to ptr
  %v = load i64, ptr %p, align 8
  ret i64 %v
}
"#;
    let rep_b2_2b =
        validate_program_lowering_with_opts(&one_prog, forge_inttoptr_arith_ir, true).unwrap();
    assert!(
        !rep_b2_2b.ok && rep_b2_2b.proved == 0 && rep_b2_2b.failed == 1,
        "R17 B2 #2b: `inttoptr (sub %a, 2^32)` forging `@B` MUST fail closed: {:?}",
        rep_b2_2b
    );

    let forge_inttoptr_raw_int_ir = r#"
@A = global i64 1
@B = global i64 1

define i64 @taut_fn_ret_one() {
entry:
  %s = alloca i64, align 8
  %a = ptrtoint ptr @A to i64
  %b = ptrtoint ptr @B to i64
  store i64 -6917529031936049152, ptr %s, align 8
  %raw = load i64, ptr %s, align 8
  %p = inttoptr i64 %raw to ptr
  store i64 1, ptr %p, align 8
  %v = load i64, ptr @B, align 8
  ret i64 %v
}
"#;
    let rep_b2_2c =
        validate_program_lowering_with_opts(&one_prog, forge_inttoptr_raw_int_ir, true).unwrap();
    assert!(
        !rep_b2_2c.ok && rep_b2_2c.proved == 0 && rep_b2_2c.failed == 1,
        "R17 B2 #2c: raw non-provenance integer matching `H_B` MUST fail closed in `inttoptr`: {:?}",
        rep_b2_2c
    );

    // -------------------------------------------------------------------------
    // Part B2 #3: Numbered global `@0` vs quoted named global `@"0"` MUST stay distinct!
    // -------------------------------------------------------------------------
    assert_ne!(
        canon_llvm_global_sym("@0"),
        canon_llvm_global_sym("@\"0\"")
    );
    assert_eq!(
        canon_llvm_global_sym("@\"0\""),
        canon_llvm_global_sym("@\"\\30\"")
    );
    let numbered_vs_quoted_globals_ir = r#"
@0 = internal global i64 1
@"0" = internal global i64 2

define i64 @taut_fn_ret_zero() {
entry:
  %a = ptrtoint ptr @0 to i64
  %b = ptrtoint ptr @"0" to i64
  %eq = icmp eq i64 %a, %b
  %z = zext i1 %eq to i64
  ret i64 %z
}
"#;
    let rep_b2_3_ok =
        validate_program_lowering_with_opts(&zero_prog, numbered_vs_quoted_globals_ir, true)
            .unwrap();
    assert!(
        rep_b2_3_ok.ok && rep_b2_3_ok.proved == 1,
        "R17 B2 #3: `icmp eq (ptrtoint @0), (ptrtoint @\"0\")` MUST prove equal to 0 (false): {:?}",
        rep_b2_3_ok
    );
    let rep_b2_3_bad = validate_program_lowering_with_opts(
        &one_prog,
        &numbered_vs_quoted_globals_ir.replace("@taut_fn_ret_zero", "@taut_fn_ret_one"),
        true,
    )
    .unwrap();
    assert!(
        !rep_b2_3_bad.ok && rep_b2_3_bad.proved == 0 && rep_b2_3_bad.failed == 1,
        "R17 B2 #3: `@0` and `@\"0\"` MUST NOT collide and falsely prove equal to 1: {:?}",
        rep_b2_3_bad
    );

    // -------------------------------------------------------------------------
    // Part B2 #4: Derived `ptrtoint` stored in heap list/slot/record MUST preserve provenance
    //             across `__tn_list_get`, `__tn_slot_get`, `__tn_record_get` and fail at `ret`!
    // -------------------------------------------------------------------------
    let list_smuggle_p2i_ir = r#"
@A = global i64 1

define i64 @taut_fn_ret_zero() {
entry:
  %a = ptrtoint ptr @A to i64
  %d = add i64 %a, 6917529027641081856
  %l = call i64 @__tn_list_filled(i64 1, i64 %d)
  %v = call i64 @__tn_list_get(i64 %l, i64 0)
  ret i64 %v
}
"#;
    let rep_b2_4a =
        validate_program_lowering_with_opts(&zero_prog, list_smuggle_p2i_ir, true).unwrap();
    assert!(
        !rep_b2_4a.ok && rep_b2_4a.proved == 0 && rep_b2_4a.failed == 1,
        "R17 B2 #4a: derived `ptrtoint` read via `__tn_list_get` MUST stay tainted and fail at `ret`: {:?}",
        rep_b2_4a
    );

    let slot_smuggle_p2i_ir = r#"
@A = global i64 1

define i64 @taut_fn_ret_zero() {
entry:
  %a = ptrtoint ptr @A to i64
  %d = add i64 %a, 6917529027641081856
  %h = call i64 @taut_rc_alloc(i64 1, i64 1)
  call void @__tn_slot_set_prim(i64 %h, i64 0, i64 %d)
  %v = call i64 @__tn_slot_get(i64 %h, i64 0)
  ret i64 %v
}
"#;
    let rep_b2_4b =
        validate_program_lowering_with_opts(&zero_prog, slot_smuggle_p2i_ir, true).unwrap();
    assert!(
        !rep_b2_4b.ok && rep_b2_4b.proved == 0 && rep_b2_4b.failed == 1,
        "R17 B2 #4b: derived `ptrtoint` read via `__tn_slot_get` MUST stay tainted and fail at `ret`: {:?}",
        rep_b2_4b
    );

    // -------------------------------------------------------------------------
    // Part B2 #5: Control flow (`switch` and `br i1`) on `ptrtoint` values MUST fail closed!
    // -------------------------------------------------------------------------
    let switch_p2i_ir = r#"
@A = global i64 1

define i64 @taut_fn_ret_one() {
entry:
  %a = ptrtoint ptr @A to i64
  switch i64 %a, label %def [
    i64 -6917529027641081856, label %hit
  ]
hit:
  ret i64 1
def:
  ret i64 0
}
"#;
    let rep_b2_5a =
        validate_program_lowering_with_opts(&one_prog, switch_p2i_ir, true).unwrap();
    assert!(
        !rep_b2_5a.ok && rep_b2_5a.proved == 0 && rep_b2_5a.failed == 1,
        "R17 B2 #5a: `switch` on synthetic `ptrtoint` value MUST fail closed: {:?}",
        rep_b2_5a
    );

    let br_trunc_p2i_ir = r#"
@A = global i64 1

define i64 @taut_fn_ret_zero() {
entry:
  %a = ptrtoint ptr @A to i64
  %t = trunc i64 %a to i1
  br i1 %t, label %t_blk, label %f_blk
t_blk:
  ret i64 1
f_blk:
  ret i64 0
}
"#;
    let rep_b2_5b =
        validate_program_lowering_with_opts(&zero_prog, br_trunc_p2i_ir, true).unwrap();
    assert!(
        !rep_b2_5b.ok && rep_b2_5b.proved == 0 && rep_b2_5b.failed == 1,
        "R17 B2 #5b: `br i1` on truncated `ptrtoint` value MUST fail closed: {:?}",
        rep_b2_5b
    );

    // Positive control: portable `icmp ne (ptrtoint @A), 0` feeding `br i1` proves cleanly!
    let br_portable_p2i_ir = r#"
@A = global i64 1

define i64 @taut_fn_ret_one() {
entry:
  %a = ptrtoint ptr @A to i64
  %c = icmp ne i64 %a, 0
  br i1 %c, label %t_blk, label %f_blk
t_blk:
  ret i64 1
f_blk:
  ret i64 0
}
"#;
    let rep_b2_5c =
        validate_program_lowering_with_opts(&one_prog, br_portable_p2i_ir, true).unwrap();
    assert!(
        rep_b2_5c.ok && rep_b2_5c.proved == 1,
        "R17 B2 #5c positive control (`br i1 (icmp ne (ptrtoint @A), 0)`) must prove: {:?}",
        rep_b2_5c
    );

    // -------------------------------------------------------------------------
    // Part B2 #6: Resolved `null` from `phi ptr` MUST evaluate `ptrtoint` to `0` (NOT nonzero handle)!
    // -------------------------------------------------------------------------
    let phi_null_ptrtoint_ir = r#"
define i64 @taut_fn_ret_one() {
entry:
  br label %join
join:
  %p = phi ptr [ null, %entry ]
  %v = ptrtoint ptr %p to i64
  %r = icmp eq i64 %v, 0
  %z = zext i1 %r to i64
  ret i64 %z
}
"#;
    let rep_b2_6_ok =
        validate_program_lowering_with_opts(&one_prog, phi_null_ptrtoint_ir, true).unwrap();
    assert!(
        rep_b2_6_ok.ok && rep_b2_6_ok.proved == 1,
        "R17 B2 #6: `phi ptr [ null, %entry ] -> ptrtoint == 0` MUST prove equal to 1: {:?}",
        rep_b2_6_ok
    );
    let rep_b2_6_bad = validate_program_lowering_with_opts(
        &zero_prog,
        &phi_null_ptrtoint_ir.replace("@taut_fn_ret_one", "@taut_fn_ret_zero"),
        true,
    )
    .unwrap();
    assert!(
        !rep_b2_6_bad.ok && rep_b2_6_bad.proved == 0 && rep_b2_6_bad.failed == 1,
        "R17 B2 #6: `phi ptr [ null ] -> ptrtoint == 0` MUST NOT prove equal to 0: {:?}",
        rep_b2_6_bad
    );
}

#[test]
fn tv_round19_blocks_all_codex_r18_part_b1_and_b2_findings() {
    let one_prog = taut_syntax::parse("pub pure fn ret_one() Int { 1 }\n").unwrap();
    let zero_prog = taut_syntax::parse("pub pure fn ret_zero() Int { 0 }\n").unwrap();
    let id_prog = taut_syntax::parse("pub pure fn id_x(x Int) Int { x }\n").unwrap();
    let six_prog = taut_syntax::parse("pub pure fn ret_six() Int { 6 }\n").unwrap();

    // -------------------------------------------------------------------------
    // Part B1 P1: Conditional poison dividend (`or disjoint %x, 1`) divided by `-1` in `sdiv`
    //             is IMMEDIATE UB even when the lane is unused (`divisor != -1 || la_def`)!
    // -------------------------------------------------------------------------
    let cond_poison_sdiv_neg1_ir = r#"
define i64 @taut_fn_id_x(i64 %arg_0) {
entry:
  %v0 = insertelement <2 x i64> poison, i64 %arg_0, i64 0
  %v1 = insertelement <2 x i64> %v0, i64 %arg_0, i64 1
  %disj = or disjoint <2 x i64> %v1, <i64 1, i64 0>
  %q = sdiv <2 x i64> %disj, <i64 -1, i64 1>
  %e = extractelement <2 x i64> %q, i64 1
  ret i64 %e
}
"#;
    let rep_b1_p1_bad =
        validate_program_lowering_with_opts(&id_prog, cond_poison_sdiv_neg1_ir, true).unwrap();
    assert!(
        !rep_b1_p1_bad.ok && rep_b1_p1_bad.proved == 0 && rep_b1_p1_bad.failed == 1,
        "R18 B1 P1: unused `sdiv` with conditional poison dividend (`or disjoint %x, 1`) and divisor `-1` MUST fail closed: {:?}",
        rep_b1_p1_bad
    );
    // Positive control: dividing the exact same conditional poison lane by `2` (never `-1` or `0`)
    // and extracting ONLY defined lane 1 is well-defined per LLVM poison semantics!
    let cond_poison_sdiv_pos_ir = cond_poison_sdiv_neg1_ir.replace("<i64 -1, i64 1>", "<i64 2, i64 1>");
    let rep_b1_p1_ok =
        validate_program_lowering_with_opts(&id_prog, &cond_poison_sdiv_pos_ir, true).unwrap();
    assert!(
        rep_b1_p1_ok.ok && rep_b1_p1_ok.proved == 1,
        "R18 B1 P1 positive control (`sdiv` conditional poison dividend by `2`, unused lane 0) must prove: {:?}",
        rep_b1_p1_ok
    );

    // -------------------------------------------------------------------------
    // Part B1 P2: Constant-poison dividend (`add nsw INT_MAX, 1`) in `udiv` by `1` propagates
    //             lazily as poison (no false rejection when unused), while `sdiv` by `-1` or
    //             extracting the poisoned lane MUST fail closed!
    // -------------------------------------------------------------------------
    let const_poison_udiv_ok_ir = r#"
define i64 @taut_fn_ret_six() {
entry:
  %ov = add nsw <2 x i64> <i64 9223372036854775807, i64 10>, <i64 1, i64 2>
  %q = udiv <2 x i64> %ov, <i64 1, i64 2>
  %e = extractelement <2 x i64> %q, i64 1
  ret i64 %e
}
"#;
    let rep_b1_p2_ok =
        validate_program_lowering_with_opts(&six_prog, const_poison_udiv_ok_ir, true).unwrap();
    assert!(
        rep_b1_p2_ok.ok && rep_b1_p2_ok.proved == 1,
        "R18 B1 P2: unused constant-poison dividend in `udiv` by `1` MUST propagate lazily and prove: {:?}",
        rep_b1_p2_ok
    );
    let const_poison_sdiv_neg1_bad_ir = const_poison_udiv_ok_ir
        .replace("udiv <2 x i64> %ov, <i64 1, i64 2>", "sdiv <2 x i64> %ov, <i64 -1, i64 2>");
    let rep_b1_p2_bad1 =
        validate_program_lowering_with_opts(&six_prog, &const_poison_sdiv_neg1_bad_ir, true).unwrap();
    assert!(
        !rep_b1_p2_bad1.ok && rep_b1_p2_bad1.failed == 1,
        "R18 B1 P2: constant-poison dividend in `sdiv` by `-1` MUST fail closed (immediate UB): {:?}",
        rep_b1_p2_bad1
    );
    let const_poison_udiv_extract_bad_ir =
        const_poison_udiv_ok_ir.replace("extractelement <2 x i64> %q, i64 1", "extractelement <2 x i64> %q, i64 0");
    let rep_b1_p2_bad2 =
        validate_program_lowering_with_opts(&six_prog, &const_poison_udiv_extract_bad_ir, true).unwrap();
    assert!(
        !rep_b1_p2_bad2.ok && rep_b1_p2_bad2.failed == 1,
        "R18 B1 P2: extracting poisoned lane 0 after `udiv` MUST fail closed: {:?}",
        rep_b1_p2_bad2
    );

    // -------------------------------------------------------------------------
    // Part B2 P1-1: Raw frozen integer matching interior offset of `@A` (or `$heap_` alloc)
    //               MUST fail closed in `inttoptr` (never forge interior pointers)!
    // -------------------------------------------------------------------------
    let p1_1_global_interior_ir = r#"
@A = global [2 x i64] zeroinitializer

define i64 @taut_fn_ret_one() {
entry:
  %a = ptrtoint ptr @A to i64
  %raw = freeze i64 -6917529027641081848
  %p = inttoptr i64 %raw to ptr
  %q = getelementptr i64, ptr @A, i64 1
  %eq = icmp eq ptr %p, %q
  %r = zext i1 %eq to i64
  ret i64 %r
}
"#;
    let rep_p1_1a =
        validate_program_lowering_with_opts(&one_prog, p1_1_global_interior_ir, true).unwrap();
    assert!(
        !rep_p1_1a.ok && rep_p1_1a.proved == 0 && rep_p1_1a.failed == 1,
        "R18 B2 P1-1a: raw frozen integer forging interior pointer of `@A` MUST fail closed: {:?}",
        rep_p1_1a
    );
    let p1_1_heap_interior_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %h = call i64 @taut_rc_alloc(i64 1, i64 2)
  %raw = freeze i64 -6917529027641081848
  %p = inttoptr i64 %raw to ptr
  %v = load i64, ptr %p, align 8
  ret i64 %v
}
"#;
    let rep_p1_1b =
        validate_program_lowering_with_opts(&zero_prog, p1_1_heap_interior_ir, true).unwrap();
    assert!(
        !rep_p1_1b.ok && rep_p1_1b.proved == 0 && rep_p1_1b.failed == 1,
        "R18 B2 P1-1b: raw frozen integer forging interior pointer of `taut_rc_alloc` MUST fail closed: {:?}",
        rep_p1_1b
    );

    // -------------------------------------------------------------------------
    // Part B2 P1-2: Address-derived GEP index (`lshr (ptrtoint @A), 63`) MUST fail closed
    //               and NEVER constant-fold to `1`!
    // -------------------------------------------------------------------------
    let p1_2_gep_idx_ir = r#"
@A = global i64 0
@B = global [2 x i64] zeroinitializer

define i64 @taut_fn_ret_zero() {
entry:
  %a = ptrtoint ptr @A to i64
  %i = lshr i64 %a, 63
  %p = getelementptr i64, ptr @B, i64 %i
  %x = ptrtoint ptr %p to i64
  %b = ptrtoint ptr @B to i64
  %eq = icmp eq i64 %x, %b
  %r = zext i1 %eq to i64
  ret i64 %r
}
"#;
    let rep_p1_2 =
        validate_program_lowering_with_opts(&zero_prog, p1_2_gep_idx_ir, true).unwrap();
    assert!(
        !rep_p1_2.ok && rep_p1_2.proved == 0 && rep_p1_2.failed == 1,
        "R18 B2 P1-2: GEP index `lshr (ptrtoint @A), 63` MUST fail closed: {:?}",
        rep_p1_2
    );

    // -------------------------------------------------------------------------
    // Part B2 P1-3: Container metadata/indexing (`__tn_list_filled` len & `__tn_list_get` idx)
    //               derived from `ptrtoint` MUST fail closed!
    // -------------------------------------------------------------------------
    let p1_3_list_filled_ir = r#"
@A = global i64 0

define i64 @taut_fn_ret_one() {
entry:
  %a = ptrtoint ptr @A to i64
  %n = lshr i64 %a, 63
  %l = call i64 @__tn_list_filled(i64 %n, i64 0)
  %r = call i64 @__tn_rc_len(i64 %l)
  ret i64 %r
}
"#;
    let rep_p1_3a =
        validate_program_lowering_with_opts(&one_prog, p1_3_list_filled_ir, true).unwrap();
    assert!(
        !rep_p1_3a.ok && rep_p1_3a.proved == 0 && rep_p1_3a.failed == 1,
        "R18 B2 P1-3a: `__tn_list_filled` with `ptrtoint`-derived len MUST fail closed: {:?}",
        rep_p1_3a
    );
    let p1_3_list_get_idx_ir = r#"
@A = global i64 0

define i64 @taut_fn_ret_zero() {
entry:
  %a = ptrtoint ptr @A to i64
  %idx = lshr i64 %a, 63
  %l = call i64 @__tn_list_filled(i64 2, i64 0)
  %r = call i64 @__tn_list_get(i64 %l, i64 %idx)
  ret i64 %r
}
"#;
    let rep_p1_3b =
        validate_program_lowering_with_opts(&zero_prog, p1_3_list_get_idx_ir, true).unwrap();
    assert!(
        !rep_p1_3b.ok && rep_p1_3b.proved == 0 && rep_p1_3b.failed == 1,
        "R18 B2 P1-3b: `__tn_list_get` with `ptrtoint`-derived index MUST fail closed: {:?}",
        rep_p1_3b
    );

    // -------------------------------------------------------------------------
    // Part B2 P1-4: Overflow flag (field 1) of `uadd.with.overflow` on `ptrtoint` MUST carry
    //               `DERIVED` provenance and NEVER fold to `true`!
    // -------------------------------------------------------------------------
    let p1_4_ov_flag_ir = r#"
@A = global i64 0

define i64 @taut_fn_ret_one() {
entry:
  %a = ptrtoint ptr @A to i64
  %t = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %a, i64 -9223372036854775808)
  %c = extractvalue { i64, i1 } %t, 1
  br i1 %c, label %yes, label %no
yes:
  ret i64 1
no:
  ret i64 0
}
"#;
    let rep_p1_4 =
        validate_program_lowering_with_opts(&one_prog, p1_4_ov_flag_ir, true).unwrap();
    assert!(
        !rep_p1_4.ok && rep_p1_4.proved == 0 && rep_p1_4.failed == 1,
        "R18 B2 P1-4: `uadd.with.overflow` flag field 1 on `ptrtoint @A` MUST fail closed: {:?}",
        rep_p1_4
    );

    // -------------------------------------------------------------------------
    // Part B2 P1-5 & P1-6: Loop cutpoint `fcmp` on bitcast `ptrtoint` AND loop-carried
    //                      address-derived slot mutation MUST BOTH fail closed!
    // -------------------------------------------------------------------------
    let loop_prog = taut_syntax::parse(
        r#"
pub pure fn count_up(n Int) Int {
    var i = 0
    while i < n {
        i = i + 1
    }
    i
}
"#,
    )
    .unwrap();
    let p1_5_loop_clean_ir = r#"
define i64 @taut_fn_count_up(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_1 = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_1, align 8
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_1, align 8
  %nv = load i64, ptr %v_n_0, align 8
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %iv_b = load i64, ptr %v_i_1, align 8
  %nxt = add i64 %iv_b, 1
  store i64 %nxt, ptr %v_i_1, align 8
  br label %hdr
exit:
  %out = load i64, ptr %v_i_1, align 8
  ret i64 %out
}
"#;
    let rep_loop_clean =
        validate_program_lowering_with_opts(&loop_prog, p1_5_loop_clean_ir, false).unwrap();
    assert!(
        rep_loop_clean.ok && rep_loop_clean.proved == 1,
        "R18 B2 loop cutpoint baseline must prove before fault injection: {:?}",
        rep_loop_clean
    );

    let p1_5_loop_fcmp_ir = r#"
@A = global i64 0

define i64 @taut_fn_count_up(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_1 = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_1, align 8
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_1, align 8
  %nv = load i64, ptr %v_n_0, align 8
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %iv_b = load i64, ptr %v_i_1, align 8
  %a = ptrtoint ptr @A to i64
  %f = bitcast i64 %a to double
  %fc = fcmp olt double %f, 0.0
  br i1 %fc, label %yes, label %no
yes:
  %nxt = add i64 %iv_b, 1
  store i64 %nxt, ptr %v_i_1, align 8
  br label %hdr
no:
  store i64 999, ptr %v_i_1, align 8
  br label %hdr
exit:
  %out = load i64, ptr %v_i_1, align 8
  ret i64 %out
}
"#;
    let rep_p1_5 =
        validate_program_lowering_with_opts(&loop_prog, p1_5_loop_fcmp_ir, false).unwrap();
    assert!(
        !rep_p1_5.ok
            && rep_p1_5.proved == 0
            && rep_p1_5.failed == 1
            && matches!(
                &rep_p1_5.functions[0].status,
                TvStatus::Mismatch { counterexample }
                    if counterexample.contains("floating-point comparison on bitcast")
            ),
        "R18 B2 P1-5: loop cutpoint `fcmp` on bitcast `ptrtoint @A` MUST fail closed specifically on fcmp guard: {:?}",
        rep_p1_5
    );

    let p1_6_loop_carried_taint_ir = r#"
@A = global i64 0

define i64 @taut_fn_count_up(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_1 = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_1, align 8
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_1, align 8
  %nv = load i64, ptr %v_n_0, align 8
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %iv_b = load i64, ptr %v_i_1, align 8
  %a = ptrtoint ptr @A to i64
  %bit = lshr i64 %a, 63
  %nxt = add i64 %iv_b, %bit
  store i64 %nxt, ptr %v_i_1, align 8
  br label %hdr
exit:
  %out = load i64, ptr %v_i_1, align 8
  ret i64 %out
}
"#;
    let rep_p1_6 =
        validate_program_lowering_with_opts(&loop_prog, p1_6_loop_carried_taint_ir, false).unwrap();
    assert!(
        !rep_p1_6.ok
            && rep_p1_6.proved == 0
            && rep_p1_6.failed == 1
            && matches!(
                &rep_p1_6.functions[0].status,
                TvStatus::Mismatch { counterexample }
                    if counterexample.contains("address-tainted slot")
                        || counterexample.contains("SymAddr")
            ),
        "R18 B2 P1-6: loop induction storing `ptrtoint`-derived `%bit = lshr %a, 63` MUST fail closed: {:?}",
        rep_p1_6
    );
}
