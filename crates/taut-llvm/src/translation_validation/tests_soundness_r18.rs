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

#[test]
fn r20_part_b2_alias_weak_heap_handle_gep_cow_list_and_loop_regressions() {
    let zero_prog = taut_syntax::parse("pub pure fn ret_zero() Int { 0 }").expect("parse");
    let one_prog = taut_syntax::parse("pub pure fn ret_one() Int { 1 }").expect("parse");
    let ret99_prog = taut_syntax::parse("pub pure fn ret_99() Int { 99 }").expect("parse");
    let id_prog = taut_syntax::parse("pub pure fn id(x Int) Int { x }").expect("parse");
    let zero1_prog = taut_syntax::parse("pub pure fn ret_zero1(x Int) Int { 0 }").expect("parse");

    // 1. P0-1a: LLVM `alias` (`@a = internal alias i64, ptr @g`) MUST NOT be asserted distinct from `@g`!
    let alias_p2i_ir = r#"
@g = internal global i64 0
@a = internal alias i64, ptr @g

define i64 @taut_fn_ret_zero() {
entry:
  %x = ptrtoint ptr @a to i64
  %y = ptrtoint ptr @g to i64
  %eq = icmp eq i64 %x, %y
  %r = zext i1 %eq to i64
  ret i64 %r
}
"#;
    let rep_alias_p2i =
        validate_program_lowering_with_opts(&zero_prog, alias_p2i_ir, true).unwrap();
    assert!(
        !rep_alias_p2i.ok && rep_alias_p2i.failed == 1,
        "R19 B2a P0-1a: `ptrtoint @alias == ptrtoint @target` MUST NOT prove false: {:?}",
        rep_alias_p2i
    );

    let alias_ptr_ir = r#"
@g = internal global i64 0
@a = internal alias i64, ptr @g

define i64 @taut_fn_ret_zero() {
entry:
  %eq = icmp eq ptr @a, @g
  %r = zext i1 %eq to i64
  ret i64 %r
}
"#;
    let rep_alias_ptr =
        validate_program_lowering_with_opts(&zero_prog, alias_ptr_ir, true).unwrap();
    assert!(
        !rep_alias_ptr.ok && rep_alias_ptr.failed == 1,
        "R19 B2a P0-1a: `icmp eq ptr @alias, @target` MUST NOT prove false: {:?}",
        rep_alias_ptr
    );

    // 2. P0-1b: LLVM `extern_weak` (`@w = extern_weak global i64`) MAY be null (`0`)!
    let weak_p2i_ir = r#"
@w = extern_weak global i64

define i64 @taut_fn_ret_one() {
entry:
  %x = ptrtoint ptr @w to i64
  %ne = icmp ne i64 %x, 0
  %r = zext i1 %ne to i64
  ret i64 %r
}
"#;
    let rep_weak_p2i = validate_program_lowering_with_opts(&one_prog, weak_p2i_ir, true).unwrap();
    assert!(
        !rep_weak_p2i.ok && rep_weak_p2i.failed == 1,
        "R19 B2a P0-1b: `ptrtoint @extern_weak != 0` MUST NOT prove true: {:?}",
        rep_weak_p2i
    );

    let weak_ptr_ir = r#"
@w = extern_weak global i64

define i64 @taut_fn_ret_one() {
entry:
  %ne = icmp ne ptr @w, null
  %r = zext i1 %ne to i64
  ret i64 %r
}
"#;
    let rep_weak_ptr = validate_program_lowering_with_opts(&one_prog, weak_ptr_ir, true).unwrap();
    assert!(
        !rep_weak_ptr.ok && rep_weak_ptr.failed == 1,
        "R19 B2a P0-1b: `icmp ne ptr @extern_weak, null` MUST NOT prove true: {:?}",
        rep_weak_ptr
    );

    // 3. P0-1c: Zero-sized globals (`{}`) MAY share an address and MUST NOT get `distinct`!
    let zst_ir = r#"
@z1 = internal global {} zeroinitializer
@z2 = internal global {} zeroinitializer

define i64 @taut_fn_ret_zero() {
entry:
  %x = ptrtoint ptr @z1 to i64
  %y = ptrtoint ptr @z2 to i64
  %eq = icmp eq i64 %x, %y
  %r = zext i1 %eq to i64
  ret i64 %r
}
"#;
    let rep_zst = validate_program_lowering_with_opts(&zero_prog, zst_ir, true).unwrap();
    assert!(
        !rep_zst.ok && rep_zst.failed == 1,
        "R19 B2a P0-1c: zero-sized globals `@z1`, `@z2` MUST NOT prove distinct: {:?}",
        rep_zst
    );

    // 4. P0-2: Raw integer literal equal to `next_ptr_id` (`-6917529027641081856` = -0x6000_0000_0000_0000)
    //    or `+8` (`-6917529027641081848`) MUST NEVER forge a `$heap_` handle in `inttoptr` or `__tn_rc_tag`!
    let forge_inttoptr_ir = r#"
define i64 @taut_fn_ret_99() {
entry:
  %h = call i64 @taut_rc_alloc(i64 99, i64 2)
  %fake = add i64 0, -6917529027641081848
  %p = inttoptr i64 %fake to ptr
  %v = load i64, ptr %p, align 8
  ret i64 %v
}
"#;
    let rep_forge_p =
        validate_program_lowering_with_opts(&ret99_prog, forge_inttoptr_ir, true).unwrap();
    assert!(
        !rep_forge_p.ok && rep_forge_p.failed == 1,
        "R19 B2a P0-2a: raw integer `-6917529027641081848` MUST NOT forge `$heap_` in `inttoptr`: {:?}",
        rep_forge_p
    );

    let forge_tag_ir = r#"
define i64 @taut_fn_ret_99() {
entry:
  %h = call i64 @taut_rc_alloc(i64 99, i64 2)
  %fake = add i64 0, -6917529027641081856
  %t = call i64 @__tn_rc_tag(i64 %fake)
  ret i64 %t
}
"#;
    let rep_forge_t = validate_program_lowering_with_opts(&ret99_prog, forge_tag_ir, true).unwrap();
    assert!(
        !rep_forge_t.ok && rep_forge_t.proved == 0,
        "R19 B2a P0-2b: raw integer `-6917529027641081856` MUST NOT forge `$heap_` in `__tn_rc_tag`: {:?}",
        rep_forge_t
    );

    let authentic_heap_ir = r#"
define i64 @taut_fn_ret_99() {
entry:
  %h = call i64 @taut_rc_alloc(i64 7, i64 2)
  %d = add nuw i64 %h, 40
  %p = inttoptr i64 %d to ptr
  store i64 99, ptr %p, align 8
  %v = call i64 @__tn_slot_get(i64 %h, i64 0)
  ret i64 %v
}
"#;
    let rep_auth_heap =
        validate_program_lowering_with_opts(&ret99_prog, authentic_heap_ir, true).unwrap();
    assert!(
        rep_auth_heap.ok && rep_auth_heap.proved == 1,
        "R19 B2a P0-2c positive control: authentic `HeapHandle + 40` -> `inttoptr` -> `__tn_slot_get` must prove: {:?}",
        rep_auth_heap
    );

    // 5. P0-3: Huge GEP word offset `2^61` (`2305843009213693952`, wrapping `8 * 2^61 == 0 mod 2^64`)
    //    MUST fail closed (NEVER fold `%b == %p` to false)!
    let wrap_gep_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %b = alloca i64, align 8
  %p = getelementptr i64, ptr %b, i64 2305843009213693952
  %a = ptrtoint ptr %b to i64
  %c = ptrtoint ptr %p to i64
  %eq = icmp eq i64 %a, %c
  %r = zext i1 %eq to i64
  ret i64 %r
}
"#;
    let rep_wrap_gep = validate_program_lowering_with_opts(&zero_prog, wrap_gep_ir, true).unwrap();
    assert!(
        !rep_wrap_gep.ok && rep_wrap_gep.failed == 1,
        "R19 B2a P0-3: wrapping GEP offset `2^61` MUST fail closed: {:?}",
        rep_wrap_gep
    );

    // 6. P0-4: Nested array GEP `[2 x [2 x i64]]` with 3 indices MUST fail closed (NEVER discard `i64 1`)!
    let nested_gep_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %b = alloca [2 x [2 x i64]], align 8
  store i64 0, ptr %b, align 8
  %p = getelementptr [2 x [2 x i64]], ptr %b, i64 0, i64 0, i64 1
  store i64 7, ptr %p, align 8
  %v = load i64, ptr %b, align 8
  ret i64 %v
}
"#;
    let rep_nested_gep =
        validate_program_lowering_with_opts(&zero_prog, nested_gep_ir, true).unwrap();
    assert!(
        !rep_nested_gep.ok && rep_nested_gep.failed == 1,
        "R19 B2a P0-4: nested `[2 x [2 x i64]]` 3-index GEP MUST fail closed: {:?}",
        rep_nested_gep
    );

    // 7. P1-1: `__tn_rc_ensure_unique` MUST preserve symbolic header tag (never fabricate `0`)
    //    and MUST fail closed when header length is symbolic!
    let cow_sym_tag_ir = r#"
define i64 @taut_fn_ret_zero1(i64 %arg_0) {
entry:
  %h = call i64 @taut_rc_alloc(i64 7, i64 2)
  %tp_i = add nuw i64 %h, 8
  %tp = inttoptr i64 %tp_i to ptr
  store i64 %arg_0, ptr %tp, align 8
  %h2 = call i64 @__tn_rc_ensure_unique(i64 %h)
  %t = call i64 @__tn_rc_tag(i64 %h2)
  ret i64 %t
}
"#;
    let rep_cow_bad =
        validate_program_lowering_with_opts(&zero1_prog, cow_sym_tag_ir, true).unwrap();
    assert!(
        !rep_cow_bad.ok && rep_cow_bad.failed == 1,
        "R19 B2a P1-1a: `__tn_rc_ensure_unique` with symbolic tag MUST NOT fabricate 0: {:?}",
        rep_cow_bad
    );
    let cow_sym_tag_id_ir = cow_sym_tag_ir.replace("@taut_fn_ret_zero1", "@taut_fn_id");
    let rep_cow_id =
        validate_program_lowering_with_opts(&id_prog, &cow_sym_tag_id_ir, true).unwrap();
    assert!(
        rep_cow_id.ok && rep_cow_id.proved == 1,
        "R19 B2a P1-1b positive control: `__tn_rc_ensure_unique` must preserve symbolic tag `arg_0`: {:?}",
        rep_cow_id
    );

    let cow_sym_len_ir = r#"
define i64 @taut_fn_ret_zero1(i64 %arg_0) {
entry:
  %h = call i64 @taut_rc_alloc(i64 7, i64 2)
  %lp_i = add nuw i64 %h, 16
  %lp = inttoptr i64 %lp_i to ptr
  store i64 %arg_0, ptr %lp, align 8
  %h2 = call i64 @__tn_rc_ensure_unique(i64 %h)
  ret i64 0
}
"#;
    let rep_cow_len =
        validate_program_lowering_with_opts(&zero1_prog, cow_sym_len_ir, true).unwrap();
    assert!(
        !rep_cow_len.ok && rep_cow_len.failed == 1,
        "R19 B2a P1-1c: `__tn_rc_ensure_unique` with symbolic length MUST fail closed: {:?}",
        rep_cow_len
    );

    // 8. P1-2: Symbolic list indexing MUST NOT silently return `elems[len - 1]` for OOB indices!
    let sel_no_oob_prog = taut_syntax::parse(
        "pub pure fn sel(i Int) Int { if i == 0 { 10 } else { 20 } }",
    )
    .expect("parse");
    let sel_with_oob_prog = taut_syntax::parse(
        "pub pure fn sel(i Int) Int { if i == 0 { 10 } else if i == 1 { 20 } else { 0 } }",
    )
    .expect("parse");
    let sel_req_prog = taut_syntax::parse(
        "fn sel(i Int) Int requires i >= 0 && i < 2 { if i == 0 { 10 } else { 20 } }",
    )
    .expect("parse");

    let list_get_unchecked_ir = r#"
define i64 @taut_fn_sel(i64 %arg_0) {
entry:
  %l = call i64 @taut_rc_alloc(i64 3, i64 2)
  %d0 = add nuw i64 %l, 40
  %p0 = inttoptr i64 %d0 to ptr
  store i64 10, ptr %p0, align 8
  %d1 = add nuw i64 %l, 48
  %p1 = inttoptr i64 %d1 to ptr
  store i64 20, ptr %p1, align 8
  %v = call i64 @__tn_list_get_unchecked(i64 %l, i64 %arg_0)
  ret i64 %v
}
"#;
    let rep_unck_oob =
        validate_program_lowering_with_opts(&sel_no_oob_prog, list_get_unchecked_ir, true).unwrap();
    assert!(
        !rep_unck_oob.ok && rep_unck_oob.failed == 1,
        "R19 B2a P1-2a: unconstrained `__tn_list_get_unchecked` MUST fail bounds check: {:?}",
        rep_unck_oob
    );
    let list_get_unchecked_internal_ir =
        list_get_unchecked_ir.replace("define i64 @taut_fn_sel", "define internal i64 @taut_fn_sel");
    let rep_unck_ok =
        validate_program_lowering_with_opts(&sel_req_prog, &list_get_unchecked_internal_ir, true)
            .unwrap();
    assert!(
        rep_unck_ok.ok && rep_unck_ok.proved == 1,
        "R19 B2a P1-2b positive control: internal `requires 0 <= i < 2` `__tn_list_get_unchecked` must prove: {:?}",
        rep_unck_ok
    );

    let list_get_checked_ir = list_get_unchecked_ir.replace("@__tn_list_get_unchecked", "@__tn_list_get");
    let rep_chk_mismatch =
        validate_program_lowering_with_opts(&sel_no_oob_prog, &list_get_checked_ir, true).unwrap();
    assert!(
        !rep_chk_mismatch.ok && rep_chk_mismatch.failed == 1,
        "R19 B2a P1-2c: `__tn_list_get` returns 0 on OOB (`!= 20`) and MUST fail mismatch: {:?}",
        rep_chk_mismatch
    );
    let rep_chk_ok =
        validate_program_lowering_with_opts(&sel_with_oob_prog, &list_get_checked_ir, true)
            .unwrap();
    assert!(
        rep_chk_ok.ok && rep_chk_ok.proved == 1,
        "R19 B2a P1-2d positive control: `__tn_list_get` returning 0 on OOB matches `0` fallback: {:?}",
        rep_chk_ok
    );

    // 9. B2b P1: Heap `enum_slots` carrying `SymAddr` inside a cutpoint loop MUST fail closed!
    let loop_prog = taut_syntax::parse(
        r#"
pub pure fn count_up(n Int) Int {
    var i = 0
    while i < n {
        i += 1
    }
    i
}
"#,
    )
    .expect("parse");
    let loop_enum_symaddr_ir = r#"
@A = global i64 0

define i64 @taut_fn_count_up(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_1 = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_1, align 8
  %h = call i64 @taut_rc_alloc(i64 1, i64 2)
  %d0 = add nuw i64 %h, 40
  %p0 = inttoptr i64 %d0 to ptr
  %a0 = ptrtoint ptr @A to i64
  store i64 %a0, ptr %p0, align 8
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_1, align 8
  %nv = load i64, ptr %v_n_0, align 8
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %iv_b = load i64, ptr %v_i_1, align 8
  %prev = call i64 @__tn_slot_get(i64 %h, i64 0)
  %nz = icmp ne i64 %prev, 0
  %inc = zext i1 %nz to i64
  store i64 0, ptr %p0, align 8
  %nxt = add i64 %iv_b, %inc
  store i64 %nxt, ptr %v_i_1, align 8
  br label %hdr
exit:
  %out = load i64, ptr %v_i_1, align 8
  ret i64 %out
}
"#;
    let rep_enum_sym =
        validate_program_lowering_with_opts(&loop_prog, loop_enum_symaddr_ir, false).unwrap();
    assert!(
        !rep_enum_sym.ok && rep_enum_sym.failed == 1,
        "R19 B2b P1: cutpoint loop carrying/symbolizing `SymAddr` in heap `enum_slots` MUST fail closed: {:?}",
        rep_enum_sym
    );

    // 10. B2b P2: Closed-form loop induction MUST declare & axiomatize `SymAddr` appearing in
    //     `post_assume_checks` / `post_bv` (defined `@g != 0` proves; `extern_weak @w != 0` fails closed)!
    let sum_prog = taut_syntax::parse(
        r#"
pub pure fn sum_to(n Int) Int {
    var i = 0
    var s = 0
    while i < n {
        s = s + 1
        i = i + 1
    }
    s
}
"#,
    )
    .expect("parse");
    let pre_sum_ir = crate::llvm_aot::emit_llvm_ir_with_options(&sum_prog, false).expect("emit pre");
    let closed_form_defined_g_ir = r#"
@g = internal global i64 0

define i64 @taut_fn_sum_to(i64 %arg_0) {
entry:
  %a = ptrtoint ptr @g to i64
  %nz = icmp ne i64 %a, 0
  call void @llvm.assume(i1 %nz)
  %pos = icmp sgt i64 %arg_0, 0
  %r = select i1 %pos, i64 %arg_0, i64 0
  ret i64 %r
}
"#;
    let rep_cf_ok = validate_post_opt_ir_with_opts(
        &sum_prog,
        &pre_sum_ir,
        closed_form_defined_g_ir,
        "O2",
        "test",
        false,
    )
    .unwrap();
    assert!(
        rep_cf_ok.ok && rep_cf_ok.proved_mir_vs_post_opt == 1,
        "R19 B2b P2a positive control: closed-form loop with `assume(@g != 0)` must declare SymAddr and prove: {:?}",
        rep_cf_ok
    );

    let closed_form_weak_w_ir = r#"
@w = extern_weak global i64

define i64 @taut_fn_sum_to(i64 %arg_0) {
entry:
  %a = ptrtoint ptr @w to i64
  %nz = icmp ne i64 %a, 0
  call void @llvm.assume(i1 %nz)
  %pos = icmp sgt i64 %arg_0, 0
  %r = select i1 %pos, i64 %arg_0, i64 0
  ret i64 %r
}
"#;
    let rep_cf_weak = validate_post_opt_ir_with_opts(
        &sum_prog,
        &pre_sum_ir,
        closed_form_weak_w_ir,
        "O2",
        "test",
        false,
    )
    .unwrap();
    assert!(
        !rep_cf_weak.ok && rep_cf_weak.failed == 1,
        "R19 B2b P2b negative control: closed-form loop with `assume(@extern_weak != 0)` MUST fail closed: {:?}",
        rep_cf_weak
    );

    // 11. Self-audit hardening: independently encoded returning `HeapHandle` (`taut_rc_alloc(1, 2)`
    //     vs `taut_rc_alloc(999, 4)`) MUST NOT prove equivalent in pre-vs-post TV, and returning
    //     derived heap handle arithmetic (`lshr %h, 63`) MUST fail closed!
    let pre_heap_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %h = call i64 @taut_rc_alloc(i64 1, i64 2)
  ret i64 %h
}
"#;
    let post_heap_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %h = call i64 @taut_rc_alloc(i64 999, i64 4)
  ret i64 %h
}
"#;
    let rep_heap_escape =
        validate_post_opt_ir_with_opts(&zero_prog, pre_heap_ir, post_heap_ir, "O2", "test", false)
            .unwrap();
    assert!(
        rep_heap_escape.proved_mir_vs_post_opt == 0 && rep_heap_escape.proved_pre_vs_post_opt == 0,
        "R20 self-audit: independently encoded escaping `HeapHandle` MUST NEVER prove pre==post: {:?}",
        rep_heap_escape
    );

    let derived_heap_ret_ir = r#"
define i64 @taut_fn_ret_one() {
entry:
  %h = call i64 @taut_rc_alloc(i64 1, i64 2)
  %b = lshr i64 %h, 63
  ret i64 %b
}
"#;
    let rep_derived_heap =
        validate_program_lowering_with_opts(&one_prog, derived_heap_ret_ir, true).unwrap();
    assert!(
        !rep_derived_heap.ok && rep_derived_heap.failed == 1,
        "R20 self-audit: derived heap handle `lshr %h, 63` MUST fail closed: {:?}",
        rep_derived_heap
    );
}

#[test]
fn r21_part_b2_addrspace_heap_eq_narrow_gep_push_cap_neg_len_and_backing_slot_regressions() {
    let one_prog = taut_syntax::parse("pub pure fn ret_one() Int { 1 }").expect("parse");
    let zero_prog = taut_syntax::parse("pub pure fn ret_zero() Int { 0 }").expect("parse");
    let zero1_prog = taut_syntax::parse("pub pure fn ret_zero1(x Int) Int { 0 }").expect("parse");
    let ret42_prog = taut_syntax::parse("pub pure fn ret_42() Int { 42 }").expect("parse");

    // 3. Function `addrspace (1)` (with whitespace before `(`) MUST NOT enter `nonnull_globals`!
    let addrspace_fn_ir = r#"
define i64 @helper_as1() addrspace (1) {
entry:
  ret i64 0
}

define i64 @taut_fn_ret_one() {
entry:
  %a = ptrtoint ptr @helper_as1 to i64
  %nz = icmp ne i64 %a, 0
  %r = zext i1 %nz to i64
  ret i64 %r
}
"#;
    let rep_as1 = validate_program_lowering_with_opts(&one_prog, addrspace_fn_ir, true).unwrap();
    assert!(
        !rep_as1.ok && rep_as1.failed == 1,
        "R20 B2a #3: function with `addrspace (1)` MUST NOT prove `!= 0`: {:?}",
        rep_as1
    );

    // 4. `check_bv64_equivalence_full` MUST fail closed on `BvExpr::HeapHandle` BEFORE the
    //    structural-equality fast-path shortcut!
    let hh = BvExpr::HeapHandle(-0x6000_0000_0000_0000);
    let eq_status = check_bv64_equivalence_full(
        &[],
        &hh,
        &BvExpr::Const(0),
        &hh,
        &BvExpr::Const(0),
        &[],
        &[],
    )
    .expect("check_bv64_equivalence_full");
    assert!(
        matches!(eq_status, TvStatus::Mismatch { ref counterexample } if counterexample.contains("HeapHandle")),
        "R20 B2a #4: `check_bv64_equivalence_full` MUST reject identical `HeapHandle` fail-closed: {:?}",
        eq_status
    );

    // 5a. Narrow GEP index sign-extension: `gep i64, ptr %p1, i8 255` MUST sign-extend `255` to `-1`,
    //     aliasing `%b` (`1 + (-1) == 0`, NOT `1 + 255 == 256`)!
    let narrow_gep_sext_ir = r#"
define i64 @taut_fn_ret_42() {
entry:
  %b = alloca [2 x i64], align 8
  store i64 42, ptr %b, align 8
  %p1 = getelementptr i64, ptr %b, i64 1
  %p0 = getelementptr i64, ptr %p1, i8 255
  %v = load i64, ptr %p0, align 8
  ret i64 %v
}
"#;
    let rep_narrow_gep =
        validate_program_lowering_with_opts(&ret42_prog, narrow_gep_sext_ir, true).unwrap();
    assert!(
        rep_narrow_gep.ok && rep_narrow_gep.proved == 1,
        "R20 B2a #5a: `gep i64, ptr %p1, i8 255` must sign-extend to `-1` and read 42: {:?}",
        rep_narrow_gep
    );

    // 5b. Unsupported GEP index integer width (`i128`) MUST fail closed!
    let bad_gep_width_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %b = alloca i64, align 8
  store i64 0, ptr %b, align 8
  %p = getelementptr i64, ptr %b, i128 1
  %v = load i64, ptr %b, align 8
  ret i64 %v
}
"#;
    let rep_bad_gep_w =
        validate_program_lowering_with_opts(&zero_prog, bad_gep_width_ir, true).unwrap();
    assert!(
        !rep_bad_gep_w.ok && rep_bad_gep_w.failed == 1,
        "R20 B2a #5b: unsupported GEP index width `i128` MUST fail closed: {:?}",
        rep_bad_gep_w
    );

    // 6. `__tn_list_push` with symbolic header capacity MUST fail closed (never fabricate `ll.max(1)`)!
    let push_sym_cap_ir = r#"
define i64 @taut_fn_ret_zero1(i64 %arg_0) {
entry:
  %l = call i64 @taut_rc_alloc(i64 3, i64 1)
  %cp_i = add nuw i64 %l, 24
  %cp = inttoptr i64 %cp_i to ptr
  store i64 %arg_0, ptr %cp, align 8
  %l2 = call i64 @__tn_list_push(i64 %l, i64 99)
  ret i64 0
}
"#;
    let rep_push_cap =
        validate_program_lowering_with_opts(&zero1_prog, push_sym_cap_ir, true).unwrap();
    assert!(
        !rep_push_cap.ok && rep_push_cap.failed == 1,
        "R20 B2a #6: `__tn_list_push` with symbolic capacity MUST fail closed: {:?}",
        rep_push_cap
    );

    // 7. `__tn_list_get` / `__tn_list_get_nonnull` with negative header length `-1` MUST fail closed
    //    (in LLVM `inline_helpers.ll`, `icmp ult i64 0, -1` is TRUE, NOT out-of-bounds `0`!)!
    let neg_len_get_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %l = call i64 @taut_rc_alloc(i64 3, i64 1)
  %lp_i = add nuw i64 %l, 16
  %lp = inttoptr i64 %lp_i to ptr
  store i64 -1, ptr %lp, align 8
  %d0 = add nuw i64 %l, 40
  %p0 = inttoptr i64 %d0 to ptr
  store i64 77, ptr %p0, align 8
  %v = call i64 @__tn_list_get(i64 %l, i64 0)
  ret i64 %v
}
"#;
    let rep_neg_len =
        validate_program_lowering_with_opts(&zero_prog, neg_len_get_ir, true).unwrap();
    assert!(
        !rep_neg_len.ok && rep_neg_len.failed == 1,
        "R20 B2a #7: `__tn_list_get` with negative length `-1` MUST fail closed (not return 0): {:?}",
        rep_neg_len
    );

    // 8. B2b: Cutpoint loop symbolizing a mutated `enum_slots` entry whose backing `mem.slots` key
    //    carries `SymAddr` taint MUST fail closed!
    let loop_prog = taut_syntax::parse(
        r#"
pub pure fn count_up(n Int) Int {
    var i = 0
    while i < n {
        i += 1
    }
    i
}
"#,
    )
    .expect("parse");
    let loop_backing_slot_taint_ir = r#"
@A = global i64 0

define i64 @taut_fn_count_up(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_1 = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_1, align 8
  %h = call i64 @taut_rc_alloc(i64 1, i64 2)
  %d0 = add nuw i64 %h, 40
  %p0 = inttoptr i64 %d0 to ptr
  %a0 = ptrtoint ptr @A to i64
  store i64 %a0, ptr %p0, align 8
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_1, align 8
  %nv = load i64, ptr %v_n_0, align 8
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %iv_b = load i64, ptr %v_i_1, align 8
  %loaded = load i64, ptr %p0, align 8
  %nz = icmp ne i64 %loaded, 0
  %inc = zext i1 %nz to i64
  store i64 0, ptr %p0, align 8
  %nxt = add i64 %iv_b, %inc
  store i64 %nxt, ptr %v_i_1, align 8
  br label %hdr
exit:
  %out = load i64, ptr %v_i_1, align 8
  ret i64 %out
}
"#;
    let rep_backing_taint =
        validate_program_lowering_with_opts(&loop_prog, loop_backing_slot_taint_ir, false).unwrap();
    assert!(
        !rep_backing_taint.ok && rep_backing_taint.failed == 1,
        "R20 B2b #8: cutpoint loop symbolizing heap backing slot carrying `SymAddr` MUST fail closed: {:?}",
        rep_backing_taint
    );

    // 9. R22 P1-2: `getelementptr inbounds`/`nuw`/`nusw` with negative offset (`i8 255 -> -1`)
    //    preceding base allocation produces LLVM `poison` even if a subsequent GEP adds `+1` back!
    for flag in ["inbounds", "nuw", "nusw"] {
        let neg_inbounds_gep_ir = format!(
            r#"
define i64 @taut_fn_ret_42() {{
entry:
  %a = alloca i64, align 8
  store i64 42, ptr %a, align 8
  %p = getelementptr {flag} i64, ptr %a, i8 255
  %q = getelementptr i64, ptr %p, i64 1
  %v = load i64, ptr %q, align 8
  ret i64 %v
}}
"#
        );
        let rep_neg_inb =
            validate_program_lowering_with_opts(&ret42_prog, &neg_inbounds_gep_ir, true).unwrap();
        assert!(
            !rep_neg_inb.ok && rep_neg_inb.failed == 1,
            "R21 P1-2: `getelementptr {} i64, ptr %a, i8 255` MUST fail closed on negative-offset poison: {:?}",
            flag,
            rep_neg_inb
        );
    }
}
