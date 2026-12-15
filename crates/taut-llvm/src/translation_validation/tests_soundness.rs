use super::*;

#[test]
fn tv_p0_07_and_p2_04_rejects_spurious_or_missing_llvm_traps_and_tracks_linkage() {
    // 1. P0-07 Negative 1 (Spurious LLVM trap):
    //    MIR `identity(x) = x` never traps, whereas synthetic LLVM IR traps on `x == 0`
    //    and returns `x` otherwise. TV MUST fail closed with `TvStatus::Mismatch`
    //    (counterexample `arg_0 = 0`, `mir_trap = false`, `llvm_trap = true`)!
    let src_id = r#"
pub pure fn identity(x Int) Int {
    x
}
"#;
    let prog_id = taut_syntax::parse(src_id).expect("parse identity");
    let spurious_trap_ir = r#"
define internal i64 @taut_fn_identity(i64 %arg_0) {
entry:
  %is_z = icmp eq i64 %arg_0, 0
  br i1 %is_z, label %trap, label %ok
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
ok:
  ret i64 %arg_0
}
"#;
    let rep_spurious =
        validate_program_lowering(&prog_id, spurious_trap_ir).expect("run TV on spurious trap");
    assert!(
        !rep_spurious.ok && rep_spurious.failed == 1,
        "P0-07: spurious LLVM trap on `x == 0` MUST fail TV as Mismatch, got: {:?}",
        rep_spurious
    );
    let id_res = rep_spurious
        .functions
        .iter()
        .find(|f| f.fn_name == "identity")
        .expect("identity result");
    match &id_res.status {
        TvStatus::Mismatch { counterexample } => {
            assert!(
                counterexample.contains("mir_trap false")
                    && counterexample.contains("llvm_trap true")
                    && counterexample.contains("arg_0 #x0000000000000000"),
                "expected counterexample with mir_trap=false, llvm_trap=true, arg_0=0, got: {}",
                counterexample
            );
        }
        other => panic!("P0-07: expected Mismatch for spurious trap, got {:?}", other),
    }

    // 2. P0-07 Negative 2 (Dropped required trap):
    //    MIR `checked_add(a, b) = a + b` traps on signed i64 overflow, whereas synthetic LLVM IR
    //    omits the overflow check (`add i64 %arg_0, %arg_1; ret`). TV MUST reject as Mismatch!
    let src_add = r#"
pub pure fn checked_add(a Int, b Int) Int {
    a + b
}
"#;
    let prog_add = taut_syntax::parse(src_add).expect("parse checked_add");
    let dropped_trap_ir = r#"
define internal i64 @taut_fn_checked_add(i64 %arg_0, i64 %arg_1) {
entry:
  %sum = add i64 %arg_0, %arg_1
  ret i64 %sum
}
"#;
    let rep_dropped =
        validate_program_lowering(&prog_add, dropped_trap_ir).expect("run TV on dropped trap");
    assert!(
        !rep_dropped.ok && rep_dropped.failed == 1,
        "P0-07: dropped overflow trap in LLVM IR MUST fail TV as Mismatch, got: {:?}",
        rep_dropped
    );
    let add_res = rep_dropped
        .functions
        .iter()
        .find(|f| f.fn_name == "checked_add")
        .expect("checked_add result");
    match &add_res.status {
        TvStatus::Mismatch { counterexample } => {
            assert!(
                counterexample.contains("mir_trap true")
                    && counterexample.contains("llvm_trap false"),
                "expected counterexample with mir_trap=true, llvm_trap=false, got: {}",
                counterexample
            );
        }
        other => panic!("P0-07: expected Mismatch for dropped trap, got {:?}", other),
    }

    // 3. P2-04: Verify `TvLlvmFn.is_local_linkage` positively requires `internal` or `private`
    //    (NEVER treating `define hidden` external linkage as local!).
    let linkage_ir = r#"
define internal i64 @taut_fn_priv_fn(i64 %arg_0) {
entry:
  ret i64 %arg_0
}
define private i64 @taut_fn_private_fn(i64 %arg_0) {
entry:
  ret i64 %arg_0
}
define hidden i64 @taut_fn_hidden_fn(i64 %arg_0) {
entry:
  ret i64 %arg_0
}
define i64 @taut_fn_pub_fn(i64 %arg_0) {
entry:
  ret i64 %arg_0
}
"#;
    let parsed = parse_all_llvm_fns(linkage_ir);
    assert!(parsed["taut_fn_priv_fn"].is_local_linkage);
    assert!(parsed["taut_fn_private_fn"].is_local_linkage);
    assert!(
        !parsed["taut_fn_hidden_fn"].is_local_linkage,
        "`define hidden` has external linkage with hidden DSO visibility, NOT local linkage!"
    );
    assert!(!parsed["taut_fn_pub_fn"].is_local_linkage);
}

#[test]
fn tv_p0_07_and_p2_04_round2_blocks_all_five_soundness_bypasses() {
    // 1. `loop_cutpoint.rs`: injecting `llvm.assume(false)` or forcing overflow branch to trap
    //    in `unbounded_sum` MUST FAIL with `Mismatch` (never `ProvedEquivalent`!).
    let loop_src = r#"
pub pure fn unbounded_sum(n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        acc = acc + i
        i = i + 1
    }
    acc
}
"#;
    let loop_prog = taut_syntax::parse(loop_src).expect("parse unbounded_sum");
    let loop_ir = crate::llvm_aot::emit_llvm_ir(&loop_prog).expect("emit unbounded_sum IR");
    let baseline = validate_program_lowering_with_opts(&loop_prog, &loop_ir, true)
        .expect("baseline unbounded_sum TV");
    assert!(
        baseline.ok && baseline.proved >= 1,
        "baseline unbounded_sum should prove equivalent: {:?}",
        baseline
    );

    // 1a. Inject `call void @llvm.assume(i1 false)` inside loop body (right before first `sadd.with.overflow`)
    let assume_needle = "call { i64, i1 } @llvm.sadd.with.overflow.i64";
    assert!(
        loop_ir.contains(assume_needle),
        "expected checked sadd overflow intrinsic in unbounded_sum IR"
    );
    let assume_bad_ir = loop_ir.replacen(
        assume_needle,
        "call void @llvm.assume(i1 false)\n  %__dummy_ov = call { i64, i1 } @llvm.sadd.with.overflow.i64",
        1,
    );
    // Easier: insert on the line right before the first `sadd.with.overflow` assignment
    let mut assume_lines: Vec<String> = Vec::new();
    let mut injected_assume = false;
    for line in loop_ir.lines() {
        if !injected_assume && line.contains(assume_needle) {
            assume_lines.push("  call void @llvm.assume(i1 false)".to_string());
            injected_assume = true;
        }
        assume_lines.push(line.to_string());
    }
    let _ = assume_bad_ir;
    let loop_assume_ir = assume_lines.join("\n") + "\n";
    let rep_loop_assume = validate_program_lowering_with_opts(&loop_prog, &loop_assume_ir, true)
        .expect("TV on unbounded_sum with assume(false)");
    assert!(
        !rep_loop_assume.ok && rep_loop_assume.failed >= 1,
        "P0-07 (loop_cutpoint): `@llvm.assume(false)` inside loop body MUST fail as Mismatch, got: {:?}",
        rep_loop_assume
    );

    // 1b. Force overflow branch in `unbounded_sum` to trap unconditionally (`br i1 1, label %ov_trap, ...`)
    let mut forced_trap_lines: Vec<String> = Vec::new();
    let mut forced = false;
    for line in loop_ir.lines() {
        if !forced && line.trim_start().starts_with("br i1 ") && line.contains("ov_trap") {
            let idx_comma = line.find(',').expect("comma in br i1");
            forced_trap_lines.push(format!("  br i1 1{}", &line[idx_comma..]));
            forced = true;
        } else {
            forced_trap_lines.push(line.to_string());
        }
    }
    assert!(forced, "expected ov_trap branch in unbounded_sum IR");
    let loop_forced_trap_ir = forced_trap_lines.join("\n") + "\n";
    let rep_forced = validate_program_lowering_with_opts(&loop_prog, &loop_forced_trap_ir, true)
        .expect("TV on unbounded_sum with forced trap");
    assert!(
        !rep_forced.ok && rep_forced.failed >= 1,
        "P0-07 (loop_cutpoint): forcing overflow branch to trap unconditionally MUST fail as Mismatch, got: {:?}",
        rep_forced
    );

    // 2. `llvm_eval.rs`: distinguish LLVM UB (`unreachable`, `@llvm.assume(false)` before trap)
    //    from explicit deterministic runtime traps (`@taut_rt_overflow_trap`).
    let add_src = "pub pure fn add_checked(a Int, b Int) Int { a + b }\n";
    let add_prog = taut_syntax::parse(add_src).expect("parse add_checked");
    let add_ir = crate::llvm_aot::emit_llvm_ir(&add_prog).expect("emit add_checked IR");
    assert!(
        validate_program_lowering_with_opts(&add_prog, &add_ir, true)
            .expect("baseline add_checked")
            .ok
    );

    // 2a. Replace `@taut_rt_overflow_trap(...)` with bare `unreachable` (LLVM UB!) -> MUST Mismatch!
    let mut bare_unreach_lines: Vec<String> = Vec::new();
    let mut stripped_trap = false;
    for line in add_ir.lines() {
        if line.contains("@taut_rt_overflow_trap(") {
            stripped_trap = true;
            continue;
        }
        bare_unreach_lines.push(line.to_string());
    }
    assert!(stripped_trap);
    let bare_unreach_ir = bare_unreach_lines.join("\n") + "\n";
    let rep_ub = validate_program_lowering_with_opts(&add_prog, &bare_unreach_ir, true)
        .expect("TV bare unreachable");
    assert!(
        !rep_ub.ok && rep_ub.failed >= 1,
        "P0-07 (llvm_eval): replacing overflow trap with bare `unreachable` MUST fail as Mismatch, got: {:?}",
        rep_ub
    );

    // 2b. Insert `call void @llvm.assume(i1 false)` BEFORE `call void @taut_rt_overflow_trap` -> MUST Mismatch!
    let mut assume_before_trap_lines: Vec<String> = Vec::new();
    let mut inserted_assume = false;
    for line in add_ir.lines() {
        if !inserted_assume && line.contains("call void @taut_rt_overflow_trap(") {
            assume_before_trap_lines.push("  call void @llvm.assume(i1 false)".to_string());
            inserted_assume = true;
        }
        assume_before_trap_lines.push(line.to_string());
    }
    assert!(inserted_assume);
    let assume_before_trap_ir = assume_before_trap_lines.join("\n") + "\n";
    let rep_abt = validate_program_lowering_with_opts(&add_prog, &assume_before_trap_ir, true)
        .expect("TV assume before trap");
    assert!(
        !rep_abt.ok && rep_abt.failed >= 1,
        "P0-07 (llvm_eval): `@llvm.assume(false)` before `@taut_rt_overflow_trap` MUST fail as Mismatch, got: {:?}",
        rep_abt
    );

    // 3. `llvm_eval.rs`: separate `ov_flags` map prevents `%t__ov_flag` SSA collision,
    //    and unresolved `extractvalue { i64, i1 } %unknown, 1` fails closed (never defaults to 0!).
    let ssa_collide_ir = r#"
define i64 @taut_fn_add_checked(i64 %arg_0, i64 %arg_1) {
entry:
  %t = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %arg_0, i64 %arg_1)
  %t__ov_flag = add i64 0, 0
  %ov = extractvalue { i64, i1 } %t, 1
  br i1 %ov, label %trap, label %ok
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
ok:
  %res = extractvalue { i64, i1 } %t, 0
  ret i64 %res
}
"#;
    let rep_collide_ok = validate_program_lowering_with_opts(&add_prog, ssa_collide_ir, true)
        .expect("TV with %t__ov_flag legal SSA name");
    assert!(
        rep_collide_ok.ok && rep_collide_ok.proved == 1,
        "P0-07 (ov_flags): `%t__ov_flag` must NOT clobber real overflow flag of `%t`: {:?}",
        rep_collide_ok
    );
    // And if MIR is unchecked (`checked_overflow = false`) while LLVM uses `%t`'s flag to trap,
    // `%t__ov_flag = 0` MUST NOT suppress `%ov` into 0 -> MUST detect Mismatch!
    let rep_collide_mismatch = validate_program_lowering_with_opts(&add_prog, ssa_collide_ir, false)
        .expect("TV unchecked MIR vs trapping LLVM with %t__ov_flag");
    assert!(
        !rep_collide_mismatch.ok && rep_collide_mismatch.failed == 1,
        "P0-07 (ov_flags): `%t__ov_flag = 0` MUST NOT mask real overflow trap -> Mismatch expected: {:?}",
        rep_collide_mismatch
    );

    let unresolved_flag_ir = r#"
define i64 @taut_fn_add_checked(i64 %arg_0, i64 %arg_1) {
entry:
  %ov = extractvalue { i64, i1 } %arg_0, 1
  br i1 %ov, label %trap, label %ok
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
ok:
  %res = add i64 %arg_0, %arg_1
  ret i64 %res
}
"#;
    let rep_unres = validate_program_lowering_with_opts(&add_prog, unresolved_flag_ir, false)
        .expect("TV unresolved overflow flag extraction");
    assert!(
        !rep_unres.ok && rep_unres.proved == 0 && rep_unres.failed == 1,
        "P0-07 (ov_flags): unresolved `extractvalue {{ i64, i1 }} ..., 1` MUST fail closed as Mismatch (never default to 0 or skip ok=true): {:?}",
        rep_unres
    );

    // 4. `mir_eval.rs`: explicit `checked_overflow` option drives MIR trap semantics cleanly
    //    without reading `TAUT_UNCHECKED_OVERFLOW` out-of-band.
    let unchecked_ir = r#"
define i64 @taut_fn_add_checked(i64 %arg_0, i64 %arg_1) {
entry:
  %res = add i64 %arg_0, %arg_1
  ret i64 %res
}
"#;
    let rep_unchk_ok = validate_program_lowering_with_opts(&add_prog, unchecked_ir, false)
        .expect("TV unchecked mode");
    assert!(
        rep_unchk_ok.ok && rep_unchk_ok.proved == 1,
        "P0-07 (checked_overflow=false): unchecked IR must match unchecked MIR: {:?}",
        rep_unchk_ok
    );
    let rep_chk_fail = validate_program_lowering_with_opts(&add_prog, unchecked_ir, true)
        .expect("TV checked mode vs unchecked IR");
    assert!(
        !rep_chk_fail.ok && rep_chk_fail.failed == 1,
        "P0-07 (checked_overflow=true): unchecked IR MUST fail Mismatch against checked MIR: {:?}",
        rep_chk_fail
    );

    // 5. `P2-04`: `define hidden` MUST NOT trust `FnDecl.requires`, AND `validate_post_opt_ir`
    //    MUST require local linkage in BOTH pre-opt and post-opt modules!
    let req_src = r#"
pure fn need_pos(x Int) Int
    requires x > 0
{
    x
}
"#;
    let req_prog = taut_syntax::parse(req_src).expect("parse need_pos");
    let hidden_ir = r#"
define hidden i64 @taut_fn_need_pos(i64 %arg_0) {
entry:
  %c = icmp sgt i64 %arg_0, 0
  call void @llvm.assume(i1 %c)
  ret i64 %arg_0
}
"#;
    let rep_hidden = validate_program_lowering_with_opts(&req_prog, hidden_ir, true)
        .expect("TV define hidden");
    assert!(
        !rep_hidden.ok && rep_hidden.failed == 1,
        "P2-04: `define hidden` has external linkage and MUST NOT trust `FnDecl.requires` for `@llvm.assume`: {:?}",
        rep_hidden
    );

    let internal_ir = hidden_ir.replacen("define hidden ", "define internal ", 1);
    let external_post_ir = hidden_ir.replacen("define hidden ", "define ", 1);
    let rep_post_ext = validate_post_opt_ir_with_opts(
        &req_prog,
        &internal_ir,
        &external_post_ir,
        "O2",
        "tampered-opt",
        true,
    )
    .expect("TV post-opt external linkage tamper");
    assert!(
        !rep_post_ext.ok && rep_post_ext.failed == 1,
        "P2-04: post-opt IR with external linkage MUST NOT trust `FnDecl.requires` even if pre-opt was `internal`: {:?}",
        rep_post_ext
    );
    let rep_post_int = validate_post_opt_ir_with_opts(
        &req_prog,
        &internal_ir,
        &internal_ir,
        "O2",
        "opt",
        true,
    )
    .expect("TV post-opt both internal");
    assert!(
        rep_post_int.ok && rep_post_int.proved_mir_vs_post_opt == 1,
        "P2-04: both pre-opt and post-opt `define internal` may soundly trust `FnDecl.requires`: {:?}",
        rep_post_int
    );
}

#[test]
fn tv_round3_blocks_all_seven_codex_part_b_soundness_bypasses() {
    // 1. Header memory effects in `loop_cutpoint.rs`:
    //    Storing `i64::MAX` into the accumulator slot immediately before the header conditional
    //    branch MUST propagate into both `step` and `exit` and fail as `Mismatch`!
    let loop_src = r#"
pub pure fn unbounded_sum(n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        acc = acc + i
        i = i + 1
    }
    acc
}
"#;
    let loop_prog = taut_syntax::parse(loop_src).expect("parse unbounded_sum");
    let loop_ir = crate::llvm_aot::emit_llvm_ir(&loop_prog).expect("emit unbounded_sum IR");
    assert!(
        validate_program_lowering_with_opts(&loop_prog, &loop_ir, true)
            .expect("baseline unbounded_sum")
            .ok
    );
    // Find the accumulator alloca name (`%v_acc_...`) and insert a store before the header `br i1`!
    let acc_alloca = loop_ir
        .lines()
        .find_map(|l| {
            let t = l.trim();
            if t.starts_with("%v_acc") && t.contains(" = alloca ") {
                t.split_whitespace().next().map(str::to_string)
            } else {
                None
            }
        })
        .expect("find %v_acc alloca");
    let mut hdr_mut_lines: Vec<String> = Vec::new();
    let mut in_fn = false;
    let mut injected_hdr_store = false;
    for line in loop_ir.lines() {
        let t = line.trim();
        if t.starts_with("define ") && t.contains("@taut_fn_unbounded_sum(") {
            in_fn = true;
        } else if in_fn && t == "}" {
            in_fn = false;
        } else if in_fn && !injected_hdr_store && t.starts_with("br i1 ") {
            // The first conditional branch in `unbounded_sum` is the loop header `i < n`.
            hdr_mut_lines.push(format!(
                "  store i64 9223372036854775807, ptr {}",
                acc_alloca
            ));
            injected_hdr_store = true;
        }
        hdr_mut_lines.push(line.to_string());
    }
    assert!(injected_hdr_store, "expected loop header br i1");
    let hdr_mut_ir = hdr_mut_lines.join("\n") + "\n";
    let rep_hdr_mut = validate_program_lowering_with_opts(&loop_prog, &hdr_mut_ir, true)
        .expect("TV header memory mutation");
    assert!(
        !rep_hdr_mut.ok && rep_hdr_mut.failed >= 1,
        "Part B #1: header store of i64::MAX into acc MUST fail as Mismatch, got: {:?}",
        rep_hdr_mut
    );

    // 2. Break exits must NOT assume continuing-iteration `guard_inv`:
    //    Loop maintains `invariant i >= 0` on continuing iterations, sets `i = -1; break;`,
    //    and LLVM injects `@llvm.assume(i >= 0)` at exit -> MUST FAIL as `Mismatch`!
    let brk_src = r#"
pub pure fn break_neg_exit(n Int) Int {
    var i = 0
    while i < n
        invariant i >= 0
    {
        if i == 5 {
            i = -1
            break
        }
        i = i + 1
    }
    i
}
"#;
    let brk_prog = taut_syntax::parse(brk_src).expect("parse break_neg_exit");
    let brk_ir = crate::llvm_aot::emit_llvm_ir(&brk_prog).expect("emit break_neg_exit IR");
    let rep_brk_ok = validate_program_lowering_with_opts(&brk_prog, &brk_ir, true)
        .expect("baseline break_neg_exit");
    assert!(
        rep_brk_ok.ok && rep_brk_ok.proved == 1,
        "Part B #2 baseline: valid break_neg_exit without bogus exit assume must prove equivalent: {:?}",
        rep_brk_ok
    );
    // Inject `@llvm.assume(i >= 0)` right before `ret i64` in the exit block!
    let mut brk_bad_lines: Vec<String> = Vec::new();
    let mut injected_brk_assume = false;
    for line in brk_ir.lines() {
        let t = line.trim();
        if !injected_brk_assume && t.starts_with("ret i64 ") {
            let rv = t.strip_prefix("ret i64 ").unwrap().trim();
            brk_bad_lines.push(format!("  %__brk_ge0 = icmp sge i64 {}, 0", rv));
            brk_bad_lines.push("  call void @llvm.assume(i1 %__brk_ge0)".to_string());
            injected_brk_assume = true;
        }
        brk_bad_lines.push(line.to_string());
    }
    assert!(injected_brk_assume);
    let brk_bad_ir = brk_bad_lines.join("\n") + "\n";
    let rep_brk_bad = validate_program_lowering_with_opts(&brk_prog, &brk_bad_ir, true)
        .expect("TV break exit bogus assume");
    assert!(
        !rep_brk_bad.ok && rep_brk_bad.failed >= 1,
        "Part B #2: `@llvm.assume(i >= 0)` at exit after `i = -1; break` MUST fail Mismatch (never shielded by guard_inv): {:?}",
        rep_brk_bad
    );

    // 3. `i1` truncation in `loop_cutpoint.rs`:
    //    `%p = trunc i64 2 to i1` yields `0` (bit 0), so `br i1 %p, label %good, label %bad`
    //    MUST take `%bad` and detect `call void @llvm.assume(i1 false)`!
    let mut trunc_lines: Vec<String> = Vec::new();
    let mut injected_trunc = false;
    for line in loop_ir.lines() {
        let t = line.trim();
        if !injected_trunc && t.starts_with("ret i64 ") {
            trunc_lines.push("  %__p_trunc = trunc i64 2 to i1".to_string());
            trunc_lines.push("  br i1 %__p_trunc, label %__tgood, label %__tbad".to_string());
            trunc_lines.push("__tbad:".to_string());
            trunc_lines.push("  call void @llvm.assume(i1 false)".to_string());
            trunc_lines.push("  br label %__tgood".to_string());
            trunc_lines.push("__tgood:".to_string());
            injected_trunc = true;
        }
        trunc_lines.push(line.to_string());
    }
    assert!(injected_trunc);
    let trunc_ir = trunc_lines.join("\n") + "\n";
    let rep_trunc = validate_program_lowering_with_opts(&loop_prog, &trunc_ir, true)
        .expect("TV trunc i64 2 to i1");
    assert!(
        !rep_trunc.ok && rep_trunc.failed >= 1,
        "Part B #3: `trunc i64 2 to i1` MUST extract bit 0 (`0`), reaching `%__tbad` `assume(false)` and failing Mismatch: {:?}",
        rep_trunc
    );

    // 4. UB preceding explicit trap in `llvm_eval.rs`:
    //    `%bad = sdiv i64 1, 0` before `call void @taut_rt_overflow_trap` MUST fail as `Mismatch`!
    let add_src = "pub pure fn add_checked(a Int, b Int) Int { a + b }\n";
    let add_prog = taut_syntax::parse(add_src).expect("parse add_checked");
    let add_ir = crate::llvm_aot::emit_llvm_ir(&add_prog).expect("emit add_checked IR");
    let mut sdiv_ub_lines: Vec<String> = Vec::new();
    let mut injected_sdiv = false;
    for line in add_ir.lines() {
        if !injected_sdiv && line.contains("call void @taut_rt_overflow_trap(") {
            sdiv_ub_lines.push("  %__bad_ub = sdiv i64 1, 0".to_string());
            injected_sdiv = true;
        }
        sdiv_ub_lines.push(line.to_string());
    }
    assert!(injected_sdiv);
    let sdiv_ub_ir = sdiv_ub_lines.join("\n") + "\n";
    let rep_sdiv_ub = validate_program_lowering_with_opts(&add_prog, &sdiv_ub_ir, true)
        .expect("TV sdiv 1/0 before trap");
    assert!(
        !rep_sdiv_ub.ok && rep_sdiv_ub.failed >= 1,
        "Part B #4: `sdiv i64 1, 0` (LLVM UB!) before `@taut_rt_overflow_trap` MUST fail Mismatch: {:?}",
        rep_sdiv_ub
    );

    // 5. Aggregate-handle collision & compact `{i64,i1}` parsing:
    //    Exact Codex attack (`5764607523034234880 + 5764607523034234880 == -0x6000_0000_0000_0000`
    //    with compact `{i64,i1}` and `%seed = insertvalue {i64,i1} undef, i1 false, 1`) MUST
    //    NEVER retrieve `%seed`'s `false` flag; against unchecked MIR it MUST detect the real trap!
    let const_sum_src = "pub pure fn const_ov() Int { 5764607523034234880 + 5764607523034234880 }\n";
    let const_sum_prog = taut_syntax::parse(const_sum_src).expect("parse const_ov");
    let agg_collide_ir = r#"
define i64 @taut_fn_const_ov() {
entry:
  %seed = insertvalue {i64,i1} undef, i1 false, 1
  %t = call {i64,i1} @llvm.sadd.with.overflow.i64(i64 5764607523034234880, i64 5764607523034234880)
  %ov = extractvalue {i64,i1} %t, 1
  br i1 %ov, label %trap, label %ok
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
ok:
  %res = extractvalue {i64,i1} %t, 0
  ret i64 %res
}
"#;
    let rep_agg_collide = validate_program_lowering_with_opts(&const_sum_prog, agg_collide_ir, false)
        .expect("TV aggregate-handle collision");
    assert!(
        !rep_agg_collide.ok && rep_agg_collide.failed == 1,
        "Part B #5: compact `{{i64,i1}}` overflow extraction MUST NOT collide with `%seed` handle (must trap & mismatch unchecked MIR): {:?}",
        rep_agg_collide
    );
    // And with checked MIR (`checked_overflow = true`), both trap -> ProvedEquivalent!
    let rep_agg_checked = validate_program_lowering_with_opts(&const_sum_prog, agg_collide_ir, true)
        .expect("TV compact {i64,i1} checked match");
    assert!(
        rep_agg_checked.ok && rep_agg_checked.proved == 1,
        "Part B #5: compact `{{i64,i1}}` real overflow trap must match checked MIR: {:?}",
        rep_agg_checked
    );

    // 6. External `alias` & address-taken escape from local-linkage trust:
    let req_src = "pure fn need_pos(x Int) Int requires x > 0 { x }\n";
    let req_prog = taut_syntax::parse(req_src).expect("parse need_pos");
    let alias_escape_ir = r#"
@public_entry = alias i64 (i64), ptr @taut_fn_need_pos

define internal i64 @taut_fn_need_pos(i64 %arg_0) {
entry:
  %c = icmp sgt i64 %arg_0, 0
  call void @llvm.assume(i1 %c)
  ret i64 %arg_0
}
"#;
    let rep_alias = validate_program_lowering_with_opts(&req_prog, alias_escape_ir, true)
        .expect("TV alias escape");
    assert!(
        !rep_alias.ok && rep_alias.failed == 1,
        "Part B #6: external `@public_entry = alias ..., ptr @taut_fn_need_pos` MUST revoke local-linkage trust and fail Mismatch: {:?}",
        rep_alias
    );
    let addr_escape_ir = r#"
define internal i64 @taut_fn_need_pos(i64 %arg_0) {
entry:
  %c = icmp sgt i64 %arg_0, 0
  call void @llvm.assume(i1 %c)
  ret i64 %arg_0
}
define ptr @leak_fn_ptr() {
entry:
  ret ptr @taut_fn_need_pos
}
"#;
    let rep_addr_esc = validate_program_lowering_with_opts(&req_prog, addr_escape_ir, true)
        .expect("TV addr-taken escape");
    assert!(
        !rep_addr_esc.ok && rep_addr_esc.failed == 1,
        "Part B #6: address-taken `ret ptr @taut_fn_need_pos` MUST revoke local-linkage trust and fail Mismatch: {:?}",
        rep_addr_esc
    );

    // 7. Fail-closed reporting: unsupported call injected into header of MIR-eligible loop
    //    MUST fail closed (`!ok && failed >= 1`, NEVER `ok = true` with `SkippedUnsupported`)!
    let mut bad_hdr_call_lines: Vec<String> = Vec::new();
    let mut in_fn2 = false;
    let mut injected_hdr_call = false;
    for line in loop_ir.lines() {
        let t = line.trim();
        if t.starts_with("define ") && t.contains("@taut_fn_unbounded_sum(") {
            in_fn2 = true;
        } else if in_fn2 && t == "}" {
            in_fn2 = false;
        } else if in_fn2 && !injected_hdr_call && t.starts_with("br i1 ") {
            bad_hdr_call_lines.push("  call void @mystery_unmodeled_call()".to_string());
            injected_hdr_call = true;
        }
        bad_hdr_call_lines.push(line.to_string());
    }
    assert!(injected_hdr_call);
    let bad_hdr_call_ir = bad_hdr_call_lines.join("\n") + "\n";
    let rep_hdr_call = validate_program_lowering_with_opts(&loop_prog, &bad_hdr_call_ir, true)
        .expect("TV unsupported header call");
    assert!(
        !rep_hdr_call.ok && rep_hdr_call.failed >= 1,
        "Part B #7: unsupported call in header of MIR-eligible loop MUST fail closed (`ok=false, failed>=1`), got: {:?}",
        rep_hdr_call
    );
}

#[test]
fn tv_round4_blocks_all_seven_codex_part_b_edge_cases() {
    // 1. Extra-slot fixed-point mutation discovery (`x = y = 0; loop { y = x; x = 1; }; ret y`
    //    vs MIR returning 0): pass 1 discovers `x`, pass 2 discovers `y` -> MUST Mismatch!
    let zero_loop_src = r#"
pub fn ret_zero_loop(n Int) Int
    requires n >= 0
{
    var i = 0
    while i < n
        invariant i >= 0
    {
        i = i + 1
    }
    0
}
"#;
    let zero_loop_prog = taut_syntax::parse(zero_loop_src).expect("parse zero_loop");
    // Positive baseline: valid synthetic cutpoint IR MUST prove equivalent first!
    let base_zero_loop_ir = r#"
define i64 @taut_fn_ret_zero_loop(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_0 = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_0, align 8
  br label %while_hdr
while_hdr:
  %n_cur = load i64, ptr %v_n_0, align 8
  %i_cur = load i64, ptr %v_i_0, align 8
  %cond = icmp slt i64 %i_cur, %n_cur
  br i1 %cond, label %while_body, label %while_exit
while_body:
  %i_b = load i64, ptr %v_i_0, align 8
  %ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %i_b, i64 1)
  %i_next = extractvalue { i64, i1 } %ov, 0
  %ov_f = extractvalue { i64, i1 } %ov, 1
  br i1 %ov_f, label %trap, label %cont
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
cont:
  store i64 %i_next, ptr %v_i_0, align 8
  br label %while_hdr
while_exit:
  ret i64 0
}
"#;
    let rep_base = validate_program_lowering_with_opts(&zero_loop_prog, base_zero_loop_ir, true)
        .expect("TV baseline zero_loop");
    assert!(
        rep_base.ok && rep_base.proved == 1,
        "R4 Part B baseline zero_loop MUST prove equivalent: {:?}",
        rep_base
    );

    let two_hop_ir = r#"
define i64 @taut_fn_ret_zero_loop(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_0 = alloca i64, align 8
  %extra_x = alloca i64, align 8
  %extra_y = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_0, align 8
  store i64 0, ptr %extra_x, align 8
  store i64 0, ptr %extra_y, align 8
  br label %while_hdr
while_hdr:
  %n_cur = load i64, ptr %v_n_0, align 8
  %i_cur = load i64, ptr %v_i_0, align 8
  %cond = icmp slt i64 %i_cur, %n_cur
  br i1 %cond, label %while_body, label %while_exit
while_body:
  %x_val = load i64, ptr %extra_x, align 8
  store i64 %x_val, ptr %extra_y, align 8
  store i64 1, ptr %extra_x, align 8
  %i_b = load i64, ptr %v_i_0, align 8
  %ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %i_b, i64 1)
  %i_next = extractvalue { i64, i1 } %ov, 0
  %ov_f = extractvalue { i64, i1 } %ov, 1
  br i1 %ov_f, label %trap, label %cont
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
cont:
  store i64 %i_next, ptr %v_i_0, align 8
  br label %while_hdr
while_exit:
  %y_ret = load i64, ptr %extra_y, align 8
  ret i64 %y_ret
}
"#;
    let rep_fp = validate_program_lowering_with_opts(&zero_loop_prog, two_hop_ir, true)
        .expect("TV fixed-point extra slots");
    assert!(
        !rep_fp.ok && rep_fp.failed == 1,
        "R4 Part B #6: two-hop extra slot mutation `y = x; x = 1` returning `y` vs MIR 0 MUST fail Mismatch: {:?}",
        rep_fp
    );

    // 2. Flagged `trunc nuw i64 2 to i1` in loop cutpoint produces poison -> MUST fail Mismatch!
    let trunc_nuw_ir = r#"
define i64 @taut_fn_ret_zero_loop(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_0 = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_0, align 8
  br label %while_hdr
while_hdr:
  %n_cur = load i64, ptr %v_n_0, align 8
  %i_cur = load i64, ptr %v_i_0, align 8
  %cond = icmp slt i64 %i_cur, %n_cur
  br i1 %cond, label %while_body, label %while_exit
while_body:
  %p = trunc nuw i64 2 to i1
  br i1 %p, label %b1, label %b2
b1:
  br label %b2
b2:
  %i_b = load i64, ptr %v_i_0, align 8
  %ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %i_b, i64 1)
  %i_next = extractvalue { i64, i1 } %ov, 0
  %ov_f = extractvalue { i64, i1 } %ov, 1
  br i1 %ov_f, label %trap, label %cont
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
cont:
  store i64 %i_next, ptr %v_i_0, align 8
  br label %while_hdr
while_exit:
  ret i64 0
}
"#;
    let rep_trunc_nuw = validate_program_lowering_with_opts(&zero_loop_prog, trunc_nuw_ir, true)
        .expect("TV trunc nuw poison");
    assert!(
        !rep_trunc_nuw.ok && rep_trunc_nuw.failed == 1,
        "R4 Part B #7: `trunc nuw i64 2 to i1` produces poison and MUST fail Mismatch: {:?}",
        rep_trunc_nuw
    );

    // 3. Cutpoint narrow `icmp slt i8`: `trunc 255 to i8` is -1 (< 0), selecting divisor 0 ->
    //    `sdiv i64 1, 0` before reachable overflow trap (`i = i + 2` overflows at `i = i64::MAX - 1 < n = i64::MAX`)
    //    MUST fail Mismatch!
    let add_two_loop_src = r#"
pub fn add_two_loop(n Int) Int
    requires n >= 0
{
    var i = 0
    while i < n
        invariant i >= 0
    {
        i = i + 2
    }
    0
}
"#;
    let add_two_loop_prog = taut_syntax::parse(add_two_loop_src).expect("parse add_two_loop");
    let narrow_icmp_ir = r#"
define i64 @taut_fn_add_two_loop(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_0 = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_0, align 8
  br label %while_hdr
while_hdr:
  %n_cur = load i64, ptr %v_n_0, align 8
  %i_cur = load i64, ptr %v_i_0, align 8
  %cond = icmp slt i64 %i_cur, %n_cur
  br i1 %cond, label %while_body, label %while_exit
while_body:
  %i_b = load i64, ptr %v_i_0, align 8
  %ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %i_b, i64 2)
  %i_next = extractvalue { i64, i1 } %ov, 0
  %ov_f = extractvalue { i64, i1 } %ov, 1
  br i1 %ov_f, label %trap, label %cont
trap:
  %v8 = trunc i64 255 to i8
  %is_neg = icmp slt i8 %v8, 0
  %div = select i1 %is_neg, i64 0, i64 1
  %ub = sdiv i64 1, %div
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
cont:
  store i64 %i_next, ptr %v_i_0, align 8
  br label %while_hdr
while_exit:
  ret i64 0
}
"#;
    let rep_narrow_icmp =
        validate_program_lowering_with_opts(&add_two_loop_prog, narrow_icmp_ir, true)
            .expect("TV narrow icmp slt i8");
    assert!(
        !rep_narrow_icmp.ok && rep_narrow_icmp.failed == 1,
        "R4 Part B #8: `trunc 255 to i8; icmp slt i8 %v8, 0` MUST evaluate -1 < 0 and catch `sdiv 1, 0` UB: {:?}",
        rep_narrow_icmp
    );

    // 4. `insertvalue` + `select` aggregate field inheritance & strict extraction (never fabricate 0!):
    let id_src = "pub fn id(x Int) Int { x }\n";
    let id_prog = taut_syntax::parse(id_src).expect("parse id");
    // 4a. Replace field 0 of genuinely overflowing `{i64, i1}` with `insertvalue`, then `select`
    //     against a false-flag aggregate -> inherited true flag MUST be preserved and cause Mismatch!
    let insert_select_inherit_ir = r#"
define i64 @taut_fn_id(i64 %arg_0) {
entry:
  %false_agg = insertvalue {i64,i1} undef, i1 false, 1
  %t = call {i64,i1} @llvm.sadd.with.overflow.i64(i64 5764607523034234880, i64 5764607523034234880)
  %rep = insertvalue {i64,i1} %t, i64 0, 0
  %cond = icmp eq i64 %arg_0, 0
  %sel = select i1 %cond, {i64,i1} %rep, {i64,i1} %false_agg
  %ov = extractvalue {i64,i1} %sel, 1
  br i1 %ov, label %trap, label %ok
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
ok:
  ret i64 %arg_0
}
"#;
    let rep_inherit = validate_program_lowering_with_opts(&id_prog, insert_select_inherit_ir, true)
        .expect("TV insertvalue select inherit");
    assert!(
        !rep_inherit.ok && rep_inherit.failed == 1,
        "R4 Part B #9a: `insertvalue` on overflowing `{{i64,i1}}` + `select` MUST preserve true overflow flag and fail Mismatch: {:?}",
        rep_inherit
    );
    // 4b. `select` between a half-populated aggregate (missing field 1) and a false-flag aggregate
    //     MUST fail closed with `TV_HARD_FAIL:` instead of fabricating 0 for the missing arm!
    let partial_select_ir = r#"
define i64 @taut_fn_id(i64 %arg_0) {
entry:
  %only0 = insertvalue {i64,i1} undef, i64 0, 0
  %false_agg = insertvalue {i64,i1} undef, i1 false, 1
  %cond = icmp eq i64 %arg_0, 0
  %sel = select i1 %cond, {i64,i1} %only0, {i64,i1} %false_agg
  %ov = extractvalue {i64,i1} %sel, 1
  br i1 %ov, label %trap, label %ok
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
ok:
  ret i64 %arg_0
}
"#;
    let rep_partial = validate_program_lowering_with_opts(&id_prog, partial_select_ir, true)
        .expect("TV partial aggregate select");
    assert!(
        !rep_partial.ok && rep_partial.failed == 1,
        "R4 Part B #9b: `extractvalue` on `select` with an arm missing field 1 MUST fail closed (never fabricate 0): {:?}",
        rep_partial
    );

    // 5. LLVM quoted/hex-escaped alias `@"taut_fn_need\5Fpos"` MUST revoke local-linkage trust!
    let req_src = r#"
fn need_pos(x Int) Int
    requires x > 0
{
    x
}
"#;
    let req_prog = taut_syntax::parse(req_src).expect("parse need_pos");
    let escaped_alias_ir = r#"
@public_entry = alias i64 (i64), ptr @"taut_fn_need\5Fpos"
define internal i64 @taut_fn_need_pos(i64 %arg_0) {
entry:
  %c = icmp sgt i64 %arg_0, 0
  call void @llvm.assume(i1 %c)
  ret i64 %arg_0
}
"#;
    let rep_esc_alias = validate_program_lowering_with_opts(&req_prog, escaped_alias_ir, true)
        .expect("TV hex-escaped alias");
    assert!(
        !rep_esc_alias.ok && rep_esc_alias.failed == 1,
        "R4 Part B #10: hex-escaped alias `@\"taut_fn_need\\5Fpos\"` MUST revoke local-linkage trust and fail Mismatch: {:?}",
        rep_esc_alias
    );

    // 6. Fail-closed reporting:
    //    6a. Missing eligible/live function from LLVM IR MUST report `Mismatch` (not skip!).
    let live_missing_src = r#"
pub fn helper(x Int) Int { x + 1 }
pub fn main() Int { helper(41) }
"#;
    let live_missing_prog = taut_syntax::parse(live_missing_src).expect("parse live_missing");
    let only_main_ir = r#"
define i64 @taut_fn_main() {
entry:
  ret i64 42
}
"#;
    let rep_missing = validate_program_lowering_with_opts(&live_missing_prog, only_main_ir, true)
        .expect("TV missing live helper");
    assert!(
        !rep_missing.ok && rep_missing.failed >= 1,
        "R4 Part B #11a: missing live/reachable `helper` MUST fail closed (`ok=false`), got: {:?}",
        rep_missing
    );
    //    6b. Unsupported call inside LLVM loop pre-header MUST report `Mismatch` (not skip!).
    let bad_prehdr_ir = r#"
define i64 @taut_fn_ret_zero_loop(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_0 = alloca i64, align 8
  call void @mystery_prehdr_call()
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_0, align 8
  br label %while_hdr
while_hdr:
  %n_cur = load i64, ptr %v_n_0, align 8
  %i_cur = load i64, ptr %v_i_0, align 8
  %cond = icmp slt i64 %i_cur, %n_cur
  br i1 %cond, label %while_body, label %while_exit
while_body:
  %i_b = load i64, ptr %v_i_0, align 8
  %ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %i_b, i64 1)
  %i_next = extractvalue { i64, i1 } %ov, 0
  %ov_f = extractvalue { i64, i1 } %ov, 1
  br i1 %ov_f, label %trap, label %cont
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
cont:
  store i64 %i_next, ptr %v_i_0, align 8
  br label %while_hdr
while_exit:
  ret i64 0
}
"#;
    let rep_prehdr = validate_program_lowering_with_opts(&zero_loop_prog, bad_prehdr_ir, true)
        .expect("TV unsupported pre-header");
    assert!(
        !rep_prehdr.ok && rep_prehdr.failed == 1,
        "R4 Part B #11b: unsupported call in LLVM loop pre-header MUST fail closed (`Mismatch`), got: {:?}",
        rep_prehdr
    );
    //    6c. Pre-opt hard error in `validate_post_opt_ir` MUST NOT be discarded even if post-opt matches MIR!
    let good_post_id_ir = "define i64 @taut_fn_id(i64 %arg_0) {\nentry:\n  ret i64 %arg_0\n}\n";
    let rep_pre_hard = validate_post_opt_ir_with_opts(
        &id_prog,
        partial_select_ir,
        good_post_id_ir,
        "O2",
        "synthetic",
        true,
    )
    .expect("post-opt TV with pre-opt hard error");
    assert!(
        !rep_pre_hard.ok && rep_pre_hard.failed == 1,
        "R4 Part B #11c: pre-opt `TV_HARD_FAIL:` MUST NOT be discarded in post-opt TV: {:?}",
        rep_pre_hard
    );

    // 7. Symbol-interned `@.cobj.*` address identity: materializing `@.cobj.u0.0` twice MUST yield
    //    the exact same synthetic address (`%a == %b` -> 1, matching MIR returning 1, NEVER 0!).
    let one_src = "pub fn same_addr() Int { 1 }\n";
    let one_prog = taut_syntax::parse(one_src).expect("parse same_addr");
    let intern_cobj_ir = r#"
@.cobj.u0.0 = private unnamed_addr constant { i64, i64, i64, i64, i64, [8 x i8] } { i64 -1, i64 4, i64 1, i64 1, i64 0, [8 x i8] c"\0A\00\00\00\00\00\00\00" }, align 8
define i64 @taut_fn_same_addr() {
entry:
  %p1 = ptrtoint ptr @.cobj.u0.0 to i64
  %p2 = ptrtoint ptr @.cobj.u0.0 to i64
  %eq = icmp eq i64 %p1, %p2
  %res = zext i1 %eq to i64
  ret i64 %res
}
"#;
    let rep_intern = validate_program_lowering_with_opts(&one_prog, intern_cobj_ir, true)
        .expect("TV interned cobj addr");
    assert!(
        rep_intern.ok && rep_intern.proved == 1,
        "R4 Part B #12: materializing `@.cobj.u0.0` twice MUST return the same interned address: {:?}",
        rep_intern
    );
}
