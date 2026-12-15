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

    // 7. Symbol-interned `@.cobj.*` address identity (non-`unnamed_addr`): materializing
    //    `@.cobj.u0.0` twice MUST yield the exact same synthetic address (`%a == %b` -> 1).
    let one_src = "pub fn same_addr() Int { 1 }\n";
    let one_prog = taut_syntax::parse(one_src).expect("parse same_addr");
    let intern_cobj_ir = r#"
@.cobj.u0.0 = private constant { i64, i64, i64, i64, i64, [8 x i8] } { i64 -1, i64 4, i64 1, i64 1, i64 0, [8 x i8] c"\0A\00\00\00\00\00\00\00" }, align 8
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
        "R4 Part B #12: materializing non-unnamed_addr `@.cobj.u0.0` twice MUST return the same interned address: {:?}",
        rep_intern
    );
}

#[test]
fn tv_round5_blocks_all_seven_codex_part_b_edge_cases() {
    // 1 (R5 #6): Loop mutating heap `enum_slots` transitively via `__tn_slot_set_prim`
    //    while its handle stays constant (`h[0]=0; h[1]=0; loop { h[1]=h[0]; h[0]=1 } return h[1]`)
    //    MUST be discovered by fixed-point discovery and fail `Mismatch` against MIR returning 0!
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
    let zero_loop_prog = taut_syntax::parse(zero_loop_src).expect("parse ret_zero_loop");
    let heap_slot_loop_ir = r#"
define i64 @taut_fn_ret_zero_loop(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_0 = alloca i64, align 8
  %h_slot = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_0, align 8
  %h = call i64 @taut_rc_alloc(i64 0, i64 2)
  call void @__tn_slot_set_prim(i64 %h, i64 0, i64 0)
  call void @__tn_slot_set_prim(i64 %h, i64 1, i64 0)
  store i64 %h, ptr %h_slot, align 8
  br label %while_hdr
while_hdr:
  %n_cur = load i64, ptr %v_n_0, align 8
  %i_cur = load i64, ptr %v_i_0, align 8
  %cond = icmp slt i64 %i_cur, %n_cur
  br i1 %cond, label %while_body, label %while_exit
while_body:
  %hb = load i64, ptr %h_slot, align 8
  %s0 = call i64 @__tn_slot_get(i64 %hb, i64 0)
  call void @__tn_slot_set_prim(i64 %hb, i64 1, i64 %s0)
  call void @__tn_slot_set_prim(i64 %hb, i64 0, i64 1)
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
  %he = load i64, ptr %h_slot, align 8
  %out = call i64 @__tn_slot_get(i64 %he, i64 1)
  ret i64 %out
}
"#;
    let rep_heap_loop =
        validate_program_lowering_with_opts(&zero_loop_prog, heap_slot_loop_ir, true)
            .expect("TV heap enum_slots loop");
    assert!(
        !rep_heap_loop.ok && rep_heap_loop.failed == 1,
        "R5 Part B #6: loop mutating heap `enum_slots` via `__tn_slot_set_prim` MUST fail Mismatch: {:?}",
        rep_heap_loop
    );

    // 2 (R5 #7): `zext nneg i1 true to i64` produces poison per LLVM LangRef (signed `i1 true` is -1)
    //    and MUST fail `Mismatch` in BOTH `llvm_eval` and `loop_cutpoint`!
    let one_src = "pub fn ret_one(x Int) Int { 1 }\n";
    let one_prog = taut_syntax::parse(one_src).expect("parse ret_one");
    let zext_nneg_i1_ir = r#"
define i64 @taut_fn_ret_one(i64 %arg_0) {
entry:
  %v = zext nneg i1 true to i64
  ret i64 %v
}
"#;
    let rep_zext_nneg = validate_program_lowering_with_opts(&one_prog, zext_nneg_i1_ir, true)
        .expect("TV zext nneg i1 true");
    assert!(
        !rep_zext_nneg.ok && rep_zext_nneg.failed == 1,
        "R5 Part B #7: `zext nneg i1 true to i64` produces poison and MUST fail Mismatch: {:?}",
        rep_zext_nneg
    );

    // 3 (R5 #8): `icmp samesign slt i8 -1, 0` produces poison and MUST fail `Mismatch` in BOTH
    //    `llvm_eval` and `loop_cutpoint`; valid `icmp samesign` under `x >= 0` still proves!
    let samesign_ir = r#"
define i64 @taut_fn_ret_one(i64 %arg_0) {
entry:
  %c = icmp samesign slt i8 -1, 0
  %r = zext i1 %c to i64
  ret i64 %r
}
"#;
    let rep_samesign = validate_program_lowering_with_opts(&one_prog, samesign_ir, true)
        .expect("TV icmp samesign poison");
    assert!(
        !rep_samesign.ok && rep_samesign.failed == 1,
        "R5 Part B #8a: `icmp samesign slt i8 -1, 0` produces poison and MUST fail Mismatch: {:?}",
        rep_samesign
    );
    let samesign_loop_ir = r#"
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
  %bad_cmp = icmp samesign slt i8 -1, 0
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
    let rep_samesign_loop =
        validate_program_lowering_with_opts(&zero_loop_prog, samesign_loop_ir, true)
            .expect("TV cutpoint icmp samesign poison");
    assert!(
        !rep_samesign_loop.ok && rep_samesign_loop.failed == 1,
        "R5 Part B #8b: cutpoint `icmp samesign slt i8 -1, 0` MUST fail Mismatch: {:?}",
        rep_samesign_loop
    );

    // 4 (R5 #9): `insertvalue {i64,i1} %t, i1 poison, 1` MUST NOT materialize `false` (0)!
    //    Extracting field 1 MUST fail closed (`Mismatch`) in BOTH `llvm_eval` AND `loop_cutpoint`!
    let id_src = "pub fn id(x Int) Int { x }\n";
    let id_prog = taut_syntax::parse(id_src).expect("parse id");
    let insert_poison_ir = r#"
define i64 @taut_fn_id(i64 %arg_0) {
entry:
  %t = call {i64,i1} @llvm.sadd.with.overflow.i64(i64 5764607523034234880, i64 5764607523034234880)
  %p = insertvalue {i64,i1} %t, i1 poison, 1
  %ov = extractvalue {i64,i1} %p, 1
  br i1 %ov, label %trap, label %ok
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
ok:
  ret i64 %arg_0
}
"#;
    let rep_ins_poison = validate_program_lowering_with_opts(&id_prog, insert_poison_ir, true)
        .expect("TV insertvalue poison");
    assert!(
        !rep_ins_poison.ok && rep_ins_poison.failed == 1,
        "R5 Part B #9a: `insertvalue {{i64,i1}} %t, i1 poison, 1` MUST fail closed on extractvalue: {:?}",
        rep_ins_poison
    );
    let cutpoint_poison_agg_ir = r#"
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
  %p = insertvalue { i64, i1 } %ov, i1 poison, 1
  %i_next = extractvalue { i64, i1 } %p, 0
  %ov_f = extractvalue { i64, i1 } %p, 1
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
    let rep_cp_poison =
        validate_program_lowering_with_opts(&zero_loop_prog, cutpoint_poison_agg_ir, true)
            .expect("TV cutpoint insertvalue poison");
    assert!(
        !rep_cp_poison.ok && rep_cp_poison.failed == 1,
        "R5 Part B #9b: cutpoint `insertvalue` poison field MUST fail closed: {:?}",
        rep_cp_poison
    );

    // 5 (R5 #10): Quoted local `%"@"` before `@"taut_fn_need\5Fpos"` MUST NOT eat the global ref;
    //    local-linkage trust for `@taut_fn_need_pos` MUST be revoked -> `Mismatch`!
    let req_src = r#"
fn need_pos(x Int) Int
    requires x > 0
{
    x
}
"#;
    let req_prog = taut_syntax::parse(req_src).expect("parse need_pos");
    let quoted_local_escape_ir = r#"
define i64 @leak_addr() {
entry:
  %"@" = ptrtoint ptr @"taut_fn_need\5Fpos" to i64
  ret i64 %"@"
}
define internal i64 @taut_fn_need_pos(i64 %arg_0) {
entry:
  %c = icmp sgt i64 %arg_0, 0
  call void @llvm.assume(i1 %c)
  ret i64 %arg_0
}
"#;
    let rep_quoted_local =
        validate_program_lowering_with_opts(&req_prog, quoted_local_escape_ir, true)
            .expect("TV quoted local escape");
    assert!(
        !rep_quoted_local.ok && rep_quoted_local.failed == 1,
        "R5 Part B #10: `%%\"@\" = ptrtoint ptr @\"taut_fn_need\\5Fpos\"` MUST revoke local linkage and fail Mismatch: {:?}",
        rep_quoted_local
    );

    // 6 (R5 #11): Reachability roots (`@codegen.used`, callbacks/closures) + Post-opt fail-closed!
    //    6a. `@codegen.used` missing from LLVM IR MUST fail `Mismatch` (not dead-pruned!).
    let used_root_src = r#"
@codegen.used
pub fn keep_me(x Int) Int { x + 1 }
pub fn main() Int { 0 }
"#;
    let used_root_prog = taut_syntax::parse(used_root_src).expect("parse codegen.used");
    let only_main_zero_ir = "define i64 @taut_fn_main() {\nentry:\n  ret i64 0\n}\n";
    let rep_used = validate_program_lowering_with_opts(&used_root_prog, only_main_zero_ir, true)
        .expect("TV codegen.used missing");
    assert!(
        !rep_used.ok && rep_used.failed == 1,
        "R5 Part B #11a: missing `@codegen.used` root MUST fail closed (`Mismatch`), got: {:?}",
        rep_used
    );
    //    6b. Callback/closure target missing from LLVM IR MUST fail `Mismatch`.
    let cb_src = r#"
fn my_cb(x Int) Int { x + 1 }
pub fn main() Int {
    let f = |v Int| my_cb(v)
    f(41)
}
"#;
    let cb_prog = taut_syntax::parse(cb_src).expect("parse closure callback");
    let rep_cb = validate_program_lowering_with_opts(&cb_prog, only_main_zero_ir, true)
        .expect("TV closure callback missing");
    assert!(
        !rep_cb.ok && rep_cb.failed >= 1,
        "R5 Part B #11b: missing closure-referenced `my_cb` MUST fail closed (`Mismatch`), got: {:?}",
        rep_cb
    );
    //    6c. Post-opt TV: missing non-local live function MUST fail `Mismatch` (not skipped!).
    let pre_id_ir = "define i64 @taut_fn_id(i64 %arg_0) {\nentry:\n  ret i64 %arg_0\n}\n";
    let rep_post_missing = validate_post_opt_ir_with_opts(
        &id_prog,
        pre_id_ir,
        "",
        "O2",
        "synthetic",
        true,
    )
    .expect("post-opt TV missing non-local");
    assert!(
        !rep_post_missing.ok && rep_post_missing.failed == 1,
        "R5 Part B #11c: missing non-local function in post-opt IR MUST fail closed (`Mismatch`), got: {:?}",
        rep_post_missing
    );
    //    6d. Post-opt TV: eligible surviving function with unsupported post-opt IR MUST fail `Mismatch`!
    let corrupt_post_id_ir = r#"
define i64 @taut_fn_id(i64 %arg_0) {
entry:
  %x = call i64 @evil_corrupted_call(i64 %arg_0)
  ret i64 %x
}
"#;
    let rep_post_corrupt = validate_post_opt_ir_with_opts(
        &id_prog,
        pre_id_ir,
        corrupt_post_id_ir,
        "O2",
        "synthetic",
        true,
    )
    .expect("post-opt TV corrupt eligible survivor");
    assert!(
        !rep_post_corrupt.ok && rep_post_corrupt.failed == 1,
        "R5 Part B #11d: eligible survivor failing post-opt TV encoding MUST fail closed (`Mismatch`), got: {:?}",
        rep_post_corrupt
    );
    //    6e. Post-opt TV positive sanity: strictly `internal` non-escaping helper inlined into `main`
    //        and eliminated in `post_opt_ir` IS justified elimination!
    let inline_src = r#"
fn add1(x Int) Int { x + 1 }
pub fn main() Int { add1(41) }
"#;
    let inline_prog = taut_syntax::parse(inline_src).expect("parse inline helper");
    let pre_inline_ir = r#"
define internal i64 @taut_fn_add1(i64 %arg_0) {
entry:
  %ov = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %arg_0, i64 1)
  %r = extractvalue { i64, i1 } %ov, 0
  %f = extractvalue { i64, i1 } %ov, 1
  br i1 %f, label %trap, label %ok
trap:
  call void @taut_rt_overflow_trap(i64 1)
  unreachable
ok:
  ret i64 %r
}
define i64 @taut_fn_main() {
entry:
  %r = call i64 @taut_fn_add1(i64 41)
  ret i64 %r
}
"#;
    let post_inline_ir = "define i64 @taut_fn_main() {\nentry:\n  ret i64 42\n}\n";
    let rep_post_inline = validate_post_opt_ir_with_opts(
        &inline_prog,
        pre_inline_ir,
        post_inline_ir,
        "O2",
        "synthetic",
        true,
    )
    .expect("post-opt TV justified internal inlining");
    assert!(
        rep_post_inline.ok && rep_post_inline.proved_mir_vs_post_opt == 1,
        "R5 Part B #11e: justified inlining of `internal` helper MUST pass post-opt TV: {:?}",
        rep_post_inline
    );

    // 7 (R5 #12): Unsupported `.cobj.*` interning + cutpoint callee handle preservation +
    //    `unnamed_addr` address-identity rejection!
    //    7a. Non-`unnamed_addr` `@.cobj.u0.99` (unsupported layout `tag = 99`) materialized in caller
    //        AND in cutpoint callee MUST yield the exact same deterministic interned handle (`1`).
    let loop_same_addr_src = r#"
pub fn loop_same_addr(n Int) Int
    requires n >= 0
{
    var i = 0
    while i < n
        invariant i >= 0
    {
        i = i + 1
    }
    1
}
"#;
    let loop_same_addr_prog = taut_syntax::parse(loop_same_addr_src).expect("parse loop_same_addr");
    let cutpoint_intern_ir = r#"
@.cobj.u0.99 = private constant { i64, i64, i64, i64 } { i64 -1, i64 99, i64 0, i64 0 }, align 8
define internal i64 @taut_fn_get_cobj_addr() {
entry:
  %p = ptrtoint ptr @.cobj.u0.99 to i64
  ret i64 %p
}
define i64 @taut_fn_loop_same_addr(i64 %arg_0) {
entry:
  %v_n_0 = alloca i64, align 8
  %v_i_0 = alloca i64, align 8
  %p_slot = alloca i64, align 8
  store i64 %arg_0, ptr %v_n_0, align 8
  store i64 0, ptr %v_i_0, align 8
  %p1 = ptrtoint ptr @.cobj.u0.99 to i64
  store i64 %p1, ptr %p_slot, align 8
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
  %a1 = load i64, ptr %p_slot, align 8
  %a2 = call i64 @taut_fn_get_cobj_addr()
  %eq = icmp eq i64 %a1, %a2
  %res = zext i1 %eq to i64
  ret i64 %res
}
"#;
    let rep_cp_intern =
        validate_program_lowering_with_opts(&loop_same_addr_prog, cutpoint_intern_ir, true)
            .expect("TV cutpoint callee interned cobj");
    assert!(
        rep_cp_intern.ok && rep_cp_intern.proved == 1,
        "R5 Part B #12a: unsupported `.cobj.*` layout MUST preserve identical interned handle across cutpoint callee: {:?}",
        rep_cp_intern
    );
    //    7b. `unnamed_addr` constant address comparison (`icmp eq` AND `sub`) MUST fail closed!
    let unnamed_cmp_ir = r#"
@.cobj.u0.1 = private unnamed_addr constant { i64, i64, i64, i64, i64, [8 x i8] } { i64 -1, i64 4, i64 1, i64 1, i64 0, [8 x i8] c"\0A\00\00\00\00\00\00\00" }, align 8
define i64 @taut_fn_ret_one(i64 %arg_0) {
entry:
  %p1 = ptrtoint ptr @.cobj.u0.1 to i64
  %p2 = ptrtoint ptr @.cobj.u0.1 to i64
  %eq = icmp eq i64 %p1, %p2
  %res = zext i1 %eq to i64
  ret i64 %res
}
"#;
    let rep_unnamed_cmp = validate_program_lowering_with_opts(&one_prog, unnamed_cmp_ir, true)
        .expect("TV unnamed_addr icmp");
    assert!(
        !rep_unnamed_cmp.ok && rep_unnamed_cmp.failed == 1,
        "R5 Part B #12b: `icmp eq` on `unnamed_addr` global MUST fail closed (LLVM may duplicate it): {:?}",
        rep_unnamed_cmp
    );
    let unnamed_sub_ir = r#"
@.cobj.u0.1 = private unnamed_addr constant { i64, i64, i64, i64, i64, [8 x i8] } { i64 -1, i64 4, i64 1, i64 1, i64 0, [8 x i8] c"\0A\00\00\00\00\00\00\00" }, align 8
define i64 @taut_fn_ret_one(i64 %arg_0) {
entry:
  %p1 = ptrtoint ptr @.cobj.u0.1 to i64
  %p2 = ptrtoint ptr @.cobj.u0.1 to i64
  %diff = sub i64 %p1, %p2
  %eq = icmp eq i64 %diff, 0
  %res = zext i1 %eq to i64
  ret i64 %res
}
"#;
    let rep_unnamed_sub = validate_program_lowering_with_opts(&one_prog, unnamed_sub_ir, true)
        .expect("TV unnamed_addr sub");
    assert!(
        !rep_unnamed_sub.ok && rep_unnamed_sub.failed == 1,
        "R5 Part B #12c: `sub` on `unnamed_addr` global MUST fail closed: {:?}",
        rep_unnamed_sub
    );
    //    7c. Positive sanity: content read (`__tn_list_get`) on `unnamed_addr` `.cobj.*` still proves!
    let ten_src = "pub fn read_ten() Int { 10 }\n";
    let ten_prog = taut_syntax::parse(ten_src).expect("parse read_ten");
    let unnamed_read_ir = r#"
@.cobj.u0.2 = private unnamed_addr constant { i64, i64, i64, i64, i64, [8 x i8] } { i64 -1, i64 4, i64 1, i64 1, i64 0, [8 x i8] c"\0A\00\00\00\00\00\00\00" }, align 8
define i64 @taut_fn_read_ten() {
entry:
  %p = ptrtoint ptr @.cobj.u0.2 to i64
  %v = call i64 @__tn_list_get(i64 %p, i64 0)
  ret i64 %v
}
"#;
    let rep_unnamed_read = validate_program_lowering_with_opts(&ten_prog, unnamed_read_ir, true)
        .expect("TV unnamed_addr content read");
    assert!(
        rep_unnamed_read.ok && rep_unnamed_read.proved == 1,
        "R5 Part B #12d: content read on `unnamed_addr` constant list MUST still prove: {:?}",
        rep_unnamed_read
    );
}

#[test]
fn tv_round6_blocks_all_nine_codex_part_b_items() {
    // 1. Item #6: Conditional callee heap writes MUST merge via `Ite` (never `or_insert` dropping
    //    conditional mutations so callers falsely observe the pre-call value `0`!).
    let cond_zero_prog = taut_syntax::parse("pub fn cond_mut(c Int) Int { 0 }\n").unwrap();
    let cond_real_prog =
        taut_syntax::parse("pub fn cond_mut(c Int) Int { if c != 0 { 1 } else { 0 } }\n").unwrap();
    let cond_mut_ir = r#"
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
  call void @__tn_slot_set_prim(i64 %h, i64 0, i64 0)
  %ign = call i64 @taut_fn_maybe_mut(i64 %h, i64 %arg_0)
  %v = call i64 @__tn_slot_get(i64 %h, i64 0)
  ret i64 %v
}
"#;
    let rep_cm_zero =
        validate_program_lowering_with_opts(&cond_zero_prog, cond_mut_ir, true).unwrap();
    assert!(
        !rep_cm_zero.ok && rep_cm_zero.failed == 1,
        "R6 Part B #6: conditional callee heap write MUST NOT be certified equivalent to constant 0: {:?}",
        rep_cm_zero
    );
    let rep_cm_real =
        validate_program_lowering_with_opts(&cond_real_prog, cond_mut_ir, true).unwrap();
    assert!(
        rep_cm_real.ok && rep_cm_real.proved == 1,
        "R6 Part B #6 positive: conditional callee heap write MUST prove equivalent to `if c != 0 {{ 1 }} else {{ 0 }}`: {:?}",
        rep_cm_real
    );

    // 2. Item #7: Branch-local aggregate allocations inside a loop cutpoint MUST use disjoint
    //    monotonic `agg_id`s so merging sibling break-exits NEVER overwrites branch 2's fields
    //    with branch 1's fields!
    let loop_agg_src = r#"
pub fn loop_agg_branch(n Int, c Int) Int {
    var i = 0
    while i < n {
        if c == 0 {
            break
        }
        break
    }
    0
}
"#;
    let loop_agg_prog = taut_syntax::parse(loop_agg_src).unwrap();
    let loop_agg_ir = r#"
define i64 @taut_fn_loop_agg_branch(i64 %arg_0, i64 %arg_1) {
entry:
  %v_n_0 = alloca i64
  %v_c_1 = alloca i64
  %v_i_2 = alloca i64
  %agg_slot = alloca { i64, i1 }
  store i64 %arg_0, ptr %v_n_0
  store i64 %arg_1, ptr %v_c_1
  store i64 0, ptr %v_i_2
  %z0 = insertvalue { i64, i1 } undef, i64 0, 0
  %z1 = insertvalue { i64, i1 } %z0, i1 false, 1
  store { i64, i1 } %z1, ptr %agg_slot
  br label %hdr
hdr:
  %iv = load i64, ptr %v_i_2
  %nv = load i64, ptr %v_n_0
  %cmp = icmp slt i64 %iv, %nv
  br i1 %cmp, label %body, label %exit
body:
  %cv = load i64, ptr %v_c_1
  %cz = icmp ne i64 %cv, 0
  br i1 %cz, label %b_then, label %b_else
b_then:
  %a0 = insertvalue { i64, i1 } undef, i64 0, 0
  %a1 = insertvalue { i64, i1 } %a0, i1 false, 1
  store { i64, i1 } %a1, ptr %agg_slot
  br label %exit
b_else:
  %b0 = insertvalue { i64, i1 } undef, i64 7, 0
  %b1 = insertvalue { i64, i1 } %b0, i1 false, 1
  store { i64, i1 } %b1, ptr %agg_slot
  br label %exit
exit:
  %ld = load { i64, i1 }, ptr %agg_slot
  %fv = extractvalue { i64, i1 } %ld, 0
  ret i64 %fv
}
"#;
    let rep_loop_agg =
        validate_program_lowering_with_opts(&loop_agg_prog, loop_agg_ir, false).unwrap();
    assert!(
        !rep_loop_agg.ok && rep_loop_agg.failed == 1,
        "R6 Part B #7a: branch-cloned aggregate IDs in loop cutpoint MUST fail closed and reject mismatch: {:?}",
        rep_loop_agg
    );
    //    7b. Direct check on `llvm_eval` symbolic branch merge: sibling branches allocating fresh
    //    aggregates and returning a merged value (or writing to an aggregate slot and loading in a
    //    shared merge block) MUST allocate disjoint `agg_id`s and preserve branch 2's field = 7!
    let agg_branch_zero_prog = taut_syntax::parse("pub fn agg_br(c Int) Int { 0 }\n").unwrap();
    let agg_branch_real_prog =
        taut_syntax::parse("pub fn agg_br(c Int) Int { if c != 0 { 0 } else { 7 } }\n").unwrap();
    let agg_branch_ir = r#"
define i64 @taut_fn_agg_br(i64 %arg_0) {
entry:
  %slot = alloca { i64, i1 }
  %cz = icmp ne i64 %arg_0, 0
  br i1 %cz, label %b_then, label %b_else
b_then:
  %a0 = insertvalue { i64, i1 } undef, i64 0, 0
  %a1 = insertvalue { i64, i1 } %a0, i1 false, 1
  store { i64, i1 } %a1, ptr %slot
  br label %merge
b_else:
  %b0 = insertvalue { i64, i1 } undef, i64 7, 0
  %b1 = insertvalue { i64, i1 } %b0, i1 false, 1
  store { i64, i1 } %b1, ptr %slot
  br label %merge
merge:
  %ld = load { i64, i1 }, ptr %slot
  %fv = extractvalue { i64, i1 } %ld, 0
  ret i64 %fv
}
"#;
    let rep_ab_zero =
        validate_program_lowering_with_opts(&agg_branch_zero_prog, agg_branch_ir, true).unwrap();
    assert!(
        !rep_ab_zero.ok && rep_ab_zero.failed == 1,
        "R6 Part B #7b: sibling branch aggregate allocs MUST NOT collide onto branch 1's 0: {:?}",
        rep_ab_zero
    );
    let rep_ab_real =
        validate_program_lowering_with_opts(&agg_branch_real_prog, agg_branch_ir, true).unwrap();
    assert!(
        rep_ab_real.ok && rep_ab_real.proved == 1,
        "R6 Part B #7c: sibling branch aggregate allocs MUST prove exact `if c != 0 {{ 0 }} else {{ 7 }}`: {:?}",
        rep_ab_real
    );
    //    7d. Direct check on `loop_cutpoint::merge_opt_llvm_mem` / `eval_llvm_segment_block`:
    //    evaluating `body` -> `exit` directly verifies `break_mem` holds TWO distinct `agg_id`s!
    let parsed_la = super::llvm_eval::parse_all_llvm_fns(loop_agg_ir);
    let la_fn = &parsed_la["taut_fn_loop_agg_branch"];
    let mut la_regs = BTreeMap::new();
    la_regs.insert("%arg_0".to_string(), BvExpr::Param(0));
    la_regs.insert("%arg_1".to_string(), BvExpr::Param(1));
    let mut la_mem = Box::new(super::llvm_eval::LlvmMemState::new_for_fn(la_fn));
    la_mem.ptr_map.insert("%v_c_1".into(), ("%v_c_1".into(), 0));
    la_mem.slots.insert("%v_c_1".into(), BvExpr::Param(1));
    la_mem.ptr_map.insert("%agg_slot".into(), ("%agg_slot".into(), 0));
    let mut la_assumes = Vec::new();
    let seg_out = super::loop_cutpoint::eval_llvm_segment_block_for_test(
        &parsed_la,
        &la_fn.blocks,
        "body",
        Some("hdr"),
        Some("exit"),
        la_regs,
        la_mem,
        &mut la_assumes,
    )
    .expect("eval_llvm_segment_block on body");
    let bm = seg_out.break_mem.expect("expected merged break_mem");
    let slot_h = bm
        .agg_slot_handles
        .get("%agg_slot")
        .expect("expected merged %agg_slot handle");
    let extracted = super::llvm_eval::eval_llvm_sym_handle(slot_h, &|aid| {
        bm.agg_fields.get(&(aid, 0)).cloned()
    })
    .expect("expected both branch agg_ids present in bm.agg_fields");
    assert_ne!(
        extracted,
        BvExpr::Const(0),
        "R6 Part B #7d: merged cutpoint break_mem MUST NOT collapse branch 2's field=7 into Const(0), got {:?}",
        extracted
    );

    // 3. Item #8: Aggregate store/load mixing implicit alignment (`ptr %slot`) and explicit
    //    alignment (`ptr %slot, align 8`) MUST map to the exact same slot key!
    let f42_prog = taut_syntax::parse("pub fn ret_42() Int { 42 }\n").unwrap();
    let agg_align_ir = r#"
define i64 @taut_fn_ret_42() {
entry:
  %slot = alloca { i64, i1 }
  %ok0 = insertvalue { i64, i1 } undef, i64 42, 0
  %ok1 = insertvalue { i64, i1 } %ok0, i1 false, 1
  store { i64, i1 } %ok1, ptr %slot
  %bad0 = insertvalue { i64, i1 } undef, i64 poison, 0
  %bad1 = insertvalue { i64, i1 } %bad0, i1 false, 1
  store { i64, i1 } %bad1, ptr %slot, align 8
  %ld = load { i64, i1 }, ptr %slot
  %v = extractvalue { i64, i1 } %ld, 0
  ret i64 %v
}
"#;
    let rep_agg_align =
        validate_program_lowering_with_opts(&f42_prog, agg_align_ir, true).unwrap();
    assert!(
        !rep_agg_align.ok && rep_agg_align.failed == 1,
        "R6 Part B #8: `store ... ptr %slot, align 8` poison overwrite MUST clobber `ptr %slot` and fail closed: {:?}",
        rep_agg_align
    );

    // 4. Item #9: `ptrtoint ptr poison/undef to i64` MUST fail closed in BOTH `llvm_eval` & `loop_cutpoint`!
    let one_prog = taut_syntax::parse("pub fn ret_one() Int { 1 }\n").unwrap();
    for bad_ptr in ["poison", "undef"] {
        let p2i_bad_ir = format!(
            r#"
define i64 @taut_fn_ret_one() {{
entry:
  %p = ptrtoint ptr {bad_ptr} to i64
  %eq = icmp eq i64 %p, %p
  %r = zext i1 %eq to i64
  ret i64 %r
}}
"#
        );
        let rep_p2i =
            validate_program_lowering_with_opts(&one_prog, &p2i_bad_ir, true).unwrap();
        assert!(
            !rep_p2i.ok && rep_p2i.failed == 1,
            "R6 Part B #9a: `ptrtoint ptr {}` in llvm_eval MUST fail closed: {:?}",
            bad_ptr,
            rep_p2i
        );
    }
    let loop_p2i_src = r#"
pub fn loop_p2i(n Int) Int {
    var i = 0
    while i < n {
        i = i + 1
    }
    i
}
"#;
    let loop_p2i_prog = taut_syntax::parse(loop_p2i_src).unwrap();
    let loop_p2i_clean_ir = r#"
define i64 @taut_fn_loop_p2i(i64 %arg_0) {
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
  br label %hdr
exit:
  %res = load i64, ptr %v_i_1
  ret i64 %res
}
"#;
    let rep_loop_clean =
        validate_program_lowering_with_opts(&loop_p2i_prog, loop_p2i_clean_ir, false).unwrap();
    assert!(
        rep_loop_clean.ok && rep_loop_clean.proved == 1,
        "R6 Part B #9b control: clean loop_p2i MUST prove equivalent: {:?}",
        rep_loop_clean
    );
    let loop_p2i_ir = loop_p2i_clean_ir.replace(
        "  %iv_b = load i64, ptr %v_i_1",
        "  %dead_p = ptrtoint ptr poison to i64\n  %iv_b = load i64, ptr %v_i_1",
    );
    let rep_loop_p2i =
        validate_program_lowering_with_opts(&loop_p2i_prog, &loop_p2i_ir, false).unwrap();
    assert!(
        !rep_loop_p2i.ok
            && rep_loop_p2i.failed == 1
            && matches!(
                &rep_loop_p2i.functions[0].status,
                TvStatus::Mismatch { counterexample } if counterexample.contains("ptrtoint ptr poison")
            ),
        "R6 Part B #9b: `ptrtoint ptr poison` inside loop_cutpoint MUST fail specifically on poison: {:?}",
        rep_loop_p2i
    );

    // 5. Item #10: Indirect call through quoted local pointer `%"@llvm.sadd.with.overflow.i64"`
    //    MUST NOT spoof the overflow intrinsic!
    let add1_prog = taut_syntax::parse("pub fn add_one(x Int) Int { x + 1 }\n").unwrap();
    let spoof_intrinsic_ir = r#"
define i64 @taut_fn_add_one(i64 %arg_0) {
entry:
  %"@llvm.sadd.with.overflow.i64" = inttoptr i64 %arg_0 to ptr
  %t = call { i64, i1 } %"@llvm.sadd.with.overflow.i64"(i64 %arg_0, i64 1)
  %v = extractvalue { i64, i1 } %t, 0
  %ov = extractvalue { i64, i1 } %t, 1
  br i1 %ov, label %trap, label %ok
trap:
  call void @taut_rt_overflow_trap()
  unreachable
ok:
  ret i64 %v
}
"#;
    let rep_spoof =
        validate_program_lowering_with_opts(&add1_prog, spoof_intrinsic_ir, true).unwrap();
    assert!(
        !rep_spoof.ok && rep_spoof.failed == 1,
        "R6 Part B #10: indirect call through `%%\"@llvm.sadd.with.overflow.i64\"` MUST NOT match overflow intrinsic: {:?}",
        rep_spoof
    );

    // 6. Item #11: Post-Opt TV replacing an unbounded loop (where bounded MIR & Pre-Opt both
    //    hit the loop visit budget) with a bogus encodable `ret i64 99` MUST fail closed!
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
    let bogus_post_sum_ir = r#"
define i64 @taut_fn_sum_to(i64 %arg_0) {
entry:
  ret i64 99
}
"#;
    let rep_post_bogus = validate_post_opt_ir_with_opts(
        &sum_loop_prog,
        &pre_sum_ir,
        bogus_post_sum_ir,
        "O2",
        "synthetic-buggy-opt",
        true,
    )
    .unwrap();
    assert!(
        !rep_post_bogus.ok && rep_post_bogus.failed == 1,
        "R6 Part B #11: bogus Post-Opt `ret i64 99` replacing unbounded loop MUST fail closed, not skip: {:?}",
        rep_post_bogus
    );

    // 7. Item #12: Zero-length object capacity (header word 3) MUST be modeled as `1` (matching
    //    `ir_module.rs:1306` and `taut_perceus_core.c:916`), NOT `0`!
    let zero_prog = taut_syntax::parse("pub fn ret_zero() Int { 0 }\n").unwrap();
    let unit_enum_cap_zero_ir = r#"
@.unit_enum.0 = private constant { i64, i64, i64, i64, i64, i64 } { i64 -1, i64 0, i64 0, i64 1, i64 0, i64 0 }, align 8
define i64 @taut_fn_ret_zero() {
entry:
  %cp = getelementptr i64, ptr @.unit_enum.0, i64 3
  %cap = load i64, ptr %cp
  ret i64 %cap
}
"#;
    let rep_ue_zero =
        validate_program_lowering_with_opts(&zero_prog, unit_enum_cap_zero_ir, true).unwrap();
    assert!(
        !rep_ue_zero.ok && rep_ue_zero.failed == 1,
        "R6 Part B #12a: `@.unit_enum.0` word 3 (`cap`) is 1, MUST reject equivalence with 0: {:?}",
        rep_ue_zero
    );
    let unit_enum_cap_one_ir = unit_enum_cap_zero_ir.replace("@taut_fn_ret_zero", "@taut_fn_ret_one");
    let rep_ue_one =
        validate_program_lowering_with_opts(&one_prog, &unit_enum_cap_one_ir, true).unwrap();
    assert!(
        rep_ue_one.ok && rep_ue_one.proved == 1,
        "R6 Part B #12b: `@.unit_enum.0` word 3 (`cap`) MUST prove equal to 1: {:?}",
        rep_ue_one
    );
    let rc_alloc0_cap_zero_ir = r#"
define i64 @taut_fn_ret_zero() {
entry:
  %h = call i64 @taut_rc_alloc(i64 4, i64 0)
  %p = inttoptr i64 %h to ptr
  %cp = getelementptr i64, ptr %p, i64 3
  %cap = load i64, ptr %cp
  ret i64 %cap
}
"#;
    let rep_alloc0_zero =
        validate_program_lowering_with_opts(&zero_prog, rc_alloc0_cap_zero_ir, true).unwrap();
    assert!(
        !rep_alloc0_zero.ok && rep_alloc0_zero.failed == 1,
        "R6 Part B #12c: `taut_rc_alloc(4, 0)` word 3 (`cap`) is 1, MUST reject equivalence with 0: {:?}",
        rep_alloc0_zero
    );
    let rc_alloc0_cap_one_ir = rc_alloc0_cap_zero_ir.replace("@taut_fn_ret_zero", "@taut_fn_ret_one");
    let rep_alloc0_one =
        validate_program_lowering_with_opts(&one_prog, &rc_alloc0_cap_one_ir, true).unwrap();
    assert!(
        rep_alloc0_one.ok && rep_alloc0_one.proved == 1,
        "R6 Part B #12d: `taut_rc_alloc(4, 0)` word 3 (`cap`) MUST prove equal to 1: {:?}",
        rep_alloc0_one
    );

    // 8. Item #13: Quoted globals containing spaces MUST NOT truncate at whitespace, AND derived
    //    GEP addresses outside the 64 KiB synthetic window MUST retain `unnamed_addr` provenance!
    let quoted_space_ir = r#"
@"foo bar" = private constant i64 1, align 8
@"foo baz" = private constant i64 2, align 8
define i64 @taut_fn_ret_one() {
entry:
  %a = ptrtoint ptr @"foo bar" to i64
  %b = ptrtoint ptr @"foo baz" to i64
  %eq = icmp eq i64 %a, %b
  %r = zext i1 %eq to i64
  ret i64 %r
}
"#;
    let rep_qspace_one =
        validate_program_lowering_with_opts(&one_prog, quoted_space_ir, true).unwrap();
    assert!(
        !rep_qspace_one.ok && rep_qspace_one.failed == 1,
        "R6 Part B #13a: distinct quoted globals `@\"foo bar\"` and `@\"foo baz\"` MUST NOT conflate: {:?}",
        rep_qspace_one
    );
    let quoted_space_zero_ir = quoted_space_ir.replace("@taut_fn_ret_one", "@taut_fn_ret_zero");
    let rep_qspace_zero =
        validate_program_lowering_with_opts(&zero_prog, &quoted_space_zero_ir, true).unwrap();
    assert!(
        rep_qspace_zero.ok && rep_qspace_zero.proved == 1,
        "R6 Part B #13b: distinct quoted globals `@\"foo bar\"` vs `@\"foo baz\"` MUST prove unequal (0): {:?}",
        rep_qspace_zero
    );
    let far_gep_unnamed_ir = r#"
@"my unnamed" = private unnamed_addr constant [16 x i64] zeroinitializer, align 8
@"other g" = private constant i64 0, align 8
define i64 @taut_fn_ret_zero() {
entry:
  %p = getelementptr i8, ptr @"my unnamed", i64 131072
  %a = ptrtoint ptr %p to i64
  %b = ptrtoint ptr @"other g" to i64
  %eq = icmp eq i64 %a, %b
  %r = zext i1 %eq to i64
  ret i64 %r
}
"#;
    let rep_far_gep =
        validate_program_lowering_with_opts(&zero_prog, far_gep_unnamed_ir, true).unwrap();
    assert!(
        !rep_far_gep.ok && rep_far_gep.failed == 1,
        "R6 Part B #13c: derived GEP (+128 KiB > 64 KiB) from quoted `unnamed_addr` global MUST retain taint and fail closed: {:?}",
        rep_far_gep
    );

    // 9. Item #14: A harmless string literal matching a dead private function's name MUST NOT
    //    mark that legitimately pruned function as reachable and fail validation!
    let dead_str_src = r#"
fn dead_helper() Int { 42 }
pub fn main() Int {
    let tag = "dead_helper"
    if len(tag) >= 0 { 7 } else { 0 }
}
"#;
    let dead_str_prog = taut_syntax::parse(dead_str_src).unwrap();
    // Only `@taut_fn_main` is emitted; `@taut_fn_dead_helper` was legitimately dead-pruned!
    let pruned_main_only_ir = r#"
define i64 @taut_fn_main() {
entry:
  ret i64 7
}
"#;
    let rep_dead_str =
        validate_program_lowering_with_opts(&dead_str_prog, pruned_main_only_ir, true).unwrap();
    assert!(
        rep_dead_str.ok && rep_dead_str.failed == 0,
        "R6 Part B #14: harmless string literal \"dead_helper\" MUST NOT cause legitimately pruned `dead_helper` to fail TV: {:?}",
        rep_dead_str
    );
}
