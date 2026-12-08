use super::*;
use crate::llvm_aot::emit_llvm_ir_with_options;

#[test]
fn translation_validation_proves_valid_lowering_and_catches_fault_injection() {
    let src = r#"
pub pure fn clamp_and_mix(a Int, b Int) Int {
var x = (a + b) * 3 - (a ^ b)
if x < 0 {
    x = -x + 1
} else {
    x = x + 7
}
x
}

pub pure fn abs_diff(a Int, b Int) Int {
if a >= b {
    a - b
} else {
    b - a
}
}

pub fn main() Int {
clamp_and_mix(10, 20) + abs_diff(5, 12)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");

    // 1. Positive: real Taut -> LLVM IR lowering MUST pass `QF_BV` equivalence for every scalar fn!
    let rep = validate_program_lowering(&prog, &ir).expect("run TV");
    assert!(rep.ok, "valid lowering failed translation validation: {:?}", rep);
    assert!(
        rep.proved >= 2,
        "expected at least 2 proved functions (`clamp_and_mix`, `abs_diff`), got: {:?}",
        rep
    );

    // 2. Fault Injection #1: corrupt `sub` -> `add` inside `abs_diff` -> MUST FAIL CLOSED with counterexample!
    let bad_ir = if ir.contains("call { i64, i1 } @llvm.ssub.with.overflow.i64(") {
        ir.replacen(
            "call { i64, i1 } @llvm.ssub.with.overflow.i64(",
            "call { i64, i1 } @llvm.sadd.with.overflow.i64(",
            1,
        )
    } else {
        ir.replacen("sub i64", "add i64", 1)
    };
    assert_ne!(bad_ir, ir, "expected to inject fault into sub i64 / ssub.with.overflow");
    let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("run TV on corrupted IR");
    assert!(
        !rep_bad.ok && rep_bad.failed >= 1,
        "fault-injected `sub -> add` miscompilation MUST be caught: {:?}",
        rep_bad
    );
    let mismatch = rep_bad
        .functions
        .iter()
        .find(|f| matches!(f.status, TvStatus::Mismatch { .. }))
        .expect("expected concrete mismatch");
    if let TvStatus::Mismatch { counterexample } = &mismatch.status {
        assert!(
            counterexample.contains("mir_ret") && counterexample.contains("llvm_ret"),
            "expected concrete counterexample values, got: {}",
            counterexample
        );
    }

    // 3. Fault Injection #2: corrupt `icmp sge` -> `icmp sgt` (off-by-one) or `icmp slt` -> `icmp sle`!
    let bad_cmp_ir = ir.replacen("icmp slt i64", "icmp sle i64", 1);
    assert_ne!(bad_cmp_ir, ir, "expected to inject icmp fault");
    let rep_bad_cmp =
        validate_program_lowering(&prog, &bad_cmp_ir).expect("run TV on corrupted icmp");
    assert!(
        !rep_bad_cmp.ok && rep_bad_cmp.failed >= 1,
        "fault-injected `slt -> sle` boundary miscompilation MUST be caught: {:?}",
        rep_bad_cmp
    );
}

#[test]
fn translation_validation_proves_bounded_while_and_multi_arm_match_and_skips_unbounded() {
    let src = r#"
pub pure fn mix_rounds(x Int, y Int) Int {
var acc = x ^ y
var i = 0
while i < 6 {
    acc = (acc * 3 + i) ^ (y + i)
    i += 1
}
acc
}

pub pure fn classify_code(code Int, bonus Int) Int {
match code {
    0 => bonus + 1
    1 | 2 => bonus * 2 + 10
    3 => bonus - 7
    4 => (bonus ^ 15) + 3
    _ => bonus
}
}

pub pure fn unbounded_sum(n Int) Int {
var acc = 0
var i = 0
while i < n {
    acc += i
    i += 1
}
acc
}

pub fn main() Int {
mix_rounds(7, 13) + classify_code(2, 5) + unbounded_sum(4)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
    let rep = validate_program_lowering(&prog, &ir).expect("run TV");
    assert!(
        rep.ok,
        "valid bounded-while and multi-arm match lowering must pass TV: {:?}",
        rep
    );

    let mix_res = rep
        .functions
        .iter()
        .find(|f| f.fn_name == "mix_rounds")
        .expect("mix_rounds result");
    assert_eq!(
        mix_res.status,
        TvStatus::ProvedEquivalent,
        "bounded 6-round while loop should be proved QF_BV equivalent: {:?}",
        mix_res
    );

    let match_res = rep
        .functions
        .iter()
        .find(|f| f.fn_name == "classify_code")
        .expect("classify_code result");
    assert_eq!(
        match_res.status,
        TvStatus::ProvedEquivalent,
        "multi-arm match should be proved QF_BV equivalent: {:?}",
        match_res
    );

    let unb_res = rep
        .functions
        .iter()
        .find(|f| f.fn_name == "unbounded_sum")
        .expect("unbounded_sum result");
    assert_eq!(
        unb_res.status,
        TvStatus::ProvedEquivalent,
        "unbounded symbolic `while i < n` loop MUST be proved QF_BV equivalent via inductive loop-cutpoint simulation: {:?}",
        unb_res
    );

    // Fault injection #1: corrupt bounded loop trip condition `slt` -> `sle` in `mix_rounds`!
    let bad_loop_ir = ir.replacen("icmp slt i64", "icmp sle i64", 1);
    assert_ne!(bad_loop_ir, ir, "expected icmp slt in mix_rounds");
    let rep_bad = validate_program_lowering(&prog, &bad_loop_ir).expect("run TV on buggy loop");
    assert!(
        !rep_bad.ok
            && rep_bad
                .functions
                .iter()
                .any(|f| f.fn_name == "mix_rounds" && matches!(f.status, TvStatus::Mismatch { .. })),
        "off-by-one loop bound miscompilation MUST be caught as Mismatch: {:?}",
        rep_bad
    );

    // Fault injection #2: corrupt unbounded loop body (`add` -> `sub` inside `unbounded_sum`) -> MUST be caught!
    let unb_start = ir.find("@taut_fn_unbounded_sum").expect("unbounded_sum in IR");
    let (head, tail) = ir.split_at(unb_start);
    let bad_tail = if tail.contains("@llvm.sadd.with.overflow.i64(") {
        tail.replacen("@llvm.sadd.with.overflow.i64(", "@llvm.ssub.with.overflow.i64(", 1)
    } else {
        tail.replacen("add i64", "sub i64", 1)
    };
    let bad_unb_ir = format!("{}{}", head, bad_tail);
    assert_ne!(bad_unb_ir, ir, "expected add i64 / sadd.with.overflow in unbounded_sum");
    let rep_bad_unb = validate_program_lowering(&prog, &bad_unb_ir).expect("run TV on buggy unbounded loop");
    assert!(
        !rep_bad_unb.ok
            && rep_bad_unb
                .functions
                .iter()
                .any(|f| f.fn_name == "unbounded_sum" && matches!(f.status, TvStatus::Mismatch { .. })),
        "unbounded loop body miscompilation MUST be caught as Mismatch: {:?}",
        rep_bad_unb
    );
}

#[test]
fn translation_validation_proves_signed_arithmetic_shr_and_catches_lshr_bug() {
    let src = r#"
pub pure fn signed_shr_const(x Int) Int {
x >> 3
}

pub pure fn signed_shr_masked(x Int, k Int) Int {
x >> (k & 63)
}

pub fn main() Int {
signed_shr_const(-16) + signed_shr_masked(-32, 2)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
    assert!(ir.contains("ashr i64"), "signed Int `>>` MUST emit `ashr i64`, got:\n{}", ir);
    let rep = validate_program_lowering(&prog, &ir).expect("run TV");
    assert!(rep.ok, "signed `>>` lowering MUST prove QF_BV equivalent: {:?}", rep);
    for fname in ["signed_shr_const", "signed_shr_masked"] {
        let r = rep.functions.iter().find(|f| f.fn_name == fname).expect(fname);
        assert_eq!(r.status, TvStatus::ProvedEquivalent, "expected {} proved: {:?}", fname, r);
    }
    // Fault injection: corrupt `ashr i64` -> `lshr i64` (the old P0 bug!) -> MUST be caught!
    let bad_ir = ir.replacen("ashr i64", "lshr i64", 1);
    assert_ne!(bad_ir, ir);
    let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("run TV on lshr bug");
    assert!(
        !rep_bad.ok && rep_bad.failed >= 1,
        "corrupting signed `ashr` to unsigned `lshr` MUST be caught as Mismatch: {:?}",
        rep_bad
    );
}

#[test]
fn perceus_rc_balance_audit_passes_valid_ir_and_catches_double_release() {
    let src = r#"
pub fn make_text(n Int) Text {
let a = "hello"
let b = a ++ "_world"
if n > 0 { b } else { a }
}
pub fn main() Int {
len(make_text(1))
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
    let audit = audit_llvm_ir_rc_balance(&ir);
    assert!(
        audit.ok && audit.functions_audited >= 2,
        "valid Perceus LLVM IR must pass RC balance audit: {:?}",
        audit
    );

    // Fault injection: duplicate an existing `@__tn_rc_dec(i64 %...)` call -> MUST fail closed!
    let mut injected = String::new();
    let mut did_inject = false;
    for line in ir.lines() {
        injected.push_str(line);
        injected.push('\n');
        if !did_inject && line.trim().starts_with("call void @__tn_rc_dec(i64 %") {
            injected.push_str(line);
            injected.push('\n');
            did_inject = true;
        }
    }
    assert!(did_inject, "expected at least one @__tn_rc_dec call in emitted IR");
    let bad_audit = audit_llvm_ir_rc_balance(&injected);
    assert!(
        !bad_audit.ok && !bad_audit.violations.is_empty(),
        "fault-injected double @__tn_rc_dec MUST be caught by Perceus RC balance audit: {:?}",
        bad_audit
    );
}

#[test]
fn perceus_cfg_inter_block_audit_catches_cross_block_double_release_and_uaf() {
    // 1. Cross-block double-release: `then` releases `%x`, `merge` releases `%x` AGAIN!
    let cross_double = r#"
define i64 @taut_fn_cross_double(i64 %x, i1 %c) {
entry:
  br i1 %c, label %then, label %else
then:
  call void @__tn_rc_dec(i64 %x)
  br label %merge
else:
  br label %merge
merge:
  call void @__tn_rc_dec(i64 %x)
  ret i64 0
}
"#;
    let rep_dbl = audit_llvm_ir_rc_balance(cross_double);
    assert!(
        !rep_dbl.ok && rep_dbl.violations.iter().any(|v| v.block == "merge" && v.reason.contains("double Perceus release")),
        "cross-block double release MUST be caught in `merge`, got {:?}",
        rep_dbl
    );

    // 2. Cross-block use-after-release: `then` releases `%x`, `merge` passes `%x` to a runtime call!
    let cross_uaf = r#"
define i64 @taut_fn_cross_uaf(i64 %x, i1 %c) {
entry:
  br i1 %c, label %then, label %else
then:
  call void @__tn_rc_dec(i64 %x)
  br label %merge
else:
  br label %merge
merge:
  %n = call i64 @__tn_text_len(i64 %x)
  ret i64 %n
}
"#;
    let rep_uaf = audit_llvm_ir_rc_balance(cross_uaf);
    assert!(
        !rep_uaf.ok && rep_uaf.violations.iter().any(|v| v.block == "merge" && v.reason.contains("use-after-release")),
        "cross-block use-after-release MUST be caught in `merge`, got {:?}",
        rep_uaf
    );

    // 3. Valid cross-block retain-then-release: `entry` retains `%x`, `then` releases extra ref, `merge` safely uses `%x`!
    let valid_cross = r#"
define i64 @taut_fn_valid_cross(i64 %x, i1 %c) {
entry:
  call void @__tn_rc_inc(i64 %x)
  br i1 %c, label %then, label %else
then:
  call void @__tn_rc_dec(i64 %x)
  br label %merge
else:
  br label %merge
merge:
  %n = call i64 @__tn_text_len(i64 %x)
  call void @__tn_rc_dec(i64 %x)
  ret i64 %n
}
"#;
    let rep_ok = audit_llvm_ir_rc_balance(valid_cross);
    assert!(
        rep_ok.ok,
        "valid cross-block retain/release must pass CFG RC audit with 0 false positives, got {:?}",
        rep_ok
    );
}

#[test]
fn translation_validation_proves_helper_calls_nested_loops_and_scalar_records() {
    let src = r#"
pub record Pair {
x Int
y Int
}

pub pure fn step_mix(a Int, b Int) Int {
(a * 5 + b) ^ 17
}

pub pure fn call_and_record(a Int, b Int) Int {
let p = Pair { x = step_mix(a, b), y = a - b }
p.x * 2 + p.y
}

pub pure fn nested_unbounded_outer_bounded_inner(n Int, seed Int) Int {
var acc = seed
var i = 0
while i < n {
    var j = 0
    while j < 4 {
        acc += step_mix(i, j)
        j += 1
    }
    i += 1
}
acc
}

pub fn main() Int {
call_and_record(7, 3) + nested_unbounded_outer_bounded_inner(5, 1)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
    let rep = validate_program_lowering(&prog, &ir).expect("run TV");
    assert!(rep.ok, "valid helper/record/nested-loop lowering must pass TV: {:?}", rep);

    for name in ["step_mix", "call_and_record", "nested_unbounded_outer_bounded_inner"] {
        let r = rep
            .functions
            .iter()
            .find(|f| f.fn_name == name)
            .unwrap_or_else(|| panic!("missing TV result for {}", name));
        assert_eq!(
            r.status,
            TvStatus::ProvedEquivalent,
            "expected `{}` proved QF_BV equivalent, got {:?}",
            name,
            r
        );
    }

    // Fault injection inside helper `step_mix` (`xor` -> `or`) MUST propagate and fail `call_and_record` & `nested`!
    let bad_ir = ir.replacen("xor i64", "or i64", 1);
    assert_ne!(bad_ir, ir, "expected xor i64 in step_mix");
    let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("run TV on buggy helper");
    assert!(
        !rep_bad.ok && rep_bad.failed >= 2,
        "corrupted helper `step_mix` MUST fail BOTH helper and callers/nested loop, got {:?}",
        rep_bad
    );
}

#[test]
fn translation_validation_proves_break_continue_enums_and_ieee754_floats_with_fault_injection() {
    let src = r#"
pub enum Shape {
Circle(Int)
Rect(Int, Int)
Empty
}

pub pure fn loop_break_and_continue(n Int, limit Int) Int {
var acc = 0
var i = 0
while i < n {
    i += 1
    if i == 3 {
        continue
    }
    if i > limit {
        acc += 100
        break
    }
    acc += i
}
acc
}

pub pure fn enum_option_result_and_adt(x Int, y Int) Int {
let opt = if x > 0 { Some(x * 3) } else { None }
let a = match opt {
    Some(v) => v + 1
    None => -7
}
let res = if y >= 0 { Ok(y + 5) } else { Err(y - 2) }
let b = match res {
    Ok(v) => v * 2
    Err(e) => e ^ 15
}
let sh = if x > y {
    Shape.Rect(x, y)
} else if x == y {
    Shape.Circle(x)
} else {
    Shape.Empty
}
let c = match sh {
    Shape.Rect(w, h) => w * 3 + h
    Shape.Circle(r) => r * 5
    Shape.Empty => 0
}
a + b + c
}

pub pure fn ieee754_float_branch(a Float, b Float) Float {
if a < b {
    (a + b) * 2.5
} else {
    -(a - b) / 2.0
}
}

pub fn main() Int {
let s = loop_break_and_continue(20, 10) + enum_option_result_and_adt(4, 3)
let f = ieee754_float_branch(1.5, 2.5)
if f > 0.0 { s } else { 0 }
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
    let rep = validate_program_lowering(&prog, &ir).expect("run TV");
    assert!(
        rep.ok,
        "valid break/continue, Option/Result/Enum, and Float lowering MUST pass TV: {:?}",
        rep
    );
    for name in [
        "loop_break_and_continue",
        "enum_option_result_and_adt",
        "ieee754_float_branch",
    ] {
        let r = rep
            .functions
            .iter()
            .find(|f| f.fn_name == name)
            .unwrap_or_else(|| panic!("missing TV result for {}", name));
        assert_eq!(
            r.status,
            TvStatus::ProvedEquivalent,
            "expected `{}` proved equivalent, got {:?}",
            name,
            r
        );
    }

    // Fault Injection #1: corrupt `break` condition `icmp sgt i64` -> `icmp sge i64` inside `loop_break_and_continue`!
    let loop_start = ir.find("@taut_fn_loop_break_and_continue").expect("loop fn");
    let (lh, lt) = ir.split_at(loop_start);
    let bad_brk_ir = format!("{}{}", lh, lt.replacen("icmp sgt i64", "icmp sge i64", 1));
    assert_ne!(bad_brk_ir, ir, "expected icmp sgt i64 in loop_break_and_continue");
    let rep_brk = validate_program_lowering(&prog, &bad_brk_ir).expect("TV on bad break");
    assert!(
        !rep_brk.ok
            && rep_brk
                .functions
                .iter()
                .any(|f| f.fn_name == "loop_break_and_continue" && matches!(f.status, TvStatus::Mismatch { .. })),
        "corrupted break guard MUST fail TV as Mismatch: {:?}",
        rep_brk
    );

    // Fault Injection #2: corrupt enum payload extraction `@__tn_slot_get(..., i64 1)` -> `i64 0` in `enum_option_result_and_adt`!
    let enum_start = ir.find("@taut_fn_enum_option_result_and_adt").expect("enum fn");
    let (eh, et) = ir.split_at(enum_start);
    let mut did_corrupt_slot = false;
    let bad_et: String = et
        .lines()
        .map(|l| {
            if !did_corrupt_slot && l.contains("@__tn_slot_get(") && l.contains(", i64 1)") {
                did_corrupt_slot = true;
                l.replacen(", i64 1)", ", i64 0)", 1)
            } else {
                l.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert!(did_corrupt_slot, "expected @__tn_slot_get(..., i64 1) in enum_option_result_and_adt");
    let bad_enum_ir = format!("{}{}", eh, bad_et);
    let rep_enum = validate_program_lowering(&prog, &bad_enum_ir).expect("TV on bad enum");
    assert!(
        !rep_enum.ok
            && rep_enum
                .functions
                .iter()
                .any(|f| f.fn_name == "enum_option_result_and_adt" && matches!(f.status, TvStatus::Mismatch { .. })),
        "corrupted enum slot index MUST fail TV as Mismatch: {:?}",
        rep_enum
    );

    // Fault Injection #3: corrupt IEEE-754 `fadd double` -> `fsub double` inside `ieee754_float_branch`!
    let fp_start = ir.find("@taut_fn_ieee754_float_branch").expect("fp fn");
    let (fh, ft) = ir.split_at(fp_start);
    let bad_fp_ir = format!("{}{}", fh, ft.replacen("fadd double", "fsub double", 1));
    assert_ne!(bad_fp_ir, ir, "expected fadd double in ieee754_float_branch");
    let rep_fp = validate_program_lowering(&prog, &bad_fp_ir).expect("TV on bad float");
    assert!(
        !rep_fp.ok
            && rep_fp
                .functions
                .iter()
                .any(|f| f.fn_name == "ieee754_float_branch" && matches!(f.status, TvStatus::Mismatch { .. })),
        "corrupted IEEE-754 `fadd -> fsub` MUST fail QF_FPBV TV as Mismatch: {:?}",
        rep_fp
    );
}

#[test]
fn translation_validation_proves_list_indexing_mutation_push_and_catches_faults() {
    let src = r#"
pub pure fn list_index_mutate_and_push(a Int, b Int) Int {
var xs = [a, b, a + b]
xs[1] = a * 2 + 1
xs = push(xs, b - a)
let n = len(xs)
xs[0] + xs[1] + xs[2] + xs[3] + n
}

pub pure fn list_symbolic_select(a Int, b Int, c Int, pick Bool) Int {
let xs = [a + 1, b + 2, c + 3]
let idx = if pick { 0 } else { 2 }
xs[idx] + xs[1]
}

pub fn main() Int {
list_index_mutate_and_push(7, 11) + list_symbolic_select(1, 2, 3, true)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
    let rep = validate_program_lowering(&prog, &ir).expect("run TV");
    assert!(
        rep.ok,
        "valid List indexing/mutation/push lowering MUST pass TV: {:?}",
        rep
    );
    for name in ["list_index_mutate_and_push", "list_symbolic_select"] {
        let r = rep
            .functions
            .iter()
            .find(|f| f.fn_name == name)
            .unwrap_or_else(|| panic!("missing TV result for {}", name));
        assert_eq!(
            r.status,
            TvStatus::ProvedEquivalent,
            "expected `{}` proved QF_BV equivalent, got {:?}",
            name,
            r
        );
    }

    // Fault Injection: corrupt `xs[2]` load index (`i64 2)` -> `i64 0)`) in `list_index_mutate_and_push`!
    let fn_start = ir
        .find("@taut_fn_list_index_mutate_and_push")
        .expect("list fn");
    let (lh, lt) = ir.split_at(fn_start);
    let mut did_corrupt = false;
    let bad_lt: String = lt
        .lines()
        .map(|l| {
            if !did_corrupt
                && (l.contains("@__tn_list_get(")
                    || l.contains("@__tn_list_get_unchecked(")
                    || l.contains("@__tn_list_get_nonnull("))
                && l.contains(", i64 2)")
            {
                did_corrupt = true;
                l.replacen(", i64 2)", ", i64 0)", 1)
            } else {
                l.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert!(did_corrupt, "expected @__tn_list_get*(..., i64 2) in IR");
    let bad_ir = format!("{}{}", lh, bad_lt);
    let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("TV on bad list index");
    assert!(
        !rep_bad.ok
            && rep_bad.functions.iter().any(|f| {
                f.fn_name == "list_index_mutate_and_push"
                    && matches!(f.status, TvStatus::Mismatch { .. })
            }),
        "corrupted list index load MUST fail TV as Mismatch: {:?}",
        rep_bad
    );
}

#[test]
fn tv_post_o2_proves_real_llvm_o2_optimizations_and_rejects_corrupted_opt_ir() {
    if !crate::llvm_aot::has_clang() {
        return;
    }
    let src = r#"
pub fn max_abs_diff(a Int, b Int) Int {
    let d = a - b
    let ad = if d < 0 { 0 - d } else { d }
    if ad > a { ad } else { a }
}

pub fn clamp_branch(x Int, lo Int, hi Int) Int {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

pub fn bounded_mix(seed Int) Int {
    var acc = seed
    var i = 0
    while i < 6 {
        acc = (acc ^ (i * 17)) + 3
        i += 1
    }
    acc
}

pub fn narrow_u8_mask(x Int) Int {
    let b = (x & 255)
    (b << 1) | (b >> 2)
}

pub fn main() Int {
    max_abs_diff(10, 42) + clamp_branch(5, 0, 10) + bounded_mix(7) + narrow_u8_mask(133)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let pre_ir = emit_llvm_ir_with_options(&prog, false).expect("emit pre-opt IR");
    let (post_ir, tool) = optimize_llvm_ir(&pre_ir, "O2").expect("LLVM -O2 optimize IR");
    let rep = validate_post_opt_ir(&prog, &pre_ir, &post_ir, "O2", &tool)
        .expect("Post-O2 translation validation");
    assert!(
        rep.ok && rep.failed == 0,
        "Post-O2 TV must pass cleanly on real LLVM -O2 IR ({}): {:?}",
        tool,
        rep
    );
    assert!(
        rep.proved_mir_vs_post_opt >= 4 && rep.proved_pre_vs_post_opt >= 4,
        "expected >=4 functions proved BOTH MIR==Post-O2 and Pre-Opt==Post-O2, got {:?}",
        rep
    );
    for name in ["max_abs_diff", "clamp_branch", "bounded_mix", "narrow_u8_mask"] {
        let r = rep
            .functions
            .iter()
            .find(|f| f.fn_name == name)
            .unwrap_or_else(|| panic!("missing Post-O2 TV result for {}", name));
        assert_eq!(
            r.status,
            TvStatus::ProvedEquivalent,
            "expected `{}` proved equivalent after LLVM -O2 ({}), got {:?}\nPOST-O2 IR:\n{}",
            name,
            tool,
            r,
            post_ir
        );
    }

    // Fault injection: corrupt the Post-O2 IR (flip `@llvm.smax.i64` -> `@llvm.smin.i64` or `add ` -> `sub `).
    let bad_post_ir = if post_ir.contains("@llvm.smax.i64(") {
        post_ir.replacen("@llvm.smax.i64(", "@llvm.smin.i64(", 1)
    } else if post_ir.contains("icmp sgt ") {
        post_ir.replacen("icmp sgt ", "icmp slt ", 1)
    } else {
        post_ir.replacen("add ", "sub ", 1)
    };
    assert_ne!(bad_post_ir, post_ir, "fault injection must modify Post-O2 IR");
    let bad_rep = validate_post_opt_ir(&prog, &pre_ir, &bad_post_ir, "O2", &tool)
        .expect("Post-O2 TV on corrupted IR");
    assert!(
        !bad_rep.ok && bad_rep.failed >= 1,
        "corrupted Post-O2 IR MUST fail TV closed as Mismatch: {:?}",
        bad_rep
    );
}
