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

    // Fault Injection #2: corrupt enum payload extraction (either heap `@__tn_slot_get(..., i64 1)`
    // or stack-allocated single-source MIR `getelementptr inbounds [3 x i64], ..., i64 0, i64 2`)!
    let enum_start = ir.find("@taut_fn_enum_option_result_and_adt").expect("enum fn");
    let (eh, et) = ir.split_at(enum_start);
    let mut did_corrupt_slot = false;
    let et_lines: Vec<&str> = et.lines().collect();
    let bad_et: String = et_lines
        .iter()
        .enumerate()
        .map(|(idx, &l)| {
            let next_is_load = et_lines
                .get(idx + 1)
                .is_some_and(|nl| nl.contains("= load i64, ptr "));
            if !did_corrupt_slot && l.contains("@__tn_slot_get(") && l.contains(", i64 1)") {
                did_corrupt_slot = true;
                l.replacen(", i64 1)", ", i64 0)", 1)
            } else if !did_corrupt_slot
                && next_is_load
                && l.contains("getelementptr inbounds [3 x i64],")
                && l.ends_with(", i64 0, i64 2")
            {
                did_corrupt_slot = true;
                l.replacen(", i64 0, i64 2", ", i64 0, i64 1", 1)
            } else {
                l.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        did_corrupt_slot,
        "expected enum payload slot load in enum_option_result_and_adt, got:\n{}",
        et
    );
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

#[test]
fn translation_validation_proves_narrow_ints_u64_and_casts_pre_and_post_o2() {
    let src = r#"
pub pure fn narrow_i8(a Int8, b Int8) Int8 {
    let s = a + b
    s - 1
}

pub pure fn narrow_u8(a UInt8, b UInt8) UInt8 {
    let m = (a & 15) + (b & 15)
    m ^ 3
}

pub pure fn narrow_i16(a Int16, b Int16) Int16 {
    if a > b { a - b } else { b - a }
}

pub pure fn narrow_u16(a UInt16, b UInt16) UInt16 {
    (a & 1023) + (b & 1023)
}

pub pure fn narrow_i32(a Int32, b Int32) Int32 {
    (a + b) ^ (a - b)
}

pub pure fn narrow_u32(a UInt32, b UInt32) UInt32 {
    if a >= b { a - b } else { b - a }
}

pub pure fn u64_div_shift(a UInt64, b UInt64) UInt64 {
    let d = b | 1
    let q = a / d
    let s = a >> 3
    if q >= s { q + s } else { q ^ s }
}

pub pure fn u64_mod_cmp(a UInt64, b UInt64) UInt64 {
    let d = b | 1
    let r = a % d
    if r < b { r + 1 } else { r }
}

pub pure fn cast_mix(x Int) Int {
    let b = (x as UInt8) as Int
    let s = (x as Int8) as Int
    let w = (x as UInt16) as Int
    let i16v = (x as Int16) as Int
    let u32v = (x as UInt32) as Int
    let i32v = (x as Int32) as Int
    let u64v = (x as UInt64) as Int
    b + s + w + i16v + u32v + i32v + (u64v & 255)
}

pub fn main() Int {
    let s1 = (narrow_i8(10, 20) as Int) + (narrow_u8(12, 7) as Int)
    let s2 = (narrow_i16(300, 120) as Int) + (narrow_u16(40, 50) as Int)
    let s3 = (narrow_i32(100, 33) as Int) + (narrow_u32(90, 40) as Int)
    s1 + s2 + s3 + (u64_div_shift(1000, 7) as Int) + (u64_mod_cmp(1000, 7) as Int) + cast_mix(42)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let pre_ir = emit_llvm_ir_with_options(&prog, false).expect("emit pre-opt IR");
    let pre_rep = validate_program_lowering(&prog, &pre_ir).expect("Pre-O2 TV");
    assert!(
        pre_rep.ok && pre_rep.failed == 0,
        "Pre-O2 TV failed for narrow ints / UInt64 / casts: {:?}\nIR:\n{}",
        pre_rep,
        pre_ir
    );
    let expected_fns = [
        "narrow_i8",
        "narrow_u8",
        "narrow_i16",
        "narrow_u16",
        "narrow_i32",
        "narrow_u32",
        "u64_div_shift",
        "u64_mod_cmp",
        "cast_mix",
    ];
    for fname in expected_fns {
        let r = pre_rep
            .functions
            .iter()
            .find(|f| f.fn_name == fname)
            .unwrap_or_else(|| panic!("missing Pre-O2 TV result for {}", fname));
        assert_eq!(
            r.status,
            TvStatus::ProvedEquivalent,
            "Pre-O2 TV must prove `{}` equivalent, got {:?}",
            fname,
            r
        );
    }

    // Fault injection on `u64_div_shift`: corrupt `udiv i64` -> `sdiv i64` (signed/unsigned confusion)!
    let u64_start = pre_ir.find("@taut_fn_u64_div_shift").expect("u64_div_shift in IR");
    let (uh, ut) = pre_ir.split_at(u64_start);
    assert!(ut.contains("udiv i64"), "u64_div_shift must emit `udiv i64`, got:\n{}", ut);
    let bad_u64_ir = format!("{}{}", uh, ut.replacen("udiv i64", "sdiv i64", 1));
    let bad_u64_rep = validate_program_lowering(&prog, &bad_u64_ir).expect("TV on bad udiv");
    assert!(
        !bad_u64_rep.ok
            && bad_u64_rep
                .functions
                .iter()
                .any(|f| f.fn_name == "u64_div_shift" && matches!(f.status, TvStatus::Mismatch { .. })),
        "corrupting `udiv` -> `sdiv` in UInt64 MUST fail TV closed as Mismatch: {:?}",
        bad_u64_rep
    );

    if crate::llvm_aot::has_clang() {
        let (post_ir, tool) = optimize_llvm_ir(&pre_ir, "O2").expect("LLVM -O2 optimize IR");
        let post_rep = validate_post_opt_ir(&prog, &pre_ir, &post_ir, "O2", &tool)
            .expect("Post-O2 TV");
        assert!(
            post_rep.ok && post_rep.failed == 0,
            "Post-O2 TV failed for narrow ints / UInt64 / casts ({}): {:?}\nPOST-O2 IR:\n{}",
            tool,
            post_rep,
            post_ir
        );
        for fname in expected_fns {
            let r = post_rep
                .functions
                .iter()
                .find(|f| f.fn_name == fname)
                .unwrap_or_else(|| panic!("missing Post-O2 TV result for {}", fname));
            assert_eq!(
                r.status,
                TvStatus::ProvedEquivalent,
                "Post-O2 TV must prove `{}` equivalent ({}), got {:?}",
                fname,
                tool,
                r
            );
        }
    }
}

#[test]
fn single_source_mir_lowers_pure_scalar_tuples_and_enums_directly() {
    let src = r#"
pub enum Kind {
    Zero
    One(Int)
    Pair(Int, Int)
}

pub pure fn tuple_swap_sum(a Int, b Int) Int {
    let t = (a + 1, b * 2)
    let (x, y) = t
    x + y
}

pub pure fn enum_dispatch_sum(k Int, x Int) Int {
    let e = if k == 0 {
        Kind.Zero
    } else if k == 1 {
        Kind.One(x + 5)
    } else {
        Kind.Pair(x, x + 1)
    }
    match e {
        Kind.Zero => 0
        Kind.One(v) => v * 3
        Kind.Pair(a, b) => a + b
    }
}

pub fn main() Int {
    tuple_swap_sum(3, 4) + enum_dispatch_sum(2, 10)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
    for fname in ["tuple_swap_sum", "enum_dispatch_sum"] {
        let marker = format!("; lowered from single-source taut-mir\ndefine internal i64 @taut_fn_{}(", fname);
        assert!(
            ir.contains(&marker),
            "expected `{}` to be lowered directly from single-source MIR (`{}`), got IR:\n{}",
            fname,
            marker,
            ir
        );
    }
    // Also verify the emitted IR for `tuple_swap_sum` and `enum_dispatch_sum` does NOT call heap allocator!
    let start = ir.find("@taut_fn_tuple_swap_sum").expect("tuple fn");
    let end = ir.find("@taut_fn_main").unwrap_or(ir.len());
    let slice = &ir[start..end];
    assert!(
        !slice.contains("@taut_rc_alloc"),
        "pure non-escaping scalar tuple/enum lowered from MIR should be 100% stack-allocated (no @taut_rc_alloc):\n{}",
        slice
    );
}

#[test]
fn translation_validation_wave2_tuples_records_for_defer_mutate_try_array_unit_methods() {
    let src = r#"
pub record Vec2 {
    x Int
    y Int
}

impl Vec2 {
    pub pure fn dot_sum(self, bias Int) Int {
        self.x + self.y + bias
    }
}

pub pure fn tv_tuple_and_patterns(a Int, b Int) Int {
    let t = (a + 1, b + 2)
    let (u, v) = t
    let p = match t {
        (0, y) => y
        (x, y) => x + y
    }
    u + v + t.0 + t.1 + p
}

pub pure fn tv_record_update_and_patterns(a Int, b Int) Int {
    let v0 = Vec2 { x = a, y = b }
    let v1 = Vec2 { ..v0, y = b + 5 }
    let r = match v1 {
        Vec2 { x, y } => x + y
    }
    let m = match a {
        k @ 1..=5 => k * 2
        _ => a
    }
    r + m
}

pub fn tv_mutate_and_defer(a Int) Int {
    var v = Vec2 { x = a, y = 1 }
    v.x = v.x + 3
    v.y = v.y + 4
    var acc = v.x + v.y
    {
        defer { acc = acc + 10 }
        acc = acc * 2
    }
    acc
}

pub pure fn tv_for_range(a Int) Int {
    var acc = a
    for i in 0..5 {
        acc = acc + i
    }
    acc
}

pub pure fn tv_array_repeat_and_methods(a Int) Int {
    let arr = [a; 4]
    var xs = [a, a + 1]
    xs.push(a + 2)
    arr[0] + arr[3] + len(arr) + xs[0] + xs[2] + xs.len()
}

pub pure fn tv_unit_and_impl_method(a Int) Int {
    let v = Vec2 { x = a, y = 2 KiB }
    let t = 3 s
    v.dot_sum(t)
}

pub pure fn helper_opt(x Int) Option[Int] {
    if x >= 0 { Some(x + 1) } else { None }
}

pub pure fn try_double(x Int) Option[Int] {
    let v = helper_opt(x)?
    Some(v * 2)
}

pub pure fn tv_try_option(x Int) Int {
    match try_double(x) {
        Some(v) => v
        None => -1
    }
}

pub fn main() Int {
    let s1 = tv_tuple_and_patterns(1, 2) + tv_record_update_and_patterns(3, 4)
    let s2 = tv_mutate_and_defer(5) + tv_for_range(6)
    let s3 = tv_array_repeat_and_methods(7) + tv_unit_and_impl_method(8) + tv_try_option(9)
    s1 + s2 + s3
}
"#;
    let prog = taut_syntax::parse(src).expect("parse wave2 TV suite");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
    let rep = validate_program_lowering(&prog, &ir).expect("run TV");
    assert!(rep.ok, "wave2 TV suite must have zero mismatches: {:?}", rep);

    for fname in [
        "tv_tuple_and_patterns",
        "tv_record_update_and_patterns",
        "tv_mutate_and_defer",
        "tv_for_range",
        "tv_array_repeat_and_methods",
        "tv_unit_and_impl_method",
        "tv_try_option",
    ] {
        let r = rep
            .functions
            .iter()
            .find(|f| f.fn_name == fname)
            .unwrap_or_else(|| panic!("missing TV result for `{}` in {:?}", fname, rep.functions));
        assert_eq!(
            r.status,
            TvStatus::ProvedEquivalent,
            "expected `{}` to be ProvedEquivalent, got {:?}",
            fname,
            r
        );
    }

    // Fault injection: corrupt `add` -> `sub` inside `tv_tuple_and_patterns` -> MUST catch Mismatch!
    let fn_pos = ir.find("@taut_fn_tv_tuple_and_patterns").expect("tuple fn in IR");
    let (head, tail) = ir.split_at(fn_pos);
    let bad_tail = if tail.contains("@llvm.sadd.with.overflow.i64(") {
        tail.replacen("@llvm.sadd.with.overflow.i64(", "@llvm.ssub.with.overflow.i64(", 1)
    } else {
        tail.replacen("add i64", "sub i64", 1)
    };
    let bad_ir = format!("{}{}", head, bad_tail);
    assert_ne!(bad_ir, ir, "fault injection must mutate IR");
    let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("run TV on faulted IR");
    assert!(
        !rep_bad.ok
            && rep_bad
                .functions
                .iter()
                .any(|f| f.fn_name == "tv_tuple_and_patterns" && matches!(f.status, TvStatus::Mismatch { .. })),
        "fault injection inside `tv_tuple_and_patterns` MUST be caught as Mismatch: {:?}",
        rep_bad
    );
}

#[test]
fn translation_validation_proves_invariant_guarded_unbounded_loop_and_rejects_broken_opt() {
    let src = r#"
pub pure fn sum_halves_nonneg(n Int) Int {
    var i = 0
    var acc = 0
    while i < n
        invariant i >= 0
    {
        acc += i / 2
        i += 1
    }
    acc
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");
    let ir = emit_llvm_ir_with_options(&prog, false).expect("emit llvm ir");
    let rep = validate_program_lowering(&prog, &ir).expect("run TV");
    assert!(rep.ok, "valid invariant-guarded loop must pass TV: {:?}", rep);
    assert_eq!(
        rep.functions[0].status,
        TvStatus::ProvedEquivalent,
        "expected sum_halves_nonneg ProvedEquivalent, got {:?}",
        rep
    );

    // Optimization valid ONLY under `invariant i >= 0`: replacing `sdiv i64 %x, 2` with `lshr i64 %x, 1`!
    // Unconstrained TV would reject on i = -1, whereas invariant-guarded cutpoint TV proves BOTH
    // `inv_pre: 0 >= 0`, `inv_step: i >= 0 && i < n => i + 1 >= 0`, AND `sdiv(i, 2) == lshr(i, 1)`!
    let opt_ir = ir.replacen("sdiv i64", "lshr i64", 1).replacen(", 2", ", 1", 1);
    assert_ne!(opt_ir, ir, "expected sdiv i64 ..., 2 in IR");
    let rep_opt = validate_program_lowering(&prog, &opt_ir).expect("run TV on invariant-guarded opt");
    assert!(
        rep_opt.ok && rep_opt.functions[0].status == TvStatus::ProvedEquivalent,
        "invariant-guarded sdiv->lshr opt must be proved equivalent under `i >= 0`: {:?}",
        rep_opt
    );

    // Fault injection: replacing `sdiv i64 %x, 2` with `lshr i64 %x, 2` (wrong shift!) MUST fail closed!
    let bad_ir = ir.replacen("sdiv i64", "lshr i64", 1);
    let rep_bad = validate_program_lowering(&prog, &bad_ir).expect("run TV on wrong shift");
    assert!(
        !rep_bad.ok && matches!(rep_bad.functions[0].status, TvStatus::Mismatch { .. }),
        "wrong shift `lshr 2` for `sdiv 2` must fail closed even with invariant: {:?}",
        rep_bad
    );
}

#[test]
fn tv_precondition_aware_post_o2_and_assume_soundness_with_fault_injection() {
    let src = r#"
import std.ffi

pub pure fn bounded_percent(p Int) Int
    requires p >= 0 && p <= 100
    ensures result >= 0 && result <= 200
{
    if p < 200 {
        p * 2
    } else {
        0
    }
}

pub pure fn diff_nonneg(a Int, b Int) Int
    requires a >= b && a <= 100 && b >= 0
    ensures result >= 0
{
    a - b
}

pub pure fn u64_ge_ten(u UInt64) UInt64
    requires u >= 10
{
    u
}

@ffi.export
pub fn ffi_untrusted_param(p Int) Int
    requires p >= 0 && p <= 100
{
    if p < 200 { p } else { 0 }
}

pub pure fn unsat_req_fn(x Int) Int
    requires x >= 10 && x <= 5
{
    x + 1
}

pub fn main() Int {
    bounded_percent(25) + diff_nonneg(20, 5) + (u64_ge_ten(15 as UInt64) as Int) + ffi_untrusted_param(7)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse precondition TV suite");
    let pre_ir = emit_llvm_ir_with_options(&prog, false).expect("emit pre-O2 LLVM IR");

    // 1. Pre-O2 TV: valid functions prove equivalent + all @llvm.assume verified;
    //    unsatisfiable `unsat_req_fn` MUST NOT prove vacuously!
    let pre_rep = validate_program_lowering(&prog, &pre_ir).expect("Pre-O2 TV");
    assert!(pre_rep.ok && pre_rep.failed == 0, "Pre-O2 TV failed: {:?}", pre_rep);
    for fname in ["bounded_percent", "diff_nonneg", "u64_ge_ten", "ffi_untrusted_param"] {
        let r = pre_rep
            .functions
            .iter()
            .find(|f| f.fn_name == fname)
            .unwrap_or_else(|| panic!("missing Pre-O2 TV result for {}", fname));
        assert_eq!(
            r.status,
            TvStatus::ProvedEquivalent,
            "expected Pre-O2 TV ProvedEquivalent for `{}`, got {:?}",
            fname,
            r
        );
    }
    let unsat_r = pre_rep
        .functions
        .iter()
        .find(|f| f.fn_name == "unsat_req_fn")
        .expect("unsat_req_fn result");
    assert!(
        matches!(unsat_r.status, TvStatus::SkippedUnsupported { .. }),
        "unsatisfiable `requires x >= 10 && x <= 5` MUST NOT return ProvedEquivalent vacuously, got {:?}",
        unsat_r
    );

    // 2. Fault Injection #1 (Off-by-one UB @llvm.assume): corrupt `icmp sle i64 %arg_0, 100`
    //    -> `icmp sle i64 %arg_0, 99` inside `bounded_percent` -> MUST fail closed even when
    //    `mir_ret == llvm_ret`!
    let bp_pos = pre_ir.find("@taut_fn_bounded_percent").expect("bounded_percent in IR");
    let (bp_head, bp_tail) = pre_ir.split_at(bp_pos);
    let bad_off_by_one = format!(
        "{}{}",
        bp_head,
        bp_tail.replacen("icmp sle i64 %arg_0, 100", "icmp sle i64 %arg_0, 99", 1)
    );
    assert_ne!(bad_off_by_one, pre_ir, "expected to mutate entry assume bound 100 -> 99");
    let rep_obo = validate_program_lowering(&prog, &bad_off_by_one).expect("TV off-by-one assume");
    assert!(
        !rep_obo.ok
            && rep_obo
                .functions
                .iter()
                .any(|f| f.fn_name == "bounded_percent" && matches!(f.status, TvStatus::Mismatch { .. })),
        "off-by-one UB @llvm.assume (p <= 99 vs requires p <= 100) MUST fail closed as Mismatch: {:?}",
        rep_obo
    );

    // 3. Fault Injection #2 (Bogus `@llvm.assume(i1 false)`): injecting `call void @llvm.assume(i1 false)`
    //    MUST fail closed (proving TV NEVER blindly trusts LLVM IR @llvm.assume!).
    let bad_assume_false = format!(
        "{}{}",
        bp_head,
        bp_tail.replacen(
            "call void @llvm.assume(i1 ",
            "call void @llvm.assume(i1 false)\n  call void @llvm.assume(i1 ",
            1
        )
    );
    let rep_af = validate_program_lowering(&prog, &bad_assume_false).expect("TV assume false");
    assert!(
        !rep_af.ok
            && rep_af
                .functions
                .iter()
                .any(|f| f.fn_name == "bounded_percent" && matches!(f.status, TvStatus::Mismatch { .. })),
        "bogus `@llvm.assume(i1 false)` MUST fail closed as Mismatch: {:?}",
        rep_af
    );

    // 4. Fault Injection #3 (UInt64 signed-assume UB regression): injecting signed `icmp sge i64 %arg_0, 10`
    //    into `u64_ge_ten` MUST fail closed on `u >= 2^63`!
    let u64_pos = pre_ir.find("@taut_fn_u64_ge_ten").expect("u64_ge_ten in IR");
    let (u64_head, u64_tail) = pre_ir.split_at(u64_pos);
    let bad_u64_signed_assume = format!(
        "{}{}",
        u64_head,
        u64_tail.replacen(
            "entry:\n",
            "entry:\n  %bad_sge = icmp sge i64 %arg_0, 10\n  call void @llvm.assume(i1 %bad_sge)\n",
            1
        )
    );
    let rep_u64_ub =
        validate_program_lowering(&prog, &bad_u64_signed_assume).expect("TV u64 signed assume UB");
    assert!(
        !rep_u64_ub.ok
            && rep_u64_ub
                .functions
                .iter()
                .any(|f| f.fn_name == "u64_ge_ten" && matches!(f.status, TvStatus::Mismatch { .. })),
        "signed `icmp sge i64 %arg_0, 10` assume on UInt64 MUST fail closed as Mismatch (UB for u >= 2^63): {:?}",
        rep_u64_ub
    );

    // 5. Fault Injection #4 (`@ffi.export` trust-boundary breach): injecting `@llvm.assume(p <= 100)`
    //    into `@ffi.export fn ffi_untrusted_param` MUST fail closed because TV refuses to trust
    //    `requires` across external/FFI boundaries!
    let ffi_pos = pre_ir
        .find("@taut_fn_ffi_untrusted_param")
        .expect("ffi_untrusted_param in IR");
    let (ffi_head, ffi_tail) = pre_ir.split_at(ffi_pos);
    let bad_ffi_assume = format!(
        "{}{}",
        ffi_head,
        ffi_tail.replacen(
            "entry:\n",
            "entry:\n  %bad_ffi = icmp sle i64 %arg_0, 100\n  call void @llvm.assume(i1 %bad_ffi)\n",
            1
        )
    );
    let rep_ffi = validate_program_lowering(&prog, &bad_ffi_assume).expect("TV ffi assume breach");
    assert!(
        !rep_ffi.ok
            && rep_ffi
                .functions
                .iter()
                .any(|f| f.fn_name == "ffi_untrusted_param" && matches!(f.status, TvStatus::Mismatch { .. })),
        "injecting @llvm.assume on @ffi.export fn MUST fail closed as Mismatch: {:?}",
        rep_ffi
    );

    // 6. Post-O2 TV + Post-O2 arithmetic fault injection inside `bounded_percent`!
    if crate::llvm_aot::has_clang() {
        let (post_ir, tool) = optimize_llvm_ir(&pre_ir, "O2").expect("LLVM -O2 optimize");
        let post_rep =
            validate_post_opt_ir(&prog, &pre_ir, &post_ir, "O2", &tool).expect("Post-O2 TV");
        assert!(
            post_rep.ok && post_rep.failed == 0,
            "Post-O2 TV failed on valid precondition suite ({}): {:?}\nPOST-O2 IR:\n{}",
            tool,
            post_rep,
            post_ir
        );
        for fname in ["bounded_percent", "diff_nonneg", "u64_ge_ten", "ffi_untrusted_param"] {
            let r = post_rep
                .functions
                .iter()
                .find(|f| f.fn_name == fname)
                .unwrap_or_else(|| panic!("missing Post-O2 TV result for {}", fname));
            assert_eq!(
                r.status,
                TvStatus::ProvedEquivalent,
                "expected Post-O2 TV ProvedEquivalent for `{}`, got {:?}",
                fname,
                r
            );
        }
        // Corrupt Post-O2 `bounded_percent` (`shl ... 1` -> `shl ... 2`, i.e., `p * 4` instead of `p * 2`)!
        let p_pos = post_ir
            .find("@taut_fn_bounded_percent")
            .expect("bounded_percent in Post-O2 IR");
        let (ph, pt) = post_ir.split_at(p_pos);
        let bad_post_ir = if pt.contains("shl ") {
            format!("{}{}", ph, pt.replacen(", 1\n", ", 2\n", 1))
        } else {
            format!("{}{}", ph, pt.replacen("ret i64 ", "ret i64 0 ; ", 1))
        };
        assert_ne!(bad_post_ir, post_ir, "expected to corrupt Post-O2 bounded_percent");
        let bad_post_rep =
            validate_post_opt_ir(&prog, &pre_ir, &bad_post_ir, "O2", &tool).expect("Post-O2 fault TV");
        assert!(
            !bad_post_rep.ok
                && bad_post_rep
                    .functions
                    .iter()
                    .any(|f| f.fn_name == "bounded_percent" && matches!(f.status, TvStatus::Mismatch { .. })),
            "corrupted Post-O2 arithmetic inside requires-guarded fn MUST fail closed: {:?}",
            bad_post_rep
        );
    }
}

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
