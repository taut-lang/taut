//! Permanent Production-Pipeline 3-Way Differential Parity & Zero-Leak Suite:
//!   Shared SSA-MIR Evaluator (`taut-mir`) == Cranelift JIT (`taut-codegen`) == LLVM AOT (`taut-llvm`)
//!
//! Migrated from the frozen experimental `lowered_ssa_parity` cases into permanent regression
//! tests covering the REAL production execution paths across:
//! 1. Control flow, loops, narrowing integer casts, and early `return`
//! 2. Stack-promoted POD records, nested Perceus RC + COW mutation, and FIP rebuild (0 leaks)
//! 3. Tuples, payload enums, `match`, and `phase` blocks (0 leaks)

use taut_codegen::JitProgram;
use taut_llvm::llvm_aot::{BuildOptions, compile_and_run_for_test};
use taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir;
use taut_mir::{MirValue, eval_mir_fn, lower_program_to_ssa_mir};
use taut_syntax::parse;
use taut_verify::check_program;

fn assert_prod_three_way_parity(src: &str, entry: &str, args: &[i64], expected: i64) {
    // Wrap entry call into a `main()` returning `Int` for uniform 3-way invocation.
    let arg_list = args
        .iter()
        .map(|a| a.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let full_src = format!(
        "{}\npub fn main() Int {{\n    {}({})\n}}\n",
        src, entry, arg_list
    );
    let prog = parse(&full_src).expect("parse program");
    let report = check_program(&prog);
    assert!(
        report.ok,
        "program must verify cleanly for `{}`: {:?}",
        entry, report.diagnostics
    );

    // 1. Production Shared SSA-MIR Evaluator
    let prepared = prepare_program_for_codegen_with_hir(
        &prog,
        Some(&report.mir.infallible_casts),
        report.verified_hir(),
        |_| Ok(()),
    )
    .expect("prepare program");
    let mir = lower_program_to_ssa_mir(&prepared.program, &report.mir.to_mir_hints());
    let mir_val = eval_mir_fn(&mir, "main", &[]).expect("MIR eval must succeed");
    assert_eq!(
        mir_val,
        MirValue::Int(expected),
        "MIR evaluator mismatch for `{}`({:?})",
        entry,
        args
    );

    // 2. Production Cranelift JIT + Perceus leak check
    taut_rt::perceus::reset_stats();
    let jit = JitProgram::compile_with_hir(
        &prog,
        Some(&report.mir.infallible_casts),
        report.verified_hir(),
    )
    .expect("Cranelift JIT compile");
    let jit_val = jit.call_0("main").expect("Cranelift JIT exec");
    let jit_stats = taut_rt::perceus::snapshot_stats();
    assert_eq!(
        jit_val, expected,
        "Cranelift JIT mismatch for `{}`({:?})",
        entry, args
    );
    assert_eq!(
        jit_stats.live_objects, 0,
        "Cranelift JIT leaked {} Perceus object(s) in `{}`",
        jit_stats.live_objects, entry
    );

    // 3. Production LLVM AOT + Perceus leak check
    let mut opts = BuildOptions::default();
    opts.apply_verified_mir(&report.mir);
    let out_bin = std::env::temp_dir().join(format!(
        "taut_3way_{}_{}_{}",
        entry,
        std::process::id(),
        args.iter()
            .map(|a| a.to_string())
            .collect::<Vec<_>>()
            .join("_")
    ));
    let (_art, output) = compile_and_run_for_test(&prog, &out_bin, &opts).expect("LLVM AOT run");
    let _ = std::fs::remove_file(&out_bin);
    assert!(
        output.status.success(),
        "LLVM AOT failed for `{}`: stderr={}",
        entry,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let expected_line = format!("main() => {}", expected);
    assert!(
        stdout.contains(&expected_line),
        "LLVM AOT mismatch for `{}`: expected `{}`, got:\n{}",
        entry,
        expected_line,
        stdout
    );
    assert!(
        !stdout.contains("live_objects=") || stdout.contains("live_objects=0"),
        "LLVM AOT leaked Perceus objects in `{}`:\n{}",
        entry,
        stdout
    );
}

#[test]
fn prod_three_way_control_flow_loops_casts_and_early_return() {
    let src = r#"
pub pure fn clamp_u8(x Int) Int {
    let w = (wrapping { x.as!(UInt8) }).as!(Int)
    if w > 100 {
        return 100
    }
    w
}

pub pure fn sum_clamped(n Int) Int {
    var acc = 0
    var i = 1
    while i <= n {
        acc = acc + clamp_u8(i * 30)
        i = i + 1
    }
    acc
}
"#;
    assert_prod_three_way_parity(src, "sum_clamped", &[5], 380);
    assert_prod_three_way_parity(src, "clamp_u8", &[270], 14);
}

#[test]
fn prod_three_way_pod_nested_rc_cow_and_fip_rebuild_zero_leaks() {
    let src = r#"
pub record Point {
    x Int
    y Int
}

pub record Pair {
    first Point
    second Point
}

pub pure fn pod_stack_sum(a Int, b Int) Int {
    let p = Point { x = a, y = b }
    p.x * 10 + p.y
}

pub pure fn make_pair(a Int, b Int) Pair {
    let p1 = Point { x = a, y = b }
    let p2 = Point { x = a + 1, y = b + 2 }
    Pair { first = p1, second = p2 }
}

pub pure fn nested_rc_pipeline(a Int, b Int) Int {
    let pair = make_pair(a, b)
    let kept = pair
    var updated = pair
    updated.first = Point { x = a + 100, y = b }
    let s1 = kept.first.x + kept.second.y
    let s2 = updated.first.x + updated.second.x
    s1 + s2
}

pub pure fn fip_rebuild(a Int, b Int) Int {
    let pair = make_pair(a, b)
    let p2 = Pair { first = pair.second, second = pair.first }
    p2.first.x * 10 + p2.second.y
}
"#;
    assert_prod_three_way_parity(src, "pod_stack_sum", &[4, 2], 42);
    assert_prod_three_way_parity(src, "nested_rc_pipeline", &[3, 7], 119);
    assert_prod_three_way_parity(src, "fip_rebuild", &[10, 6], 116);
}

#[test]
fn prod_three_way_tuples_payload_enums_and_phase_zero_leaks() {
    let src = r#"
pub record BoxedPair {
    a Int
    b Int
}

pub enum Shape {
    Circle(Int)
    Rect(Int, Int)
}

pub pure fn make_tuple(x Int, y Int) (Int, BoxedPair) {
    let bp = BoxedPair { a = x + 1, b = y + 2 }
    (x * 3, bp)
}

pub pure fn eval_shape(s Shape) Int {
    match s {
        Circle(r) => r * r
        Rect(w, h) => w * h
    }
}

pub pure fn tuple_enum_phase_pipeline(x Int, y Int) Int {
    let (k, bp) = make_tuple(x, y)
    var acc = k
    phase(bp) {
        acc = acc + bp.a + bp.b
    }
    let s1 = if x > y { Shape.Circle(x) } else { Shape.Rect(x, y) }
    acc + eval_shape(s1)
}
"#;
    assert_prod_three_way_parity(src, "tuple_enum_phase_pipeline", &[5, 3], 51);
    assert_prod_three_way_parity(src, "tuple_enum_phase_pipeline", &[3, 5], 35);
}

#[test]
fn def148_user_fn_builtin_prefix_names_zero_leaks() {
    // DEF-148: User/stdlib Taut functions whose names start with builtin prefixes
    // (`atomic_*`, `wrapping_*`, `saturating_*`, `simd_*`) must determine Perceus
    // RC ownership from their verified `FnMeta.returns_rc`, never from wildcard
    // prefix heuristics (previously leaked 1 object per call in LLVM AOT & JIT).
    let src = r#"
pub pure fn atomic_helper_name(n Int) Text {
    f"__carve_atom_add_seq_cst_i32_{n}"
}

pub pure fn wrapping_label(n Int) Text {
    f"__wrapping_heap_label_value_{n}"
}

pub pure fn saturating_tag(n Int) Text {
    f"__saturating_heap_tag_value_{n}"
}

pub pure fn simd_make_list(n Int) List[Int] {
    [n, n + 1, n + 2]
}

pub pure fn run_prefix_rc_check(n Int) Int {
    let a = atomic_helper_name(n)
    let w = wrapping_label(n)
    let s = saturating_tag(n)
    let xs = simd_make_list(n)
    len(a) + len(w) + len(s) + len(xs)
}
"#;
    assert_prod_three_way_parity(src, "run_prefix_rc_check", &[7], 30 + 29 + 29 + 3);
}

#[test]
fn pass_c_element_push_no_cow_and_field_alias_isolation_three_way_zero_leaks() {
    // Regression test for Codex R1 P1 #2:
    // 1. Extracting an element `let t = b.xs[0]` (both immortal/dynamic Text and nested List[Int])
    //    and pushing it via `b.xs.push(t)` MUST execute with 0 CoW clones (`@mem.no_cow`) and
    //    `live_objects == 0` across MIR, Cranelift JIT, and LLVM AOT.
    // 2. Genuine pre-existing field alias `let alias = b.xs; b.xs.push(...)` MUST preserve MVS
    //    value isolation (`alias` untouched, `b.xs` updated) with `live_objects == 0`.
    let src = r#"
import std.mem

pub record BoxText {
    xs List[Text]
}

pub record BoxNested {
    xs List[List[Int]]
}

@mem.no_cow
pub fn nocow_push_extracted_text(n Int) Int {
    let dyn_s = "ab_" ++ n.to_s()
    var b = BoxText { xs = [dyn_s] }
    let t = b.xs[0]
    b.xs.push(t)
    let t2 = b.xs[1]
    b.xs.push(t2)
    len(b.xs) * 100 + len(b.xs[0]) * 10 + len(b.xs[2])
}

@mem.no_cow
pub fn nocow_push_extracted_nested_list(n Int) Int {
    var b = BoxNested { xs = [[n, n + 1]] }
    let sub = b.xs[0]
    b.xs.push(sub)
    len(b.xs) * 100 + b.xs[0][0] * 10 + b.xs[1][1]
}

pub fn field_alias_isolation_check(n Int) Int {
    var b = BoxText { xs = ["k_" ++ n.to_s()] }
    let alias = b.xs
    b.xs.push("extra")
    len(alias) * 100 + len(b.xs) * 10 + len(alias[0])
}

fn wrap_box(b BoxText) (BoxText, Int) {
    (b, 1)
}

pub fn wrapped_root_alias_push_safe(n Int) Int {
    var b = BoxText { xs = ["w_" ++ n.to_s()] }
    let w = wrap_box(b)
    let b2 = w.0
    b.xs.push(b2.xs[0])
    len(b2.xs) * 100 + len(b.xs) * 10 + len(b.xs[1])
}
"#;
    assert_prod_three_way_parity(src, "nocow_push_extracted_text", &[7], 344);
    assert_prod_three_way_parity(src, "nocow_push_extracted_nested_list", &[3], 234);
    assert_prod_three_way_parity(src, "field_alias_isolation_check", &[5], 123);
    assert_prod_three_way_parity(src, "wrapped_root_alias_push_safe", &[9], 123);
}
