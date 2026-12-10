use super::common::*;
use std::fs;
use taut_llvm::llvm_aot::*;
use taut_syntax::parse;


#[test]
fn llvm_aot_store_clear_releases_elements_immediately_and_invalidates_handles() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let root_dir = manifest_dir.parent().unwrap().parent().unwrap();
    let src = r#"
import std.collections as store

extern "C" {
    fn taut_rt_live_objects() Int
}

pub fn main() Int {
    var st = store.Store[Text].new()
    var first = store.Handle { index = -1, gen = 0 }
    var handles List[store.Handle] = []
    var i = 0
    while i < 256 {
        let s = "item_" ++ Text.from_byte(65 + (i % 26)) ++ Text.from_byte(48 + (i % 10))
        let h = st.insert(s)
        handles = push(handles, h)
        if i == 0 {
            first = h
        }
        i += 1
    }
    // Also exercise remove() bumping slot 0's generation above initial epoch before clear()
    assert st.remove(first)
    let second = st.insert("reused_slot_0")
    assert st.get(first).is_none()
    assert st.get(second).unwrap_or("") == "reused_slot_0"

    let live_before = unsafe { taut_rt_live_objects() }
    assert live_before >= 250

    // Remove 200 elements individually: Dense SlotMap MUST release all 200 Text objects IMMEDIATELY!
    var r = 1
    while r <= 200 {
        assert st.remove(handles[r])
        r += 1
    }
    let live_after_remove = unsafe { taut_rt_live_objects() }
    assert live_before - live_after_remove >= 190
    assert st.len() == 56

    st.clear()
    let live_after = unsafe { taut_rt_live_objects() }
    // While `st` is still alive, all remaining Text elements MUST already be released (only Store + empty lists + handles list)!
    assert live_after <= 20

    // Re-inserting after clear() MUST NOT resurrect either `first` or `second`!
    let fresh = st.insert("post_clear_val")
    assert !st.is_valid(first) && st.get(first).is_none()
    assert !st.is_valid(second) && st.get(second).is_none()
    assert st.is_valid(fresh) && st.get(fresh).unwrap_or("") == "post_clear_val"
    assert st.len() == 1
    1
}
"#;
    let pid = std::process::id();
    let _ = fs::create_dir_all(root_dir.join("target"));
    let entry = root_dir
        .join("target")
        .join(format!("test_store_clear_live_{}.taut", pid));
    fs::write(&entry, src).expect("write store clear test");
    let prog = taut_pkg::load_program_with_imports(&entry).expect("load store clear test");
    let _ = fs::remove_file(&entry);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let bin = std::env::temp_dir().join(format!("taut_store_clear_live_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT compile/run");
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && out.contains("main() => 1")
            && out.contains("live_objects=0"),
        "Store.clear live-object release & handle invalidation failed:\nstdout={}\nstderr={}",
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn llvm_aot_m2_realloc_arena_loop_hoist_int32_field_and_pdqsort_adversarial() {
    let root_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let src = r#"
import std.mem
import std.core as types
import std.core as ops
import std.collections as algo

pub record Pair {
    a Int
    b Int
}

pub record Int32Box {
    xs List[Int32]
}

@mem.arena
fn test_arena_push_never_reallocs() Int {
    var xs List[Int] = []
    var i = 0
    while i < 128 {
        xs = push(xs, i * 3 + 1)
        i += 1
    }
    var ps List[Pair] = []
    var j = 0
    while j < 64 {
        ps = push(ps, Pair { a = j, b = j * 2 })
        j += 1
    }
    var n32 List[Int32] = []
    var k = 0
    while k < 64 {
        n32 = push(n32, (k - 10) as Int32)
        k += 1
    }
    xs[127] + ps[63].b + (n32[63] as Int)
}

fn zero_iter_loop_no_cow(inout xs List[Int], n Int) {
    var i = 0
    while i < n {
        xs[i] = i * 10
        i += 1
    }
}

pub fn main() Int {
    // 1. Arena objects (rc == -2) MUST grow cleanly inside slab without calling realloc()
    let a_sum = test_arena_push_never_reallocs()
    assert a_sum == (127 * 3 + 1) + (63 * 2) + 53

    // 2. Heap realloc growth + shared alias COW preservation for Int, Int32, and flat POD lists
    var h_int List[Int] = []
    var i = 0
    while i < 200 {
        h_int = push(h_int, i)
        i += 1
    }
    let snap_int = h_int
    // 0-iteration hoisted loop on shared alias MUST NOT mutate or corrupt `snap_int`
    zero_iter_loop_no_cow(h_int, 0)
    assert snap_int[0] == 0 && h_int[0] == 0
    // Multi-iteration hoisted loop on shared alias MUST COW once and keep `snap_int` intact
    zero_iter_loop_no_cow(h_int, 5)
    assert snap_int[0] == 0 && snap_int[4] == 4
    assert h_int[0] == 0 && h_int[4] == 40
    h_int = push(h_int, 999)
    assert len(snap_int) == 200 && len(h_int) == 201 && h_int[200] == 999

    // 3. Flat Int32 record-field index write + COW isolation
    var bx = Int32Box { xs = List.filled(32, -1 as Int32) }
    let bx_snap = bx
    var m = 0
    while m < 32 {
        bx.xs[m] = (m * 7 - 50) as Int32
        m += 1
    }
    assert (bx_snap.xs[0] as Int) == -1 && (bx_snap.xs[31] as Int) == -1
    assert (bx.xs[0] as Int) == -50 && (bx.xs[31] as Int) == 167

    // 4. Flat POD list realloc + pop + COW isolation
    var pods List[Pair] = []
    var p = 0
    while p < 100 {
        pods = push(pods, Pair { a = p, b = p * 10 })
        p += 1
    }
    let pod_snap = pods
    discard pods.pop()
    pods = push(pods, Pair { a = 777, b = 888 })
    assert pod_snap[99].a == 99 && pod_snap[99].b == 990
    assert pods[99].a == 777 && pods[99].b == 888

    // 5. pdqsort / BlockQuicksort adversarial suites (all-equal, sorted, reversed, organ-pipe, few-unique, NaN floats)
    var eq_xs = List.filled(300, 42)
    algo.sort(eq_xs)
    assert algo.is_sorted(eq_xs) && eq_xs[0] == 42 && eq_xs[299] == 42

    var sorted_xs = List.filled(300, 0)
    var rev_xs = List.filled(300, 0)
    var pipe_xs = List.filled(300, 0)
    var few_xs = List.filled(300, 0)
    var s = 0
    while s < 300 {
        sorted_xs[s] = s
        rev_xs[s] = 299 - s
        pipe_xs[s] = if s < 150 { s } else { 299 - s }
        few_xs[s] = (s * 7) % 5
        s += 1
    }
    algo.sort(sorted_xs)
    algo.sort(rev_xs)
    algo.sort(pipe_xs)
    algo.sort(few_xs)
    assert algo.is_sorted(sorted_xs) && sorted_xs[0] == 0 && sorted_xs[299] == 299
    assert algo.is_sorted(rev_xs) && rev_xs[0] == 0 && rev_xs[299] == 299
    assert algo.is_sorted(pipe_xs) && pipe_xs[0] == 0 && pipe_xs[299] == 149
    assert algo.is_sorted(few_xs) && few_xs[0] == 0 && few_xs[299] == 4

    // Custom comparator (descending) on 300 elements
    algo.sort_by(rev_xs, |x Int, y Int| y.cmp(x))
    assert rev_xs[0] == 299 && rev_xs[299] == 0

    // Float sort with NaN values (NaN orders cleanly at the end without corrupting partition)
    var flts List[Float] = [3.5, 0.0 / 0.0, -2.0, 1.0, 0.0 / 0.0, 0.0]
    var fi = 0
    while fi < 150 {
        flts = push(flts, (((fi * 37) % 19) - 9) as Float)
        fi += 1
    }
    algo.sort(flts)
    assert algo.is_sorted(flts)
    assert flts[0] == -9.0
    assert flts[len(flts) - 1].is_nan() && flts[len(flts) - 2].is_nan()

    1
}
"#;
    let pid = std::process::id();
    let _ = fs::create_dir_all(root_dir.join("target"));
    let entry = root_dir
        .join("target")
        .join(format!("test_m2_perf_soundness_{}.taut", pid));
    fs::write(&entry, src).expect("write m2 test");
    let prog = taut_pkg::load_program_with_imports(&entry).expect("load m2 test");
    let _ = fs::remove_file(&entry);
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // Verify Cranelift JIT matches!
    let jit = taut_codegen::JitProgram::compile(&prog).expect("Cranelift JIT compile");
    assert_eq!(jit.call_0("main").expect("JIT main"), 1);

    // Verify LLVM AOT matches with zero leaks!
    let bin = std::env::temp_dir().join(format!("taut_m2_perf_soundness_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT compile/run");
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success()
            && out.contains("main() => 1")
            && out.contains("live_objects=0"),
        "M2 realloc/arena/loop-hoist/int32-field/pdqsort AOT test failed:\nstdout={}\nstderr={}",
        out,
        String::from_utf8_lossy(&run.stderr)
    );
}


#[test]
fn mir_milestone3_casts_records_and_pure_calls_differential_parity_with_jit_and_llvm_aot() {
    let src = r#"
pub record Vec2 {
    x Int
    y Int
}

pub pure fn mix_casts(v Int, pad Int) Int
    ensures result >= -2147483648
{
    discard pad
    let u8v = (v as UInt8) as Int
    let i8v = (v as Int8) as Int
    let u16v = (v as UInt16) as Int
    let i16v = (v as Int16) as Int
    u8v + i8v * 3 + u16v * 5 + i16v * 7
}

pub pure fn narrow_u8_wrap_arith(a Int, b Int) Int
    ensures result >= 0 && result <= 255
{
    let x = a as UInt8
    let y = b as UInt8
    let z = x + y
    z as Int
}

pub pure fn narrow_i8_neg_wrap(a Int, pad Int) Int
    ensures result >= -128 && result <= 127
{
    discard pad
    let x = a as Int8
    let nx = -x
    nx as Int
}

pub pure fn shift_vec2(p Vec2, dx Int, dy Int) Vec2
    requires p.x >= -100000 && p.x <= 100000 && p.y >= -100000 && p.y <= 100000
    requires dx >= -100000 && dx <= 100000 && dy >= -100000 && dy <= 100000
    ensures result.x == p.x + dx && result.y == p.y + dy
{
    Vec2 { x = p.x + dx, y = p.y + dy }
}

pub pure fn record_cow_and_call(a Int, b Int) Int
    requires a >= -10000 && a <= 10000 && b >= -10000 && b <= 10000
    ensures result == a * 100 + (a + b + 5) * 10 + (b + 12)
{
    let orig = Vec2 { x = a, y = b }
    var copy = orig
    copy.x += 5
    copy.y += 12
    let shifted = shift_vec2(copy, b, 0)
    orig.x * 100 + shifted.x * 10 + shifted.y
}

pub pure fn record_branch_and_loop(a Int, b Int) Int
    requires a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000
    ensures result >= -1000000
{
    var px = a
    var py = b
    if a < 0 {
        px = -a
        py = b + 1
    }
    var p = Vec2 { x = px, y = py }
    var steps = 3
    if b >= 0 && b <= 10 {
        steps = b
    }
    var i = 0
    while i < steps
        invariant i >= 0 && i <= steps && p.x >= 0 && p.x <= 1000 + i * 2 && p.y >= -1000 - i && p.y <= 1001
        decreases steps - i
    {
        p.x += 2
        p.y -= 1
        i += 1
    }
    p.x * 31 + p.y
}

pub pure fn record_if_merge_eval(a Int, b Int) Int {
    let m = if a >= 0 { Vec2 { x = a, y = b } } else { Vec2 { x = -a, y = b + 1 } }
    m.x * 17 + m.y
}

pub fn main() Int {
    let xs = [-129, -128, -1, 0, 127, 128, 255, 256]
    var i = 0
    while i < len(xs) {
        let a = xs[i]
        let b = xs[len(xs) - 1 - i]
        if a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000 {
            print(mix_casts(a, b))
            print(narrow_u8_wrap_arith(a, b))
            print(narrow_i8_neg_wrap(a, b))
            print(record_cow_and_call(a, b))
            print(record_branch_and_loop(a, b))
            print(record_if_merge_eval(a, b))
        }
        i += 1
    }
    0
}
"#;
    let prog = parse(src).expect("parse Milestone 3 differential test");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "legacy verify failed: {:?}", rep.diagnostics);

    // Parallel MIR Milestone 3 verifier must prove EVERY contracted pure fn!
    let mir_rep = taut_verify::verify_program_via_mir(&prog);
    for fname in [
        "mix_casts",
        "narrow_u8_wrap_arith",
        "narrow_i8_neg_wrap",
        "shift_vec2",
        "record_cow_and_call",
        "record_branch_and_loop",
    ] {
        assert_eq!(
            mir_rep.outcome_of(fname),
            Some(&taut_verify::MirVerifyOutcome::Proved),
            "MIR verifier Milestone 3 failed to prove `{}`: {:?}",
            fname,
            mir_rep.outcome_of(fname)
        );
    }

    let base_mir = taut_mir::lower_program_to_mir(&prog);
    taut_mir::verify_mir_program(&base_mir).expect("base MIR invalid");
    let opt_mir = taut_mir::lower_program_to_ssa_mir(&prog, &rep.mir.to_mir_hints());
    taut_mir::verify_mir_program(&opt_mir).expect("opt MIR invalid");

    // This differential test explicitly probes modular wrapping (`narrow_u8_wrap_arith` / `narrow_i8_neg_wrap`)
    // matching `--unchecked-overflow` mode against the wrapping MIR evaluator; default checked-overflow
    // trapping on narrow/unsigned widths is verified in `combinatorial_backend_parity.rs`.
    let jit = taut_codegen::JitProgram::compile_with_options(&prog, None, None, None, false)
        .expect("Cranelift JIT compile");

    let pid = std::process::id();
    let bin = std::env::temp_dir().join(format!("taut_mir_m3_diff_{}", pid));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        checked_overflow: false,
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    opts.apply_ssa_mir(&opt_mir);
    let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("LLVM AOT compile/run");
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && stdout.contains("main() => 0") && stdout.contains("live_objects=0"),
        "LLVM AOT Milestone 3 differential run failed:\nstdout={}\nstderr={}",
        stdout,
        String::from_utf8_lossy(&run.stderr)
    );

    let llvm_vals: Vec<i64> = stdout
        .lines()
        .filter_map(|line| line.trim().parse::<i64>().ok())
        .collect();
    let xs = [-129i64, -128, -1, 0, 127, 128, 255, 256];
    assert_eq!(llvm_vals.len(), xs.len() * 6, "unexpected LLVM output:\n{}", stdout);

    for (idx, &a) in xs.iter().enumerate() {
        let b = xs[xs.len() - 1 - idx];
        let base_off = idx * 6;

        // 1. mix_casts(a, b)
        let m1_base = taut_mir::eval_mir_fn(
            &base_mir,
            "mix_casts",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let m1_opt = taut_mir::eval_mir_fn(
            &opt_mir,
            "mix_casts",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let j1 = jit.call_2("mix_casts", a, b).unwrap();
        assert_eq!((m1_base, m1_opt, j1), (llvm_vals[base_off], llvm_vals[base_off], llvm_vals[base_off]), "mix_casts({})", a);

        // 2. narrow_u8_wrap_arith(a, b) (matching `--unchecked-overflow` mode above)
        let m2_base = taut_mir::eval_mir_fn_unchecked(
            &base_mir,
            "narrow_u8_wrap_arith",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let m2_opt = taut_mir::eval_mir_fn_unchecked(
            &opt_mir,
            "narrow_u8_wrap_arith",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let j2 = jit.call_2("narrow_u8_wrap_arith", a, b).unwrap();
        assert_eq!((m2_base, m2_opt, j2), (llvm_vals[base_off + 1], llvm_vals[base_off + 1], llvm_vals[base_off + 1]), "narrow_u8_wrap_arith({}, {})", a, b);

        // 3. narrow_i8_neg_wrap(a, b)
        let m3_base = taut_mir::eval_mir_fn_unchecked(
            &base_mir,
            "narrow_i8_neg_wrap",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let m3_opt = taut_mir::eval_mir_fn_unchecked(
            &opt_mir,
            "narrow_i8_neg_wrap",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let j3 = jit.call_2("narrow_i8_neg_wrap", a, b).unwrap();
        assert_eq!((m3_base, m3_opt, j3), (llvm_vals[base_off + 2], llvm_vals[base_off + 2], llvm_vals[base_off + 2]), "narrow_i8_neg_wrap({})", a);

        // 4. record_cow_and_call(a, b)
        let m4_base = taut_mir::eval_mir_fn(
            &base_mir,
            "record_cow_and_call",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let m4_opt = taut_mir::eval_mir_fn(
            &opt_mir,
            "record_cow_and_call",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let j4 = jit.call_2("record_cow_and_call", a, b).unwrap();
        assert_eq!((m4_base, m4_opt, j4), (llvm_vals[base_off + 3], llvm_vals[base_off + 3], llvm_vals[base_off + 3]), "record_cow_and_call({}, {})", a, b);

        // 5. record_branch_and_loop(a, b)
        let m5_base = taut_mir::eval_mir_fn(
            &base_mir,
            "record_branch_and_loop",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let m5_opt = taut_mir::eval_mir_fn(
            &opt_mir,
            "record_branch_and_loop",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let j5 = jit.call_2("record_branch_and_loop", a, b).unwrap();
        assert_eq!((m5_base, m5_opt, j5), (llvm_vals[base_off + 4], llvm_vals[base_off + 4], llvm_vals[base_off + 4]), "record_branch_and_loop({}, {})", a, b);

        // 6. record_if_merge_eval(a, b)
        let m6_base = taut_mir::eval_mir_fn(
            &base_mir,
            "record_if_merge_eval",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let m6_opt = taut_mir::eval_mir_fn(
            &opt_mir,
            "record_if_merge_eval",
            &[taut_mir::MirValue::Int(a), taut_mir::MirValue::Int(b)],
        )
        .unwrap()
        .as_i64()
        .unwrap();
        let j6 = jit.call_2("record_if_merge_eval", a, b).unwrap();
        assert_eq!((m6_base, m6_opt, j6), (llvm_vals[base_off + 5], llvm_vals[base_off + 5], llvm_vals[base_off + 5]), "record_if_merge_eval({}, {})", a, b);
    }
}


#[test]
fn p0_tg_matmul_exact_and_unimplemented_tg_host_fail_closed_jit_and_aot() {
    let root_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();

    // 1. Exact `tg_matmul([2], [3]) => 6` across Float32, Float, Float16, BFloat16 + 2x3 @ 3x2,
    //    AND coexist with an unexecuted `@gpu.graph` using `tg_rmsnorm`/`tg_add` for shader export!
    let ok_src = r#"
import std.nn.gpu
import std.core as types
import std.gpu.tensor

@gpu.graph("tensor_dataflow")
pub pure fn mm_1x1(a tensor.Matrix[1, 1, Float32], b tensor.Matrix[1, 1, Float32]) tensor.Matrix[1, 1, Float32] {
    tensor.tg_matmul(a, b)
}

@gpu.graph("tensor_dataflow")
pub pure fn gpu_only_norm_add(
    x  tensor.Matrix[4, 4, Float16],
    nw tensor.Matrix[1, 4, Float16],
    b  tensor.Matrix[4, 4, Float16],
) tensor.Matrix[4, 4, Float16] {
    let h = tensor.tg_rmsnorm(x, nw)
    tensor.tg_add(h, b)
}

pub fn main() Int {
    // Core acceptance check: tg_matmul([2], [3]) == 6
    let a1 tensor.Matrix[1, 1, Float32] = tensor.tensor2d_from_data(1, 1, [2.0 as Float32])
    let b1 tensor.Matrix[1, 1, Float32] = tensor.tensor2d_from_data(1, 1, [3.0 as Float32])
    let c1 tensor.Matrix[1, 1, Float32] = mm_1x1(a1, b1)
    let r_f32 = ((c1.data[0] as Float) as Int)
    assert r_f32 == 6

    // Float64 / Float
    let af tensor.Matrix[1, 1, Float] = tensor.tensor2d_of(1, 1, [2.0])
    let bf tensor.Matrix[1, 1, Float] = tensor.tensor2d_of(1, 1, [3.0])
    let cf tensor.Matrix[1, 1, Float] = tensor.tg_matmul(af, bf)
    assert (cf.data[0] as Int) == 6

    // Float16 & BFloat16
    let ah tensor.Matrix[1, 1, Float16] = tensor.tensor2d_of(1, 1, [2.0 as Float16])
    let bh tensor.Matrix[1, 1, Float16] = tensor.tensor2d_of(1, 1, [3.0 as Float16])
    let ch tensor.Matrix[1, 1, Float16] = tensor.tg_matmul(ah, bh)
    assert ((ch.data[0] as Float) as Int) == 6

    let ab tensor.Matrix[1, 1, BFloat16] = tensor.tensor2d_of(1, 1, [2.0 as BFloat16])
    let bb tensor.Matrix[1, 1, BFloat16] = tensor.tensor2d_of(1, 1, [3.0 as BFloat16])
    let cb tensor.Matrix[1, 1, BFloat16] = tensor.tg_matmul(ab, bb)
    assert ((cb.data[0] as Float) as Int) == 6

    // 2x3 @ 3x2 = [[58, 64], [139, 154]]
    let a23 tensor.Matrix[2, 3, Float32] = tensor.tensor2d_from_data(2, 3, [
        1.0 as Float32, 2.0 as Float32, 3.0 as Float32,
        4.0 as Float32, 5.0 as Float32, 6.0 as Float32,
    ])
    let b32 tensor.Matrix[3, 2, Float32] = tensor.tensor2d_from_data(3, 2, [
        7.0 as Float32, 8.0 as Float32,
        9.0 as Float32, 10.0 as Float32,
        11.0 as Float32, 12.0 as Float32,
    ])
    let c22 tensor.Matrix[2, 2, Float32] = tensor.tg_matmul(a23, b32)
    assert c22.rows == 2 && c22.cols == 2 && len(c22.data) == 4
    assert ((c22.data[0] as Float) as Int) == 58
    assert ((c22.data[1] as Float) as Int) == 64
    assert ((c22.data[2] as Float) as Int) == 139
    assert ((c22.data[3] as Float) as Int) == 154

    r_f32
}
"#;
    let entry_ok = root_dir
        .join("target")
        .join(format!("test_p0_tg_matmul_ok_{}.taut", pid));
    fs::write(&entry_ok, ok_src).expect("write tg_matmul ok test");
    let prog_ok = taut_pkg::load_program_with_imports(&entry_ok).expect("load tg_matmul ok test");
    let _ = fs::remove_file(&entry_ok);
    let rep_ok = taut_verify::check_program(&prog_ok);
    assert!(rep_ok.ok, "tg_matmul ok verify failed: {:?}", rep_ok.diagnostics);

    // Cranelift JIT check (zero leaks)
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile(&prog_ok).expect("JIT compile tg_matmul ok");
        assert_eq!(jit.call_0("main").expect("JIT run tg_matmul ok"), 6);
        let st = taut_codegen::perceus::snapshot_stats();
        assert_eq!(st.live_objects, 0, "JIT tg_matmul leaked objects: {:?}", st);
    }

    // LLVM AOT check (zero leaks)
    let bin_ok = std::env::temp_dir().join(format!("taut_p0_tg_matmul_ok_{}", pid));
    let mut opts_ok = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts_ok.apply_verified_mir(&rep_ok.mir);
    let (_art, run_ok) = compile_and_run_for_test(&prog_ok, &bin_ok, &opts_ok).expect("AOT tg_matmul ok");
    let out_ok = String::from_utf8_lossy(&run_ok.stdout);
    assert!(
        run_ok.status.success() && out_ok.contains("main() => 6") && out_ok.contains("live_objects=0"),
        "AOT tg_matmul ok failed:\nstdout={}\nstderr={}",
        out_ok,
        String::from_utf8_lossy(&run_ok.stderr)
    );

    // 2. Unsupported host operations, non-float inputs and malformed buffers MUST fail
    //    explicitly in BOTH Cranelift JIT and LLVM AOT — never silently returning placeholder data!
    let fail_cases: &[(&str, &str)] = &[
        (
            "tg_rmsnorm",
            r#"
import std.core as types
import std.gpu.tensor
pub fn main() Int {
    let x tensor.Matrix[1, 2, Float32] = tensor.tensor2d_from_data(1, 2, [1.0 as Float32, 2.0 as Float32])
    let nw tensor.Tensor2D[Float32] = tensor.Tensor2D { rows = 1, cols = 2, data = [1.0 as Float32] }
    let y = tensor.tg_rmsnorm(x, nw)
    (y.data[0] as Float) as Int
}
"#,
        ),
        (
            "tg_rmsnorm",
            r#"
import std.gpu.tensor
pub fn main() Int {
    let x = tensor.tensor2d_of(1, 1, [2 as tensor.Q4_0])
    let y = tensor.tg_rmsnorm(x, x)
    y.rows
}
"#,
        ),
        (
            "tg_qmatmul",
            r#"
import std.core as types
import std.gpu.tensor
pub fn main() Int {
    let a tensor.Matrix[1, 1, Float16] = tensor.tensor2d_of(1, 1, [2.0 as Float16])
    let b tensor.Matrix[1, 1, tensor.Q4_0] = tensor.tensor2d_of(1, 1, [3 as tensor.Q4_0])
    let c = tensor.tg_qmatmul(a, b)
    (c.data[0] as Float) as Int
}
"#,
        ),
        (
            "tg_matmul",
            r#"
import std.core as types
import std.gpu.tensor
pub fn main() Int {
    let a tensor.Matrix[1, 1, tensor.Q4_0] = tensor.tensor2d_of(1, 1, [2 as tensor.Q4_0])
    let b tensor.Matrix[1, 1, tensor.Q4_0] = tensor.tensor2d_of(1, 1, [3 as tensor.Q4_0])
    let c = tensor.tg_matmul(a, b)
    c.data[0] as Int
}
"#,
        ),
        (
            "tg_mul",
            r#"
import std.gpu.tensor
pub fn main() Int {
    let a = tensor.tensor2d_of(1, 1, [2 as tensor.Q4_0])
    let y = tensor.tg_mul(a, a)
    y.rows
}
"#,
        ),
        (
            "tg_sub",
            r#"
import std.gpu.tensor
pub fn main() Int {
    let a = tensor.tensor2d_of(1, 1, [2 as tensor.Q4_0])
    let y = tensor.tg_sub(a, a)
    y.rows
}
"#,
        ),
        (
            "tg_scale",
            r#"
import std.gpu.tensor
pub fn main() Int {
    let a = tensor.tensor2d_of(1, 1, [2 as tensor.Q4_0])
    let y = tensor.tg_scale(a, 2.0)
    y.rows
}
"#,
        ),
        (
            "tg_mul",
            r#"
import std.gpu.tensor
pub fn main() Int {
    let a = tensor.tensor2d_from_data(1, 2, [1.0 as Float32, 2.0 as Float32])
    let b tensor.Tensor2D[Float32] = tensor.Tensor2D { rows = 1, cols = 2, data = [1.0 as Float32] }
    let y = tensor.tg_mul(a, b)
    y.rows
}
"#,
        ),
        (
            "tg_sub",
            r#"
import std.gpu.tensor
pub fn main() Int {
    let a = tensor.tensor2d_from_data(1, 2, [1.0 as Float32, 2.0 as Float32])
    let b tensor.Tensor2D[Float32] = tensor.Tensor2D { rows = 1, cols = 2, data = [1.0 as Float32, 2.0 as Float32, 3.0 as Float32] }
    let y = tensor.tg_sub(a, b)
    y.rows
}
"#,
        ),
    ];

    for (op_name, src) in fail_cases {
        let entry = root_dir
            .join("target")
            .join(format!("test_p0_tg_fail_{}_{}.taut", op_name, pid));
        fs::write(&entry, src).expect("write tg fail test");
        let prog = taut_pkg::load_program_with_imports(&entry).expect("load tg fail test");
        let _ = fs::remove_file(&entry);
        let rep = taut_verify::check_program(&prog);
        assert!(
            rep.ok,
            "static verification for `{}` should pass so @gpu.graph shape proofs stay intact: {:?}",
            op_name,
            rep.diagnostics
        );

        // Cranelift JIT MUST return Err naming the primitive
        {
            let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            taut_codegen::perceus::reset_stats();
            let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile tg fail test");
            let err = jit
                .call_0("main")
                .expect_err(&format!("JIT host call to `{}` MUST fail explicitly", op_name));
            assert!(
                err.contains(op_name) && err.contains("no equivalent CPU host implementation"),
                "unexpected JIT error for `{}`: {}",
                op_name,
                err
            );
            let st = taut_codegen::perceus::snapshot_stats();
            assert_eq!(st.live_objects, 0, "JIT fail path for `{}` leaked: {:?}", op_name, st);
        }

        // LLVM AOT MUST exit non-zero with clear stderr naming the primitive
        let bin = std::env::temp_dir().join(format!("taut_p0_tg_fail_{}_{}", op_name, pid));
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("AOT compile tg fail test");
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            !run.status.success()
                && stderr.contains(op_name)
                && stderr.contains("no equivalent CPU host implementation"),
            "AOT host call to `{}` MUST exit non-zero with clear error:\nstatus={:?}\nstdout={}\nstderr={}",
            op_name,
            run.status,
            String::from_utf8_lossy(&run.stdout),
            stderr
        );
    }

    // 3. Same-thread JIT (including `taut test` non-abort mode): MUST stop immediately after
    //    `tg_host_unsupported` without ever reading/printing the placeholder value!
    let stop_same_thread_src = r#"
import std.core as types
import std.gpu.tensor
pub fn main() Int {
    let x tensor.Matrix[1, 1, Float32] = tensor.tensor2d_from_data(1, 1, [2.0 as Float32])
    let nw tensor.Tensor2D[Float32] = tensor.Tensor2D { rows = 1, cols = 1, data = [1.0 as Float32, 1.0 as Float32] }
    let y = tensor.tg_rmsnorm(x, nw)
    discard print(999111)
    let v = (y.data[0] as Float) as Int
    discard print(v)
    v
}
"#;
    let entry_st = root_dir
        .join("target")
        .join(format!("test_p0_tg_stop_same_thread_{}.taut", pid));
    fs::write(&entry_st, stop_same_thread_src).expect("write same-thread stop test");
    let prog_st = taut_pkg::load_program_with_imports(&entry_st).expect("load same-thread stop test");
    let _ = fs::remove_file(&entry_st);
    let rep_st = taut_verify::check_program(&prog_st);
    assert!(rep_st.ok, "same-thread stop verify failed: {:?}", rep_st.diagnostics);
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_codegen::perceus::reset_stats();
        let _ = taut_codegen::perceus::taut_rt_print_int(0);
        let jit = taut_codegen::JitProgram::compile(&prog_st).expect("JIT compile same-thread stop");
        let err = jit
            .call_0("main")
            .expect_err("same-thread tg_rmsnorm MUST fail");
        assert!(
            err.contains("tg_rmsnorm") && err.contains("no equivalent CPU host implementation"),
            "unexpected same-thread error: {}",
            err
        );
        assert_eq!(
            taut_codegen::JitProgram::last_printed(),
            0,
            "same-thread JIT MUST abort immediately before printing placeholder value"
        );
        let st = taut_codegen::perceus::snapshot_stats();
        assert_eq!(st.live_objects, 0, "same-thread JIT abort leaked objects: {:?}", st);
    }

    // 4. Worker thread (`thread_spawn` + `thread_join`) AND M:N task (`task_spawn` + `task_join`):
    //    worker calling RMSNorm with malformed weights MUST abort immediately without handing placeholder `2`
    //    back to parent, and parent MUST observably fail in BOTH JIT and LLVM AOT!
    let worker_cases: &[(&str, &str)] = &[
        (
            "thread_spawn",
            r#"
import std.core as types
import std.gpu.tensor
import std.sync
pub fn main() Int {
    let th = sync.thread_start(|| {
        let x tensor.Matrix[1, 1, Float32] = tensor.tensor2d_from_data(1, 1, [2.0 as Float32])
        let nw tensor.Tensor2D[Float32] = tensor.Tensor2D { rows = 1, cols = 1, data = [1.0 as Float32, 1.0 as Float32] }
        let y = tensor.tg_rmsnorm(x, nw)
        discard print(777111)
        (y.data[0] as Float) as Int
    })
    let res = th.join()
    discard print(888111)
    assert res == 2
    res
}
"#,
        ),
        (
            "task_spawn",
            r#"
import std.core as types
import std.gpu.tensor
import std.sync as sched
pub fn main() Int {
    let h = sched.spawn(|| {
        let x tensor.Matrix[1, 1, Float32] = tensor.tensor2d_from_data(1, 1, [2.0 as Float32])
        let nw tensor.Tensor2D[Float32] = tensor.Tensor2D { rows = 1, cols = 1, data = [1.0 as Float32, 1.0 as Float32] }
        let y = tensor.tg_rmsnorm(x, nw)
        discard print(777222)
        (y.data[0] as Float) as Int
    })
    let res = sched.join(h)
    discard print(888222)
    assert res == 2
    res
}
"#,
        ),
    ];

    for (kind, src) in worker_cases {
        let entry = root_dir
            .join("target")
            .join(format!("test_p0_tg_worker_{}_{}.taut", kind, pid));
        fs::write(&entry, src).expect("write worker fail test");
        let prog = taut_pkg::load_program_with_imports(&entry).expect("load worker fail test");
        let _ = fs::remove_file(&entry);
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "worker `{}` verify failed: {:?}", kind, rep.diagnostics);

        // Cranelift JIT: worker error MUST propagate to caller, neither worker nor parent prints
        // post-error markers, and `live_objects == 0`!
        {
            let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            taut_codegen::perceus::reset_stats();
            let _ = taut_codegen::perceus::taut_rt_print_int(0);
            let jit = taut_codegen::JitProgram::compile(&prog).expect("JIT compile worker fail test");
            let err = jit
                .call_0("main")
                .expect_err(&format!("JIT `{}` worker calling tg_rmsnorm MUST fail", kind));
            assert!(
                err.contains("tg_rmsnorm") && err.contains("no equivalent CPU host implementation"),
                "unexpected JIT `{}` worker error: {}",
                kind,
                err
            );
            assert_eq!(
                taut_codegen::JitProgram::last_printed(),
                0,
                "JIT `{}` MUST NOT execute print after tg_rmsnorm in worker or parent",
                kind
            );
            let st = taut_codegen::perceus::snapshot_stats();
            assert_eq!(st.live_objects, 0, "JIT `{}` worker abort leaked: {:?}", kind, st);
        }

        // LLVM AOT: worker error MUST exit non-zero without printing post-error markers!
        let bin = std::env::temp_dir().join(format!("taut_p0_tg_worker_{}_{}", kind, pid));
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let (_art, run) = compile_and_run_for_test(&prog, &bin, &opts).expect("AOT compile worker fail test");
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            !run.status.success()
                && stderr.contains("tg_rmsnorm")
                && !stdout.contains("777")
                && !stdout.contains("888"),
            "AOT `{}` worker calling tg_rmsnorm MUST fail immediately:\nstatus={:?}\nstdout={}\nstderr={}",
            kind,
            run.status,
            stdout,
            stderr
        );
    }
}









#[test]
fn range_endpoints_run_once_in_source_order_on_jit_and_aot() {
    let program = parse(r#"
pub fn main() Int {
    var x = 0
    var count = 0
    for i in { x = x * 2 + 1; x }..{ x = x * 2 + 2; x } { count += 1 }
    count * 10 + x
}
"#).unwrap();
    {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let jit = taut_codegen::JitProgram::compile(&program).unwrap();
        assert_eq!(jit.call_0("main").unwrap(), 34);
    }
    let bin = std::env::temp_dir().join(format!("taut_range_order_{}", std::process::id()));
    let (_, run) = compile_and_run_for_test(&program, &bin, &BuildOptions::default()).unwrap();
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "main() => 34");
    let _ = fs::remove_file(bin);
}


#[test]
fn evolve_round7_jit_aot_verifier_parity_for_int64_arith_and_record_alias_eq() {
    let cases = [
        (
            "lhs_int_lit_plus_int64",
            r#"
impl Eq for Int {
    pure fn eq(self, other Int) Bool { false }
}

impl Eq for Int64 {
    pure fn eq(self, other Int64) Bool { true }
}

pub pure fn compute() Int {
    let a Int64 = 3
    let b = 1 + a
    if b.eq(b) { 7 } else { 0 }
}
"#,
            7i64,
            0i64,
        ),
        (
            "record_alias_eq_dispatch",
            r#"
pub record R {
    x Int
}

pub type RR = R

impl Eq for R {
    pure fn eq(self, other R) Bool { false }
}

impl Eq for RR {
    pure fn eq(self, other RR) Bool { true }
}

pub pure fn compute() Int {
    let a RR = R { x = 3 }
    if a.eq(a) { 7 } else { 0 }
}
"#,
            7i64,
            0i64,
        ),
        (
            "record_base_eq_control",
            r#"
pub record R {
    x Int
}

pub type RR = R

impl Eq for R {
    pure fn eq(self, other R) Bool { false }
}

impl Eq for RR {
    pure fn eq(self, other RR) Bool { true }
}

pub pure fn compute() Int {
    let a R = R { x = 3 }
    if a.eq(a) { 7 } else { 0 }
}
"#,
            0i64,
            7i64,
        ),
    ];

    let v1 = parse(
        r#"
import std.evolve
@evolve.schema("parity.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    for (label, shared_defs, expected, wrong) in cases {
        let exec_prog = parse(&format!(
            "{shared_defs}\npub fn main() Int {{ compute() }}\n"
        ))
        .unwrap();

        // 1. Cranelift JIT execution
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&exec_prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            let jit_val = jit
                .call_0("main")
                .unwrap_or_else(|e| panic!("JIT run failed for {label}: {e}"));
            assert_eq!(
                jit_val, expected,
                "JIT result mismatch for {label}: got {jit_val}, want {expected}"
            );
        }

        // 2. LLVM AOT -O2 execution
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r7_parity_{}_{}",
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&exec_prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT compile/run failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(
            run.status.success(),
            "LLVM AOT exited non-zero for {label}: {}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&run.stdout).lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}"
        );

        // 3. Evolution verifier MUST prove `flag == expected` AND reject `flag == wrong`!
        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import std.evolve
{shared_defs}

@evolve.schema("parity.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}

@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{
        Box@v2 {{ v = o.v, flag = compute() }}
    }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{
        Box@v1 {{ v = n.v }}
    }}
"#
            ))
            .unwrap()
        };

        let rep_ok = taut_evolve::check_evolution(&v1, &make_v2(expected));
        assert!(
            rep_ok.safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}: {:?}",
            rep_ok
        );
        let rep_bad = taut_evolve::check_evolution(&v1, &make_v2(wrong));
        assert!(
            !rep_bad.safe_to_release,
            "verifier must reject opposite result `{wrong}` for {label}: {:?}",
            rep_bad
        );
    }
}


#[test]
fn evolve_round8_jit_aot_verifier_parity_for_if_match_alias_and_mixed_int() {
    let cases = [
        (
            "if_false_rr_then_r_else",
            r#"
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn compute() Int {
    let a RR = R { x = 3 }
    let b R = R { x = 4 }
    let c = if false { a } else { b }
    if c.eq(c) { 7 } else { 0 }
}
"#,
            7i64,
            0i64,
        ),
        (
            "match_false_rr_first_r_second",
            r#"
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn compute() Int {
    let a RR = R { x = 3 }
    let b R = R { x = 4 }
    let c = match false {
        true => a
        false => b
    }
    if c.eq(c) { 7 } else { 0 }
}
"#,
            7i64,
            0i64,
        ),
        (
            "explicit_cast_i64_plus_i8_cast",
            r#"
pub pure fn compute() Int {
    let a Int64 = 4
    let b Int8 = 3
    (a + (b as Int64)) as Int
}
"#,
            7i64,
            0i64,
        ),
    ];

    let v1 = parse(
        r#"
import std.evolve
@evolve.schema("parity8.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    for (label, shared_defs, expected, wrong) in cases {
        let exec_prog = parse(&format!(
            "{shared_defs}\npub fn main() Int {{ compute() }}\n"
        ))
        .unwrap();

        // 1. Cranelift JIT
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&exec_prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(jit.call_0("main").unwrap(), expected, "JIT mismatch for {label}");
        }

        // 2. LLVM AOT -O2
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r8_parity_{}_{}",
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&exec_prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        assert_eq!(
            String::from_utf8_lossy(&run.stdout).lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}"
        );

        // 3. Evolution verifier
        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import std.evolve
{shared_defs}
@evolve.schema("parity8.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(
            taut_evolve::check_evolution(&v1, &make_v2(expected)).safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}"
        );
        assert!(
            !taut_evolve::check_evolution(&v1, &make_v2(wrong)).safe_to_release,
            "verifier must reject opposite result `{wrong}` for {label}"
        );
    }

    // Also confirm `Int64 + Int8` fails BOTH normal compiler (`E0205`) AND evolution verifier!
    let mixed_prog = parse(
        r#"
pub pure fn compute() Int {
    let a Int64 = 4
    let b Int8 = 3
    (a + b) as Int
}
pub fn main() Int { compute() }
"#,
    )
    .unwrap();
    let vrep = taut_verify::check_program(&mixed_prog);
    assert!(
        !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == "E0205"),
        "normal compiler must reject Int64 + Int8 with E0205: {:?}",
        vrep.diagnostics
    );
    let mixed_v2 = parse(
        r#"
import std.evolve
pub pure fn compute() Int {
    let a Int64 = 4
    let b Int8 = 3
    (a + b) as Int
}
@evolve.schema("parity8.Box")
pub record Box {
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == 7
}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, flag = compute() } }
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
    )
    .unwrap();
    assert!(
        !taut_evolve::check_evolution(&v1, &mixed_v2).safe_to_release,
        "evolution verifier must also reject Int64 + Int8 matching E0205"
    );
}


#[test]
fn evolve_round9_jit_aot_verifier_parity_for_match_binding_compound_lit_eq_param_and_u8_const() {
    let cases = [
        (
            "match_first_arm_pattern_binding_rr",
            r#"
pub record R { x Int }
pub type RR = R
pub enum Payload { Empty, Value(RR) }
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn compute() Int {
    let p = Payload.Empty
    let b R = R { x = 4 }
    let c = match p {
        Value(z) => z
        _ => b
    }
    if c.eq(c) { 7 } else { 0 }
}
"#,
            7i64,
            0i64,
        ),
        (
            "compound_lhs_int_lit_plus_int8",
            r#"
impl Eq for Int { pure fn eq(self, other Int) Bool { false } }
impl Eq for Int8 { pure fn eq(self, other Int8) Bool { true } }
pub pure fn compute() Int {
    let a Int8 = 3
    let b = (1 + 2) + a
    if b.eq(b) { 7 } else { 0 }
}
"#,
            0i64,
            7i64,
        ),
        (
            "inherent_int64_eq_taking_int8",
            r#"
impl Int64 {
    pure fn eq(self, other Int8) Bool { true }
}
pub pure fn compute() Int {
    let a Int64 = 4
    let b Int8 = 3
    if a.eq(b) { 7 } else { 0 }
}
"#,
            7i64,
            0i64,
        ),
        (
            "u8_plus_nonneg_const_expr",
            r#"
pub pure fn compute() Int {
    let a UInt8 = 4
    (a + (1 + 2)) as Int
}
"#,
            7i64,
            0i64,
        ),
    ];

    let v1 = parse(
        r#"
import std.evolve
@evolve.schema("parity9.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    for (label, shared_defs, expected, wrong) in cases {
        let exec_prog = parse(&format!(
            "{shared_defs}\npub fn main() Int {{ compute() }}\n"
        ))
        .unwrap();

        // 1. Cranelift JIT
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&exec_prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(jit.call_0("main").unwrap(), expected, "JIT mismatch for {label}");
        }

        // 2. LLVM AOT -O2
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r9_parity_{}_{}",
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&exec_prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        assert_eq!(
            String::from_utf8_lossy(&run.stdout).lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}"
        );

        // 3. Evolution verifier
        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import std.evolve
{shared_defs}
@evolve.schema("parity9.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(
            taut_evolve::check_evolution(&v1, &make_v2(expected)).safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}"
        );
        assert!(
            !taut_evolve::check_evolution(&v1, &make_v2(wrong)).safe_to_release,
            "verifier must reject opposite result `{wrong}` for {label}"
        );
    }

    // Confirm `Int64.eq(self, other Int8)` rejects explicit `Int64` arg in BOTH compiler (`E0205`) & verifier!
    let bad_eq_prog = parse(
        r#"
impl Int64 {
    pure fn eq(self, other Int8) Bool { true }
}
pub pure fn compute() Int {
    let a Int64 = 4
    let c Int64 = 3
    if a.eq(c) { 7 } else { 0 }
}
pub fn main() Int { compute() }
"#,
    )
    .unwrap();
    let vrep = taut_verify::check_program(&bad_eq_prog);
    assert!(
        !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == "E0205"),
        "normal compiler must reject Int64 arg passed to Int64.eq(self, other Int8) with E0205: {:?}",
        vrep.diagnostics
    );
    let bad_eq_v2 = parse(
        r#"
import std.evolve
impl Int64 {
    pure fn eq(self, other Int8) Bool { true }
}
pub pure fn compute() Int {
    let a Int64 = 4
    let c Int64 = 3
    if a.eq(c) { 7 } else { 0 }
}
@evolve.schema("parity9.Box")
pub record Box {
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == 7
}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 { Box@v2 { v = o.v, flag = compute() } }
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 { Box@v1 { v = n.v } }
"#,
    )
    .unwrap();
    assert!(
        !taut_evolve::check_evolution(&v1, &bad_eq_v2).safe_to_release,
        "evolution verifier must reject Int64 arg passed to Int64.eq(self, other Int8)"
    );
}


#[test]
fn evolve_round10_jit_aot_verifier_parity_for_u64_cmp_opt_res_match_inherent_eq_and_param_compat() {
    let cases = [
        (
            "compound_lhs_u64_gt_zero",
            r#"
pub pure fn compute() Int {
    let a = (-1) as UInt64
    let b = (0 + 0) + a
    if b > 0 { 7 } else { 0 }
}
"#,
            0i64,
            7i64,
        ),
        (
            "single_lhs_u64_gt_zero_control",
            r#"
pub pure fn compute() Int {
    let a = (-1) as UInt64
    let b = 0 + a
    if b > 0 { 7 } else { 0 }
}
"#,
            7i64,
            0i64,
        ),
        (
            "match_option_rr_param_with_none",
            r#"
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(p Option[RR]) Int {
    let b R = R { x = 4 }
    let c = match p {
        Some(z) => z
        None => b
    }
    if c.eq(c) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            7i64,
            0i64,
        ),
        (
            "match_result_rr_param_with_err",
            r#"
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(p Result[RR, Int]) Int {
    let b R = R { x = 4 }
    let c = match p {
        Ok(z) => z
        Err(_) => b
    }
    if c.eq(c) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(Err(5)) }
"#,
            7i64,
            0i64,
        ),
        (
            "inherent_eq_beats_impl_eq_dot_eq",
            r#"
pub record R { x Int }
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl R { pure fn eq(self, other R) Bool { true } }
pub pure fn compute() Int {
    let a = R { x = 1 }
    if a.eq(a) { 7 } else { 0 }
}
"#,
            7i64,
            0i64,
        ),
        (
            "inherent_eq_beats_impl_eq_op_eq",
            r#"
pub record R { x Int }
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl R { pure fn eq(self, other R) Bool { true } }
pub pure fn compute() Int {
    let a = R { x = 1 }
    if a == a { 7 } else { 0 }
}
"#,
            7i64,
            0i64,
        ),
        (
            "helper_arg_compound_untyped_lhs_i8",
            r#"
pub pure fn id_i8(x Int8) Int { x as Int }
pub pure fn compute() Int {
    let a Int8 = 3
    id_i8((1 + 1) + a)
}
"#,
            5i64,
            0i64,
        ),
    ];

    let v1 = parse(
        r#"
import std.evolve
@evolve.schema("parity10.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    for (label, shared_defs, expected, wrong) in cases {
        let exec_prog = parse(&format!(
            "{shared_defs}\npub fn main() Int {{ compute() }}\n"
        ))
        .unwrap();

        // 1. Cranelift JIT
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&exec_prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(jit.call_0("main").unwrap(), expected, "JIT mismatch for {label}");
        }

        // 2. LLVM AOT -O2
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r10_parity_{}_{}",
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&exec_prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        assert_eq!(
            String::from_utf8_lossy(&run.stdout).lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}"
        );

        // 3. Evolution verifier
        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import std.evolve
{shared_defs}
@evolve.schema("parity10.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(
            taut_evolve::check_evolution(&v1, &make_v2(expected)).safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}"
        );
        assert!(
            !taut_evolve::check_evolution(&v1, &make_v2(wrong)).safe_to_release,
            "verifier must reject opposite result `{wrong}` for {label}"
        );
    }

    // Confirm Option[Int64] -> Option[Int8] & (Int64, Int) -> (Int8, Int) fail BOTH compiler (E0205) & verifier!
    for (label, body) in [
        (
            "opt_i64_to_i8",
            r#"
pub pure fn take_opt(x Option[Int8]) Int { match x { Some(v) => v as Int  None => 0 } }
pub pure fn compute() Int { let a Option[Int64] = Some(1); take_opt(a) }
"#,
        ),
        (
            "tup_i64_to_i8",
            r#"
pub pure fn take_tup(p (Int8, Int)) Int { (p.0 as Int) + p.1 }
pub pure fn compute() Int { let t (Int64, Int) = (1, 2); take_tup(t) }
"#,
        ),
    ] {
        let prog = parse(&format!("{body}\npub fn main() Int {{ compute() }}\n")).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == "E0205"),
            "normal compiler must reject {label} with E0205: {:?}",
            vrep.diagnostics
        );
        let v2 = parse(&format!(
            r#"
import std.evolve
{body}
@evolve.schema("parity10.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self >= 0 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
        ))
        .unwrap();
        assert!(
            !taut_evolve::check_evolution(&v1, &v2).safe_to_release,
            "evolution verifier must also reject {label} matching E0205"
        );
    }
}


#[test]
fn evolve_round11_jit_aot_verifier_parity_for_if_sign_nested_match_two_ifaces_and_e0205() {
    use taut_syntax::parse;

    let v1 = parse(
        r#"
import std.evolve
@evolve.schema("parity11.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    // Positive 3-way parity cases: Cranelift JIT, LLVM AOT -O2, and evolution verifier MUST agree!
    let positive_cases: [(&str, &str, i64, i64); 9] = [
        (
            "if_false_u64_then_i64_else",
            r#"
pub pure fn compute() Int {
    let a = (-1) as UInt64
    let b = (0 + 0) + a
    if (if false { a } else { b }) > 0 { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
        (
            "if_false_i64_then_u64_else",
            r#"
pub pure fn compute() Int {
    let a = (-1) as UInt64
    let b = (0 + 0) + a
    if (if false { b } else { a }) > 0 { 7 } else { 0 }
}
"#,
            0,
            7,
        ),
        (
            "nested_match_option_rr_none",
            r#"
interface Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(k Int, p Option[RR]) Int {
    let b R = R { x = 4 }
    let c = match k {
        1 => match p {
            Some(z) => z
            _ => b
        }
        _ => b
    }
    if c.eq(c) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(2, None) }
"#,
            7,
            0,
        ),
        (
            "two_ifaces_other_first_method",
            r#"
interface Other { fn eq(self, other Self) Bool }
interface Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
impl Other for R { pure fn eq(self, other R) Bool { true } }
impl Eq for R { pure fn eq(self, other R) Bool { false } }
pub pure fn compute() Int {
    let a = R { x = 1 }
    if a.eq(a) { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
        (
            "two_ifaces_other_first_op",
            r#"
interface Other { fn eq(self, other Self) Bool }
interface Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
impl Other for R { pure fn eq(self, other R) Bool { true } }
impl Eq for R { pure fn eq(self, other R) Bool { false } }
pub pure fn compute() Int {
    let a = R { x = 1 }
    if a == a { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
        (
            "two_ifaces_eq_first_op",
            r#"
interface Other { fn eq(self, other Self) Bool }
interface Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Other for R { pure fn eq(self, other R) Bool { true } }
pub pure fn compute() Int {
    let a = R { x = 1 }
    if a == a { 7 } else { 0 }
}
"#,
            0,
            7,
        ),
        (
            "explicit_cast_opt_i8",
            r#"
pub pure fn take_opt(x Option[Int8]) Int { match x { Some(v) => v as Int  None => 0 } }
pub pure fn compute() Int { let a Option[Int8] = Some(1 as Int8); take_opt(a) }
"#,
            1,
            0,
        ),
        (
            "explicit_cast_tup_i8",
            r#"
pub pure fn take_tup(p (Int8, Int)) Int { (p.0 as Int) + p.1 }
pub pure fn compute() Int { let t (Int8, Int) = (1 as Int8, 2); take_tup(t) }
"#,
            3,
            0,
        ),
        (
            "explicit_cast_b_as_u64_eq_a",
            r#"
pub pure fn compute() Int {
    let a = (-1) as UInt64
    let b = (0 + 0) + a
    if (b as UInt64) == a { 7 } else { 0 }
}
"#,
            7,
            0,
        ),
    ];

    for (idx, (label, shared_defs, expected, wrong)) in positive_cases.iter().enumerate() {
        let run_src = format!("{shared_defs}\npub fn main() Int {{ compute() }}\n");
        let prog = parse(&run_src).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            vrep.ok,
            "normal compiler must accept {label}: {:?}",
            vrep.diagnostics
        );
        // 1. Cranelift JIT
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(
                jit.call_0("main").unwrap(),
                *expected,
                "Cranelift JIT mismatch for {label}"
            );
        }

        // 2. LLVM AOT -O2
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r11_parity_{}_{}_{}",
            idx,
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        let aot_out = String::from_utf8_lossy(&run.stdout);
        let first_line = aot_out.lines().next().unwrap_or("").trim();
        assert_eq!(
            first_line,
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}: {aot_out}"
        );

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import std.evolve
{shared_defs}
@evolve.schema("parity11.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(
            taut_evolve::check_evolution(&v1, &make_v2(*expected)).safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}"
        );
        assert!(
            !taut_evolve::check_evolution(&v1, &make_v2(*wrong)).safe_to_release,
            "verifier must reject opposite result `{wrong}` for {label}"
        );
    }

    // Negative parity cases: BOTH normal compiler (E0205) AND evolution verifier MUST reject!
    for (label, body) in [
        (
            "opt_bool_none_to_i8",
            r#"
pub pure fn take_opt(x Option[Int8]) Int { match x { Some(v) => v as Int  None => 0 } }
pub pure fn compute() Int { let a Option[Bool] = None; take_opt(a) }
"#,
        ),
        (
            "res_i8_text_ok_to_i8_bool",
            r#"
pub pure fn take_res(r Result[Int8, Bool]) Int { match r { Ok(v) => v as Int  Err(_) => 0 } }
pub pure fn compute() Int { let r Result[Int8, Text] = Ok(1 as Int8); take_res(r) }
"#,
        ),
        (
            "opt_i8_untyped_some_1",
            r#"
pub pure fn take_opt(x Option[Int8]) Int { match x { Some(v) => v as Int  None => 0 } }
pub pure fn compute() Int { let a Option[Int8] = Some(1); take_opt(a) }
"#,
        ),
        (
            "tup_i8_untyped_1_2",
            r#"
pub pure fn take_tup(p (Int8, Int)) Int { (p.0 as Int) + p.1 }
pub pure fn compute() Int { let t (Int8, Int) = (1, 2); take_tup(t) }
"#,
        ),
        (
            "compound_b_eq_a",
            r#"
pub pure fn compute() Int {
    let a = (-1) as UInt64
    let b = (0 + 0) + a
    if b == a { 7 } else { 0 }
}
"#,
        ),
        (
            "compound_inline_eq_a",
            r#"
pub pure fn compute() Int {
    let a = (-1) as UInt64
    if ((0 + 0) + a) == a { 7 } else { 0 }
}
"#,
        ),
    ] {
        let prog = parse(&format!("{body}\npub fn main() Int {{ compute() }}\n")).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == "E0205"),
            "normal compiler must reject {label} with E0205: {:?}",
            vrep.diagnostics
        );
        let v2 = parse(&format!(
            r#"
import std.evolve
{body}
@evolve.schema("parity11.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self >= 0 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
        ))
        .unwrap();
        assert!(
            !taut_evolve::check_evolution(&v1, &v2).safe_to_release,
            "evolution verifier must also reject {label} matching E0205"
        );
    }
}


#[test]
fn evolve_round12_jit_aot_verifier_parity_for_tuple_match_if_none_let_tuple_ret_enum_and_match_i8() {
    use taut_syntax::parse;

    let v1 = parse(
        r#"
import std.evolve
@evolve.schema("parity12.Box")
pub record Box {
    @evolve.field(1) v Int
}
"#,
    )
    .unwrap();

    // Positive 3-way parity cases: Cranelift JIT, LLVM AOT -O2, normal compiler, and evolution verifier MUST agree!
    let positive_cases: [(&str, &str, i64, i64); 5] = [
        (
            "match_returning_tuple_dot0_alias_eq",
            r#"
interface Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(p Option[RR]) Int {
    let b R = R { x = 4 }
    let t = match p {
        Some(z) => (z, 1)
        _ => (b, 1)
    }
    if t.0.eq(t.0) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            7,
            0,
        ),
        (
            "if_false_typed_none_else_some_b_alias_eq",
            r#"
interface Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn compute() Int {
    let a Option[RR] = None
    let b R = R { x = 4 }
    let t = if false { a } else { Some(b) }
    match t {
        Some(x) => if x.eq(x) { 7 } else { 0 }
        None => 0
    }
}
"#,
            7,
            0,
        ),
        (
            "match_first_arm_let_tuple_destructure_alias_eq",
            r#"
interface Eq { fn eq(self, other Self) Bool }
pub record R { x Int }
pub type RR = R
impl Eq for R { pure fn eq(self, other R) Bool { false } }
impl Eq for RR { pure fn eq(self, other RR) Bool { true } }
pub pure fn pick(p Option[RR]) Int {
    let b R = R { x = 4 }
    let c = match p {
        Some(z) => {
            let (inner, _i) = (z, 1)
            inner
        }
        _ => b
    }
    if c.eq(c) { 7 } else { 0 }
}
pub pure fn compute() Int { pick(None) }
"#,
            7,
            0,
        ),
        (
            "enum_payload_explicit_i8_cast",
            r#"
pub enum Payload { Value(Int8) }
pub pure fn compute() Int {
    let p = Payload.Value(7 as Int8)
    match p { Value(x) => x as Int }
}
"#,
            7,
            0,
        ),
        (
            "match_expected_i8_arg",
            r#"
pub pure fn id_i8(v Int8) Int { v as Int }
pub pure fn compute() Int {
    id_i8(match true {
        true => 3
        _ => 4
    })
}
"#,
            3,
            4,
        ),
    ];

    for (idx, (label, shared_defs, expected, wrong)) in positive_cases.iter().enumerate() {
        let run_src = format!("{shared_defs}\npub fn main() Int {{ compute() }}\n");
        let prog = parse(&run_src).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            vrep.ok,
            "normal compiler must accept {label}: {:?}",
            vrep.diagnostics
        );
        {
            let _guard = PERCEUS_TEST_LOCK
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let jit = taut_codegen::JitProgram::compile(&prog)
                .unwrap_or_else(|e| panic!("JIT compile failed for {label}: {e}"));
            assert_eq!(
                jit.call_0("main").unwrap(),
                *expected,
                "Cranelift JIT mismatch for {label}"
            );
        }
        let bin = std::env::temp_dir().join(format!(
            "taut_evolve_r12_parity_{}_{}_{}",
            idx,
            label,
            std::process::id()
        ));
        let opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        let (_, run) = compile_and_run_for_test(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("LLVM AOT failed for {label}: {e}"));
        let _ = fs::remove_file(&bin);
        assert!(run.status.success(), "LLVM AOT exited non-zero for {label}");
        let aot_out = String::from_utf8_lossy(&run.stdout);
        assert_eq!(
            aot_out.lines().next().unwrap_or("").trim(),
            format!("main() => {expected}"),
            "LLVM AOT -O2 mismatch for {label}: {aot_out}"
        );

        let make_v2 = |target: i64| {
            parse(&format!(
                r#"
import std.evolve
{shared_defs}
@evolve.schema("parity12.Box")
pub record Box {{
    @evolve.field(1) v Int
    @evolve.field(2) flag Int where self == {target}
}}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
            ))
            .unwrap()
        };
        assert!(
            taut_evolve::check_evolution(&v1, &make_v2(*expected)).safe_to_release,
            "verifier must prove true runtime result `{expected}` for {label}"
        );
        assert!(
            !taut_evolve::check_evolution(&v1, &make_v2(*wrong)).safe_to_release,
            "verifier must reject wrong result `{wrong}` for {label}"
        );
    }

    // Negative parity cases: BOTH normal compiler (E0205) AND evolution verifier MUST reject!
    for (label, body) in [
        (
            "helper_ret_i64_as_i8",
            r#"
pub pure fn f(x Int64) Int8 { x }
pub pure fn compute() Int { f(7 as Int64) as Int }
"#,
        ),
        (
            "helper_ret_tuple_i64_as_i8",
            r#"
pub pure fn f(x Int64) (Int8, Int) { (x, 1) }
pub pure fn compute() Int { f(7 as Int64).0 as Int }
"#,
        ),
        (
            "helper_ret_opt_bool_as_opt_i8",
            r#"
pub pure fn f(x Option[Bool]) Option[Int8] { x }
pub pure fn compute() Int {
    let a Option[Bool] = None
    match f(a) { Some(v) => v as Int  None => 0 }
}
"#,
        ),
        (
            "enum_payload_i64_to_i8",
            r#"
pub enum Payload { Value(Int8) }
pub pure fn compute() Int {
    let p = Payload.Value(7 as Int64)
    match p { Value(x) => x as Int }
}
"#,
        ),
        (
            "enum_payload_untyped_lit_to_i8",
            r#"
pub enum Payload { Value(Int8) }
pub pure fn compute() Int {
    let p = Payload.Value(7)
    match p { Value(x) => x as Int }
}
"#,
        ),
    ] {
        let prog = parse(&format!("{body}\npub fn main() Int {{ compute() }}\n")).unwrap();
        let vrep = taut_verify::check_program(&prog);
        assert!(
            !vrep.ok && vrep.diagnostics.iter().any(|d| d.code == "E0205"),
            "normal compiler must reject {label} with E0205: {:?}",
            vrep.diagnostics
        );
        let v2 = parse(&format!(
            r#"
import std.evolve
{body}
@evolve.schema("parity12.Box")
pub record Box {{ @evolve.field(1) v Int, @evolve.field(2) flag Int where self >= 0 }}
@evolve.migration(entity = "Box", from = "v1", to = "v2", down = down)
pub pure fn up(o Box@v1) Box@v2 {{ Box@v2 {{ v = o.v, flag = compute() }} }}
@evolve.allow_loss(n.flag)
pub pure fn down(n Box@v2) Box@v1 {{ Box@v1 {{ v = n.v }} }}
"#
        ))
        .unwrap();
        assert!(
            !taut_evolve::check_evolution(&v1, &v2).safe_to_release,
            "evolution verifier must also reject {label} matching E0205"
        );
    }
}
