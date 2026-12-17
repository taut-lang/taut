//! Permanent E2E Regression Suite for `DEF-211` — General CoW Elimination Passes:
//!   - **Gap A**: Moving `LetTuple` destructuring (`let (a, b) = make_pair()`, `_` discards,
//!     mixed scalar+managed, nested tuples, `Result` `?`-unwrap Ok/Err, `if`/`match` tuples,
//!     loop destructuring, plus borrowed/aliased & runtime-shared `RC >= 2` negative controls).
//!   - **Gap B**: Consuming CoW builtins & nested RMW assignments with multi-BB control-flow
//!     arguments (`if`/`match`/`Block`/`?`) on locals, record fields, `Bytes`, and 2D lists,
//!     plus loop-local backward slot-liveness move-outs and aliased negative controls.
//!   - **Gap C**: 2-level & 3-level nested record field mutation & `mem.take`
//!     (`inst.heap.headers = v`, `mem.take(inst.heap.headers, [])`, `deep.inst.heap.headers = v`,
//!     `inout` param nested writes, RHS self-reads, plus every aliasing level negative control).
//!
//! Covers LLVM AOT (`-O0` and `-O2`) and Cranelift JIT with strict `cow_clones == 0`,
//! `@mem.no_cow`, `live_objects == 0`, and emitted LLVM IR `@taut_rc_take_slot` checks.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use taut_codegen::JitProgram;
use taut_llvm::llvm_aot::{BuildOptions, compile_with_options};
use taut_pkg::{LoadMode, load_package};
use taut_verify::check_program;

static JIT_RT_LOCK: Mutex<()> = Mutex::new(());

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_def211_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn verify_llvm_and_jit(
    tag: &str,
    src: &str,
    expected_main: i64,
    expect_zero_cow: bool,
    required_ir_snippets: &[&str],
) {
    let dir = temp_dir(tag);
    let src_path = dir.join("main.taut");
    fs::write(&src_path, src).expect("write test source");

    let prog = load_package(&src_path, LoadMode::Production).expect("load package");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "[{tag}] verification failed: {:?}",
        rep.diagnostics
    );

    // 1. LLVM AOT at both -O0 and -O2 with TAUT_CHECK_LEAKS=1.
    for opt in ["O0", "O2"] {
        let bin = dir.join(format!("{tag}_{opt}"));
        let ir_path = dir.join(format!("{tag}_{opt}.ll"));
        let mut opts = BuildOptions {
            opt_level: opt.into(),
            emit_ll_path: Some(ir_path.clone()),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        compile_with_options(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("[{tag}] LLVM AOT -{opt} compile failed: {e}"));

        if opt == "O0" && !required_ir_snippets.is_empty() {
            let ir = fs::read_to_string(&ir_path).expect("read emitted LLVM IR");
            for pat in required_ir_snippets {
                assert!(
                    ir.contains(pat),
                    "[{tag}] expected `{pat}` in emitted LLVM IR"
                );
            }
        }

        let run = Command::new(&bin)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .unwrap_or_else(|e| panic!("[{tag}] execute LLVM AOT -{opt} binary failed: {e}"));
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        let want_ret = format!("main() => {expected_main}");
        assert!(
            run.status.success()
                && stdout.contains(&want_ret)
                && stdout.contains("live_objects=0"),
            "[{tag}] LLVM AOT -{opt} failed (want `{want_ret}` + `live_objects=0`):\nstdout={stdout}\nstderr={stderr}"
        );
        if expect_zero_cow {
            assert!(
                stdout.contains("cow_clones=0"),
                "[{tag}] LLVM AOT -{opt} expected cow_clones=0:\nstdout={stdout}\nstderr={stderr}"
            );
        }
    }

    // 2. Cranelift JIT with strict Perceus live_objects == 0 & cow_clones == 0 check.
    {
        let _guard = JIT_RT_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let jit = JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .unwrap_or_else(|e| panic!("[{tag}] JIT compile failed: {e}"));
        taut_rt::perceus::reset_stats();
        let ret = jit
            .call_0("main")
            .unwrap_or_else(|e| panic!("[{tag}] JIT run main() failed: {e}"));
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(ret, expected_main, "[{tag}] JIT return mismatch");
        assert_eq!(
            stats.live_objects, 0,
            "[{tag}] JIT Perceus leak detected: live_objects={}",
            stats.live_objects
        );
        if expect_zero_cow {
            assert_eq!(
                stats.cow_clones, 0,
                "[{tag}] JIT unexpected CoW clones: cow_clones={}",
                stats.cow_clones
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def211_gap_a_let_tuple_unique_zero_cow_and_aliased_safety() {
    let unique_src = r#"
import std.mem

record PairRec {
    xs List[Int]
    tag Int
}

fn make_pair(n Int) (List[Int], List[Int]) {
    var a List[Int] = []
    var b List[Int] = []
    var i = 0
    while i < n {
        a.push(i)
        b.push(i * 2)
        i += 1
    }
    (a, b)
}

fn make_mixed(n Int) (PairRec, List[Int], Int) {
    var xs List[Int] = []
    var ys List[Int] = []
    xs.push(n)
    ys.push(n + 1)
    (PairRec { xs = xs, tag = n }, ys, n * 3)
}

fn make_nested(n Int) ((List[Int], List[Int]), Int) {
    var a List[Int] = []
    var b List[Int] = []
    a.push(n)
    b.push(n + 10)
    ((a, b), n + 100)
}

fn make_pair_res(ok Bool, n Int) Result[(List[Int], List[Int]), Text] {
    if !ok {
        return Err("fail_" ++ n.to_text())
    }
    Ok(make_pair(n))
}

@mem.no_cow
fn run_try_pair(ok Bool, n Int) Result[Int, Text] {
    var (a, b) = make_pair_res(ok, n)?
    a.push(99)
    b.push(100)
    Ok(a.len() + b.len())
}

@mem.no_cow
fn gap_a_unique_suite() Int {
    let c0 = mem.cow_count()
    var total = 0

    // 1. Direct LetTuple destructuring + loop mutation
    var (a, b) = make_pair(4)
    var i = 0
    while i < 20 {
        a.push(i)
        b.push(i)
        i += 1
    }
    total += a.len() + b.len()

    // 2. Partial `_` discards (both positions) -> immediate child reclaim, 0 CoW
    var (k1, _) = make_pair(3)
    k1.push(10)
    var (_, k2) = make_pair(3)
    k2.push(20)
    total += k1.len() + k2.len()

    // 3. Mixed record + list + scalar tuple
    var (pr, ys, sc) = make_mixed(5)
    pr.xs.push(6)
    ys.push(7)
    total += pr.xs.len() + ys.len() + sc

    // 4. Nested tuple destructuring `var (nx, ny) = make_nested(4).0` (fixpoint moving TupleLoad)
    var (nx, ny) = make_nested(4).0
    nx.push(1)
    ny.push(2)
    let nz = make_nested(4).1
    total += nx.len() + ny.len() + nz

    // 5. `if` tuple expression
    var (ca, cb) = if total > 0 { make_pair(2) } else { make_pair(3) }
    ca.push(5)
    cb.push(6)
    total += ca.len() + cb.len()

    // 6. `Result` `?`-unwrapped tuple (both Ok and Err early-return paths)
    let r_ok = match run_try_pair(true, 3) { Ok(v) => v Err(_) => -1 }
    let r_err = match run_try_pair(false, 3) { Ok(v) => v Err(_) => 7 }
    total += r_ok + r_err

    // 7. Loop destructuring
    var j = 0
    while j < 15 {
        var (la, lb) = make_pair(2)
        la.push(j)
        lb.push(j)
        total += la.len() + lb.len()
        j += 1
    }

    assert mem.cow_count() - c0 == 0
    total
}

pub fn main() Int {
    gap_a_unique_suite()
}
"#;
    // Expected total:
    // 1: 24 + 24 = 48
    // 2: 4 + 4 = 8
    // 3: 2 + 2 + 15 = 19
    // 4: 2 + 2 + 104 = 108
    // 5: 3 + 3 = 6
    // 6: (4 + 4) + 7 = 15
    // 7: 15 * (3 + 3) = 90
    // Sum = 48 + 8 + 19 + 108 + 6 + 15 + 90 = 294
    verify_llvm_and_jit(
        "gap_a_unique",
        unique_src,
        294,
        true,
        &["@taut_rc_take_slot"],
    );

    // Negative controls: borrowed local tuple AND runtime-shared (RC >= 2) tuple returned from fn.
    let aliased_src = r#"
fn make_pair(n Int) (List[Int], List[Int]) {
    var a List[Int] = []
    var b List[Int] = []
    a.push(n)
    b.push(n + 1)
    (a, b)
}

fn identity_tuple(t (List[Int], List[Int])) (List[Int], List[Int]) {
    t
}

pub fn main() Int {
    // 1. Borrowed local tuple `let (a, b) = existing`
    let existing = make_pair(10)
    var (a, b) = existing
    a.push(99)
    b.push(88)
    assert existing.0.len() == 1 && existing.0[0] == 10
    assert existing.1.len() == 1 && existing.1[0] == 11
    assert a.len() == 2 && a[1] == 99
    assert b.len() == 2 && b[1] == 88

    // 2. Runtime-shared tuple (RC >= 2) returned from a function call!
    var (sa, sb) = identity_tuple(existing)
    sa.push(77)
    sb.push(66)
    assert existing.0.len() == 1 && existing.0[0] == 10
    assert existing.1.len() == 1 && existing.1[0] == 11
    assert sa.len() == 2 && sa[1] == 77
    assert sb.len() == 2 && sb[1] == 66

    // 3. Mixed if-expression: unique arm vs borrowed local arm
    var (ma, _) = if false { make_pair(1) } else { existing }
    ma.push(55)
    assert existing.0.len() == 1 && existing.0[0] == 10
    assert ma.len() == 2 && ma[1] == 55

    existing.0[0] + a[1] + sa[1] + ma[1]
}
"#;
    // 10 + 99 + 77 + 55 = 241
    verify_llvm_and_jit("gap_a_aliased", aliased_src, 241, false, &[]);
}

#[test]
fn def211_gap_b_cfg_arg_push_and_nested_rmw_zero_cow_and_aliased() {
    let unique_src = r#"
import std.mem

record GcHeap {
    headers List[Int]
    bs Bytes
    count Int
}

record Inst {
    heap GcHeap
    tag Int
}

enum Step {
    Zero
    Val(Int)
    Pair(Int, Int)
}

fn fallible_val(ok Bool, x Int) Result[Int, Text] {
    if !ok {
        return Err("bad_" ++ x.to_text())
    }
    Ok(x * 3)
}

@mem.no_cow
fn push_try_helper(ok Bool, n Int) Result[Int, Text] {
    var xs List[Int] = []
    var i = 0
    while i < n {
        xs.push(fallible_val(ok || i < 2, i)?)
        i += 1
    }
    Ok(xs.len())
}

fn make_row() List[Int] {
    var r List[Int] = []
    r.push(0)
    r
}

@mem.no_cow
fn gap_b_unique_suite(n Int) Int {
    let c0 = mem.cow_count()
    var xs List[Int] = []
    var bs = Bytes.filled(8, 0u8)
    var inner List[Int] = []
    inner.push(0)
    var m List[List[Int]] = []
    m.push(make_row())
    var inst = Inst {
        heap = GcHeap { headers = [], bs = Bytes.filled(8, 0u8), count = 0 },
        tag = 5,
    }
    inst.heap.headers.push(0)

    var i = 0
    while i < n {
        // 1. Local push with if / match / block / nested self-read
        xs.push(if i % 2 == 0 { i } else { xs.len() })
        let st = if i % 3 == 0 { Step.Zero } else if i % 3 == 1 { Step.Val(i) } else { Step.Pair(i, 2) }
        xs.push(match st { Zero => 0 Val(v) => v Pair(a, b) => a + b })
        xs.push({ let k = i + 1; k * 2 })

        // 2. 2-level field push & Bytes push with if/match
        inst.heap.headers.push(if i % 2 == 0 { i } else { inst.tag })
        bs.push(if i % 2 == 0 { 1u8 } else { 2u8 })

        // 3. Nested 2D list & 2-level field/Bytes index assigns with multi-BB if/match RHS
        m[0][0] = if i % 2 == 0 { i } else { i + 1 }
        inst.heap.headers[0] = if i % 2 == 0 { i } else { i + 2 }
        inst.heap.bs[0] = if i % 2 == 0 { 1u8 } else { 2u8 }
        i += 1
    }

    // 4. Fallible `?` push on both Ok and Err early-return paths
    let r_ok = match push_try_helper(true, 10) { Ok(v) => v Err(_) => -1 }
    let r_err = match push_try_helper(false, 10) { Ok(v) => v Err(_) => 3 }

    assert mem.cow_count() - c0 == 0
    xs.len() + inst.heap.headers.len() + bs.len() + m[0][0] + inst.heap.headers[0] + inst.heap.bs.get(0).as!(Int) + r_ok + r_err + inner.len()
}

pub fn main() Int {
    gap_b_unique_suite(30)
}
"#;
    // n = 30 (last i = 29, odd):
    // xs.len() = 90
    // inst.heap.headers.len() = 31
    // bs.len() = 8 + 30 = 38
    // m[0][0] = 30
    // inst.heap.headers[0] = 31
    // inst.heap.bs[0] = 2
    // r_ok = 10, r_err = 3, inner.len() = 1
    // sum = 90 + 31 + 38 + 30 + 31 + 2 + 10 + 3 + 1 = 236
    verify_llvm_and_jit("gap_b_unique", unique_src, 236, true, &[]);

    let aliased_src = r#"
record GcHeap {
    headers List[Int]
    bs Bytes
}

record Inst {
    heap GcHeap
}

pub fn main() Int {
    var m List[List[Int]] = []
    m.push([10])
    let m_alias = m
    m[0][0] = if true { 99 } else { 1 }
    assert m_alias[0][0] == 10 && m[0][0] == 99

    var inst = Inst { heap = GcHeap { headers = [20], bs = Bytes.filled(4, 3u8) } }
    let inst_alias = inst
    inst.heap.headers[0] = if false { 1 } else { 77 }
    inst.heap.bs[0] = if true { 9u8 } else { 1u8 }
    assert inst_alias.heap.headers[0] == 20
    assert inst_alias.heap.bs.get(0).as!(Int) == 3
    assert inst.heap.headers[0] == 77
    assert inst.heap.bs.get(0).as!(Int) == 9

    m_alias[0][0] + m[0][0] + inst_alias.heap.headers[0] + inst.heap.headers[0] + inst_alias.heap.bs.get(0).as!(Int) + inst.heap.bs.get(0).as!(Int)
}
"#;
    // 10 + 99 + 20 + 77 + 3 + 9 = 218
    verify_llvm_and_jit("gap_b_aliased", aliased_src, 218, false, &[]);
}

#[test]
fn def211_gap_c_nested_record_field_assign_and_take_zero_cow_and_aliased() {
    let unique_src = r#"
import std.mem

record GcHeap {
    headers List[Int]
    count Int
}

record Inst {
    heap GcHeap
    id Int
}

record Deep {
    inst Inst
}

@mem.no_cow
fn bump_nested_inout(inout inst Inst, v Int) {
    var h = mem.take(inst.heap.headers, [])
    h.push(v)
    inst.heap.headers = h
    inst.heap.count += 1
}

@mem.no_cow
fn gap_c_unique_suite(n Int) Int {
    let c0 = mem.cow_count()
    var inst = Inst { heap = GcHeap { headers = [], count = 0 }, id = 1 }
    var i = 0
    while i < n {
        // 2-level mem.take + assign + compound assign + RHS self-read
        var h = mem.take(inst.heap.headers, [])
        h.push(i)
        inst.heap.headers = h
        inst.heap.count += 1
        inst.heap.count = inst.heap.count + inst.heap.headers.len() - inst.heap.headers.len()
        i += 1
    }

    // `inout` param nested write
    bump_nested_inout(inst, 100)

    // 3-level nested record write & mem.take
    var deep = Deep { inst = Inst { heap = GcHeap { headers = [], count = 0 }, id = 2 } }
    var j = 0
    while j < n {
        var dh = mem.take(deep.inst.heap.headers, [])
        dh.push(j * 2)
        deep.inst.heap.headers = dh
        deep.inst.heap.count += 1
        j += 1
    }

    assert mem.cow_count() - c0 == 0
    inst.heap.headers.len() + inst.heap.count + deep.inst.heap.headers.len() + deep.inst.heap.count
}

pub fn main() Int {
    gap_c_unique_suite(40)
}
"#;
    // inst: headers.len=41, count=41; deep: headers.len=40, count=40 => 162
    verify_llvm_and_jit(
        "gap_c_unique",
        unique_src,
        162,
        true,
        &["@taut_rc_take_slot"],
    );

    let aliased_src = r#"
import std.mem

record GcHeap {
    headers List[Int]
    count Int
}

record Inst {
    heap GcHeap
}

record Deep {
    inst Inst
}

pub fn main() Int {
    // 1. Alias at level 0 (`inst2 = inst`)
    var inst = Inst { heap = GcHeap { headers = [1, 2], count = 10 } }
    let inst2 = inst
    inst.heap.headers = [99]
    inst.heap.count += 5
    assert inst2.heap.headers.len() == 2 && inst2.heap.headers[0] == 1 && inst2.heap.count == 10
    assert inst.heap.headers.len() == 1 && inst.heap.headers[0] == 99 && inst.heap.count == 15

    // 2. Alias at level 1 (`saved_heap = inst.heap`)
    let saved_heap = inst.heap
    inst.heap.headers = [88, 89]
    inst.heap.count = 20
    assert saved_heap.headers.len() == 1 && saved_heap.headers[0] == 99 && saved_heap.count == 15
    assert inst.heap.headers.len() == 2 && inst.heap.headers[0] == 88 && inst.heap.count == 20

    // 3. `mem.take` on aliased parent (`inst3 = inst`)
    let inst3 = inst
    let taken = mem.take(inst.heap.headers, [])
    assert inst3.heap.headers.len() == 2 && inst3.heap.headers[0] == 88
    assert taken.len() == 2 && taken[0] == 88
    assert inst.heap.headers.len() == 0

    // 4. 3-level aliases at all 3 levels (`deep2`, `saved_inst`, `saved_dheap`)
    var deep = Deep { inst = Inst { heap = GcHeap { headers = [5], count = 1 } } }
    let deep2 = deep
    deep.inst.heap.headers = [50]
    assert deep2.inst.heap.headers[0] == 5 && deep.inst.heap.headers[0] == 50

    let saved_inst = deep.inst
    deep.inst.heap.headers = [60]
    assert saved_inst.heap.headers[0] == 50 && deep.inst.heap.headers[0] == 60

    let saved_dheap = deep.inst.heap
    deep.inst.heap.headers = [70]
    assert saved_dheap.headers[0] == 60 && deep.inst.heap.headers[0] == 70

    inst2.heap.headers[0] + saved_heap.headers[0] + inst3.heap.headers[0] + deep2.inst.heap.headers[0] + saved_inst.heap.headers[0] + saved_dheap.headers[0] + deep.inst.heap.headers[0]
}
"#;
    // 1 + 99 + 88 + 5 + 50 + 60 + 70 = 373
    verify_llvm_and_jit("gap_c_aliased", aliased_src, 373, false, &[]);
}
