//! Permanent 3-Backend E2E Regression Suite for `DEF-213` Bonus Follow-Up:
//! Moving `Match` Scrutinee Payload Extraction (Zero-CoW) across:
//!   - **Kova Native** (`-O0` and `-O3`, including Check 7 `@mem.no_cow` KIR gate + `emo_uniq_` check)
//!   - **LLVM AOT** (`-O0` and `-O3`, including `@taut_rc_take_slot` IR check + `TAUT_CHECK_LEAKS=1`)
//!   - **Cranelift JIT** (strict `live_objects == 0` and `cow_clones == 0`)
//!
//! Scenarios verified:
//!   1. Exact `DEF-213` / `wasmvm#10` pattern: `var inst = match mem.take(reg[0].inst, None) { Some(x) => x, None => ... }`
//!      mutated inside `@mem.no_cow` -> `mem.cow_count() == 0`, `live == 0`!
//!   2. Direct temporary `match make_opt() { Some(x) => x, None => ... }` + mutation -> `cow == 0`, `live == 0`.
//!   3. Dead owned local `var opt = Some(make_rec()); var inst = match opt { ... }` + mutation -> `cow == 0`, `live == 0`.
//!   4. Multi-payload enum `Pair(xs, ys)` extracting both fields (`cow == 0`, `live == 0`) AND
//!      extracting one field `Pair(xs, _)` (`cow == 0`, unextracted sibling dropped -> `live == 0`).
//!   5. Negative controls (soundness):
//!      - Shared scrutinee `RC >= 2` (`let opt2 = opt1; var x = match opt1 { ... }; x.push(99)`) ->
//!        `opt2` completely untouched, NO UAF, NO double-free, `live == 0`!
//!      - Live local scrutinee (`let opt = Some([1, 2]); var xs = match opt { ... }; xs.push(3); assert opt untouched`) -> `live == 0`!
//!      - Match guard failure fallthrough (`Some(xs) if len(xs) > 100 => xs, Some(ys) => ys`) ->
//!        second arm sees intact payload, `live == 0`!

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use std::time::{SystemTime, UNIX_EPOCH};

use taut_codegen::JitProgram;
use taut_kova::{
    KirEmitOptions, KovaBuildOptions, build_test_harness_with_kova, emit_kir_from_mir,
    is_kova_available, prepare_ssa_mir_and_meta_for_kova,
};
use taut_llvm::llvm_aot::{BuildOptions, compile_with_options};
use taut_pkg::{LoadMode, load_package};
use taut_verify::check_program;

static JIT_RT_LOCK: Mutex<()> = Mutex::new(());

fn temp_dir(tag: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!(
        "taut_def213_match_cow_{}_{}_{}",
        tag,
        std::process::id(),
        nonce
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn parse_kova_test_ok_metrics(stdout: &str) -> Vec<(usize, i64, i64, i64)> {
    let mut out = Vec::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("@@TAUT_TEST_OK ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() >= 4 {
                out.push((
                    parts[0].parse().unwrap_or(0),
                    parts[1].parse().unwrap_or(0),
                    parts[2].parse().unwrap_or(0),
                    parts[3].parse().unwrap_or(0),
                ));
            }
        }
    }
    out
}

fn verify_all_three_backends(
    tag: &str,
    src: &str,
    expected_main: i64,
    expect_zero_cow: bool,
    required_llvm_ir: &[&str],
    required_kova_kir: &[&str],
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

    // 1. LLVM AOT at both -O0 and -O3 with TAUT_CHECK_LEAKS=1.
    for opt in ["O0", "O3"] {
        let bin = dir.join(format!("{tag}_llvm_{opt}"));
        let ir_path = dir.join(format!("{tag}_llvm_{opt}.ll"));
        let mut opts = BuildOptions {
            opt_level: opt.into(),
            emit_ll_path: Some(ir_path.clone()),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        compile_with_options(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("[{tag}] LLVM AOT -{opt} compile failed: {e}"));

        if opt == "O0" && !required_llvm_ir.is_empty() {
            let ir = fs::read_to_string(&ir_path).expect("read emitted LLVM IR");
            for pat in required_llvm_ir {
                assert!(
                    ir.contains(pat),
                    "[{tag}] expected `{pat}` in emitted LLVM IR"
                );
            }
        }

        let run = Command::new(&bin)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .unwrap_or_else(|e| panic!("[{tag}] run LLVM AOT -{opt} failed: {e}"));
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

    // 3. Kova KIR validation (always) + Kova native execution at -O0 and -O3 (when libkova available).
    let (mir, meta) = prepare_ssa_mir_and_meta_for_kova(&prog, &rep, None)
        .unwrap_or_else(|e| panic!("[{tag}] prepare_ssa_mir_and_meta_for_kova failed: {e}"));
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: format!("def213_{tag}"),
            checked_overflow: true,
            meta: Some(meta.clone()),
            ..KirEmitOptions::default()
        },
    )
    .unwrap_or_else(|e| panic!("[{tag}] Kova KIR emit/validate failed: {e}"))
    .kir_text;
    for pat in required_kova_kir {
        assert!(
            kir.contains(pat),
            "[{tag}] expected `{pat}` in emitted Kova KIR"
        );
    }

    if is_kova_available() {
        let exe_ext = if cfg!(windows) { ".exe" } else { "" };
        for opt in ["O0", "O3"] {
            let out_path = dir.join(format!("{tag}_kova_{opt}{exe_ext}"));
            let opts = KovaBuildOptions {
                module_name: format!("def213_h_{tag}_{opt}"),
                opt_level: opt.to_string(),
                checked_overflow: true,
                meta: Some(meta.clone()),
                ..KovaBuildOptions::default()
            };
            build_test_harness_with_kova(&mir, &out_path, &["run_test_entry".to_string()], &opts)
                .unwrap_or_else(|e| panic!("[{tag}] Kova build -{opt} failed: {e}"));
            let run = Command::new(&out_path)
                .output()
                .unwrap_or_else(|e| panic!("[{tag}] run Kova -{opt} failed: {e}"));
            let stdout = String::from_utf8_lossy(&run.stdout);
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert!(
                run.status.success(),
                "[{tag}] Kova -{opt} failed (status={:?}):\nstdout={stdout}\nstderr={stderr}",
                run.status
            );
            let metrics = parse_kova_test_ok_metrics(&stdout);
            assert_eq!(
                metrics.len(),
                1,
                "[{tag}] Kova -{opt} expected 1 @@TAUT_TEST_OK line:\nstdout={stdout}"
            );
            let (_, _, _, live) = metrics[0];
            assert_eq!(
                live, 0,
                "[{tag}] Kova -{opt} Perceus leak detected: live={live}\nstdout={stdout}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def213_moving_match_mem_take_and_direct_and_dead_local_zero_cow() {
    let src = r#"
import std.mem

record WasmInst {
    stack List[Int]
    pc Int
}

record RegSlot {
    inst Option[WasmInst]
    id Int
}

enum PairBox {
    Pair(List[Int], List[Int])
    Empty
}

fn make_opt_inst(seed Int) Option[WasmInst] {
    Option.Some(WasmInst { stack = [seed, seed + 1], pc = 0 })
}

fn make_pair_box(seed Int) PairBox {
    PairBox.Pair([seed, seed + 1], [seed + 10, seed + 20])
}

@mem.no_cow
fn step_mem_take_match(inout reg List[RegSlot], n Int) Int {
    var i = 0
    while i < n {
        var inst = match mem.take(reg[0].inst, Option.None) {
            Option.Some(x) => x,
            Option.None => WasmInst { stack = [], pc = -1 },
        }
        inst.stack.push(i)
        inst.pc += 1
        reg[0].inst = Option.Some(inst)
        i += 1
    }
    let final_inst = match mem.take(reg[0].inst, Option.None) {
        Option.Some(x) => x,
        Option.None => WasmInst { stack = [], pc = 0 },
    }
    let out = len(final_inst.stack) * 100 + final_inst.pc
    reg[0].inst = Option.Some(final_inst)
    out
}

@mem.no_cow
fn step_direct_and_dead_local_and_multi_payload() Int {
    // 1. Direct temporary `match make_opt_inst(...)`
    var a = match make_opt_inst(10) {
        Option.Some(x) => x,
        Option.None => WasmInst { stack = [], pc = 0 },
    }
    a.stack.push(99)
    a.pc += 3

    // 2. Dead owned local `var opt = Some(...); var b = match opt { ... }`
    let opt = Option.Some(WasmInst { stack = List.filled(3, 1), pc = 5 })
    var b = match opt {
        Option.Some(x) => x,
        Option.None => WasmInst { stack = [], pc = 0 },
    }
    b.stack.push(4)
    b.pc += 1

    // 3. Multi-payload enum extracting BOTH fields
    var sum_both = match make_pair_box(7) {
        PairBox.Pair(xs, ys) => {
            var lx = xs
            var ly = ys
            lx.push(100)
            ly.push(200)
            len(lx) + len(ly)
        },
        PairBox.Empty => 0,
    }

    // 4. Multi-payload enum extracting ONE field + wildcard `_` (unextracted sibling MUST drop!)
    var sum_one = match make_pair_box(9) {
        PairBox.Pair(xs, _) => {
            var lx = xs
            lx.push(300)
            len(lx)
        },
        PairBox.Empty => 0,
    }

    len(a.stack) + a.pc + len(b.stack) + b.pc + sum_both + sum_one
}

pub fn main() Int {
    mem.reset_cow_count()
    var reg = [RegSlot { inst = Option.Some(WasmInst { stack = List.filled(2, 10), pc = 0 }), id = 1 }]
    let r1 = step_mem_take_match(reg, 25)
    let r2 = step_direct_and_dead_local_and_multi_payload()
    assert(mem.cow_count() == 0)
    // r1 = (2 + 25) * 100 + 25 = 2725
    // r2 = (3 + 3) + (4 + 6) + (3 + 3) + 3 = 25
    r1 + r2
}

pub fn run_test_entry() {
    assert(main() == 2750)
}
"#;

    verify_all_three_backends(
        "positive_zero_cow",
        src,
        2750,
        true,
        &["@taut_rc_take_slot"],
        &["emo_uniq_", "emo_sh_"],
    );
}

#[test]
fn def213_moving_match_negative_controls_shared_live_and_guard_soundness() {
    let src = r#"
import std.mem

record Payload {
    xs List[Int]
    tag Int
}

fn check_shared_scrutinee_rc2() Int {
    // Shared enum RC == 2: mutating extracted payload MUST CoW-clone and leave `opt2` untouched!
    let opt1 = Option.Some(Payload { xs = [1, 2, 3], tag = 7 })
    let opt2 = opt1
    var p = match opt1 {
        Option.Some(x) => x,
        Option.None => Payload { xs = [], tag = 0 },
    }
    p.xs.push(99)
    p.tag = 42
    let orig_sum = match opt2 {
        Option.Some(o) => len(o.xs) * 10 + o.tag + o.xs[2],
        Option.None => -1,
    }
    // orig_sum = 3 * 10 + 7 + 3 = 40; mutated = 4 * 10 + 42 + 99 = 181
    orig_sum * 1000 + len(p.xs) * 10 + p.tag
}

fn check_live_local_scrutinee() Int {
    // Local `opt` stays live after first match -> first match MUST NOT zero `opt`'s slot!
    let opt = Option.Some([10, 20])
    var xs = match opt {
        Option.Some(v) => v,
        Option.None => [],
    }
    xs.push(30)
    let kept = match opt {
        Option.Some(v) => len(v) * 100 + v[0] + v[1],
        Option.None => -1,
    }
    // kept = 2 * 100 + 30 = 230; len(xs) = 3
    kept * 10 + len(xs)
}

fn make_opt_list(seed Int) Option[List[Int]] {
    Option.Some([seed, seed + 1, seed + 2])
}

fn check_match_guard_fallthrough() Int {
    // Arm 1 guard fails -> arm 2 MUST still see intact payload `[5, 6, 7]`!
    var out = match make_opt_list(5) {
        Option.Some(xs) if len(xs) > 100 => xs,
        Option.Some(ys) => ys,
        Option.None => [],
    }
    out.push(8)
    // len=4, elements sum = 5+6+7+8 = 26
    len(out) * 100 + out[0] + out[1] + out[2] + out[3]
}

pub fn main() Int {
    let a = check_shared_scrutinee_rc2()
    assert(a == 40082)
    let b = check_live_local_scrutinee()
    assert(b == 2303)
    let c = check_match_guard_fallthrough()
    assert(c == 426)
    a + b + c
}

pub fn run_test_entry() {
    assert(main() == 42811)
}
"#;

    verify_all_three_backends(
        "negative_controls",
        src,
        42811,
        false,
        &[],
        &[],
    );
}
