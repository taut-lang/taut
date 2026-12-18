//! Phase 4.1d (Pilot 1B) — End-to-End Cranelift JIT + LLVM AOT Parity,
//! Reused RC-Slot Mid-Flight Cancellation & `> 60` Suspend-State Execution Tests (`live_objects == 0`).

use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;
use taut_llvm::llvm_aot::{BuildOptions, compile_with_options, has_clang};

static PERCEUS_LOCK: Mutex<()> = Mutex::new(());

fn run_jit_and_aot_zero_leaks(name: &str, prog: &taut_syntax::Program, expected_ret: i64) {
    let rep = taut_verify::check_program(prog);
    assert!(
        rep.ok,
        "{name}: verification failed: {:?}",
        rep.diagnostics
    );

    // 1. Cranelift JIT parity + exact Perceus `live_objects == 0`
    {
        let _guard = PERCEUS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        taut_rt::perceus::reset_stats();
        let jit = taut_codegen::JitProgram::compile_with_hir(
            prog,
            Some(&rep.mir.infallible_casts),
            Some(&rep.mir.hir),
        )
        .unwrap_or_else(|e| panic!("{name}: JIT compile failed: {e}"));
        let got = jit
            .call_0("main")
            .unwrap_or_else(|e| panic!("{name}: JIT call main failed: {e}"));
        assert_eq!(
            got, expected_ret,
            "{name}: JIT main returned {got}, expected {expected_ret}"
        );
        let stats = taut_rt::perceus::snapshot_stats();
        assert_eq!(
            stats.live_objects, 0,
            "{name}: JIT leaked Perceus objects: {:?}",
            stats
        );
    }

    // 2. LLVM AOT -O2 parity + exact Perceus `live_objects == 0`
    if has_clang() {
        let bin = std::env::temp_dir().join(format!(
            "taut_p41d_e2e_{}_{}",
            name,
            std::process::id()
        ));
        let mut opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        compile_with_options(prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("{name}: LLVM AOT compile failed: {e}"));
        let run = Command::new(&bin)
            .env("TAUT_PRINT_STATS", "1")
            .output()
            .expect("run AOT binary");
        let _ = fs::remove_file(&bin);
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        let expected_line = format!("main() => {expected_ret}");
        assert!(
            run.status.success()
                && stdout.contains(&expected_line)
                && (stdout.contains("live_objects=0") || stderr.contains("live_objects=0")),
            "{name}: AOT failed: status={:?}\nstdout={stdout}\nstderr={stderr}",
            run.status
        );
    }
}

#[test]
fn phase41d_stackless_async_example_jit_and_aot_parity_zero_leaks() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let example = repo_root.join("examples/m5_async_and_contracts/stackless_async.taut");
    let prog = taut_pkg::load_program_with_imports(&example).expect("load stackless_async.taut");
    run_jit_and_aot_zero_leaks("stackless_async", &prog, 65);
}

#[test]
fn phase41d_async_reused_rc_slots_and_midflight_cancellation_jit_and_aot_zero_leaks() {
    let src = r#"import std.text
import std.net.async_net

pub record RcBox {
    tag Text
    nums List[Int]
}

async fn ready_text_immediate(s Text) Text {
    s ++ "_imm"
}

async fn produce_text(prefix Text, n Int) Text {
    let k = yield_val(n).await
    prefix ++ ":" ++ text.from_int(k)
}

async fn produce_list(seed Text) List[Text] {
    let n = yield_val(len(seed)).await
    [seed ++ "_a", seed ++ "_b_" ++ text.from_int(n)]
}

async fn produce_box(label Text, v Int) RcBox {
    let k = yield_val(v + 1).await
    RcBox { tag = label ++ "_box", nums = [k, k + 1, k + 2] }
}

async fn yield_n(n Int) Int {
    var i = 0
    while i < n {
        discard yield_val(0).await
        i += 1
    }
    n
}

async fn three_phase_shared_rc_slot(p1 Text, base Int) Int {
    let p1_imm = ready_text_immediate(p1).await
    let p2 = produce_list(p1_imm).await
    let mid = yield_val(base + 10).await
    let p2_score = len(p2) * 100 + len(p2[0]) + len(p2[1])
    let p3 = produce_box(p2[0], mid).await
    let tail = yield_val(base + 20).await
    let p3_score = len(p3.tag) + len(p3.nums) + p3.nums[2]
    p2_score + p3_score + tail
}

async fn loop_rc_overwrite_and_stack_only(seed Text, iters Int) Int {
    var cur Text = seed ++ "_init"
    var acc = 0
    var i = 0
    while i < iters {
        let scratch = "tmp_" ++ text.from_int(i)
        acc += len(scratch)
        cur = produce_text(cur, i).await
        if i == 2 {
            return acc + len(cur)
        }
        i += 1
    }
    acc + len(cur)
}

fn cancel_both_orders(exec async_net.AsyncExecutor, k Int, tag Text) Int {
    let res_a = exec.select2(
        async_task(yield_n(k)),
        async_task(three_phase_shared_rc_slot(tag ++ "_a", 5)),
    )
    let ok_a = match res_a {
        Ok(v) => v == k
        Err(v) => v > 0
    }
    let res_b = exec.select2(
        async_task(three_phase_shared_rc_slot(tag ++ "_b", 5)),
        async_task(yield_n(k)),
    )
    let ok_b = match res_b {
        Ok(v) => v > 0
        Err(v) => v == k
    }
    if ok_a && ok_b { 1 } else { 0 }
}

pub fn main() Int {
    let exec = match async_net.AsyncExecutor.new() {
        Ok(e) => e
        Err(_) => { return 99 }
    }
    if block_on(three_phase_shared_rc_slot("hello", 5)) != 285 { return 10 }
    let unpolled = async_task(three_phase_shared_rc_slot("never_polled", 5))
    discard unpolled
    var k = 0
    while k < 5 {
        if cancel_both_orders(exec, k, "c_" ++ text.from_int(k)) != 1 { return 20 + k }
        k += 1
    }
    if block_on(loop_rc_overwrite_and_stack_only("s", 10)) != 27 { return 30 }
    var r = 0
    while r < 40 {
        if cancel_both_orders(exec, r % 5, "s_" ++ text.from_int(r)) != 1 { return 40 }
        r += 1
    }
    0
}
"#;
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let tmp_path = repo_root
        .join("target")
        .join(format!("p41d_jit_aot_rc_cancel_{}.taut", std::process::id()));
    fs::write(&tmp_path, src).expect("write test");
    let prog = taut_pkg::load_program_with_imports(&tmp_path).expect("load test");
    let _ = fs::remove_file(&tmp_path);
    run_jit_and_aot_zero_leaks("reused_rc_cancel", &prog, 0);
}

#[test]
fn phase41d_async_over_60_suspend_states_with_rc_reuse_jit_and_aot_zero_leaks() {
    let mut src = String::from(
        "pub async fn deep_70_states(seed Text, base Int) Int {\n    var acc = base\n    var msg Text = seed\n",
    );
    for i in 0..65 {
        src.push_str(&format!(
            "    let step_{i} = yield_val(acc + 1).await\n    acc = step_{i}\n"
        ));
        if i % 15 == 0 {
            src.push_str("    msg = msg ++ \"x\"\n");
        }
    }
    src.push_str("    acc + len(msg)\n}\n\npub fn main() Int {\n    block_on(deep_70_states(\"go\", 10))\n}\n");
    // acc = 10 + 65 = 75; msg = "go" + 5 "x"s (i=0,15,30,45,60) -> len=7 -> 75 + 7 = 82!
    let prog = taut_syntax::parse(&src).expect("parse deep 70 states");
    run_jit_and_aot_zero_leaks("deep_70_states", &prog, 82);
}
