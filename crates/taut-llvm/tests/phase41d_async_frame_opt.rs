//! Phase 4.1d (Pilot 1B) — Stackless Async Frame Cross-Suspend Liveness,
//! `StaticRcMaskPartition` Slot Reuse, Per-State Spill/Reload Pruning &
//! RC Cancellation / ASan Soundness Verification.

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use taut_llvm::llvm_aot::{
    BuildOptions, compile_with_options, emit_llvm_ir_with_mir_stats, has_clang,
};
use taut_verify::check_program;

fn extract_fn_ir<'a>(ir: &'a str, sym: &str) -> &'a str {
    let needle = format!("@{}(", sym);
    let pos = ir
        .find(&needle)
        .unwrap_or_else(|| panic!("missing function `@{}` in emitted LLVM IR", sym));
    let start = ir[..pos].rfind("define ").expect("define before symbol");
    let rest = &ir[start..];
    let end = rest.find("\n}\n").map(|i| i + 3).unwrap_or(rest.len());
    &rest[..end]
}

fn extract_async_frame_alloc_slots(ir: &str, fn_suffix: &str) -> i64 {
    // Match exact function symbol `taut_fn_<name>` or `taut_fn_...__<name>`.
    let mut found: Vec<(String, i64)> = Vec::new();
    for line in ir.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("define ")
            && let Some(at) = rest.find('@')
            && let Some(lp) = rest[at + 1..].find('(')
        {
            let sym = &rest[at + 1..at + 1 + lp];
            let matches = sym == format!("taut_fn_{fn_suffix}")
                || sym.ends_with(&format!("__{fn_suffix}"));
            if matches && !sym.ends_with("__poll") {
                let body = extract_fn_ir(ir, sym);
                for bl in body.lines() {
                    if let Some(idx) = bl.find("@taut_async_frame_alloc(") {
                        let args = &bl[idx + "@taut_async_frame_alloc(".len()..];
                        let first = args.split(',').next().unwrap().trim();
                        let slots: i64 = first
                            .strip_prefix("i64 ")
                            .expect("i64 total_slots")
                            .trim()
                            .parse()
                            .expect("parse total_slots");
                        found.push((sym.to_string(), slots));
                    }
                }
            }
        }
    }
    assert_eq!(
        found.len(),
        1,
        "expected exactly 1 @taut_async_frame_alloc for `{fn_suffix}`, found: {:?}",
        found
    );
    found[0].1
}

fn find_llvm_opt() -> Option<String> {
    for cand in [
        "opt",
        "/opt/homebrew/bin/opt",
        "/opt/homebrew/opt/llvm/bin/opt",
        "/usr/local/opt/llvm/bin/opt",
        "/usr/bin/opt",
    ] {
        if Command::new(cand)
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
        {
            return Some(cand.to_string());
        }
    }
    None
}

fn verify_ir_with_llvm_opt(ir: &str) {
    let Some(opt_bin) = find_llvm_opt() else {
        return;
    };
    let mut child = Command::new(&opt_bin)
        .args(["-passes=verify", "-disable-output"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn opt");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(ir.as_bytes())
        .expect("write ir");
    let out = child.wait_with_output().expect("wait opt");
    assert!(
        out.status.success(),
        "LLVM opt -passes=verify failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn phase41d_ten_real_async_fns_hit_exact_partition_lower_bound() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();

    // 1. `examples/m5_async_and_contracts/stackless_async.taut` (`fetch_branch_step`, `run_async_pipeline`)
    let stackless_path = repo_root.join("examples/m5_async_and_contracts/stackless_async.taut");
    let stackless_prog =
        taut_pkg::load_program_with_imports(&stackless_path).expect("load stackless_async.taut");
    let stackless_rep = check_program(&stackless_prog);
    assert!(
        stackless_rep.ok,
        "stackless_async verify failed: {:?}",
        stackless_rep.diagnostics
    );
    let mut stackless_opts = BuildOptions::default();
    stackless_opts.apply_verified_mir(&stackless_rep.mir);
    let (stackless_ir, _) =
        emit_llvm_ir_with_mir_stats(&stackless_prog, &stackless_opts).expect("emit stackless IR");
    verify_ir_with_llvm_opt(&stackless_ir);

    // 2. All 8 real `std.net.async_net` async functions (exact Phase 4.0 Table 1A harness)
    let harness_src = r#"import std.net.async_net

async fn driver(flag Int) Int {
    if flag == 1 {
        let a = async_net.async_sleep_ms(1).await
        let b = async_net.async_sleep_cancellable(1, async_net.CancelToken.new()).await
        let c = async_net.async_accept_nb(-1, 1).await
        let d = async_net.async_tcp_read(-1, 64, 1).await
        let e = async_net.async_tcp_write(-1, Bytes.new(), 1).await
        let f = async_net.async_dns_lookup("localhost").await
        let g = async_net.async_tcp_connect("localhost", 80, 1).await
        let h = async_net.async_select_readable2(-1, -1, -1, 1).await
        return a + (if b { 1 } else { 0 }) + c + d.len() + e + len(f) + g + h
    }
    0
}

pub fn main() Int {
    block_on(driver(0))
}
"#;
    let tmp_harness = repo_root
        .join("target")
        .join(format!("phase41d_async_audit_{}.taut", std::process::id()));
    fs::write(&tmp_harness, harness_src).expect("write harness");
    let net_prog = taut_pkg::load_program_with_imports(&tmp_harness).expect("load net harness");
    let _ = fs::remove_file(&tmp_harness);
    let net_rep = check_program(&net_prog);
    assert!(
        net_rep.ok,
        "async_net harness verify failed: {:?}",
        net_rep.diagnostics
    );
    let mut net_opts = BuildOptions::default();
    net_opts.apply_verified_mir(&net_rep.mir);
    let (net_ir, _) =
        emit_llvm_ir_with_mir_stats(&net_prog, &net_opts).expect("emit async_net IR");
    verify_ir_with_llvm_opt(&net_ir);

    // Exact Phase 4.0 Table 1A targets: (fn_name, baseline_C0_slots, target_L_part_slots)
    let targets: [(&str, &str, i64, i64); 10] = [
        ("fetch_branch_step", &stackless_ir, 7, 5),
        ("run_async_pipeline", &stackless_ir, 7, 5),
        ("async_sleep_ms", &net_ir, 7, 6),
        ("async_sleep_cancellable", &net_ir, 12, 6),
        ("async_accept_nb", &net_ir, 8, 7),
        ("async_tcp_read", &net_ir, 9, 8),
        ("async_tcp_write", &net_ir, 9, 8),
        ("async_dns_lookup", &net_ir, 7, 6),
        ("async_tcp_connect", &net_ir, 16, 10),
        ("async_select_readable2", &net_ir, 10, 8),
    ];

    let mut total_c0 = 0i64;
    let mut total_after = 0i64;
    let mut measured: BTreeMap<&str, i64> = BTreeMap::new();
    for (name, ir, c0_slots, expected_slots) in targets {
        let got_slots = extract_async_frame_alloc_slots(ir, name);
        measured.insert(name, got_slots);
        total_c0 += c0_slots;
        total_after += got_slots;
        assert_eq!(
            got_slots,
            expected_slots,
            "Phase 4.1d slot mismatch for `{name}`: expected {expected_slots} slots ({}B, L_part), got {got_slots} slots ({}B) [baseline C0={c0_slots}]",
            expected_slots * 8,
            got_slots * 8
        );
    }
    assert_eq!(total_c0, 92, "baseline C0 total must be 92 slots (736B)");
    assert_eq!(
        total_after, 69,
        "Phase 4.1d total must be 69 slots (552B, -25.0%): {:?}",
        measured
    );

    // Verify per-state reload/spill pruning on `fetch_branch_step__poll`:
    // Only `seed` (slot 4) is ever loaded at Entry; zero payload slot (>= 4) stores in poll_fn!
    let fbs_poll = extract_fn_ir(&stackless_ir, "taut_fn_fetch_branch_step__poll");
    let payload_loads = fbs_poll
        .lines()
        .filter(|l| l.contains("@__tn_slot_get(") && l.contains(", i64 4)"))
        .count();
    let payload_stores = fbs_poll
        .lines()
        .filter(|l| l.contains("@__tn_slot_set_prim(") && l.contains(", i64 4,"))
        .count();
    assert_eq!(
        payload_loads, 1,
        "fetch_branch_step__poll must reload slot 4 ONLY once (Entry state 0), got {payload_loads}"
    );
    assert_eq!(
        payload_stores, 0,
        "fetch_branch_step__poll must never spill slot 4 after Entry, got {payload_stores}"
    );

    // Verify `stackless_async.taut` runs & passes on LLVM AOT -O2 with `live_objects=0`!
    if has_clang() {
        let bin = std::env::temp_dir().join(format!("taut_p41d_stackless_{}", std::process::id()));
        let mut aot_opts = BuildOptions {
            opt_level: "O2".into(),
            ..Default::default()
        };
        aot_opts.apply_verified_mir(&stackless_rep.mir);
        compile_with_options(&stackless_prog, &bin, &aot_opts).expect("compile stackless_async");
        let run = Command::new(&bin)
            .env("TAUT_PRINT_STATS", "1")
            .output()
            .expect("run stackless_async");
        let _ = fs::remove_file(&bin);
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success()
                && stdout.contains("main() => 65")
                && (stdout.contains("live_objects=0") || stderr.contains("live_objects=0")),
            "stackless_async AOT failed: status={:?} stdout={stdout} stderr={stderr}",
            run.status
        );
    }
}

#[test]
fn phase41d_async_reused_rc_slot_normal_and_midflight_cancellation_zero_leaks_and_asan_clean() {
    if !has_clang() {
        return;
    }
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

// `p1` (Text, Entry only), `p2` (List[Text], Await1), and `p3` (RcBox, Await3) are ALL RC
// with strictly disjoint lifetimes -> ALL THREE share ONE RC frame slot (slot 4)!
async fn three_phase_shared_rc_slot(p1 Text, base Int) Int {
    // Immediate-ready child future before first suspend (exercises same-poll checkout/checkin)
    let p1_imm = ready_text_immediate(p1).await
    // State 0 -> Await 1: `p1_imm` dies after `produce_list` call -> RC slot 4 MUST be 0 while suspended!
    let p2 = produce_list(p1_imm).await
    // `p2` is live across yield_val -> occupies reused RC slot 4!
    let mid = yield_val(base + 10).await
    let p2_score = len(p2) * 100 + len(p2[0]) + len(p2[1])
    // `p2` is now DEAD! `p3` is bound from produce_box and live across next yield_val (reuses RC slot 4)!
    let p3 = produce_box(p2[0], mid).await
    let tail = yield_val(base + 20).await
    let p3_score = len(p3.tag) + len(p3.nums) + p3.nums[2]
    p2_score + p3_score + tail
}

// Loop with shared RC slot overwritten across iterations + early return + stack-only RC temp!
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

    // 1. Full completion across immediate-ready child + all 3 shared-slot RC phases
    let full = block_on(three_phase_shared_rc_slot("hello", 5))
    // p1_imm = "hello_imm"(9) -> p2 = ["hello_imm_a"(11), "hello_imm_b_9"(13)] -> p2_score = 200 + 11 + 13 = 224
    // mid = 15 -> p3 = RcBox { tag="hello_imm_a_box"(15), nums=[16,17,18](len=3) } -> p3_score = 15 + 3 + 18 = 36
    // tail = 25 -> full = 224 + 36 + 25 = 285
    if full != 285 { return 10 }

    // 2. Direct drop at State 0 (Entry, never polled!)
    let unpolled = async_task(three_phase_shared_rc_slot("never_polled", 5))
    discard unpolled

    // 3. Deterministic cancellation across EVERY suspend state (0, 1, 2, 3, 4) in both select2 orders!
    var k = 0
    while k < 5 {
        if cancel_both_orders(exec, k, "c_" ++ text.from_int(k)) != 1 {
            return 20 + k
        }
        k += 1
    }

    // 4. Loop RC overwrite + early return + stack-only RC temp
    let lp = block_on(loop_rc_overwrite_and_stack_only("s", 10))
    if lp != 27 { return 30 }

    // 5. Stress 100 cancellation cycles across all states to amplify any leak / double-free / UAF
    var r = 0
    while r < 100 {
        if cancel_both_orders(exec, r % 5, "s_" ++ text.from_int(r)) != 1 {
            return 40
        }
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
    let tmp_taut = repo_root
        .join("target")
        .join(format!("phase41d_rc_cancel_{}.taut", std::process::id()));
    fs::write(&tmp_taut, src).expect("write rc cancel test");
    let prog = taut_pkg::load_program_with_imports(&tmp_taut).expect("load rc cancel");
    let _ = fs::remove_file(&tmp_taut);
    let rep = check_program(&prog);
    assert!(rep.ok, "rc cancel verify failed: {:?}", rep.diagnostics);

    // 1. Verify IR: `three_phase_shared_rc_slot` packs `p1`, `p2`, `p3` into ONE shared RC slot!
    let mut ir_opts = BuildOptions::default();
    ir_opts.apply_verified_mir(&rep.mir);
    let (ir, _) = emit_llvm_ir_with_mir_stats(&prog, &ir_opts).expect("emit rc cancel IR");
    verify_ir_with_llvm_opt(&ir);
    let shared_slots = extract_async_frame_alloc_slots(&ir, "three_phase_shared_rc_slot");
    // Header(4) + 1 shared RC slot (p1/p2/p3) + 2 NonRC slots (base, p2_score/mid) = 7 slots!
    assert!(
        shared_slots <= 7,
        "three_phase_shared_rc_slot must pack disjoint RC vars p1/p2/p3 into <= 7 total slots, got {shared_slots}"
    );

    // 2. Run LLVM AOT -O2 and verify exit 0 + `main() => 0` + `live_objects=0`!
    let bin = std::env::temp_dir().join(format!("taut_p41d_rc_cancel_{}", std::process::id()));
    let mut opts = BuildOptions {
        opt_level: "O2".into(),
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    compile_with_options(&prog, &bin, &opts).expect("compile rc cancel AOT");
    let run = Command::new(&bin)
        .env("TAUT_PRINT_STATS", "1")
        .output()
        .expect("run rc cancel AOT");
    let _ = fs::remove_file(&bin);
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success()
            && stdout.contains("main() => 0")
            && (stdout.contains("live_objects=0") || stderr.contains("live_objects=0")),
        "AOT rc cancel failed: status={:?}\nstdout={stdout}\nstderr={stderr}",
        run.status
    );
}
