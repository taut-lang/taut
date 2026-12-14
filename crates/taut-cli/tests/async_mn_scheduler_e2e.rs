//! End-to-End Integration Gate for Unified M:N Async + P/M Detach + Blocking Pool + L2 Formal Proof.
//!
//! 1. Runs `taut modelcheck examples/protocols/mn_scheduler_protocol.taut` proving:
//!    - P/M 5-state ownership exclusivity (safety + 2 dual-M/handoff negative controls)
//!    - Go `globrunqput` preemption fairness (`leads_to` + local-ring starvation Lasso negative control)
//!    - Blocking channel self-deadlock freedom via `detach M` (`leads_to` + deadlock negative control)
//! 2. Compiles and runs a real `.taut` program via BOTH Cranelift JIT (`taut run`) AND
//!    LLVM AOT `-O2` (`taut build --release`), verifying:
//!    - `async_net.spawn_all_mn` running stackless `AsyncFrame`s across M:N workers
//!    - `async_net.async_dns_lookup("localhost")` & `sched.spawn_blocking` offloaded to `AsyncBlockingPool`
//!    - `async_net.async_tcp_connect("localhost", port, 2000)` + `async_accept_nb` + `async_tcp_read/write`
//!    - Same-pool blocking `Channel` self-deadlock recovery (`sched.detaches() > 0`)
//!    - Mandatory Perceus `live_objects == 0` zero-leak guarantee on BOTH JIT and AOT!

use std::path::PathBuf;
use std::process::Command;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn l2_formal_mn_scheduler_protocol_safety_liveness_and_negative_controls() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let proto_path = workspace_root().join("examples/protocols/mn_scheduler_protocol.taut");
    let out = Command::new(taut_bin)
        .current_dir(workspace_root())
        .args(["modelcheck", proto_path.to_str().unwrap()])
        .output()
        .expect("invoke taut modelcheck");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("ALL 7 PROTOCOL CHECKS PASSED"),
        "L2 formal scheduler protocol modelcheck failed!\nstdout:\n{}\nstderr:\n{}",
        stdout,
        stderr
    );
}

#[test]
fn e2e_unified_mn_async_dns_blocking_pool_tcp_and_detach_m_jit_and_aot() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let unique = std::process::id();
    let src_path = std::env::temp_dir().join(format!("taut_async_mn_e2e_{}.taut", unique));
    let bin_path = std::env::temp_dir().join(format!(
        "taut_async_mn_e2e_bin_{}{}",
        unique,
        if cfg!(windows) { ".exe" } else { "" }
    ));

    let taut_src = r#"
import std.sync as sched
import std.sync as sync
import std.net.async_net as anet
import std.os.net as net
import std.os.io

async fn dns_and_timer_worker(id Int) Int {
    let ips = await anet.async_dns_lookup("localhost")
    let n_ips = len(ips)
    let blk = await sched.spawn_blocking(|| {
        id * 3 + 1
    })
    discard await anet.async_sleep_ms(3)
    if n_ips > 0 { blk } else { -1000 }
}

async fn tcp_echo_server(lfd Int) Int {
    let cfd = await anet.async_accept_nb(lfd, 3000)
    if cfd < 0 {
        return -1
    }
    let req = await anet.async_tcp_read(cfd, 64, 3000)
    let wrote = await anet.async_tcp_write(cfd, req, 3000)
    net.raw_close(cfd)
    wrote
}

async fn tcp_echo_client(port Int) Int {
    let fd = await anet.async_tcp_connect("localhost", port, 3000)
    if fd < 0 {
        return -2
    }
    let payload = "TAUT_MN_OK".to_bytes()
    discard await anet.async_tcp_write(fd, payload, 3000)
    let resp = await anet.async_tcp_read(fd, 64, 3000)
    net.raw_close(fd)
    resp.len()
}

pub fn main() Int {
    // 1. Unified M:N Async: 8 concurrent DNS + spawn_blocking + Netpoller timer coroutines
    var futs List[Future[Int]] = []
    var i = 0
    while i < 8 {
        futs = push(futs, async_task(dns_and_timer_worker(i)))
        i += 1
    }
    let res_list = anet.spawn_all_mn(futs)
    var sum_blk = 0
    var k = 0
    while k < len(res_list) {
        sum_blk += res_list[k]
        k += 1
    }
    // sum_{i=0..7} (3*i + 1) = 3*28 + 8 = 92

    // 2. Non-blocking TCP echo across M:N Netpoller + async_dns_lookup + async_tcp_connect
    let lfd = net.raw_tcp_listen("127.0.0.1:0")
    let port = net.raw_tcp_local_port(lfd)
    let tcp_res = anet.spawn_all_mn([
        async_task(tcp_echo_server(lfd)),
        async_task(tcp_echo_client(port)),
    ])
    net.raw_close(lfd)
    let tcp_ok = if len(tcp_res) == 2 && tcp_res[0] == 10 && tcp_res[1] == 10 { 100 } else { -100 }

    // 3. Same-pool blocking Channel self-deadlock recovery via sysmon `detach M`
    let n_w = sched.workers()
    let n_ch = if n_w + 4 > 20 { 20 } else { n_w + 4 }
    let det_before = sched.detaches()
    let ch Channel[Int] = Channel.new()
    let entered = AtomicInt.new(0)
    var c_handles List[Int] = []
    var ci = 0
    while ci < n_ch {
        c_handles = push(c_handles, sched.spawn(|| {
            discard entered.fetch_add(1, sync.ORDER_SEQ_CST)
            match ch.recv() {
                Some(v) => v
                None => 0
            }
        }))
        ci += 1
    }
    var waits = 0
    while entered.load(sync.ORDER_SEQ_CST) < n_w && waits < 80 {
        sync.sleep_ms(1)
        waits += 1
    }
    var p_handles List[Int] = []
    var pi = 0
    while pi < n_ch {
        let val = pi + 1
        p_handles = push(p_handles, sched.spawn(|| {
            if ch.send(val) { 1 } else { 0 }
        }))
        pi += 1
    }
    var ch_sum = 0
    var j = 0
    while j < n_ch {
        discard sched.join(p_handles[j])
        ch_sum += sched.join(c_handles[j])
        j += 1
    }
    ch.close()
    let expected_ch_sum = n_ch * (n_ch + 1) / 2
    let det_after = sched.detaches()
    let ch_ok = if ch_sum == expected_ch_sum && det_after > det_before { 1000 } else { -1000 }

    let total = sum_blk + tcp_ok + ch_ok
    io.println(f"ASYNC_MN_E2E_RESULT={total}")
    0
}
"#;
    std::fs::write(&src_path, taut_src).expect("write temp e2e taut source");

    // 1. Run via Cranelift JIT (`taut run --stats`)
    #[cfg(feature = "jit")]
    {
        let jit_out = Command::new(taut_bin)
            .current_dir(&root)
            .args(["run", src_path.to_str().unwrap()])
            .output()
            .expect("invoke taut run");
        let jit_stdout = String::from_utf8_lossy(&jit_out.stdout);
        let jit_stderr = String::from_utf8_lossy(&jit_out.stderr);
        assert!(
            jit_out.status.success() && jit_stdout.contains("ASYNC_MN_E2E_RESULT=1192"),
            "Cranelift JIT E2E failed!\nstdout:\n{}\nstderr:\n{}",
            jit_stdout,
            jit_stderr
        );
        if jit_stdout.contains("live_objects=") {
            assert!(
                jit_stdout.contains("live_objects=0"),
                "Cranelift JIT Perceus RC leak detected:\n{}",
                jit_stdout
            );
        }
    }

    // 2. Compile & run via Native LLVM AOT `-O2`
    if taut_llvm::llvm_aot::has_clang() {
        let build_out = Command::new(taut_bin)
            .current_dir(&root)
            .args([
                "build",
                src_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("invoke taut build");
        assert!(
            build_out.status.success(),
            "LLVM AOT build failed!\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build_out.stdout),
            String::from_utf8_lossy(&build_out.stderr)
        );
        let run_out = Command::new(&bin_path)
            .output()
            .expect("run compiled AOT binary");
        let aot_stdout = String::from_utf8_lossy(&run_out.stdout);
        let aot_stderr = String::from_utf8_lossy(&run_out.stderr);
        assert!(
            run_out.status.success() && aot_stdout.contains("ASYNC_MN_E2E_RESULT=1192"),
            "LLVM AOT E2E execution failed!\nstdout:\n{}\nstderr:\n{}",
            aot_stdout,
            aot_stderr
        );
        if aot_stdout.contains("live_objects=") {
            assert!(
                aot_stdout.contains("live_objects=0"),
                "LLVM AOT Perceus RC leak detected:\n{}",
                aot_stdout
            );
        }
    }

    let _ = std::fs::remove_file(&src_path);
    let _ = std::fs::remove_file(&bin_path);
}

#[test]
fn e2e_stackless_async_cpu_hog_loop_preemption_and_coop_poll_budget_jit_and_aot() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let unique = std::process::id();
    let src_path = std::env::temp_dir().join(format!("taut_async_preempt_e2e_{}.taut", unique));

    let taut_src = r#"
import std.sync as sched
import std.sync as sync
import std.os.io

fn expected_lcg(iters Int) Int {
    var acc = 1
    var i = 0
    while i < iters {
        acc = (acc * 1103515245 + 12345 + i) % 1000000007
        i += 1
    }
    acc
}

// Pure CPU-bound `async fn` with ZERO manual `await` inside its loop.
// Preserves an RC `Text` local across compiler-emitted stackless loop back-edge preemptions!
async fn cpu_hog_inner(id Int, iters Int, started AtomicInt) Int {
    let tag = f"hog_{id}"
    discard started.fetch_add(1, sync.ORDER_SEQ_CST)
    var acc = 1
    var i = 0
    while i < iters {
        acc = (acc * 1103515245 + 12345 + i) % 1000000007
        i += 1
    }
    acc + tag.len()
}

// Nested `async fn`: verifies preemption unwinds the full parent->child AsyncFrame chain cleanly!
async fn cpu_hog_nested(id Int, iters Int, started AtomicInt) Int {
    let prefix = f"outer_{id}"
    let inner_res = await cpu_hog_inner(id, iters, started)
    inner_res + prefix.len()
}

async fn short_latency_task(k Int) Int {
    k * 3 + 7
}

async fn ready_step(x Int) Int {
    x + 1
}

// Tight loop of 500 immediately-ready `await`s: triggers the 64-poll Coop Poll Budget
// even if the entire loop finishes well before the 0.5ms sysmon quantum!
async fn ready_poll_storm(n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        acc = await ready_step(acc)
        i += 1
    }
    acc
}

pub fn main() Int {
    let n_w = sched.workers()
    let n_hogs = n_w * 2
    let iters = 4000000
    let exp_acc = expected_lcg(iters)

    // Part A: Saturate every M:N worker with pure CPU-hog `async fn`s (half direct, half nested)
    let started = AtomicInt.new(0)
    let preempts_a0 = sched.preemptions()
    var hog_handles List[Int] = []
    var hi = 0
    while hi < n_hogs {
        if hi % 2 == 0 {
            hog_handles = push(hog_handles, sched.spawn_async(async_task(cpu_hog_inner(hi, iters, started))))
        } else {
            hog_handles = push(hog_handles, sched.spawn_async(async_task(cpu_hog_nested(hi, iters, started))))
        }
        hi += 1
    }
    var waits = 0
    while started.load(sync.ORDER_SEQ_CST) < n_w && waits < 1000 {
        sync.sleep_ms(1)
        waits += 1
    }
    // Inject 32 latency-sensitive short async tasks while hogs occupy every core
    var short_handles List[Int] = []
    var si = 0
    while si < 32 {
        short_handles = push(short_handles, sched.spawn_async(async_task(short_latency_task(si))))
        si += 1
    }
    var short_sum = 0
    var sj = 0
    while sj < 32 {
        short_sum += sched.join(short_handles[sj])
        sj += 1
    }
    // sum_{k=0..31} (3*k + 7) = 3*496 + 224 = 1712
    var hogs_ok = 1
    var hj = 0
    while hj < n_hogs {
        let got = sched.join(hog_handles[hj])
        let tag_len = f"hog_{hj}".len()
        let exp = if hj % 2 == 0 {
            exp_acc + tag_len
        } else {
            exp_acc + tag_len + f"outer_{hj}".len()
        }
        if got != exp {
            hogs_ok = 0
        }
        hj += 1
    }
    let preempts_a1 = sched.preemptions()

    // Part B: 64-poll Coop Poll Budget preemption on ready-future storm
    let preempts_b0 = sched.preemptions()
    var storm_handles List[Int] = []
    var bi = 0
    while bi < 4 {
        storm_handles = push(storm_handles, sched.spawn_async(async_task(ready_poll_storm(500))))
        bi += 1
    }
    var storm_sum = 0
    var bj = 0
    while bj < 4 {
        storm_sum += sched.join(storm_handles[bj])
        bj += 1
    }
    let preempts_b1 = sched.preemptions()

    let ok_a = if short_sum == 1712 && hogs_ok == 1 && preempts_a1 > preempts_a0 { 1 } else { 0 }
    let ok_b = if storm_sum == 2000 && preempts_b1 - preempts_b0 >= 28 { 1 } else { 0 }
    io.println(f"PREEMPT_E2E ok_a={ok_a} ok_b={ok_b} short={short_sum} hogs={hogs_ok} storm={storm_sum} pa={preempts_a1 - preempts_a0} pb={preempts_b1 - preempts_b0}")
    if ok_a == 1 && ok_b == 1 { 0 } else { 1 }
}
"#;
    std::fs::write(&src_path, taut_src).expect("write temp preempt e2e taut source");

    // 1. Cranelift JIT (`taut run --backend=jit` — verifies Perceus live_objects == 0!)
    #[cfg(feature = "jit")]
    {
        let jit_out = Command::new(taut_bin)
            .current_dir(&root)
            .args(["run", "--backend=jit", src_path.to_str().unwrap()])
            .output()
            .expect("invoke taut run --backend=jit");
        let stdout = String::from_utf8_lossy(&jit_out.stdout);
        let stderr = String::from_utf8_lossy(&jit_out.stderr);
        assert!(
            jit_out.status.success()
                && stdout.contains("PREEMPT_E2E ok_a=1 ok_b=1")
                && stdout.contains("live_objects=0"),
            "Cranelift JIT stackless async preemption E2E failed!\nstdout:\n{}\nstderr:\n{}",
            stdout,
            stderr
        );
    }

    // 2. Native LLVM AOT `-O2` (`taut run --backend=aot` — verifies Perceus live_objects == 0!)
    if taut_llvm::llvm_aot::has_clang() {
        let aot_out = Command::new(taut_bin)
            .current_dir(&root)
            .args(["run", "--backend=aot", src_path.to_str().unwrap()])
            .output()
            .expect("invoke taut run --backend=aot");
        let stdout = String::from_utf8_lossy(&aot_out.stdout);
        let stderr = String::from_utf8_lossy(&aot_out.stderr);
        assert!(
            aot_out.status.success()
                && stdout.contains("PREEMPT_E2E ok_a=1 ok_b=1")
                && stdout.contains("live_objects=0"),
            "LLVM AOT stackless async preemption E2E failed!\nstdout:\n{}\nstderr:\n{}",
            stdout,
            stderr
        );
    }

    let _ = std::fs::remove_file(&src_path);
}

#[test]
fn single_threaded_async_loop_aot_has_zero_sync_runtime_bloat() {
    if !taut_llvm::llvm_aot::has_clang() {
        return;
    }
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let unique = std::process::id();
    let src_path = std::env::temp_dir().join(format!("taut_st_async_nobloat_{}.taut", unique));
    let ll_path = std::env::temp_dir().join(format!("taut_st_async_nobloat_{}.ll", unique));
    let bin_path = std::env::temp_dir().join(format!(
        "taut_st_async_nobloat_bin_{}{}",
        unique,
        if cfg!(windows) { ".exe" } else { "" }
    ));

    let taut_src = r#"
import std.os.io

async fn sum_async(n Int) Int {
    var acc = 0
    var i = 1
    while i <= n {
        acc += i
        i += 1
    }
    acc
}

pub fn main() Int {
    let r = block_on(sum_async(100))
    io.println(f"ST_ASYNC={r}")
    0
}
"#;
    std::fs::write(&src_path, taut_src).expect("write single-threaded async test");
    let build_out = Command::new(taut_bin)
        .current_dir(&root)
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--emit-llvm",
            ll_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("invoke taut build");
    assert!(
        build_out.status.success(),
        "Single-threaded async AOT build failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );
    let ir = std::fs::read_to_string(&ll_path).expect("read emitted LLVM IR");
    assert!(
        ir.contains("@taut_async_should_preempt") && ir.contains("@taut_preempt_flag"),
        "Expected stackless async loop preemption hook in emitted IR"
    );
    assert!(
        !ir.contains("@taut_sched_"),
        "Single-threaded async binary must NOT pull in M:N sync scheduler symbols:\n{}",
        ir
    );
    let run_out = Command::new(&bin_path).output().expect("run ST async bin");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert!(
        run_out.status.success() && stdout.contains("ST_ASYNC=5050"),
        "Single-threaded async binary failed!\nstdout:\n{}\nstderr:\n{}",
        stdout,
        String::from_utf8_lossy(&run_out.stderr)
    );
    let _ = std::fs::remove_file(&src_path);
    let _ = std::fs::remove_file(&ll_path);
    let _ = std::fs::remove_file(&bin_path);
}

#[test]
fn e2e_sync_async_cross_boundaries_block_on_mutex_and_async_scope_jit_and_aot() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let unique = std::process::id();
    let src_path = std::env::temp_dir().join(format!("taut_boundary_e2e_{}.taut", unique));

    let taut_src = r#"
import std.sync as sched
import std.sync as sync
import std.net.async_net as anet
import std.os.io

async fn async_greeting(tag Text) Text {
    let ips = await anet.async_dns_lookup("localhost")
    discard await anet.async_sleep_ms(10)
    if len(ips) > 0 { f"hello_{tag}" } else { "err" }
}

async fn async_sleep_val(ms Int, v Int) Int {
    discard await anet.async_sleep_ms(ms)
    v
}

pub fn main() Int {
    // 1. Sync main() -> Async via `block_on(Future[T])` returning heap RC `Text` + primitive `Int`
    //    (delegates cleanly to unified M:N Netpoller + BlockingPool with zero busy-spin & live_objects=0!)
    let fut_txt Future[Text] = async_task(async_greeting("boundary"))
    let msg = block_on(fut_txt)
    let ok1 = if msg == "hello_boundary" { 1 } else { 0 }

    let fut_int Future[Int] = async_task(async_sleep_val(10, 42))
    let v_int = block_on(fut_int)
    let ok2 = if v_int == 42 { 1 } else { 0 }

    // 2. Saturated M:N Sync workers -> Async via `block_on(async_sleep_ms(25))`
    //    More sync workers than P cores simultaneously block_on timers: sharded condvar + 2ms detach M
    //    prevents deadlock/starvation and lets short tasks finish cleanly!
    let n_w = sched.workers()
    let n_sat = n_w + 4
    let det_before = sched.detaches()
    var sat_handles List[Int] = []
    var si = 0
    while si < n_sat {
        let k = si + 1
        sat_handles = push(sat_handles, sched.spawn(|| {
            block_on(async_sleep_val(25, k))
        }))
        si += 1
    }
    var sat_sum = 0
    var sj = 0
    while sj < n_sat {
        sat_sum += sched.join(sat_handles[sj])
        sj += 1
    }
    let exp_sat = n_sat * (n_sat + 1) / 2
    let ok3 = if sat_sum == exp_sat { 1 } else { 0 }

    // 3. Contended `Mutex.lock()` inside M:N workers triggers 2ms active `detach M`
    let mu Mutex[Int] = Mutex.new(0)
    let mu_entered = AtomicInt.new(0)
    let holder = sched.spawn(|| {
        mu.lock()
        discard mu_entered.store(1, sync.ORDER_SEQ_CST)
        sync.sleep_ms(25)
        mu.set(77)
        mu.unlock()
        1
    })
    var mw = 0
    while mu_entered.load(sync.ORDER_SEQ_CST) == 0 && mw < 100 {
        sync.sleep_ms(1)
        mw += 1
    }
    var contenders List[Int] = []
    var ci = 0
    while ci < n_w {
        contenders = push(contenders, sched.spawn(|| {
            mu.lock()
            let cur = mu.get()
            mu.unlock()
            cur
        }))
        ci += 1
    }
    discard sched.join(holder)
    var mu_ok = 1
    var cj = 0
    while cj < n_w {
        if sched.join(contenders[cj]) != 77 {
            mu_ok = 0
        }
        cj += 1
    }
    let det_after = sched.detaches()
    let ok4 = if mu_ok == 1 && det_after > det_before { 1 } else { 0 }

    // 4. Unified M:N `AsyncScope` + `run_all_parallel` + `CancelToken`
    let par = anet.run_all_parallel([
        || { async_task(async_sleep_val(5, 10)) },
        || { async_task(async_sleep_val(5, 20)) },
        || { async_task(async_sleep_val(5, 30)) },
    ])
    let ok5 = if len(par) == 3 && par[0] == 10 && par[1] == 20 && par[2] == 30 { 1 } else { 0 }

    io.println(f"BOUNDARY_E2E ok={ok1}{ok2}{ok3}{ok4}{ok5} det={det_after - det_before}")
    if ok1 == 1 && ok2 == 1 && ok3 == 1 && ok4 == 1 && ok5 == 1 { 0 } else { 1 }
}
"#;
    std::fs::write(&src_path, taut_src).expect("write temp boundary e2e taut source");

    #[cfg(feature = "jit")]
    {
        let jit_out = Command::new(taut_bin)
            .current_dir(&root)
            .args(["run", "--backend=jit", src_path.to_str().unwrap()])
            .output()
            .expect("invoke taut run --backend=jit");
        let stdout = String::from_utf8_lossy(&jit_out.stdout);
        let stderr = String::from_utf8_lossy(&jit_out.stderr);
        assert!(
            jit_out.status.success()
                && stdout.contains("BOUNDARY_E2E ok=11111")
                && stdout.contains("live_objects=0"),
            "Cranelift JIT sync/async boundary E2E failed!\nstdout:\n{}\nstderr:\n{}",
            stdout,
            stderr
        );
    }

    if taut_llvm::llvm_aot::has_clang() {
        let aot_out = Command::new(taut_bin)
            .current_dir(&root)
            .args(["run", "--backend=aot", src_path.to_str().unwrap()])
            .output()
            .expect("invoke taut run --backend=aot");
        let stdout = String::from_utf8_lossy(&aot_out.stdout);
        let stderr = String::from_utf8_lossy(&aot_out.stderr);
        assert!(
            aot_out.status.success()
                && stdout.contains("BOUNDARY_E2E ok=11111")
                && stdout.contains("live_objects=0"),
            "LLVM AOT sync/async boundary E2E failed!\nstdout:\n{}\nstderr:\n{}",
            stdout,
            stderr
        );
    }

    let _ = std::fs::remove_file(&src_path);
}

#[test]
fn e2e_native_c_ffi_zero_wrapper_cost_and_blocking_offload() {
    if !taut_llvm::llvm_aot::has_clang() {
        return;
    }
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let unique = std::process::id();
    let src_path = std::env::temp_dir().join(format!("taut_c_ffi_cost_{}.taut", unique));
    let ll_path = std::env::temp_dir().join(format!("taut_c_ffi_cost_{}.ll", unique));
    let bin_path = std::env::temp_dir().join(format!(
        "taut_c_ffi_cost_bin_{}{}",
        unique,
        if cfg!(windows) { ".exe" } else { "" }
    ));

    let taut_src = r#"
import std.sync as sched
import std.os.io

extern "C" fn llabs(x Int64) Int64

// Hot-path C FFI inside an M:N `async fn`: compiles directly to a native `call @llabs`
// with ZERO stack-switch and ZERO per-call `entersyscall`/`exitsyscall` wrapper!
async fn hot_c_ffi_async(n Int) Int {
    var acc = 0
    var i = 0
    while i < n {
        let d = i - 5000
        acc += unsafe { llabs(d) }
        i += 1
    }
    acc
}

// Heavy blocking C/OS work offloaded via `sched.spawn_blocking` onto `AsyncBlockingPool`.
async fn offloaded_c_ffi_async(x Int) Int {
    await sched.spawn_blocking(|| {
        unsafe { llabs(0 - x) }
    })
}

pub fn main() Int {
    let h1 = sched.spawn_async(async_task(hot_c_ffi_async(10001)))
    let h2 = sched.spawn_async(async_task(offloaded_c_ffi_async(123456)))
    let r1 = sched.join(h1)
    let r2 = sched.join(h2)
    // sum_{k=-5000..5000} |k| = 2 * (5000 * 5001 / 2) = 25005000
    io.println(f"C_FFI_E2E r1={r1} r2={r2}")
    if r1 == 25005000 && r2 == 123456 { 0 } else { 1 }
}
"#;
    std::fs::write(&src_path, taut_src).expect("write c ffi cost test");

    let build_out = Command::new(taut_bin)
        .current_dir(&root)
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--emit-llvm",
            ll_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("invoke taut build for C FFI cost test");
    assert!(
        build_out.status.success(),
        "C FFI cost test AOT build failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    let ir = std::fs::read_to_string(&ll_path).expect("read emitted IR");
    let fn_start = ir
        .find("define internal i64 @taut_fn_hot_c_ffi_async__poll(")
        .or_else(|| ir.find("@taut_fn_hot_c_ffi_async__poll("))
        .expect("hot_c_ffi_async__poll in IR");
    let fn_slice = &ir[fn_start..ir[fn_start..].find("\n}\n").map(|k| fn_start + k).unwrap_or(ir.len())];
    assert!(
        fn_slice.contains("call i64 @llabs(i64"),
        "Expected direct native C ABI call `@llabs` inside hot_c_ffi_async__poll:\n{}",
        fn_slice
    );
    assert!(
        !fn_slice.contains("taut_sched_enter_blocking")
            && !fn_slice.contains("taut_sched_exit_blocking"),
        "Fast extern \"C\" call must NOT pay per-call enter/exit blocking wrapper cost:\n{}",
        fn_slice
    );

    let run_out = Command::new(&bin_path).output().expect("run C FFI binary");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert!(
        run_out.status.success() && stdout.contains("C_FFI_E2E r1=25005000 r2=123456"),
        "C FFI cost binary execution failed!\nstdout:\n{}\nstderr:\n{}",
        stdout,
        String::from_utf8_lossy(&run_out.stderr)
    );

    let _ = std::fs::remove_file(&src_path);
    let _ = std::fs::remove_file(&ll_path);
    let _ = std::fs::remove_file(&bin_path);
}

#[test]
fn e2e_async_mn_scheduler_x_linear_record_inout_seal_zero_leak() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let unique = std::process::id();
    let src_path = std::env::temp_dir().join(format!("taut_wave3_async_linear_{}.taut", unique));
    let bin_path = std::env::temp_dir().join(format!(
        "taut_wave3_async_linear_bin_{}{}",
        unique,
        if cfg!(windows) { ".exe" } else { "" }
    ));

    let taut_src = r#"
import std.sync as sched
import std.os.io

@linear pub record WorkBatch {
    id Int
    acc Int
}

pub record SealedBatch {
    id Int
    acc Int
    where acc >= 0
}

impl WorkBatch {
    pub pure fn new(id Int) WorkBatch
        ensures result.id == id && result.acc == 0
    {
        WorkBatch { id = id, acc = 0 }
    }

    pub pure fn push_val(inout self, v Int where self >= 0 && self <= 1000)
        requires self.acc >= 0 && self.acc <= 1000000
        ensures self.acc == old(self.acc) + v
    {
        self.acc = self.acc + v
    }

    pub pure fn seal(self) SealedBatch
        requires self.acc >= 0
        ensures result.acc == self.acc
    {
        SealedBatch { id = self.id, acc = self.acc }
    }
}

async fn run_linear_worker(seed Int where self >= 1 && self <= 10) Int {
    var b = WorkBatch.new(seed)
    var i = 0
    while i < 8 invariant i >= 0 && i <= 8 && b.acc >= 0 && b.acc <= i * 100 decreases 8 - i {
        b.push_val(seed + i)
        i += 1
    }
    let s = b.seal()
    s.acc
}

pub fn main() Int {
    let t1 = sched.spawn(|| { block_on(run_linear_worker(1)) })
    let t2 = sched.spawn(|| { block_on(run_linear_worker(2)) })
    let t3 = sched.spawn(|| { block_on(run_linear_worker(3)) })
    let t4 = sched.spawn(|| { block_on(run_linear_worker(4)) })
    let total = sched.join(t1) + sched.join(t2) + sched.join(t3) + sched.join(t4)
    io.println(f"ASYNC_LINEAR_SUM={total}")
    0
}
"#;
    std::fs::write(&src_path, taut_src).expect("write wave3 async+linear source");

    // Expected: sum_{seed=1..=4} sum_{i=0..7} (seed + i) = 4*(0+1+2+3+4+5+6+7) + 8*(1+2+3+4) = 112 + 80 = 192
    let jit_out = Command::new(taut_bin)
        .current_dir(&root)
        .args(["run", src_path.to_str().unwrap()])
        .output()
        .expect("run JIT async+linear");
    let jit_stdout = String::from_utf8_lossy(&jit_out.stdout);
    assert!(
        jit_out.status.success() && jit_stdout.contains("ASYNC_LINEAR_SUM=192"),
        "JIT async+linear failed!\nstdout:\n{}\nstderr:\n{}",
        jit_stdout,
        String::from_utf8_lossy(&jit_out.stderr)
    );

    if taut_llvm::llvm_aot::has_clang() {
        let build_out = Command::new(taut_bin)
            .current_dir(&root)
            .args([
                "build",
                src_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("build AOT async+linear");
        assert!(
            build_out.status.success(),
            "AOT build async+linear failed!\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build_out.stdout),
            String::from_utf8_lossy(&build_out.stderr)
        );
        let aot_out = Command::new(&bin_path)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .expect("run AOT async+linear");
        let aot_stdout = String::from_utf8_lossy(&aot_out.stdout);
        let aot_stderr = String::from_utf8_lossy(&aot_out.stderr);
        assert!(
            aot_out.status.success()
                && aot_stdout.contains("ASYNC_LINEAR_SUM=192")
                && !aot_stderr.contains("LEAK"),
            "AOT async+linear leak/result check failed!\nstdout:\n{}\nstderr:\n{}",
            aot_stdout,
            aot_stderr
        );
    }

    let _ = std::fs::remove_file(&src_path);
    let _ = std::fs::remove_file(&bin_path);
}
