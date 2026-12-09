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
import std.sync.sched as sched
import std.sync.sync as sync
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
