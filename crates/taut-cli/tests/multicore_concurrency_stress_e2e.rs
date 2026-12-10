//! Multi-Core C11 Concurrency, Atomic CAS, Channel, Mutex & M:N Async Stress E2E Suite (`D-30`).
//!
//! Goes beyond abstract state-machine model checking (`@verify.model_check`) to stress-test
//! Taut's real compiled multi-threaded runtime (C11 atomics, M:N work-stealing scheduler,
//! `Channel`, `Mutex`, `LinearTaskScope`, `async` + `spawn_blocking`, and Perceus atomic RC
//! reclamation) across BOTH Cranelift JIT and LLVM AOT `-O2` (repeated 5x consecutive native
//! executions to catch flaky race conditions or atomic RC leaks!).

use std::fs;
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
fn multicore_cas_channel_mutex_mn_async_conservation_and_zero_leak_stress() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let pid = std::process::id();
    let src_path = std::env::temp_dir().join(format!("taut_multicore_stress_{}.taut", pid));
    let bin_path = std::env::temp_dir().join(format!(
        "taut_multicore_stress_bin_{}{}",
        pid,
        if cfg!(windows) { ".exe" } else { "" }
    ));

    let src = r#"
import std.sync as sync
import std.net.async_net as anet

async fn mn_async_worker(id Int) Int {
    let v = await sync.spawn_blocking(|| {
        id * 5 + 3
    })
    v
}

pub fn run_multicore_stress() Int {
    // 1. 8-worker lock-free AtomicInt CAS retry loop: 8 * 250 = 2000 exact increments
    let cas_counter = AtomicInt.new(0)
    var cas_scope = sync.LinearTaskScope.new()
    var w = 0
    while w < 8 {
        cas_scope.spawn(|| {
            var it = 0
            var retries = 0
            while it < 250 {
                let cur = cas_counter.load(sync.ORDER_ACQUIRE)
                if cas_counter.cas(cur, cur + 1, sync.ORDER_SEQ_CST) {
                    it += 1
                } else {
                    retries += 1
                }
            }
            retries
        })
        w += 1
    }
    let cas_retries = cas_scope.join_all()
    assert len(cas_retries) == 8
    let cas_total = cas_counter.load(sync.ORDER_SEQ_CST)
    assert cas_total == 2000

    // 2. 4-producer x 2-consumer MPMC Channel exact sum conservation:
    //    Each producer sends 1..=100 (sum = 5050), total = 4 * 5050 = 20200, count = 400.
    let ch Channel[Int] = Channel.new()
    let prod_done = AtomicInt.new(0)
    var p_scope = sync.LinearTaskScope.new()
    var p = 0
    while p < 4 {
        p_scope.spawn(|| {
            var k = 1
            while k <= 100 {
                assert ch.send(k)
                k += 1
            }
            let finished = prod_done.fetch_add(1, sync.ORDER_SEQ_CST) + 1
            if finished == 4 {
                ch.close()
            }
            100
        })
        p += 1
    }
    var c_scope = sync.LinearTaskScope.new()
    var c = 0
    while c < 2 {
        c_scope.spawn(|| {
            var local_sum = 0
            var running = true
            while running {
                match ch.recv() {
                    Some(v) => {
                        local_sum += v
                    }
                    None => {
                        running = false
                    }
                }
            }
            local_sum
        })
        c += 1
    }
    let p_counts = p_scope.join_all()
    let c_sums = c_scope.join_all()
    assert len(p_counts) == 4 && len(c_sums) == 2
    let chan_total = c_sums[0] + c_sums[1]
    assert chan_total == 20200

    // 3. 4-worker Mutex-guarded double-entry ledger conservation:
    //    Initial (a=10000, b=10000), 4 workers perform 125 locked transfers each -> a+b == 20000!
    let acct_a Mutex[Int] = Mutex.new(10000)
    let acct_b Mutex[Int] = Mutex.new(10000)
    let lock_guard Mutex[Int] = Mutex.new(0)
    var m_scope = sync.LinearTaskScope.new()
    var mw = 0
    while mw < 4 {
        let dir = if mw % 2 == 0 { 1 } else { -1 }
        m_scope.spawn(|| {
            var step = 0
            while step < 125 {
                lock_guard.lock()
                let a = acct_a.get()
                let b = acct_b.get()
                acct_a.set(a - dir)
                acct_b.set(b + dir)
                lock_guard.set(lock_guard.get() + 1)
                lock_guard.unlock()
                step += 1
            }
            125
        })
        mw += 1
    }
    let m_res = m_scope.join_all()
    assert len(m_res) == 4
    let final_a = acct_a.get()
    let final_b = acct_b.get()
    let final_ops = lock_guard.get()
    assert final_ops == 500
    assert final_a == 10000 && final_b == 10000
    assert final_a + final_b == 20000

    // 4. 16-coroutine M:N Async + Blocking Pool fan-out: sum_{i=0..15} (5*i + 3) = 648
    var futs List[Future[Int]] = []
    var fi = 0
    while fi < 16 {
        futs = push(futs, async_task(mn_async_worker(fi)))
        fi += 1
    }
    let async_res = anet.spawn_all_mn(futs)
    var async_sum = 0
    var ai = 0
    while ai < len(async_res) {
        async_sum += async_res[ai]
        ai += 1
    }
    assert async_sum == 648

    cas_total + chan_total + final_a + final_b + async_sum
}

@test
fn test_multicore_stress_zero_leak() {
    assert run_multicore_stress() == 42848
}

pub fn main() Int {
    let total = run_multicore_stress()
    print("MULTICORE_STRESS_OK=" ++ Text.from_int(total))
    0
}
"#;

    fs::write(&src_path, src).expect("write multicore stress source");

    // 1. Cranelift JIT execution + Perceus leak check (`taut test --backend jit`)
    let jit_out = Command::new(taut_bin)
        .current_dir(&root)
        .args(["test", "--backend", "jit", src_path.to_str().unwrap()])
        .output()
        .expect("run taut test --backend jit");
    let jit_stdout = String::from_utf8_lossy(&jit_out.stdout);
    let jit_stderr = String::from_utf8_lossy(&jit_out.stderr);
    assert!(
        jit_out.status.success(),
        "Multicore JIT stress test failed:\nstdout:\n{}\nstderr:\n{}",
        jit_stdout,
        jit_stderr
    );

    // 2. LLVM AOT `-O2` build + 5 consecutive native stress runs + AOT Perceus leak test
    let build_out = Command::new(taut_bin)
        .current_dir(&root)
        .args([
            "build",
            "--opt",
            "O2",
            "-o",
            bin_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("build multicore stress AOT -O2");
    assert!(
        build_out.status.success(),
        "Multicore AOT -O2 build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    for run_idx in 0..5 {
        let run_out = Command::new(&bin_path)
            .current_dir(&root)
            .output()
            .expect("run multicore stress native binary");
        let r_stdout = String::from_utf8_lossy(&run_out.stdout);
        let r_stderr = String::from_utf8_lossy(&run_out.stderr);
        assert!(
            run_out.status.success() && r_stdout.contains("MULTICORE_STRESS_OK=42848"),
            "Multicore AOT -O2 run #{} failed:\nstdout:\n{}\nstderr:\n{}",
            run_idx + 1,
            r_stdout,
            r_stderr
        );
    }

    // 3. AOT Perceus `live_objects == 0` check via `taut test --backend aot`
    let aot_test = Command::new(taut_bin)
        .current_dir(&root)
        .args(["test", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run taut test --backend aot");
    assert!(
        aot_test.status.success(),
        "Multicore AOT Perceus leak test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&aot_test.stdout),
        String::from_utf8_lossy(&aot_test.stderr)
    );

    let _ = fs::remove_file(&src_path);
    let _ = fs::remove_file(&bin_path);
}
