//! End-to-end Perceus RC soundness (`live=0`) regression suite for `DEF-189`.
//!
//! Covers all three general `taut-kova` Perceus RC root causes fixed by `DEF-189`
//! (1 positive + 1 stress/edge case per pattern) across `--backend kova` (`O0` & `O2`)
//! and `--backend aot`:
//!   1. `unique_local_lists` cross-block `push` receiver (`val_live_local_copy`) must never
//!      pair `@kova_taut_rc_inc` with `*_uniq`, while disqualifying non-`exit_free` and
//!      self-mutating argument expressions cleanly.
//!   2. `raw_memcpy` / `raw_memmove` (`arg 1`) & `raw_memcmp` (`arg 0,1`) read-only
//!      non-escaping propagation (`std.os.vmem.WritableCodeMem.write_bytes`) so temporary
//!      wrapper records holding `Bytes` are reclaimed instead of marked `param_unsafe_raw_ptr`.
//!   3. `emit_std_list_store_index` slow-path in-place overwrite drop + worker-thread
//!      `kova_taut_mark_rec_slot_owned_list` uniqueness check for `List[Rec]` mutated on
//!      OS worker threads (`owner_tid >= 2`, `rc != 4294967297`) and re-uniqued shared lists.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repo root")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_def189_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn def189_kova_perceus_rc_three_buckets_live_zero_parity() {
    if !taut_kova::is_kova_available() {
        eprintln!(
            "skipping def189_kova_perceus_rc_three_buckets_live_zero_parity: kova not available"
        );
        return;
    }

    let dir = temp_dir("matrix");
    let src_path = dir.join("def189_rc_test.taut");

    let src = r#"
import std.os.vmem
import std.sync

// ── Pattern 1: `unique_local_lists` cross-block `push` (`val_live_local_copy`) ──

fn build_freq_plan(n Int, nparams Int) Int
    requires n >= 0 && n <= 256 && nparams >= 0
{
    var freq List[Int] = []
    var i = 0
    while i < n {
        // If-expression splits CFG blocks between `LoadLocal(freq)` and `Call("push")`.
        freq.push(if i < nparams { 2 } else { 1 })
        i += 1
    }
    var sum = 0
    var j = 0
    while j < freq.len() {
        sum += freq[j]
        j += 1
    }
    sum
}

fn step_or_err(i Int, fail_at Int) Result[Int, Int] {
    if i == fail_at {
        return Err(i)
    }
    Ok(if i % 2 == 0 { i + 1 } else { i * 2 })
}

fn branch_local_reassigned_and_early_return_push(flag Bool, n Int, fail_at Int) Result[Int, Int]
    requires n >= 1 && n <= 64
{
    // Edge 1a: branch-local list (NOT `exit_free_lists`) with cross-block push & realloc growth.
    var total = 0
    if flag {
        var ys List[Int] = [1]
        var k = 0
        while k < n {
            ys.push(if k % 3 == 0 { 5 } else { 2 })
            k += 1
        }
        total += ys.len()
    }
    // Edge 1b: fresh-reassigned local (`n_fresh == 2`, NOT `exit_free_lists`) with cross-block push.
    var ws List[Int] = [10]
    ws.push(if flag { 20 } else { 30 })
    ws = [1, 2]
    var m = 0
    while m < 16 {
        ws.push(if m % 2 == 0 { m } else { m + 1 })
        m += 1
    }
    total += ws.len()
    // Edge 1c: entry-allocated unique list with early `?` return between `LoadLocal` and `push`.
    var zs List[Int] = []
    var i = 0
    while i < 12 {
        zs.push(step_or_err(i, fail_at)?)
        i += 1
    }
    Ok(total + zs.len())
}

@test
fn test_def189_p1_cross_block_unique_push_live_zero() {
    assert build_freq_plan(32, 6) == 38
    assert build_freq_plan(0, 0) == 0
}

@test
fn test_def189_p1_branch_local_and_nested_self_push_live_zero() {
    assert branch_local_reassigned_and_early_return_push(true, 40, 99).unwrap_or(-1) == 71
    assert branch_local_reassigned_and_early_return_push(false, 10, 5).is_err()
}

// ── Pattern 2: `raw_memcpy` non-escaping RO through `WritableCodeMem.write_bytes` ──

record CodeBufWrap {
    code Bytes
    tag  Text
}

impl CodeBufWrap {
    fn from_bytes(b Bytes, tag Text) CodeBufWrap {
        CodeBufWrap { code = b, tag = tag }
    }

    fn publish_and_release(self) Result[Int, Int] {
        let sz = self.code.len()
        if sz <= 0 {
            return Err(1)
        }
        var mem = vmem.WritableCodeMem.alloc(sz)?
        let ok = mem.write_bytes(0, self.code)
        if !ok {
            mem.release()
            return Err(2)
        }
        let exec = mem.seal_exec()?
        let out = exec.size()
        exec.release()
        Ok(out)
    }
}

@test
fn test_def189_p2_vmem_write_bytes_temp_record_live_zero() {
    let payload = Bytes.from_text(f"code-payload-{40 + 2}")
    let n = CodeBufWrap.from_bytes(payload, f"mod-{1}").publish_and_release()
    assert n.is_ok()
    assert n.unwrap_or(0) == 15
}

@test
fn test_def189_p2_vmem_write_bytes_stress_live_zero() {
    var i = 0
    var sum = 0
    while i < 12 {
        let payload = Bytes.from_text(f"chunk-iter-{i}-data")
        let sz = CodeBufWrap.from_bytes(payload, f"tag-{i}").publish_and_release().unwrap_or(0)
        sum += sz
        i += 1
    }
    assert sum > 180
}

// ── Pattern 3: Worker-thread `List[Rec]` slow-path in-place & COW overwrite drops ──

record WorkerSlot {
    label Text
    vals  List[Int]
}

fn overwrite_worker_slots(inout xs List[WorkerSlot], rounds Int)
    requires rounds >= 1 && rounds <= 64
{
    var i = 0
    while i < rounds {
        xs[0] = WorkerSlot { label = f"slot-{i}", vals = [i, i + 1] }
        i += 1
    }
    xs.push(WorkerSlot { label = f"tail-{rounds}", vals = [rounds] })
}

fn run_worker_unique_overwrite() Int {
    var xs List[WorkerSlot] = [
        WorkerSlot { label = f"init-{0}", vals = [1, 2, 3] },
    ]
    overwrite_worker_slots(xs, 16)
    xs[0].vals.len() + xs.len()
}

fn run_worker_cow_then_unique_overwrite(xs_in List[WorkerSlot]) Int {
    var xs = xs_in
    // Step 1: shared COW clone (`updp != cur_p`) on worker thread.
    let snap = xs
    xs[0] = WorkerSlot { label = f"cow-{1}", vals = [10, 20] }
    assert snap[0].vals[0] == 7
    // Step 2: unique in-place overwrites (`updp == cur_p`, `owner_tid >= 2`) on worker thread.
    overwrite_worker_slots(xs, 12)
    xs[0].vals[0] + snap[0].vals[0]
}

@test
fn test_def189_p3_worker_thread_list_rec_overwrite_live_zero() {
    let t = sync.thread_start(|| run_worker_unique_overwrite())
    assert t.join() == 4
}

@test
fn test_def189_p3_worker_thread_shared_and_reunique_stress_live_zero() {
    var seed List[WorkerSlot] = [
        WorkerSlot { label = f"main-seed-{7}", vals = [7, 8] },
    ]
    // Share once on main thread then drop alias so `seed` reaches worker with `tid == 0, rc == 1`.
    let alias = seed
    assert alias.len() == 1
    let t1 = sync.thread_start(|| run_worker_cow_then_unique_overwrite(seed))
    let t2 = sync.thread_start(|| run_worker_unique_overwrite())
    assert t1.join() == 18
    assert t2.join() == 4
}
"#;
    fs::write(&src_path, src).expect("write def189_rc_test.taut");

    for (backend, opt) in [("kova", "O0"), ("kova", "O2"), ("aot", "O0")] {
        let mut cmd = Command::new(taut_bin());
        cmd.current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CHECK_LEAKS", "1")
            .arg("test")
            .arg(&src_path)
            .arg("--backend")
            .arg(backend)
            .arg("--opt")
            .arg(opt);
        let out = cmd.output().expect("run taut test for DEF-189");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-189 failed on backend={backend} opt={opt}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("6 passed; 0 failed"),
            "DEF-189 expected 6 passed on backend={backend} opt={opt}:\n{stdout}"
        );
        let mut checked = 0usize;
        for line in stdout.lines().filter(|l| l.contains("test test_def189_")) {
            assert!(
                line.contains("live=0"),
                "DEF-189 leak detected on backend={backend} opt={opt}: {line}"
            );
            checked += 1;
        }
        assert_eq!(
            checked, 6,
            "DEF-189 expected 6 test result lines on backend={backend} opt={opt}:\n{stdout}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
