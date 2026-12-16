//! Wait-Free Perceus Drop Registry (`FPD-012`) Formal + Multi-Core E2E Verification Suite.
//!
//! Covers all 3 runtime implementations (Pure-Taut `perceus_core.taut`, C11 fallback
//! `taut_perceus_core.c`, and Cranelift JIT `taut-rt/src/perceus.rs`):
//!   1. `taut modelcheck examples/protocols/waitfree_drop_registry_protocol.taut` (2 exhaustive
//!      safety proofs + 4 fault-injected negative controls).
//!   2. 8-thread Perceus RC alloc/free stress test with registered `Drop` types, concurrent
//!      idempotent re-registration + override, exact destructor counts, and `live_objects == 0`
//!      across Cranelift JIT, Pure-Taut LLVM AOT, and Legacy C11 fallback LLVM AOT.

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
fn l2_formal_waitfree_drop_registry_protocol_and_negative_controls() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let proto_path = root.join("examples/protocols/waitfree_drop_registry_protocol.taut");
    let out = Command::new(taut_bin)
        .current_dir(&root)
        .args(["modelcheck", proto_path.to_str().unwrap()])
        .output()
        .expect("run taut modelcheck on waitfree_drop_registry_protocol.taut");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "taut modelcheck failed:\nstdout:\n{}\nstderr:\n{}",
        stdout,
        stderr
    );
    for expected in [
        "wf_drop_pub_order_safe",
        "wf_drop_pub_order_fault_inverted",
        "wf_drop_pub_order_fault_uninit_head",
        "wf_drop_override_safe",
        "wf_drop_override_fault_inplace_torn",
        "wf_drop_override_fault_realloc_uaf",
        "ALL 6 PROTOCOL CHECKS PASSED",
    ] {
        assert!(
            stdout.contains(expected),
            "missing expected modelcheck output `{}`:\n{}",
            expected,
            stdout
        );
    }
}

#[test]
fn waitfree_drop_registry_8thread_stress_jit_aot_and_legacy_c11_zero_leak() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let pid = std::process::id();
    let src_path = std::env::temp_dir().join(format!("taut_wf_drop_stress_{}.taut", pid));

    let src = r#"
import std.sync as sync
import std.core as ops

record DropA {
    id Int
    counter AtomicInt
}

impl ops.Drop for DropA {
    fn drop(inout self) {
        discard self.counter.fetch_add(1, sync.ORDER_RELAXED)
    }
}

record DropB {
    id Int
    counter AtomicInt
}

impl ops.Drop for DropB {
    fn drop(inout self) {
        discard self.counter.fetch_add(1, sync.ORDER_RELAXED)
    }
}

record DropC {
    id Int
    counter AtomicInt
}

impl ops.Drop for DropC {
    fn drop(inout self) {
        discard self.counter.fetch_add(1, sync.ORDER_RELAXED)
    }
}

record PlainRec {
    x Int
    y Int
    label Text
}

fn worker_rc_churn(wid Int, iters Int, drop_counter AtomicInt) Int {
    var acc = 0
    var i = 0
    while i < iters {
        var xs List[Int] = [wid, i, i + 1]
        let s = "w" ++ Text.from_int(wid) ++ "-" ++ Text.from_int(i & 63)
        let r = PlainRec { x = xs[0], y = xs[2], label = s }
        acc += r.x + r.y + r.label.len()
        if (i & 63) == 0 {
            let da = DropA { id = i, counter = drop_counter }
            let db = DropB { id = i + 1, counter = drop_counter }
            let dc = DropC { id = i + 2, counter = drop_counter }
            acc += da.id + db.id + dc.id
        }
        i += 1
    }
    acc
}

pub fn run_wf_drop_8thread_stress() Int {
    let drop_counter = AtomicInt.new(0)
    let per_thread = 4096
    var scope = sync.LinearTaskScope.new()
    var w = 0
    while w < 8 {
        let wid = w
        scope.spawn(|| {
            worker_rc_churn(wid, per_thread, drop_counter)
        })
        w += 1
    }
    let res = scope.join_all()
    assert len(res) == 8
    // 8 threads * (4096 / 64 = 64) * 3 Drop types = 1536 exact drops
    let got_drops = drop_counter.load(sync.ORDER_SEQ_CST)
    assert got_drops == 1536
    got_drops
}

@test
fn test_waitfree_drop_8thread_zero_leak() {
    assert run_wf_drop_8thread_stress() == 1536
}
"#;

    fs::write(&src_path, src).expect("write wf drop stress source");

    // 1. Cranelift JIT (`WaitFreeDropRegistry` in `crates/taut-rt/src/perceus.rs`) + live=0
    let jit = Command::new(taut_bin)
        .current_dir(&root)
        .args(["test", "--backend", "jit", src_path.to_str().unwrap()])
        .output()
        .expect("run taut test --backend jit");
    assert!(
        jit.status.success(),
        "Wait-free drop JIT stress failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&jit.stdout),
        String::from_utf8_lossy(&jit.stderr)
    );

    // 2. Pure-Taut Core LLVM AOT (`packages/taut-rt/core/perceus_core.taut`) + live=0
    let aot = Command::new(taut_bin)
        .current_dir(&root)
        .args(["test", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run taut test --backend aot");
    assert!(
        aot.status.success(),
        "Wait-free drop Pure-Taut AOT stress failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&aot.stdout),
        String::from_utf8_lossy(&aot.stderr)
    );

    // 3. Legacy C11 fallback LLVM AOT (`crates/taut-rt-src/c/taut_perceus_core.c`) + live=0
    let legacy = Command::new(taut_bin)
        .current_dir(&root)
        .env("TAUT_RT_LEGACY_C_PAL", "1")
        .args(["test", "--backend", "aot", src_path.to_str().unwrap()])
        .output()
        .expect("run taut test --backend aot (TAUT_RT_LEGACY_C_PAL=1)");
    assert!(
        legacy.status.success(),
        "Wait-free drop C11 fallback AOT stress failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&legacy.stdout),
        String::from_utf8_lossy(&legacy.stderr)
    );

    let _ = fs::remove_file(&src_path);
}

#[test]
fn waitfree_drop_registry_concurrent_override_zero_torn_reads_all_backends() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let root = workspace_root();
    let pid = std::process::id();
    let src_path = std::env::temp_dir().join(format!("taut_wf_drop_override_{}.taut", pid));

    let src = r#"
import std.sync as sync
import std.ffi as ffi
import std.core as ops

extern "C" fn taut_rc_register_drop(tag Int, fn_ptr Int, is_inout Int)
extern "C" fn taut_rc_alloc(tag Int, len Int) Int
extern "C" fn taut_rc_dec(ptr Int)
extern "C" fn taut_rc_set_field_raw(ptr Int, idx Int, val Int)
extern "C" fn taut_rc_get_field(ptr Int, idx Int) Int

@static_global var g_val_drops Int = 0
@static_global var g_inout_drops Int = 0
@static_global var g_bad_magic Int = 0

@ffi.export("wf_e2e_drop_val")
pub fn wf_e2e_drop_val(obj_ptr Int) Int {
    let magic = unsafe { taut_rc_get_field(obj_ptr, 0) }
    if magic != 23130 {
        unsafe { discard atomic_fetch_add_raw(static_addr(g_bad_magic), 1, 4) }
    }
    unsafe { discard atomic_fetch_add_raw(static_addr(g_val_drops), 1, 4) }
    0
}

@ffi.export("wf_e2e_drop_inout")
pub fn wf_e2e_drop_inout(slot_ptr Int) Int {
    let obj_ptr = unsafe { slot_ptr.as(Ptr[Int]).read() }
    let magic = unsafe { taut_rc_get_field(obj_ptr, 0) }
    if magic != 23130 {
        unsafe { discard atomic_fetch_add_raw(static_addr(g_bad_magic), 1, 4) }
    }
    unsafe { discard atomic_fetch_add_raw(static_addr(g_inout_drops), 1, 4) }
    0
}

@ffi.export("wf_e2e_drop_extra")
pub fn wf_e2e_drop_extra(obj_ptr Int) Int {
    0
}

@test
fn test_concurrent_override_zero_torn_reads() {
    unsafe {
        atomic_store_raw(static_addr(g_val_drops), 0, 4)
        atomic_store_raw(static_addr(g_inout_drops), 0, 4)
        atomic_store_raw(static_addr(g_bad_magic), 0, 4)
    }
    let fn_val = c_fn_ptr(wf_e2e_drop_val).as(Int)
    let fn_io = c_fn_ptr(wf_e2e_drop_inout).as(Int)
    let fn_extra = c_fn_ptr(wf_e2e_drop_extra).as(Int)

    unsafe { taut_rc_register_drop(42001, fn_val, 0) }
    unsafe { taut_rc_register_drop(42001, fn_val, 0) }

    var scope = sync.LinearTaskScope.new()
    scope.spawn(|| {
        var r = 0
        while r < 200 {
            if (r & 1) == 0 {
                unsafe { taut_rc_register_drop(42001, fn_io, 1) }
            } else {
                unsafe { taut_rc_register_drop(42001, fn_val, 0) }
            }
            unsafe { taut_rc_register_drop(42100 + (r % 40), fn_extra, 0) }
            r += 1
        }
        unsafe { taut_rc_register_drop(42001, fn_io, 1) }
        200
    })
    var w = 0
    while w < 8 {
        let wid = w
        scope.spawn(|| {
            var i = 0
            var acc = 0
            while i < 1000 {
                let p = unsafe { taut_rc_alloc(42001, 1) }
                unsafe {
                    taut_rc_set_field_raw(p, 0, 23130)
                    taut_rc_dec(p)
                }
                let xs List[Int] = [wid, i, i + 1]
                acc += xs[1]
                i += 1
            }
            acc
        })
        w += 1
    }
    let res = scope.join_all()
    assert len(res) == 9
    let v_cnt = unsafe { atomic_load_raw(static_addr(g_val_drops), 4) }
    let io_cnt = unsafe { atomic_load_raw(static_addr(g_inout_drops), 4) }
    let bad = unsafe { atomic_load_raw(static_addr(g_bad_magic), 4) }
    assert bad == 0
    assert v_cnt + io_cnt == 8000
}
"#;

    fs::write(&src_path, src).expect("write wf override stress source");

    for (label, backend, legacy_env) in [
        ("JIT", "jit", false),
        ("Pure-Taut AOT", "aot", false),
        ("Legacy C11 AOT", "aot", true),
    ] {
        let mut cmd = Command::new(taut_bin);
        cmd.current_dir(&root)
            .args(["test", "--backend", backend, src_path.to_str().unwrap()]);
        if legacy_env {
            cmd.env("TAUT_RT_LEGACY_C_PAL", "1");
        }
        let out = cmd.output().expect("run concurrent override stress");
        assert!(
            out.status.success(),
            "Wait-free drop override stress ({}) failed:\nstdout:\n{}\nstderr:\n{}",
            label,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = fs::remove_file(&src_path);
}
