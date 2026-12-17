//! End-to-End Formal Verification, Codegen & Concurrency Tests for Runtime Primitives (D-35):
//!   1. Restricted `@static_global var` & `@thread_local var` scalar/pointer module storage
//!      (E0825 zero-RC-leak storage discipline, E0800 `unsafe`, E0610 `pure`, `@mem.no_heap`).
//!   2. Raw-pointer atomic intrinsics (`atomic_load_raw`, `atomic_store_raw`, `atomic_xchg_raw`,
//!      `atomic_fetch_add_raw`, `atomic_fetch_sub_raw`, `atomic_cas_raw`, `atomic_cas_val_raw`,
//!      `atomic_fence`, `static_addr`) with L0Fast + L1-Z3 static proof of C11/LLVM memory orderings
//!      and zero-call native LLVM IR emission.
//!   3. Multi-thread concurrent execution parity across Cranelift JIT, LLVM AOT, ASan+UBSan, and TSan.
//!   4. Cross-target `@target(os = ...)` multi-file PAL package selection & cache isolation.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    static SEQ: AtomicU64 = AtomicU64::new(1);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "taut_d35_{}_{}_{}",
        tag,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_taut(args: &[&str], extra_envs: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(taut_bin());
    cmd.env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .env_remove("TAUT_SANITIZE");
    for (k, v) in extra_envs {
        cmd.env(k, v);
    }
    cmd.args(args).output().expect("spawn taut")
}

fn combined_output(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn test_runtime_primitives_formal_negative_controls() {
    let dir = fresh_temp_dir("neg");

    let cases: &[(&str, &str, &str)] = &[
        (
            "bad_rc_list_global.taut",
            r#"
@static_global var g_bad List[Int] = []
fn main() Int { 0 }
"#,
            "E0825",
        ),
        (
            "bad_rc_text_tls.taut",
            r#"
@thread_local var t_bad Text = "leak"
fn main() Int { 0 }
"#,
            "E0825",
        ),
        (
            "bad_nonconst_init.taut",
            r#"
@static_global var g_expr Int = 1 + 2
fn main() Int { 0 }
"#,
            "E0825",
        ),
        (
            "bad_read_outside_unsafe.taut",
            r#"
@static_global var g_val Int = 7
fn main() Int { g_val }
"#,
            "E0800",
        ),
        (
            "bad_write_outside_unsafe.taut",
            r#"
@thread_local var t_val Int = 0
fn main() Int {
    t_val = 5
    0
}
"#,
            "E0800",
        ),
        (
            "bad_pure_access.taut",
            r#"
@static_global var g_val Int = 1
pure fn bad_pure() Int {
    unsafe { g_val }
}
fn main() Int { bad_pure() }
"#,
            "E0610",
        ),
        (
            "bad_load_release_ord.taut",
            r#"
@static_global var g_x Int = 0
fn main() Int {
    unsafe {
        let p = static_addr(g_x)
        atomic_load_raw(p, 2)
    }
}
"#,
            "E0415",
        ),
        (
            "bad_store_acquire_ord.taut",
            r#"
@static_global var g_x Int = 0
fn main() Int {
    unsafe {
        let p = static_addr(g_x)
        atomic_store_raw(p, 1, 1)
        0
    }
}
"#,
            "E0415",
        ),
        (
            "bad_cas_release_acquire_partial_order.taut",
            r#"
@static_global var g_x Int = 0
fn main() Int {
    unsafe {
        let p = static_addr(g_x)
        if atomic_cas_raw(p, 0, 1, 2, 1) { 1 } else { 0 }
    }
}
"#,
            "E0415",
        ),
        (
            "bad_cas_relaxed_acquire.taut",
            r#"
@static_global var g_x Int = 0
fn main() Int {
    unsafe {
        let p = static_addr(g_x)
        if atomic_cas_raw(p, 0, 1, 0, 1) { 1 } else { 0 }
    }
}
"#,
            "E0415",
        ),
        (
            "bad_fence_relaxed.taut",
            r#"
fn main() Int {
    unsafe {
        atomic_fence(0)
        0
    }
}
"#,
            "E0415",
        ),
        (
            "bad_dynamic_unrefined_ord.taut",
            r#"
@static_global var g_x Int = 0
fn load_dyn(ord Int) Int {
    unsafe {
        let p = static_addr(g_x)
        atomic_load_raw(p, ord)
    }
}
fn main() Int { load_dyn(1) }
"#,
            "E0415",
        ),
        (
            "bad_target_typo.taut",
            r#"
@target(os = "macOS")
fn bad() Int { 1 }
fn main() Int { 0 }
"#,
            "unknown OS `macOS` in `@target`",
        ),
    ];

    for (fname, src, expected) in cases {
        let p = dir.join(fname);
        fs::write(&p, src).unwrap();
        let out = run_taut(&["check", p.to_str().unwrap()], &[]);
        let txt = combined_output(&out);
        assert!(
            !out.status.success(),
            "negative control `{}` unexpectedly PASSED!\n{}",
            fname,
            txt
        );
        assert!(
            txt.contains(expected),
            "negative control `{}` missing expected diagnostic `{}`:\n{}",
            fname,
            expected,
            txt
        );
    }

    // Positive symbolic memory-ordering proof: refined `ord` proved via L0/L1 SMT
    let sym_ok = dir.join("ok_refined_ord.taut");
    fs::write(
        &sym_ok,
        r#"
@static_global var g_x Int = 42

fn load_valid(ord Int) Int
    requires ord == 0 || ord == 1 || ord == 4
{
    unsafe {
        let p = static_addr(g_x)
        atomic_load_raw(p, ord)
    }
}

fn cas_valid(sord Int, ford Int) Bool
    requires (sord == 3 || sord == 4) && (ford == 0 || ford == 1)
{
    unsafe {
        let p = static_addr(g_x)
        atomic_cas_raw(p, 42, 43, sord, ford)
    }
}

fn main() Int {
    let v = load_valid(1)
    discard cas_valid(3, 1)
    v
}
"#,
    )
    .unwrap();
    let out = run_taut(&["check", sym_ok.to_str().unwrap()], &[]);
    assert!(
        out.status.success(),
        "symbolic refined memory-order proof failed:\n{}",
        combined_output(&out)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_runtime_primitives_no_heap_and_zero_call_llvm_ir() {
    let dir = fresh_temp_dir("ir");
    let src_path = dir.join("rt_atomics.taut");
    let ir_path = dir.join("rt_atomics.ll");
    let obj_path = dir.join("rt_atomics.o");

    fs::write(
        &src_path,
        r#"
import std.mem

@static_global var g_counter Int = 42
@thread_local var tls_slot Int = 7

@mem.no_heap
pub fn rt_atomic_probe() Int {
    unsafe {
        let p = static_addr(g_counter)
        let cur = atomic_load_raw(p, 1)
        atomic_store_raw(p, cur + 1, 2)
        let prev_add = atomic_fetch_add_raw(p, 5, 3)
        let prev_sub = atomic_fetch_sub_raw(p, 2, 0)
        let prev_xchg = atomic_xchg_raw(p, 100, 4)
        let ok = atomic_cas_raw(p, 100, 123, 3, 1)
        let seen = atomic_cas_val_raw(p, 999, 888, 1, 0)
        atomic_fence(3)
        tls_slot = tls_slot + 1
        let t = tls_slot
        if ok {
            prev_add + prev_sub + prev_xchg + seen + t
        } else {
            0
        }
    }
}

fn main() Int { rt_atomic_probe() }
"#,
    )
    .unwrap();

    let chk = run_taut(&["check", src_path.to_str().unwrap()], &[]);
    assert!(
        chk.status.success(),
        "@mem.no_heap check failed:\n{}",
        combined_output(&chk)
    );

    let bld = run_taut(
        &[
            "build",
            src_path.to_str().unwrap(),
            "--lib",
            "obj",
            "--emit-llvm",
            ir_path.to_str().unwrap(),
            "-o",
            obj_path.to_str().unwrap(),
        ],
        &[],
    );
    assert!(
        bld.status.success(),
        "LLVM build failed:\n{}",
        combined_output(&bld)
    );

    let ir = fs::read_to_string(&ir_path).expect("read emitted .ll");
    for needle in [
        "@taut_static_g_counter = internal global i64 42",
        "@taut_static_tls_slot = internal thread_local global i64 7",
        "load atomic i64, ptr",
        "acquire, align 8",
        "store atomic i64",
        "release, align 8",
        "atomicrmw add ptr",
        "acq_rel, align 8",
        "atomicrmw sub ptr",
        "atomicrmw xchg ptr",
        "cmpxchg ptr",
        "acq_rel acquire, align 8",
        "fence acq_rel",
    ] {
        assert!(
            ir.contains(needle),
            "emitted LLVM IR missing native instruction `{}`",
            needle
        );
    }
    assert!(
        !ir.contains("taut_raw_atomic_"),
        "LLVM AOT IR should emit native atomic instructions directly, not C wrapper calls"
    );
    assert!(
        !ir.contains("taut_tls_slot_addr"),
        "LLVM AOT IR should emit native thread_local globals, not JIT TLS slot calls"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_runtime_primitives_multithread_jit_aot_and_sanitizers() {
    let dir = fresh_temp_dir("mt");
    let test_path = dir.join("mt_atomics_test.taut");

    fs::write(
        &test_path,
        r#"
import std.sync

@static_global var g_atomic_sum Int = 0
@static_global var g_spinlock Int = 0
@static_global var g_guarded Int = 0
@static_global var g_done Int = 0
@static_global var g_xchg_slot Int = 10
@thread_local var tls_accum Int = 10

fn worker(tid Int) Int {
    unsafe {
        let p_sum = static_addr(g_atomic_sum)
        let p_lock = static_addr(g_spinlock)

        tls_accum = tls_accum + tid * 100

        var i = 0
        while i < 1000 {
            discard atomic_fetch_add_raw(p_sum, 1, 3)
            i += 1
        }

        var j = 0
        while j < 500 {
            while !atomic_cas_raw(p_lock, 0, 1, 1, 0) {
                discard 0
            }
            g_guarded = g_guarded + 1
            atomic_store_raw(p_lock, 0, 2)
            j += 1
        }

        atomic_fence(3)
        let t = tls_accum
        tls_accum = 10
        discard atomic_fetch_add_raw(static_addr(g_done), 1, 3)
        t
    }
}

@test
fn test_concurrent_raw_atomics_and_tls() {
    unsafe {
        atomic_store_raw(static_addr(g_atomic_sum), 0, 4)
        atomic_store_raw(static_addr(g_spinlock), 0, 4)
        atomic_store_raw(static_addr(g_done), 0, 4)
        g_guarded = 0
        atomic_store_raw(static_addr(g_xchg_slot), 10, 4)
        tls_accum = 777
    }

    let t1 = sync.spawn(|| worker(1))
    let t2 = sync.spawn(|| worker(2))
    let t3 = sync.spawn(|| worker(3))
    let t4 = sync.spawn(|| worker(4))

    unsafe {
        // Wait for all 4 workers to execute on worker OS threads (not work-stolen by main)
        while atomic_load_raw(static_addr(g_done), 1) < 4 {
            discard 0
        }
    }

    let r1 = sync.join(t1)
    let r2 = sync.join(t2)
    let r3 = sync.join(t3)
    let r4 = sync.join(t4)

    assert r1 == 110
    assert r2 == 210
    assert r3 == 310
    assert r4 == 410

    unsafe {
        // Main thread TLS untouched by workers
        assert tls_accum == 777
        assert atomic_load_raw(static_addr(g_atomic_sum), 4) == 4000
        assert g_guarded == 2000

        // CAS-val, xchg, fetch_sub round-trip
        let px = static_addr(g_xchg_slot)
        let prev = atomic_xchg_raw(px, 50, 3)
        assert prev == 10
        let old_sub = atomic_fetch_sub_raw(px, 8, 3)
        assert old_sub == 50
        let seen_fail = atomic_cas_val_raw(px, 99, 100, 1, 0)
        assert seen_fail == 42
        let seen_ok = atomic_cas_val_raw(px, 42, 84, 3, 1)
        assert seen_ok == 42
        assert atomic_load_raw(px, 1) == 84
    }
}
"#,
    )
    .unwrap();

    // 1. Cranelift JIT
    let jit = run_taut(&["test", test_path.to_str().unwrap()], &[]);
    assert!(
        jit.status.success(),
        "Cranelift JIT multithread raw-atomic/TLS test failed:\n{}",
        combined_output(&jit)
    );

    // 2. LLVM AOT
    let aot = run_taut(
        &["test", "--backend", "aot", test_path.to_str().unwrap()],
        &[],
    );
    assert!(
        aot.status.success(),
        "LLVM AOT multithread raw-atomic/TLS test failed:\n{}",
        combined_output(&aot)
    );

    // 2b. Kova Native Backend (DEF-81: @static_global, @thread_local, atomic_*_raw)
    if taut_kova::is_kova_available() {
        let kova = run_taut(
            &["test", "--backend", "kova", test_path.to_str().unwrap()],
            &[],
        );
        assert!(
            kova.status.success(),
            "Kova multithread raw-atomic/TLS test failed:\n{}",
            combined_output(&kova)
        );
    }

    // 3. LLVM AOT + ASan/UBSan + TSan on Unix hosts where clang supports sanitizers
    #[cfg(unix)]
    {
        let asan = run_taut(
            &["test", "--backend", "aot", test_path.to_str().unwrap()],
            &[("TAUT_SANITIZE", "address,undefined")],
        );
        assert!(
            asan.status.success(),
            "ASan+UBSan multithread raw-atomic/TLS test failed:\n{}",
            combined_output(&asan)
        );

        let tsan = run_taut(
            &["test", "--backend", "aot", test_path.to_str().unwrap()],
            &[("TAUT_SANITIZE", "thread")],
        );
        assert!(
            tsan.status.success(),
            "TSan multithread raw-atomic/TLS test failed:\n{}",
            combined_output(&tsan)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_cross_target_pal_package_and_cache_isolation() {
    let dir = fresh_temp_dir("target_pal");
    let cache_dir = dir.join("shared_cache");
    let pkg_dir = dir.join("pal_pkg");
    let pal_dir = pkg_dir.join("pal");
    fs::create_dir_all(&pal_dir).unwrap();
    fs::create_dir_all(&cache_dir).unwrap();

    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"pal_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pal_dir.join("darwin.taut"),
        "@target(os = \"macos\")\npub fn pal_os_id() Int { 101 }\n",
    )
    .unwrap();
    fs::write(
        pal_dir.join("linux.taut"),
        "@target(os = \"linux\")\npub fn pal_os_id() Int { 202 }\n",
    )
    .unwrap();
    fs::write(
        pal_dir.join("windows.taut"),
        "@target(os = \"windows\")\npub fn pal_os_id() Int { 303 }\n",
    )
    .unwrap();
    let main_path = pkg_dir.join("main.taut");
    fs::write(
        &main_path,
        "import pal\n\npub fn probe_os() Int { pal.pal_os_id() }\nfn main() Int { probe_os() }\n",
    )
    .unwrap();

    let targets = [
        ("macos-arm64", "101"),
        ("linux-x86_64", "202"),
        ("windows-x86_64", "303"),
        ("macos-arm64", "101"),
    ];
    for (idx, (tgt, expected_id)) in targets.iter().enumerate() {
        let mut chk_cmd = Command::new(taut_bin());
        chk_cmd
            .env("TAUT_CACHE_DIR", &cache_dir)
            .env("TAUT_CACHE_NO_AUTO_GC", "1")
            .env_remove("TAUT_NO_CACHE")
            .env_remove("TAUT_NO_DISK_CACHE")
            .args(["check", "--target", tgt, main_path.to_str().unwrap()]);
        let chk = chk_cmd.output().expect("run taut check --target");
        assert!(
            chk.status.success(),
            "taut check --target {} failed:\n{}",
            tgt,
            combined_output(&chk)
        );

        let ll_path = dir.join(format!("out_{}_{}.ll", idx, tgt));
        let obj_path = dir.join(format!("out_{}_{}.o", idx, tgt));
        let mut bld_cmd = Command::new(taut_bin());
        bld_cmd
            .env("TAUT_CACHE_DIR", &cache_dir)
            .env("TAUT_CACHE_NO_AUTO_GC", "1")
            .env_remove("TAUT_NO_CACHE")
            .env_remove("TAUT_NO_DISK_CACHE")
            .args([
                "build",
                main_path.to_str().unwrap(),
                "--target",
                tgt,
                "--lib",
                "obj",
                "--emit-llvm",
                ll_path.to_str().unwrap(),
                "-o",
                obj_path.to_str().unwrap(),
            ]);
        let bld = bld_cmd.output().expect("run taut build --target");
        // Note: on host cross-compiling to another OS without cross clang sysroot,
        // `clang -c` still compiles a standalone target `.ll` to `.o` using `-target`.
        assert!(
            bld.status.success(),
            "taut build --target {} failed:\n{}",
            tgt,
            combined_output(&bld)
        );
        let ir = fs::read_to_string(&ll_path).expect("read cross-target .ll");
        assert!(
            ir.contains(&format!("ret i64 {}", expected_id)),
            "target {} emitted wrong PAL constant (expected ret i64 {}):\n{}",
            tgt,
            expected_id,
            &ir[..ir.len().min(1200)]
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

/// DEF-81: Multi-module `@static_global`, `@thread_local`, `c"..."` static initializers,
/// `static_addr`, and `atomic_*_raw` across helper functions AND direct cross-module reads/writes
/// MUST compile and share a single global address across BOTH `--backend aot` and `--backend kova`
/// (both split `TAUT_KOVA_NO_SPLIT=0` and monolithic `TAUT_KOVA_NO_SPLIT=1`).
#[test]
fn test_def81_multimodule_static_global_tls_and_raw_atomics_kova_split_and_aot() {
    let dir = fresh_temp_dir("def81_multimod");
    let pkg_dir = dir.join("app");
    let state_dir = pkg_dir.join("pkg_state");
    fs::create_dir_all(&state_dir).unwrap();

    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"def81_app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        state_dir.join("state.taut"),
        r#"
@static_global pub var g_counter Int = 41
@static_global pub var g_zero Int = 0
@thread_local pub var g_tls Int = 7
@static_global pub var g_key Ptr[UInt8] = c"GOROOT"

pub fn bump_counter(delta Int) Int {
    unsafe {
        g_counter = g_counter + delta
        g_counter
    }
}

pub fn counter_addr() MutPtr[Int] {
    unsafe { static_addr(g_counter) }
}

pub fn bump_zero(delta Int) Int {
    unsafe {
        g_zero += delta
        g_zero
    }
}

pub fn bump_tls(delta Int) Int {
    unsafe {
        g_tls = g_tls + delta
        g_tls
    }
}

pub fn key_first_byte() Int {
    unsafe {
        let p = g_key
        p.read().as!(Int)
    }
}
"#,
    )
    .unwrap();
    let main_path = pkg_dir.join("main.taut");
    fs::write(
        &main_path,
        r#"
import pkg_state

pub fn main() Int {
    // 1. Helper call inside defining package mutates @static_global
    let v1 = pkg_state.bump_counter(1)
    assert v1 == 42

    // 2. Direct cross-module read/write & static_addr identity across split object units!
    unsafe {
        assert pkg_state.g_counter == 42
        let addr_here = static_addr(pkg_state.g_counter)
        let addr_there = pkg_state.counter_addr()
        assert (addr_here.as!(Int)) == (addr_there.as!(Int))

        pkg_state.g_counter += 10
        assert pkg_state.g_counter == 52
        assert pkg_state.bump_counter(8) == 60

        // 3. Raw atomic ops on cross-module static_addr
        let old_add = atomic_fetch_add_raw(addr_here, 5, 3)
        assert old_add == 60
        let old_sub = atomic_fetch_sub_raw(addr_here, 2, 3)
        assert old_sub == 65
        assert atomic_load_raw(addr_here, 1) == 63
        let prev_xchg = atomic_xchg_raw(addr_here, 100, 4)
        assert prev_xchg == 63
        assert atomic_cas_raw(addr_here, 100, 123, 3, 1)
        assert atomic_cas_val_raw(addr_here, 999, 888, 1, 0) == 123
        atomic_store_raw(addr_here, 77, 2)
        atomic_fence(3)
        assert pkg_state.g_counter == 77

        // 4. Zero-initialized BSS global, TLS global, and c"..." reloc global
        assert pkg_state.bump_zero(19) == 19
        assert pkg_state.g_zero == 19
        assert pkg_state.bump_tls(3) == 10
        assert pkg_state.g_tls == 10
        assert pkg_state.key_first_byte() == 71
    }

    print("DEF81_OK")
    0
}
"#,
    )
    .unwrap();

    // 1. LLVM AOT baseline
    let aot = run_taut(&["run", "--backend", "aot", main_path.to_str().unwrap()], &[]);
    let aot_txt = combined_output(&aot);
    assert!(
        aot.status.success() && aot_txt.contains("DEF81_OK"),
        "DEF-81 AOT run failed:\n{}",
        aot_txt
    );

    // 2. Kova monolithic (`TAUT_KOVA_NO_SPLIT=1`) AND Kova per-package split (`TAUT_KOVA_NO_SPLIT=0`)
    if taut_kova::is_kova_available() {
        for no_split in ["1", "0"] {
            let kova = run_taut(
                &["run", "--backend", "kova", main_path.to_str().unwrap()],
                &[("TAUT_KOVA_NO_SPLIT", no_split)],
            );
            let kova_txt = combined_output(&kova);
            assert!(
                kova.status.success() && kova_txt.contains("DEF81_OK"),
                "DEF-81 Kova run (TAUT_KOVA_NO_SPLIT={}) failed:\n{}",
                no_split,
                kova_txt
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
