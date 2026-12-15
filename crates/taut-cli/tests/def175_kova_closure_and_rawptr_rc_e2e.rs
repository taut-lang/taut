//! End-to-end Perceus RC `live=0` & 3-way parity regression suite for `DEF-175`.
//!
//! Covers Kova Perceus RC leaks uncovered by `pivot#11` all-platform CI:
//! 1. `ffi.with_bytes_slice` / `with_text_cstr` / `with_list_i64_slice` (last-use local,
//!    still-live local, borrowed param, and fresh temp arguments) with closures capturing
//!    scalars, `Bytes`, `Text`, `List[Int]`, `List[Text]`, nested closures, returned closures,
//!    closure-returned `Bytes`, and `sync.spawn` threads (`live=0` at `-O0` and `-O2`, 3-way
//!    parity with Cranelift JIT and LLVM AOT).
//! 2. `extern "C"` wrappers taking owned `Text`/`Bytes` passed as fresh temporaries or borrowed
//!    list elements (`rt_ctrl`/`set_env_ro_cstr` and `kova_dlopen` patterns), PLUS raw-pointer-
//!    escaping wrappers (`store_and_ret_bytes(local, slot)`) preserving BOTH zero UAF and `live=0`.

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
        "taut_def175_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn def175_kova_closures_ffi_views_and_extern_c_live_zero_three_way_parity() {
    if !taut_kova::is_kova_available() {
        eprintln!(
            "skipping def175_kova_closures_ffi_views_and_extern_c_live_zero_three_way_parity: kova not available"
        );
        return;
    }

    let dir = temp_dir("matrix");
    let src_path = dir.join("def175_test.taut");
    let src = r#"
import std.collections
import std.ffi
import std.sync

extern "C" fn strlen(s Ptr[UInt8]) Int
extern "C" fn memcmp(a Ptr[UInt8], b Ptr[UInt8], n Int) Int32

fn c_strlen_owned(s Text) Int {
    unsafe { strlen(s.as_cstr_ptr()) }
}

fn c_bytes_eq_owned(a Bytes, b Bytes) Bool {
    if a.len() != b.len() { return false }
    let n = a.len()
    let cmp = unsafe { memcmp(a.as_ptr(), b.as_ptr(), n) }
    cmp == 0i32
}

fn fmt_temp_text(x Int) Text {
    "0x" ++ x.to_s() ++ "_ctrl"
}

fn borrowed_bytes_view(b Bytes) Int {
    ffi.with_bytes_slice(b, |p, n| {
        let first = if n > 0 { unsafe { p.read() as Int } } else { 0 }
        n * 100 + first
    })
}

fn make_tagged_adder(prefix Text, delta Int) fn(Int) Int {
    |x Int| {
        prefix.len() + delta + x
    }
}

fn apply_text_fn(f fn(Text) Int, s Text) Int {
    f(s)
}

fn store_and_ret_bytes(b Bytes, slot MutPtr[Int]) Ptr[UInt8] {
    let p = b.as_ptr()
    unsafe { slot.write(p as Int) }
    p
}

@test
fn test_def175_ffi_views_and_captured_heap_closures() {
    // 1. Last-use local Bytes -> with_bytes_slice
    var b1 = Bytes.with_capacity(16)
    b1.push(42u8)
    b1.push(9u8)
    let r1 = ffi.with_bytes_slice(b1, |p, n| {
        let v0 = unsafe { p.read() as Int }
        n * 10 + v0
    })
    assert(r1 == 62)

    // 2. Still-live local Bytes + closure capturing Text, Bytes, List[Int], List[Text]
    var b2 = Bytes.with_capacity(8)
    b2.push(7u8)
    let cap_txt = "hello_" ++ r1.to_s()
    var cap_bytes = Bytes.with_capacity(8)
    cap_bytes.push(3u8)
    cap_bytes.push(4u8)
    let cap_nums List[Int] = [10, 20, 30]
    let cap_strs List[Text] = ["aa_" ++ r1.to_s(), "bbb_" ++ r1.to_s()]
    // Capture both still-live (`cap_txt`, `cap_nums`) and last-use (`cap_bytes`, `cap_strs`) values.
    let r2 = ffi.with_bytes_slice(b2, |p, n| {
        let v0 = unsafe { p.read() as Int }
        v0 + n + cap_txt.len() + cap_bytes.len() + len(cap_nums) + len(cap_strs) + cap_strs[0].len()
    })
    assert(r2 == 7 + 1 + 8 + 2 + 3 + 2 + 5)
    assert(b2.len() == 1)
    assert(cap_txt == "hello_62")
    assert(len(cap_nums) == 3)

    // 3. Fresh temp Bytes + borrowed param Bytes + with_text_cstr + with_list_i64_slice
    let r3 = ffi.with_bytes_slice(Bytes.with_capacity(4), |p, n| {
        discard p
        n + 5
    })
    assert(r3 == 5)
    assert(borrowed_bytes_view(b2) == 107)

    let s = "pivot_" ++ r1.to_s()
    let r4 = ffi.with_text_cstr(s, |p, n| {
        let c0 = unsafe { p.read() as Int }
        n * 1000 + c0
    })
    assert(r4 == 8 * 1000 + 112)
    assert(s == "pivot_62")

    let xs List[Int64] = [11i64, 22i64, 33i64]
    let r5 = ffi.with_list_i64_slice(xs, |p, n| {
        let x0 = unsafe { p.read() as Int }
        n * 100 + x0
    })
    assert(r5 == 311)

    // 4. Closure returning a fresh Bytes through with_bytes_slice (and discarded/used)
    let copy_b = ffi.with_bytes_slice(b2, |p, n| {
        let cap = if n >= 0 { n + 1 } else { 1 }
        var out = Bytes.with_capacity(cap)
        out.push(unsafe { p.read() })
        out.push(99u8)
        out
    })
    assert(copy_b.len() == 2)
    assert(copy_b[0] == 7u8 && copy_b[1] == 99u8)
}

@test
fn test_def175_returned_nested_and_spawned_closures() {
    let f = make_tagged_adder("tag_" ++ 7.to_s(), 10)
    assert(f(5) == 5 + 10 + 5)
    assert(f(8) == 5 + 10 + 8)

    // Nested closure capturing another closure
    let outer = |y Int| { f(y) * 2 }
    assert(outer(3) == (5 + 10 + 3) * 2)

    // Mutable scalar `var` captured & mutated by closure (`Cell[Int]` Perceus RC)
    var count = 0
    let bump = || {
        count += 3
        count
    }
    assert(bump() == 3)
    assert(bump() == 6)
    assert(count == 6)

    // Higher-order call passing fresh Text temp to closure parameter (`uses_borrowed_cow_params`)
    let h = apply_text_fn(|t Text| { t.len() + 1 }, "abc_" ++ 99.to_s())
    assert(h == 7)

    // Spawned thread closure capturing AtomicInt + Text (marked shared via `clo->rc_mask`)
    let acc = AtomicInt.new(0)
    let msg = "worker_" ++ 42.to_s()
    let th = sync.thread_start(|| {
        discard acc.fetch_add(msg.len(), sync.ORDER_SEQ_CST)
        1
    })
    assert(th.join() == 1)
    assert(acc.load(sync.ORDER_SEQ_CST) == 9)
    assert(msg == "worker_42")
}

@test
fn test_def175_extern_c_wrappers_and_raw_ptr_escape_live_zero() {
    // 1. Fresh temporary Text passed to `extern "C"` wrapper (`rt_ctrl`/`set_env_ro_cstr` pattern)
    var i = 0
    var sum = 0
    while i < 8 {
        sum += c_strlen_owned(fmt_temp_text(1000 + i))
        i += 1
    }
    assert(sum == 8 * 11)

    // 2. Borrowed List[Text] element passed to `extern "C"` wrapper (`kova_dlopen` pattern)
    let paths List[Text] = ["lib_a_" ++ sum.to_s(), "lib_bb_" ++ sum.to_s()]
    var plen = 0
    var j = 0
    while j < len(paths) {
        plen += c_strlen_owned(paths[j])
        j += 1
    }
    assert(plen == 8 + 9)

    // 3. Fresh Bytes pair passed to `extern "C"` memcmp wrapper
    var ba = Bytes.with_capacity(4)
    ba.push(1u8)
    ba.push(2u8)
    var bb = Bytes.with_capacity(4)
    bb.push(1u8)
    bb.push(2u8)
    assert(c_bytes_eq_owned(ba, bb))

    // 4. Local Bytes passed to raw-ptr-escaping wrapper (`store_and_ret_bytes`):
    //    MUST stay alive across subsequent `slot` read (no UAF) AND drop cleanly on exit (`live=0`)!
    var local_b = Bytes.with_capacity(8)
    local_b.push(77u8)
    var slot_buf = Bytes.filled(8, 0u8)
    let mp = unsafe { (slot_buf.as_ptr() as Int) as MutPtr[Int] }
    let p = store_and_ret_bytes(local_b, mp)
    let read_back = unsafe { (mp.read() as Ptr[UInt8]).read() as Int }
    let direct = unsafe { p.read() as Int }
    assert(read_back == 77 && direct == 77)
}
"#;
    fs::write(&src_path, src).expect("write def175_test.taut");

    for (backend, opt) in [
        ("kova", "O0"),
        ("kova", "O2"),
        ("jit", "O0"),
        ("aot", "O0"),
    ] {
        let mut cmd = Command::new(taut_bin());
        cmd.current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CHECK_LEAKS", "1")
            .arg("test")
            .arg(&src_path)
            .arg("--backend")
            .arg(backend);
        if backend != "jit" {
            cmd.arg("--opt").arg(opt);
        }
        let out = cmd.output().expect("run taut test for DEF-175");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-175 failed on backend={backend} opt={opt}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("3 passed; 0 failed"),
            "DEF-175 expected 3 passed on backend={backend} opt={opt}:\n{stdout}"
        );
        for line in stdout.lines().filter(|l| l.contains("test test_def175_")) {
            assert!(
                line.contains("live=0"),
                "DEF-175 leak detected on backend={backend} opt={opt}: {line}"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
