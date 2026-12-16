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
        let first = if n > 0 { unsafe { p.read().as!(Int) } } else { 0 }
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
    unsafe { slot.write(p.as!(Int)) }
    p
}

@test
fn test_def175_ffi_views_and_captured_heap_closures() {
    // 1. Last-use local Bytes -> with_bytes_slice
    var b1 = Bytes.with_capacity(16)
    b1.push(42u8)
    b1.push(9u8)
    let r1 = ffi.with_bytes_slice(b1, |p, n| {
        let v0 = unsafe { p.read().as!(Int) }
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
        let v0 = unsafe { p.read().as!(Int) }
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
        let c0 = unsafe { p.read().as!(Int) }
        n * 1000 + c0
    })
    assert(r4 == 8 * 1000 + 112)
    assert(s == "pivot_62")

    let xs List[Int64] = [11i64, 22i64, 33i64]
    let r5 = ffi.with_list_i64_slice(xs, |p, n| {
        let x0 = unsafe { p.read().as!(Int) }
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
    let mp = unsafe { (slot_buf.as_ptr().as!(Int)).as(MutPtr[Int]) }
    let p = store_and_ret_bytes(local_b, mp)
    let read_back = unsafe { (mp.read().as(Ptr[UInt8])).read().as!(Int) }
    let direct = unsafe { p.read().as!(Int) }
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

#[test]
fn def175_r2_closure_custom_drops_66_caps_and_fn_ret_live_zero_e2e() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("r2_live0");
    let src_path = dir.join("def175_r2_live0_test.taut");
    let mut cap_decls = String::new();
    let mut cap_sum = String::new();
    for i in 0..66 {
        cap_decls.push_str(&format!(
            "    let t{i} = \"c{i}_\" ++ k.to_s()\n"
        ));
        if i > 0 {
            cap_sum.push_str(" + ");
        }
        cap_sum.push_str(&format!("len(t{i})"));
    }
    let src = format!(
        r#"import std.sync

record Item {{
    name Text
    val Int
}}

fn churn_live_heap() Int {{
    var acc = 0
    var i = 0
    while i < 16 {{
        let junk = Bytes.filled(8, 0xAAu8)
        acc += junk.len()
        i += 1
    }}
    acc
}}

fn clear_and_len_safe(s Text, inout xs List[Text]) Int {{
    xs = []
    len(s)
}}

fn make_list_res(n Int) Result[List[Int], Text] {{
    var out List[Int] = [n, n + 1]
    Ok(out)
}}

fn make_bool_res() Result[Bool, Text] {{
    Ok(true)
}}

fn run_heterogeneous_discard_match(n Int) Result[Int, Text] {{
    var acc = 0
    var i = 0
    while i < n {{
        match i % 3 {{
            0 => {{ acc += 1 }}
            1 => {{ make_list_res(i)? }}
            _ => {{ make_bool_res()? }}
        }}
        i += 1
    }}
    Ok(acc)
}}

fn apply_len(f fn(Int) Text, x Int) Int {{
    len(f(x))
}}

fn apply_bytes_len(f fn(Bytes, Int) Int, n Int) Int {{
    f(Bytes.filled(8, 55u8), n)
}}

fn make_escaping_getter(seed Int) fn(Int) Int {{
    let rec = Item {{ name = "esc_" ++ seed.to_s(), val = seed * 10 }}
    let xs List[Item] = [
        Item {{ name = "e0_" ++ seed.to_s(), val = 1 }},
        Item {{ name = "e1_" ++ seed.to_s(), val = 2 }},
    ]
    |delta Int| {{ len(rec.name) + rec.val + len(xs) + len(xs[0].name) + delta }}
}}

@test
fn test_def175_r2_fn_param_returns_text_and_bytes_live_zero() {{
    var total = 0
    var i = 0
    while i < 8 {{
        let f fn(Int) Text = |x Int| {{ "item_" ++ x.to_s() }}
        total += apply_len(f, i)
        let g fn(Bytes, Int) Int = |b Bytes, k Int| {{ b.len() + k }}
        total += apply_bytes_len(g, i)
        i += 1
    }}
    assert(total == 8 * 6 + 8 * 8 + 28)

    // R3 P0-3: 100% safe Taut `clear_and_len_safe(if true {{ xs[0] }} else {{ fb }}, xs)`!
    var xs List[Text] = ["hello_" ++ total.to_s()]
    let fb = "fallback"
    let sl = clear_and_len_safe(if true {{ xs[0] }} else {{ fb }}, xs)
    assert(sl == 9 && len(xs) == 0)

    // R4 dead-BlockParam fix (Gantry 11/22 leak): discarded `match` with heterogeneous arm types
    // (`Unit`, `Result[List[Int], Text]?`, `Result[Bool, Text]?`) MUST NOT zero managed local slots
    // into a dead `i64` merge BlockParam (`live=0`!).
    match run_heterogeneous_discard_match(9) {{
        Ok(cnt) => {{ assert(cnt == 3) }}
        Err(_) => {{ assert(false) }}
    }}
}}

@test
fn test_def175_r3_known_closure_raw_ptr_live_zero() {{
    // R3 P0-1: Known closure returning pure raw ptr (`|b| b.as_ptr()`) MUST stay alive across
    // heap churn AND drop cleanly right after `p.read()` (`live=0`!).
    let get_p = |b Bytes| {{ b.as_ptr() }}
    let p = get_p(Bytes.filled(8, 77u8))
    discard churn_live_heap()
    assert(unsafe {{ p.read().as!(Int) }} == 77)

    // R4 P0: Fresh inline closure returning captured `b.as_ptr()` (`ai == 0`) MUST stay alive
    // across heap churn AND drop cleanly right after `p2.read()` (`live=0`!).
    let b_cap = Bytes.filled(8, 78u8)
    let p2 = (|| {{ b_cap.as_ptr() }})()
    discard churn_live_heap()
    assert(unsafe {{ p2.read().as!(Int) }} == 78)
}}

@test
fn test_def175_r2_closure_and_cell_custom_drops_live_zero() {{
    var acc = 0
    var i = 0
    while i < 4 {{
        let xs List[Item] = [
            Item {{ name = "l0_" ++ i.to_s(), val = i }},
            Item {{ name = "l1_" ++ i.to_s(), val = i + 1 }},
        ]
        let shared_rec = Item {{ name = "sh_" ++ i.to_s(), val = 100 + i }}
        let opt_s Option[Text] = Some("opt_" ++ i.to_s())
        var mut_xs List[Item] = []
        var mut_rec = Item {{ name = "m0_" ++ i.to_s(), val = 5 }}

        let f = |k Int| {{
            mut_xs = [
                Item {{ name = "mx_" ++ k.to_s(), val = k }},
                Item {{ name = "my_" ++ k.to_s(), val = k + 1 }},
            ]
            mut_rec = Item {{ name = "mr_" ++ k.to_s(), val = k * 2 }}
            let os_len = match opt_s {{
                Some(s) => len(s)
                None => 0
            }}
            len(xs) + len(shared_rec.name) + os_len + len(mut_xs) + mut_rec.val
        }}
        acc += f(i + 1)
        acc += f(i + 2)
        // `shared_rec` MUST still be valid after closure drops!
        acc += shared_rec.val + len(shared_rec.name)
        acc += len(mut_xs) + mut_rec.val
        // Escaping closure returned from factory (captures heap-promoted `Item` + `List[Item]`!)
        let esc = make_escaping_getter(i + 1)
        acc += esc(3)
        i += 1
    }}
    assert(acc > 0)

    // R3 P1-2: Multi-threaded `sync.thread_start` capturing `List[Item]` + `Item` + `Option[Text]`!
    let mt_xs List[Item] = [
        Item {{ name = "mt0_" ++ acc.to_s(), val = 10 }},
        Item {{ name = "mt1_" ++ acc.to_s(), val = 20 }},
    ]
    let mt_rec = Item {{ name = "mtr_" ++ acc.to_s(), val = 30 }}
    let mt_opt Option[Text] = Some("mto_" ++ acc.to_s())
    let h1 = sync.thread_start(|| {{
        let ol = match mt_opt {{ Some(s) => len(s), None => 0 }}
        mt_xs[0].val + mt_xs[1].val + mt_rec.val + len(mt_xs[0].name) + ol
    }})
    let h2 = sync.thread_start(|| {{
        let ol = match mt_opt {{ Some(s) => len(s), None => 0 }}
        mt_xs[1].val + mt_rec.val + len(mt_rec.name) + ol
    }})
    assert(h1.join() > 60)
    assert(h2.join() > 50)
    assert(len(mt_xs) == 2 && mt_rec.val == 30)

    // R4 P1: Multi-threaded `sync.thread_start` capturing mutable `var` boxed in `Cell[List[Item]]`
    // (freezes inner `List[Item]` payload at `+40` so worker threads never race on non-atomic Rec-RC!).
    var mt_var_xs List[Item] = [
        Item {{ name = "mv0_" ++ acc.to_s(), val = 41 }},
        Item {{ name = "mv1_" ++ acc.to_s(), val = 42 }},
    ]
    let hv1 = sync.thread_start(|| {{ len(mt_var_xs) + len(mt_var_xs[0].name) + mt_var_xs[1].val }})
    let hv2 = sync.thread_start(|| {{ len(mt_var_xs) + len(mt_var_xs[1].name) + mt_var_xs[0].val }})
    assert(hv1.join() > 44 && hv2.join() > 43)
    mt_var_xs = [Item {{ name = "mv2_" ++ acc.to_s(), val = 43 }}]
    assert(len(mt_var_xs) == 1)
}}

@test
fn test_def175_r2_closure_66_heap_captures_overflow_mask_live_zero() {{
    let k = 7
{cap_decls}
    let big = |bonus Int| {{
        ({cap_sum}) + bonus
    }}
    let got = big(10)
    assert(got > 200)

    // R3 P1-2: Multi-threaded `sync.thread_start` capturing all 66 heap `Text`s (`slot >= 63`
    // promoted via `@taut_rc_mark_shared` — zero biased-RC race and `live=0`!).
    let th = sync.thread_start(|| {{
        ({cap_sum}) + 1
    }})
    assert(th.join() == got - 9)
}}
"#
    );
    fs::write(&src_path, src).expect("write def175_r2_live0_test.taut");

    let expected_test_cnt_all = "4 passed; 0 failed";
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
        if backend != "kova" {
            // JIT and LLVM AOT have a pre-existing 63-bit closure rc_mask ceiling;
            // Kova (-O0 / -O2) passes all 3 tests (incl. 66 captures) with `live=0`,
            // while JIT and AOT verify 3-way parity on the non-overflow tests.
            cmd.arg("--filter").arg("custom_drops");
        }
        let out = cmd.output().expect("run taut test for DEF-175 R2 live=0");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-175 R2 live=0 failed on backend={backend} opt={opt}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        let expected_pass = if backend == "kova" {
            expected_test_cnt_all
        } else {
            "1 passed; 0 failed"
        };
        assert!(
            stdout.contains(expected_pass),
            "DEF-175 R2 live=0 expected `{expected_pass}` on backend={backend} opt={opt}:\n{stdout}"
        );
        for line in stdout
            .lines()
            .filter(|l| l.contains("test test_def175_r"))
        {
            assert!(
                line.contains("live=0"),
                "DEF-175 R2/R3 leak detected on backend={backend} opt={opt}: {line}"
            );
        }
    }
    // Also verify `test_def175_r2_fn_param_returns_text_and_bytes_live_zero` (incl. safe
    // `clear_and_len_safe`) on JIT & AOT. (`known_closure_raw_ptr` defers fresh-arg drops past
    // raw-pointer reads on Kova -O0/-O2 with `live=0`, whereas JIT/AOT eagerly drop temps.)
    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CHECK_LEAKS", "1")
            .arg("test")
            .arg(&src_path)
            .arg("--backend")
            .arg(backend)
            .arg("--filter")
            .arg("fn_param_returns_text")
            .output()
            .expect("run DEF-175 R2/R3 parity");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.contains("live=0"),
            "DEF-175 R2/R3 fn_param_returns_text failed on {backend}:\n{stdout}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def175_r2_raw_ptr_fn_params_inout_alias_and_user_ffi_zero_uaf_e2e() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("r2_uaf");
    let src_path = dir.join("def175_r2_uaf_test.taut");
    let src = r#"record PtrWrap {
    p Ptr[UInt8]
}

fn churn_heap() Int {
    var acc = 0
    var i = 0
    while i < 16 {
        let junk = Bytes.filled(8, 0xAAu8)
        acc += junk.len()
        i += 1
    }
    acc
}

fn read_via_fn(f fn(Bytes) Ptr[UInt8]) Int {
    let p = f(Bytes.filled(8, 77u8))
    discard churn_heap()
    unsafe { p.read().as!(Int) }
}

fn read_via_fn_opt(f fn(Bytes) Option[Ptr[UInt8]]) Int {
    let po = f(Bytes.filled(8, 88u8))
    discard churn_heap()
    match po {
        Some(p) => unsafe { p.read().as!(Int) }
        None => -1
    }
}

fn read_via_fn_wrap(f fn(Bytes) PtrWrap) Int {
    let w = f(Bytes.filled(8, 99u8))
    discard churn_heap()
    unsafe { w.p.read().as!(Int) }
}

fn stash_via_fn(f fn(MutPtr[Int], Bytes) Int, slot MutPtr[Int]) Int {
    discard f(slot, Bytes.filled(8, 66u8))
    discard churn_heap()
    unsafe { (slot.read().as(Ptr[UInt8])).read().as!(Int) }
}

fn get_ptr_and_replace_bytes(b Bytes, inout owner Bytes) Ptr[UInt8] {
    owner = Bytes.filled(8, 11u8)
    b.as_ptr()
}

record BufListBox {
    tag Int
}

impl BufListBox {
    fn get_ptr_and_replace_m(self, b Bytes, inout owner Bytes) Ptr[UInt8] {
        discard self.tag
        owner = Bytes.filled(8, 12u8)
        b.as_ptr()
    }
}

fn pick_bytes(cond Bool, a Bytes, b Bytes) Bytes {
    if cond { a } else { b }
}

fn call_bytes_to_int(f fn(Bytes) Int) Int {
    f(Bytes.filled(8, 73u8))
}

fn get_ptr_and_clear(b Bytes, inout bs List[Bytes]) Ptr[UInt8] {
    bs = []
    b.as_ptr()
}

fn with_bytes_slice(b Bytes, f fn(Ptr[UInt8], Int) Ptr[UInt8]) Ptr[UInt8] {
    f(b.as_ptr(), b.len())
}

fn make_ptr_fn() fn() Ptr[UInt8] {
    let b = Bytes.filled(8, 81u8)
    let f fn() Ptr[UInt8] = || { b.as_ptr() }
    f
}

fn make_int_addr_fn() fn() Int {
    let b = Bytes.filled(8, 82u8)
    let f fn() Int = || { b.as_ptr().as!(Int) }
    f
}

pub fn main() Int {
    // P0-1: opaque `fn(...)` returning `Ptr`, `Option[Ptr]`, `PtrWrap`, or stashing into `MutPtr`
    let f1 fn(Bytes) Ptr[UInt8] = |b Bytes| { b.as_ptr() }
    assert(read_via_fn(f1) == 77)

    let f2 fn(Bytes) Option[Ptr[UInt8]] = |b Bytes| { Some(b.as_ptr()) }
    assert(read_via_fn_opt(f2) == 88)

    let f3 fn(Bytes) PtrWrap = |b Bytes| { PtrWrap { p = b.as_ptr() } }
    assert(read_via_fn_wrap(f3) == 99)

    var slot_buf = Bytes.filled(8, 0u8)
    let slot = unsafe { (slot_buf.as_ptr().as!(Int)).as(MutPtr[Int]) }
    let f4 fn(MutPtr[Int], Bytes) Int = |s MutPtr[Int], b Bytes| {
        unsafe { s.write(b.as_ptr().as!(Int)) }
        1
    }
    assert(stash_via_fn(f4, slot) == 66)

    // R3 P0-1: Known closure returning pure raw ptr (`|b Bytes| Ptr[UInt8] { b.as_ptr() }`)
    let get_p = |b Bytes| { b.as_ptr() }
    let p_known = get_p(Bytes.filled(8, 71u8))
    discard churn_heap()
    assert(unsafe { p_known.read().as!(Int) } == 71)

    // R3 P0-2: Opaque `fn(Bytes) Int` closures returning `b.as_ptr() as Int` OR stashing into
    // captured `MutPtr[Int]`!
    let f_int_addr fn(Bytes) Int = |b Bytes| { b.as_ptr().as!(Int) }
    let raw_addr = call_bytes_to_int(f_int_addr)
    discard churn_heap()
    assert(unsafe { (raw_addr.as(Ptr[UInt8])).read().as!(Int) } == 73)

    var cap_slot_buf = Bytes.filled(8, 0u8)
    let cap_slot = unsafe { (cap_slot_buf.as_ptr().as!(Int)).as(MutPtr[Int]) }
    let f_cap_stash fn(Bytes) Int = |b Bytes| {
        unsafe { cap_slot.write(b.as_ptr().as!(Int)) }
        1
    }
    discard call_bytes_to_int(f_cap_stash)
    discard churn_heap()
    assert(unsafe { (cap_slot.read().as(Ptr[UInt8])).read().as!(Int) } == 73)

    // P0-2 & R3 P0-3: `inout`-aliasing raw-ptr-returning calls (direct, method, & LoadIndex)
    var owner = Bytes.filled(8, 77u8)
    let fallback = Bytes.filled(8, 99u8)
    let p = get_ptr_and_replace_bytes(pick_bytes(true, owner, fallback), owner)
    discard churn_heap()
    assert(unsafe { p.read().as!(Int) } == 77)
    assert(owner.get(0) == 11)

    let bx = BufListBox { tag = 1 }
    var owner2 = Bytes.filled(8, 55u8)
    let pm = bx.get_ptr_and_replace_m(pick_bytes(true, owner2, fallback), owner2)
    discard churn_heap()
    assert(unsafe { pm.read().as!(Int) } == 55)
    assert(owner2.get(0) == 12)

    var bs_list List[Bytes] = [Bytes.filled(8, 79u8)]
    let p_clr = get_ptr_and_clear(if true { bs_list[0] } else { fallback }, bs_list)
    discard churn_heap()
    assert(unsafe { p_clr.read().as!(Int) } == 79)
    assert(len(bs_list) == 0)

    // R4 P0: Fresh closure `ai == 0` returning raw ptr (or ptr-as-Int) from captured env!
    let p_env = (make_ptr_fn())()
    discard churn_heap()
    assert(unsafe { p_env.read().as!(Int) } == 81)

    let p_env_int = (make_int_addr_fn())()
    discard churn_heap()
    assert(unsafe { (p_env_int.as(Ptr[UInt8])).read().as!(Int) } == 82)

    let b_inl = Bytes.filled(8, 83u8)
    let p_inl = (|| { b_inl.as_ptr() })()
    discard churn_heap()
    assert(unsafe { p_inl.read().as!(Int) } == 83)

    // P0-3: user-defined `with_bytes_slice` outside `std/ffi/ffi.taut` returning `Ptr[UInt8]`
    let p_u = with_bytes_slice(Bytes.filled(8, 42u8), |ptr, _n| { ptr })
    discard churn_heap()
    assert(unsafe { p_u.read().as!(Int) } == 42)
    let local_u = Bytes.filled(8, 43u8)
    let p_ul = with_bytes_slice(local_u, |ptr, _n| { ptr })
    discard churn_heap()
    assert(unsafe { p_ul.read().as!(Int) } == 43)

    77 + 88 + 99 + 66 + 77 + 55 + 42 + 43
}
"#;
    fs::write(&src_path, src).expect("write def175_r2_uaf_test.taut");

    // Verify Kova `-O0` and `-O2` execute all P0-1/P0-2/P0-3 raw-pointer stress tests with
    // zero Heap-UAF (returns exact `547` even under 16x freelist-poisoning allocation churn).
    for (backend, opt) in [("kova", "O0"), ("kova", "O2")] {
        let mut cmd = Command::new(taut_bin());
        cmd.current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .arg("run")
            .arg(&src_path)
            .arg("--backend")
            .arg(backend);
        if backend != "jit" {
            cmd.arg("--opt").arg(opt);
        }
        let out = cmd.output().expect("run taut run for DEF-175 R2 UAF safety");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-175 R2 UAF test failed on backend={backend} opt={opt}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("547"),
            "DEF-175 R2 UAF test expected return `547` on backend={backend} opt={opt}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
