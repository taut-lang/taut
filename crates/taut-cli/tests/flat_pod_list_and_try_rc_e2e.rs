//! End-to-end regression suite for PR #236:
//! 1. Flat-struct `List[PodRecord]` (`TAG_LIST_FLAT_POD`, small 3B, padded 12B non-8B-aligned,
//!    and 24B multi-word POD records): `.push()`, `.pop()`, `discard .pop()`, `.clear()`,
//!    `.extend()`, `.slice()`, empty-shared CoW clone, shared-list pop/clear CoW isolation,
//!    and grow/shrink cycles across LLVM AOT (`live=0`, `-O2`, ASan+UBSan), Cranelift JIT
//!    (`live=0`), and Kova AOT.
//! 2. `?` early-return RC cleanup & nested RMW `inout` move-out safety:
//!    - Stack-promoted mutable unique record with RC fields hitting `?` mid-literal (`live=0`);
//!    - Nested RMW `o.sub.items[0] = may_fail()?` and `xs[0].push(may_fail()?)` preserving
//!      live parent slots on early `?` error exit (zero NULL-slot SIGSEGV / corruption);
//!    - Self-reading nested RMW `o.sub.items[0] = read_outer(o) ++ "_2"` (zero hole observation);
//!    - Loop + `?` early exit holding `List[PodRecord]` + `List[Text]` + nested records (`live=0`);
//!    - Fixed-array literal `[Int; 2]` with RC temp in element 0 + `?` in element 1 (`live=0`);
//!    - Non-exiting nested `inout` path still executes with `mem.cow_count() == 0`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn taut_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_taut"))
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_pr236_{}_{}_{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn kova_available() -> bool {
    Command::new("kova")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
        || std::env::var("HOME")
            .ok()
            .is_some_and(|h| PathBuf::from(h).join(".local/lib/libkova.a").exists())
}

fn run_taut_test(src: &Path, cache: &Path, backend: &str, sanitize: Option<&str>, require_live_zero: bool) {
    let mut cmd = Command::new(taut_bin());
    cmd.env("TAUT_CACHE_DIR", cache)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .env_remove("TAUT_SANITIZE");
    if let Some(san) = sanitize {
        cmd.env("TAUT_SANITIZE", san)
            .env("ASAN_OPTIONS", "detect_leaks=0")
            .env("UBSAN_OPTIONS", "halt_on_error=1:print_stacktrace=1");
    }
    let out = cmd
        .args(["test", src.to_str().unwrap(), "--backend", backend])
        .output()
        .expect("run taut test");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "taut test --backend {backend} (sanitize={sanitize:?}) failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    if require_live_zero {
        assert!(
            stdout.contains("live=0"),
            "expected Perceus live=0 on --backend {backend} (sanitize={sanitize:?}):\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        );
    }
}

fn run_llvm_o2_build_and_exec(src: &Path, dir: &Path, cache: &Path, expected_marker: &str) {
    let bin = dir.join(if cfg!(windows) { "app_o2.exe" } else { "app_o2" });
    let build = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", cache)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .env_remove("TAUT_SANITIZE")
        .args([
            "build",
            src.to_str().unwrap(),
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            bin.to_str().unwrap(),
        ])
        .output()
        .expect("build llvm -O2");
    let b_out = String::from_utf8_lossy(&build.stdout);
    let b_err = String::from_utf8_lossy(&build.stderr);
    assert!(
        build.status.success(),
        "llvm -O2 build failed:\nSTDOUT:\n{b_out}\nSTDERR:\n{b_err}"
    );

    let run = Command::new(&bin).output().expect("exec llvm -O2 bin");
    let r_out = String::from_utf8_lossy(&run.stdout);
    let r_err = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "llvm -O2 exec failed:\nSTDOUT:\n{r_out}\nSTDERR:\n{r_err}"
    );
    assert!(
        r_out.contains(expected_marker),
        "expected {expected_marker} in stdout:\n{r_out}"
    );
}

#[test]
fn flat_pod_list_pop_clear_cow_and_padded_records_all_backends() {
    let dir = fresh_tmp_dir("flat_pod");
    let cache = dir.join("cache");
    let src = dir.join("flat_pod.taut");
    fs::write(
        &src,
        r#"
record SmallPod {
    a UInt8
    b UInt8
    c Bool
}

record PaddedPod {
    a Int32
    b Int32
    flag Bool
}

record WidePod {
    x Int
    y Int
    z Float64
}

record PodHolder {
    frames List[SmallPod]
    pads List[PaddedPod]
    wide List[WidePod]
    labels List[Text]
}

fn check_small_pod_cow_pop_clear() Int {
    // 1. Empty shared List[SmallPod] (3-byte stride, small/zero cap CoW clone)
    var empty List[SmallPod] = []
    let empty_alias = empty
    empty.push(SmallPod { a = 1u8, b = 2u8, c = true })
    assert(empty_alias.len() == 0)
    assert(empty.len() == 1)

    // 2. Shared small-cap List[SmallPod] -> CoW pop, discard pop, clear, extend, slice
    empty.push(SmallPod { a = 3u8, b = 4u8, c = false })
    empty.push(SmallPod { a = 5u8, b = 6u8, c = true })
    let snap = empty
    let popped = empty.pop()
    assert(snap.len() == 3)
    assert(empty.len() == 2)
    let got_a = match popped {
        Some(v) => v.a.as!(Int)
        None => -1
    }
    assert(got_a == 5)
    assert(snap[2].a == 5u8 && snap[2].b == 6u8 && snap[2].c)

    discard empty.pop()
    assert(empty.len() == 1)
    assert(empty[0].a == 1u8 && empty[0].b == 2u8)

    // Shared clear must preserve TAG_LIST_FLAT_POD stride and leave `snap` untouched
    var cleared = snap
    cleared.clear()
    assert(cleared.len() == 0)
    assert(snap.len() == 3)
    assert(snap[1].a == 3u8 && snap[1].b == 4u8)

    // Regrow cleared flat-POD list past initial cap and shrink back down
    var i = 0
    while i < 20 {
        cleared.push(SmallPod { a = (i.as!(UInt8)), b = ((i + 1).as!(UInt8)), c = (i % 2 == 0) })
        i += 1
    }
    assert(cleared.len() == 20)
    assert(cleared[19].a == 19u8 && cleared[19].b == 20u8)

    // Slice + extend on flat-POD list
    let mid = cleared[4..9]
    assert(mid.len() == 5)
    assert(mid[0].a == 4u8 && mid[4].a == 8u8)
    empty.extend(mid)
    assert(empty.len() == 6)
    assert(empty[5].a == 8u8)

    while cleared.len() > 3 {
        discard cleared.pop()
    }
    assert(cleared.len() == 3)
    cleared.clear()
    assert(cleared.len() == 0)

    got_a + (empty[5].a.as!(Int)) + (snap[0].b.as!(Int))
}

fn check_padded_12b_pod_alignment_and_pop_clear() Int {
    // 12-byte padded struct `{Int32, Int32, Bool}`: odd indices sit at 4-byte (not 8-byte) alignment
    var xs List[PaddedPod] = []
    var i = 0
    while i < 16 {
        xs.push(PaddedPod {
            a = (i * 10).as!(Int32),
            b = (i * 100 + 7).as!(Int32),
            flag = (i % 2 == 1),
        })
        i += 1
    }
    // Overwrite odd and even indices directly
    xs[1] = PaddedPod { a = 111i32, b = 222i32, flag = false }
    xs[3] = PaddedPod { a = 333i32, b = 444i32, flag = true }
    let snap = xs
    let p15 = xs.pop()
    let p14 = xs.pop()
    let s15 = match p15 { Some(v) => v.a.as!(Int), None => -1 }
    let s14 = match p14 { Some(v) => v.b.as!(Int), None => -1 }
    assert(s15 == 150)
    assert(s14 == 1407)
    assert(snap.len() == 16 && xs.len() == 14)
    assert(xs[1].a == 111i32 && xs[1].b == 222i32 && !xs[1].flag)
    assert(xs[3].a == 333i32 && xs[3].b == 444i32 && xs[3].flag)
    xs.clear()
    assert(xs.len() == 0 && snap.len() == 16)
    s15 + s14 + (snap[1].a.as!(Int))
}

fn check_holder_wide_and_nested_pods() Int {
    var h = PodHolder {
        frames = [],
        pads = [],
        wide = [],
        labels = ["init"],
    }
    var i = 0
    while i < 8 {
        h.frames.push(SmallPod { a = i.as!(UInt8), b = 99u8, c = true })
        h.pads.push(PaddedPod { a = i.as!(Int32), b = (i + 1).as!(Int32), flag = true })
        h.wide.push(WidePod { x = i, y = i * 2, z = 1.5 })
        h.labels.push("lbl_" ++ i.to_text())
        i += 1
    }
    discard h.frames.pop()
    discard h.pads.pop()
    discard h.wide.pop()
    discard h.labels.pop()
    assert(h.frames.len() == 7 && h.pads.len() == 7 && h.wide.len() == 7 && h.labels.len() == 8)
    h.frames.clear()
    h.pads.clear()
    h.wide.clear()
    h.labels.clear()
    assert(h.frames.len() == 0 && h.pads.len() == 0 && h.wide.len() == 0 && h.labels.len() == 0)
    42
}

@test
fn test_flat_pod_lists() {
    assert(check_small_pod_cow_pop_clear() == 15)
    assert(check_padded_12b_pod_alignment_and_pop_clear() == 1668)
    assert(check_holder_wide_and_nested_pods() == 42)
}

fn main() {
    let r = check_small_pod_cow_pop_clear()
        + check_padded_12b_pod_alignment_and_pop_clear()
        + check_holder_wide_and_nested_pods()
    assert(r == 1725)
    print("FLAT_POD_OK:" ++ r.to_text())
}
"#,
    )
    .unwrap();

    run_taut_test(&src, &cache, "aot", None, true);
    run_taut_test(&src, &cache, "jit", None, true);
    #[cfg(unix)]
    run_taut_test(&src, &cache, "aot", Some("address,undefined"), true);
    if kova_available() {
        run_taut_test(&src, &cache, "kova", None, false);
        #[cfg(unix)]
        run_taut_test(&src, &cache, "kova", Some("address,undefined"), false);
    }
    run_llvm_o2_build_and_exec(&src, &dir, &cache, "FLAT_POD_OK:1725");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn try_early_return_rc_nested_rmw_and_stack_unique_records_all_backends() {
    let dir = fresh_tmp_dir("try_rc");
    let cache = dir.join("cache");
    let src = dir.join("try_rc.taut");
    fs::write(
        &src,
        r#"
import std.mem

record SmallFrame {
    op UInt8
    depth UInt8
    active Bool
}

record StateWithRc {
    name Text
    xs List[Int]
    n Int
}

record Inner {
    items List[Text]
}

record Outer {
    sub Inner
    frames List[SmallFrame]
}

record Pair {
    left List[Int]
    right List[Int]
}

fn may_fail_int(fail Bool) Result[Int, Text] {
    if fail { Err("boom_int") } else { Ok(77) }
}

fn may_fail_text(fail Bool) Result[Text, Text] {
    if fail { Err("boom_text") } else { Ok("updated") }
}

// 1. Stack-promoted mutable unique record with RC fields hitting `?` in a later field
fn make_stack_unique_state(fail Bool) Result[Int, Text] {
    var st = StateWithRc {
        name = "prefix_" ++ "heap_text",
        xs = [10, 20, 30],
        n = may_fail_int(fail)?,
    }
    st.xs.push(st.n)
    Ok(st.xs.len() + st.n)
}

// 2. Nested RMW `o.sub.items[0] = may_fail_text()?` must NOT leave NULL slot on Err
fn update_nested_index(inout o Outer, fail Bool) Result[Int, Text] {
    o.sub.items[0] = may_fail_text(fail)?
    Ok(o.sub.items.len())
}

// 3. List-of-list RMW `xs[0].push(may_fail_text()?)` must NOT leave NULL slot on Err
fn push_nested_list(inout xs List[List[Text]], fail Bool) Result[Int, Text] {
    xs[0].push(may_fail_text(fail)?)
    Ok(xs[0].len())
}

// 4. Self-reading nested RMW `o.sub.items[0] = read_outer(o) ++ "_2"` must NOT observe NULL hole
fn read_outer_first(o Outer) Text {
    o.sub.items[0]
}

fn append_self_read(inout o Outer) {
    o.sub.items[0] = read_outer_first(o) ++ "_2"
}

// 5. Loop + `?` early exit while holding List[SmallFrame] + List[Text] + nested Outer
fn loop_with_try_and_pods(fail_at Int) Result[Int, Text] {
    var o = Outer {
        sub = Inner { items = ["seed"] },
        frames = [],
    }
    var tags List[Text] = []
    var i = 0
    while i < 6 {
        o.frames.push(SmallFrame { op = i.as!(UInt8), depth = (i + 1).as!(UInt8), active = true })
        tags.push("tag_" ++ i.to_text())
        let v = may_fail_int(i == fail_at)?
        o.sub.items.push("v_" ++ v.to_text())
        if i % 2 == 1 {
            discard o.frames.pop()
        }
        i += 1
    }
    Ok(o.frames.len() + tags.len() + o.sub.items.len())
}

// 6. Fixed-array literal `[Int; 2]` with RC temp in element 0 + `?` in element 1
fn fixed_array_try(fail Bool) Result[Int, Text] {
    let arr [Int; 2] = [("tmp_" ++ "text").len(), may_fail_int(fail)?]
    Ok(arr[0] + arr[1])
}

// 7. Non-exiting nested `inout` path STILL achieves 0 CoW clones
@mem.no_cow
fn fast_zero_cow_path(inout o Outer, inout p Pair) Int {
    mem.reset_cow_count()
    o.sub.items[0] = "fast_path"
    mem.swap(p.left, p.right)
    assert(mem.cow_count() == 0)
    p.left[0] + p.right[0]
}

fn run_all() Int {
    // 1. Stack-promoted unique record `?`
    let s_err = make_stack_unique_state(true)
    assert(match s_err { Err(e) => e == "boom_int", Ok(_) => false })
    let s_ok = make_stack_unique_state(false)
    assert(match s_ok { Ok(v) => v == 81, Err(_) => false })

    // 2. Nested RMW field+index `?` error keeps parent intact, then succeeds on Ok
    var o = Outer {
        sub = Inner { items = ["alpha", "beta"] },
        frames = [SmallFrame { op = 1u8, depth = 2u8, active = true }],
    }
    let r_err = update_nested_index(o, true)
    assert(match r_err { Err(e) => e == "boom_text", Ok(_) => false })
    assert(o.sub.items[0] == "alpha" && o.sub.items[1] == "beta")
    let r_ok = update_nested_index(o, false)
    assert(match r_ok { Ok(n) => n == 2, Err(_) => false })
    assert(o.sub.items[0] == "updated")

    // 3. List-of-list RMW `.push(? )` error keeps inner list intact
    var xss List[List[Text]] = [["hello"]]
    let l_err = push_nested_list(xss, true)
    assert(match l_err { Err(e) => e == "boom_text", Ok(_) => false })
    assert(xss[0].len() == 1 && xss[0][0] == "hello")
    let l_ok = push_nested_list(xss, false)
    assert(match l_ok { Ok(n) => n == 2, Err(_) => false })
    assert(xss[0][1] == "updated")

    // 4. Self-reading nested RMW
    append_self_read(o)
    assert(o.sub.items[0] == "updated_2")

    // 5. Loop + `?` early exit with pods & RC lists
    let lp_err = loop_with_try_and_pods(3)
    assert(match lp_err { Err(e) => e == "boom_int", Ok(_) => false })
    let lp_ok = loop_with_try_and_pods(99)
    let lp_val = match lp_ok { Ok(v) => v, Err(_) => -1 }
    assert(lp_val == 16)

    // 6. Fixed-array literal `?`
    let fa_err = fixed_array_try(true)
    assert(match fa_err { Err(e) => e == "boom_int", Ok(_) => false })
    let fa_ok = fixed_array_try(false)
    let fa_val = match fa_ok { Ok(v) => v, Err(_) => -1 }
    assert(fa_val == 85)

    // 7. Non-exiting nested `inout` still 0 CoW
    var p = Pair { left = [10, 20], right = [30, 40] }
    let zc = fast_zero_cow_path(o, p)
    assert(zc == 40)
    assert(o.sub.items[0] == "fast_path")
    assert(p.left[0] == 30 && p.right[0] == 10)

    lp_val + fa_val + zc
}

@test
fn test_try_early_return_and_nested_rmw() {
    assert(run_all() == 141)
}

fn main() {
    let r = run_all()
    assert(r == 141)
    print("TRY_RC_OK:" ++ r.to_text())
}
"#,
    )
    .unwrap();

    run_taut_test(&src, &cache, "aot", None, true);
    run_taut_test(&src, &cache, "jit", None, true);
    #[cfg(unix)]
    run_taut_test(&src, &cache, "aot", Some("address,undefined"), true);
    if kova_available() {
        run_taut_test(&src, &cache, "kova", None, false);
        #[cfg(unix)]
        run_taut_test(&src, &cache, "kova", Some("address,undefined"), false);
    }
    run_llvm_o2_build_and_exec(&src, &dir, &cache, "TRY_RC_OK:141");

    // Static Perceus RC balance & block-termination verifier check (`DEF-04` / `DEF-05`)
    // on emitted LLVM IR + negative fault-injection proofs.
    let ir_out = dir.join("try_rc_verify.ll");
    let emit_ir = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .env("TAUT_VERIFY_LLVM_RC", "1")
        .args([
            "build",
            src.to_str().unwrap(),
            "--backend",
            "llvm",
            "--emit-ir",
            ir_out.to_str().unwrap(),
        ])
        .output()
        .expect("emit try_rc llvm ir");
    assert!(
        emit_ir.status.success(),
        "emit-ir with TAUT_VERIFY_LLVM_RC=1 failed: {}",
        String::from_utf8_lossy(&emit_ir.stderr)
    );
    let ir = fs::read_to_string(&ir_out).expect("read try_rc llvm ir");
    taut_llvm::verify_emitted_llvm_rc_balance(&ir)
        .expect("emitted try-RC LLVM IR must pass static Perceus RC balance verifier");

    // Negative fault injection #1: duplicate `@__tn_rc_dec(i64 %x)` inside an emitted `@taut_fn_*` function.
    let mut in_user_fn = false;
    let mut dec_line_opt: Option<&str> = None;
    let mut ret_line_opt: Option<&str> = None;
    for l in ir.lines() {
        let t = l.trim();
        if t.starts_with("define ") && t.contains("@taut_fn_") {
            in_user_fn = true;
            continue;
        }
        if t == "}" {
            in_user_fn = false;
            continue;
        }
        if in_user_fn {
            if dec_line_opt.is_none()
                && t.starts_with("call void @__tn_rc_dec(i64 %")
                && !t.contains("arg_")
            {
                dec_line_opt = Some(l);
            }
            if ret_line_opt.is_none() && t.starts_with("ret i64 ") {
                ret_line_opt = Some(l);
            }
        }
    }
    let dec_line = dec_line_opt
        .expect("expected at least one @__tn_rc_dec(i64 %...) inside a @taut_fn_* function");
    let poisoned_dup = ir.replacen(dec_line, &format!("{dec_line}\n{dec_line}"), 1);
    assert_ne!(poisoned_dup, ir);
    let dup_err = taut_llvm::verify_emitted_llvm_rc_balance(&poisoned_dup)
        .expect_err("RC verifier MUST reject injected duplicate @__tn_rc_dec");
    assert!(
        dup_err.contains("double-dec"),
        "expected double-dec diagnostic, got: {dup_err}"
    );

    // Negative fault injection #2: post-terminator dead instruction after `ret i64`.
    let ret_line = ret_line_opt.expect("expected at least one `ret i64` inside a @taut_fn_* function");
    let poisoned_term = ir.replacen(
        ret_line,
        &format!("{ret_line}\n  %__injected_dead = add i64 1, 2"),
        1,
    );
    assert_ne!(poisoned_term, ir);
    let term_err = taut_llvm::verify_emitted_llvm_rc_balance(&poisoned_term)
        .expect_err("RC verifier MUST reject injected post-terminator instruction (DEF-05)");
    assert!(
        term_err.contains("post-terminator"),
        "expected post-terminator diagnostic, got: {term_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

fn run_build_and_exec(
    src: &Path,
    dir: &Path,
    cache: &Path,
    backend: &str,
    opt: &str,
    expected_marker: &str,
) {
    let bin_name = format!(
        "app_{}_{}{}",
        backend,
        opt,
        if cfg!(windows) { ".exe" } else { "" }
    );
    let bin = dir.join(bin_name);
    let build = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", cache)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .env_remove("TAUT_SANITIZE")
        .args([
            "build",
            src.to_str().unwrap(),
            "--backend",
            backend,
            "--opt",
            opt,
            "-o",
            bin.to_str().unwrap(),
        ])
        .output()
        .expect("build binary");
    let b_out = String::from_utf8_lossy(&build.stdout);
    let b_err = String::from_utf8_lossy(&build.stderr);
    assert!(
        build.status.success(),
        "{backend} -{opt} build failed:\nSTDOUT:\n{b_out}\nSTDERR:\n{b_err}"
    );
    let run = Command::new(&bin).output().expect("exec binary");
    let r_out = String::from_utf8_lossy(&run.stdout);
    let r_err = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "{backend} -{opt} exec failed:\nSTDOUT:\n{r_out}\nSTDERR:\n{r_err}"
    );
    assert!(
        r_out.contains(expected_marker),
        "{backend} -{opt} expected {expected_marker} in stdout:\n{r_out}"
    );
}

#[test]
fn text_relational_comparisons_lexicographical_four_way_parity() {
    let dir = fresh_tmp_dir("text_cmp");
    let cache = dir.join("cache");
    let src = dir.join("text_cmp.taut");
    fs::write(
        &src,
        r#"
record NamedFile {
    name Text
}

fn cmp_all(a Text, b Text) Int {
    var bits = 0
    if a < b { bits += 1 }
    if a <= b { bits += 2 }
    if a > b { bits += 4 }
    if a >= b { bits += 8 }
    if a == b { bits += 16 }
    if a != b { bits += 32 }
    bits
}

fn diamond_cmp(flag Bool, a Text, b Text) Bool {
    if flag { a > b } else { a < b }
}

fn run_checks() Int {
    // 1. Static literals in BOTH declaration orders (catches raw pointer address comparison!)
    let y = "init_order.go"
    let x = "main.go"
    assert(x > y)
    assert(x >= y)
    assert(!(x < y))
    assert(!(x <= y))
    assert(y < x)
    assert(y <= x)
    assert(!(y > x))
    assert(!(y >= x))

    let a = "main.go"
    let b = "init_order.go"
    assert(a > b)
    assert(b < a)
    assert(cmp_all(y, x) == 1 + 2 + 32)
    assert(cmp_all(x, y) == 4 + 8 + 32)

    // 2. Heap-allocated runtime Text strings
    let hx = "main" ++ ".go"
    let hy = "init_" ++ "order.go"
    assert(hx > hy && hy < hx)
    assert(hx >= hy && hy <= hx)

    // 3. Equal distinct heap allocations
    let eq1 = "abc" ++ "def"
    let eq2 = "ab" ++ "cdef"
    assert(cmp_all(eq1, eq2) == 2 + 8 + 16)

    // 4. Prefix & empty comparisons
    assert("" < "a")
    assert("" <= "")
    assert("" >= "")
    assert(!("" < ""))
    assert(!("" > ""))
    assert("a" < "ab")
    assert("a" <= "ab")
    assert("ab" > "a")
    assert("ab" >= "a")

    // 5. Non-ASCII UTF-8 bytes (>= 0x80) must compare unsigned ('z' = 0x7A < 0xC3)
    let ascii_z = "z"
    let utf8_e = "é"
    assert(ascii_z < utf8_e)
    assert(utf8_e > ascii_z)

    // 6. Diamond-select control flow (exercises Kova ssa_opt diamond guard)
    assert(diamond_cmp(true, x, y))
    assert(!diamond_cmp(false, x, y))
    assert(diamond_cmp(false, y, x))

    // 7. Record fields and List[Text] elements
    let f1 = NamedFile { name = "alpha.go" }
    let f2 = NamedFile { name = "zeta.go" }
    assert(f1.name < f2.name && f2.name > f1.name)
    let files = ["z.go", "a.go", "m.go"]
    assert(files[1] < files[2] && files[2] < files[0])

    77
}

@test
fn test_text_relational_comparisons() {
    assert(run_checks() == 77)
}

fn main() {
    let r = run_checks()
    assert(r == 77)
    print("TEXT_CMP_OK:" ++ r.to_text())
}
"#,
    )
    .unwrap();

    run_taut_test(&src, &cache, "aot", None, true);
    run_taut_test(&src, &cache, "jit", None, true);
    run_taut_test(&src, &cache, "mir", None, false);
    if kova_available() {
        let kir_out = dir.join("text_cmp.kir");
        let emit_kir = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .env("TAUT_NO_CACHE", "1")
            .env("TAUT_NO_DISK_CACHE", "1")
            .args([
                "build",
                src.to_str().unwrap(),
                "--backend",
                "kova",
                "--emit-kir",
                kir_out.to_str().unwrap(),
            ])
            .output()
            .expect("emit text_cmp kova kir");
        assert!(
            emit_kir.status.success(),
            "emit-kir failed: {}",
            String::from_utf8_lossy(&emit_kir.stderr)
        );
        let kir = fs::read_to_string(&kir_out).expect("read text_cmp kir");
        assert!(
            kir.contains("@kova_taut_text_cmp("),
            "VerifiedHir.text_cmp_nodes must drive direct @kova_taut_text_cmp calls in Kova KIR"
        );
        assert!(
            !kir.contains("@kova_taut_ptr_cmp("),
            "typed Text comparisons resolved via VerifiedHir must NOT fall back to @kova_taut_ptr_cmp"
        );
        run_taut_test(&src, &cache, "kova", None, false);
        run_build_and_exec(&src, &dir, &cache, "kova", "O3", "TEXT_CMP_OK:77");
    }
    run_build_and_exec(&src, &dir, &cache, "llvm", "O3", "TEXT_CMP_OK:77");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn llvm_o3_tuple_tbaa_no_miscompile_all_backends() {
    let dir = fresh_tmp_dir("tuple_tbaa_o3");
    let cache = dir.join("cache");
    let src = dir.join("tuple_tbaa.taut");
    fs::write(
        &src,
        r#"
fn sat_bounds(is_16 Bool, is_signed Bool) (Int, Int) {
    if is_16 {
        if is_signed { (-32768, 32767) } else { (0, 65535) }
    } else {
        if is_signed { (-128, 127) } else { (0, 255) }
    }
}

fn clip_lane(v Int, is_16 Bool, is_signed Bool) Int {
    let bounds = sat_bounds(is_16, is_signed)
    let min_v = bounds.0
    let max_v = bounds.1
    if v < min_v { min_v } else if v > max_v { max_v } else { v }
}

fn clip_inline_tuple(v Int, is_16 Bool, is_signed Bool) Int {
    let (min_v, max_v) = if is_16 {
        if is_signed { (-32768, 32767) } else { (0, 65535) }
    } else {
        if is_signed { (-128, 127) } else { (0, 255) }
    }
    if v < min_v { min_v } else if v > max_v { max_v } else { v }
}

fn make_rc_tuple(k Int) (Text, Int) {
    if k % 2 == 0 {
        ("even_" ++ k.to_text(), 65535)
    } else {
        ("odd_" ++ k.to_text(), 32767)
    }
}

fn run_checks() Int {
    var sum = 0
    var i = 0
    while i < 8 {
        let is_16 = (i % 2) == 0
        let is_signed = ((i / 2) % 2) == 0
        let a = clip_lane(100000, is_16, is_signed)
        let b = clip_inline_tuple(100000, is_16, is_signed)
        assert(a == b)
        let lo_a = clip_lane(-100000, is_16, is_signed)
        let lo_b = clip_inline_tuple(-100000, is_16, is_signed)
        assert(lo_a == lo_b)
        if is_16 && !is_signed {
            assert(a == 65535 && b == 65535 && lo_a == 0 && lo_b == 0)
        } else if is_16 && is_signed {
            assert(a == 32767 && b == 32767 && lo_a == -32768 && lo_b == -32768)
        } else if !is_16 && !is_signed {
            assert(a == 255 && b == 255 && lo_a == 0 && lo_b == 0)
        } else {
            assert(a == 127 && b == 127 && lo_a == -128 && lo_b == -128)
        }
        let (lbl, hi) = make_rc_tuple(i)
        assert(lbl.len() >= 5)
        sum += a + hi
        i += 1
    }
    sum
}

@test
fn test_tuple_tbaa_o3() {
    let r = run_checks()
    assert(r == 590576)
}

fn main() {
    let r = run_checks()
    assert(r == 590576)
    print("TUPLE_TBAA_OK:" ++ r.to_text())
}
"#,
    )
    .unwrap();

    // Verify LLVM IR for tuple construction uses `@__tn_slot_set_prim` (!tbaa !10), NOT `@__tn_list_set_prim_unchecked` (!tbaa !16)
    let ir_out = dir.join("tuple_tbaa.ll");
    let emit_ir = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .args([
            "build",
            src.to_str().unwrap(),
            "--backend",
            "llvm",
            "--emit-ir",
            ir_out.to_str().unwrap(),
        ])
        .output()
        .expect("emit llvm ir");
    assert!(
        emit_ir.status.success(),
        "emit-ir failed: {}",
        String::from_utf8_lossy(&emit_ir.stderr)
    );
    let ir = fs::read_to_string(&ir_out).expect("read emitted ir");
    assert!(
        ir.contains("call void @__tn_slot_set_prim("),
        "expected @__tn_slot_set_prim for tuple construction in LLVM IR"
    );
    assert!(
        !ir.contains("call void @__tn_list_set_prim_unchecked("),
        "tuple-only program must NEVER emit @__tn_list_set_prim_unchecked (!tbaa !16 vs !10 mismatch)"
    );
    taut_llvm::verify_runtime_helpers_tbaa_soundness()
        .expect("embedded LLVM runtime IR helpers must pass TBAA consistency check");
    taut_llvm::verify_emitted_llvm_tbaa_soundness(&ir)
        .expect("emitted tuple LLVM IR must pass static TBAA consistency verifier");

    // Negative fault-injection test (`DEF-01` regression guard): deliberately reintroduce the
    // `!tbaa !16` vs `!tbaa !10` mismatch on a tuple slot write and prove the verifier catches it.
    let poisoned_ir = ir.replacen(
        "call void @__tn_slot_set_prim(",
        "call void @__tn_list_set_prim_unchecked(",
        1,
    );
    assert_ne!(poisoned_ir, ir, "expected at least one @__tn_slot_set_prim to poison");
    let tbaa_err = taut_llvm::verify_emitted_llvm_tbaa_soundness(&poisoned_ir)
        .expect_err("static TBAA verifier MUST fail closed when tuple init uses @__tn_list_set_prim_unchecked");
    assert!(
        tbaa_err.contains("DEF-01") || tbaa_err.contains("TBAA"),
        "expected DEF-01/TBAA diagnostic, got: {tbaa_err}"
    );

    run_taut_test(&src, &cache, "aot", None, true);
    run_taut_test(&src, &cache, "jit", None, true);
    run_taut_test(&src, &cache, "mir", None, false);
    #[cfg(unix)]
    run_taut_test(&src, &cache, "aot", Some("address,undefined"), true);
    run_build_and_exec(&src, &dir, &cache, "llvm", "O3", "TUPLE_TBAA_OK:590576");
    if kova_available() {
        run_taut_test(&src, &cache, "kova", None, false);
        run_build_and_exec(&src, &dir, &cache, "kova", "O3", "TUPLE_TBAA_OK:590576");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn nested_inout_receiver_cow_eval_order_all_backends() {
    // Regression test for `DEF-177` (Law of Exclusivity `E0820`) + `DEF-18` (CoW shared receiver):
    // 1. Overlapping nested `inout` calls (`st.fb.push_and_return(st.fb.push_and_return(10) + 1)`,
    //    `bump_push(fb2, bump_push(fb2, 7) + 3)`) MUST fail closed at `taut check` with `E0820`.
    // 2. Hoisted sequential `inout` calls on shared receivers (`rc == 2` forcing CoW splits) MUST
    //    pass across all backends (`aot`, `jit`, `mir`, ASan/UBSan, `llvm -O3`, `kova`) with `live=0`.
    let dir = fresh_tmp_dir("nested_inout_cow");
    let cache = dir.join("cache");

    let bad_src = dir.join("nested_inout_e0820.taut");
    fs::write(
        &bad_src,
        r#"
record FuncBuilder {
    ops List[Int]
}

impl FuncBuilder {
    fn push_and_return(inout self, v Int) Int {
        self.ops.push(v)
        v
    }
}

record State {
    fb FuncBuilder
    tag Int
}

fn bad_nested() Int {
    var st = State { fb = FuncBuilder { ops = [] }, tag = 1 }
    st.fb.push_and_return(st.fb.push_and_return(10) + 1)
}
"#,
    )
    .unwrap();
    let bad_chk = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .args(["check", bad_src.to_str().unwrap()])
        .output()
        .expect("run taut check on overlapping nested inout");
    let bad_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&bad_chk.stdout),
        String::from_utf8_lossy(&bad_chk.stderr)
    );
    assert!(
        !bad_chk.status.success() && bad_combined.contains("E0820"),
        "DEF-177: overlapping nested inout receiver call MUST fail closed with E0820:\n{bad_combined}"
    );

    let src = dir.join("nested_inout_cow.taut");
    fs::write(
        &src,
        r#"
record FuncBuilder {
    ops List[Int]
}

impl FuncBuilder {
    fn push_and_return(inout self, v Int) Int {
        self.ops.push(v)
        v
    }

    fn combine(inout self, a Int, b Int) Int {
        let sum = a + b
        self.ops.push(sum)
        sum
    }
}

record State {
    fb FuncBuilder
    tag Int
}

fn bump_push(inout b FuncBuilder, v Int) Int {
    b.ops.push(v)
    v
}

fn run_checks() Int {
    // 1. Sequential field receiver mutations with shared `st` (`rc == 2` forces CoW!)
    var st = State { fb = FuncBuilder { ops = [] }, tag = 1 }
    let snap = st
    let v1 = st.fb.push_and_return(10)
    let r1 = st.fb.push_and_return(v1 + 1)
    assert(r1 == 11)
    assert(st.fb.ops.len() == 2)
    assert(st.fb.ops[0] == 10 && st.fb.ops[1] == 11)
    assert(snap.fb.ops.len() == 0)

    // 2. Multi-arg hoisted calls with shared snapshot `snap2`
    let snap2 = st
    let c0 = st.fb.push_and_return(20)
    let c1 = st.fb.push_and_return(30)
    let r_comb = st.fb.combine(c0, c1)
    assert(r_comb == 50)
    assert(st.fb.ops.len() == 5)
    assert(st.fb.ops[0] == 10 && st.fb.ops[1] == 11 && st.fb.ops[2] == 20 && st.fb.ops[3] == 30 && st.fb.ops[4] == 50)
    assert(snap2.fb.ops.len() == 2 && snap2.fb.ops[0] == 10 && snap2.fb.ops[1] == 11)
    assert(snap.fb.ops.len() == 0)

    // 3. Plain local variable `inout self` receiver with `rc == 2`
    var fb = FuncBuilder { ops = [] }
    let snap_fb = fb
    let v2 = fb.push_and_return(40)
    let r2 = fb.push_and_return(v2 + 2)
    assert(r2 == 42)
    assert(fb.ops.len() == 2 && fb.ops[0] == 40 && fb.ops[1] == 42)
    assert(snap_fb.ops.len() == 0)

    // 4. Free function `inout` param hoisted across calls with `rc == 2`
    var fb2 = FuncBuilder { ops = [] }
    let snap_fb2 = fb2
    let v3 = bump_push(fb2, 7)
    let r3 = bump_push(fb2, v3 + 3)
    assert(r3 == 10)
    assert(fb2.ops.len() == 2 && fb2.ops[0] == 7 && fb2.ops[1] == 10)
    assert(snap_fb2.ops.len() == 0)

    // 5. Repeat inside a loop to verify zero Perceus leaks across repeated CoW splits
    var acc = r1 + r_comb + r2 + r3
    var i = 0
    while i < 8 {
        var loop_st = State { fb = FuncBuilder { ops = [i] }, tag = i }
        let loop_snap = loop_st
        let inner_v = loop_st.fb.push_and_return(i + 1)
        let lv = loop_st.fb.push_and_return(inner_v + 1)
        assert(loop_st.fb.ops.len() == 3)
        assert(loop_st.fb.ops[0] == i && loop_st.fb.ops[1] == i + 1 && loop_st.fb.ops[2] == i + 2)
        assert(loop_snap.fb.ops.len() == 1 && loop_snap.fb.ops[0] == i)
        acc += lv
        i += 1
    }
    // 11 + 50 + 42 + 10 = 113; loop sum of (i + 2) for i=0..8 = 2+3+4+5+6+7+8+9 = 44; total = 157
    acc
}

@test
fn test_nested_inout_receiver_cow_eval_order() {
    assert(run_checks() == 157)
}

fn main() {
    let r = run_checks()
    assert(r == 157)
    print("NESTED_INOUT_OK:" ++ r.to_text())
}
"#,
    )
    .unwrap();

    run_taut_test(&src, &cache, "aot", None, true);
    run_taut_test(&src, &cache, "jit", None, true);
    run_taut_test(&src, &cache, "mir", None, false);
    #[cfg(unix)]
    run_taut_test(&src, &cache, "aot", Some("address,undefined"), true);
    run_build_and_exec(&src, &dir, &cache, "llvm", "O3", "NESTED_INOUT_OK:157");
    if kova_available() {
        run_taut_test(&src, &cache, "kova", None, false);
        #[cfg(unix)]
        run_taut_test(&src, &cache, "kova", Some("address,undefined"), false);
        run_build_and_exec(&src, &dir, &cache, "kova", "O3", "NESTED_INOUT_OK:157");
    }

    let _ = fs::remove_dir_all(&dir);
}
