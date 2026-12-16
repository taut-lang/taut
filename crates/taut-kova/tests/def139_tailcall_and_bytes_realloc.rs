//! DEF-139 E2E Regression Suite:
//!   1. `Bytes` realloc boundaries (`with_capacity(16)` and `with_capacity(256)` crossing `len == cap`)
//!      for `push`, `push_u16_le`, `push_u16_be`, `push_u32_le`, `push_u32_be`, `push_u64_le`,
//!      `push_u64_be`, and `append` (including the exact 10-line `DEF-139` reproducer).
//!   2. Direct tail-position calls receiving `ptr_of(local)` / `mut_ptr_of(local)` stack addresses
//!      with stack-clobbering callees (verifying zero stack-use-after-return).
//!   3. Stack-allocated aggregate records passed to readonly tail-position helpers.
//!   4. Executed natively on Kova at BOTH `-O0` and `-O2` with `live=0` memory-leak verification.

use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use taut_kova::{
    KovaBuildOptions, KovaOutputKind, compile_mir_with_kova, is_kova_available,
    prepare_ssa_mir_and_meta_for_kova,
};
use taut_syntax::{expand_program, parse_with_file_id};
use taut_verify::check_program;

fn compile_and_run_kova_opt(src: &str, name: &str, opt_level: &str) -> String {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repo root");
    let types_src = std::fs::read_to_string(repo_root.join("std/core/types.taut"))
        .expect("read std/core/types.taut");
    let bytes_src = std::fs::read_to_string(repo_root.join("std/collections/bytes.taut"))
        .expect("read std/collections/bytes.taut")
        .replace("types.", "");

    let mut prog = parse_with_file_id(src, 0).expect("parse program");
    prog.source_files = vec![
        format!("{name}.taut"),
        "std/core/types.taut".to_string(),
        "std/collections/bytes.taut".to_string(),
    ];
    let p_types = parse_with_file_id(&types_src, 1).expect("parse std/core/types.taut");
    let p_bytes = parse_with_file_id(&bytes_src, 2).expect("parse std/collections/bytes.taut");
    prog.items.extend(p_types.items);
    prog.items.extend(p_bytes.items);
    taut_syntax::virtual_std::resolve_virtual_std_imports(&mut prog).expect("resolve virtual std");
    expand_program(&mut prog).expect("expand program");
    let report = check_program(&prog);
    assert!(
        report.ok,
        "program `{name}` must verify cleanly, got: {:?}",
        report.diagnostics
    );
    let (mir, meta) =
        prepare_ssa_mir_and_meta_for_kova(&prog, &report, None).expect("prepare ssa mir");

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let exe_ext = if cfg!(windows) { ".exe" } else { "" };
    let out_path = std::env::temp_dir().join(format!(
        "taut_def139_{}_{}_{}_{}{}",
        name,
        opt_level,
        std::process::id(),
        nonce,
        exe_ext
    ));
    let opts = KovaBuildOptions {
        module_name: format!("def139_{}_{}", name, opt_level),
        opt_level: opt_level.to_string(),
        checked_overflow: false,
        output_kind: KovaOutputKind::Executable,
        print_return_value: true,
        force_run_stats_main: true,
        meta: Some(meta),
        ..KovaBuildOptions::default()
    };
    compile_mir_with_kova(&mir, &out_path, &opts)
        .unwrap_or_else(|e| panic!("Kova compile `{name}` ({opt_level}) failed: {e}"));

    let out = Command::new(&out_path)
        .env("TAUT_CHECK_LEAKS", "1")
        .output()
        .unwrap_or_else(|e| panic!("failed to run `{}`: {e}", out_path.display()));
    let _ = std::fs::remove_file(&out_path);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        out.status.success(),
        "Kova binary `{name}` ({opt_level}) failed with status {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status.code()
    );
    if stdout.contains("live=") {
        assert!(
            stdout.contains("live=0"),
            "expected zero leaks (`live=0`) for `{name}` ({opt_level}), got:\n{stdout}"
        );
    }
    if stdout.contains("live_objects=") {
        assert!(
            stdout.contains("live_objects=0"),
            "expected zero leaks (`live_objects=0`) for `{name}` ({opt_level}), got:\n{stdout}"
        );
    }
    stdout
}

#[test]
fn def139_bytes_realloc_and_stack_ptr_tailcall_e2e_o0_and_o2() {
    if !is_kova_available() {
        return;
    }

    let src = r#"
import std.collections.bytes

record Pair {
    a Int
    b Int
}

fn clobber_stack_and_read(p Ptr[Int], depth Int) Int {
    let s0 = depth * 17 + 3
    let s1 = s0 * 31 + 7
    let s2 = s1 * 13 + 11
    let s3 = s2 + s0 + s1
    if depth > 0 {
        let sub = clobber_stack_and_read(p, depth - 1)
        if s3 == -999999999 { sub + 1 } else { sub }
    } else {
        unsafe { p.read() }
    }
}

fn clobber_stack_and_read_mut(p MutPtr[Int], depth Int) Int {
    let a = depth * 29 + 5
    let b = a * 37 + 19
    if depth > 0 {
        let sub = clobber_stack_and_read_mut(p, depth - 1)
        if a + b == -999999999 { sub + 1 } else { sub }
    } else {
        unsafe { (p.as(Ptr[Int])).read() }
    }
}

fn clobber_and_sum_pair(p Pair, depth Int) Int {
    let pad0 = depth * 41 + 1
    let pad1 = pad0 * 43 + 2
    if depth > 0 {
        let sub = clobber_and_sum_pair(p, depth - 1)
        if pad1 == -999999999 { sub + 1 } else { sub }
    } else {
        p.a + p.b
    }
}

fn tail_ptr_of_local(x Int) Int {
    let tmp = x * 3 + 5
    unsafe { clobber_stack_and_read(Ptr.of(tmp), 4) }
}

fn tail_mut_ptr_of_local(x Int) Int {
    var tmp = x * 5 + 7
    unsafe { clobber_stack_and_read_mut(MutPtr.of(tmp), 4) }
}

fn tail_stack_pair(x Int) Int {
    let p = Pair { a = x + 100, b = x * 2 + 200 }
    clobber_and_sum_pair(p, 4)
}

// Exact 10-line DEF-139 reproducer: 65 x push_u32_le(0) crossing cap=256 boundary.
fn check_def139_repro() Int {
    var out = Bytes.with_capacity(256)
    var i = 0
    while i < 65 {
        out.push_u32_le(0)
        i += 1
    }
    if out.len() != 260 { return 1 }
    var bad = 0
    var j = 0
    while j < 260 {
        if (out[j].as!(Int)) != 0 { bad += 1 }
        j += 1
    }
    bad
}

// Comprehensive realloc-boundary byte-exactness check across cap=16 and cap=256.
fn check_push_realloc(init_cap Int) Int
    requires init_cap >= 0
{
    var errs = 0

    // 1. Bytes.push (u8) across multiple doublings.
    var b1 = Bytes.with_capacity(init_cap)
    var i = 0
    while i < 300 {
        b1.push(((i * 7 + 13) & 255).as!(UInt8))
        i += 1
    }
    if b1.len() != 300 { errs += 1 }
    i = 0
    while i < 300 {
        if (b1[i].as!(Int)) != ((i * 7 + 13) & 255) { errs += 1 }
        i += 1
    }

    // 2. push_u16_le & push_u16_be across realloc boundaries.
    var b16l = Bytes.with_capacity(init_cap)
    var b16b = Bytes.with_capacity(init_cap)
    i = 0
    while i < 160 {
        let v = (i * 257 + 0x1234) & 65535
        b16l.push_u16_le(v)
        b16b.push_u16_be(v)
        i += 1
    }
    if b16l.len() != 320 || b16b.len() != 320 { errs += 1 }
    i = 0
    while i < 160 {
        let v = (i * 257 + 0x1234) & 65535
        let lo = v & 255
        let hi = (v >> 8) & 255
        if (b16l[i * 2].as!(Int)) != lo || (b16l[i * 2 + 1].as!(Int)) != hi { errs += 1 }
        if (b16b[i * 2].as!(Int)) != hi || (b16b[i * 2 + 1].as!(Int)) != lo { errs += 1 }
        i += 1
    }

    // 3. push_u32_le & push_u32_be across cap=16 -> 32 -> 64 -> 128 -> 256 -> 512.
    var b32l = Bytes.with_capacity(init_cap)
    var b32b = Bytes.with_capacity(init_cap)
    i = 0
    while i < 130 {
        let v = if i == 64 { 0 } else { (i * 0x01020304 + 0x0A0B0C0D) & 0xFFFFFFFF }
        b32l.push_u32_le(v)
        b32b.push_u32_be(v)
        i += 1
    }
    if b32l.len() != 520 || b32b.len() != 520 { errs += 1 }
    i = 0
    while i < 130 {
        let v = if i == 64 { 0 } else { (i * 0x01020304 + 0x0A0B0C0D) & 0xFFFFFFFF }
        let c0 = v & 255
        let c1 = (v >> 8) & 255
        let c2 = (v >> 16) & 255
        let c3 = (v >> 24) & 255
        let base = i * 4
        if (b32l[base].as!(Int)) != c0 || (b32l[base + 1].as!(Int)) != c1 || (b32l[base + 2].as!(Int)) != c2 || (b32l[base + 3].as!(Int)) != c3 {
            errs += 1
        }
        if (b32b[base].as!(Int)) != c3 || (b32b[base + 1].as!(Int)) != c2 || (b32b[base + 2].as!(Int)) != c1 || (b32b[base + 3].as!(Int)) != c0 {
            errs += 1
        }
        i += 1
    }

    // 4. push_u64_le & push_u64_be across realloc boundaries.
    var b64l = Bytes.with_capacity(init_cap)
    var b64b = Bytes.with_capacity(init_cap)
    i = 0
    while i < 40 {
        let v = (i * 0x0101010101010101) ^ 0x1122334455667788
        b64l.push_u64_le(v)
        b64b.push_u64_be(v)
        i += 1
    }
    if b64l.len() != 320 || b64b.len() != 320 { errs += 1 }
    i = 0
    while i < 40 {
        let v = (i * 0x0101010101010101) ^ 0x1122334455667788
        var k = 0
        while k < 8 {
            let expected = (v >> (k * 8)) & 255
            if (b64l[i * 8 + k].as!(Int)) != expected { errs += 1 }
            if (b64b[i * 8 + (7 - k)].as!(Int)) != expected { errs += 1 }
            k += 1
        }
        i += 1
    }

    // 5. Bytes.append across realloc boundaries.
    var chunk = Bytes.with_capacity(16)
    i = 0
    while i < 20 {
        chunk.push((i + 1).as!(UInt8))
        i += 1
    }
    var app = Bytes.with_capacity(init_cap)
    i = 0
    while i < 16 {
        app.append(chunk)
        i += 1
    }
    if app.len() != 320 { errs += 1 }
    i = 0
    while i < 320 {
        if (app[i].as!(Int)) != ((i % 20) + 1) { errs += 1 }
        i += 1
    }

    errs
}

pub fn main() Int {
    let e0 = check_def139_repro()
    let e1 = check_push_realloc(16)
    let e2 = check_push_realloc(256)
    let p1 = tail_ptr_of_local(14)      // 14*3 + 5 = 47
    let p2 = tail_mut_ptr_of_local(19)  // 19*5 + 7 = 102
    let p3 = tail_stack_pair(25)        // 125 + 250 = 375
    if e0 != 0 || e1 != 0 || e2 != 0 {
        return 100000 + e0 * 1000 + e1 * 10 + e2
    }
    p1 + p2 + p3
}
"#;

    // Expected: 47 + 102 + 375 = 524, zero errors, zero leaks on BOTH -O0 and -O2!
    for opt in ["O0", "O2"] {
        let stdout = compile_and_run_kova_opt(src, "bytes_realloc_and_stack_tailcall", opt);
        assert!(
            stdout.contains("main() => 524"),
            "DEF-139 E2E ({opt}) expected `main() => 524`, got:\n{stdout}"
        );
    }
}

#[test]
fn def174_tailcall_with_stack_tuple_option_drop_and_flat_pod_cow_e2e_o0_and_o2() {
    if !is_kova_available() {
        return;
    }

    // Reproduces the exact Pivot `call_m3_stdlib_fn` / `call_m9_net_typing_fn` pattern (`DEF-174`):
    //   - Early tail-position return calling a sibling dispatcher (`tailcall`).
    //   - Loop matching a non-escaping stack `agg_slot` tuple `(Option[Int], Option[Int])` dropped
    //     via 1-arg `call.void @__kova_drop_tuple__Option_Int___Option_Int__(%m*)` (`ptr[-8] == -2`).
    //   - Also exercises packed flat-POD CoW `StoreIndex` (`@__kova_cold_flat_pod_set` receiving
    //     a scratch `%pkbuf` stack slot) in a function with a `tailcall` branch.
    // Must pass `DEF-139` KIR validation, return exact arithmetic results, and exit with `live=0`
    // under `TAUT_CHECK_LEAKS=1` at both `-O0` and `-O2`.
    let src = r#"
record SmallPod {
    a Int32
    b Int32
}

fn call_m3_data_stdlib_fn(sid Int, args List[Int], kw_names List[Text], kw_vals List[Int]) Result[Int, Text] {
    var acc = sid
    var i = 0
    while i < len(args) {
        acc += args[i]
        i += 1
    }
    var k = 0
    while k < len(kw_names) && k < len(kw_vals) {
        acc += kw_names[k].len() + kw_vals[k]
        k += 1
    }
    Ok(acc)
}

fn next_opt(v Int) Option[Int] {
    if v > 0 { Some(v * 3) } else { None }
}

fn call_m3_stdlib_fn(sid Int, args List[Int], kw_names List[Text], kw_vals List[Int]) Result[Int, Text] {
    if sid >= 940 {
        return call_m3_data_stdlib_fn(sid, args, kw_names, kw_vals)
    }
    var acc = 0
    var i = 0
    while i < len(args) {
        let k_opt = next_opt(args[i])
        let v_opt = next_opt(args[i] - 1)
        match (k_opt, v_opt) {
            (Some(kv), Some(vv)) => {
                acc = acc + kv + vv
            }
            _ => {}
        }
        i += 1
    }
    Ok(acc)
}

fn finish_pod(n Int) Int {
    n * 10
}

fn pod_cow_set_with_tailcall(flag Bool, xs_in List[SmallPod], idx Int) Int {
    if flag {
        return finish_pod(idx)
    }
    var xs = xs_in
    let p = SmallPod { a = (idx + 1).as!(Int32), b = (idx + 2).as!(Int32) }
    if idx >= 0 && idx < len(xs) {
        xs[idx] = p
        return (xs[idx].a.as!(Int)) + (xs[idx].b.as!(Int))
    }
    0
}

pub fn main() Int {
    let args List[Int] = [0, 1, 2, 5]
    let kwn List[Text] = ["alpha", "beta"]
    let kwv List[Int] = [7, 8]
    // Tailcall branch (`sid = 950`): 950 + (0+1+2+5) + (5+7) + (4+8) = 982
    let r1 = match call_m3_stdlib_fn(950, args, kwn, kwv) {
        Ok(v) => v
        Err(_) => -1000
    }
    // Non-tailcall branch (`sid = 905`):
    //   i=0: (None, None) -> 0
    //   i=1: (Some(3), None) -> 0
    //   i=2: (Some(6), Some(3)) -> +9
    //   i=3: (Some(15), Some(12)) -> +27
    //   total = 36
    let r2 = match call_m3_stdlib_fn(905, args, kwn, kwv) {
        Ok(v) => v
        Err(_) => -1000
    }
    var pods List[SmallPod] = [SmallPod { a = 1i32, b = 2i32 }, SmallPod { a = 3i32, b = 4i32 }]
    let pods_alias = pods
    // Tailcall branch: 1 * 10 = 10
    let p1 = pod_cow_set_with_tailcall(true, pods_alias, 1)
    // Shared CoW flat-POD StoreIndex branch (`__kova_cold_flat_pod_set`): (1+1)+(1+2) = 5
    let p2 = pod_cow_set_with_tailcall(false, pods_alias, 1)
    let p3 = (pods[1].a.as!(Int)) + (pods[1].b.as!(Int)) // original untouched = 7
    // Expected: 982 + 36 + 10 + 5 + 7 = 1040
    r1 + r2 + p1 + p2 + p3
}
"#;

    for opt in ["O0", "O2"] {
        let stdout = compile_and_run_kova_opt(src, "def174_stack_tuple_drop_and_pod_tailcall", opt);
        assert!(
            stdout.contains("main() => 1040"),
            "DEF-174 E2E ({opt}) expected `main() => 1040`, got:\n{stdout}"
        );
    }
}
