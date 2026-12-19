//! E2E & KIR Regression Suite for:
//!   1. `DEF-208`: Kova Perceus RC zero-leak (`live=0` at `-O0` & `-O2`) when constructing owned
//!      heap records, non-POD enums, and owned tuples inside `match`/`if` arms nested in `for`/`while`
//!      loops (including early `return Err(...)`, `break`, and `continue`).
//!   2. Perf Pass #1: Zero O(N^2) CoW clones (`TAUT_TRACE_COW=1` empty!) on `xs.push(parse_item(i)?)`
//!      (1,000 iterations), `holder.xs.push(f()?)`, `matrix[0].push(f()?)`, `xs.push(xs.len())`, and
//!      `Bytes.push(parse_byte(i)?)`, plus `live=0` on both `Ok` and early-return `Err` paths.
//!   3. Perf Pass #2: Direct scalar tag comparison (`icmp.eq`/`icmp.ne`, zero helper calls, zero
//!      `switch`) for `@derive(Eq)` unit enums (both `@ffi.repr(UInt8)` and plain unit enums),
//!      identity `.tag()` collapse, and preservation of custom non-canonical `impl Eq`.
//!   4. Perf Pass #3: Static elision of `@mem.no_cow` TLS guards (`kova_taut_no_cow_enter`/exit)
//!      on pure read-only leaf functions (`Bytes.get`, `Bytes.len`, scalar/RO helpers) while
//!      preserving fail-closed `[taut:no_cow]` runtime traps on mutating `@mem.no_cow` functions.

use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use taut_kova::{
    KirEmitOptions, KovaBuildOptions, KovaOutputKind, build_test_harness_with_kova,
    compile_mir_with_kova, emit_kir_from_mir, is_kova_available, prepare_ssa_mir_and_meta_for_kova,
};
use taut_syntax::{expand_program, parse_with_file_id};
use taut_verify::check_program;

fn load_and_prepare(src: &str, name: &str, with_bytes: bool) -> (taut_mir::MirProgram, taut_kova::KovaProgramMeta) {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repo root");
    let mut prog = parse_with_file_id(src, 0).expect("parse program");
    prog.source_files = vec![format!("{name}.taut")];
    if with_bytes {
        let types_src = std::fs::read_to_string(repo_root.join("std/core/types.taut"))
            .expect("read std/core/types.taut");
        let bytes_src = std::fs::read_to_string(repo_root.join("std/collections/bytes.taut"))
            .expect("read std/collections/bytes.taut")
            .replace("types.", "");
        prog.source_files.push("std/core/types.taut".to_string());
        prog.source_files.push("std/collections/bytes.taut".to_string());
        let p_types = parse_with_file_id(&types_src, 1).expect("parse std/core/types.taut");
        let p_bytes = parse_with_file_id(&bytes_src, 2).expect("parse std/collections/bytes.taut");
        prog.items.extend(p_types.items);
        prog.items.extend(p_bytes.items);
    }
    taut_syntax::virtual_std::resolve_virtual_std_imports(&mut prog).expect("resolve virtual std");
    expand_program(&mut prog).expect("expand program");
    let report = check_program(&prog);
    assert!(
        report.ok,
        "program `{name}` must verify cleanly, got: {:?}",
        report.diagnostics
    );
    prepare_ssa_mir_and_meta_for_kova(&prog, &report, None).expect("prepare ssa mir")
}

fn parse_test_ok_metrics(stdout: &str) -> Vec<(usize, i64, i64, i64)> {
    let mut out = Vec::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("@@TAUT_TEST_OK ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() >= 4 {
                let idx = parts[0].parse().unwrap_or(0);
                let dt = parts[1].parse().unwrap_or(0);
                let allocs = parts[2].parse().unwrap_or(0);
                let live = parts[3].parse().unwrap_or(0);
                out.push((idx, dt, allocs, live));
            }
        }
    }
    out
}

fn run_kova_test_harness(
    src: &str,
    name: &str,
    opt_level: &str,
    with_bytes: bool,
    trace_cow: bool,
    test_fns: &[&str],
) -> (Vec<(usize, i64, i64, i64)>, String, String) {
    let (mir, meta) = load_and_prepare(src, name, with_bytes);
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let exe_ext = if cfg!(windows) { ".exe" } else { "" };
    let out_path = std::env::temp_dir().join(format!(
        "taut_def208_harness_{}_{}_{}_{}{}",
        name,
        opt_level,
        std::process::id(),
        nonce,
        exe_ext
    ));
    let opts = KovaBuildOptions {
        module_name: format!("def208_h_{}_{}", name, opt_level),
        opt_level: opt_level.to_string(),
        checked_overflow: true,
        meta: Some(meta),
        ..KovaBuildOptions::default()
    };
    let syms: Vec<String> = test_fns.iter().map(|s| s.to_string()).collect();
    build_test_harness_with_kova(&mir, &out_path, &syms, &opts)
        .unwrap_or_else(|e| panic!("Kova test harness build `{name}` ({opt_level}) failed: {e}"));

    let mut cmd = Command::new(&out_path);
    if trace_cow {
        cmd.env("TAUT_TRACE_COW", "1");
    }
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("failed to run `{}`: {e}", out_path.display()));
    let _ = std::fs::remove_file(&out_path);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        out.status.success(),
        "Kova test harness `{name}` ({opt_level}) failed (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status
    );
    let metrics = parse_test_ok_metrics(&stdout);
    assert_eq!(
        metrics.len(),
        test_fns.len(),
        "expected {} @@TAUT_TEST_OK lines for `{name}` ({opt_level}), got {:?}\nstdout:\n{stdout}",
        test_fns.len(),
        metrics
    );
    for (i, (_, _, _, live)) in metrics.iter().enumerate() {
        assert_eq!(
            *live, 0,
            "LEAK DETECTED in `{name}`::`{}` ({opt_level}): live_objects={live}\nstdout:\n{stdout}\nstderr:\n{stderr}",
            test_fns[i]
        );
    }
    (metrics, stdout, stderr)
}

fn compile_and_run_kova(
    src: &str,
    name: &str,
    opt_level: &str,
    with_bytes: bool,
    trace_cow: bool,
    expect_success: bool,
) -> (String, String, i32) {
    let (mir, meta) = load_and_prepare(src, name, with_bytes);
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let exe_ext = if cfg!(windows) { ".exe" } else { "" };
    let out_path = std::env::temp_dir().join(format!(
        "taut_def208_{}_{}_{}_{}{}",
        name,
        opt_level,
        std::process::id(),
        nonce,
        exe_ext
    ));
    let opts = KovaBuildOptions {
        module_name: format!("def208_{}_{}", name, opt_level),
        opt_level: opt_level.to_string(),
        checked_overflow: true,
        output_kind: KovaOutputKind::Executable,
        print_return_value: true,
        force_run_stats_main: true,
        meta: Some(meta),
        ..KovaBuildOptions::default()
    };
    compile_mir_with_kova(&mir, &out_path, &opts)
        .unwrap_or_else(|e| panic!("Kova compile `{name}` ({opt_level}) failed: {e}"));

    let mut cmd = Command::new(&out_path);
    cmd.env("TAUT_CHECK_LEAKS", "1");
    if trace_cow {
        cmd.env("TAUT_TRACE_COW", "1");
    }
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("failed to run `{}`: {e}", out_path.display()));
    let _ = std::fs::remove_file(&out_path);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let code = out.status.code().unwrap_or(-1);
    if expect_success {
        assert!(
            out.status.success(),
            "Kova binary `{name}` ({opt_level}) failed with status {code}\nstdout:\n{stdout}\nstderr:\n{stderr}"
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
    }
    (stdout, stderr, code)
}

fn extract_kir_fn<'a>(kir: &'a str, fn_name: &str) -> &'a str {
    let needle = format!("fn @{fn_name}(");
    let start = kir
        .find(&needle)
        .unwrap_or_else(|| panic!("missing function `{fn_name}` in KIR:\n{kir}"));
    let rest = &kir[start..];
    let end = rest
        .find("\n}\n")
        .map(|i| i + 3)
        .unwrap_or(rest.len());
    &rest[..end]
}

#[test]
fn def208_owned_aggregates_in_loop_match_and_if_zero_leak_o0_and_o2() {
    if !is_kova_available() {
        return;
    }
    let src = r#"
import std.ffi

record Term {
    sym Int
    args List[Int]
}

record Problem {
    terms List[Term]
    eqs List[(Int, Int)]
    goal_lhs Int
    goal_rhs Int
}

@ffi.repr(UInt8)
@derive(Eq)
enum Kind {
    KindA = 0
    KindB = 1
    KindC = 2
}

enum StepVal {
    Empty
    WithList(List[Int])
}

record Bridge {
    kind Kind
    lhs Int
    rhs Int
}

record Cert {
    steps List[Int]
}

impl Cert {
    pure fn verify(self, prob Problem) Result[Bool, Int] {
        if prob.goal_lhs < 0 || prob.terms.len() == 0 {
            return Err(42)
        }
        Ok(self.steps.len() + prob.eqs.len() >= 0)
    }
}

record Outer {
    euf_terms List[Term]
    cert Cert
}

pure fn check_step(sv StepVal) Int {
    match sv {
        Empty => 0
        WithList(xs) => xs.len()
    }
}

pure fn check_pair(p (List[Int], Int)) Int {
    let (xs, k) = p
    xs.len() + k
}

pure fn check_loop(prob Outer, bridges List[Bridge]) Result[Int, Int] {
    var eqs List[(Int, Int)] = []
    eqs.push((0, 1))
    var acc = 0
    for _, br in bridges {
        match br.kind {
            KindA => {
                // Exact DEF-208 shape: owned heap record constructed in match arm inside for loop.
                let ep = Problem { terms = prob.euf_terms, eqs = eqs, goal_lhs = br.lhs, goal_rhs = br.rhs }
                match prob.cert.verify(ep) {
                    Err(e) => return Err(e)
                    Ok(_) => {}
                }
                eqs.push((br.lhs, br.rhs))
                acc += 1
            }
            KindB => {
                // Owned non-POD enum + tuple constructed in match arm inside for loop.
                let sv = WithList([br.lhs, br.rhs, acc])
                acc += check_step(sv)
                let tup = ([br.lhs, br.rhs], acc)
                acc += check_pair(tup)
                eqs.push((br.rhs, br.lhs))
            }
            KindC => {
                // Direct unstored record temporary inside if inside loop.
                if br.lhs >= 0 {
                    match prob.cert.verify(Problem { terms = prob.euf_terms, eqs = eqs, goal_lhs = br.lhs, goal_rhs = br.rhs }) {
                        Err(e) => return Err(e)
                        Ok(_) => {}
                    }
                    acc += 10
                }
            }
        }
    }
    Ok(eqs.len() + acc)
}

pure fn check_while_if(prob Outer, n Int) Int {
    var i = 0
    var total = 0
    var eqs List[(Int, Int)] = [(1, 2)]
    while i < n {
        if i % 2 == 0 {
            let ep = Problem { terms = prob.euf_terms, eqs = eqs, goal_lhs = i, goal_rhs = i + 1 }
            match prob.cert.verify(ep) {
                Ok(true) => { total += 1 }
                _ => { break }
            }
            eqs.push((i, i + 1))
        } else {
            total += 2
        }
        i += 1
    }
    total
}

fn run_def208_all() {
    let terms = [Term { sym = 1, args = [10, 20] }, Term { sym = 2, args = [30] }]
    let outer = Outer { euf_terms = terms, cert = Cert { steps = [1, 2] } }
    let bridges_ok = [
        Bridge { kind = KindA, lhs = 0, rhs = 1 },
        Bridge { kind = KindB, lhs = 1, rhs = 0 },
        Bridge { kind = KindA, lhs = 1, rhs = 0 },
        Bridge { kind = KindC, lhs = 0, rhs = 1 },
        Bridge { kind = KindA, lhs = 0, rhs = 1 },
    ]
    let bridges_err = [
        Bridge { kind = KindA, lhs = 0, rhs = 1 },
        Bridge { kind = KindA, lhs = -1, rhs = 0 },
        Bridge { kind = KindA, lhs = 1, rhs = 0 },
    ]
    let r1 = match check_loop(outer, bridges_ok) { Ok(v) => v Err(_) => -1 }
    let r2 = match check_loop(outer, bridges_err) { Err(e) => e Ok(_) => -1 }
    let r3 = check_while_if(outer, 6)
    assert r1 == 27
    assert r2 == 42
    assert r3 == 9
    assert r1 * 1000 + r2 * 10 + r3 == 27429
}
"#;

    for opt in ["O0", "O2"] {
        let _ = run_kova_test_harness(src, "def208_loop_agg", opt, false, false, &["run_def208_all"]);
    }
}

#[test]
fn perf_pass1_list_push_with_try_zero_cow_clones_and_zero_leaks_on_ok_and_err() {
    if !is_kova_available() {
        return;
    }
    let src = r#"
import std.collections.bytes

record Holder {
    xs List[Int]
}

pure fn parse_item(i Int, fail_at Int) Result[Int, Text] {
    if i == fail_at {
        return Err("boom")
    }
    Ok(i * 3 + 1)
}

pure fn parse_byte(i Int, fail_at Int) Result[UInt8, Text] {
    if i == fail_at {
        return Err("bad_byte")
    }
    Ok((i & 255).as!(UInt8))
}

pure fn build_list(n Int, fail_at Int) Result[List[Int], Text] {
    var xs List[Int] = []
    var i = 0
    while i < n {
        xs.push(parse_item(i, fail_at)?)
        i += 1
    }
    Ok(xs)
}

pure fn build_holder(n Int, fail_at Int) Result[Int, Text] {
    var h = Holder { xs = [] }
    var i = 0
    while i < n {
        h.xs.push(parse_item(i, fail_at)?)
        i += 1
    }
    Ok(h.xs.len())
}

pure fn build_nested_matrix(n Int, fail_at Int) Result[Int, Text] {
    var m List[List[Int]] = [[]]
    var i = 0
    while i < n {
        m[0].push(parse_item(i, fail_at)?)
        i += 1
    }
    Ok(m[0].len())
}

pure fn build_bytes(n Int, fail_at Int) Result[Int, Text] {
    var b = Bytes.new(0)
    var i = 0
    while i < n {
        b.push(parse_byte(i, fail_at)?)
        i += 1
    }
    Ok(b.len())
}

pure fn push_self_len(n Int) Int {
    var xs List[Int] = []
    var i = 0
    while i < n {
        xs.push(xs.len())
        i += 1
    }
    xs[n - 1]
}

fn test_push_try_1000_ok() {
    let ok_len = match build_list(1000, -1) { Ok(xs) => xs.len() Err(_) => -1 }
    assert ok_len == 1000
}

fn test_push_try_1000_err() {
    let err_ok = match build_list(1000, 500) { Err(_) => 1 Ok(_) => 0 }
    assert err_ok == 1
}

fn test_push_try_nested_and_bytes() {
    let h_len = match build_holder(200, -1) { Ok(v) => v Err(_) => -1 }
    let h_err = match build_holder(200, 100) { Err(_) => 1 Ok(_) => 0 }
    let m_len = match build_nested_matrix(100, -1) { Ok(v) => v Err(_) => -1 }
    let m_err = match build_nested_matrix(100, 50) { Err(_) => 1 Ok(_) => 0 }
    let b_len = match build_bytes(200, -1) { Ok(v) => v Err(_) => -1 }
    let b_err = match build_bytes(200, 100) { Err(_) => 1 Ok(_) => 0 }
    let sl = push_self_len(100)
    assert h_len == 200
    assert h_err == 1
    assert m_len == 100
    assert m_err == 1
    assert b_len == 200
    assert b_err == 1
    assert sl == 99
}
"#;

    for opt in ["O0", "O2"] {
        let (metrics, _stdout, stderr) = run_kova_test_harness(
            src,
            "perf1_push_try",
            opt,
            true,
            true,
            &[
                "test_push_try_1000_ok",
                "test_push_try_1000_err",
                "test_push_try_nested_and_bytes",
            ],
        );
        // 1,000 pushes must allocate only O(log N) growth buffers + 1 Result shell, NEVER 1,000 CoW clones!
        let allocs_1000 = metrics[0].2;
        assert!(
            allocs_1000 <= 30,
            "Perf Pass #1 regression ({opt}): 1,000 push(f()?) allocated {allocs_1000} objects (expected <= 30, O(log N))"
        );
        let cow_lines: Vec<&str> = stderr
            .lines()
            .filter(|l| l.contains("[taut:cow]"))
            .collect();
        assert!(
            cow_lines.is_empty(),
            "Perf Pass #1 regression ({opt}): expected ZERO CoW clones on push(f()?), got {}:\n{}",
            cow_lines.len(),
            cow_lines.join("\n")
        );
    }
}

#[test]
fn perf_pass2_unit_enum_derive_eq_scalar_tag_comparison_and_custom_eq_preservation() {
    let src = r#"
import std.ffi

@ffi.repr(UInt8)
@derive(Eq)
enum ExprTag {
    Sort = 0
    BVar = 1
    FVar = 2
    Const = 3
    App = 4
    Lam = 5
}

@derive(Eq)
enum PlainTag {
    One
    Two
    Three
    Four
}

@ffi.repr(UInt8)
enum CustomEqTag {
    C0 = 0
    C1 = 1
    C2 = 2
}

impl PartialEq for CustomEqTag {
    pub pure fn eq(self, other CustomEqTag) Bool {
        // Custom non-injective equality: C0 == C1!
        let a = match self { CustomEqTag.C0 => 0 CustomEqTag.C1 => 0 CustomEqTag.C2 => 1 }
        let b = match other { CustomEqTag.C0 => 0 CustomEqTag.C1 => 0 CustomEqTag.C2 => 1 }
        a == b
    }
}
impl Eq for CustomEqTag {}

@derive(Eq)
record TagPair {
    a ExprTag
    b PlainTag
}

pure fn cmp_repr(a ExprTag, b ExprTag) Bool { a == b }
pure fn cmp_repr_ne(a ExprTag, b ExprTag) Bool { a != b }
pure fn cmp_repr_explicit(a ExprTag, b ExprTag) Bool { a.eq(b) }
pure fn cmp_plain(a PlainTag, b PlainTag) Bool { a == b }
pure fn cmp_plain_ne(a PlainTag, b PlainTag) Bool { a != b }
pure fn cmp_custom(a CustomEqTag, b CustomEqTag) Bool { a == b }
pure fn tag_of_expr(a ExprTag) UInt8 { a.tag() }
pure fn cmp_pair(x TagPair, y TagPair) Bool { x == y }

fn test_unit_enum_eq_runtime() {
    var ok = 0
    if cmp_repr(App, App) && !cmp_repr(App, Lam) && cmp_repr_ne(Sort, Const) && cmp_repr_explicit(FVar, FVar) {
        ok += 1
    }
    if cmp_plain(Two, Two) && !cmp_plain(One, Four) && cmp_plain_ne(Three, One) {
        ok += 10
    }
    if cmp_custom(C0, C1) && !cmp_custom(C0, C2) {
        ok += 100
    }
    if (tag_of_expr(Lam).as!(Int)) == 5 && cmp_pair(TagPair { a = App, b = Two }, TagPair { a = App, b = Two }) && !cmp_pair(TagPair { a = App, b = Two }, TagPair { a = App, b = Three }) {
        ok += 1000
    }
    assert ok == 1111
}
"#;

    let (mir, meta) = load_and_prepare(src, "perf2_unit_enum_eq", false);
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "perf2_unit_enum_eq".into(),
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit kir");

    let f_repr = extract_kir_fn(&kir.kir_text, "taut_fn_cmp_repr");
    assert!(
        f_repr.contains("icmp.eq.i1")
            && !f_repr.contains("__i__ExprTag__PartialEq__eq")
            && !f_repr.contains("switch"),
        "expected direct `icmp.eq.i1` with zero calls/switches for `@ffi.repr` unit enum `==`:\n{f_repr}"
    );
    let f_repr_ne = extract_kir_fn(&kir.kir_text, "taut_fn_cmp_repr_ne");
    assert!(
        f_repr_ne.contains("icmp.ne.i1")
            && !f_repr_ne.contains("__i__ExprTag__PartialEq__eq")
            && !f_repr_ne.contains("switch"),
        "expected direct `icmp.ne.i1` with zero calls/switches for `@ffi.repr` unit enum `!=`:\n{f_repr_ne}"
    );
    let f_repr_exp = extract_kir_fn(&kir.kir_text, "taut_fn_cmp_repr_explicit");
    assert!(
        f_repr_exp.contains("icmp.eq.i1") && !f_repr_exp.contains("__i__ExprTag__PartialEq__eq"),
        "expected inlined `icmp.eq.i1` for explicit `a.eq(b)`:\n{f_repr_exp}"
    );
    let f_plain = extract_kir_fn(&kir.kir_text, "taut_fn_cmp_plain");
    assert!(
        f_plain.contains("icmp.eq.i1")
            && !f_plain.contains("__i__PlainTag__PartialEq__eq")
            && !f_plain.contains("switch"),
        "expected direct tag-load `icmp.eq.i1` with zero calls/switches for plain unit enum `==`:\n{f_plain}"
    );
    let f_eq_impl = extract_kir_fn(&kir.kir_text, "taut_fn___i__ExprTag__PartialEq__eq");
    assert!(
        f_eq_impl.contains("icmp.eq.i1") && !f_eq_impl.contains("switch"),
        "expected derived `__i__ExprTag__PartialEq__eq` body to be 1-op `icmp.eq.i1` without switches:\n{f_eq_impl}"
    );
    let f_tag_impl = extract_kir_fn(&kir.kir_text, "taut_fn___m__ExprTag__tag");
    assert!(
        !f_tag_impl.contains("switch"),
        "expected synthesized `@ffi.repr` `.tag()` body to collapse identity switch:\n{f_tag_impl}"
    );
    let f_custom = extract_kir_fn(&kir.kir_text, "taut_fn_cmp_custom");
    assert!(
        f_custom.contains("__i__CustomEqTag__PartialEq__eq"),
        "custom non-canonical `impl Eq` on unit enum MUST NOT be bypassed:\n{f_custom}"
    );

    if is_kova_available() {
        let _ = run_kova_test_harness(
            src,
            "perf2_unit_enum_eq",
            "O2",
            false,
            false,
            &["test_unit_enum_eq_runtime"],
        );
    }
}

#[test]
fn perf_pass3_no_cow_tls_elision_on_pure_ro_leaf_and_fail_closed_trap_on_cow() {
    let src = r#"
import std.collections.bytes

@mem.no_cow
pure fn ro_bytes_sum(b Bytes) Int {
    let n = b.len()
    var s = 0
    var i = 0
    while i < n {
        s += (b.get(i).as!(Int))
        i += 1
    }
    s
}

@mem.no_cow
pure fn ro_leaf_scalar(xs List[Int], i Int) Int
    requires i >= 0 && i < xs.len()
{
    xs[i] + xs.len()
}

@mem.no_cow
pure fn mut_list_in_place(inout xs List[Int]) Int
    requires xs.len() > 0
{
    xs[0] = 99
    xs[0]
}

fn test_no_cow_ok() {
    var b = Bytes.new(0)
    b.push(10u8)
    b.push(20u8)
    b.push(30u8)
    let s1 = ro_bytes_sum(b)
    let xs = [1, 2, 3]
    let s2 = ro_leaf_scalar(xs, 1)
    var unique = [5, 6, 7]
    let s3 = mut_list_in_place(unique)
    assert s1 == 60
    assert s2 == 5
    assert s3 == 99
    assert unique[0] == 99
}
"#;

    let (mir, meta) = load_and_prepare(src, "perf3_no_cow_elide", true);
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "perf3_no_cow_elide".into(),
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit kir");

    let f_bytes_len = extract_kir_fn(&kir.kir_text, "taut_fn___m__Bytes__len");
    assert!(
        !f_bytes_len.contains("kova_taut_no_cow_enter")
            && !f_bytes_len.contains("kova_taut_no_cow_exit"),
        "expected pure RO leaf `Bytes.len` to elide no_cow TLS guard:\n{f_bytes_len}"
    );
    let f_bytes_get = extract_kir_fn(&kir.kir_text, "taut_fn___m__Bytes__get");
    assert!(
        !f_bytes_get.contains("kova_taut_no_cow_enter")
            && !f_bytes_get.contains("kova_taut_no_cow_exit"),
        "expected pure RO leaf `Bytes.get` to elide no_cow TLS guard:\n{f_bytes_get}"
    );
    let f_ro_leaf = extract_kir_fn(&kir.kir_text, "taut_fn_ro_leaf_scalar");
    assert!(
        !f_ro_leaf.contains("kova_taut_no_cow_enter")
            && !f_ro_leaf.contains("kova_taut_no_cow_exit"),
        "expected pure RO leaf `ro_leaf_scalar` to elide no_cow TLS guard:\n{f_ro_leaf}"
    );
    let f_mut = extract_kir_fn(&kir.kir_text, "taut_fn_mut_list_in_place");
    assert!(
        f_mut.contains("kova_taut_no_cow_enter") && f_mut.contains("kova_taut_no_cow_exit"),
        "mutating `@mem.no_cow` function MUST retain no_cow TLS enter/exit guard:\n{f_mut}"
    );

    if is_kova_available() {
        let _ = run_kova_test_harness(
            src,
            "perf3_no_cow_elide",
            "O2",
            true,
            false,
            &["test_no_cow_ok"],
        );

        // Negative control: shared `List` mutated inside `@mem.no_cow` MUST still trap fail-closed!
        let trap_src = r#"
import std.mem

@mem.no_cow
fn trigger_cow(inout xs List[Int]) Int
    requires xs.len() > 0
{
    xs[0] = 99
    xs[0]
}

fn main() Int {
    let shared = [1, 2, 3]
    var aliased = shared
    let r = trigger_cow(aliased)
    r + shared[0]
}
"#;
        let (_tout, terr, code) =
            compile_and_run_kova(trap_src, "perf3_no_cow_trap", "O2", false, false, false);
        assert!(
            code != 0 && terr.contains("[taut:no_cow]") && terr.contains("trigger_cow"),
            "expected mutating @mem.no_cow to trap fail-closed with [taut:no_cow] trigger_cow, got code={code}, stderr:\n{terr}"
        );
    }
}
