//! Cross-backend E2E parity suite (`--backend kova`, `--backend aot`, `--backend jit`, `--backend mir`)
//! for `DEF-208` and the 3 `taut-lean` M1 general compiler performance passes:
//!   1. `DEF-208`: owned heap records / non-POD enums / tuples inside `match`/`if` inside `for`/`while`
//!      loops reclaim with `live=0` across `--backend kova` (`O0`/`O2`) and `--backend aot` (`O0`).
//!   2. Perf Pass #1: `xs.push(parse_item(i)?)` (1,000 iterations), `h.xs.push(f()?)`,
//!      `m[0].push(f()?)`, `Bytes.push(f()?)`, and user-defined `recv.inout_method(f()?)` emit
//!      ZERO CoW clones (`TAUT_TRACE_COW=1` empty) AND `live=0` on both `Ok` and `Err` early return
//!      across BOTH `--backend kova` (`O0`/`O2`) AND `--backend aot` (`O0`/`O2`).
//!   3. Perf Pass #2: `@derive(Eq)` unit enums (`@ffi.repr(UInt8)` and plain), `.tag()`, `Ord`
//!      over `.tag()`, derived `Eq` records containing unit enums, and custom non-canonical `impl Eq`
//!      pass identically across `--backend mir`, `--backend jit`, `--backend aot`, and `--backend kova`.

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
        "taut_def208_perf_e2e_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn def208_loop_match_owned_aggregates_kova_vs_aot_live_zero_parity() {
    let dir = temp_dir("def208");
    let src_path = dir.join("def208_parity.taut");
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
                let ep = Problem { terms = prob.euf_terms, eqs = eqs, goal_lhs = br.lhs, goal_rhs = br.rhs }
                match prob.cert.verify(ep) {
                    Err(e) => return Err(e)
                    Ok(_) => {}
                }
                eqs.push((br.lhs, br.rhs))
                acc += 1
            }
            KindB => {
                let sv = WithList([br.lhs, br.rhs, acc])
                acc += check_step(sv)
                let tup = ([br.lhs, br.rhs], acc)
                acc += check_pair(tup)
                eqs.push((br.rhs, br.lhs))
            }
            KindC => {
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

@test
fn test_def208_for_match_and_err_exit_live_zero() {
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
    assert r1 == 27
    assert r2 == 42
}
"#;
    fs::write(&src_path, src).expect("write def208_parity.taut");

    let mut targets: Vec<(&str, &str)> = vec![("aot", "O0")];
    if taut_kova::is_kova_available() {
        targets.push(("kova", "O0"));
        targets.push(("kova", "O2"));
    }

    for (backend, opt) in targets {
        let out = Command::new(taut_bin())
            .current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CHECK_LEAKS", "1")
            .args(["test", src_path.to_str().unwrap(), "--backend", backend, "--opt", opt])
            .output()
            .expect("run taut test for DEF-208");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-208 failed on backend={backend} opt={opt}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("1 passed; 0 failed"),
            "DEF-208 expected 1 passed on backend={backend} opt={opt}:\n{stdout}"
        );
        let test_line = stdout
            .lines()
            .find(|l| l.contains("test test_def208_"))
            .unwrap_or_else(|| panic!("missing test result line on {backend}/{opt}:\n{stdout}"));
        assert!(
            test_line.contains("live=0"),
            "DEF-208 leak on backend={backend} opt={opt}: {test_line}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn perf_pass1_push_and_inout_method_with_try_zero_cow_clones_kova_and_aot() {
    let dir = temp_dir("perf1_cow");
    let src_path = dir.join("perf1_cow_test.taut");
    let src = r#"
import std.collections

record Buf {
    xs List[Int]
}

impl Buf {
    pub pure fn append(inout self, v Int) {
        self.xs.push(v)
    }
}

record Holder {
    xs List[Int]
    buf Buf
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

pure fn build_holder_list(n Int, fail_at Int) Result[Int, Text] {
    var h = Holder { xs = [], buf = Buf { xs = [] } }
    var i = 0
    while i < n {
        h.xs.push(parse_item(i, fail_at)?)
        i += 1
    }
    Ok(h.xs.len())
}

pure fn build_inout_method(n Int, fail_at Int) Result[Int, Text] {
    var b = Buf { xs = [] }
    var i = 0
    while i < n {
        b.append(parse_item(i, fail_at)?)
        i += 1
    }
    Ok(b.xs.len())
}

pure fn build_holder_inout_method(n Int, fail_at Int) Result[Int, Text] {
    var h = Holder { xs = [], buf = Buf { xs = [] } }
    var i = 0
    while i < n {
        h.buf.append(parse_item(i, fail_at)?)
        i += 1
    }
    Ok(h.buf.xs.len())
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

@test
fn test_perf1_list_push_try_1000_ok_and_err_zero_cow() {
    let ok_len = match build_list(1000, -1) { Ok(xs) => xs.len() Err(_) => -1 }
    let err_ok = match build_list(1000, 500) { Err(_) => 1 Ok(_) => 0 }
    assert ok_len == 1000
    assert err_ok == 1
}

@test
fn test_perf1_field_nested_bytes_and_inout_method_try_zero_cow() {
    assert match build_holder_list(200, -1) { Ok(v) => v Err(_) => -1 } == 200
    assert match build_holder_list(200, 100) { Err(_) => 1 Ok(_) => 0 } == 1
    assert match build_inout_method(200, -1) { Ok(v) => v Err(_) => -1 } == 200
    assert match build_inout_method(200, 100) { Err(_) => 1 Ok(_) => 0 } == 1
    assert match build_holder_inout_method(200, -1) { Ok(v) => v Err(_) => -1 } == 200
    assert match build_holder_inout_method(200, 100) { Err(_) => 1 Ok(_) => 0 } == 1
    assert match build_nested_matrix(100, -1) { Ok(v) => v Err(_) => -1 } == 100
    assert match build_nested_matrix(100, 50) { Err(_) => 1 Ok(_) => 0 } == 1
    assert match build_bytes(200, -1) { Ok(v) => v Err(_) => -1 } == 200
    assert match build_bytes(200, 100) { Err(_) => 1 Ok(_) => 0 } == 1
}

fn main() Int {
    test_perf1_list_push_try_1000_ok_and_err_zero_cow()
    test_perf1_field_nested_bytes_and_inout_method_try_zero_cow()
    0
}
"#;
    fs::write(&src_path, src).expect("write perf1_cow_test.taut");

    let mut targets: Vec<(&str, &str)> = vec![("aot", "O0"), ("aot", "O2")];
    if taut_kova::is_kova_available() {
        targets.push(("kova", "O0"));
        targets.push(("kova", "O2"));
    }

    for (backend, opt) in targets {
        // 1. Run `taut test` with `TAUT_CHECK_LEAKS=1` to assert `live=0` on both Ok and Err paths.
        let out = Command::new(taut_bin())
            .current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CHECK_LEAKS", "1")
            .args(["test", src_path.to_str().unwrap(), "--backend", backend, "--opt", opt])
            .output()
            .expect("run taut test for Perf Pass #1");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "Perf Pass #1 test failed on backend={backend} opt={opt}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("2 passed; 0 failed"),
            "Perf Pass #1 expected 2 passed on backend={backend} opt={opt}:\n{stdout}"
        );
        let mut checked = 0usize;
        for line in stdout.lines().filter(|l| l.contains("test test_perf1_")) {
            assert!(
                line.contains("live=0"),
                "Perf Pass #1 leak on backend={backend} opt={opt}: {line}"
            );
            checked += 1;
        }
        assert_eq!(checked, 2, "expected 2 test lines on {backend}/{opt}:\n{stdout}");

        // 2. Build standalone binary (without TAUT_TRACE_COW on the compiler process itself!)
        //    and run the compiled target binary with `TAUT_TRACE_COW=1` to assert 0 CoW clones.
        let bin_path = dir.join(format!(
            "perf1_{backend}_{opt}{}",
            if cfg!(windows) { ".exe" } else { "" }
        ));
        let build_backend = if backend == "aot" { "llvm" } else { backend };
        let build_out = Command::new(taut_bin())
            .current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .args([
                "build",
                src_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
                "--backend",
                build_backend,
                "--opt",
                opt,
            ])
            .output()
            .expect("build Perf Pass #1 binary");
        assert!(
            build_out.status.success(),
            "Perf Pass #1 build failed on backend={backend} opt={opt}:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build_out.stdout),
            String::from_utf8_lossy(&build_out.stderr)
        );
        let run_out = Command::new(&bin_path)
            .env("TAUT_TRACE_COW", "1")
            .output()
            .expect("run Perf Pass #1 binary");
        let rstdout = String::from_utf8_lossy(&run_out.stdout);
        let rstderr = String::from_utf8_lossy(&run_out.stderr);
        assert!(
            run_out.status.success(),
            "Perf Pass #1 binary failed on backend={backend} opt={opt}:\nstdout:\n{rstdout}\nstderr:\n{rstderr}"
        );
        let cow_lines: Vec<&str> = rstderr
            .lines()
            .chain(rstdout.lines())
            .filter(|l| l.contains("[taut:cow]"))
            .collect();
        assert!(
            cow_lines.is_empty(),
            "Perf Pass #1 regression on backend={backend} opt={opt}: expected ZERO CoW clones in target binary, got {}:\n{}",
            cow_lines.len(),
            cow_lines.join("\n")
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn perf_pass2_unit_enum_eq_and_tag_four_backend_parity() {
    let dir = temp_dir("perf2_eq");
    let src_path = dir.join("perf2_eq_parity.taut");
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

@test
fn test_perf2_unit_enum_eq_ne_tag_and_custom_eq() {
    assert ExprTag.App == ExprTag.App
    assert !(ExprTag.App == ExprTag.Lam)
    assert ExprTag.Sort != ExprTag.Const
    assert ExprTag.FVar.eq(ExprTag.FVar)
    assert !ExprTag.FVar.eq(ExprTag.BVar)
    assert (ExprTag.Lam.tag().as!(Int)) == 5
    assert (ExprTag.Sort.tag().as!(Int)) < (ExprTag.Lam.tag().as!(Int))

    assert PlainTag.Two == PlainTag.Two
    assert !(PlainTag.One == PlainTag.Four)
    assert PlainTag.Three != PlainTag.One
    assert PlainTag.Three.eq(PlainTag.Three)

    assert CustomEqTag.C0 == CustomEqTag.C1
    assert !(CustomEqTag.C0 == CustomEqTag.C2)
    assert CustomEqTag.C0 != CustomEqTag.C2

    let p1 = TagPair { a = ExprTag.App, b = PlainTag.Two }
    let p2 = TagPair { a = ExprTag.App, b = PlainTag.Two }
    let p3 = TagPair { a = ExprTag.App, b = PlainTag.Three }
    assert p1 == p2
    assert p1 != p3
}
"#;
    fs::write(&src_path, src).expect("write perf2_eq_parity.taut");

    let mut backends = vec!["mir", "jit", "aot"];
    if taut_kova::is_kova_available() {
        backends.push("kova");
    }

    for backend in backends {
        let out = Command::new(taut_bin())
            .current_dir(repo_root())
            .env("TAUT_KOVA_JOBS", "1")
            .env("TAUT_CHECK_LEAKS", "1")
            .args(["test", src_path.to_str().unwrap(), "--backend", backend])
            .output()
            .expect("run taut test for Perf Pass #2");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "Perf Pass #2 failed on backend={backend}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("1 passed; 0 failed"),
            "Perf Pass #2 expected 1 passed on backend={backend}:\n{stdout}"
        );
        if matches!(backend, "aot" | "kova") {
            let line = stdout
                .lines()
                .find(|l| l.contains("test test_perf2_"))
                .unwrap_or_else(|| panic!("missing test line on {backend}:\n{stdout}"));
            assert!(line.contains("live=0"), "Perf Pass #2 leak on {backend}: {line}");
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
