use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("taut_kova_cli_e2e_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn cli_emit_kir_and_backend_kova_end_to_end_parity() {
    let dir = temp_dir("parity");
    let src_path = dir.join("prog.taut");
    let kir_path = dir.join("prog.kir");
    let src = r#"
pure fn gcd(a Int, b Int) Int
    requires a >= 0 && b >= 0
{
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

pure fn sum_iter(n Int) Int
    requires n >= 0 && n <= 1000
{
    var i = 1
    var acc = 0
    while i <= n {
        acc = acc + i
        i = i + 1
    }
    acc
}

pub fn main() Int {
    let r = gcd(1071, 462) + sum_iter(100)
    print(r)
    r
}
"#;
    fs::write(&src_path, src).expect("write prog.taut");

    // 1. `--emit-kir` always works even without `kova` binary installed
    let emit_obj_dummy = dir.join("llvm_prog.o");
    let emit_out = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--lib",
            "obj",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            emit_obj_dummy.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --emit-kir");
    assert!(
        emit_out.status.success(),
        "taut build --emit-kir failed:\n{}\n{}",
        String::from_utf8_lossy(&emit_out.stdout),
        String::from_utf8_lossy(&emit_out.stderr)
    );
    let kir_text = fs::read_to_string(&kir_path).expect("read emitted KIR");
    assert!(kir_text.contains("extern fn @kova_rt_println_i64(i64) -> () cc(c)"));
    assert!(kir_text.contains("tailcall @taut_fn_gcd("), "expected tailcall:\n{}", kir_text);

    // 2. If `kova` binary is installed on host, test full `--backend kova` build, run, test & cross-compile!
    if taut_kova::find_kova_binary().is_err() {
        let _ = fs::remove_dir_all(&dir);
        return;
    }

    // 2a. `taut run --backend mir` vs `taut run --backend kova` exact parity
    let mir_run = Command::new(taut_bin())
        .args(["run", "--backend", "mir", src_path.to_str().unwrap()])
        .output()
        .expect("run --backend mir");
    assert!(mir_run.status.success());
    let kova_run = Command::new(taut_bin())
        .args(["run", "--backend", "kova", src_path.to_str().unwrap()])
        .output()
        .expect("run --backend kova");
    assert!(
        kova_run.status.success(),
        "run --backend kova failed:\n{}\n{}",
        String::from_utf8_lossy(&kova_run.stdout),
        String::from_utf8_lossy(&kova_run.stderr)
    );
    let mir_stdout = String::from_utf8_lossy(&mir_run.stdout);
    let kova_stdout = String::from_utf8_lossy(&kova_run.stdout);
    assert!(mir_stdout.contains("5071\n") && mir_stdout.contains("main() => 5071"));
    assert!(kova_stdout.contains("5071\n") && kova_stdout.contains("main() => 5071"));

    // 2b. `taut build --backend kova` native executable + `--profile-compile`
    let native_bin = dir.join("prog_kova");
    let build_out = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--profile-compile",
            "-o",
            native_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build --backend kova");
    assert!(
        build_out.status.success(),
        "build --backend kova failed:\n{}\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );
    let exec_out = Command::new(&native_bin).output().expect("exec native_bin");
    assert!(exec_out.status.success());
    let exec_stdout = String::from_utf8_lossy(&exec_out.stdout);
    assert!(exec_stdout.contains("5071\n") && exec_stdout.contains("main() => 5071"));

    // 2c. Cross-compile to Windows PE-COFF `.obj` and Ring 2 Wasm32 `.wasm` with zero LLVM!
    let win_obj = dir.join("prog_win64.obj");
    let win_out = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--lib",
            "obj",
            "--target",
            "x86_64-windows",
            "-o",
            win_obj.to_str().unwrap(),
        ])
        .output()
        .expect("cross build win64");
    assert!(win_out.status.success());
    let win_bytes = fs::read(&win_obj).expect("read win64 obj");
    assert_eq!(u16::from_le_bytes([win_bytes[0], win_bytes[1]]), 0x8664);

    let wasm_file = dir.join("prog.wasm");
    let wasm_out = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--target",
            "wasm32",
            "-o",
            wasm_file.to_str().unwrap(),
        ])
        .output()
        .expect("cross build wasm32");
    assert!(wasm_out.status.success());
    let wasm_bytes = fs::read(&wasm_file).expect("read wasm");
    assert_eq!(&wasm_bytes[..4], b"\0asm");

    // 2d. `taut test --backend kova` on a pure unit test
    let test_src = dir.join("unit_test.taut");
    fs::write(
        &test_src,
        "pure fn sq(x Int) Int requires x >= 0 && x <= 1000 { x * x }\n@test fn test_sq() { assert sq(12) == 144 }\n",
    )
    .expect("write unit_test.taut");
    let test_out = Command::new(taut_bin())
        .args(["test", "--backend", "kova", test_src.to_str().unwrap()])
        .output()
        .expect("taut test --backend kova");
    assert!(
        test_out.status.success(),
        "taut test --backend kova failed:\n{}\n{}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
    assert!(String::from_utf8_lossy(&test_out.stdout).contains("test test_sq ... ok"));

    // 2e. Deep O(1)-stack tail-call + mutual recursion parity: `mir == jit == aot == kova` (PR #181!)
    let deep_tail_src = dir.join("deep_tail.taut");
    fs::write(
        &deep_tail_src,
        r#"
pure fn sum_multi_hop(n Int, acc Int) Int
    requires n >= 0 && n <= 20000 && acc >= 0 && acc <= 10000000000 - n * 20000
{
    if n == 0 {
        acc
    } else if (n & 1) == 0 {
        sum_multi_hop(n - 1, acc + n)
    } else {
        sum_multi_hop(n - 1, acc + n)
    }
}

pure fn is_even(n Int) Bool
    requires n >= 0
{
    if n == 0 { true } else { is_odd(n - 1) }
}

pure fn is_odd(n Int) Bool
    requires n >= 0
{
    if n == 0 { false } else { is_even(n - 1) }
}

pub fn main() Int {
    let s = sum_multi_hop(20000, 0)
    let bonus = if is_even(20000) && is_odd(20001) { 7 } else { 0 }
    s + bonus
}
"#,
    )
    .expect("write deep_tail.taut");

    for backend in ["mir", "kova"] {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, deep_tail_src.to_str().unwrap()])
            .output()
            .unwrap_or_else(|e| panic!("run --backend {} failed: {}", backend, e));
        assert!(
            out.status.success(),
            "run --backend {} failed:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("main() => 200010007"),
            "backend={} unexpected stdout:\n{}",
            backend,
            stdout
        );
    }

    // 2f. Wave 4: Full-language zero-cc executable (Float + Text + Record + Tuple + Enum + inout + 10 args)
    //     and `--lib static` / `--lib shared` C-ABI library builds!
    let full_src = dir.join("full_wave4.taut");
    fs::write(
        &full_src,
        r#"
record Pt { x Int, y Int }
enum Kind { A(Int), B(Int) }
fn inc(inout v Int, d Int) { v = v + d }
fn sum10(a0 Int, a1 Int, a2 Int, a3 Int, a4 Int, a5 Int, a6 Int, a7 Int, a8 Int, a9 Int) Int {
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9
}
fn eval_k(k Kind) Int {
    match k { Kind.A(x) => x * 2, Kind.B(y) => y + 1 }
}
pub fn main() Int {
    let f = 1.5 * 6.0 + 0.5
    print(f)
    print("wave4 ok")
    var acc = sum10(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
    inc(acc, 5)
    let p = Pt { x = 4, y = 6 }
    let t = (1, 2)
    acc + p.x + p.y + t.0 + t.1 + eval_k(Kind.A(5)) + (f.as!(Int))
}
"#,
    )
    .expect("write full_wave4.taut");
    let full_bin = dir.join("full_wave4_bin");
    let full_build = Command::new(taut_bin())
        .args([
            "build",
            full_src.to_str().unwrap(),
            "--backend",
            "kova",
            "-o",
            full_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build full_wave4");
    assert!(
        full_build.status.success(),
        "full_wave4 build failed:\n{}\n{}",
        String::from_utf8_lossy(&full_build.stdout),
        String::from_utf8_lossy(&full_build.stderr)
    );
    let full_run = Command::new(&full_bin).output().expect("exec full_wave4");
    assert!(full_run.status.success());
    let full_stdout = String::from_utf8_lossy(&full_run.stdout);
    assert!(full_stdout.contains("9.500000\n"), "stdout: {}", full_stdout);
    assert!(full_stdout.contains("wave4 ok\n"), "stdout: {}", full_stdout);
    // 55 + 5 + 4 + 6 + 1 + 2 + 10 + 9 = 92
    assert!(full_stdout.contains("main() => 92"), "stdout: {}", full_stdout);

    let lib_src = dir.join("math_lib.taut");
    fs::write(&lib_src, "pub fn add2(a Int, b Int) Int { a + b }\n").expect("write math_lib.taut");
    let static_a = dir.join("libmath_kova.a");
    let st_out = Command::new(taut_bin())
        .args([
            "build",
            lib_src.to_str().unwrap(),
            "--backend",
            "kova",
            "--lib",
            "static",
            "-o",
            static_a.to_str().unwrap(),
        ])
        .output()
        .expect("build static lib");
    assert!(
        st_out.status.success(),
        "static lib failed:\n{}\n{}",
        String::from_utf8_lossy(&st_out.stdout),
        String::from_utf8_lossy(&st_out.stderr)
    );
    let a_bytes = fs::read(&static_a).expect("read .a");
    assert_eq!(&a_bytes[..8], b"!<arch>\n");

    let shared_lib = dir.join(if cfg!(target_os = "macos") {
        "libmath_kova.dylib"
    } else {
        "libmath_kova.so"
    });
    let sh_out = Command::new(taut_bin())
        .args([
            "build",
            lib_src.to_str().unwrap(),
            "--backend",
            "kova",
            "--lib",
            "shared",
            "-o",
            shared_lib.to_str().unwrap(),
        ])
        .output()
        .expect("build shared lib");
    assert!(
        sh_out.status.success(),
        "shared lib failed:\n{}\n{}",
        String::from_utf8_lossy(&sh_out.stdout),
        String::from_utf8_lossy(&sh_out.stderr)
    );
    assert!(fs::metadata(&shared_lib).map(|m| m.len()).unwrap_or(0) > 1000);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_complete_match_const_patterns_cross_module_multi_backend_parity() {
    let dir = temp_dir("match_const_cross_mod");
    let ops_dir = dir.join("ops");
    fs::create_dir_all(&ops_dir).expect("create ops dir");
    fs::write(
        dir.join("taut.toml"),
        "[package]\nname = \"match_demo\"\nversion = \"0.1.0\"\n",
    )
    .expect("write taut.toml");
    fs::write(
        ops_dir.join("mod.taut"),
        r#"
pub const OP_ADD Int32 = 1i32
pub const OP_SUB Int32 = 2i32
pub const OP_AND Int32 = 10i32
pub const OP_OR Int32 = 11i32
pub const OP_XOR Int32 = 12i32
"#,
    )
    .expect("write ops/mod.taut");
    let main_path = dir.join("main.taut");
    fs::write(
        &main_path,
        r#"
import ops

pure fn dispatch_op(op Int32, a Int, b Int) Int
    requires a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000
{
    match op {
        0i32 => return 0
        ops.OP_ADD => a + b
        ops.OP_SUB => a - b
        ops.OP_AND..=ops.OP_XOR => a + b + 100
        _ => -1
    }
}

pub fn main() Int {
    let r0 = dispatch_op(0i32, 10, 5)
    let r1 = dispatch_op(ops.OP_ADD, 10, 5)
    let r2 = dispatch_op(ops.OP_SUB, 10, 5)
    let r3 = dispatch_op(ops.OP_OR, 10, 5)
    let r4 = dispatch_op(99i32, 10, 5)
    // 0 + 15 + 5 + 115 + (-1) = 134
    r0 + r1 + r2 + r3 + r4
}
"#,
    )
    .expect("write main.taut");

    let mut backends = vec!["mir", "jit", "aot"];
    if taut_kova::find_kova_binary().is_ok() {
        backends.push("kova");
    }
    for backend in backends {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, main_path.to_str().unwrap()])
            .output()
            .unwrap_or_else(|e| panic!("run --backend {} failed: {}", backend, e));
        assert!(
            out.status.success(),
            "cross-module const match failed on --backend {}:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("main() => 134"),
            "backend={} unexpected stdout:\n{}",
            backend,
            stdout
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_round5_a1_check_test_a2_comptime_a3_fmt_const_range_a4_qualified_variant_aot() {
    let dir = std::env::temp_dir().join(format!("taut_round5_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("interp")).unwrap();
    fs::create_dir_all(dir.join("pack")).unwrap();
    fs::write(
        dir.join("taut.toml"),
        "[package]\nname = \"round5_cli\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("pack/consts.taut"),
        r#"pub const M_FADD Int32 = 10i32
pub const M_FTRUNC Int32 = 15i32

comptime fn gen_helpers() Any {
    quote items {
        pub pure fn ct_double(x Int) Int {
            x * 2
        }
    }
}

comptime { gen_helpers() }
"#,
    )
    .unwrap();
    fs::write(
        dir.join("interp/eval.taut"),
        r#"pub enum EvalOutcome {
    Returned(Int)
    Trapped(Int)
}

pub fn eval_val(x Int) EvalOutcome {
    if x >= 0 {
        EvalOutcome.Returned(x)
    } else {
        EvalOutcome.Trapped(-x)
    }
}
"#,
    )
    .unwrap();
    let main_path = dir.join("main.taut");
    fs::write(
        &main_path,
        r#"import pack
import interp

pub fn classify(op Int32) Int {
    match op {
        pack.M_FADD..=pack.M_FTRUNC => 1
        _ => 0
    }
}

pub fn run_eval(x Int) Int {
    match interp.eval_val(x) {
        interp.Returned(v) => pack.ct_double(v)
        interp.Trapped(code) => -code
    }
}

pub fn main() Int {
    classify(12i32) + run_eval(21)
}
"#,
    )
    .unwrap();
    let bad_test_path = dir.join("broken_test.taut");
    fs::write(
        &bad_test_path,
        "@test\nfn bad_test() {\n    assert nonexistent_symbol_xyz() == 1\n}\n",
    )
    .unwrap();

    // A3: `taut fmt --check main.taut` must accept cross-module ConstRange (`pack.M_FADD..=pack.M_FTRUNC`)!
    let fmt_out = Command::new(taut_bin())
        .args(["fmt", "--check", main_path.to_str().unwrap()])
        .output()
        .expect("taut fmt --check");
    assert!(
        fmt_out.status.success(),
        "A3: taut fmt --check failed on cross-module ConstRange:\n{}\n{}",
        String::from_utf8_lossy(&fmt_out.stdout),
        String::from_utf8_lossy(&fmt_out.stderr)
    );

    // A1: `taut check broken_test.taut` inside a `taut.toml` package MUST fail closed (never silently skip!).
    let check_bad = Command::new(taut_bin())
        .args(["check", bad_test_path.to_str().unwrap()])
        .output()
        .expect("taut check broken_test.taut");
    assert!(
        !check_bad.status.success(),
        "A1: taut check broken_test.taut MUST NOT fail open!\n{}\n{}",
        String::from_utf8_lossy(&check_bad.stdout),
        String::from_utf8_lossy(&check_bad.stderr)
    );
    // Also `taut check <dir> --tests` must fail closed on `broken_test.taut`!
    let check_dir_tests = Command::new(taut_bin())
        .args(["check", dir.to_str().unwrap(), "--tests"])
        .output()
        .expect("taut check --tests");
    assert!(
        !check_dir_tests.status.success(),
        "A1: taut check --tests MUST check *_test.taut files!"
    );

    // Remove broken test file so production + AOT run cleanly.
    let _ = fs::remove_file(&bad_test_path);

    // A2 + A4: cross-module comptime-generated `pack.ct_double` + module-qualified `interp.Returned(v)`
    // must verify and run identically in BOTH JIT and LLVM AOT!
    for backend in ["jit", "aot"] {
        let run_out = Command::new(taut_bin())
            .args(["run", "--backend", backend, main_path.to_str().unwrap()])
            .output()
            .expect("taut run");
        assert!(
            run_out.status.success(),
            "A2/A4 failed on --backend {}:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&run_out.stdout),
            String::from_utf8_lossy(&run_out.stderr)
        );
        let stdout = String::from_utf8_lossy(&run_out.stdout);
        assert!(
            stdout.contains("main() => 43"),
            "backend={} unexpected stdout:\n{}",
            backend,
            stdout
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_backend_kova_wave5_heap_list_bytes_text_and_switch_parity() {
    if taut_kova::find_kova_binary().is_err() {
        return;
    }
    let dir = temp_dir("wave5_heap");
    let src_path = dir.join("heap_switch.taut");
    let src = r#"
record Counter {
    base Int
}

impl Counter {
    fn add_to(self, x Int) Int {
        self.base + x
    }
}

fn build_counter(b Int) Counter {
    Counter { base = b }
}

fn classify(k Int) Int {
    match k {
        0 => 10
        1 => 20
        2 => 30
        3 => 40
        _ => 5
    }
}

pub fn main() Int {
    var xs = List.filled(3, 7)
    xs.push(9)
    xs[0] = 11
    let c = build_counter(xs[0] + xs[1] + xs[2] + xs[3])
    let greeting = "kova-" ++ "v0.7"
    print(greeting)
    let sw = classify(0) + classify(1) + classify(2) + classify(3) + classify(99)
    // xs = [11, 7, 7, 9] -> sum=34; sw = 10+20+30+40+5 = 105; add_to(105) = 139; len("kova-v0.7")=9 -> 148
    c.add_to(sw) + len(greeting)
}
"#;
    fs::write(&src_path, src).expect("write heap_switch.taut");

    for backend in ["mir", "kova"] {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, src_path.to_str().unwrap()])
            .output()
            .unwrap_or_else(|e| panic!("run --backend {} failed: {}", backend, e));
        assert!(
            out.status.success(),
            "run --backend {} failed:\n{}\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("kova-v0.7\n") && stdout.contains("main() => 148"),
            "backend={} unexpected stdout:\n{}",
            backend,
            stdout
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_kova_default_backend_static_link_dyn_dispatch_parse_and_test_harness() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("kova_default_v10");
    let src_path = dir.join("app.taut");
    let out_bin = dir.join("app_bin");
    let src = r#"
pub trait Calc {
    pure fn step(self, x Int) Int
}

pub record Plus { k Int }
pub record Times { k Int }

impl Calc for Plus {
    pub pure fn step(self, x Int) Int { x + self.k }
}
impl Calc for Times {
    pub pure fn step(self, x Int) Int { x * self.k }
}

pub alias Small = Int where 1 <= self && self <= 10
pub record Pair {
    a Small
    b Int where self > a
}

pub fn main() Int {
    var ops List[dyn Calc] = []
    ops = push(ops, Plus { k = 5 })
    ops = push(ops, Times { k = 3 })
    let v = ops[1].step(ops[0].step(7))
    let p_ok = match Pair.parse(3, 8) {
        Ok(p) => p.a + p.b
        Err(c) => -c
    }
    let p_bad = match Pair.parse(9, 2) {
        Ok(p) => p.a
        Err(c) => c
    }
    let sat = (9223372036854775800).saturating_add(100)
    assert sat == 9223372036854775807
    // v = (7+5)*3 = 36, p_ok = 11, p_bad = 2 -> 49
    v + p_ok + p_bad
}
"#;
    let test_path = dir.join("app_test.taut");
    let test_src = r#"
@test
fn kova_runtime_harness_test() {
    var xs = [10, 20]
    xs.push(30)
    assert len(xs) == 3 && xs[2] == 30
    let s = "kova" ++ "-default"
    assert len(s) == 12
}
"#;
    fs::write(&src_path, src).expect("write app.taut");
    fs::write(&test_path, test_src).expect("write app_test.taut");

    // 1. Default `taut build` (NO `--backend` flag!) uses Kova by default!
    let mut bld_cmd = Command::new(taut_bin());
    bld_cmd.args(["build", src_path.to_str().unwrap(), "-o", out_bin.to_str().unwrap()]);
    if taut_kova::is_static_libkova_linked() {
        bld_cmd.env("KOVA_BIN", "/nonexistent/kova");
        bld_cmd.env("KOVA_LIB", "/nonexistent/libkova.dylib");
    }
    let bld = bld_cmd.output().expect("run default taut build");
    let bld_out = String::from_utf8_lossy(&bld.stdout);
    assert!(
        bld.status.success() && bld_out.contains("Kova Built"),
        "expected default `taut build` to use Kova:\nstdout:\n{}\nstderr:\n{}",
        bld_out,
        String::from_utf8_lossy(&bld.stderr)
    );
    let run = Command::new(&out_bin).output().expect("run built binary");
    assert!(run.status.success());
    let run_out = String::from_utf8_lossy(&run.stdout);
    assert!(run_out.contains("main() => 49"), "got stdout: {}", run_out);

    // 2. `taut test --backend kova` runs Perceus runtime-using tests cleanly!
    let tst = Command::new(taut_bin())
        .args(["test", "--backend", "kova", test_path.to_str().unwrap()])
        .output()
        .expect("run taut test --backend kova");
    let tst_out = String::from_utf8_lossy(&tst.stdout);
    assert!(
        tst.status.success() && tst_out.contains("test kova_runtime_harness_test ... ok"),
        "taut test --backend kova failed:\nstdout:\n{}\nstderr:\n{}",
        tst_out,
        String::from_utf8_lossy(&tst.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_kova_p0_taut_fn_prefix_width_ptr_rw_stack_ptr_of_and_c_call_ptr() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("kova_p0_sym_ptr_ccall");
    let src_path = dir.join("p0_test.taut");
    let kir_path = dir.join("p0_test.kir");
    let out_bin = dir.join("p0_bin");

    // 1. Real `import std.mem` (`mem.alloc`/`mem.memset`/`mem.memcpy`/`mem.memcmp`/`mem.free`)
    //    must emit `@taut_fn_memcpy` / `@taut_fn_free` and NEVER hijack libc `memcpy`/`free`!
    //    Also tests `@ffi.export("kova_c_exported_add")`, width-exact `ptr_read`/`ptr_write`,
    //    stack-slot `ptr_of`/`mut_ptr_of`, and native `c_fn_ptr` + `c_call_ptr`!
    let src = r#"
import std.ffi
import std.mem

@ffi.export("kova_c_exported_add")
pub fn exported_add(a Int, b Int) Int { a + b }

fn cb_mul_add(a Int, b Int, c Int) Int { a * b + c }

pub fn main() Int {
    // A. Real `std.mem.alloc/memset/memcpy/memcmp/free` (`taut_fn_memcpy`/`taut_fn_free` vs libc!)
    let mem_ok = unsafe {
        let a = mem.alloc(16)
        let b = mem.alloc(16)
        discard mem.memset(a, 0x42, 16)
        discard mem.memcpy(b, a as Ptr[UInt8], 16)
        let eq = mem.memcmp(a as Ptr[UInt8], b as Ptr[UInt8], 16)
        let v = (b as Ptr[UInt8]).add(7).read() as Int
        mem.free(a, 16)
        mem.free(b, 16)
        if eq == 0 && v == 66 { 41 } else { -1000 }
    }
    let sym_ok = mem_ok + exported_add(3, 4)

    // B. `ptr_of` / `mut_ptr_of` on stack locals initialized to 0 AND -1 (must NOT be NULL / value!)
    var z Int = 0
    var neg_i32 Int32 = -1 as Int32
    var b8 UInt8 = 0 as UInt8
    var s16 Int16 = -5 as Int16
    var f32v Float32 = 1.5 as Float32
    unsafe {
        let pz = MutPtr.of(z)
        assert !pz.is_null()
        pz.write(12345)
        MutPtr.of(neg_i32).write(42 as Int32)
        MutPtr.of(b8).write(200 as UInt8)
        MutPtr.of(s16).write(-300 as Int16)
        MutPtr.of(f32v).write(6.25 as Float32)
    }
    let r_z = unsafe { Ptr.of(z).read() }
    let r_i32 = unsafe { Ptr.of(neg_i32).read() as Int }
    let r_b8 = unsafe { Ptr.of(b8).read() as Int }
    let r_s16 = unsafe { Ptr.of(s16).read() as Int }
    let r_f32 = unsafe { Ptr.of(f32v).read() }
    assert z == 12345 && r_z == 12345
    assert (neg_i32 as Int) == 42 && r_i32 == 42
    assert (b8 as Int) == 200 && r_b8 == 200
    assert (s16 as Int) == -300 && r_s16 == -300
    assert r_f32 > 6.24 && r_f32 < 6.26 && (f32v as Float) > 6.24 && (f32v as Float) < 6.26

    // C. Width-exact `ptr_write` / `ptr_read` into a packed 16-byte buffer (ZERO adjacent byte clobber!)
    var buf = Bytes.filled(16, 170) // 0xAA sentinel everywhere
    let packed_ok = ffi.with_bytes_slice(buf, |base, _n| {
        unsafe {
            let p_u8 = base as MutPtr[UInt8]
            p_u8.add(1).write(0x55 as UInt8)
            let p_i16 = p_u8.add(4) as MutPtr[Int16]
            p_i16.write(-1234 as Int16)
            let p_i32 = p_u8.add(8) as MutPtr[Int32]
            p_i32.write(0x12345678 as Int32)
            let p_f32 = p_u8.add(12) as MutPtr[Float32]
            p_f32.write(3.5 as Float32)

            // Neighbor sentinels MUST remain 0xAA (170)!
            assert (p_u8.read() as Int) == 170
            assert (p_u8.add(1).read() as Int) == 85
            assert (p_u8.add(2).read() as Int) == 170
            assert (p_u8.add(3).read() as Int) == 170
            assert (p_i16.read() as Int) == -1234
            assert (p_u8.add(6).read() as Int) == 170
            assert (p_u8.add(7).read() as Int) == 170
            assert (p_i32.read() as Int) == 305419896
            let fv = p_f32.read()
            assert fv > 3.49 && fv < 3.51
            100
        }
    })

    // D. Native volatile read/write via D-37 MIR (`load.volatile.*` / `store.volatile`)
    var vreg Int32 = 10 as Int32
    let v_after = unsafe {
        let vp = MutPtr.of(vreg)
        vp.write_volatile(77 as Int32)
        (vp as Ptr[Int32]).read_volatile() as Int
    }
    assert v_after == 77 && (vreg as Int) == 77

    // E. Native indirect C function pointer call `c_fn_ptr` + `c_call_ptr`
    let fp = c_fn_ptr(cb_mul_add)
    let ccall_r = unsafe { c_call_ptr(fp, 6, 7, 8) }
    assert ccall_r == 50

    // sym_ok = 31 + 10 + 7 = 48; packed_ok = 100; ccall_r = 50 -> 198
    sym_ok + packed_ok + ccall_r
}
"#;
    fs::write(&src_path, src).expect("write p0_test.taut");

    let bld = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            out_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build p0_test with kova");
    assert!(
        bld.status.success(),
        "kova p0 build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&bld.stdout),
        String::from_utf8_lossy(&bld.stderr)
    );

    let kir_text = fs::read_to_string(&kir_path).expect("read p0_test.kir");
    assert!(
        kir_text.contains("fn @taut_fn_memcpy(") && kir_text.contains("fn @taut_fn_free("),
        "expected `taut_fn_` prefix on normal Taut functions:\n{}",
        kir_text
    );
    assert!(
        kir_text.contains("fn @kova_c_exported_add("),
        "expected unprefixed `@ffi.export` symbol:\n{}",
        kir_text
    );
    // D-37 single-source width-typed MIR lowers ALL pointer reads/writes (including volatile
    // and Float32) to native KIR `load[.volatile].{i8,i16,i32,f32}` / `store[.volatile]` with
    // ZERO legacy `@kova_taut_ptr_{read,write}_*` C shim calls!
    assert!(
        kir_text.contains("load.i8 ")
            && kir_text.contains("load.i16 ")
            && kir_text.contains("load.i32 ")
            && kir_text.contains("load.f32 ")
            && kir_text.contains("ftrunc.f32 ")
            && kir_text.contains("fext.f64 ")
            && kir_text.contains("load.volatile.i32 ")
            && kir_text.contains("store.volatile "),
        "expected D-37 native width-typed & volatile KIR loads/stores:\n{}",
        kir_text
    );
    assert!(
        !kir_text.contains("@kova_taut_ptr_write_") && !kir_text.contains("@kova_taut_ptr_read_"),
        "D-37 native lowering should eliminate legacy C ptr_read/ptr_write shims:\n{}",
        kir_text
    );

    let run = Command::new(&out_bin).output().expect("exec p0_bin");
    let run_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && run_out.contains("main() => 198"),
        "kova p0_bin execution failed: status={:?}\nstdout:\n{}\nstderr:\n{}",
        run.status,
        run_out,
        String::from_utf8_lossy(&run.stderr)
    );

    #[cfg(not(windows))]
    {
        let pair_c = dir.join("pair_helper.c");
        fs::write(
            &pair_c,
            "#include <stdint.h>\ntypedef struct { int64_t r0; int64_t r1; } p2_t;\nstatic p2_t mk_p2(int64_t a, int64_t b) { p2_t p = { a + b, a - b }; return p; }\nint64_t kova_test_pair_fp(void) { return (int64_t)(uintptr_t)&mk_p2; }\n",
        )
        .expect("write pair_helper.c");
        let pair_taut = dir.join("pair_test.taut");
        fs::write(
            &pair_taut,
            "import std.ffi\n@ffi.c_src(\"pair_helper.c\")\nextern \"C\" fn kova_test_pair_fp() Int\npub fn main() Int {\n    let fp = unsafe { kova_test_pair_fp() }\n    let (s, d) = unsafe { c_call_ptr_pair(fp, 50, 8) }\n    s * 100 + d\n}\n",
        )
        .expect("write pair_test.taut");
        let pair_bin = dir.join("pair_bin");
        let pbld = Command::new(taut_bin())
            .args([
                "build",
                pair_taut.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                pair_bin.to_str().unwrap(),
            ])
            .output()
            .expect("build pair_test with kova");
        assert!(
            pbld.status.success(),
            "kova pair_test build failed:\n{}\n{}",
            String::from_utf8_lossy(&pbld.stdout),
            String::from_utf8_lossy(&pbld.stderr)
        );
        let prun = Command::new(&pair_bin).output().expect("exec pair_bin");
        let pout = String::from_utf8_lossy(&prun.stdout);
        assert!(
            prun.status.success() && pout.contains("main() => 5842"),
            "kova pair_bin failed: status={:?}\nstdout:\n{}\nstderr:\n{}",
            prun.status,
            pout,
            String::from_utf8_lossy(&prun.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_kova_obj_cache_hit_and_opt_sanitize_isolation() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("kova_obj_cache_iso");
    let src_path = dir.join("cache_mod.taut");
    let obj_o2_a = dir.join("out_o2_a.o");
    let obj_o2_b = dir.join("out_o2_b.o");
    let obj_o3 = dir.join("out_o3.o");
    let obj_san = dir.join("out_san.o");
    let cache_dir = dir.join("build_cache");

    let src = r#"
pub pure fn poly_sum(n Int) Int {
    var acc = 0
    var i = 1
    while i <= n {
        acc = acc.wrapping_add(i.wrapping_mul(i))
        i += 1
    }
    acc
}

pub fn main() Int {
    poly_sum(50)
}
"#;
    fs::write(&src_path, src).expect("write cache_mod.taut");

    // 1. Cold `--lib obj` build populates `obj_v1_kova_*` cache in `TAUT_BUILD_CACHE_DIR`
    let b1 = Command::new(taut_bin())
        .env("TAUT_BUILD_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_SANITIZE")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--lib",
            "obj",
            "--opt",
            "O2",
            "-o",
            obj_o2_a.to_str().unwrap(),
        ])
        .output()
        .expect("cold kova obj build");
    assert!(
        b1.status.success() && obj_o2_a.is_file(),
        "cold kova obj build failed:\n{}\n{}",
        String::from_utf8_lossy(&b1.stdout),
        String::from_utf8_lossy(&b1.stderr)
    );
    let count_obj_cache = || -> usize {
        fs::read_dir(&cache_dir)
            .map(|rd| {
                rd.filter_map(Result::ok)
                    .filter(|e| {
                        e.file_name()
                            .to_string_lossy()
                            .starts_with("obj_v1_kova_")
                    })
                    .count()
            })
            .unwrap_or(0)
    };
    assert_eq!(
        count_obj_cache(),
        1,
        "expected exactly 1 content-addressed obj_v1_kova_* entry after cold build"
    );

    // 2. Warm `--lib obj` build with identical flags MUST hit the exact same cache entry!
    let b2 = Command::new(taut_bin())
        .env("TAUT_BUILD_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_SANITIZE")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--lib",
            "obj",
            "--opt",
            "O2",
            "-o",
            obj_o2_b.to_str().unwrap(),
        ])
        .output()
        .expect("warm kova obj build");
    assert!(
        b2.status.success() && obj_o2_b.is_file(),
        "warm kova obj build failed:\n{}\n{}",
        String::from_utf8_lossy(&b2.stdout),
        String::from_utf8_lossy(&b2.stderr)
    );
    assert_eq!(
        fs::read(&obj_o2_a).unwrap(),
        fs::read(&obj_o2_b).unwrap(),
        "warm obj cache hit must produce byte-identical object file"
    );
    assert_eq!(count_obj_cache(), 1, "warm hit must not create duplicate cache files");

    // 3. Changing `--opt O3` and `TAUT_SANITIZE=address` MUST isolate cache keys!
    let b3 = Command::new(taut_bin())
        .env("TAUT_BUILD_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_SANITIZE")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--lib",
            "obj",
            "--opt",
            "O3",
            "-o",
            obj_o3.to_str().unwrap(),
        ])
        .output()
        .expect("kova O3 obj build");
    assert!(b3.status.success() && obj_o3.is_file());
    assert_eq!(count_obj_cache(), 2, "--opt O3 must have a distinct obj cache key from O2");

    let b4 = Command::new(taut_bin())
        .env("TAUT_BUILD_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env("TAUT_SANITIZE", "address")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--lib",
            "obj",
            "--opt",
            "O2",
            "-o",
            obj_san.to_str().unwrap(),
        ])
        .output()
        .expect("kova sanitized obj build");
    assert!(b4.status.success() && obj_san.is_file());
    assert_eq!(
        count_obj_cache(),
        3,
        "TAUT_SANITIZE=address must isolate obj cache key from unsanitized build"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_kova_flat_pod_inline_containers_and_formal_static_facts() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("kova_flat_pod_facts");
    let src_path = dir.join("pod_facts.taut");
    let kir_path = dir.join("pod_facts.kir");
    let kova_bin = dir.join("pod_facts_kova");
    let llvm_bin = dir.join("pod_facts_llvm");

    let src = r#"
pub record Tick {
    ts    Int
    price Int
    qty   Int
}

pure fn score_tick(p Int, q Int) Int {
    p.wrapping_mul(q)
}

fn bump_all(inout xs List[Int], delta Int) {
    var i = 0
    let n = len(xs)
    while i < n {
        xs[i] = xs[i] + delta
        i += 1
    }
}

pub fn main() Int {
    var ticks List[Tick] = []
    var i = 0
    while i < 64 {
        ticks = push(ticks, Tick { ts = i, price = i * 3 + 10, qty = (i & 7) + 1 })
        i += 1
    }
    var sum = 0
    var j = 0
    while j < 64 {
        let t = ticks[j]
        let np = t.price + 2
        ticks[j] = Tick { ts = t.ts, price = np, qty = t.qty }
        sum = sum.wrapping_add(score_tick(np, t.qty))
        j += 1
    }
    var nums = List.filled(32, 5)
    bump_all(nums, 3)
    var k = 0
    while k < 32 {
        sum = sum.wrapping_add(nums[k])
        k += 1
    }
    sum
}
"#;
    fs::write(&src_path, src).expect("write pod_facts.taut");

    let kb = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            kova_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build pod_facts with kova");
    assert!(
        kb.status.success(),
        "kova pod_facts build failed:\n{}\n{}",
        String::from_utf8_lossy(&kb.stdout),
        String::from_utf8_lossy(&kb.stderr)
    );

    let kir = fs::read_to_string(&kir_path).expect("read pod_facts.kir");
    assert!(
        kir.contains("@kova_taut_flat_pod_list_new")
            && (kir.contains("@__kova_mk_flat_pod_push_slow_3")
                || kir.contains("@__kova_mk_flat_pod_push_vals_uniq_3")
                || kir.contains("@__kova_mk_flat_pod_push_vals_3")
                || kir.contains("@__kova_mk_flat_pod_push_3")),
        "expected unboxed flat-POD list & merged/promoted push in KIR:\n{}",
        kir
    );
    assert!(
        !kir.contains(" = freeze."),
        "expected zero redundant `freeze` copy instructions in KIR:\n{}",
        kir
    );
    assert!(
        kir.contains("noalias ptr<as0> %p0")
            && kir.contains("call.readonly.i64 @taut_fn_score_tick")
            && kir.contains("@kova_taut_ensure_unique")
            && kir.contains("@kova_taut_rc_dec"),
        "expected formal static facts (`noalias`, `.readonly`, entry-uniquify, scope-exit rc_dec) in KIR:\n{}",
        kir
    );
    assert!(
        !kir.contains("@kova_taut_index_get_i64") && !kir.contains("@kova_taut_index_set_i64"),
        "expected 100% inline container load/store (ZERO C index_get/index_set calls) in KIR:\n{}",
        kir
    );

    let lb = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            llvm_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build pod_facts with llvm");
    assert!(lb.status.success(), "llvm build failed");

    let krun = Command::new(&kova_bin).output().expect("run kova pod_facts");
    let lrun = Command::new(&llvm_bin).output().expect("run llvm pod_facts");
    assert!(krun.status.success() && lrun.status.success());
    let kline = String::from_utf8_lossy(&krun.stdout)
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    let lline = String::from_utf8_lossy(&lrun.stdout)
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    assert_eq!(kline, lline, "Kova vs LLVM parity mismatch on flat-POD + inline containers");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_kova_ssa_diamond_unboxed_scalar_rec_dead_return_and_field_reclaim() {
    if taut_kova::find_kova_binary().is_err() {
        return;
    }
    let dir = temp_dir("kova_ssa_opt");
    let src_path = dir.join("ssa_opt_check.taut");
    let kir_path = dir.join("ssa_opt_check.kir");
    let kova_bin = dir.join("ssa_opt_kova");
    let llvm_bin = dir.join("ssa_opt_llvm");
    fs::write(
        &src_path,
        r#"
record Counter {
    state Int
}

impl Counter {
    pub pure fn new(s Int) Counter {
        Counter { state = s }
    }
    pub pure fn step(inout self) Int {
        let nxt = self.state.wrapping_add(17)
        self.state = nxt
        nxt
    }
}

record Holder {
    buf List[Int]
}

impl Holder {
    pub pure fn reset(inout self, n Int) Option[Int] {
        var fresh = List.filled(n, 7)
        fresh[0] = n
        self.buf = fresh
        Some(n)
    }
}

pure fn sort3_branchless(inout xs List[Int]) {
    if len(xs) < 3 {
        return
    }
    var a = xs[0]
    var b = xs[1]
    var c = xs[2]
    if b < a {
        let t = a
        a = b
        b = t
    }
    if c < a {
        let t = a
        a = c
        c = t
    }
    if c < b {
        let t = b
        b = c
        c = t
    }
    xs[0] = a
    xs[1] = b
    xs[2] = c
}

pub fn main() Int {
    var ctr = Counter.new(10)
    var acc = 0
    var i = 0
    while i < 8 {
        acc = acc.wrapping_add(ctr.step())
        i += 1
    }
    var h = Holder { buf = List.filled(4, 1) }
    discard h.reset(6)
    var xs = [9, 2, 5]
    sort3_branchless(xs)
    let out = acc + h.buf[0] + h.buf[1] + xs[0] * 100 + xs[1] * 10 + xs[2]
    print(out)
    0
}
"#,
    )
    .expect("write ssa_opt_check.taut");

    let kb = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O2",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            kova_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build ssa_opt_check with kova");
    assert!(
        kb.status.success(),
        "kova ssa_opt_check build failed:\n{}\n{}",
        String::from_utf8_lossy(&kb.stdout),
        String::from_utf8_lossy(&kb.stderr)
    );

    let kir = fs::read_to_string(&kir_path).expect("read ssa_opt_check.kir");
    assert!(
        kir.contains("select.i64"),
        "expected branchless KIR `select.i64` diamond if-conversion in KIR:\n{}",
        kir
    );
    assert!(
        kir.contains("fn @taut_fn___m__Counter__new(i64) -> (i64)"),
        "expected 1-word `Counter` record unboxed to pure `i64` in KIR:\n{}",
        kir
    );
    assert!(
        !kir.contains(" = freeze."),
        "expected zero redundant `freeze` instructions in KIR:\n{}",
        kir
    );
    // `Holder.reset` returns `Option[Int]` which is discarded by `main`, AND replaces `self.buf`
    // with a fresh list -> expect zero `kova_taut_alloc_words` inside `reset` and `rc_dec` of old `self.buf`!
    let reset_idx = kir.find("fn @taut_fn___m__Holder__reset").expect("Holder.reset in KIR");
    let reset_end = kir[reset_idx..].find("\n}\n").map(|o| reset_idx + o + 3).unwrap_or(kir.len());
    let reset_kir = &kir[reset_idx..reset_end];
    assert!(
        !reset_kir.contains("@kova_taut_alloc_words"),
        "expected dead-return `Some(n)` allocation elided in `Holder.reset`:\n{}",
        reset_kir
    );
    assert!(
        reset_kir.contains("@kova_taut_rc_dec"),
        "expected old `self.buf` reclaimed via `@kova_taut_rc_dec` in `Holder.reset`:\n{}",
        reset_kir
    );

    let lb = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            llvm_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build ssa_opt_check with llvm");
    assert!(lb.status.success(), "llvm build failed");

    let krun = Command::new(&kova_bin).output().expect("run kova ssa_opt_check");
    let lrun = Command::new(&llvm_bin).output().expect("run llvm ssa_opt_check");
    assert!(krun.status.success() && lrun.status.success());
    let kline = String::from_utf8_lossy(&krun.stdout).lines().next().unwrap_or("").to_string();
    let lline = String::from_utf8_lossy(&lrun.stdout).lines().next().unwrap_or("").to_string();
    assert_eq!(kline, lline, "Kova vs LLVM parity mismatch on ssa_opt_check");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_kova_mvs_cow_extract_aliasing_and_flat_i32_discard_pop() {
    let dir = temp_dir("mvs_cow");
    let src_path = dir.join("mvs_cow.taut");
    let kir_path = dir.join("mvs_cow.kir");
    let kova_o0 = dir.join("mvs_kova_o0");
    let kova_o2 = dir.join("mvs_kova_o2");
    let llvm_o2 = dir.join("mvs_llvm_o2");

    let src = r#"
record Box { v Int }
record Holder { items List[Box], tags List[Int32] }
enum Wrap { Boxed(List[Box]), Empty }

pure fn bump(inout xs List[Box], val Int) { xs[0] = Box { v = val } }
pure fn bump_i32(inout xs List[Int32], val Int32) { xs[0] = val }
pure fn get_items(h Holder) List[Box] { h.items }
pure fn get_env0(envs List[List[Box]]) List[Box] { envs[0] }
pure fn mutate_byval(xs List[Box], val Int) Int {
    var cp = xs
    cp[0] = Box { v = val }
    cp[0].v
}
pure fn pick_box_list(a List[Box], b List[Box], take_a Bool) List[Box] {
    if take_a { a } else { b }
}

pub fn main() Int {
    // 1. LoadIndex -> StoreLocal -> inout mutation (exact P0 repro)
    var base List[Box] = [Box { v = 10 }]
    var envs List[List[Box]] = [base, [], []]
    var e1 = envs[0]
    bump(e1, 1)
    var e2 = envs[0]
    assert e2[0].v == 10 && e1[0].v == 1

    // 2. AllocList live-local preservation
    var base2 List[Box] = [Box { v = 20 }]
    var envs2 List[List[Box]] = [base2]
    bump(base2, 22)
    assert envs2[0][0].v == 20 && base2[0].v == 22

    // 3. FieldLoad -> StoreLocal -> inout mutation (List[Box] + 4B List[Int32])
    var h = Holder { items = [Box { v = 30 }], tags = [300.as(Int32), 301.as(Int32)] }
    var hi = h.items
    bump(hi, 33)
    assert h.items[0].v == 30 && hi[0].v == 33
    var ht = h.tags
    bump_i32(ht, 999.as(Int32))
    assert (h.tags[0].as!(Int)) == 300 && (ht[0].as!(Int)) == 999

    // 4. TupleLoad & EnumFieldLoad extraction + mutation
    let tup = (h.items, 7)
    var ti = tup.0
    bump(ti, 44)
    assert h.items[0].v == 30 && tup.0[0].v == 30 && ti[0].v == 44

    let w = Wrap.Boxed(h.items)
    match w {
        Boxed(wi) => {
            var wi2 = wi
            bump(wi2, 55)
            assert wi2[0].v == 55
        }
        Empty => {}
    }
    assert h.items[0].v == 30

    // 5. Direct return of FieldLoad / LoadIndex + caller mutation
    var ret_h = get_items(h)
    bump(ret_h, 66)
    assert h.items[0].v == 30 && ret_h[0].v == 66

    var ret_e = get_env0(envs)
    bump(ret_e, 77)
    assert envs[0][0].v == 10 && ret_e[0].v == 77

    // 6. By-value call with LoadIndex / FieldLoad
    let mv1 = mutate_byval(envs[0], 88)
    let mv2 = mutate_byval(h.items, 89)
    assert mv1 == 88 && mv2 == 89
    assert envs[0][0].v == 10 && h.items[0].v == 30

    // 7. 4B List[Int32] push / StoreIndex / discard-pop inline shrink (both local & field)
    var i32s = List.filled(4, (-5).as!(Int32))
    i32s.push(42.as(Int32))
    i32s[1] = (-12345).as!(Int32)
    assert len(i32s) == 5 && (i32s[0].as!(Int)) == -5 && (i32s[1].as!(Int)) == -12345 && (i32s[4].as!(Int)) == 42
    discard i32s.pop()
    assert len(i32s) == 4 && (i32s[3].as!(Int)) == -5

    var h2 = Holder { items = [Box { v = 30 }], tags = [300.as(Int32), 301.as(Int32)] }
    // 8. Read-only snapshot `saved_ro = h2.items` MUST survive subsequent in-place `bump(h2.items, 99)`!
    let saved_ro = h2.items
    bump(h2.items, 99)
    assert saved_ro[0].v == 30 && h2.items[0].v == 99
    discard h2.tags.pop()
    assert len(h2.tags) == 1 && (h2.tags[0].as!(Int)) == 300

    // 9. Kova Stage-1 repro: nested `if` / loop `BlockParam` (Phi) merging live local & `LoadIndex` (rc == 1)!
    var base_env List[Box] = [Box { v = 99 }]
    var block_envs List[List[Box]] = [[Box { v = 10 }], [Box { v = 20 }], []]
    var bi = 0
    while bi < 3 {
        var cur = if bi == 0 {
            base_env
        } else {
            let pid = bi - 1
            if len(block_envs[pid]) == 1 { block_envs[pid] } else { base_env }
        }
        bump(cur, 100 + bi)
        assert cur[0].v == 100 + bi
        bi += 1
    }
    assert base_env[0].v == 99 && block_envs[0][0].v == 10 && block_envs[1][0].v == 20

    // 10. `match` merge & `pick_box_list` (pure readonly Ptr-returning fn) MVS CoW aliasing
    var sel_m = match bi {
        3 => block_envs[0]
        _ => base_env
    }
    bump(sel_m, 777)
    assert sel_m[0].v == 777 && block_envs[0][0].v == 10

    var picked = pick_box_list(base_env, block_envs[0], true)
    bump(picked, 888)
    assert picked[0].v == 888 && base_env[0].v == 99

    let ans = e2[0].v + h.items[0].v + (h.tags[0].as!(Int))
    print(ans)
    ans
}
"#;
    fs::write(&src_path, src).expect("write mvs_cow.taut");

    let has_kova = taut_kova::is_kova_available();

    // Always verify KIR emission & compile-time MVS/RC soundness validator (works even without `kova` binary)
    let emit_obj_dummy = dir.join("mvs_llvm_obj.o");
    let emit_kb = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--lib",
            "obj",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            "-o",
            emit_obj_dummy.to_str().unwrap(),
        ])
        .output()
        .expect("emit KIR for mvs_cow");
    assert!(
        emit_kb.status.success(),
        "taut build --emit-kir failed:\n{}\n{}",
        String::from_utf8_lossy(&emit_kb.stdout),
        String::from_utf8_lossy(&emit_kb.stderr)
    );

    if has_kova {
        for (opt, out_bin) in [("O0", &kova_o0), ("O2", &kova_o2)] {
            let kb = Command::new(taut_bin())
                .env("TAUT_NO_CACHE", "1")
                .args([
                    "build",
                    src_path.to_str().unwrap(),
                    "--backend",
                    "kova",
                    "--opt",
                    opt,
                    "-o",
                    out_bin.to_str().unwrap(),
                ])
                .output()
                .expect("build mvs_cow with kova");
            assert!(
                kb.status.success(),
                "kova {} build failed:\n{}\n{}",
                opt,
                String::from_utf8_lossy(&kb.stdout),
                String::from_utf8_lossy(&kb.stderr)
            );
        }
    }

    let kir = fs::read_to_string(&kir_path).expect("read mvs_cow.kir");
    assert!(
        kir.contains("@kova_taut_rc_inc"),
        "expected MVS CoW `@kova_taut_rc_inc` for LoadIndex/FieldLoad extractions:\n{}",
        kir
    );
    assert!(
        kir.contains("load.i32 ") && kir.contains("trunc.i32 ") && kir.contains("@__kova_mk_flat_i32_push"),
        "expected 4-byte packed `List[Int32]` KIR lowering:\n{}",
        kir
    );
    assert!(
        kir.contains("@__kova_mk_list_pop_shrink"),
        "expected inline `@__kova_mk_list_pop_shrink` for `discard i32s.pop()`:\n{}",
        kir
    );

    let lb = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            llvm_o2.to_str().unwrap(),
        ])
        .output()
        .expect("build mvs_cow with llvm");
    assert!(lb.status.success(), "llvm build failed");

    let run_first_line = |p: &std::path::Path| -> String {
        let r = Command::new(p).output().expect("run binary");
        assert!(
            r.status.success(),
            "binary {:?} failed:\nstdout={}\nstderr={}",
            p,
            String::from_utf8_lossy(&r.stdout),
            String::from_utf8_lossy(&r.stderr)
        );
        String::from_utf8_lossy(&r.stdout)
            .lines()
            .next()
            .unwrap_or("")
            .to_string()
    };
    let l_out = run_first_line(&llvm_o2);
    assert_eq!(l_out, "340");
    if has_kova {
        assert_eq!(run_first_line(&kova_o0), l_out, "Kova -O0 MVS CoW mismatch");
        assert_eq!(run_first_line(&kova_o2), l_out, "Kova -O2 MVS CoW mismatch");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_wasm32_pure_taut_scalar_loop_record_zero_c11_and_exec_parity() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("kova_wasm32_pure");
    let src_path = dir.join("wasm_pure.taut");
    let kir_path = dir.join("wasm_pure.kir");
    let wasm_path = dir.join("wasm_pure.wasm");
    fs::write(
        &src_path,
        r#"
import std.ffi

record Vec2 {
    x Int
    y Int
}

fn dot_scaled(p Vec2, k Int) Int {
    p.x * k + p.y
}

@ffi.export("sum_to")
pub fn sum_to(n Int) Int {
    var acc = 0
    var i = 1
    while i <= n {
        acc = acc.wrapping_add(i)
        i = i.wrapping_add(1)
    }
    acc
}

@ffi.export("narrow_mix")
pub fn narrow_mix(a UInt8, b Int8) Int {
    let u = a.wrapping_add(100u8).as!(Int)
    let s = b.wrapping_sub(5i8).as!(Int)
    u + s
}

@ffi.export("vec_step_sum")
pub fn vec_step_sum(n Int) Int {
    var p = Vec2 { x = 0, y = 1 }
    var i = 0
    while i < n {
        p.x = p.x + i
        p.y = p.y + 2
        i = i + 1
    }
    dot_scaled(p, 3)
}

@ffi.export("float_scale")
pub fn float_scale(x Float, y Float) Float {
    (x + y) * 2.0
}
"#,
    )
    .expect("write wasm_pure.taut");

    let mut build_args = vec![
        "build",
        src_path.to_str().unwrap(),
        "--backend",
        "kova",
        "--target",
        "wasm32",
        "--opt",
        "O2",
        "--emit-kir",
        kir_path.to_str().unwrap(),
        "-o",
        wasm_path.to_str().unwrap(),
    ];
    let has_z3 = Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if has_z3 {
        build_args.push("--validate-lowering");
    }
    let out = Command::new(taut_bin())
        .env("TAUT_NO_CACHE", "1")
        .args(&build_args)
        .output()
        .expect("run taut build --backend kova --target wasm32");
    assert!(
        out.status.success(),
        "Kova wasm32 build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // 1. Verify valid WebAssembly v1 magic + version header (`\0asm\x01\0\0\0`)
    let wasm_bytes = fs::read(&wasm_path).expect("read wasm_pure.wasm");
    assert!(
        wasm_bytes.len() >= 8 && &wasm_bytes[..8] == b"\0asm\x01\0\0\0",
        "invalid wasm32 binary header ({} bytes)",
        wasm_bytes.len()
    );

    // 2. Verify zero C11 runtime dependency in emitted KIR
    let kir_txt = fs::read_to_string(&kir_path).expect("read wasm_pure.kir");
    assert!(
        !kir_txt.contains("extern fn @kova_taut_") && !kir_txt.contains("extern fn @taut_"),
        "pure-Taut Kova wasm32 route must have ZERO C11 runtime externs:\n{}",
        kir_txt
    );

    // 3. Negative control: `--target wasm32 --lib static` fails closed with clear message
    let bad_static = dir.join("bad_wasm.a");
    let bad_out = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--target",
            "wasm32",
            "--lib",
            "static",
            "-o",
            bad_static.to_str().unwrap(),
        ])
        .output()
        .expect("run invalid wasm32 --lib static");
    assert!(
        !bad_out.status.success(),
        "expected --target wasm32 --lib static to fail closed"
    );

    // 4. Execution parity via `node` (V8 WebAssembly) when present on host
    if Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let script = r#"
const fs = require("fs");
const bytes = fs.readFileSync(process.argv[1]);
const mod = new WebAssembly.Module(bytes);
const imports = WebAssembly.Module.imports(mod);
if (imports.length !== 0) {
  console.error("UNEXPECTED_IMPORTS:", JSON.stringify(imports));
  process.exit(2);
}
const inst = new WebAssembly.Instance(mod);
const ex = inst.exports;
const s10 = ex.sum_to(10n);
const nm = ex.narrow_mix(200n, -125n); // (200+100)&255 = 44; (-125-5) as i8 = 126 -> 170
const vs = ex.vec_step_sum(5n);        // x = 0+1+2+3+4 = 10, y = 1+10 = 11 -> 10*3 + 11 = 41
const buf = new ArrayBuffer(8);
const f64 = new Float64Array(buf);
const i64 = new BigInt64Array(buf);
const toBits = (x) => { f64[0] = x; return i64[0]; };
const fromBits = (b) => { i64[0] = b; return f64[0]; };
const fsRes = fromBits(ex.float_scale(toBits(1.5), toBits(2.25)));
console.log(`ok:${s10}:${nm}:${vs}:${fsRes}`);
"#;
        let node_out = Command::new("node")
            .args(["-e", script, wasm_path.to_str().unwrap()])
            .output()
            .expect("run node wasm32 parity");
        assert!(
            node_out.status.success(),
            "node wasm32 execution failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&node_out.stdout),
            String::from_utf8_lossy(&node_out.stderr)
        );
        let txt = String::from_utf8_lossy(&node_out.stdout).trim().to_string();
        assert_eq!(txt, "ok:55:170:41:7.5", "unexpected node wasm32 results");
    }

    // 5. Execution parity via `wasmtime` when present on host
    if Command::new("wasmtime")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let wt1 = Command::new("wasmtime")
            .args(["--invoke", "sum_to", wasm_path.to_str().unwrap(), "10"])
            .output()
            .expect("wasmtime sum_to");
        assert!(wt1.status.success(), "wasmtime sum_to failed: {}", String::from_utf8_lossy(&wt1.stderr));
        assert_eq!(String::from_utf8_lossy(&wt1.stdout).trim(), "55");

        let wt2 = Command::new("wasmtime")
            .args(["--invoke", "vec_step_sum", wasm_path.to_str().unwrap(), "5"])
            .output()
            .expect("wasmtime vec_step_sum");
        assert!(wt2.status.success(), "wasmtime vec_step_sum failed: {}", String::from_utf8_lossy(&wt2.stderr));
        assert_eq!(String::from_utf8_lossy(&wt2.stdout).trim(), "41");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn kova_multi_package_split_obj_cache_edit_1l_and_parity() {
    if !taut_kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("kova_split_pkg_cache");
    let pkg_math_dir = dir.join("pkg_math");
    let pkg_fmt_dir = dir.join("pkg_fmt");
    let cache_dir = dir.join("build_cache");
    fs::create_dir_all(&pkg_math_dir).expect("mkdir pkg_math");
    fs::create_dir_all(&pkg_fmt_dir).expect("mkdir pkg_fmt");

    fs::write(
        dir.join("taut.toml"),
        "[package]\nname = \"splitdemo\"\nversion = \"0.1.0\"\n",
    )
    .expect("write taut.toml");

    fs::write(
        pkg_math_dir.join("math.taut"),
        r#"
pub record BoxRec {
    label Text
    vals List[Int]
}

pub pure fn add_bias(x Int) Int {
    x.wrapping_add(7)
}

pub fn build_sum(n Int) Int {
    var xs List[Int] = []
    var i = 0
    while i < n {
        xs.push(add_bias(i))
        i += 1
    }
    let b = BoxRec { label = "math_pkg_tag", vals = xs }
    var acc = b.label.len()
    var j = 0
    while j < b.vals.len() {
        acc += b.vals[j]
        j += 1
    }
    acc
}
"#,
    )
    .expect("write pkg_math/math.taut");

    fs::write(
        pkg_fmt_dir.join("fmt.taut"),
        r#"
pub record TagRec {
    prefix Text
    nums List[Int]
}

pub fn format_score(seed Int) Int {
    var ns List[Int] = []
    var k = 0
    while k < 4 {
        ns.push(seed.wrapping_add(k))
        k += 1
    }
    let t = TagRec { prefix = "fmt_pkg_tag", nums = ns }
    var acc = t.prefix.len()
    var j = 0
    while j < t.nums.len() {
        acc += t.nums[j]
        j += 1
    }
    acc
}
"#,
    )
    .expect("write pkg_fmt/fmt.taut");

    let main_path = dir.join("main.taut");
    let main_v1 = r#"
import pkg_math
import pkg_fmt

pub fn main() Int {
    let tag = "main_v1_str"
    let a = pkg_math.build_sum(5)
    let b = pkg_fmt.format_score(pkg_math.add_bias(3))
    let total = a + b + tag.len()
    total
}
"#;
    fs::write(&main_path, main_v1).expect("write main.taut v1");

    let parse_cache_counts = |stdout: &str| -> (usize, usize) {
        let marker = "cache=";
        let start = stdout
            .find(marker)
            .unwrap_or_else(|| panic!("missing `cache=` in output:\n{}", stdout))
            + marker.len();
        let rest = &stdout[start..];
        let end = rest.find(" obj").expect("missing ` obj` after `cache=`");
        let parts: Vec<&str> = rest[..end].split('/').collect();
        assert_eq!(parts.len(), 2, "malformed cache tag: `{}`", &rest[..end]);
        (
            parts[0].parse::<usize>().expect("parse cache hits"),
            parts[1].parse::<usize>().expect("parse cache total"),
        )
    };

    let bin1 = dir.join("app_v1");
    let b1 = Command::new(taut_bin())
        .current_dir(&dir)
        .env("TAUT_BUILD_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_KOVA_NO_SPLIT")
        .args([
            "build",
            main_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "-o",
            bin1.to_str().unwrap(),
        ])
        .output()
        .expect("cold split kova build");
    let b1_out = String::from_utf8_lossy(&b1.stdout);
    assert!(
        b1.status.success(),
        "cold split kova build failed:\nstdout:\n{}\nstderr:\n{}",
        b1_out,
        String::from_utf8_lossy(&b1.stderr)
    );
    let (h1, total_n) = parse_cache_counts(&b1_out);
    assert!(
        h1 == 0 && total_n >= 3,
        "expected cold split build `cache=0/N` with N>=3, got {}/{}:\n{}",
        h1,
        total_n,
        b1_out
    );
    let r1 = Command::new(&bin1).output().expect("run bin1");
    assert!(r1.status.success(), "run bin1 failed");
    let r1_out = String::from_utf8_lossy(&r1.stdout).to_string();
    // math: 12 + (7+8+9+10+11=45) = 57; fmt(10): 11 + (10+11+12+13=46) = 57; tag: 11 -> 125
    assert!(
        r1_out.contains("125"),
        "unexpected split binary v1 output:\n{}",
        r1_out
    );

    // 2. Warm rebuild with zero edits MUST hit cache=N/N obj!
    let bin2 = dir.join("app_v2");
    let b2 = Command::new(taut_bin())
        .current_dir(&dir)
        .env("TAUT_BUILD_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_KOVA_NO_SPLIT")
        .args([
            "build",
            main_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "-o",
            bin2.to_str().unwrap(),
        ])
        .output()
        .expect("warm split kova build");
    let b2_out = String::from_utf8_lossy(&b2.stdout);
    assert!(b2.status.success(), "warm split kova build failed:\n{}", String::from_utf8_lossy(&b2.stderr));
    let (h2, t2) = parse_cache_counts(&b2_out);
    assert_eq!(
        (h2, t2),
        (total_n, total_n),
        "expected warm rebuild `cache={0}/{0} obj`, got `{1}/{2}`:\n{3}",
        total_n,
        h2,
        t2,
        b2_out
    );

    // 3. Edit-1L in `main.taut` ONLY (add a brand-new string literal shifting global `@str_N`
    //    indices AND change return value) -> unchanged packages MUST hit `cache=(N-1)/N obj`!
    let main_v2 = r#"
import pkg_math
import pkg_fmt

pub fn main() Int {
    let extra = "brand_new_string_shifting_str_indices"
    let tag = "main_v2_str"
    let a = pkg_math.build_sum(5)
    let b = pkg_fmt.format_score(pkg_math.add_bias(3))
    let total = a + b + tag.len() + extra.len()
    total
}
"#;
    fs::write(&main_path, main_v2).expect("write main.taut v2");
    let bin3 = dir.join("app_v3");
    let b3 = Command::new(taut_bin())
        .current_dir(&dir)
        .env("TAUT_BUILD_CACHE_DIR", &cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_KOVA_NO_SPLIT")
        .args([
            "build",
            main_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "-o",
            bin3.to_str().unwrap(),
        ])
        .output()
        .expect("edit-1l split kova build");
    let b3_out = String::from_utf8_lossy(&b3.stdout);
    assert!(
        b3.status.success(),
        "edit-1l split kova build failed:\nstdout:\n{}\nstderr:\n{}",
        b3_out,
        String::from_utf8_lossy(&b3.stderr)
    );
    let (h3, t3) = parse_cache_counts(&b3_out);
    assert_eq!(
        (h3, t3),
        (total_n - 1, total_n),
        "expected Edit-1L split build `cache={}/{} obj`, got `{}/{}`:\n{}",
        total_n - 1,
        total_n,
        h3,
        t3,
        b3_out
    );
    let r3 = Command::new(&bin3).output().expect("run bin3");
    assert!(r3.status.success(), "run bin3 failed");
    let r3_out = String::from_utf8_lossy(&r3.stdout).to_string();
    assert!(
        r3_out.contains("162"),
        "unexpected split binary v3 output:\n{}",
        r3_out
    );

    // 4. Monolithic control (`TAUT_KOVA_NO_SPLIT=1`) must produce bit-identical stdout!
    let bin_mono = dir.join("app_mono");
    let bm = Command::new(taut_bin())
        .current_dir(&dir)
        .env("TAUT_BUILD_CACHE_DIR", &cache_dir)
        .env("TAUT_KOVA_NO_SPLIT", "1")
        .env_remove("TAUT_NO_CACHE")
        .args([
            "build",
            main_path.to_str().unwrap(),
            "--backend",
            "kova",
            "--opt",
            "O3",
            "-o",
            bin_mono.to_str().unwrap(),
        ])
        .output()
        .expect("mono kova build");
    assert!(bm.status.success(), "mono kova build failed: {}", String::from_utf8_lossy(&bm.stderr));
    let rm = Command::new(&bin_mono).output().expect("run bin_mono");
    assert_eq!(
        String::from_utf8_lossy(&rm.stdout),
        r3_out,
        "split vs monolithic Kova stdout diverged"
    );

    let _ = fs::remove_dir_all(&dir);
}
