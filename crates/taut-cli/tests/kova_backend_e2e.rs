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
    assert!(kir_text.contains("tailcall @gcd("), "expected tailcall:\n{}", kir_text);

    // 2. If `kova` binary is installed on host, test full `--backend kova` build, run, test & cross-compile!
    if taut_llvm::kova::find_kova_binary().is_err() {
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
    acc + p.x + p.y + t.0 + t.1 + eval_k(Kind.A(5)) + (f as Int)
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
    if taut_llvm::kova::find_kova_binary().is_ok() {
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
    if taut_llvm::kova::find_kova_binary().is_err() {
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
    if !taut_llvm::kova::is_kova_available() {
        return;
    }
    let dir = temp_dir("kova_default_v10");
    let src_path = dir.join("app.taut");
    let out_bin = dir.join("app_bin");
    let src = r#"
pub interface Calc {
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

pub type Small = Int where 1 <= self && self <= 10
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
    if taut_llvm::kova::is_static_libkova_linked() {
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
