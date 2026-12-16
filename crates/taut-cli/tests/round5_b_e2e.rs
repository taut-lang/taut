use std::fs;
use std::process::Command;

#[test]
fn cli_round5_b1_repr_enum_parity_and_b4_c_src_auto_aot() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_round5_b_e2e_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // =========================================================================
    // B1: @ffi.repr(Int32) enum 3-way parity (MIR == JIT == AOT) + List[Op] POD
    // =========================================================================
    let b1_file = tmp.join("repr_enum_parity.taut");
    fs::write(
        &b1_file,
        r#"
import std.ffi

@ffi.repr(Int32)
pub enum Op {
    Add = 10
    Sub
    Mul = 20
    Div
}

pub fn weight(op Op) Int {
    match op {
        Op.Add | Op.Sub => 1
        Op.Mul => 2
        Op.Div => 3
    }
}

pub fn main() Int {
    var ops List[Op] = [Op.Add, Op.Sub, Op.Mul, Op.Div]
    ops.push(Op.Mul)
    var total = 0
    var i = 0
    while i < len(ops) {
        let o = ops[i]
        total = total + weight(o) * 100 + (o.as!(Int))
        i += 1
    }
    total + (size_of[Op]().as!(Int))
}
"#,
    )
    .unwrap();
    // weights: 1+1+2+3+2 = 9 -> 900; codes: 10+11+20+21+20 = 82; size_of[Op]() = 4 => 986
    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin)
            .current_dir(repo_root)
            .args(["run", "--backend", backend, b1_file.to_str().unwrap()])
            .output()
            .expect("run repr_enum_parity");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("986"),
            "B1 backend `{}` failed or wrong result:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    // =========================================================================
    // B4: @ffi.c_src synergy in `taut test` / `taut run`
    //   - default (--backend=auto) auto-routes to AOT, compiles & links helper.c
    //   - explicit `--backend jit` fails with clear actionable error
    // =========================================================================
    let csrc_pkg = tmp.join("csrc_pkg");
    fs::create_dir_all(&csrc_pkg).unwrap();
    fs::write(
        csrc_pkg.join("taut.toml"),
        "[package]\nname = \"csrc_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        csrc_pkg.join("helper.c"),
        "#include <stdint.h>\nint64_t taut_r5_add(int64_t a, int64_t b) { return a + b + 5; }\n",
    )
    .unwrap();
    fs::write(
        csrc_pkg.join("main.taut"),
        r#"
import std.ffi

@ffi.c_src("helper.c")
extern "C" fn taut_r5_add(a Int, b Int) Int

pub fn main() Int {
    unsafe { taut_r5_add(17, 20) }
}

@test
fn test_c_src_works() {
    let v = unsafe { taut_r5_add(17, 20) }
    assert v == 42
}
"#,
    )
    .unwrap();

    // 1. Default `taut test` auto-routes to AOT and passes!
    let test_auto = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["test", csrc_pkg.join("main.taut").to_str().unwrap()])
        .output()
        .expect("run default taut test with @ffi.c_src");
    let stdout = String::from_utf8_lossy(&test_auto.stdout);
    let stderr = String::from_utf8_lossy(&test_auto.stderr);
    assert!(
        test_auto.status.success() && stdout.contains("test_c_src_works"),
        "B4 default `taut test` should auto-route @ffi.c_src to AOT:\nstdout:\n{}\nstderr:\n{}",
        stdout,
        stderr
    );
    assert!(
        stderr.contains("@ffi.c_src") && stderr.contains("--backend=aot"),
        "B4 default `taut test` should note AOT auto-routing on stderr:\n{}",
        stderr
    );

    // 2. Default `taut run` also auto-routes to AOT and prints 42!
    let run_auto = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["run", csrc_pkg.join("main.taut").to_str().unwrap()])
        .output()
        .expect("run default taut run with @ffi.c_src");
    let run_stdout = String::from_utf8_lossy(&run_auto.stdout);
    let run_stderr = String::from_utf8_lossy(&run_auto.stderr);
    assert!(
        run_auto.status.success() && run_stdout.contains("42"),
        "B4 default `taut run` should auto-route @ffi.c_src to AOT:\nstdout:\n{}\nstderr:\n{}",
        run_stdout,
        run_stderr
    );

    // 3. Explicit `--backend jit` fails cleanly with actionable `--backend=aot` guidance!
    let test_jit = Command::new(taut_bin)
        .current_dir(repo_root)
        .args([
            "test",
            "--backend",
            "jit",
            csrc_pkg.join("main.taut").to_str().unwrap(),
        ])
        .output()
        .expect("run explicit --backend jit with @ffi.c_src");
    let jit_stderr = String::from_utf8_lossy(&test_jit.stderr);
    assert!(
        !test_jit.status.success()
            && jit_stderr.contains("@ffi.c_src")
            && jit_stderr.contains("--backend=aot"),
        "B4 explicit `--backend jit` should fail with actionable `--backend=aot` message:\n{}",
        jit_stderr
    );

    let _ = fs::remove_dir_all(&tmp);
}
