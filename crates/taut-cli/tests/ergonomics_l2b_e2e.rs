//! Wave L-2b 4-Way Runtime & Backend Parity E2E Test (MIR == Cranelift JIT == LLVM AOT == Kova).
//!
//! Verifies end-to-end across all execution backends:
//! 1. Single-hop `?` `From[E1]` error promotion (`IoErr` -> `AppErr`).
//! 2. Unified `From[S]` / `TryFrom[S]` casts + nominal `type Port` `as` / `as?` (`Option[Port]`).
//! 3. Safe IEEE-754 float-to-int methods `.trunc_as?(Int)`, `.round_as?(Int)`, `.floor_as?(Int)`,
//!    `.ceil_as?(Int)` returning `None` on `NaN`, `±Inf`, and `>= 2^63` across MIR, JIT, LLVM, Kova.
//! 4. Contract-bearing `pure fn(...) requires ... ensures ...` + non-escaping HOF closure
//!    monomorphization (`apply`, `with_tx(|inout tx| ...)`, `Option.map`, `Result.map`,
//!    `List.filter`, and `@linear` single-shot callback).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "taut_ergonomics_l2b_{}_{}_{}",
        tag,
        std::process::id(),
        nanos
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_taut(cwd: &Path, cache: &Path, args: &[&str]) -> Output {
    Command::new(taut_bin())
        .current_dir(cwd)
        .env("TAUT_CACHE_DIR", cache)
        .env("TAUT_KOVA_JOBS", "1")
        .env_remove("TAUT_NO_DISK_CACHE")
        .env_remove("TAUT_NO_CACHE")
        .args(args)
        .output()
        .expect("run taut cli")
}

#[test]
fn ergonomics_l2b_four_way_parity_mir_jit_llvm_and_kova() {
    let dir = unique_tmp("parity");
    let cache = dir.join("cache");
    let src_file = dir.join("l2b_parity.taut");

    let src = r#"import std.core

pub type Port = Int where self >= 0 && self <= 65535

pub record IoErr { code Int where self >= 1 }
pub record AppErr { code Int where self >= 100 }
pub record Meters { v Int where self >= 0 && self <= 1000000 }
pub record Centimeters { v Int where self >= 0 }
pub record PosCode { v Int where self > 0 }
pub record Tx { val Int }
pub record OptCfg { raw_port Int, ratio Float }

@linear pub record Token { id Int }

impl Token {
    pub pure fn new(id Int) Token { Token { id = id } }
}

pub pure fn consume_token(t Token) Int {
    let Token { id = x } = t
    x
}

impl core.From[IoErr] for AppErr {
    pure fn from(e IoErr) AppErr
        ensures result.code == e.code + 100
    {
        AppErr { code = e.code + 100 }
    }
}

impl core.From[Meters] for Centimeters {
    pure fn from(m Meters) Centimeters
        ensures result.v == m.v * 100
    {
        Centimeters { v = m.v * 100 }
    }
}

impl core.TryFrom[Int] for PosCode {
    pure fn try_from(n Int) Option[PosCode] {
        if n > 0 { Some(PosCode { v = n }) } else { None }
    }
}

pure fn read_io(fail Bool) Result[Int, IoErr] {
    if fail { Err(IoErr { code = 7 }) } else { Ok(42) }
}

pub pure fn run_app(fail Bool) Result[Int, AppErr] {
    let v = read_io(fail)?
    Ok(v + 1)
}

pub pure fn apply_checked(
    x Int,
    f pure fn(n Int) Int requires n >= 0 && n <= 1000 ensures result >= 0
) Int
    requires x >= 0 && x <= 1000
    ensures result >= 0
{
    f(x)
}

pub fn with_tx(f fn(inout Tx) Int) Int {
    var tx = Tx { val = 10 }
    let r = f(tx)
    r + tx.val
}

pub pure fn run_once(f pure fn() Int) Int {
    f()
}

pub pure fn float_checks() Int {
    let nan = 0.0 / 0.0
    let pinf = 1.0 / 0.0
    let ninf = -1.0 / 0.0
    let oob = 9223372036854775808.0
    var s = 0
    match nan.trunc_as?(Int) { Some(_) => {} None => { s += 1 } }
    match pinf.round_as?(Int) { Some(_) => {} None => { s += 1 } }
    match ninf.floor_as?(Int) { Some(_) => {} None => { s += 1 } }
    match oob.ceil_as?(Int) { Some(_) => {} None => { s += 1 } }
    match (-3.7).trunc_as?(Int) { Some(n) => { if n == -3 { s += 1 } } None => {} }
    match (-3.2).floor_as?(Int) { Some(n) => { if n == -4 { s += 1 } } None => {} }
    match (3.2).ceil_as?(Int) { Some(n) => { if n == 4 { s += 1 } } None => {} }
    match (0.49999999999999994).round_as?(Int) { Some(n) => { if n == 0 { s += 1 } } None => {} }
    match (2.5).round_as?(Int) { Some(n) => { if n == 3 { s += 1 } } None => {} }
    match (-2.5).round_as?(Int) { Some(n) => { if n == -3 { s += 1 } } None => {} }
    let f32v Float32 = 3.7f32
    match f32v.trunc_as?(Int) { Some(n) => { if n == 3 { s += 1 } } None => {} }
    s
}

pub pure fn runtime_port_bang(x Int) Int {
    x.as!(Port).as(Int)
}

pub fn main() Int {
    let t_ok = match run_app(false) { Ok(n) => n, Err(_) => -1 }
    let t_err = match run_app(true) { Ok(_) => -1, Err(e) => e.code }

    let p = 443.as(Port)
    let back = p.as(Int)
    let p_ok = match 8080.as?(Port) { Some(q) => q.as(Int), None => -1 }
    let p_bad = match 70000.as?(Port) { Some(_) => -1, None => 1 }
    let p_bang = runtime_port_bang(9000)

    let cm = (Meters { v = 12 }).as(Centimeters)
    let c_ok = match 5.as?(PosCode) { Some(c) => c.v, None => -1 }
    let c_bad = match (-3).as?(PosCode) { Some(_) => -1, None => 2 }
    let c_bang = 7.as!(PosCode).v

    let fc = float_checks()

    let bias = 5
    let h1 = apply_checked(37, |n| n + bias)
    let h2 = with_tx(|inout tx| {
        tx.val = tx.val + bias
        tx.val * 2
    })
    let tok = Token.new(100)
    let h3 = run_once(|| consume_token(tok))

    let o Option[Int] = Some(5)
    let om = match o.map(|v| v + bias) { Some(n) => n, None => 0 }
    let r Result[Int, Text] = Ok(8)
    let rm = match r.map(|v| v * 2) { Ok(n) => n, Err(_) => 0 }
    let xs = [1, 2, 3, 4, 5]
    let fl = xs.filter(|v| v > 3).len()

    let cfg Option[OptCfg] = Some(OptCfg { raw_port = 443, ratio = 9.8 })
    let oc_port Option[Port] = cfg??.raw_port.as?(Port)
    let oc_trunc Option[Int] = cfg??.ratio.trunc_as?(Int)
    let oc_sum = (oc_port ?? 80.as(Port)).as(Int) + (oc_trunc ?? 0)

    // 19114 + (443 + 9) = 19566
    let total = t_ok + t_err + back + p_ok + p_bad + p_bang + cm.v + c_ok + c_bad + c_bang + fc + h1 + h2 + h3 + om + rm + fl + oc_sum
    print(total)
    0
}
"#;
    fs::write(&src_file, src).unwrap();

    // 1. 3-way CLI execution parity: MIR Eval == Cranelift JIT == LLVM AOT
    for backend in ["mir", "jit", "aot"] {
        let out = run_taut(
            &dir,
            &cache,
            &["run", "--backend", backend, src_file.to_str().unwrap()],
        );
        assert!(
            out.status.success(),
            "`taut run --backend {}` failed:\nstdout: {}\nstderr: {}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let stdout = String::from_utf8_lossy(&out.stdout).to_string();
        assert!(
            stdout.lines().any(|l| l.trim() == "19566"),
            "backend `{}` produced wrong total: stdout={:?} stderr={}",
            backend,
            stdout,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Kova KIR emission (+ native execution when kova binary is installed)
    let prog = taut_pkg::load_program_with_imports(&src_file).expect("load l2b_parity.taut");
    let rep = taut_verify::check_program(&prog);
    assert!(rep.ok, "l2b_parity must verify: {:?}", rep.diagnostics);
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.code == "W0453" || d.code == "W0454"),
        "l2b_parity must emit 0 legacy W0453/W0454 warnings, got: {:?}",
        rep.diagnostics
    );
    let prepared = taut_lower::lower_interfaces::prepare_program_for_codegen_with_hir(
        &prog,
        Some(&rep.mir.infallible_casts),
        Some(&rep.mir.hir),
        |_| Ok(()),
    )
    .expect("prepare_program_for_codegen_with_hir for Kova");
    let mut kova_prog = prepared.program;
    taut_lower::kova_prep::preprocess_program_for_kova(
        &mut kova_prog,
        &prepared.vtables,
        &prepared.dyn_interfaces,
    );
    let hints = rep.mir.to_mir_hints();
    let mir_prog = taut_mir::lower_program_to_ssa_mir(&kova_prog, &hints);
    let kir = taut_kova::emit_kir_from_mir(
        &mir_prog,
        &taut_kova::KirEmitOptions {
            module_name: "ergonomics_l2b_kova".into(),
            root_fns: Some(vec!["main".into()]),
            ..Default::default()
        },
    )
    .expect("Kova KIR emission for Wave L-2b parity program");
    assert!(
        kir.kir_text.contains("fn @main(") || kir.kir_text.contains("fn @taut_main("),
        "Kova KIR must emit @main cleanly"
    );
    if taut_kova::find_kova_binary().is_ok() {
        let kova_run = taut_kova::run_mir_with_kova(&mir_prog, "ergonomics_l2b_kova", true)
            .expect("Kova native execution of Wave L-2b parity program");
        assert_eq!(
            kova_run.exit_code, 0,
            "Kova exit code != 0: stdout={}",
            kova_run.stdout
        );
        assert!(
            kova_run.stdout.lines().any(|l| l.trim() == "19566"),
            "Kova parity mismatch: stdout={:?}",
            kova_run.stdout
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn r1_closure_lexical_shadow_and_recursive_swap_runtime_parity() {
    let dir = unique_tmp("r1_closures");
    let cache = dir.join("cache");
    let src_file = dir.join("r1_closures.taut");

    let src = r#"
pub fn apply(x Int, f fn(Int) Int) Int {
    f(x)
}

pub fn test_shadowed() Int {
    let cap = 1
    let f = |x Int| x + cap
    {
        let cap = 999
        apply(10, f) + (cap - cap)
    }
}

pub fn ping_pong(n Int, f fn(Int) Int, g fn(Int) Int) Int {
    if n <= 0 {
        f(0)
    } else {
        ping_pong(n - 1, g, f)
    }
}

pub fn repeat_apply(n Int, x Int, f fn(Int) Int) Int {
    if n <= 0 {
        x
    } else {
        repeat_apply(n - 1, f(x), f)
    }
}

pub fn main() Int {
    // 11 (lexical cap=1, NOT 1009!) + 200 (swapped g, NOT 10!) + 16 = 227
    let a = test_shadowed()
    let b = ping_pong(1, |x Int| x + 10, |x Int| x + 200)
    let c = repeat_apply(3, 10, |v Int| v + 2)
    print(a + b + c)
    0
}
"#;
    fs::write(&src_file, src).unwrap();

    for backend in ["jit", "aot"] {
        let out = run_taut(
            &dir,
            &cache,
            &["run", "--backend", backend, src_file.to_str().unwrap()],
        );
        assert!(
            out.status.success(),
            "`taut run --backend {}` failed:\nstdout: {}\nstderr: {}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let stdout = String::from_utf8_lossy(&out.stdout).to_string();
        assert!(
            stdout.lines().any(|l| l.trim() == "227"),
            "backend `{}` produced wrong closure result (expected 227 = 11+200+16): stdout={:?} stderr={}",
            backend,
            stdout,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
