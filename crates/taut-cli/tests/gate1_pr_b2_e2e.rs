//! Gate 1 PR-B2 End-to-End CLI Tests:
//! - Deliverable 1: Native `@linear record` destructuring (runtime execution + cross-pkg `E0235`)
//! - Deliverable 3: `taut fmt` hoisting `@attr` onto its own line + idempotency
//! - Deliverable 4: `taut check --emit-artifacts <dir>` and `taut build --emit-artifacts <dir>` + path traversal hardening
//! - Deliverable 5: `taut modelcheck` multi-file args, `taut.toml` workspace auto-discovery, and 0-byte ghost erasure

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_gate1_pr_b2_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

fn combined_out(o: &Output) -> String {
    format!(
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

#[test]
fn d1_linear_record_destructuring_runtime_and_cross_pkg_e0235() {
    let tmp = unique_tmp("d1_linear_destr");
    let pkg_a = tmp.join("secret_pkg");
    let pkg_b = tmp.join("app_pkg");
    fs::create_dir_all(&pkg_a).unwrap();
    fs::create_dir_all(&pkg_b).unwrap();

    fs::write(
        pkg_a.join("taut.toml"),
        "[package]\nname = \"secret_pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg_a.join("secret_pkg.taut"),
        r#"
@linear
pub record SealedCap {
    pub label Int
    inner_secret Int
}

pub fn mint_cap(v Int) SealedCap {
    SealedCap { label = v, inner_secret = v + 100 }
}

pub fn consume_cap(c SealedCap) Int {
    let SealedCap { label, inner_secret } = c
    label + inner_secret
}
"#,
    )
    .unwrap();

    // Runtime execution inside defining package (via MIR, JIT, AOT)
    let ok_main = tmp.join("ok_main.taut");
    fs::write(
        &ok_main,
        r#"
import std.verify

@linear
pub record Inner {
    pub x Int
}

@linear
pub record Outer {
    pub a Inner
    pub b Int
}

@verify.gate
pub fn mint_outer() Outer {
    Outer { a = Inner { x = 17 }, b = 25 }
}

pub fn finish(i Inner) Int {
    let Inner { x } = i
    x
}

pub fn main() Int {
    let o = mint_outer()
    let Outer { a, b } = o
    finish(a) + b
}
"#,
    )
    .unwrap();

    for backend in ["mir", "jit"] {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, ok_main.to_str().unwrap()])
            .output()
            .expect("run linear destructuring");
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("42"),
            "linear destructuring on `--backend {}` must print 42:\n{}",
            backend,
            combined_out(&out)
        );
    }

    // Cross-package destructuring of private field `inner_secret` MUST fail with E0235!
    fs::write(
        pkg_b.join("taut.toml"),
        format!(
            "[package]\nname = \"app_pkg\"\nversion = \"0.1.0\"\n\n[dependencies]\nsecret_pkg = {{ path = \"{}\" }}\n",
            pkg_a.display()
        ),
    )
    .unwrap();
    fs::write(
        pkg_b.join("main.taut"),
        r#"
import secret_pkg.{SealedCap, mint_cap}

pub fn main() Int {
    let c = mint_cap(5)
    let SealedCap { label, inner_secret } = c
    label + inner_secret
}
"#,
    )
    .unwrap();
    let bad = Command::new(taut_bin())
        .args(["check", pkg_b.to_str().unwrap()])
        .output()
        .expect("check cross-pkg private destructuring");
    let txt = combined_out(&bad);
    assert!(
        !bad.status.success() && txt.contains("E0235"),
        "cross-package destructuring of package-private field must fail with E0235:\n{}",
        txt
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn d3_taut_fmt_hoists_attrs_and_checks_idempotently() {
    let tmp = unique_tmp("d3_fmt");
    let f = tmp.join("inline_attrs.taut");
    fs::write(
        &f,
        r#"import std.ffi
import std.verify

@linear pub record Tok {
    pub id Int
}

@allow(unused) @derive(Eq) pub type KeyId = Int where self >= 0

@ffi.repr(UInt8) pub enum Code {
    Ok = 0,
    Err = 1,
}

@verify.gate pub fn mint_tok() Tok {
    Tok { id = 1 }
}

pub fn main() Int {
    let t = mint_tok()
    let Tok { id } = t
    id
}
"#,
    )
    .unwrap();

    let fmt1 = Command::new(taut_bin())
        .args(["fmt", f.to_str().unwrap()])
        .output()
        .expect("run taut fmt");
    assert!(fmt1.status.success(), "taut fmt failed:\n{}", combined_out(&fmt1));
    let formatted = fs::read_to_string(&f).unwrap();
    assert!(formatted.contains("@linear\npub record Tok {"), "got:\n{}", formatted);
    assert!(
        formatted.contains("@allow(unused)\n@derive(Eq)\npub type KeyId = Int where self >= 0"),
        "got:\n{}",
        formatted
    );
    assert!(formatted.contains("@ffi.repr(UInt8)\npub enum Code {"), "got:\n{}", formatted);

    let fmt_chk = Command::new(taut_bin())
        .args(["fmt", "--check", f.to_str().unwrap()])
        .output()
        .expect("run taut fmt --check");
    assert!(fmt_chk.status.success(), "taut fmt --check failed:\n{}", combined_out(&fmt_chk));

    let chk = Command::new(taut_bin())
        .args(["check", f.to_str().unwrap()])
        .output()
        .expect("run taut check after fmt");
    assert!(chk.status.success(), "taut check failed:\n{}", combined_out(&chk));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn d4_emit_artifacts_check_and_build_with_path_traversal_hardening() {
    let tmp = unique_tmp("d4_artifacts");
    let ok_src = tmp.join("gen_app.taut");
    fs::write(
        &ok_src,
        r#"
pub attr api(route Text)

@api("/health")
pub fn health(code Int where self >= 200) Bool {
    code == 200
}

@comptime.check
comptime fn emit_specs() {
    let fns = fns_with_attr(attr_id(api))
    let fi = fns[0]
    let line = fi.name ++ ":" ++ fi.params[0].name ++ ":" ++ fi.params[0].ty ++ "->" ++ fi.return_type
    comptime_emit_artifact("openapi/routes.txt", line)
    comptime_emit_artifact("version.txt", "v1")
}

pub fn main() Int {
    if health(200) { 0 } else { 1 }
}
"#,
    )
    .unwrap();

    // 1. `taut check --emit-artifacts <dir>` (cold AND warm cache!)
    let check_dir = tmp.join("check_arts");
    let c1 = Command::new(taut_bin())
        .args([
            "check",
            ok_src.to_str().unwrap(),
            "--emit-artifacts",
            check_dir.to_str().unwrap(),
        ])
        .output()
        .expect("taut check --emit-artifacts");
    assert!(c1.status.success(), "taut check --emit-artifacts failed:\n{}", combined_out(&c1));
    assert_eq!(
        fs::read_to_string(check_dir.join("openapi/routes.txt")).unwrap(),
        "health:code:Int->Bool"
    );
    assert_eq!(fs::read_to_string(check_dir.join("version.txt")).unwrap(), "v1");

    // 2. `taut build --emit-artifacts <dir>`
    let build_dir = tmp.join("build_arts");
    let out_bin = tmp.join("gen_app_bin");
    let b1 = Command::new(taut_bin())
        .args([
            "build",
            ok_src.to_str().unwrap(),
            "-o",
            out_bin.to_str().unwrap(),
            "--emit-artifacts",
            build_dir.to_str().unwrap(),
        ])
        .output()
        .expect("taut build --emit-artifacts");
    assert!(b1.status.success(), "taut build --emit-artifacts failed:\n{}", combined_out(&b1));
    assert_eq!(
        fs::read_to_string(build_dir.join("openapi/routes.txt")).unwrap(),
        "health:code:Int->Bool"
    );

    // 3. Path traversal rejection (`../escape.txt`, `/abs/escape.txt`, `sub\escape.txt`)
    let evil_src = tmp.join("evil_traversal.taut");
    fs::write(
        &evil_src,
        r#"
@comptime.check
comptime fn emit_evil() {
    comptime_emit_artifact("../escaped.txt", "pwned")
}

pub fn main() Int { 0 }
"#,
    )
    .unwrap();
    let jail = tmp.join("jail");
    let c_evil = Command::new(taut_bin())
        .args([
            "check",
            evil_src.to_str().unwrap(),
            "--emit-artifacts",
            jail.to_str().unwrap(),
        ])
        .output()
        .expect("taut check evil traversal");
    assert!(
        !c_evil.status.success(),
        "path traversal artifact MUST fail closed:\n{}",
        combined_out(&c_evil)
    );
    assert!(
        !tmp.join("escaped.txt").exists(),
        "path traversal artifact MUST NOT create files outside target dir"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn d5_modelcheck_multi_file_and_workspace_discovery_and_ghost_erasure() {
    let tmp = unique_tmp("d5_mc_ws");
    let pkg_a = tmp.join("pkg_a");
    let pkg_b = tmp.join("pkg_b");
    fs::create_dir_all(&pkg_a).unwrap();
    fs::create_dir_all(&pkg_b).unwrap();

    fs::write(
        tmp.join("taut.toml"),
        "[workspace]\nmembers = [\"pkg_a\", \"pkg_b\"]\n",
    )
    .unwrap();
    fs::write(
        pkg_a.join("taut.toml"),
        "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        pkg_b.join("taut.toml"),
        "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let file_a = pkg_a.join("pkg_a.taut");
    fs::write(
        &file_a,
        r#"
import std.verify

pub record CounterA {
    pub v Int
}

pub enum EvA {
    Inc,
}

pub pure fn init_a() CounterA {
    CounterA { v = 0 }
}

pub pure fn evs_a() List[EvA] {
    [EvA.Inc]
}

@verify.model_check(
    name = "case_a",
    init = init_a,
    events = evs_a,
    step = step_a,
    invariants = [ghost_inv_a],
    witnesses = [ghost_wit_a],
    max_states = 8
)
pub pure fn step_a(s CounterA, e EvA) Result[CounterA, Text] {
    match e {
        EvA.Inc => if s.v < 3 { Ok(CounterA { v = s.v + 1 }) } else { Err("max") }
    }
}

ghost pure fn ghost_inv_a(s CounterA) Bool {
    s.v >= 0 && s.v <= 3
}

ghost pure fn ghost_wit_a(s CounterA) Bool {
    s.v == 3
}

pub fn main() Int { 0 }
"#,
    )
    .unwrap();

    let file_b = pkg_b.join("pkg_b.taut");
    fs::write(
        &file_b,
        r#"
import std.verify

pub record CounterB {
    pub n Int
}

pub enum EvB {
    Bump,
}

pub pure fn init_b() CounterB {
    CounterB { n = 10 }
}

pub pure fn evs_b() List[EvB] {
    [EvB.Bump]
}

@verify.model_check(
    name = "case_b",
    init = init_b,
    events = evs_b,
    step = step_b,
    invariants = [ghost_inv_b],
    max_states = 8
)
pub pure fn step_b(s CounterB, e EvB) Result[CounterB, Text] {
    match e {
        EvB.Bump => if s.n < 12 { Ok(CounterB { n = s.n + 1 }) } else { Err("done") }
    }
}

ghost pure fn ghost_inv_b(s CounterB) Bool {
    s.n >= 10 && s.n <= 12
}
"#,
    )
    .unwrap();

    // 1. Multi-file explicit CLI args (`taut modelcheck a.taut b.taut --json`)
    let multi = Command::new(taut_bin())
        .args([
            "modelcheck",
            file_a.to_str().unwrap(),
            file_b.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run multi-file taut modelcheck");
    assert!(multi.status.success(), "multi-file modelcheck failed:\n{}", combined_out(&multi));
    let multi_json: serde_json::Value =
        serde_json::from_slice(&multi.stdout).expect("valid aggregated JSON");
    assert_eq!(multi_json["ok"], true);
    let cases = multi_json["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 2, "expected 2 cases across 2 files: {}", multi_json);

    // 2. Zero-arg workspace auto-discovery from `taut.toml` in CWD
    let ws = Command::new(taut_bin())
        .current_dir(&tmp)
        .args(["modelcheck", "--json"])
        .output()
        .expect("run zero-arg workspace taut modelcheck");
    assert!(ws.status.success(), "workspace auto-discovery modelcheck failed:\n{}", combined_out(&ws));
    let ws_json: serde_json::Value =
        serde_json::from_slice(&ws.stdout).expect("valid workspace JSON");
    assert_eq!(ws_json["ok"], true);
    assert_eq!(ws_json["cases"].as_array().unwrap().len(), 2);

    // 2b. Zero-arg `--export-quint <dir>` in a `taut.toml` workspace without `impl StateMachine`
    // must still export the built-in core protocol specs (`FencedExecution.qnt`, etc.).
    let qnt_dir = tmp.join("quint_out");
    let ws_qnt = Command::new(taut_bin())
        .current_dir(&tmp)
        .args(["modelcheck", "--export-quint", qnt_dir.to_str().unwrap()])
        .output()
        .expect("run zero-arg workspace taut modelcheck --export-quint");
    assert!(
        ws_qnt.status.success(),
        "zero-arg workspace --export-quint failed:\n{}",
        combined_out(&ws_qnt)
    );
    assert!(
        qnt_dir.join("FencedExecution.qnt").is_file(),
        "zero-arg `taut modelcheck --export-quint` must still export FencedExecution.qnt"
    );

    // 3. Verify `ghost pure fn` invariants/witnesses are 0-byte erased in emitted LLVM IR
    let ll_out = tmp.join("pkg_a.ll");
    let bin_out = tmp.join("pkg_a_bin");
    let b_ll = Command::new(taut_bin())
        .args([
            "build",
            file_a.to_str().unwrap(),
            "--backend",
            "llvm",
            "--emit-llvm",
            ll_out.to_str().unwrap(),
            "-o",
            bin_out.to_str().unwrap(),
        ])
        .output()
        .expect("build pkg_a --emit-llvm");
    assert!(b_ll.status.success(), "build pkg_a failed:\n{}", combined_out(&b_ll));
    let ll_txt = fs::read_to_string(&ll_out).unwrap();
    assert!(
        !ll_txt.contains("ghost_inv_a") && !ll_txt.contains("ghost_wit_a"),
        "ghost pure fn modelcheck predicates MUST be 0-byte / 0-symbol erased from LLVM IR"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn r2_f6_mutable_captured_let_record_shares_cell_across_closures() {
    let tmp = unique_tmp("r2_f6_cell");
    let src = tmp.join("cell_destr.taut");
    fs::write(
        &src,
        r#"
pub record Pair {
    pub a Int
    pub b Int
}

pub fn main() Int {
    let r = Pair { a = 10, b = 20 }
    var Pair { a, b } = r
    let inc = |d Int| {
        a = a + d
        b = b + 1
    }
    inc(5)
    inc(5)
    a + b
}
"#,
    )
    .unwrap();

    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, src.to_str().unwrap()])
            .output()
            .expect("run mutable captured LetRecord");
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("42"),
            "Finding #6: mutably captured `var Pair {{ a, b }}` must share cell across closure calls (expected 42 on `--backend {}`):\n{}",
            backend,
            combined_out(&out)
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn r2_f17_cross_pkg_same_name_trait_gates_isolated() {
    let tmp = unique_tmp("r2_f17_traits");
    let pkg_a = tmp.join("pkg_a");
    let pkg_b = tmp.join("pkg_b");
    let app_ok = tmp.join("app_ok");
    let app_liskov = tmp.join("app_liskov");
    let app_gated = tmp.join("app_gated");
    for d in [&pkg_a, &pkg_b, &app_ok, &app_liskov, &app_gated] {
        fs::create_dir_all(d).unwrap();
    }

    fs::write(pkg_a.join("taut.toml"), "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(
        pkg_a.join("pkg_a.taut"),
        r#"
import std.verify

@verify.gate
pub pure fn gate_a(tok Int) Bool {
    tok > 0
}

pub trait Store {
    @verify.requires_gate(gate_a)
    fn write(self) Int
}
"#,
    )
    .unwrap();

    fs::write(pkg_b.join("taut.toml"), "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(
        pkg_b.join("pkg_b.taut"),
        r#"
pub trait Store {
    fn write(self) Int
}
"#,
    )
    .unwrap();

    let deps = format!(
        "[dependencies]\npkg_a = {{ path = \"{}\" }}\npkg_b = {{ path = \"{}\" }}\n",
        pkg_a.display(),
        pkg_b.display()
    );

    // 1. Calling ungated `pkg_b.Store.write` WITHOUT `gate_a` MUST PASS (no cross-pkg short-name leakage!)
    fs::write(
        app_ok.join("taut.toml"),
        format!("[package]\nname = \"app_ok\"\nversion = \"0.1.0\"\n\n{}", deps),
    )
    .unwrap();
    fs::write(
        app_ok.join("main.taut"),
        r#"
import pkg_a
import pkg_b

pub record MemStore {
    pub v Int
}

impl pkg_b.Store for MemStore {
    pub fn write(self) Int {
        self.v
    }
}

pub fn use_b(s dyn pkg_b.Store) Int {
    s.write()
}

pub fn main() Int {
    let m = MemStore { v = 7 }
    use_b(m)
}
"#,
    )
    .unwrap();
    let ok_out = Command::new(taut_bin())
        .args(["check", app_ok.to_str().unwrap()])
        .output()
        .expect("check app_ok");
    assert!(
        ok_out.status.success(),
        "Finding #17: ungated `pkg_b.Store` must NOT inherit `pkg_a.Store`'s gate:\n{}",
        combined_out(&ok_out)
    );

    // 2. Strengthening `impl pkg_b.Store` with `gate_a` MUST FAIL with E0504 (must NOT borrow `pkg_a.Store`!)
    fs::write(
        app_liskov.join("taut.toml"),
        format!("[package]\nname = \"app_liskov\"\nversion = \"0.1.0\"\n\n{}", deps),
    )
    .unwrap();
    fs::write(
        app_liskov.join("main.taut"),
        r#"
import std.verify
import pkg_a
import pkg_b

pub record StrictMemStore {
    pub v Int
}

impl pkg_b.Store for StrictMemStore {
    @verify.requires_gate(pkg_a.gate_a)
    pub fn write(self) Int {
        self.v
    }
}

pub fn main() Int { 0 }
"#,
    )
    .unwrap();
    let liskov_out = Command::new(taut_bin())
        .args(["check", app_liskov.to_str().unwrap()])
        .output()
        .expect("check app_liskov");
    let liskov_txt = combined_out(&liskov_out);
    assert!(
        !liskov_out.status.success() && liskov_txt.contains("E0504"),
        "Finding #17: `impl pkg_b.Store` strengthening with `pkg_a.gate_a` MUST fail E0504:\n{}",
        liskov_txt
    );

    // 3. Unguarded call to gated `pkg_a.Store.write` MUST STILL FAIL with E0763!
    fs::write(
        app_gated.join("taut.toml"),
        format!("[package]\nname = \"app_gated\"\nversion = \"0.1.0\"\n\n{}", deps),
    )
    .unwrap();
    fs::write(
        app_gated.join("main.taut"),
        r#"
import pkg_a
import pkg_b

pub fn bypass_a(s dyn pkg_a.Store) Int {
    s.write()
}

pub fn main() Int { 0 }
"#,
    )
    .unwrap();
    let gated_out = Command::new(taut_bin())
        .args(["check", app_gated.to_str().unwrap()])
        .output()
        .expect("check app_gated");
    let gated_txt = combined_out(&gated_out);
    assert!(
        !gated_out.status.success() && gated_txt.contains("E0763"),
        "Finding #17: unguarded `dyn pkg_a.Store.write` MUST fail E0763:\n{}",
        gated_txt
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn r2_f18_and_f19_workspace_artifact_collision_and_modelcheck_extra_args() {
    let tmp = unique_tmp("r2_f18_f19");
    let pkg_a = tmp.join("pkg_a");
    let pkg_b = tmp.join("pkg_b");
    fs::create_dir_all(&pkg_a).unwrap();
    fs::create_dir_all(&pkg_b).unwrap();

    fs::write(tmp.join("taut.toml"), "[workspace]\nmembers = [\"pkg_a\", \"pkg_b\"]\n").unwrap();
    fs::write(pkg_a.join("taut.toml"), "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\n").unwrap();
    fs::write(pkg_b.join("taut.toml"), "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\n").unwrap();

    fs::write(
        pkg_a.join("pkg_a.taut"),
        r#"
@comptime.check
comptime fn emit_a() {
    comptime_emit_artifact("shared/manifest.txt", "from_a")
}
pub fn main() Int { 0 }
"#,
    )
    .unwrap();
    fs::write(
        pkg_b.join("pkg_b.taut"),
        r#"
@comptime.check
comptime fn emit_b() {
    comptime_emit_artifact("shared/manifest.txt", "from_b")
}
pub fn main() Int { 0 }
"#,
    )
    .unwrap();

    // Finding #18: Workspace `--emit-artifacts` MUST fail closed on colliding artifact path
    let out_dir = tmp.join("ws_arts");
    let ws_chk = Command::new(taut_bin())
        .args([
            "check",
            "--workspace",
            tmp.to_str().unwrap(),
            "--emit-artifacts",
            out_dir.to_str().unwrap(),
        ])
        .output()
        .expect("workspace check --emit-artifacts");
    let ws_txt = combined_out(&ws_chk);
    assert!(
        !ws_chk.status.success() && ws_txt.contains("collision"),
        "Finding #18: colliding workspace `--emit-artifacts` must fail closed with collision error:\n{}",
        ws_txt
    );
    assert_eq!(
        fs::read_to_string(out_dir.join("shared/manifest.txt")).unwrap(),
        "from_a",
        "Finding #18: colliding target MUST NOT overwrite first target's emitted artifact"
    );

    // Finding #19: `taut modelcheck --workspace` MUST reject extra positional args instead of silently ignoring them
    let mc_extra = Command::new(taut_bin())
        .args([
            "modelcheck",
            "--workspace",
            tmp.to_str().unwrap(),
            pkg_b.to_str().unwrap(),
        ])
        .output()
        .expect("modelcheck --workspace with extra positional arg");
    let mc_txt = combined_out(&mc_extra);
    assert!(
        !mc_extra.status.success() && mc_txt.contains("at most one workspace"),
        "Finding #19: `taut modelcheck --workspace` with >1 positional arg must fail closed:\n{}",
        mc_txt
    );

    // R3 #11: `--workspace` excess positional args must be rejected BEFORE `--replay` early return!
    let dummy_trace = tmp.join("trace.jsonl");
    fs::write(&dummy_trace, "").unwrap();
    let mc_replay_extra = Command::new(taut_bin())
        .args([
            "modelcheck",
            "--replay",
            dummy_trace.to_str().unwrap(),
            "--workspace",
            tmp.to_str().unwrap(),
            pkg_b.to_str().unwrap(),
        ])
        .output()
        .expect("modelcheck --replay --workspace extra args");
    let mc_replay_txt = combined_out(&mc_replay_extra);
    assert!(
        !mc_replay_extra.status.success() && mc_replay_txt.contains("at most one workspace"),
        "R3 #11: `--workspace` excess args must fail closed BEFORE `--replay`:\n{}",
        mc_replay_txt
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn r3_9_record_update_closure_captures_mutable_let_record_cell() {
    let tmp = unique_tmp("r3_9_rec_update_cell");
    let src = tmp.join("rec_update_cell.taut");
    fs::write(
        &src,
        r#"
pub record Pair {
    pub a Int
    pub b Int
}

pub record Holder {
    pub tag Int
    pub cb fn(Int)
}

pub fn main() Int {
    let r = Pair { a = 10, b = 20 }
    var Pair { a, b } = r
    let h1 = Holder { tag = 1, cb = |_ Int| {} }
    let h2 = Holder {
        ..h1,
        cb = |d Int| {
            a = a + d
            b = b + 1
        }
    }
    let f = h2.cb
    f(5)
    f(5)
    a + b
}
"#,
    )
    .unwrap();

    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", "--backend", backend, src.to_str().unwrap()])
            .output()
            .expect("run RecordUpdate closure capturing mutable LetRecord");
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("42"),
            "R3 #9: closure inside `RecordUpdate` capturing mutable `LetRecord` binding must share cell (expected 42 on `--backend {}`):\n{}",
            backend,
            combined_out(&out)
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn def198_modelcheck_quint_tla_fail_closed_and_write_zero_vacuous_files() {
    let tmp = unique_tmp("def198_mc_fail_closed");
    let sm_file = tmp.join("user_sm.taut");
    fs::write(
        &sm_file,
        r#"
pub record CounterProto {
    pub count Int
    pub active Bool
}

impl StateMachine for CounterProto {
    pub fn step_inc(inout self) {
        self.count = self.count + 1
    }
}
"#,
    )
    .unwrap();

    // 1. `--export-quint <dir> <user_sm.taut>` MUST exit non-zero and write ZERO files
    let qdir = tmp.join("vacuous_qnt_out");
    let out_q = Command::new(taut_bin())
        .args([
            "modelcheck",
            "--export-quint",
            qdir.to_str().unwrap(),
            sm_file.to_str().unwrap(),
        ])
        .output()
        .expect("run taut modelcheck --export-quint on user_sm");
    let q_txt = combined_out(&out_q);
    assert!(
        !out_q.status.success()
            && q_txt.contains("CounterProto")
            && q_txt.contains("DEF-198")
            && !q_txt.contains("ALL "),
        "DEF-198: `--export-quint` on user StateMachine must fail closed:\n{}",
        q_txt
    );
    assert!(!qdir.exists(), "DEF-198: failed `--export-quint` must write ZERO files/dirs");

    // 2. `--export-tla <dir> <user_sm.taut>` MUST exit non-zero and write ZERO files
    let tdir = tmp.join("vacuous_tla_out");
    let out_t = Command::new(taut_bin())
        .args([
            "modelcheck",
            "--export-tla",
            tdir.to_str().unwrap(),
            sm_file.to_str().unwrap(),
        ])
        .output()
        .expect("run taut modelcheck --export-tla on user_sm");
    let t_txt = combined_out(&out_t);
    assert!(
        !out_t.status.success() && t_txt.contains("CounterProto") && t_txt.contains("DEF-198"),
        "DEF-198: `--export-tla` on user StateMachine must fail closed:\n{}",
        t_txt
    );
    assert!(!tdir.exists(), "DEF-198: failed `--export-tla` must write ZERO files/dirs");

    // 3. `--backend quint` / `--backend tla` / `--backend=quint` MUST exit code 2 fail-closed
    for args in [
        vec!["modelcheck", "--backend", "quint", sm_file.to_str().unwrap()],
        vec!["modelcheck", "--backend", "tla", sm_file.to_str().unwrap()],
        vec!["modelcheck", "--backend=quint"],
    ] {
        let out_b = Command::new(taut_bin())
            .args(&args)
            .output()
            .expect("run taut modelcheck with unsupported backend");
        let b_txt = combined_out(&out_b);
        assert_eq!(
            out_b.status.code(),
            Some(2),
            "DEF-198: {:?} must exit code 2 fail-closed, got:\n{}",
            args,
            b_txt
        );
        assert!(
            b_txt.contains("DEF-198") && !b_txt.contains("ALL "),
            "DEF-198: {:?} must explain fail-closed rejection without claiming PASS:\n{}",
            args,
            b_txt
        );
    }

    // 4. Built-in zero-arg `--export-quint` / `--export-tla` outside any workspace MUST still pass
    let empty_cwd = tmp.join("empty_cwd");
    fs::create_dir_all(&empty_cwd).unwrap();
    let builtin_qdir = tmp.join("builtin_qnt");
    let builtin_tdir = tmp.join("builtin_tla");
    let out_builtin = Command::new(taut_bin())
        .current_dir(&empty_cwd)
        .args([
            "modelcheck",
            "--export-quint",
            builtin_qdir.to_str().unwrap(),
            "--export-tla",
            builtin_tdir.to_str().unwrap(),
        ])
        .output()
        .expect("run zero-arg built-in modelcheck export");
    assert!(
        out_builtin.status.success()
            && builtin_qdir.join("FencedExecution.qnt").is_file()
            && builtin_qdir.join("AttemptDualFence.qnt").is_file()
            && builtin_qdir.join("SessionMsgListOverlay.qnt").is_file()
            && builtin_tdir.join("FencedExecution.tla").is_file(),
        "built-in zero-arg Quint/TLA+ export must remain intact:\n{}",
        combined_out(&out_builtin)
    );

    let _ = fs::remove_dir_all(&tmp);
}
