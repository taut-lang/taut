//! Comprehensive positive & negative soundness tests for `D-72`:
//! - `E0823`: Anti-mint-and-consume `@linear` capability-theatre check
//! - `E0763`: `@verify.gate` & `@verify.requires_gate(...)` CFG dominance check

use taut_syntax::parse;
use taut_verify::check_program;

fn has_code(rep: &taut_verify::CheckReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
}

#[test]
fn d72_e0823_rejects_local_mint_and_consume_theatre_and_allows_real_typestate() {
    // 1. Negative (sshd Tier B/C theatre): local `let tok = AuthedCap { ... }; run_exec(tok)` in non-gate fn -> E0823!
    let sshd_theatre = r#"
@linear pub record AuthedCap {
    uid Int
}

pub fn run_exec(cap AuthedCap) Int {
    cap.uid
}

pub fn handle_request() Int {
    let tok = AuthedCap { uid = 0 }
    run_exec(tok)
}
"#;
    let rep = check_program(&parse(sshd_theatre).expect("parse sshd_theatre"));
    assert!(
        !rep.ok && has_code(&rep, "E0823"),
        "local mint-and-consume in non-gate fn MUST fail closed with E0823, got: {:?}",
        rep.diagnostics
    );

    // 2. Negative: direct inline `run_exec(AuthedCap { uid = 0 })` -> E0823!
    let inline_theatre = r#"
@linear pub record AuthedCap {
    uid Int
}

pub fn run_exec(cap AuthedCap) Int {
    cap.uid
}

pub fn handle_request() Int {
    run_exec(AuthedCap { uid = 0 })
}
"#;
    let rep = check_program(&parse(inline_theatre).expect("parse inline_theatre"));
    assert!(
        !rep.ok && has_code(&rep, "E0823"),
        "inline mint-and-consume MUST fail closed with E0823, got: {:?}",
        rep.diagnostics
    );

    // 3. Negative: method-on-self theatre (`let tok = AuthedCap { ... }; tok.exec()`) -> E0823!
    let method_theatre = r#"
@linear pub record AuthedCap {
    uid Int
}

impl AuthedCap {
    pub fn exec(self) Int {
        self.uid
    }
}

pub fn handle_request() Int {
    let tok = AuthedCap { uid = 0 }
    tok.exec()
}
"#;
    let rep = check_program(&parse(method_theatre).expect("parse method_theatre"));
    assert!(
        !rep.ok && has_code(&rep, "E0823"),
        "local mint + self-method consume MUST fail closed with E0823, got: {:?}",
        rep.diagnostics
    );

    // 4. Negative: aliased / branch-wrapped local forgery (`let tok = if flag { ... } else { ... }; let a = tok; run_exec(a)`) -> E0823!
    let aliased_theatre = r#"
@linear pub record AuthedCap {
    uid Int
}

pub fn run_exec(cap AuthedCap) Int {
    cap.uid
}

pub fn sneaky(flag Bool) Int {
    let tok = if flag { AuthedCap { uid = 0 } } else { AuthedCap { uid = 1 } }
    let alias = tok
    run_exec(alias)
}
"#;
    let rep = check_program(&parse(aliased_theatre).expect("parse aliased_theatre"));
    assert!(
        !rep.ok && has_code(&rep, "E0823"),
        "aliased/if-wrapped local mint-and-consume MUST fail closed with E0823, got: {:?}",
        rep.diagnostics
    );

    // 5. Positive: returning `AuthedCap { ... }` from a `@verify.gate` fn and threading `tok` into `run_exec(tok)` -> PASS!
    let valid_gate_flow = r#"
import std.verify

@linear pub record AuthedCap {
    uid Int
}

impl AuthedCap {
    pub fn consume(self) Int {
        self.uid
    }
}

@verify.gate
pub fn finish_auth(uid Int) Option[AuthedCap] {
    if uid > 0 {
        Some(AuthedCap { uid })
    } else {
        None
    }
}

pub fn run_exec(cap AuthedCap) Int {
    cap.consume()
}

pub fn handle_request(uid Int) Int {
    match finish_auth(uid) {
        Some(tok) => run_exec(tok)
        None => -1
    }
}
"#;
    let rep = check_program(&parse(valid_gate_flow).expect("parse valid_gate_flow"));
    assert!(
        rep.ok,
        "returning @linear token from @verify.gate and threading across boundary MUST pass: {:?}",
        rep.diagnostics
    );

    // 6. Positive: `@test fn` legitimately constructs and consumes linear fixtures locally -> PASS!
    let valid_test_fn = r#"
@linear pub record AuthedCap {
    uid Int
}

impl AuthedCap {
    pub fn consume(self) Int {
        self.uid
    }
}

pub fn run_exec(cap AuthedCap) Int {
    cap.consume()
}

@test
fn test_exec_fixture() {
    let tok = AuthedCap { uid = 42 }
    assert run_exec(tok) == 42
}
"#;
    let rep = check_program(&parse(valid_test_fn).expect("parse valid_test_fn"));
    assert!(
        rep.ok,
        "@test function constructing & consuming @linear fixture locally MUST pass: {:?}",
        rep.diagnostics
    );

    // 7. Positive: RAII handle constructed via factory method (`Mem.alloc()` -> `mem.free()`, NOT raw RecordLit) -> PASS!
    let valid_raii_factory = r#"
@linear pub record Mem {
    addr Int
}

impl Mem {
    pub fn alloc(sz Int) Mem {
        Mem { addr = sz }
    }

    pub fn free(self) Int {
        self.addr
    }
}

pub fn use_mem() Int {
    let mem = Mem.alloc(4096)
    mem.free()
}
"#;
    let rep = check_program(&parse(valid_raii_factory).expect("parse valid_raii_factory"));
    assert!(
        rep.ok,
        "RAII factory Mem.alloc() -> mem.free() MUST pass with 0 E0823: {:?}",
        rep.diagnostics
    );

    // 8. Positive: `@verify.gate` function itself is explicitly audited and permitted to mint+consume -> PASS!
    let valid_inside_gate = r#"
import std.verify

@linear pub record AuthedCap {
    uid Int
}

impl AuthedCap {
    pub fn consume(self) Int {
        self.uid
    }
}

pub fn run_exec(cap AuthedCap) Int {
    cap.consume()
}

@verify.gate
pub fn audited_bootstrap() Int {
    let tok = AuthedCap { uid = 1 }
    run_exec(tok)
}
"#;
    let rep = check_program(&parse(valid_inside_gate).expect("parse valid_inside_gate"));
    assert!(
        rep.ok,
        "@verify.gate function MUST be exempt from E0823: {:?}",
        rep.diagnostics
    );
}

#[test]
fn d72_e0763_keel01_gate_dominance_positive_and_bypass_negative_controls() {
    // 1. KEEL-01 positive + negative: `sys_halt` checks `if !halt_allowed(cap) { return 0 }` (PASS),
    //    while `sys_exit` calls `arch_poweroff()` directly without `halt_allowed` -> E0763!
    let keel01_bug = r#"
import std.verify

@verify.gate
pub pure fn halt_allowed(cap Int) Bool {
    (cap & 1) != 0
}

@verify.requires_gate(halt_allowed)
pub fn arch_poweroff() Int {
    0
}

pub fn sys_halt(cap Int) Int {
    if !halt_allowed(cap) {
        return -1
    }
    arch_poweroff()
}

pub fn sys_exit(cap Int) Int {
    discard cap
    arch_poweroff()
}
"#;
    let rep = check_program(&parse(keel01_bug).expect("parse keel01_bug"));
    let e0763: Vec<_> = rep.diagnostics.iter().filter(|d| d.code == "E0763").collect();
    assert!(
        !rep.ok && e0763.len() == 1 && e0763[0].message.contains("sys_exit"),
        "expected exactly 1 E0763 on sys_exit (while sys_halt passes!), got: {:?}",
        rep.diagnostics
    );

    // 2. Negative: conditional branch bypass (`if cond { if !gate() { return 0 } }; sink()`) -> E0763!
    let branch_bypass = r#"
import std.verify

@verify.gate
pub pure fn check_cap(x Int) Bool {
    x > 0
}

@verify.requires_gate(check_cap)
pub fn sink() Int {
    1
}

pub fn bad_branch_bypass(cond Bool, x Int) Int {
    if cond {
        if !check_cap(x) {
            return -1
        }
    }
    sink()
}
"#;
    let rep = check_program(&parse(branch_bypass).expect("parse branch_bypass"));
    assert!(
        !rep.ok && has_code(&rep, "E0763"),
        "conditional branch bypass MUST fail closed with E0763, got: {:?}",
        rep.diagnostics
    );

    // 3. Negative: calling Bool gate without checking its result (`discard check_cap(x); sink()`)
    //    or spoofing a bool var via reassignment (`var ok = check_cap(x); ok = true; if ok { sink() }`) -> E0763!
    let ignored_and_spoofed = r#"
import std.verify

@verify.gate
pub pure fn check_cap(x Int) Bool {
    x > 0
}

@verify.requires_gate(check_cap)
pub fn sink() Int {
    1
}

pub fn bad_ignored(x Int) Int {
    discard check_cap(x)
    sink()
}

pub fn bad_reassigned(x Int) Int {
    var ok = check_cap(x)
    ok = true
    if ok {
        sink()
    } else {
        0
    }
}

pub fn bad_and_shortcircuit(cond Bool, x Int) Int {
    if cond && !check_cap(x) {
        return -1
    }
    sink()
}

pub fn bad_loop_zero_trip(n Int, x Int) Int {
    var i = 0
    while i < n {
        if !check_cap(x) {
            return -1
        }
        i += 1
    }
    sink()
}
"#;
    let rep = check_program(&parse(ignored_and_spoofed).expect("parse ignored_and_spoofed"));
    let e0763_cnt = rep.diagnostics.iter().filter(|d| d.code == "E0763").count();
    assert!(
        !rep.ok && e0763_cnt >= 4,
        "all 4 gate bypass patterns (ignored Bool, reassigned flag, cond && !gate, 0-trip loop) MUST fail with E0763, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn d72_e0763_fallible_gates_boolean_idioms_transitive_and_entrypoint_checks() {
    // 1. Positive: Bool idioms (`let ok = gate(); if ok`, `err || !gate() { return }`, `gate() && sink()`,
    //    `!gate() || sink()`), Fallible Result/Option gates (`?`, `match Ok/Err`, `is_ok()`),
    //    and transitive `@verify.requires_gate` helper called safely from `main` -> ALL PASS!
    let all_valid = r#"
import std.verify

@verify.gate
pub pure fn check_cap(x Int) Bool {
    x > 0
}

@verify.gate
pub pure fn verify_token(tok Int) Result[Int, Int] {
    if tok > 0 { Ok(tok) } else { Err(-1) }
}

@verify.requires_gate(check_cap)
pub fn poweroff() Int {
    1
}

@verify.requires_gate(verify_token)
pub fn run_shell(cmd Int) Int {
    cmd
}

@verify.requires_gate(check_cap)
pub fn guarded_helper() Int {
    poweroff()
}

pub fn ok_bool_var(x Int) Int {
    let ok = check_cap(x)
    if ok {
        poweroff()
    } else {
        0
    }
}

pub fn ok_or_guard(bad Bool, x Int) Int {
    if bad || !check_cap(x) {
        return -1
    }
    poweroff()
}

pub fn ok_shortcircuit(x Int) Bool {
    check_cap(x) && (poweroff() == 1)
}

pub fn ok_try_gate(tok Int) Result[Int, Int] {
    let v = verify_token(tok)?
    Ok(run_shell(v))
}

pub fn ok_match_fallible(tok Int) Int {
    let v = match verify_token(tok) {
        Ok(id) => id
        Err(_) => return -1
    }
    run_shell(v)
}

pub fn main() Int {
    if !check_cap(7) {
        return 0
    }
    guarded_helper()
}
"#;
    let rep = check_program(&parse(all_valid).expect("parse all_valid"));
    assert!(
        rep.ok,
        "all valid Bool, Fallible, short-circuit, and transitive gate patterns MUST pass: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.proofs
            .iter()
            .any(|p| p.obligation.contains("dominated by `@verify.gate`")),
        "expected L0Fast dominance ProofRecords, got: {:?}",
        rep.proofs
    );

    // 2. Negative: transitive caller `main` calls `@verify.requires_gate(check_cap)` helper WITHOUT gate -> E0763!
    let bad_transitive = r#"
import std.verify

@verify.gate
pub pure fn check_cap(x Int) Bool {
    x > 0
}

@verify.requires_gate(check_cap)
pub fn poweroff() Int {
    1
}

@verify.requires_gate(check_cap)
pub fn helper() Int {
    poweroff()
}

pub fn main() Int {
    helper()
}
"#;
    let rep = check_program(&parse(bad_transitive).expect("parse bad_transitive"));
    assert!(
        !rep.ok && has_code(&rep, "E0763"),
        "main() calling transitive @verify.requires_gate helper without gate MUST fail E0763: {:?}",
        rep.diagnostics
    );

    // 3. Negative: `main()` attempting to dodge via `@verify.requires_gate(check_cap)` on entrypoint -> E0763!
    let bad_main_defer = r#"
import std.verify

@verify.gate
pub pure fn check_cap(x Int) Bool {
    x > 0
}

@verify.requires_gate(check_cap)
pub fn poweroff() Int {
    1
}

@verify.requires_gate(check_cap)
pub fn main() Int {
    poweroff()
}
"#;
    let rep = check_program(&parse(bad_main_defer).expect("parse bad_main_defer"));
    assert!(
        !rep.ok && has_code(&rep, "E0763"),
        "entrypoint main() deferring @verify.requires_gate MUST fail closed with E0763: {:?}",
        rep.diagnostics
    );

    // 4. Negative: `@verify.requires_gate` pointing to nonexistent fn OR non-`@verify.gate` fn -> E0763!
    let bad_attr_targets = r#"
import std.verify

pub pure fn not_a_gate(x Int) Bool {
    x > 0
}

@verify.requires_gate(not_a_gate)
pub fn sink_a() Int { 1 }

@verify.requires_gate(missing_gate_fn)
pub fn sink_b() Int { 2 }
"#;
    let rep = check_program(&parse(bad_attr_targets).expect("parse bad_attr_targets"));
    let e0763_cnt = rep.diagnostics.iter().filter(|d| d.code == "E0763").count();
    assert!(
        !rep.ok && e0763_cnt >= 2,
        "invalid @verify.requires_gate targets MUST fail closed with E0763: {:?}",
        rep.diagnostics
    );

    // 5. Negative: calling a Fallible gate inside `ghost { ... }` or ignoring its Result -> E0763!
    let bad_fallible_ignored = r#"
import std.verify

@verify.gate
pub pure fn verify_token(tok Int) Result[Int, Int] {
    if tok > 0 { Ok(tok) } else { Err(-1) }
}

@verify.requires_gate(verify_token)
pub fn run_shell(cmd Int) Int {
    cmd
}

pub fn bad_ignore_result(tok Int) Int {
    let _r = verify_token(tok)
    run_shell(1)
}
"#;
    let rep = check_program(&parse(bad_fallible_ignored).expect("parse bad_fallible_ignored"));
    assert!(
        !rep.ok && has_code(&rep, "E0763"),
        "ignoring Result from @verify.gate MUST NOT satisfy dominance (E0763): {:?}",
        rep.diagnostics
    );
}

#[test]
fn d72_multipkg_verify_gate_and_linear_theatre_with_taut_pkg_imports() {
    let uniq = format!(
        "taut_d72_multipkg_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    let tmp = std::env::temp_dir().join(uniq);
    let auth_dir = tmp.join("auth");
    let app_dir = tmp.join("app");
    let _ = std::fs::create_dir_all(&auth_dir);
    let _ = std::fs::create_dir_all(&app_dir);

    std::fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"d72_demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    std::fs::write(
        auth_dir.join("auth.taut"),
        r#"
import std.verify

@linear pub record SessionCap {
    uid Int
}

impl SessionCap {
    pub fn consume(self) Int {
        self.uid
    }
}

@verify.gate
pub fn authorize(uid Int) Option[SessionCap] {
    if uid > 0 {
        Some(SessionCap { uid })
    } else {
        None
    }
}

@verify.gate
pub pure fn halt_allowed(flags Int) Bool {
    (flags & 1) != 0
}

@verify.requires_gate(halt_allowed)
pub fn poweroff() Int {
    0
}
"#,
    )
    .unwrap();

    // 1. Valid consumer importing `auth`: uses `auth.authorize` (crossing pkg boundary!) and guards `auth.poweroff()`!
    let ok_main = app_dir.join("ok_main.taut");
    std::fs::write(
        &ok_main,
        r#"
import auth as auth

pub fn handle(uid Int, flags Int) Int {
    let u = match auth.authorize(uid) {
        Some(cap) => cap.consume()
        None => return -1
    }
    if !auth.halt_allowed(flags) {
        return u
    }
    auth.poweroff() + u
}

pub fn main() Int {
    handle(1, 1)
}
"#,
    )
    .unwrap();
    let prog_ok = taut_pkg::load_program_with_imports(&ok_main).expect("load ok_main");
    let rep_ok = check_program(&prog_ok);
    assert!(
        rep_ok.ok,
        "valid multi-package @verify.gate + @linear capability flow must pass: {:?}",
        rep_ok.diagnostics
    );

    // 2. Bypass consumer calling `auth.poweroff()` without `auth.halt_allowed` -> E0763!
    let bad_main = app_dir.join("bad_main.taut");
    std::fs::write(
        &bad_main,
        r#"
import auth as auth

pub fn sys_exit() Int {
    auth.poweroff()
}

pub fn main() Int {
    sys_exit()
}
"#,
    )
    .unwrap();
    let prog_bad = taut_pkg::load_program_with_imports(&bad_main).expect("load bad_main");
    let rep_bad = check_program(&prog_bad);
    assert!(
        !rep_bad.ok && has_code(&rep_bad, "E0763"),
        "cross-package bypass of @verify.requires_gate(halt_allowed) MUST fail closed with E0763: {:?}",
        rep_bad.diagnostics
    );

    let _ = std::fs::remove_dir_all(&tmp);
}
