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

    // 3. Probe 1a: Cross-package D-63 private-field forgery (`auth.SessionCap { uid = 0 }`) -> E0235!
    let forge_main = app_dir.join("forge_main.taut");
    std::fs::write(
        &forge_main,
        r#"
import auth as auth

pub fn forge() Int {
    let fake = auth.SessionCap { uid = 0 }
    fake.consume()
}

pub fn main() Int {
    forge()
}
"#,
    )
    .unwrap();
    let prog_forge = taut_pkg::load_program_with_imports(&forge_main).expect("load forge_main");
    let rep_forge = check_program(&prog_forge);
    assert!(
        !rep_forge.ok && has_code(&rep_forge, "E0235"),
        "probe 1a: cross-package private-field forgery MUST fail closed with E0235: {:?}",
        rep_forge.diagnostics
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn def130_e0763_option_int_enum_and_unchecked_gate_polarity_matrix() {
    // Probe 2f: Option[T] gate — positive idioms (Some/?/is_some/!is_none/!= None/alias) PASS,
    // while discarded return, None branch, is_none branch, and == None branch ALL fail E0763!
    let opt_valid = r#"
import std.verify

pub alias MaybeUid = Option[Int]

@verify.gate
pub pure fn auth_opt(x Int) Option[Int] {
    if x > 0 { Some(x) } else { None }
}

@verify.gate
pub pure fn auth_opt_alias(x Int) MaybeUid {
    if x > 0 { Some(x) } else { None }
}

@verify.requires_gate(auth_opt)
pub fn sink_opt() Int { 1 }

@verify.requires_gate(auth_opt_alias)
pub fn sink_alias() Int { 2 }

pub fn ok_try(x Int) Option[Int] {
    let u = auth_opt(x)?
    Some(sink_opt() + u)
}

pub fn ok_match(x Int) Int {
    match auth_opt(x) {
        Some(u) => sink_opt() + u
        None => 0
    }
}

pub fn ok_let_else(x Int) Int {
    let Some(u) = auth_opt(x) else {
        return -1
    }
    sink_opt() + u
}

pub fn ok_if_let(x Int) Int {
    if let Some(u) = auth_opt(x) {
        sink_opt() + u
    } else {
        0
    }
}

pub fn ok_is_some_and_none_guard(x Int) Int {
    let o = auth_opt(x)
    if o.is_none() {
        return -1
    }
    sink_opt()
}

pub fn ok_ne_none_and_alias(x Int) Int {
    let a = auth_opt_alias(x)
    if a == None {
        return -1
    }
    sink_alias()
}
"#;
    let rep = check_program(&parse(opt_valid).expect("parse opt_valid"));
    assert!(
        rep.ok,
        "valid Option[T] gate idioms (Some/?/let-else/if-let/is_none/!= None/alias) must pass: {:?}",
        rep.diagnostics
    );

    let opt_bypasses = r#"
import std.verify

pub alias MaybeUid = Option[Int]

@verify.gate
pub pure fn auth_opt(x Int) Option[Int] {
    if x > 0 { Some(x) } else { None }
}

@verify.gate
pub pure fn auth_opt_alias(x Int) MaybeUid {
    if x > 0 { Some(x) } else { None }
}

@verify.requires_gate(auth_opt)
pub fn sink_opt() Int { 1 }

@verify.requires_gate(auth_opt_alias)
pub fn sink_alias() Int { 2 }

pub fn bad_discard(x Int) Int {
    discard auth_opt(x)
    sink_opt()
}

pub fn bad_none_arm(x Int) Int {
    match auth_opt(x) {
        Some(_) => 0
        None => sink_opt()
    }
}

pub fn bad_is_none_branch(x Int) Int {
    let o = auth_opt(x)
    if o.is_none() {
        sink_opt()
    } else {
        0
    }
}

pub fn bad_eq_none_branch(x Int) Int {
    let o = auth_opt(x)
    if o == None {
        sink_opt()
    } else {
        0
    }
}

pub fn bad_alias_discard(x Int) Int {
    discard auth_opt_alias(x)
    sink_alias()
}
"#;
    let rep = check_program(&parse(opt_bypasses).expect("parse opt_bypasses"));
    let e0763_cnt = rep.diagnostics.iter().filter(|d| d.code == "E0763").count();
    assert!(
        !rep.ok && e0763_cnt >= 5,
        "DEF-130 probe 2f: all 5 Option gate bypasses MUST fail closed with E0763, got: {:?}",
        rep.diagnostics
    );

    // Probe 2g: Int gate — bare `@verify.gate` on Int MUST fail closed; explicit
    // `@verify.gate(ok_eq = 0)` / `ok_ge = 1` / `ok_ne = -1` enforces exact polarity!
    let bare_int_gate = r#"
import std.verify

@verify.gate
pub pure fn rc_gate(x Int) Int {
    if x > 0 { 0 } else { -1 }
}

@verify.requires_gate(rc_gate)
pub fn sink() Int { 1 }

pub fn caller(x Int) Int {
    discard rc_gate(x)
    sink()
}
"#;
    let rep = check_program(&parse(bare_int_gate).expect("parse bare_int_gate"));
    assert!(
        !rep.ok && has_code(&rep, "E0763"),
        "DEF-130 probe 2g: unannotated Int @verify.gate MUST fail closed with E0763: {:?}",
        rep.diagnostics
    );

    let int_polarity_ok = r#"
import std.verify

@verify.gate(ok_eq = 0)
pub pure fn rc_zero(x Int) Int {
    if x > 0 { 0 } else { -1 }
}

@verify.gate(ok_ge = 1)
pub pure fn rc_pos(x Int) Int {
    if x > 0 { x } else { 0 }
}

@verify.gate(ok_ne = -1)
pub pure fn fd_open(x Int) Int {
    if x >= 0 { x } else { -1 }
}

@verify.requires_gate(rc_zero)
pub fn sink_zero() Int { 1 }

@verify.requires_gate(rc_pos)
pub fn sink_pos() Int { 2 }

@verify.requires_gate(fd_open)
pub fn sink_fd() Int { 3 }

pub fn ok_eq_if(x Int) Int {
    if rc_zero(x) == 0 {
        sink_zero()
    } else {
        0
    }
}

pub fn ok_ne_early_exit(x Int) Int {
    let rc = rc_zero(x)
    if rc != 0 {
        return -1
    }
    sink_zero()
}

pub fn ok_match_zero(x Int) Int {
    match rc_zero(x) {
        0 => sink_zero()
        _ => -1
    }
}

pub fn ok_ge_guards(x Int) Int {
    let n = rc_pos(x)
    if n <= 0 {
        return -1
    }
    sink_pos()
}

pub fn ok_gt_guard(x Int) Int {
    if rc_pos(x) > 0 {
        sink_pos()
    } else {
        0
    }
}

pub fn ok_ne_neg1(x Int) Int {
    let fd = fd_open(x)
    if fd >= 0 {
        sink_fd()
    } else {
        -1
    }
}
"#;
    let rep = check_program(&parse(int_polarity_ok).expect("parse int_polarity_ok"));
    assert!(
        rep.ok,
        "valid @verify.gate(ok_eq/ok_ge/ok_ne) idioms must pass: {:?}",
        rep.diagnostics
    );

    let int_polarity_bypasses = r#"
import std.verify

@verify.gate(ok_eq = 0)
pub pure fn rc_zero(x Int) Int {
    if x > 0 { 0 } else { -1 }
}

@verify.gate(ok_ge = 1)
pub pure fn rc_pos(x Int) Int {
    if x > 0 { x } else { 0 }
}

@verify.requires_gate(rc_zero)
pub fn sink_zero() Int { 1 }

@verify.requires_gate(rc_pos)
pub fn sink_pos() Int { 2 }

pub fn bad_discard(x Int) Int {
    discard rc_zero(x)
    sink_zero()
}

pub fn bad_wrong_branch(x Int) Int {
    let rc = rc_zero(x)
    if rc != 0 {
        sink_zero()
    } else {
        0
    }
}

pub fn bad_reassigned(x Int) Int {
    var rc = rc_zero(x)
    rc = 0
    if rc == 0 {
        sink_zero()
    } else {
        0
    }
}

pub fn bad_match_wild(x Int) Int {
    match rc_zero(x) {
        0 => 0
        _ => sink_zero()
    }
}

pub fn bad_ge_too_loose(x Int) Int {
    let n = rc_pos(x)
    if n >= 0 {
        sink_pos()
    } else {
        0
    }
}

pub fn bad_lt_too_loose(x Int) Int {
    let n = rc_pos(x)
    if n < 0 {
        return -1
    }
    sink_pos()
}
"#;
    let rep = check_program(&parse(int_polarity_bypasses).expect("parse int_polarity_bypasses"));
    let e0763_cnt = rep.diagnostics.iter().filter(|d| d.code == "E0763").count();
    assert!(
        !rep.ok && e0763_cnt >= 6,
        "DEF-130 probe 2g: all 6 Int-gate polarity bypasses MUST fail with E0763, got: {:?}",
        rep.diagnostics
    );

    // Probe 2h: Custom enum & @ffi.repr(UInt8) enum gates.
    let bare_enum_gate = r#"
import std.verify

pub enum AuthDecision {
    Allowed
    Denied
}

@verify.gate
pub pure fn check_auth(x Int) AuthDecision {
    if x > 0 { AuthDecision.Allowed } else { AuthDecision.Denied }
}

@verify.requires_gate(check_auth)
pub fn sink() Int { 1 }

pub fn caller(x Int) Int {
    match check_auth(x) {
        AuthDecision.Allowed => 0
        AuthDecision.Denied => sink()
    }
}
"#;
    let rep = check_program(&parse(bare_enum_gate).expect("parse bare_enum_gate"));
    assert!(
        !rep.ok && has_code(&rep, "E0763"),
        "DEF-130 probe 2h: unannotated custom enum @verify.gate MUST fail closed with E0763: {:?}",
        rep.diagnostics
    );

    let enum_polarity_ok = r#"
import std.verify
import std.ffi

@ffi.repr(UInt8)
@derive(Eq)
pub enum AuthDecision {
    Allowed = 1
    Denied = 2
}

pub enum ParseOutcome {
    ParseOk(Int)
    ParseErr(Int)
}

@verify.gate(ok = AuthDecision.Allowed)
pub pure fn check_auth(x Int) AuthDecision {
    if x > 0 { AuthDecision.Allowed } else { AuthDecision.Denied }
}

@verify.gate(ok = ParseOk)
pub pure fn parse_req(x Int) ParseOutcome {
    if x > 0 { ParseOutcome.ParseOk(x) } else { ParseOutcome.ParseErr(-1) }
}

@verify.requires_gate(check_auth)
pub fn sink_auth() Int { 1 }

@verify.requires_gate(parse_req)
pub fn sink_parse() Int { 2 }

pub fn ok_match_unit(x Int) Int {
    match check_auth(x) {
        AuthDecision.Allowed => sink_auth()
        AuthDecision.Denied => 0
    }
}

pub fn ok_exhaustive_early_exit(x Int) Int {
    match check_auth(x) {
        AuthDecision.Allowed => {}
        AuthDecision.Denied => return -1
    }
    sink_auth()
}

pub fn ok_eq_check(x Int) Int {
    let d = check_auth(x)
    if d != AuthDecision.Allowed {
        return -1
    }
    sink_auth()
}

pub fn ok_two_variant_neg_exit(x Int) Int {
    let d = check_auth(x)
    if d == AuthDecision.Denied {
        return -1
    }
    sink_auth()
}

pub fn ok_payload_enum_match(x Int) Int {
    let v = match parse_req(x) {
        ParseOutcome.ParseOk(n) => n
        ParseOutcome.ParseErr(_) => return -1
    }
    sink_parse() + v
}
"#;
    let rep = check_program(&parse(enum_polarity_ok).expect("parse enum_polarity_ok"));
    assert!(
        rep.ok,
        "valid enum @verify.gate(ok = Variant) idioms must pass: {:?}",
        rep.diagnostics
    );

    let enum_polarity_bypasses = r#"
import std.verify

@derive(Eq)
pub enum TriDecision {
    Allowed
    Denied
    Pending
}

@verify.gate(ok = Allowed)
pub pure fn check_tri(x Int) TriDecision {
    if x > 0 { TriDecision.Allowed } else if x == 0 { TriDecision.Pending } else { TriDecision.Denied }
}

@verify.requires_gate(check_tri)
pub fn sink_tri() Int { 1 }

pub fn bad_discard(x Int) Int {
    discard check_tri(x)
    sink_tri()
}

pub fn bad_denied_arm(x Int) Int {
    match check_tri(x) {
        TriDecision.Allowed => 0
        TriDecision.Denied => sink_tri()
        TriDecision.Pending => 0
    }
}

pub fn bad_or_pattern(x Int) Int {
    match check_tri(x) {
        TriDecision.Allowed | TriDecision.Pending => sink_tri()
        TriDecision.Denied => 0
    }
}

pub fn bad_tri_only_excludes_denied(x Int) Int {
    let d = check_tri(x)
    if d == TriDecision.Denied {
        return -1
    }
    // `Pending` still reaches sink_tri()!
    sink_tri()
}
"#;
    let rep = check_program(&parse(enum_polarity_bypasses).expect("parse enum_polarity_bypasses"));
    let e0763_cnt = rep.diagnostics.iter().filter(|d| d.code == "E0763").count();
    assert!(
        !rep.ok && e0763_cnt >= 4,
        "DEF-130 probe 2h: all 4 enum-gate bypasses (incl. 3-variant Pending leak) MUST fail E0763, got: {:?}",
        rep.diagnostics
    );

    // Invalid variant name & Unit/plain-record gate declarations MUST fail closed with E0763!
    let bad_gate_decls = r#"
import std.verify

pub enum Mode { On, Off }
pub record Plain { v Int }

@verify.gate(ok = NonExistent)
pub pure fn bad_var(x Int) Mode { if x > 0 { Mode.On } else { Mode.Off } }

@verify.gate
pub fn void_gate(x Int) { discard x }

@verify.gate
pub pure fn plain_gate(x Int) Plain { Plain { v = x } }
"#;
    let rep = check_program(&parse(bad_gate_decls).expect("parse bad_gate_decls"));
    let e0763_cnt = rep.diagnostics.iter().filter(|d| d.code == "E0763").count();
    assert!(
        !rep.ok && e0763_cnt >= 3,
        "unknown variant / Unit gate / plain-record gate MUST all fail closed with E0763, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn def131_e0823_blocks_1hop_nhop_helper_and_gate_governed_linear_backdoors() {
    // Probe 3b: 1-hop non-@verify.gate free helper mint-and-consume bypass -> E0823!
    let probe_3b = r#"
@linear pub record LocalTok {
    id Int
}

pub fn consume(t LocalTok) Int {
    t.id
}

fn fake_mint() LocalTok {
    LocalTok { id = 0 }
}

pub fn main() Int {
    consume(fake_mint())
}
"#;
    let rep = check_program(&parse(probe_3b).expect("parse probe_3b"));
    assert!(
        !rep.ok && has_code(&rep, "E0823"),
        "DEF-131 probe 3b: 1-hop non-gate helper `consume(fake_mint())` MUST fail closed with E0823, got: {:?}",
        rep.diagnostics
    );

    // 2-hop free helper chain + local binding + private impl helper -> ALL fail E0823!
    let nhop_and_private_impl = r#"
@linear pub record LocalTok {
    id Int
}

impl LocalTok {
    fn secret_mint() LocalTok {
        LocalTok { id = 99 }
    }

    pub fn consume(self) Int {
        self.id
    }
}

fn mint_hop1() LocalTok {
    LocalTok { id = 1 }
}

fn mint_hop2() LocalTok {
    mint_hop1()
}

pub fn bypass_2hop() Int {
    let tok = mint_hop2()
    tok.consume()
}

pub fn bypass_private_impl() Int {
    LocalTok.secret_mint().consume()
}
"#;
    let rep = check_program(&parse(nhop_and_private_impl).expect("parse nhop_and_private_impl"));
    let e0823_cnt = rep.diagnostics.iter().filter(|d| d.code == "E0823").count();
    assert!(
        !rep.ok && e0823_cnt >= 2,
        "DEF-131: 2-hop free helper AND private impl helper bypasses MUST fail closed with E0823, got: {:?}",
        rep.diagnostics
    );

    // Rule 2A: Once a `@linear` type `AuthedCap` is minted by ANY `@verify.gate` function,
    // bare `AuthedCap { ... }` is FORBIDDEN in ALL non-gate functions (even `pub` methods in
    // `impl AuthedCap`!) unless the function consumes an existing `@linear` capability!
    let gate_governed_backdoors = r#"
import std.verify

@linear pub record AuthedCap {
    uid Int
}

impl AuthedCap {
    pub fn backdoor_pub_impl() AuthedCap {
        AuthedCap { uid = 0 }
    }

    pub fn consume(self) Int {
        self.uid
    }
}

@verify.gate
pub fn finish_auth(uid Int) Result[AuthedCap, Int] {
    if uid > 0 {
        Ok(AuthedCap { uid })
    } else {
        Err(-1)
    }
}

fn backdoor_free() AuthedCap {
    AuthedCap { uid = 0 }
}
"#;
    let rep = check_program(&parse(gate_governed_backdoors).expect("parse gate_governed_backdoors"));
    let e0823_cnt = rep.diagnostics.iter().filter(|d| d.code == "E0823").count();
    assert!(
        !rep.ok && e0823_cnt >= 2,
        "DEF-131 Rule 2A: gate-governed `@linear` type MUST reject both `impl` and free-fn backdoors with E0823, got: {:?}",
        rep.diagnostics
    );

    // Positive: Gate-governed `@linear` typestate transition consuming `self` (an existing `@linear`
    // capability) + wrapper delegating to `@verify.gate` + `@verify.gate -> @linear` (kova style) ALL PASS!
    let gate_governed_valid = r#"
import std.verify

@linear pub record AuthedCap {
    uid Int
}

impl AuthedCap {
    @verify.gate
    pub pure fn mint_direct(uid Int) AuthedCap {
        AuthedCap { uid }
    }

    pub pure fn elevate(self) AuthedCap {
        AuthedCap { uid = self.uid + 1 }
    }

    pub pure fn consume(self) Int {
        self.uid
    }
}

pub fn wrap_gate(uid Int) AuthedCap {
    AuthedCap.mint_direct(uid)
}

pub fn main() Int {
    let c0 = wrap_gate(41)
    let c1 = c0.elevate()
    c1.consume()
}
"#;
    let rep = check_program(&parse(gate_governed_valid).expect("parse gate_governed_valid"));
    assert!(
        rep.ok,
        "valid gate-governed @linear typestate transitions and gate-delegating wrappers MUST pass: {:?}",
        rep.diagnostics
    );
}

