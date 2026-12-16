//! Wave L-2a Front-End Ergonomics Integration Tests (Slim Formal-First Suite):
//! 1. Target-typed enum variant shorthand (`.Variant` / `.Variant(args)` / `.Variant { ... }`)
//!    + multiline `.PascalCase` parser guard (`foo()\n.Idle`) + `taut fmt` + fail-closed `E0205`.
//! 2. Named-field enum variants + variant-level `where` invariants:
//!    construction obligation (L0/L1-SMT fail-closed `E0412`), `match` assumption injection,
//!    `=` & `:` pattern syntax, and Comptime `TypeInfo` / `@derive(ToJson, FromJson, JsonSchema)`.
//! 3. Optional chaining (`??.` and `??[`) with single-eval desugaring, auto-flattening `Option[U]`,
//!    `??` / `?` interop (preserving `expr?.m()` as `(expr?).m()` Try), and fail-closed non-`Option` receiver rejection (`E0205`).

use std::fs;
use std::path::PathBuf;
use taut_syntax::{ExprKind, Item, format_taut_source, parse};
use taut_verify::check_program;

fn has_code(rep: &taut_verify::CheckReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
}

fn fresh_tmp_file(tag: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_l2a_{}_{}_{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.taut");
    fs::write(&file, src).unwrap();
    file
}

// =========================================================================
// 1. Target-Typed Enum Variant Shorthand (`.Variant`)
// =========================================================================

#[test]
fn dot_variant_positive_contexts_multiline_guard_and_fmt() {
    let src = r#"
pub enum CmpKind {
    CmpEq
    CmpUge
    CmpSlt
}

pub enum State {
    Idle
    Running(Int)
    Failed { pub code Int, pub retryable Bool }
}

pub record Job {
    pub state State
}

const DEFAULT_STATE State = .Idle

fn emit_cmp(kind CmpKind, a Int, b Int) Bool {
    match kind {
        .CmpEq => a == b
        .CmpUge => a >= b
        .CmpSlt => a < b
    }
}

fn side_effect(x Int) Int {
    x + 1
}

// CRITICAL PARSER GUARD: `side_effect(1)\n.Idle` MUST parse as statement `side_effect(1)`
// followed by tail expression `.Idle` (NEVER `side_effect(1).Idle`!).
fn next_state(s State, flag Bool) State {
    var cur State = .Idle
    cur = .Running(7)
    let j = Job { state = .Failed { code = 503, retryable = true } }
    let ok_eq = s == .Idle && .Idle == s && s != .Running(9)
    discard emit_cmp(.CmpUge, 5, 3)
    if flag && ok_eq {
        let opt Option[State] = .Some(.Idle)
        let unwrapped = opt ?? .Idle
        discard unwrapped
        return j.state
    }
    if cur == .Running(7) {
        side_effect(1)
        .Idle
    } else {
        .Running(42)
    }
}

pub fn check_match(s State) Int {
    match s {
        .Idle => 0
        .Running(n) => n
        .Failed { code, retryable = true } => code
        .Failed { code: c, retryable: false } => c + 1
    }
}
"#;
    let prog = parse(src).expect("Wave L-2a dot-variant program must parse cleanly");
    // Explicitly assert `side_effect(1)\n.Idle` parsed as 2 separate items (stmt + tail `.Idle`)!
    let next_fn = prog
        .items
        .iter()
        .find_map(|it| match it {
            Item::Fn(f) if f.name == "next_state" => Some(f),
            _ => None,
        })
        .expect("next_state fn");
    let tail_if = next_fn.body.tail.as_ref().expect("tail if");
    let ExprKind::If { then_block, .. } = &tail_if.kind else {
        panic!("expected tail if");
    };
    assert_eq!(
        then_block.stmts.len(),
        1,
        "multiline `side_effect(1)\\n.Idle` must keep `side_effect(1)` as its own statement"
    );
    assert!(
        matches!(then_block.tail.as_deref().map(|e| &e.kind), Some(ExprKind::Ident(s)) if s == ".Idle"),
        "multiline `side_effect(1)\\n.Idle` must parse `.Idle` as standalone tail Ident"
    );

    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "dot-variant positive test must verify cleanly, got: {:?}",
        rep.diagnostics
    );

    // `taut fmt` preserves `.Variant` cleanly & idempotently
    let once = format_taut_source(src);
    let twice = format_taut_source(&once);
    assert_eq!(once, twice, "taut fmt must be idempotent on `.Variant`");
    assert!(once.contains("emit_cmp(.CmpUge, 5, 3)"));
    assert!(once.contains("        .Idle\n"));
}

#[test]
fn dot_variant_negative_fail_closed_unknown_or_non_enum() {
    // 1. Unknown expected type: `let x = .Idle` -> fail closed with E0205
    let unknown_src = r#"
pub enum State {
    Idle
    Busy
}
pub fn bad() Int {
    let x = .Idle
    discard x
    0
}
"#;
    let rep1 = check_program(&parse(unknown_src).expect("parse unknown"));
    assert!(
        !rep1.ok && has_code(&rep1, "E0205"),
        "unknown expected type for `.Idle` MUST fail closed with E0205, got: {:?}",
        rep1.diagnostics
    );

    // 2. Non-Enum expected type: `let x Int = .Idle` -> fail closed with E0205
    let non_enum_src = r#"
pub enum State {
    Idle
}
pub fn bad() Int {
    let x Int = .Idle
    x
}
"#;
    let rep2 = check_program(&parse(non_enum_src).expect("parse non-enum"));
    assert!(
        !rep2.ok && has_code(&rep2, "E0205"),
        "non-Enum expected type for `.Idle` MUST fail closed with E0205, got: {:?}",
        rep2.diagnostics
    );

    // 3. Nonexistent variant on valid Enum: `let s State = .Bogus` -> fail closed with E0205
    let bogus_src = r#"
pub enum State {
    Idle
}
pub fn bad() State {
    .Bogus
}
"#;
    let rep3 = check_program(&parse(bogus_src).expect("parse bogus"));
    assert!(
        !rep3.ok && has_code(&rep3, "E0205"),
        "missing variant `.Bogus` on enum `State` MUST fail closed with E0205, got: {:?}",
        rep3.diagnostics
    );
}

// =========================================================================
// 2. Named-Field Enum Variants + Variant-Level `where` + JSON Derive
// =========================================================================

#[test]
fn named_enum_variant_where_positive_and_match_assumption_and_json_derive() {
    // Part A: Named-field enum variant construction, variant `where` verification,
    // and automatic `match` arm assumption injection into L0/L1-SMT.
    let src = r#"
pub alias AttemptSeq = Int where self >= 0
pub alias MicroUSD = Int where self >= 0

pub enum EffectResolution {
    DispatchDenied
    CompletedOk { pub attempt AttemptSeq, pub cost MicroUSD }
    OutcomeUnknown { pub attempt AttemptSeq, pub exited Bool, pub slot_held Bool }
        where !exited || !slot_held
}

pub fn make_valid(a AttemptSeq, exited Bool, slot_held Bool) EffectResolution
    requires !exited || !slot_held
{
    if a == 0 {
        return EffectResolution.OutcomeUnknown { attempt = a, exited = false, slot_held = true }
    }
    .OutcomeUnknown { attempt = a, exited = exited, slot_held = slot_held }
}

pub fn verify_match_assumptions(r EffectResolution) Int {
    match r {
        .DispatchDenied => 0
        .CompletedOk { attempt, cost } => {
            assert attempt >= 0
            assert cost >= 0
            attempt + cost
        }
        EffectResolution.OutcomeUnknown { attempt, exited = true, slot_held } => {
            // Variant `where !exited || !slot_held` + `exited == true` proves `!slot_held`!
            assert !slot_held
            attempt
        }
        .OutcomeUnknown { attempt: a, exited: e, slot_held: s } => {
            assert !e || !s
            if s {
                assert !e
            }
            a
        }
    }
}
"#;
    let rep = check_program(&parse(src).expect("parse named enum"));
    assert!(
        rep.ok,
        "named-field enum + variant `where` + match assumption injection must verify cleanly, got: {:?}",
        rep.diagnostics
    );

    // Part B: Comptime `TypeInfo` + `@derive(ToJson, FromJson, JsonSchema)` with named JSON fields
    // and auto-generated `FromJson` runtime guard for variant `where`.
    let json_src = r#"
import std.encoding.json.{JsonValue, JsonError, ToJson, FromJson, JsonSchema, encode, decode}

@derive(ToJson, FromJson, JsonSchema)
pub enum EffectResolution {
    DispatchDenied
    CompletedOk { pub attempt Int, pub cost Int }
    OutcomeUnknown { pub attempt Int, pub exited Bool, pub slot_held Bool }
        where !exited || !slot_held
}

pub fn roundtrip() Bool {
    let r = EffectResolution.OutcomeUnknown { attempt = 3, exited = false, slot_held = true }
    let s = encode[EffectResolution](r)
    let _sch = EffectResolution.json_schema()
    match decode[EffectResolution](s) {
        Ok(EffectResolution.OutcomeUnknown { attempt, exited, slot_held }) => {
            assert !exited || !slot_held
            attempt == 3 && !exited && slot_held
        }
        _ => false
    }
}
"#;
    let file = fresh_tmp_file("json_named_enum", json_src);
    let loaded = taut_pkg::load_program_with_imports(&file).expect("load json_named_enum");
    let _ = fs::remove_dir_all(file.parent().unwrap());
    let json_rep = check_program(&loaded);
    assert!(
        json_rep.ok,
        "@derive(ToJson, FromJson, JsonSchema) on named-field enum with variant `where` must verify cleanly, got: {:?}",
        json_rep.diagnostics
    );
}

#[test]
fn named_enum_variant_where_negative_fail_closed_e0412_and_fields() {
    // 1. Concrete violation of variant `where !exited || !slot_held` -> fail closed with E0412!
    let concrete_bad = r#"
pub enum EffectResolution {
    OutcomeUnknown { pub attempt Int, pub exited Bool, pub slot_held Bool }
        where !exited || !slot_held
}
pub fn bad() EffectResolution {
    EffectResolution.OutcomeUnknown { attempt = 1, exited = true, slot_held = true }
}
"#;
    let rep1 = check_program(&parse(concrete_bad).expect("parse concrete_bad"));
    assert!(
        !rep1.ok && has_code(&rep1, "E0412"),
        "concrete variant `where` violation MUST fail closed with E0412, got: {:?}",
        rep1.diagnostics
    );

    // 2. Unguarded symbolic construction via `.OutcomeUnknown` -> fail closed with E0412!
    let sym_bad = r#"
pub enum EffectResolution {
    OutcomeUnknown { pub attempt Int, pub exited Bool, pub slot_held Bool }
        where !exited || !slot_held
}
pub fn bad(a Int, exited Bool, slot_held Bool) EffectResolution {
    .OutcomeUnknown { attempt = a, exited = exited, slot_held = slot_held }
}
"#;
    let rep2 = check_program(&parse(sym_bad).expect("parse sym_bad"));
    assert!(
        !rep2.ok && has_code(&rep2, "E0412"),
        "unguarded symbolic variant `where` MUST fail closed with E0412, got: {:?}",
        rep2.diagnostics
    );

    // 3. Positional construction on named-field variant -> fail closed with E0204!
    let pos_bad = r#"
pub enum EffectResolution {
    CompletedOk { pub attempt Int, pub cost Int }
}
pub fn bad() EffectResolution {
    EffectResolution.CompletedOk(1, 2)
}
"#;
    let rep3 = check_program(&parse(pos_bad).expect("parse pos_bad"));
    assert!(
        !rep3.ok && has_code(&rep3, "E0204"),
        "positional call on named-field variant MUST fail closed with E0204, got: {:?}",
        rep3.diagnostics
    );

    // 4. P1 #1 soundness regression: mutating `inout x` between field initializers
    //    `{ a = x, b = bump(x), c = x }` MUST NOT falsely prove `where a == c`!
    let mut_field_bad = r#"
fn bump(inout x Int) Int {
    x += 1
    x
}

pub enum Pair {
    Same { pub a Int, pub b Int, pub c Int } where a == c
}

pub fn bad_explicit() Pair {
    var x = 1
    Pair.Same { a = x, b = bump(x), c = x }
}

pub fn bad_dot() Pair {
    var x = 1
    .Same { a = x, b = bump(x), c = x }
}
"#;
    let rep4 = check_program(&parse(mut_field_bad).expect("parse mut_field_bad"));
    let e0412_count = rep4.diagnostics.iter().filter(|d| d.code == "E0412").count();
    assert!(
        !rep4.ok && e0412_count >= 2,
        "variant `where a == c` across mutating field initializer MUST fail closed with E0412 for both explicit and `.Same`, got: {:?}",
        rep4.diagnostics
    );
}

#[test]
fn dot_variant_preserves_branch_local_proof_facts_for_variant_where() {
    // P1 #2 positive: branch-refined `n > 0`, block-local `let`, and `match` arm guards
    // MUST reach `.Positive { n }` variant `where` verification cleanly (0 errors).
    let ok_src = r#"
pub enum MaybePos {
    Empty
    Positive { pub n Int } where n > 0
}

pub fn from_if(n Int) MaybePos {
    if n > 0 {
        .Positive { n }
    } else {
        .Empty
    }
}

pub fn from_if_local(n Int) MaybePos {
    let r MaybePos = if n > 0 {
        let k = n
        .Positive { n = k }
    } else {
        .Empty
    }
    r
}

pub fn from_match_guard(opt Option[Int]) MaybePos {
    match opt {
        Some(v) if v > 0 => .Positive { n = v }
        _ => .Empty
    }
}
"#;
    let rep_ok = check_program(&parse(ok_src).expect("parse ok_src"));
    assert!(
        rep_ok.ok,
        "branch-refined `.Positive {{ n }}` MUST verify cleanly with 0 errors, got: {:?}",
        rep_ok.diagnostics
    );

    // P1 #2 fault-injection negative: flipped branch (`else` where `n <= 0`) MUST fail with E0412!
    let bad_src = r#"
pub enum MaybePos {
    Empty
    Positive { pub n Int } where n > 0
}

pub fn flipped_bad(n Int) MaybePos {
    if n > 0 {
        .Empty
    } else {
        .Positive { n }
    }
}
"#;
    let rep_bad = check_program(&parse(bad_src).expect("parse bad_src"));
    assert!(
        !rep_bad.ok && has_code(&rep_bad, "E0412"),
        "flipped branch `.Positive {{ n }}` under `n <= 0` MUST fail closed with E0412, got: {:?}",
        rep_bad.diagnostics
    );
}

// =========================================================================
// 3. Optional Chaining (`??.` and `??[`) + Try (`?.` / `?[`) Preservation
// =========================================================================

#[test]
fn optional_chaining_positive_auto_flatten_methods_index_and_coalesce() {
    let src = r#"
pub enum State {
    Idle
    Busy
}

pub record TlsConfig {
    pub cert_path Option[Text]
    pub port Int
}

impl TlsConfig {
    pub pure fn effective_port(self, bump Int) Int {
        self.port + bump
    }
    pub pure fn opt_cert(self) Option[Text] {
        self.cert_path
    }
}

pub record Config {
    pub tls Option[TlsConfig]
    pub ports Option[List[Int]]
}

pub fn cert_or_default(cfg Config) Text {
    // Auto-flattens Option[Option[Text]] -> Option[Text], chains cleanly with `??`
    let flat Option[Text] = cfg.tls??.cert_path
    let via_method Option[Text] = cfg.tls??.opt_cert()
    discard via_method
    flat ?? "default.pem"
}

pub fn port_or_zero(cfg Option[Config], fallback_list Option[List[Int]], opt_s Option[State]) Int {
    let p Option[Int] = cfg??.tls??.effective_port(10)
    let first Option[Int] = cfg??.ports??[0]
    // Spaced `?? [1, 2]` and `?? .Idle` MUST remain binary null-coalescing!
    let ls List[Int] = fallback_list ?? [1, 2]
    let st State = opt_s ?? .Idle
    let st2 State = opt_s??.Idle
    discard ls
    discard st
    discard st2
    (p ?? 0) + (first ?? 0)
}

pub fn propagate_with_try(cfg Option[Config]) Option[Text] {
    let cert Text = cfg??.tls??.cert_path?
    Some(cert)
}

// Single `?` MUST ALWAYS remain early-return `Try`: `res?.effective_port(1)` == `(res?).effective_port(1)`,
// `opt?.effective_port(1)` == `(opt?).effective_port(1)`, and `opt_xs?[0]` == `(opt_xs?)[0]`!
pub fn try_chaining_preserved(
    res Result[TlsConfig, Text],
    opt Option[TlsConfig],
    opt_xs Option[List[Int]]
) Result[Int, Text] {
    let a = res?.effective_port(1)
    discard opt
    discard opt_xs
    Ok(a)
}

pub fn try_chaining_preserved_option(
    opt Option[TlsConfig],
    opt_xs Option[List[Int]]
) Option[Int] {
    let p = opt?.effective_port(2)
    let xs = opt_xs?
    if len(xs) > 0 {
        Some(p + xs[0])
    } else {
        Some(p)
    }
}

pub fn try_bracket_preserved_option(opt_xs Option[List[Int]]) Option[Int] {
    let xs = opt_xs
    if xs.is_some() {
        let len_ok = xs??.len() ?? 0
        if len_ok > 0 {
            return Some(opt_xs?[0])
        }
    }
    None
}
"#;
    let prog = parse(src).expect("parse opt_chain");
    // Explicitly assert `res?.effective_port(1)` parsed with `ExprKind::Try` as method receiver!
    let try_fn = prog
        .items
        .iter()
        .find_map(|it| match it {
            Item::Fn(f) if f.name == "try_chaining_preserved" => Some(f),
            _ => None,
        })
        .expect("try_chaining_preserved");
    match &try_fn.body.stmts[0] {
        taut_syntax::Stmt::Let { value, .. } => match &value.kind {
            ExprKind::Call { callee, .. } => match &callee.kind {
                ExprKind::Field { target, field } => {
                    assert_eq!(field, "effective_port");
                    assert!(
                        matches!(target.kind, ExprKind::Try(_)),
                        "single `?` in `res?.effective_port(1)` MUST parse as `(res?).effective_port(1)`, got: {:?}",
                        target.kind
                    );
                }
                other => panic!("expected Field callee, got {:?}", other),
            },
            other => panic!("expected Call, got {:?}", other),
        },
        other => panic!("expected Let stmt, got {:?}", other),
    }

    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "optional chaining `??.` / `??[` + Try `?.` preservation suite must verify cleanly, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn optional_chaining_negative_non_option_receiver_rejected() {
    let bad_field = r#"
pub record Boxed {
    pub x Int
}
pub fn bad(b Boxed) Option[Int] {
    b??.x
}
"#;
    let rep1 = check_program(&parse(bad_field).expect("parse bad_field"));
    assert!(
        !rep1.ok && has_code(&rep1, "E0205"),
        "`??.` on non-Option record receiver MUST fail closed with E0205, got: {:?}",
        rep1.diagnostics
    );

    let bad_index = r#"
pub fn bad(xs List[Int]) Option[Int] {
    xs??[0]
}
"#;
    let rep2 = check_program(&parse(bad_index).expect("parse bad_index"));
    assert!(
        !rep2.ok && has_code(&rep2, "E0205"),
        "`??[` on non-Option List receiver MUST fail closed with E0205, got: {:?}",
        rep2.diagnostics
    );
}

// =========================================================================
// 4. Cross-Feature Synergy with Wave L-1 (`D-76`: `.match(...)`, `.as?`)
// =========================================================================

#[test]
fn wave_l1_l2a_synergy_match_pred_e0306_and_opt_chain_cast_match() {
    // Positive: `.match(.Idle)`, `.match(.Active { id: 1, .. })`,
    // `cfg??.tls??.port.as?(UInt16)`, and `cfg??.tls??.mode.match(.Strict)`
    // MUST parse, typecheck, and verify with zero errors and zero W0453/W0454/E0413 diagnostics.
    let ok_src = r#"
pub enum TlsMode {
    Relaxed
    Strict
}

pub enum WorkerState {
    Idle
    Active { pub id Int, pub mode TlsMode }
}

pub record TlsCfg {
    pub port Int
    pub mode TlsMode
}

pub record AppCfg {
    pub tls Option[TlsCfg]
}

pub fn check_synergy(st WorkerState, cfg Option[AppCfg]) Bool {
    let is_idle Bool = st.match(.Idle)
    let is_active_one Bool = st.match(.Active { id: 1, .. })
    let is_active_strict Bool = st.match(.Active { mode: .Strict, .. })
    let p Option[UInt16] = cfg??.tls??.port.as?(UInt16)
    let m Option[Bool] = cfg??.tls??.mode.match(.Strict)
    let port_ok Bool = match p {
        Some(v) => v.as(Int) == 443
        None => false
    }
    is_idle || is_active_one || is_active_strict || port_ok || (m ?? false)
}
"#;
    let rep_ok = check_program(&parse(ok_src).expect("parse synergy ok"));
    assert!(
        rep_ok.ok && rep_ok.diagnostics.is_empty(),
        "Wave L-1 + L-2a synergy positive test MUST pass with 0 diagnostics, got: {:?}",
        rep_ok.diagnostics
    );

    // Fault-injection negative: `st.match(.Active { id })` (shorthand binding, even when a
    // lowercase `const id` exists!) and `st.match(.Active { id, .. })` MUST fail closed with E0306!
    let bad_src = r#"
pub const id Int = 1

pub enum WorkerState {
    Idle
    Active { pub id Int, pub tag Int }
}

pub fn bad_shorthand_full(st WorkerState) Bool {
    st.match(.Active { id })
}

pub fn bad_shorthand_rest(st WorkerState) Bool {
    st.match(.Active { id, .. })
}
"#;
    let rep_bad = check_program(&parse(bad_src).expect("parse synergy bad"));
    let e0306_count = rep_bad
        .diagnostics
        .iter()
        .filter(|d| d.code == "E0306")
        .count();
    assert!(
        !rep_bad.ok && e0306_count >= 2,
        "named-field enum shorthand binding in `.match(.Active {{ id }})` MUST fail closed with E0306, got: {:?}",
        rep_bad.diagnostics
    );
}
