//! Gate 1 PR-B2 Verifier & Formal Engine Regression Tests:
//! 1. Native `@linear record` destructuring (`Stmt::LetRecord`, `E0821`, `E0235`, 0 false positives)
//! 2. Transparent `.tag()` & `.raw()` in L0/L1 SMT & `--export-lean4` + `UInt64` unsigned shifts
//! 5. `@verify.model_check` `ghost pure fn` invariants & witnesses in mathematical ℤ (vs 64-bit `step`)
//! 6. `@verify.gate_only_raw` (`E0764`) + `@verify.requires_gate` Liskov (`E0504`) across `trait`/`dyn Trait` (`E0763`)
//! 7. `FnInfo.params` & `FnInfo.return_type` comptime reflection

use taut_syntax::parse;
use taut_verify::{check_program, check_program_protocols, export_program_to_lean4};

fn check_src(src: &str) -> taut_verify::CheckReport {
    let mut prog = parse(src).expect("parse program");
    taut_syntax::expand_program(&mut prog).expect("expand program");
    check_program(&prog)
}

fn has_code(report: &taut_verify::CheckReport, code: &str) -> bool {
    report.diagnostics.iter().any(|d| d.code == code)
}

// =========================================================================
// Deliverable 1: Native `@linear record` destructuring
// =========================================================================

#[test]
fn d1_linear_record_destructuring_consumes_container_precisely() {
    let ok_src = r#"
import std.verify

@linear
pub record InnerTok {
    pub id Int
}

@linear
pub record OuterPair {
    pub tok InnerTok
    pub count Int
}

@verify.gate
pub fn mint_outer() OuterPair {
    OuterPair { tok = InnerTok { id = 10 }, count = 32 }
}

pub fn consume_inner(t InnerTok) Int {
    let InnerTok { id } = t
    id
}

pub fn unpack_and_consume(p OuterPair) Int {
    let OuterPair { tok, count } = p
    consume_inner(tok) + count
}

pub fn main() Int {
    let p = mint_outer()
    unpack_and_consume(p)
}
"#;
    let rep = check_src(ok_src);
    assert!(
        rep.ok,
        "valid `@linear record` destructuring must pass with 0 E0821 errors, got:\n{:#?}",
        rep.diagnostics
    );

    // Negative 1: omitting a `@linear` field with `..` MUST emit E0821
    let bad_rest = r#"
@linear
pub record InnerTok {
    pub id Int
}

@linear
pub record OuterPair {
    pub tok InnerTok
    pub count Int
}

pub fn leak_via_rest(p OuterPair) Int {
    let OuterPair { count, .. } = p
    count
}
"#;
    let rep_rest = check_src(bad_rest);
    assert!(
        !rep_rest.ok && has_code(&rep_rest, "E0821"),
        "omitting a `@linear` field via `..` must fail with E0821, got:\n{:#?}",
        rep_rest.diagnostics
    );

    // Negative 2: discarding a `@linear` field via `_` MUST emit E0821
    let bad_discard = r#"
@linear
pub record InnerTok {
    pub id Int
}

@linear
pub record OuterPair {
    pub tok InnerTok
    pub count Int
}

pub fn leak_via_underscore(p OuterPair) Int {
    let OuterPair { tok = _, count } = p
    count
}
"#;
    let rep_disc = check_src(bad_discard);
    assert!(
        !rep_disc.ok && has_code(&rep_disc, "E0821"),
        "discarding a `@linear` field via `_` must fail with E0821, got:\n{:#?}",
        rep_disc.diagnostics
    );

    // Negative 3: unpacking a `@linear` field and failing to consume the bound variable MUST emit E0821
    let bad_unconsumed_field = r#"
@linear
pub record InnerTok {
    pub id Int
}

@linear
pub record OuterPair {
    pub tok InnerTok
    pub count Int
}

pub fn leak_unpacked_tok(p OuterPair) Int {
    let OuterPair { tok, count } = p
    count
}
"#;
    let rep_uncons = check_src(bad_unconsumed_field);
    assert!(
        !rep_uncons.ok && has_code(&rep_uncons, "E0821"),
        "unconsumed extracted `@linear` field must fail with E0821, got:\n{:#?}",
        rep_uncons.diagnostics
    );
}

// =========================================================================
// Deliverable 2: Transparent `.tag()` & `.raw()` in SMT & Lean 4 + UInt64 shift
// =========================================================================

#[test]
fn d2_transparent_tag_and_raw_in_smt_and_lean4_uint64_shifts() {
    let src = r#"
import std.ffi

@ffi.repr(UInt8)
pub enum PrivLevel {
    Guest = 1,
    User = 2,
    Admin = 3,
}

@distinct
pub type VirtAddr = UInt64

@distinct
pub type TaggedAddr[Tag] = UInt64

pub record PageTag {}

pub pure fn can_delegate(parent PrivLevel, child PrivLevel) Bool
    requires child.tag() <= parent.tag()
    ensures result == true
{
    child.tag() <= parent.tag()
}

pub pure fn admin_dominates_guest() Bool
    ensures result == true
{
    PrivLevel.Guest.tag() <= PrivLevel.Admin.tag()
}

pub pure fn page_frame(addr VirtAddr) UInt64
    ensures result <= addr.raw()
{
    addr.raw() >> 12
}

pub pure fn tagged_frame(addr TaggedAddr[PageTag]) UInt64
    ensures result <= addr.raw()
{
    addr.raw() >> 12
}
"#;
    let mut prog = parse(src).expect("parse d2 src");
    taut_syntax::expand_program(&mut prog).expect("expand d2 src");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "transparent `.tag()` and `.raw()` SMT obligations must verify cleanly (0 V1005), got:\n{:#?}",
        rep.diagnostics
    );

    let lean = export_program_to_lean4(&prog, "D2TagRawSpec");
    assert!(
        !lean.lean_source.contains("tautAshr"),
        "UInt64 `.raw() >> 12` (including phantom generic `@distinct`) must NOT degrade to signed `tautAshr`:\n{}",
        lean.lean_source
    );
    assert!(
        lean.lean_source.contains("tautUshr"),
        "UInt64 `.raw() >> 12` must emit unsigned `tautUshr` in Lean 4 export:\n{}",
        lean.lean_source
    );
    assert!(
        !lean.lean_source.contains(".tag"),
        "`.tag()` must be transparently lowered in Lean 4 export rather than leaving raw `.tag`:\n{}",
        lean.lean_source
    );
}

// =========================================================================
// Deliverable 5: `@verify.model_check` `ghost pure fn` invariants & witnesses
// =========================================================================

#[test]
fn d5_model_check_ghost_pure_fn_invariants_and_witnesses_in_math_z() {
    // State holds huge 64-bit balances (`9_000_000_000_000_000_000` each) whose sum
    // `18_000_000_000_000_000_000` EXCEEDS `i64::MAX` (`9_223_372_036_854_775_807`).
    // In `ghost pure fn` (mathematical ℤ per D-08), `s.a + s.b == 18_000_000_000_000_000_000`
    // evaluates cleanly without 64-bit overflow, while production `step` stays 64-bit checked!
    let src = r#"
import std.verify

pub record BigVault {
    pub a Int
    pub b Int
}

pub enum VaultEv {
    ShiftRight,
    ShiftLeft,
}

pub pure fn vault_init() BigVault {
    BigVault { a = 9000000000000000000, b = 9000000000000000000 }
}

pub pure fn vault_events() List[VaultEv] {
    [VaultEv.ShiftRight, VaultEv.ShiftLeft]
}

@verify.model_check(
    name = "ghost_math_z_conservation",
    init = vault_init,
    events = vault_events,
    step = vault_step,
    invariants = [ghost_total_conserved],
    witnesses = [ghost_shifted_witness],
    max_states = 16
)
pub pure fn vault_step(s BigVault, ev VaultEv) Result[BigVault, Text] {
    match ev {
        VaultEv.ShiftRight => {
            if s.a >= 9000000000000000000 && s.b <= 9000000000000000001 {
                Ok(BigVault { a = s.a - 1, b = s.b + 1 })
            } else {
                Err("limit")
            }
        }
        VaultEv.ShiftLeft => {
            if s.b > 9000000000000000000 {
                Ok(BigVault { a = s.a + 1, b = s.b - 1 })
            } else {
                Err("limit")
            }
        }
    }
}

ghost pure fn ghost_total_conserved(s BigVault) Bool {
    // 9e18 + 9e18 = 18e18 > i64::MAX! Proves exact mathematical ℤ evaluation!
    s.a + s.b == 9000000000000000000 + 9000000000000000000
}

ghost pure fn ghost_shifted_witness(s BigVault) Bool {
    s.b == 9000000000000000001
}
"#;
    let mut prog = parse(src).expect("parse ghost modelcheck");
    taut_syntax::expand_program(&mut prog).expect("expand ghost modelcheck");
    let chk = check_program(&prog);
    assert!(
        chk.ok,
        "`taut check` must pass with ghost pure fn modelcheck predicates:\n{:#?}",
        chk.diagnostics
    );
    let mc = check_program_protocols(&prog);
    assert!(
        mc.ok && mc.cases.len() == 1 && mc.cases[0].passed,
        "ghost pure fn invariant & witness in mathematical ℤ must pass exhaustively:\n{:#?}",
        mc
    );

    // Negative: production `step` MUST STILL trap on 64-bit signed overflow!
    let ovf_step_src = r#"
import std.verify

pub record OvfState {
    pub x Int
}

pub enum OvfEv {
    Boom,
}

pub pure fn ovf_init() OvfState {
    OvfState { x = 9223372036854775807 }
}

pub pure fn ovf_events() List[OvfEv] {
    [OvfEv.Boom]
}

@verify.model_check(
    name = "step_stays_checked_64bit",
    init = ovf_init,
    events = ovf_events,
    step = ovf_step,
    invariants = [ghost_ok],
    max_states = 8
)
pub pure fn ovf_step(s OvfState, ev OvfEv) Result[OvfState, Text] {
    match ev {
        OvfEv.Boom => Ok(OvfState { x = s.x + 1 })
    }
}

ghost pure fn ghost_ok(s OvfState) Bool {
    s.x >= 0
}
"#;
    let mut prog_ovf = parse(ovf_step_src).expect("parse ovf step");
    taut_syntax::expand_program(&mut prog_ovf).expect("expand ovf step");
    let mc_ovf = check_program_protocols(&prog_ovf);
    assert!(
        !mc_ovf.ok,
        "production `step` overflowing i64::MAX + 1 MUST still fail closed in 64-bit MIR:\n{:#?}",
        mc_ovf
    );
}

// =========================================================================
// Deliverable 6: `@verify.gate_only_raw` (`E0764`) + `@verify.requires_gate`
//                Liskov (`E0504`) across `trait` / `T: Trait` / `dyn Trait` (`E0763`)
// =========================================================================

#[test]
fn d6_gate_only_raw_enforces_e0764_outside_verify_gate() {
    let ok_src = r#"
import std.verify

@distinct
@verify.gate_only_raw
pub type UntrustedPrompt = Text

@verify.gate
pub fn sanitize_prompt(raw UntrustedPrompt) Result[Text, Text] {
    let s = raw.raw()
    if s.len() > 0 {
        Ok(s)
    } else {
        Err("empty")
    }
}

pub fn main() Int {
    let u = UntrustedPrompt.from("hello")
    match sanitize_prompt(u) {
        Ok(s) => s.len()
        Err(_) => 0
    }
}
"#;
    let rep_ok = check_src(ok_src);
    assert!(
        rep_ok.ok,
        "`.raw()` on `@verify.gate_only_raw` inside `@verify.gate` must pass, got:\n{:#?}",
        rep_ok.diagnostics
    );

    let bad_call_src = r#"
import std.verify

@distinct
@verify.gate_only_raw
pub type UntrustedPrompt = Text

pub fn bypass(raw UntrustedPrompt) Text {
    raw.raw()
}
"#;
    let rep_bad = check_src(bad_call_src);
    assert!(
        !rep_bad.ok && has_code(&rep_bad, "E0764"),
        "`.raw()` on `@verify.gate_only_raw` outside `@verify.gate` must fail with E0764, got:\n{:#?}",
        rep_bad.diagnostics
    );

    let bad_attr_target = r#"
import std.verify

@verify.gate_only_raw
pub type PlainAlias = Text

pub fn main() Int { 0 }
"#;
    let rep_bad_target = check_src(bad_attr_target);
    assert!(
        !rep_bad_target.ok && has_code(&rep_bad_target, "E0764"),
        "`@verify.gate_only_raw` on non-`@distinct` alias must fail with E0764, got:\n{:#?}",
        rep_bad_target.diagnostics
    );
}

#[test]
fn d6_requires_gate_liskov_e0504_and_generic_dyn_trait_e0763() {
    // 1. Liskov violation (`E0504`): impl strengthens `@verify.requires_gate` beyond trait
    let liskov_bad = r#"
import std.verify

@verify.gate
pub pure fn auth_ok(tok Int) Bool {
    tok > 0
}

pub trait Ledger {
    fn commit(self) Int
}

pub record StrictLedger {
    pub id Int
}

impl Ledger for StrictLedger {
    @verify.requires_gate(auth_ok)
    pub fn commit(self) Int {
        self.id
    }
}
"#;
    let rep_liskov = check_src(liskov_bad);
    assert!(
        !rep_liskov.ok && has_code(&rep_liskov, "E0504"),
        "`impl` strengthening `@verify.requires_gate` over `trait` must fail with E0504, got:\n{:#?}",
        rep_liskov.diagnostics
    );

    // 2. Valid Liskov matching & weakening + generic `T: Ledger` & `dyn Ledger` guarded calls PASS
    let poly_ok = r#"
import std.verify

@verify.gate
pub pure fn auth_ok(tok Int) Bool {
    tok > 0
}

@verify.requires_gate(auth_ok)
pub fn raw_write(x Int) Int {
    x
}

pub trait Ledger {
    @verify.requires_gate(auth_ok)
    fn commit(self) Int
}

pub record DiskLedger {
    pub id Int
}

impl Ledger for DiskLedger {
    @verify.requires_gate(auth_ok)
    pub fn commit(self) Int {
        raw_write(self.id)
    }
}

pub record MockLedger {
    pub id Int
}

// Weakening (requiring fewer gates than the trait) is Liskov-valid!
impl Ledger for MockLedger {
    pub fn commit(self) Int {
        self.id
    }
}

pub fn run_generic[T Ledger](l T, tok Int) Int {
    if auth_ok(tok) {
        l.commit()
    } else {
        0
    }
}

pub fn run_dyn(l dyn Ledger, tok Int) Int {
    if auth_ok(tok) {
        l.commit()
    } else {
        0
    }
}

pub fn main() Int {
    let d = DiskLedger { id = 7 }
    let m = MockLedger { id = 9 }
    run_generic(d, 1) + run_dyn(m, 1) + m.commit()
}
"#;
    let rep_poly_ok = check_src(poly_ok);
    assert!(
        rep_poly_ok.ok,
        "Liskov-valid impls + guarded `T: Ledger` and `dyn Ledger` calls must pass, got:\n{:#?}",
        rep_poly_ok.diagnostics
    );

    // 3. Unguarded generic `T: Ledger` call MUST fail with E0763
    let generic_bad = r#"
import std.verify

@verify.gate
pub pure fn auth_ok(tok Int) Bool {
    tok > 0
}

pub trait Ledger {
    @verify.requires_gate(auth_ok)
    fn commit(self) Int
}

pub fn bypass_generic[T Ledger](l T) Int {
    l.commit()
}
"#;
    let rep_gen_bad = check_src(generic_bad);
    assert!(
        !rep_gen_bad.ok && has_code(&rep_gen_bad, "E0763"),
        "unguarded call through `T: Ledger` must fail with E0763, got:\n{:#?}",
        rep_gen_bad.diagnostics
    );

    // 4. Unguarded `dyn Ledger` call MUST fail with E0763
    let dyn_bad = r#"
import std.verify

@verify.gate
pub pure fn auth_ok(tok Int) Bool {
    tok > 0
}

pub trait Ledger {
    @verify.requires_gate(auth_ok)
    fn commit(self) Int
}

pub fn bypass_dyn(l dyn Ledger) Int {
    l.commit()
}
"#;
    let rep_dyn_bad = check_src(dyn_bad);
    assert!(
        !rep_dyn_bad.ok && has_code(&rep_dyn_bad, "E0763"),
        "unguarded call through `dyn Ledger` must fail with E0763, got:\n{:#?}",
        rep_dyn_bad.diagnostics
    );
}

// =========================================================================
// Deliverable 7: `FnInfo.params` & `FnInfo.return_type` comptime reflection
// =========================================================================

#[test]
fn d7_fn_info_params_and_return_type_reflection() {
    let src = r#"
pub attr endpoint(path Text)

pub type PosInt = Int where self > 0

@endpoint("/orders")
pub fn create_order(user_id PosInt, amount Int where self > 0, inout seq Int) Result[Text, Text] {
    seq = seq + 1
    Ok("ok")
}

@comptime.check
comptime fn emit_route_manifest() {
    let aid = attr_id(endpoint)
    let fns = fns_with_attr(aid)
    var out = ""
    for i in 0..len(fns) {
        let fi = fns[i]
        out = out ++ fi.name ++ "->" ++ fi.return_type ++ "|"
        for pi in 0..len(fi.params) {
            let p = fi.params[pi]
            let io_s = if p.is_inout { "inout:" } else { "" }
            out = out ++ io_s ++ p.name ++ ":" ++ p.ty ++ "[" ++ p.refinement ++ "];"
        }
    }
    comptime_emit_artifact("routes/manifest.txt", out)
}

pub fn main() Int { 0 }
"#;
    let mut prog = parse(src).expect("parse d7 reflection");
    taut_syntax::expand_program(&mut prog).expect("expand d7 reflection");
    let rep = check_program(&prog);
    assert!(rep.ok, "d7 reflection program must check cleanly: {:#?}", rep.diagnostics);
    let art = prog
        .comptime_artifacts
        .get("routes/manifest.txt")
        .expect("must emit routes/manifest.txt artifact");
    assert!(
        art.contains("create_order->Result[Text, Text]|"),
        "expected return_type in FnInfo, got: {}",
        art
    );
    assert!(
        art.contains("user_id:PosInt[(self > 0)];"),
        "expected alias refinement on ParamInfo, got: {}",
        art
    );
    assert!(
        art.contains("amount:Int[(self > 0)];"),
        "expected inline where refinement on ParamInfo, got: {}",
        art
    );
    assert!(
        art.contains("inout:seq:Int[];"),
        "expected is_inout on ParamInfo, got: {}",
        art
    );
}
