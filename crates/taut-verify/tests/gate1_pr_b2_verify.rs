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

// =========================================================================
// R2 Soundness & Correctness Regression Suite (Findings #1–#5, #7–#14, #16)
// =========================================================================

#[test]
fn r2_slice1_linear_destructuring_and_literal_eval_order_soundness() {
    // Finding #1: generic destructuring dropping linear field via `_` or `..` MUST fail E0821
    let f1_discard = r#"
@linear
pub record Tok {
    pub id Int
}
pub record Box[T] {
    pub value T
}
pub fn drop_box(b Box[Tok]) Int {
    let Box { value = _ } = b
    0
}
"#;
    let rep = check_src(f1_discard);
    assert!(
        !rep.ok && has_code(&rep, "E0821"),
        "Finding #1: `let Box {{ value = _ }} = b` on Box[Tok] must fail E0821, got:\n{:#?}",
        rep.diagnostics
    );

    let f1_rest = r#"
@linear
pub record Tok {
    pub id Int
}
pub record Box[T] {
    pub value T
    pub tag Int
}
pub fn rest_box(b Box[Tok]) Int {
    let Box { tag, .. } = b
    tag
}
"#;
    let rep_rest = check_src(f1_rest);
    assert!(
        !rep_rest.ok && has_code(&rep_rest, "E0821"),
        "Finding #1: `let Box {{ tag, .. }} = b` on Box[Tok] must fail E0821, got:\n{:#?}",
        rep_rest.diagnostics
    );

    let f1_ok = r#"
@linear
pub record Tok {
    pub id Int
}
pub record Box[T] {
    pub value T
}
pub fn ok_box(b Box[Tok]) Int {
    let Box { value } = b
    let Tok { id } = value
    id
}
"#;
    let rep_ok = check_src(f1_ok);
    assert!(
        rep_ok.ok,
        "Finding #1 positive: valid generic Box[Tok] destructuring must pass, got:\n{:#?}",
        rep_ok.diagnostics
    );

    // Finding #2: nested projected destructuring permits double consumption -> MUST fail E0821
    let f2_nested = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Inner {
    pub tok Tok
}
@linear
pub record Outer {
    pub inner Inner
}
pub fn consume_tok(t Tok) Int {
    let Tok { id } = t
    id
}
pub fn consume_outer(o Outer) Int {
    let Outer { inner } = o
    let Inner { tok } = inner
    consume_tok(tok)
}
pub fn bad_nested(o Outer) Int {
    let Inner { tok } = o.inner
    consume_tok(tok) + consume_outer(o)
}
"#;
    let rep2 = check_src(f2_nested);
    assert!(
        !rep2.ok && has_code(&rep2, "E0821"),
        "Finding #2: nested destructuring `o.inner` must fail E0821, got:\n{:#?}",
        rep2.diagnostics
    );

    // Finding #3: borrowed `inout` or `@mem.borrow` linear record destructuring -> MUST fail E0821
    let f3_inout = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Holder {
    pub tok Tok
}
pub fn steal_inout(inout h Holder) Int {
    let Holder { tok } = h
    let Tok { id } = tok
    id
}
"#;
    let rep3a = check_src(f3_inout);
    assert!(
        !rep3a.ok && has_code(&rep3a, "E0821"),
        "Finding #3: destructuring `inout` linear record must fail E0821, got:\n{:#?}",
        rep3a.diagnostics
    );

    let f3_borrow = r#"
import std.mem

@linear
pub record Tok {
    pub id Int
}
@linear
pub record Holder {
    pub tok Tok
}
@mem.borrow
pub fn steal_borrow(h Holder) Int {
    let Holder { tok } = h
    let Tok { id } = tok
    id
}
"#;
    let rep3b = check_src(f3_borrow);
    assert!(
        !rep3b.ok && has_code(&rep3b, "E0821"),
        "Finding #3: destructuring `@mem.borrow` linear record must fail E0821, got:\n{:#?}",
        rep3b.diagnostics
    );

    // Finding #4: MaybeLive branch join destructuring -> MUST fail E0821
    let f4_maybe = r#"
@linear
pub record Tok {
    pub id Int
}
pub fn consume_tok(t Tok) Int {
    let Tok { id } = t
    id
}
pub fn bad_branch_reuse(flag Bool, t Tok) Int {
    if flag {
        discard consume_tok(t)
    }
    let Tok { id } = t
    id
}
"#;
    let rep4 = check_src(f4_maybe);
    assert!(
        !rep4.ok && has_code(&rep4, "E0821"),
        "Finding #4: destructuring MaybeLive linear record must fail E0821, got:\n{:#?}",
        rep4.diagnostics
    );

    // Finding #5: Record literal later field mutating `x` via `inout` MUST NOT prove `a == x`
    let f5_bad = r#"
pub record Pair {
    pub a Int
    pub b Int
}
pub fn bump(inout x Int) Int {
    x = x + 10
    1
}
pub fn bad_literal_proof() Bool
    ensures result == true
{
    var x = 1
    let Pair { a, b } = Pair { a = x, b = bump(x) }
    a == x
}
"#;
    let rep5 = check_src(f5_bad);
    assert!(
        !rep5.ok,
        "Finding #5: record literal field mutated by later `inout` call MUST NOT verify `a == x`, got ok!"
    );
}

#[test]
fn r2_slice2_tag_shadowing_and_lean4_postcondition_result_uint64() {
    // Finding #7: parameter sharing an enum variant name must NOT prove false `.tag()` constant
    let f7_bad_enum_param = r#"
import std.ffi

@ffi.repr(UInt8)
pub enum Flag {
    A = 3,
    B = 9,
}

pub pure fn bad_tag_shadow(A Flag) Bool
    ensures result == true
{
    A.tag() == 3
}
"#;
    let rep7a = check_src(f7_bad_enum_param);
    assert!(
        !rep7a.ok,
        "Finding #7: param `A Flag` must NOT falsely verify `A.tag() == 3`!"
    );

    let f7_bad_int_param = r#"
import std.ffi

@ffi.repr(UInt8)
pub enum Flag {
    A = 3,
    B = 9,
}

pub pure fn bad_int_shadow(A Int) Bool
    ensures result == true
{
    A == 3
}
"#;
    let rep7b = check_src(f7_bad_int_param);
    assert!(
        !rep7b.ok,
        "Finding #7: plain Int param `A` sharing enum variant name must NOT verify false equality!"
    );

    // Finding #8: shadowed match-arm binding must NOT inherit outer enum's discriminant
    let f8_bad_shadow = r#"
import std.ffi

@ffi.repr(UInt8)
pub enum Outer {
    Only = 7,
}

@ffi.repr(UInt8)
pub enum Inner {
    X = 1,
    Y = 2,
}

pub enum Wrap {
    Boxed(Inner),
}

pub pure fn bad_match_shadow(e Outer, w Wrap) Bool
    ensures result == true
{
    match w {
        Wrap.Boxed(e) => e.tag() == 7
    }
}
"#;
    let rep8 = check_src(f8_bad_shadow);
    assert!(
        !rep8.ok,
        "Finding #8: shadowed match binding `e Inner` must NOT inherit outer `e Outer` discriminant 7!"
    );

    let f8_ok = r#"
import std.ffi

@ffi.repr(UInt8)
pub enum Outer {
    Only = 7,
}

@ffi.repr(UInt8)
pub enum Inner {
    X = 1,
    Y = 2,
}

pub enum Wrap {
    Boxed(Inner),
}

pub pure fn good_match_shadow(e Outer, w Wrap) Bool
    ensures result == true
{
    match w {
        Wrap.Boxed(e) => e.tag() >= 1 && e.tag() <= 2
    }
}
"#;
    let rep8_ok = check_src(f8_ok);
    assert!(
        rep8_ok.ok,
        "Finding #8 positive: shadowed match binding `e Inner` must verify `1 <= e.tag() <= 2`, got:\n{:#?}",
        rep8_ok.diagnostics
    );

    // Finding #9: Lean 4 postconditions must include `"result"` in `local_types` so `result.raw() >> 63` emits `tautUshr`
    let f9_src = r#"
@distinct
pub type VirtAddr = UInt64

pub pure fn identity_addr(x VirtAddr) VirtAddr
    ensures (result.raw() >> 63) <= 1
{
    x
}
"#;
    let mut prog9 = parse(f9_src).expect("parse f9");
    taut_syntax::expand_program(&mut prog9).expect("expand f9");
    let lean9 = export_program_to_lean4(&prog9, "F9ResultUshrSpec");
    assert!(
        lean9.lean_source.contains("tautUshr") && !lean9.lean_source.contains("tautAshr"),
        "Finding #9: Lean 4 postcondition `(result.raw() >> 63)` must emit `tautUshr`, never `tautAshr`:\n{}",
        lean9.lean_source
    );
}

#[test]
fn r2_slice3_ghost_modelcheck_and_ghost_let_record_soundness() {
    // Finding #10: Left shift i128 overflow must fail closed (never wrap to 0)
    let f10_src = r#"
import std.verify
pub record S10 { pub v Int }
pub enum E10 { Step }
pub pure fn init10() S10 { S10 { v = 1 } }
pub pure fn evs10() List[E10] { [E10.Step] }
@verify.model_check(name = "f10_shl_ovf", init = init10, events = evs10, step = step10, invariants = [inv10], max_states = 4)
pub pure fn step10(s S10, e E10) Result[S10, Text] { Err("done") }
ghost pure fn inv10(s S10) Bool {
    let big = (1 << 62) * (1 << 62)
    (big << 4) == 0
}
"#;
    let mut p10 = parse(f10_src).expect("parse f10");
    taut_syntax::expand_program(&mut p10).expect("expand f10");
    let mc10 = check_program_protocols(&p10);
    assert!(
        !mc10.ok,
        "Finding #10: `(2^124 << 4)` must fail closed on i128 shift overflow instead of wrapping to 0: {:#?}",
        mc10
    );

    // Finding #11: Huge index `2^64` must NOT truncate to `0` on `xs[idx]` or `xs.get(idx)`
    let f11_bad = r#"
import std.verify
pub record S11 { pub xs List[Int] }
pub enum E11 { Step }
pub pure fn init11() S11 { S11 { xs = [42] } }
pub pure fn evs11() List[E11] { [E11.Step] }
@verify.model_check(name = "f11_idx_trunc", init = init11, events = evs11, step = step11, invariants = [inv11], max_states = 4)
pub pure fn step11(s S11, e E11) Result[S11, Text] { Err("done") }
ghost pure fn inv11(s S11) Bool {
    let huge = (1 << 32) * (1 << 32)
    s.xs[huge] == 42
}
"#;
    let mut p11 = parse(f11_bad).expect("parse f11");
    taut_syntax::expand_program(&mut p11).expect("expand f11");
    let mc11 = check_program_protocols(&p11);
    assert!(
        !mc11.ok,
        "Finding #11: `s.xs[2^64]` must fail closed instead of truncating to index 0: {:#?}",
        mc11
    );

    let f11_get_ok = r#"
import std.verify
pub record S11b { pub xs List[Int] }
pub enum E11b { Step }
pub pure fn init11b() S11b { S11b { xs = [42] } }
pub pure fn evs11b() List[E11b] { [E11b.Step] }
@verify.model_check(name = "f11_get_none", init = init11b, events = evs11b, step = step11b, invariants = [inv11b], max_states = 4)
pub pure fn step11b(s S11b, e E11b) Result[S11b, Text] { Err("done") }
ghost pure fn inv11b(s S11b) Bool {
    let huge = (1 << 32) * (1 << 32)
    s.xs.get(huge).is_none()
}
"#;
    let mut p11b = parse(f11_get_ok).expect("parse f11b");
    taut_syntax::expand_program(&mut p11b).expect("expand f11b");
    let mc11b = check_program_protocols(&p11b);
    assert!(
        mc11b.ok,
        "Finding #11 positive: `s.xs.get(2^64)` must return None: {:#?}",
        mc11b
    );

    // Finding #12: Nested `UInt64` inside `List[UInt64]`, `Option[UInt64]`, and `(UInt64, UInt32)` stays unsigned
    let f12_src = r#"
import std.verify
pub record S12 {
    pub nums List[UInt64]
    pub opt Option[UInt64]
    pub pair (UInt64, UInt32)
}
pub enum E12 { Step }
pub pure fn init12() S12 {
    let big UInt64 = wrapping { (-1) as UInt64 }
    let mid UInt32 = wrapping { (-1) as UInt32 }
    S12 { nums = [big], opt = Some(big), pair = (big, mid) }
}
pub pure fn evs12() List[E12] { [E12.Step] }
@verify.model_check(name = "f12_nested_u64", init = init12, events = evs12, step = step12, invariants = [inv12], max_states = 4)
pub pure fn step12(s S12, e E12) Result[S12, Text] { Err("done") }
ghost pure fn inv12(s S12) Bool {
    let u64_max = ((1 << 32) * (1 << 32)) - 1
    let u32_max = (1 << 32) - 1
    s.nums[0] == u64_max && s.opt.unwrap() == u64_max && s.pair.0 == u64_max && s.pair.1 == u32_max
}
"#;
    let mut p12 = parse(f12_src).expect("parse f12");
    taut_syntax::expand_program(&mut p12).expect("expand f12");
    let mc12 = check_program_protocols(&p12);
    assert!(
        mc12.ok,
        "Finding #12: nested UInt64/UInt32 in containers must preserve exact unsigned values: {:#?}",
        mc12
    );

    // Finding #13: IEEE-754 floating-point comparisons (`-1.0 < 0.0`, `NaN == NaN` is false)
    let f13_ok = r#"
import std.verify
pub record S13 { pub x Float }
pub enum E13 { Step }
pub pure fn init13() S13 { S13 { x = -1.0 } }
pub pure fn evs13() List[E13] { [E13.Step] }
@verify.model_check(name = "f13_fp_cmp", init = init13, events = evs13, step = step13, invariants = [inv13], max_states = 4)
pub pure fn step13(s S13, e E13) Result[S13, Text] { Err("done") }
ghost pure fn inv13(s S13) Bool {
    (s.x < 0.0) && !(s.x > 0.0) && (-2.5 < s.x)
}
"#;
    let mut p13 = parse(f13_ok).expect("parse f13");
    taut_syntax::expand_program(&mut p13).expect("expand f13");
    let mc13 = check_program_protocols(&p13);
    assert!(
        mc13.ok,
        "Finding #13: signed IEEE-754 float ordering must hold (`-1.0 < 0.0`): {:#?}",
        mc13
    );

    let f13_nan = r#"
import std.verify
pub record S13n { pub x Float }
pub enum E13n { Step }
pub pure fn init13n() S13n { S13n { x = 0.0 } }
pub pure fn evs13n() List[E13n] { [E13n.Step] }
@verify.model_check(name = "f13_nan_eq", init = init13n, events = evs13n, step = step13n, invariants = [inv13n], max_states = 4)
pub pure fn step13n(s S13n, e E13n) Result[S13n, Text] { Err("done") }
ghost pure fn inv13n(s S13n) Bool {
    let nan = s.x / 0.0
    nan == nan
}
"#;
    let mut p13n = parse(f13_nan).expect("parse f13n");
    taut_syntax::expand_program(&mut p13n).expect("expand f13n");
    let mc13n = check_program_protocols(&p13n);
    assert!(
        !mc13n.ok,
        "Finding #13: `NaN == NaN` must evaluate to false under IEEE-754: {:#?}",
        mc13n
    );

    // Finding #14: mutations inside `if`/`match`/block propagate out AND early `return` is not swallowed
    let f14_mut_ok = r#"
import std.verify
pub record S14 { pub v Int }
pub enum E14 { Step }
pub pure fn init14() S14 { S14 { v = 1 } }
pub pure fn evs14() List[E14] { [E14.Step] }
@verify.model_check(name = "f14_scope_mut", init = init14, events = evs14, step = step14, invariants = [inv14], max_states = 4)
pub pure fn step14(s S14, e E14) Result[S14, Text] { Err("done") }
ghost pure fn inv14(s S14) Bool {
    var acc = 0
    if s.v > 0 {
        acc = 7
        let acc = 99
    }
    match s.v {
        _ => {
            acc += 3
        }
    }
    acc == 10
}
"#;
    let mut p14 = parse(f14_mut_ok).expect("parse f14");
    taut_syntax::expand_program(&mut p14).expect("expand f14");
    let mc14 = check_program_protocols(&p14);
    assert!(
        mc14.ok,
        "Finding #14: mutations to outer locals inside if/match must persist while inner shadows vanish: {:#?}",
        mc14
    );

    let f14_ret_bad = r#"
import std.verify
pub record S14r { pub v Int }
pub enum E14r { Step }
pub pure fn init14r() S14r { S14r { v = 1 } }
pub pure fn evs14r() List[E14r] { [E14r.Step] }
@verify.model_check(name = "f14_early_ret", init = init14r, events = evs14r, step = step14r, invariants = [inv14r], max_states = 4)
pub pure fn step14r(s S14r, e E14r) Result[S14r, Text] { Err("done") }
ghost pure fn inv14r(s S14r) Bool {
    {
        if s.v > 0 {
            return false
        }
    }
    true
}
"#;
    let mut p14r = parse(f14_ret_bad).expect("parse f14r");
    taut_syntax::expand_program(&mut p14r).expect("expand f14r");
    let mc14r = check_program_protocols(&p14r);
    assert!(
        !mc14r.ok,
        "Finding #14: early `return false` inside block/if MUST NOT be swallowed: {:#?}",
        mc14r
    );

    // Finding #16: `Stmt::LetRecord` in `ghost.rs` must record binding types so nested ghost field read fails E0703
    let f16_bad = r#"
pub record InnerGhost {
    pub public_v Int
    ghost secret_v Int
}
pub record OuterHolder {
    pub inner InnerGhost
}
pub fn leak_via_destr(o OuterHolder) Int {
    let OuterHolder { inner } = o
    inner.secret_v
}
"#;
    let rep16 = check_src(f16_bad);
    assert!(
        !rep16.ok && has_code(&rep16, "E0703"),
        "Finding #16: reading ghost field on `Stmt::LetRecord`-destructured binding must fail E0703, got:\n{:#?}",
        rep16.diagnostics
    );
}

// =========================================================================
// R3 Final Sign-Off Regression Tests (Items #1, #2, #4, #6, #7, #8)
// =========================================================================

#[test]
fn r3_p0_and_p1_verifier_soundness_and_ergonomics() {
    // R3 #1 [P0]: Recursive ADT match arm where payload binder shares scrutinee param name
    // MUST NOT overwrite payload substitution with scrutinee constructor (contradiction axiom!).
    let r3_1_bad = r#"
import std.ffi

@ffi.repr(UInt8)
pub enum Flag {
    A = 1,
    B = 2,
}

pub enum Tree {
    Leaf,
    Step(Tree, Flag),
}

pub pure fn parity(t Tree) Bool {
    match t {
        Tree.Leaf => false
        Tree.Step(t, e) => if e.tag() == 1 { !parity(t) } else { false }
    }
}

pub pure fn bogus_contradiction(t Tree) Bool
    ensures false
{
    parity(Tree.Step(t, Flag.A))
}
"#;
    let rep1_bad = check_src(r3_1_bad);
    assert!(
        !rep1_bad.ok,
        "R3 #1 [P0]: recursive match arm shadowing scrutinee param `t` MUST NOT produce contradiction axiom proving `ensures false`!"
    );

    let r3_1_ok = r#"
import std.ffi

@ffi.repr(UInt8)
pub enum Flag {
    A = 1,
    B = 2,
}

pub enum Tree {
    Leaf,
    Step(Tree, Flag),
}

pub pure fn parity(t Tree) Bool {
    match t {
        Tree.Leaf => false
        Tree.Step(t, e) => if e.tag() == 1 { !parity(t) } else { false }
    }
}

pub pure fn check_parity() Bool
    ensures result == true
{
    parity(Tree.Step(Tree.Leaf, Flag.A)) && !parity(Tree.Step(Tree.Step(Tree.Leaf, Flag.A), Flag.A))
}
"#;
    let rep1_ok = check_src(r3_1_ok);
    assert!(
        rep1_ok.ok,
        "R3 #1 positive: recursive ADT parity with shadowed binder `t` must verify cleanly:\n{:#?}",
        rep1_ok.diagnostics
    );

    // R3 #2: Early-return loop Lean 4 unsignedness (`return xs[i]` with `xs: List[UInt64]`)
    let r3_2_src = r#"
pub pure fn first_nonzero_u64(xs List[UInt64]) UInt64
    ensures (result >> 63) <= 1
{
    var i = 0
    while i < len(xs)
        invariant i >= 0 && i <= len(xs)
        decreases len(xs) - i
    {
        if xs[i] > 0 {
            return xs[i]
        }
        i = i + 1
    }
    0 as UInt64
}
"#;
    let mut prog2 = parse(r3_2_src).expect("parse r3_2");
    taut_syntax::expand_program(&mut prog2).expect("expand r3_2");
    let lean2 = export_program_to_lean4(&prog2, "R3LoopEarlyRetUshr");
    assert!(
        lean2.lean_source.contains("tautUshr") && !lean2.lean_source.contains("tautAshr"),
        "R3 #2: early-return loop postcondition `(result >> 63)` must emit `tautUshr`, never `tautAshr`:\n{}",
        lean2.lean_source
    );

    // R3 #4: `ghost.rs` generic field substitution on `ExprKind::Field` (`boxed.value.flag`)
    let r3_4_bad = r#"
pub record Secret {
    pub x Int
    ghost flag Int
}
pub record Box[T] {
    pub value T
}
pub record Holder {
    pub boxed Box[Secret]
}
pub fn leak_generic_field(h Holder) Int {
    let Holder { boxed } = h
    boxed.value.flag
}
"#;
    let rep4 = check_src(r3_4_bad);
    assert!(
        !rep4.ok && has_code(&rep4, "E0703"),
        "R3 #4: generic field access `boxed.value.flag` through `Box[Secret]` must fail E0703, got:\n{:#?}",
        rep4.diagnostics
    );

    // R3 #6: Intermediate binding bypass of projected/borrowed linear move MUST fail E0821
    let r3_6_proj = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Inner {
    pub tok Tok
}
@linear
pub record Outer {
    pub inner Inner
}
pub fn consume_tok(t Tok) Int {
    let Tok { id } = t
    id
}
pub fn consume_outer(o Outer) Int {
    let Outer { inner } = o
    let Inner { tok } = inner
    consume_tok(tok)
}
pub fn bypass_proj_via_tmp(o Outer) Int {
    let tmp = o.inner
    let Inner { tok } = tmp
    consume_tok(tok) + consume_outer(o)
}
"#;
    let rep6a = check_src(r3_6_proj);
    assert!(
        !rep6a.ok && has_code(&rep6a, "E0821"),
        "R3 #6: `let tmp = o.inner` bypass must fail E0821, got:\n{:#?}",
        rep6a.diagnostics
    );

    let r3_6_borrow = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Holder {
    pub tok Tok
}
pub fn bypass_inout_via_tmp(inout h Holder) Int {
    let tmp = h
    let Holder { tok } = tmp
    let Tok { id } = tok
    id
}
"#;
    let rep6b = check_src(r3_6_borrow);
    assert!(
        !rep6b.ok && has_code(&rep6b, "E0821"),
        "R3 #6: `let tmp = h` on inout linear param must fail E0821, got:\n{:#?}",
        rep6b.diagnostics
    );

    // R3 #7: Returning branch MUST NOT falsely create `MaybeLive` on fallthrough path!
    let r3_7_ok = r#"
@linear
pub record Tok {
    pub id Int
}
pub fn consume_tok(t Tok) Int {
    let Tok { id } = t
    id
}
pub fn early_return_branch_ok(flag Bool, t Tok) Int {
    if flag {
        return consume_tok(t)
    } else {
        ()
    }
    let Tok { id } = t
    id
}
"#;
    let rep7 = check_src(r3_7_ok);
    assert!(
        rep7.ok,
        "R3 #7: returning `if` branch must NOT falsely flag `t` as MaybeLive on fallthrough:\n{:#?}",
        rep7.diagnostics
    );

    // R3 #8: Ordinary `Stmt::Let` with record literal whose later field mutates `x` MUST NOT prove `a == x`
    let r3_8_bad = r#"
pub record Pair {
    pub a Int
    pub b Int
}
pub fn bump(inout x Int) Int {
    x = x + 10
    1
}
pub fn bad_let_reclit_proof() Bool
    ensures result == true
{
    var x = 1
    let tmp = Pair { a = x, b = bump(x) }
    let Pair { a, b } = tmp
    a == x
}
"#;
    let rep8 = check_src(r3_8_bad);
    assert!(
        !rep8.ok,
        "R3 #8: ordinary `let tmp = Pair {{ a = x, b = bump(x) }}` MUST NOT falsely verify `a == x`!"
    );
}

#[test]
fn r4_final_6_micro_polish_items() {
    // R4 #1: `__elem__result` in Lean 4 postconditions so `result[0] >> 63` on `List[UInt64]` emits `tautUshr`
    let r4_1_src = r#"
pub pure fn single_u64(x UInt64) List[UInt64]
    ensures len(result) == 1 && (result[0] >> 63) <= 1
{
    [x]
}
"#;
    let mut prog1 = parse(r4_1_src).expect("parse r4_1");
    taut_syntax::expand_program(&mut prog1).expect("expand r4_1");
    let lean1 = export_program_to_lean4(&prog1, "R4ResultElemUshr");
    assert!(
        lean1.lean_source.contains("tautUshr") && !lean1.lean_source.contains("tautAshr"),
        "R4 #1: postcondition `(result[0] >> 63)` on `List[UInt64]` must emit `tautUshr`, never `tautAshr`:\n{}",
        lean1.lean_source
    );

    // R4 #2: `box.value.len()` on `Box[GhostSeq[Int]]` in production code MUST fail E0703
    let r4_2_bad = r#"
pub record Box[T] {
    pub value T
}
pub fn leak_ghost_seq_len(b Box[GhostSeq[Int]]) Int {
    b.value.len()
}
"#;
    let rep2 = check_src(r4_2_bad);
    assert!(
        !rep2.ok && has_code(&rep2, "E0703"),
        "R4 #2: `b.value.len()` on `Box[GhostSeq[Int]]` must fail with E0703, got:\n{:#?}",
        rep2.diagnostics
    );

    // R4 #4: passing projected `o.inner` or borrowed `h` to a consuming call (`pass(...)`) MUST fail E0821
    let r4_4_proj_call = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Inner {
    pub tok Tok
}
@linear
pub record Outer {
    pub inner Inner
}
pub fn pass_inner(i Inner) Inner {
    i
}
pub fn consume_tok(t Tok) Int {
    let Tok { id } = t
    id
}
pub fn consume_outer(o Outer) Int {
    let Outer { inner } = o
    let Inner { tok } = inner
    consume_tok(tok)
}
pub fn bypass_proj_call(o Outer) Int {
    let tmp = pass_inner(o.inner)
    let Inner { tok } = tmp
    consume_tok(tok) + consume_outer(o)
}
"#;
    let rep4a = check_src(r4_4_proj_call);
    assert!(
        !rep4a.ok && has_code(&rep4a, "E0821"),
        "R4 #4: `pass_inner(o.inner)` partial move must fail E0821, got:\n{:#?}",
        rep4a.diagnostics
    );

    let r4_4_borrow_call = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Holder {
    pub tok Tok
}
pub fn pass_holder(h Holder) Holder {
    h
}
pub fn bypass_borrow_call(inout h Holder) Int {
    let tmp = pass_holder(h)
    let Holder { tok } = tmp
    let Tok { id } = tok
    id
}
"#;
    let rep4b = check_src(r4_4_borrow_call);
    assert!(
        !rep4b.ok && has_code(&rep4b, "E0821"),
        "R4 #4: `pass_holder(h)` consuming inout linear param must fail E0821, got:\n{:#?}",
        rep4b.diagnostics
    );

    // R4 #5: `let p = Pair { xs = [x], b = bump(x) }; p.xs[0] == x` MUST NOT falsely verify!
    let r4_5_bad = r#"
pub record ListPair {
    pub xs List[Int]
    pub b Int
}
pub fn bump(inout x Int) Int {
    x = x + 10
    1
}
pub fn bad_list_elem_proof() Bool
    ensures result == true
{
    var x = 1
    let p = ListPair { xs = [x], b = bump(x) }
    p.xs[0] == x
}
"#;
    let rep5 = check_src(r4_5_bad);
    assert!(
        !rep5.ok,
        "R4 #5: list-element equality `p.xs[0] == x` after later sibling `bump(x)` MUST NOT verify!"
    );
}
