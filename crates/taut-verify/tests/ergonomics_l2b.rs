//! Wave L-2b: Type & Verification Ergonomics Integration Tests (Slim Formal-First).
//!
//! Covers all 4 Wave L-2b deliverables (1 positive + 1 fault-injection negative per rule):
//! 1. `std/core/ops.taut`: `ops.Into[T]` pruned, `ops.TryFrom[T]` added.
//! 2. Single-hop `?` automatic `From[E1]` error promotion (`VerifiedHir.try_error_conversions`,
//!    L0/L1 `requires` verification, strict 2-hop rejection).
//! 3. Unified trait-extensible conversions (`From`/`TryFrom` + nominal `type` `as`/`as?` +
//!    explicit IEEE-754 float `.trunc_as?(Int)` / `.round_as?(Int)` / `.floor_as?(Int)` /
//!    `.ceil_as?(Int)` returning `Option[Int]`, `None` on `NaN`/`±Inf`/OOB).
//! 4. Contract-bearing `pure fn(...) requires ... ensures ...` (Liskov `E0504` + indirect call
//!    `requires`/`ensures`) & non-escaping HOF closure monomorphization (0 `MirInst::Unsupported`,
//!    M5 verified, MIR eval, `@linear` single-shot callbacks vs multi-shot/dropped `E0821`).

use taut_mir::{MirInst, MirValue, eval_mir_fn, lower_program_to_ssa_mir, verify_mir_program};
use taut_syntax::{expand_program, parse};
use taut_verify::check_program;

fn parse_and_expand(src: &str) -> taut_syntax::Program {
    let mut prog = parse(src).unwrap_or_else(|e| panic!("parse failed: {:?}\nsrc:\n{}", e, src));
    expand_program(&mut prog).unwrap_or_else(|e| panic!("expand failed: {:?}", e));
    prog
}

fn verify_and_lower_mir(src: &str) -> (taut_verify::CheckReport, taut_mir::MirProgram) {
    let prog = parse_and_expand(src);
    let rep = check_program(&prog);
    let hints = rep.mir.to_mir_hints();
    let mir = lower_program_to_ssa_mir(&prog, &hints);
    (rep, mir)
}

fn assert_no_unsupported(mir: &taut_mir::MirProgram, fn_name: &str) {
    let mf = mir
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .unwrap_or_else(|| panic!("MIR function `{}` not found", fn_name));
    for bb in &mf.blocks {
        for inst in &bb.insts {
            if let MirInst::Unsupported { reason, .. } = inst {
                panic!("MIR function `{}` contains MirInst::Unsupported: {}", fn_name, reason);
            }
        }
    }
}

// =========================================================================
// Deliverable 1: `ops.Into[T]` Pruned & `ops.TryFrom[T]` Added in `std/core/ops.taut`
// =========================================================================

#[test]
fn d1_std_ops_prunes_into_and_defines_try_from() {
    let ops_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/core/ops.taut");
    let src = std::fs::read_to_string(&ops_path).expect("read std/core/ops.taut");
    assert!(
        !src.contains("pub trait Into["),
        "std/core/ops.taut must NOT define redundant `pub trait Into[T]`"
    );
    assert!(
        src.contains("pub trait TryFrom[T]"),
        "std/core/ops.taut must define `pub trait TryFrom[T]`"
    );
    assert!(
        src.contains("pure fn try_from(val T) Option[Self]"),
        "TryFrom[T] must declare `pure fn try_from(val T) Option[Self]`"
    );
    let prog = taut_pkg::load_program_with_imports(&ops_path)
        .expect("std/core/ops.taut must parse and load cleanly");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "std/core/ops.taut must verify cleanly: {:?}",
        rep.diagnostics
    );
}

// =========================================================================
// Deliverable 2: Single-Hop `?` Automatic `From[E1]` Error Promotion
// =========================================================================

#[test]
fn d2_try_single_hop_from_positive_hir_contract_and_mir_eval() {
    let src = r#"
pub trait From[T] {
    pure fn from(val T) Self
}

pub record IoErr { code Int where self >= 1 }
pub record AppErr { code Int where self >= 100 }

impl From[IoErr] for AppErr {
    pure fn from(e IoErr) AppErr
        requires e.code >= 1
        ensures result.code == e.code + 100
    {
        AppErr { code = e.code + 100 }
    }
}

pure fn read_io(fail Bool) Result[Int, IoErr] {
    if fail {
        Err(IoErr { code = 7 })
    } else {
        Ok(42)
    }
}

pub pure fn run_app(fail Bool) Result[Int, AppErr] {
    let v = read_io(fail)?
    Ok(v + 1)
}

pub pure fn test_ok() Int {
    match run_app(false) {
        Ok(n) => n
        Err(_) => -1
    }
}

pub pure fn test_err() Int {
    match run_app(true) {
        Ok(_) => -1
        Err(e) => e.code
    }
}
"#;
    let (rep, mir) = verify_and_lower_mir(src);
    assert!(
        rep.ok,
        "single-hop `?` From promotion must verify cleanly: {:?}",
        rep.diagnostics
    );
    assert!(
        !rep.mir.hir.try_error_conversions.is_empty(),
        "VerifiedHir.try_error_conversions must record resolved NodeId conversion"
    );
    for (nid, conv) in &rep.mir.hir.try_error_conversions {
        assert!(nid.is_valid(), "try_error_conversions must be keyed by valid NodeId");
        assert_eq!(conv.trait_name, "From");
        assert_eq!(conv.method_name, "from");
    }
    assert_no_unsupported(&mir, "run_app");
    assert_eq!(eval_mir_fn(&mir, "test_ok", &[]).unwrap(), MirValue::Int(43));
    assert_eq!(eval_mir_fn(&mir, "test_err", &[]).unwrap(), MirValue::Int(107));
}

#[test]
fn d2_try_rejects_two_hop_from_chain_and_unproved_from_requires() {
    // Negative 1: 2-hop transitive chain E1 -> Mid -> E2 MUST fail closed!
    let two_hop_src = r#"
pub trait From[T] {
    pure fn from(val T) Self
}
pub record E1 { x Int }
pub record Mid { x Int }
pub record E2 { x Int }

impl From[E1] for Mid {
    pure fn from(e E1) Mid { Mid { x = e.x } }
}
impl From[Mid] for E2 {
    pure fn from(m Mid) E2 { E2 { x = m.x } }
}

pure fn step1() Result[Int, E1] { Err(E1 { x = 1 }) }

pub pure fn bad_two_hop() Result[Int, E2] {
    let v = step1()?
    Ok(v)
}
"#;
    let rep = check_program(&parse_and_expand(two_hop_src));
    assert!(!rep.ok, "2-hop transitive `?` chain E1 -> Mid -> E2 MUST be rejected");
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E0205" && d.message.contains("From[E1]")),
        "expected E0205 mentioning `From[E1]` for `E2`, got: {:?}",
        rep.diagnostics
    );

    // Negative 2: `From.from` precondition not guaranteed by E1 MUST fail closed!
    let bad_req_src = r#"
pub trait From[T] {
    pure fn from(val T) Self
}
pub record E1 { code Int }
pub record E2 { code Int }

impl From[E1] for E2 {
    pure fn from(e E1) E2 requires e.code > 0 { E2 { code = e.code } }
}

pure fn step1(c Int) Result[Int, E1] { Err(E1 { code = c }) }

pub pure fn bad_req(c Int) Result[Int, E2] {
    let v = step1(c)?
    Ok(v)
}
"#;
    let rep2 = check_program(&parse_and_expand(bad_req_src));
    assert!(
        !rep2.ok && rep2.diagnostics.iter().any(|d| d.code == "E0440" || d.code == "E0441"),
        "unproved `E2.from` requires inside `?` MUST fail closed with E0440/E0441, got: {:?}",
        rep2.diagnostics
    );
}

// =========================================================================
// Deliverable 3: Unified Conversions (`From`/`TryFrom` + Nominal `type` + Float Methods)
// =========================================================================

#[test]
fn d3_unified_from_try_from_nominal_type_and_float_lossy_methods_positive() {
    let src = r#"
pub trait From[T] {
    pure fn from(val T) Self
}
pub trait TryFrom[T] {
    pure fn try_from(val T) Option[Self]
}

pub type Port = Int where self >= 0 && self <= 65535

pub record Meters { v Int where self >= 0 && self <= 1000000 }
pub record Centimeters { v Int where self >= 0 }
pub record PosCode { v Int where self > 0 }

impl From[Meters] for Centimeters {
    pure fn from(m Meters) Centimeters
        ensures result.v == m.v * 100
    {
        Centimeters { v = m.v * 100 }
    }
}

impl TryFrom[Int] for PosCode {
    pure fn try_from(n Int) Option[PosCode] {
        if n > 0 {
            Some(PosCode { v = n })
        } else {
            None
        }
    }
}

pub pure fn test_nominal_and_trait_casts(x Int) Int
    requires x >= 0 && x <= 65535
{
    // Nominal `type` infallible cast (proved via L0/L1!) + lossless unwrap back to Int
    let p = x as Port
    let back = p as Int

    // Nominal `type` fallible `as?` returns `Option[Port]`
    let p_ok = match 8080 as? Port {
        Some(q) => q as Int
        None => -1
    }
    let p_bad = match 70000 as? Port {
        Some(_) => -1
        None => 1
    }

    // User `From[Meters]` for `Centimeters` via `as`
    let m = Meters { v = 12 }
    let cm = m as Centimeters

    // User `TryFrom[Int]` for `PosCode` via `as?` -> `Option[PosCode]`
    let c_ok = match 5 as? PosCode {
        Some(c) => c.v
        None => -1
    }
    let c_bad = match (-3) as? PosCode {
        Some(_) => -1
        None => 2
    }

    back + p_ok + p_bad + cm.v + c_ok + c_bad
}

pub pure fn test_float_rounding_methods() Int {
    let nan = 0.0 / 0.0
    let pinf = 1.0 / 0.0
    let ninf = -1.0 / 0.0
    let oob = 9223372036854775808.0

    var score = 0
    match nan.trunc_as?(Int) { Some(_) => {} None => { score += 1 } }
    match pinf.round_as?(Int) { Some(_) => {} None => { score += 1 } }
    match ninf.floor_as?(Int) { Some(_) => {} None => { score += 1 } }
    match oob.ceil_as?(Int) { Some(_) => {} None => { score += 1 } }
    match (-3.7).trunc_as?(Int) { Some(n) => { if n == -3 { score += 1 } } None => {} }
    match (-3.2).floor_as?(Int) { Some(n) => { if n == -4 { score += 1 } } None => {} }
    match (3.2).ceil_as?(Int) { Some(n) => { if n == 4 { score += 1 } } None => {} }
    match (0.49999999999999994).round_as?(Int) { Some(n) => { if n == 0 { score += 1 } } None => {} }
    match (2.5).round_as?(Int) { Some(n) => { if n == 3 { score += 1 } } None => {} }
    match (-2.5).round_as?(Int) { Some(n) => { if n == -3 { score += 1 } } None => {} }
    let f32_val Float32 = (3.7) as Float32
    match f32_val.trunc_as?(Int) { Some(n) => { if n == 3 { score += 1 } } None => {} }
    score
}
"#;
    let (rep, mir) = verify_and_lower_mir(src);
    assert!(
        rep.ok,
        "unified conversions & float rounding methods must verify cleanly: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.mir.hir.cast_conversions.len() >= 5,
        "expected cast_conversions recorded in VerifiedHir, got {}",
        rep.mir.hir.cast_conversions.len()
    );
    assert_no_unsupported(&mir, "test_nominal_and_trait_casts");
    assert_no_unsupported(&mir, "test_float_rounding_methods");

    // 443 + 8080 + 1 + 1200 + 5 + 2 = 9731
    assert_eq!(
        eval_mir_fn(&mir, "test_nominal_and_trait_casts", &[MirValue::Int(443)]).unwrap(),
        MirValue::Int(9731)
    );
    assert_eq!(
        eval_mir_fn(&mir, "test_float_rounding_methods", &[]).unwrap(),
        MirValue::Int(11)
    );
}

#[test]
fn d3_conversions_negative_unproved_nominal_and_missing_try_from_and_two_hop() {
    // Negative 1: unproved `x as Port` MUST fail closed!
    let bad_port = r#"
pub type Port = Int where self >= 0 && self <= 65535
pub pure fn bad(x Int) Port { x as Port }
"#;
    let rep1 = check_program(&parse_and_expand(bad_port));
    assert!(!rep1.ok, "unproved `x as Port` MUST fail closed");

    // Negative 2: 2-hop `A as C` via `From[A] for B` + `From[B] for C` MUST fail closed!
    let bad_2hop = r#"
pub trait From[T] { pure fn from(val T) Self }
pub record A { v Int }
pub record B { v Int }
pub record C { v Int }
impl From[A] for B { pure fn from(a A) B { B { v = a.v } } }
impl From[B] for C { pure fn from(b B) C { C { v = b.v } } }
pub pure fn bad(a A) C { a as C }
"#;
    let rep2 = check_program(&parse_and_expand(bad_2hop));
    assert!(
        !rep2.ok && rep2.diagnostics.iter().any(|d| d.code == "E0205"),
        "2-hop `A as C` MUST fail closed with E0205, got: {:?}",
        rep2.diagnostics
    );

    // Negative 3: `as?` without `TryFrom[S]` MUST fail closed!
    let bad_try_from = r#"
pub record Src { v Int }
pub record Dst { v Int }
pub pure fn bad(s Src) Option[Dst] { s as? Dst }
"#;
    let rep3 = check_program(&parse_and_expand(bad_try_from));
    assert!(
        !rep3.ok && rep3.diagnostics.iter().any(|d| d.code == "E0205" && d.message.contains("TryFrom")),
        "missing `TryFrom` on `as?` MUST fail closed with E0205, got: {:?}",
        rep3.diagnostics
    );
}

// =========================================================================
// Deliverable 4: Contract-Bearing Function Types & Non-Escaping Closure Monomorphization
// =========================================================================

#[test]
fn d4_contract_bearing_fn_types_positive_and_liskov_negative() {
    // Positive: passing conforming named fn & lambda to contract-bearing `pure fn(...) requires ... ensures ...`
    // and using `f`'s `ensures` postcondition at the indirect call site!
    let ok_src = r#"
pure fn inc_nonneg(x Int) Int
    requires x >= 0 && x <= 1000
    ensures result >= 0 && result <= 1001
{
    x + 1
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

pub pure fn caller_named(v Int) Int
    requires v >= 0 && v <= 1000
    ensures result >= 0
{
    apply_checked(v, inc_nonneg)
}

pub pure fn caller_lambda(v Int) Int
    requires v >= 0 && v <= 1000
    ensures result >= 0
{
    let bias = 5
    apply_checked(v, |n| n + bias)
}
"#;
    let (rep, mir) = verify_and_lower_mir(ok_src);
    assert!(
        rep.ok,
        "contract-bearing `pure fn` + closure monomorphization must verify cleanly: {:?}",
        rep.diagnostics
    );
    assert_no_unsupported(&mir, "caller_named");
    assert_no_unsupported(&mir, "caller_lambda");
    let m5 = verify_mir_program(&mir);
    assert!(m5.is_ok(), "M5 MIR verification must pass cleanly: {:?}", m5);
    assert_eq!(
        eval_mir_fn(&mir, "caller_named", &[MirValue::Int(41)]).unwrap(),
        MirValue::Int(42)
    );
    assert_eq!(
        eval_mir_fn(&mir, "caller_lambda", &[MirValue::Int(37)]).unwrap(),
        MirValue::Int(42)
    );

    // Negative 1: Liskov postcondition violation (`ensures` too weak -> E0504)!
    let bad_ensures = r#"
pure fn neg_fn(x Int) Int
    requires x >= 0
    ensures result <= 0
{
    0 - x
}

pub pure fn apply_nonneg(
    x Int,
    f pure fn(n Int) Int requires n >= 0 ensures result >= 0
) Int
    requires x >= 0
    ensures result >= 0
{
    f(x)
}

pub pure fn bad_caller() Int {
    apply_nonneg(5, neg_fn)
}
"#;
    let rep_neg1 = check_program(&parse_and_expand(bad_ensures));
    assert!(
        !rep_neg1.ok && rep_neg1.diagnostics.iter().any(|d| d.code == "E0504"),
        "weaker `ensures` passed to contract-bearing `fn` param MUST fail with E0504, got: {:?}",
        rep_neg1.diagnostics
    );

    // Negative 2: Liskov precondition violation (`requires` too strong -> E0504)!
    let bad_requires = r#"
pure fn needs_ten(x Int) Int
    requires x >= 10
    ensures result >= 10
{
    x
}

pub pure fn apply_nonneg(
    x Int,
    f pure fn(n Int) Int requires n >= 0 ensures result >= 0
) Int
    requires x >= 0
    ensures result >= 0
{
    f(x)
}

pub pure fn bad_caller() Int {
    apply_nonneg(5, needs_ten)
}
"#;
    let rep_neg2 = check_program(&parse_and_expand(bad_requires));
    assert!(
        !rep_neg2.ok && rep_neg2.diagnostics.iter().any(|d| d.code == "E0504"),
        "stronger `requires` passed to contract-bearing `fn` param MUST fail with E0504, got: {:?}",
        rep_neg2.diagnostics
    );

    // Negative 3: Liskov purity violation (impure fn passed to `pure fn` -> E0504)!
    let bad_purity = r#"
fn impure_fn(x Int) Int {
    println("side effect")
    x + 1
}

pub pure fn apply_pure(x Int, f pure fn(n Int) Int) Int {
    f(x)
}

pub pure fn bad_caller() Int {
    apply_pure(5, impure_fn)
}
"#;
    let rep_neg3 = check_program(&parse_and_expand(bad_purity));
    assert!(
        !rep_neg3.ok && rep_neg3.diagnostics.iter().any(|d| d.code == "E0504"),
        "impure fn passed to `pure fn` param MUST fail with E0504, got: {:?}",
        rep_neg3.diagnostics
    );
}

#[test]
fn d4_non_escaping_hof_monomorphization_inout_combinators_and_linear_callbacks() {
    let src = r#"
pub record Tx { val Int }

@linear pub record Token { id Int }

impl Token {
    pub pure fn new(id Int) Token { Token { id = id } }
}

pub pure fn consume_token(t Token) Int {
    let Token { id = x } = t
    x
}

pub fn with_tx(f fn(inout Tx) Int) Int {
    var tx = Tx { val = 10 }
    let r = f(tx)
    r + tx.val
}

pub pure fn run_once(f pure fn() Int) Int {
    f()
}

pub fn test_hof_monomorph() Int {
    let delta = 7
    let tx_res = with_tx(|inout tx| {
        tx.val = tx.val + delta
        tx.val * 2
    })
    // tx.val becomes 17, callback returns 34, with_tx returns 34 + 17 = 51

    // Single-shot callback consuming a captured `@linear` resource!
    let tok = Token.new(100)
    let lin_res = run_once(|| consume_token(tok))

    // Builtin combinators (`Option.map`, `Result.map`, `List.filter`)
    let o Option[Int] = Some(5)
    let om = match o.map(|v| v + delta) {
        Some(n) => n
        None => 0
    }
    let r Result[Int, Text] = Ok(8)
    let rm = match r.map(|v| v * 2) {
        Ok(n) => n
        Err(_) => 0
    }
    let xs = [1, 2, 3, 4, 5]
    let big = xs.filter(|v| v > 3)

    // 51 + 100 + 12 + 16 + 2 = 181
    tx_res + lin_res + om + rm + big.len()
}
"#;
    let (rep, mir) = verify_and_lower_mir(src);
    assert!(
        rep.ok,
        "non-escaping HOFs (`with_tx`, `@linear` single-shot, combinators) must verify cleanly: {:?}",
        rep.diagnostics
    );
    assert_no_unsupported(&mir, "test_hof_monomorph");
    assert_eq!(
        eval_mir_fn(&mir, "test_hof_monomorph", &[]).unwrap(),
        MirValue::Int(181)
    );

    // Negative: capturing `@linear` token in a MULTI-SHOT callback MUST fail with `E0821`!
    let bad_multi_shot = r#"
@linear pub record Token { id Int }
impl Token {
    pub pure fn new(id Int) Token { Token { id = id } }
}
pub pure fn consume_token(t Token) Int {
    let Token { id = x } = t
    x
}

pub pure fn run_twice(f pure fn() Int) Int {
    f() + f()
}

pub pure fn bad_capture() Int {
    let tok = Token.new(9)
    run_twice(|| consume_token(tok))
}
"#;
    let rep_bad = check_program(&parse_and_expand(bad_multi_shot));
    assert!(
        !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0821"),
        "capturing `@linear` in multi-shot callback MUST be rejected with E0821, got: {:?}",
        rep_bad.diagnostics
    );
}
