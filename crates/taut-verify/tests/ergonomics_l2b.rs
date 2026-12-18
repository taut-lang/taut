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
    let prelude_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/prelude/prelude.taut");
    let src = std::fs::read_to_string(&ops_path).expect("read std/core/ops.taut");
    let prelude_src =
        std::fs::read_to_string(&prelude_path).expect("read std/prelude/prelude.taut");
    assert!(
        !src.contains("pub trait Into[") && !prelude_src.contains("pub trait Into["),
        "std/core/ops.taut and std/prelude/prelude.taut must NOT define redundant `pub trait Into[T]`"
    );
    assert!(
        prelude_src.contains("pub trait TryFrom[T]") && src.contains("TryFrom"),
        "std/prelude/prelude.taut must define `pub trait TryFrom[T]` and std/core/ops.taut must re-export it"
    );
    assert!(
        prelude_src.contains("pure fn try_from(val T) Option[Self]"),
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
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.code == "W0453" || d.code == "W0454"),
        "std/core/ops.taut must have 0 legacy W0453/W0454 warnings, got: {:?}",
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
import std.verify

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

impl Centimeters {
    pure fn from(m Meters) Centimeters
        ensures result.v == m.v * 100
    {
        Centimeters { v = m.v * 100 }
    }
}

// Wave L-1 + L-2b synergy: empty trait impl aggregates inherent `Centimeters.from(Meters)`!
impl From[Meters] for Centimeters {}

impl TryFrom[Int] for PosCode {
    pure fn try_from(n Int) Option[PosCode] {
        if n > 0 {
            Some(PosCode { v = n })
        } else {
            None
        }
    }
}

@verify.checkfree
pub pure fn test_proved_nominal_as_and_bang(x Int) Int
    requires x >= 0 && x <= 65535
{
    // Nominal `type` proved `.as(Port)` + proved `.as!(Port)` (trap elided under @verify.checkfree!)
    let p = x.as(Port)
    let q = x.as!(Port)
    p.as(Int) + q.as(Int)
}

pub pure fn test_nominal_and_trait_casts(x Int, dyn_port Int) Int
    requires x >= 0 && x <= 65535
{
    // Nominal `type` infallible `.as(Port)` (proved via L0/L1!) + lossless unwrap `.as(Int)`
    let p = x.as(Port)
    let back = p.as(Int)

    // Nominal `type` fallible `.as?(Port)` returns `Option[Port]` (0 heap alloc)
    let p_ok = match 8080.as?(Port) {
        Some(q) => q.as(Int)
        None => -1
    }
    let p_bad = match 70000.as?(Port) {
        Some(_) => -1
        None => 1
    }
    // Nominal `type` runtime-checked `.as!(Port)` (unproved `dyn_port` verified at runtime!)
    let p_bang = dyn_port.as!(Port).as(Int)

    // User `From[Meters]` for `Centimeters` via `.as(Centimeters)`
    let m = Meters { v = 12 }
    let cm = m.as(Centimeters)

    // User `TryFrom[Int]` for `PosCode` via `.as?(PosCode)` -> `Option[PosCode]` & `.as!(PosCode)`
    let c_ok = match 5.as?(PosCode) {
        Some(c) => c.v
        None => -1
    }
    let c_bad = match (-3).as?(PosCode) {
        Some(_) => -1
        None => 2
    }
    let c_bang = 7.as!(PosCode).v

    back + p_ok + p_bad + p_bang + cm.v + c_ok + c_bad + c_bang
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
    let f32_val Float32 = 3.7f32
    match f32_val.trunc_as?(Int) { Some(n) => { if n == 3 { score += 1 } } None => {} }
    score
}
"#;
    let (rep, mir) = verify_and_lower_mir(src);
    assert!(
        rep.ok,
        "unified chained conversions & float rounding methods must verify cleanly: {:?}",
        rep.diagnostics
    );
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.code == "W0453" || d.code == "W0454"),
        "chained conversions must emit 0 W0453/W0454 warnings, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.mir.hir.cast_conversions.len() >= 8,
        "expected cast_conversions recorded in VerifiedHir, got {}",
        rep.mir.hir.cast_conversions.len()
    );
    assert_no_unsupported(&mir, "test_proved_nominal_as_and_bang");
    assert_no_unsupported(&mir, "test_nominal_and_trait_casts");
    assert_no_unsupported(&mir, "test_float_rounding_methods");

    assert_eq!(
        eval_mir_fn(&mir, "test_proved_nominal_as_and_bang", &[MirValue::Int(80)]).unwrap(),
        MirValue::Int(160)
    );
    // 443 + 8080 + 1 + 9000 + 1200 + 5 + 2 + 7 = 18738
    assert_eq!(
        eval_mir_fn(
            &mir,
            "test_nominal_and_trait_casts",
            &[MirValue::Int(443), MirValue::Int(9000)]
        )
        .unwrap(),
        MirValue::Int(18738)
    );
    // Runtime-checked `.as!(Port)` MUST trap when `dyn_port` is out of range!
    assert!(
        eval_mir_fn(
            &mir,
            "test_nominal_and_trait_casts",
            &[MirValue::Int(443), MirValue::Int(70000)]
        )
        .is_err(),
        "out-of-range `70000.as!(Port)` MUST trap at runtime"
    );
    assert_eq!(
        eval_mir_fn(&mir, "test_float_rounding_methods", &[]).unwrap(),
        MirValue::Int(11)
    );
}

#[test]
fn d3_conversions_negative_unproved_nominal_checkfree_wrapping_and_two_hop() {
    // Negative 1: unproved `x.as(Port)` MUST fail closed with `E0413` (never silent trap)!
    let bad_port = r#"
pub type Port = Int where self >= 0 && self <= 65535
pub pure fn bad(x Int) Port { x.as(Port) }
"#;
    let rep1 = check_program(&parse_and_expand(bad_port));
    assert!(
        !rep1.ok && rep1.diagnostics.iter().any(|d| d.code == "E0413"),
        "unproved `x.as(Port)` MUST fail closed with E0413, got: {:?}",
        rep1.diagnostics
    );

    // Negative 2: 2-hop `a.as(C)` via `From[A] for B` + `From[B] for C` MUST fail closed with `E0205`!
    let bad_2hop = r#"
pub trait From[T] { pure fn from(val T) Self }
pub record A { v Int }
pub record B { v Int }
pub record C { v Int }
impl From[A] for B { pure fn from(a A) B { B { v = a.v } } }
impl From[B] for C { pure fn from(b B) C { C { v = b.v } } }
pub pure fn bad(a A) C { a.as(C) }
"#;
    let rep2 = check_program(&parse_and_expand(bad_2hop));
    assert!(
        !rep2.ok && rep2.diagnostics.iter().any(|d| d.code == "E0205"),
        "2-hop `a.as(C)` MUST fail closed with E0205, got: {:?}",
        rep2.diagnostics
    );

    // Negative 3: `.as?(Dst)` without `TryFrom[Src]` MUST fail closed with `E0205`!
    let bad_try_from = r#"
pub record Src { v Int }
pub record Dst { v Int }
pub pure fn bad(s Src) Option[Dst] { s.as?(Dst) }
"#;
    let rep3 = check_program(&parse_and_expand(bad_try_from));
    assert!(
        !rep3.ok && rep3.diagnostics.iter().any(|d| d.code == "E0205" && d.message.contains("TryFrom")),
        "missing `TryFrom` on `.as?` MUST fail closed with E0205, got: {:?}",
        rep3.diagnostics
    );

    // Negative 4: unproved `.as!(Port)` & `TryFrom` `.as!(PosCode)` under `@verify.checkfree` MUST fail with `E0622`!
    let bad_checkfree = r#"
import std.verify
pub trait TryFrom[T] { pure fn try_from(val T) Option[Self] }
pub type Port = Int where self >= 0 && self <= 65535
pub record PosCode { v Int where self > 0 }
impl TryFrom[Int] for PosCode {
    pure fn try_from(n Int) Option[PosCode] {
        if n > 0 { Some(PosCode { v = n }) } else { None }
    }
}
@verify.checkfree
pub pure fn bad_port_bang(x Int) Port { x.as!(Port) }
@verify.checkfree
pub pure fn bad_tryfrom_bang(x Int) PosCode { x.as!(PosCode) }
"#;
    let rep4 = check_program(&parse_and_expand(bad_checkfree));
    let e0622_count = rep4.diagnostics.iter().filter(|d| d.code == "E0622").count();
    assert!(
        !rep4.ok && e0622_count >= 2,
        "unproved `.as!(Port)` and `TryFrom` `.as!(PosCode)` under @verify.checkfree MUST fail with E0622, got: {:?}",
        rep4.diagnostics
    );

    // Negative 5: `.wrapping_as(T)` stays strictly two's-complement machine integers ONLY (`E0413`)!
    let bad_wrapping = r#"
pub trait From[T] { pure fn from(val T) Self }
pub type Port = Int where self >= 0 && self <= 65535
pub record M { v Int }
pub record Cm { v Int }
impl From[M] for Cm { pure fn from(m M) Cm { Cm { v = m.v } } }
pub pure fn bad_wrap_nominal(x Int) Port { x.wrapping_as(Port) }
pub pure fn bad_wrap_from(m M) Cm { m.wrapping_as(Cm) }
pub pure fn bad_wrap_float(f Float) Int { f.wrapping_as(Int) }
"#;
    let rep5 = check_program(&parse_and_expand(bad_wrapping));
    let e0413_count = rep5.diagnostics.iter().filter(|d| d.code == "E0413").count();
    assert!(
        !rep5.ok && e0413_count >= 3,
        "`.wrapping_as` on nominal/From/float MUST fail with E0413, got: {:?}",
        rep5.diagnostics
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

// =========================================================================
// R1 Soundness & Correctness Regression Suite (6 P1 findings)
// =========================================================================

#[test]
fn r1_1_linear_callback_rejects_short_circuit_and_try_early_exit() {
    let prelude = r#"
@linear pub record Token { id Int }
impl Token { pub pure fn new(id Int) Token { Token { id = id } } }
pub pure fn consume_token(t Token) Int {
    let Token { id = x } = t
    x
}
"#;
    // Negative A: `flag && f()` short-circuit skips `f()` when `flag == false` -> linear leak!
    let bad_and = format!(
        r#"{prelude}
pub pure fn run_and(flag Bool, f pure fn() Bool) Bool {{
    flag && f()
}}
pub pure fn bad_caller(flag Bool) Bool {{
    let tok = Token.new(1)
    run_and(flag, || consume_token(tok) > 0)
}}
"#
    );
    let rep_and = check_program(&parse_and_expand(&bad_and));
    assert!(
        !rep_and.ok && rep_and.diagnostics.iter().any(|d| d.code == "E0821"),
        "short-circuit `flag && f()` capturing `@linear` MUST fail with E0821, got: {:?}",
        rep_and.diagnostics
    );

    // Negative B: `let n = x?; Ok(n + f())` exits early on `Err` without calling `f()` -> linear leak!
    let bad_try = format!(
        r#"{prelude}
pub pure fn run_after_try(x Result[Int, Int], f pure fn() Int) Result[Int, Int] {{
    let n = x?
    Ok(n + f())
}}
pub pure fn bad_caller(x Result[Int, Int]) Result[Int, Int] {{
    let tok = Token.new(2)
    run_after_try(x, || consume_token(tok))
}}
"#
    );
    let rep_try = check_program(&parse_and_expand(&bad_try));
    assert!(
        !rep_try.ok && rep_try.diagnostics.iter().any(|d| d.code == "E0821"),
        "callback after `?` capturing `@linear` MUST fail with E0821, got: {:?}",
        rep_try.diagnostics
    );

    // Positive: `f()` runs unconditionally BEFORE `?` -> consumed exactly once on all paths!
    let ok_before_try = format!(
        r#"{prelude}
pub pure fn run_before_try(x Result[Int, Int], f pure fn() Int) Result[Int, Int] {{
    let v = f()
    let n = x?
    Ok(v + n)
}}
pub pure fn ok_caller(x Result[Int, Int]) Result[Int, Int] {{
    let tok = Token.new(3)
    run_before_try(x, || consume_token(tok))
}}
"#
    );
    let rep_ok = check_program(&parse_and_expand(&ok_before_try));
    assert!(
        rep_ok.ok,
        "callback unconditionally invoked before `?` MUST verify cleanly: {:?}",
        rep_ok.diagnostics
    );
}

#[test]
fn r1_2_linear_callback_rejects_recursive_forwarding() {
    let bad_rec = r#"
@linear pub record Token { id Int }
impl Token { pub pure fn new(id Int) Token { Token { id = id } } }
pub pure fn consume_token(t Token) Int {
    let Token { id = x } = t
    x
}

pub pure fn rec_call(n Int, f pure fn() Int) Int {
    if n <= 0 {
        f()
    } else {
        f() + rec_call(n - 1, f)
    }
}

pub pure fn bad_caller(n Int) Int {
    let tok = Token.new(7)
    rec_call(n, || consume_token(tok))
}
"#;
    let rep = check_program(&parse_and_expand(bad_rec));
    assert!(
        !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0821"),
        "recursive callback forwarding capturing `@linear` MUST fail with E0821, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn r1_3_liskov_inout_postcondition_separates_pre_and_post_state() {
    // Negative A: named fn mutates `inout x = -1` without `ensures x >= 0` MUST fail `E0504`!
    let bad_named = r#"
fn bad_mut(inout x Int) Int
    requires x >= 0
{
    x = -1
    0
}

pub fn run_mut(
    inout v Int,
    f fn(inout x Int) Int requires x >= 0 ensures x >= 0
) Int
    requires v >= 0
    ensures v >= 0
{
    f(v)
}

pub fn bad_caller() Int {
    var a = 5
    run_mut(a, bad_mut)
}
"#;
    let rep_named = check_program(&parse_and_expand(bad_named));
    assert!(
        !rep_named.ok && rep_named.diagnostics.iter().any(|d| d.code == "E0504"),
        "named `inout` fn violating postcondition MUST fail with E0504, got: {:?}",
        rep_named.diagnostics
    );

    // Negative B: lambda mutating `inout x = -1` MUST fail `E0504`!
    let bad_lambda = r#"
pub fn run_mut(
    inout v Int,
    f fn(inout x Int) Int requires x >= 0 ensures x >= 0
) Int
    requires v >= 0
    ensures v >= 0
{
    f(v)
}

pub fn bad_caller() Int {
    var a = 5
    run_mut(a, |inout x| { x = -1; 0 })
}
"#;
    let rep_lam = check_program(&parse_and_expand(bad_lambda));
    assert!(
        !rep_lam.ok && rep_lam.diagnostics.iter().any(|d| d.code == "E0504"),
        "lambda mutating `inout x = -1` against `ensures x >= 0` MUST fail with E0504, got: {:?}",
        rep_lam.diagnostics
    );

    // Positive: `ensures x >= old(x)` combined with `requires x >= 0` (pre-state `old(x) >= 0`)
    // soundly discharges `ensures x >= 0` for both named fn and lambda!
    let ok_mut = r#"
fn good_mut(inout x Int) Int
    requires x >= 0 && x <= 100
    ensures x >= old(x)
{
    x = x + 1
    0
}

pub fn run_mut(
    inout v Int,
    f fn(inout x Int) Int requires x >= 0 && x <= 100 ensures x >= 0
) Int
    requires v >= 0 && v <= 100
    ensures v >= 0
{
    f(v)
}

pub fn ok_caller() Int {
    var a = 5
    let r1 = run_mut(a, good_mut)
    var b = 5
    let r2 = run_mut(b, |inout x| { x = x + 1; 0 })
    r1 + r2 + a + b
}
"#;
    let rep_ok = check_program(&parse_and_expand(ok_mut));
    assert!(
        rep_ok.ok,
        "sound `inout` Liskov postcondition via `old(x)` must verify cleanly: {:?}",
        rep_ok.diagnostics
    );
}

#[test]
fn r1_4_try_symbolic_from_precondition_isolated_from_caller_locals() {
    // Negative: caller has unrelated local `e` with `e.code == 10 > 0` colliding with
    // `From[E1].from(e E1) requires e.code > 0`! Must STILL fail closed with E0440/E0441!
    let polluted_caller = r#"
pub trait From[T] {
    pure fn from(val T) Self
}
pub record E1 { code Int }
pub record E2 { code Int }

impl From[E1] for E2 {
    pure fn from(e E1) E2 requires e.code > 0 {
        E2 { code = e.code }
    }
}

pure fn step(c Int) Result[Int, E1] {
    Err(E1 { code = c })
}

pub pure fn bad_caller(c Int) Result[Int, E2] {
    let e = E1 { code = 10 }
    let v = step(c)?
    Ok(v + e.code)
}
"#;
    let rep_bad = check_program(&parse_and_expand(polluted_caller));
    assert!(
        !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0440" || d.code == "E0441"),
        "caller local `e` MUST NOT discharge `From[E1].from(e E1) requires e.code > 0`, got: {:?}",
        rep_bad.diagnostics
    );

    // Positive: when `E1.code` itself carries the invariant `where self > 0`, `?` proves it cleanly.
    let refined_err = r#"
pub trait From[T] {
    pure fn from(val T) Self
}
pub record E1 { code Int where self > 0 }
pub record E2 { code Int where self > 0 }

impl From[E1] for E2 {
    pure fn from(e E1) E2 requires e.code > 0 {
        E2 { code = e.code }
    }
}

pure fn step(c Int) Result[Int, E1] requires c > 0 {
    Err(E1 { code = c })
}

pub pure fn ok_caller(c Int) Result[Int, E2] requires c > 0 {
    let v = step(c)?
    Ok(v)
}
"#;
    let rep_ok = check_program(&parse_and_expand(refined_err));
    assert!(
        rep_ok.ok,
        "refined error type satisfying `From.from` requires must verify cleanly: {:?}",
        rep_ok.diagnostics
    );
}

#[test]
fn r1_5_stored_lambda_shadowed_capture_preserves_lexical_identity() {
    // Negative/Safety: inner `let cap = 999` shadows captured `cap = 1`, so `apply(10, f)`
    // MUST NOT specialize using the shadowing inner `cap`!
    let shadowed_src = r#"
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
"#;
    let mut prog = parse_and_expand(shadowed_src);
    taut_syntax::closure_mono::monomorphize_non_escaping_closures(&mut prog);
    let has_ho = prog.items.iter().any(|it| {
        matches!(it, taut_syntax::Item::Fn(f) if f.name.starts_with("__ho__apply__"))
    });
    assert!(
        !has_ho,
        "stored lambda whose capture `cap` is shadowed MUST NOT be specialized with shadowed ident"
    );

    // Positive: unshadowed stored lambda DOES specialize cleanly to 0 `Unsupported` and evaluates to 11.
    let unshadowed_src = r#"
pub fn apply(x Int, f fn(Int) Int) Int {
    f(x)
}

pub fn test_unshadowed() Int {
    let cap = 1
    let f = |x Int| x + cap
    apply(10, f)
}
"#;
    let mut pos_prog = parse_and_expand(unshadowed_src);
    taut_syntax::closure_mono::monomorphize_non_escaping_closures(&mut pos_prog);
    assert!(
        pos_prog
            .items
            .iter()
            .any(|it| matches!(it, taut_syntax::Item::Fn(f) if f.name.starts_with("__ho__apply__"))),
        "unshadowed stored lambda MUST still specialize via closure_mono"
    );
    let (rep, mir) = verify_and_lower_mir(unshadowed_src);
    assert!(rep.ok, "unshadowed stored lambda must verify cleanly: {:?}", rep.diagnostics);
    assert_no_unsupported(&mir, "test_unshadowed");
    assert_eq!(eval_mir_fn(&mir, "test_unshadowed", &[]).unwrap(), MirValue::Int(11));
}

#[test]
fn r1_6_recursive_swapped_callback_rejects_broken_specialization() {
    // Negative/Safety: `ping_pong(n - 1, g, f)` permutes callbacks across recursive call ->
    // MUST NOT specialize `ping_pong` with broken unswapped dispatch!
    let swapped_src = r#"
pub fn ping_pong(n Int, f fn(Int) Int, g fn(Int) Int) Int {
    if n <= 0 {
        f(0)
    } else {
        ping_pong(n - 1, g, f)
    }
}

pub fn caller() Int {
    ping_pong(1, |x Int| x + 10, |x Int| x + 200)
}
"#;
    let mut prog = parse_and_expand(swapped_src);
    taut_syntax::closure_mono::monomorphize_non_escaping_closures(&mut prog);
    let has_ho = prog.items.iter().any(|it| {
        matches!(it, taut_syntax::Item::Fn(f) if f.name.starts_with("__ho__ping_pong__"))
    });
    assert!(
        !has_ho,
        "recursive HOF swapping callback slots `ping_pong(n - 1, g, f)` MUST NOT specialize"
    );

    // Positive: position-invariant recursive HOF DOES specialize cleanly to 0 `Unsupported`.
    let invariant_rec_src = r#"
pub fn repeat_apply(n Int, x Int, f fn(Int) Int) Int {
    if n <= 0 {
        x
    } else {
        repeat_apply(n - 1, f(x), f)
    }
}

pub fn test_repeat() Int {
    repeat_apply(3, 10, |v Int| v + 2)
}
"#;
    let mut pos_prog = parse_and_expand(invariant_rec_src);
    taut_syntax::closure_mono::monomorphize_non_escaping_closures(&mut pos_prog);
    assert!(
        pos_prog.items.iter().any(|it| {
            matches!(it, taut_syntax::Item::Fn(f) if f.name.starts_with("__ho__repeat_apply__"))
        }),
        "position-invariant recursive HOF MUST still specialize via closure_mono"
    );
    let (rep, mir) = verify_and_lower_mir(invariant_rec_src);
    assert!(
        rep.ok,
        "position-invariant recursive HOF must verify cleanly: {:?}",
        rep.diagnostics
    );
    assert_no_unsupported(&mir, "test_repeat");
    assert_eq!(
        eval_mir_fn(&mir, "test_repeat", &[]).unwrap(),
        MirValue::Int(16)
    );
}

#[test]
fn l2a_l2b_synergy_opt_chain_auto_flattens_try_from_nominal_and_float_trunc() {
    let src = r#"
pub trait TryFrom[T] {
    pure fn try_from(val T) Option[Self]
}
pub type Port = Int where self >= 0 && self <= 65535
pub record PosCode { v Int where self > 0 }
impl TryFrom[Int] for PosCode {
    pure fn try_from(n Int) Option[PosCode] {
        if n > 0 { Some(PosCode { v = n }) } else { None }
    }
}
pub record Cfg {
    raw_port Int
    raw_code Int
    ratio Float
}

pub pure fn eval_cfg(cfg Option[Cfg]) Int {
    let p Option[Port] = cfg??.raw_port.as?(Port)
    let c Option[PosCode] = cfg??.raw_code.as?(PosCode)
    let r Option[Int] = cfg??.ratio.trunc_as?(Int)
    let pv = (p ?? 80.as(Port)).as(Int)
    let cv = match c { Some(x) => x.v, None => 0 }
    let rv = r ?? 0
    pv + cv + rv
}

pub pure fn run_synergy() Int {
    let good = Some(Cfg { raw_port = 8080, raw_code = 15, ratio = 4.9 })
    let bad_vals = Some(Cfg { raw_port = 70000, raw_code = -2, ratio = 0.0 / 0.0 })
    let none_cfg Option[Cfg] = None
    // (8080 + 15 + 4) + (80 + 0 + 0) + (80 + 0 + 0) = 8099 + 80 + 80 = 8259
    eval_cfg(good) + eval_cfg(bad_vals) + eval_cfg(none_cfg)
}
"#;
    let (rep, mir) = verify_and_lower_mir(src);
    assert!(
        rep.ok,
        "L-2a + L-2b `??.` + `.as?(Port)` / `.as?(PosCode)` / `.trunc_as?(Int)` must verify cleanly: {:?}",
        rep.diagnostics
    );
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.code == "W0453" || d.code == "W0454"),
        "synergy test must emit 0 legacy warnings, got: {:?}",
        rep.diagnostics
    );
    assert_no_unsupported(&mir, "eval_cfg");
    assert_no_unsupported(&mir, "run_synergy");
    assert_eq!(
        eval_mir_fn(&mir, "run_synergy", &[]).unwrap(),
        MirValue::Int(8259)
    );
}
