//! Comprehensive Slice 1 formal verification tests for `@verify.law`:
//! - General `@verify.law` trait law declarations (zero new lexer keywords)
//! - Concrete `impl Trait for Type` law verification & Z3 counterexample rejection (`E0504`)
//! - Certificate invalidation refusing generic callers whose type arg failed `@verify.law` (`E0505`)
//! - Generic caller proof reuse derived purely from trait `@verify.law` definitions
//!   (including brand-new user-defined `@verify.law` traits with ZERO Rust compiler whitelisting!)
//! - Per-item cache invalidation on `impl` edit while unaffected generic callers hit cache

use taut_syntax::parse;
use taut_verify::db::{clear_fn_mem_cache, fn_cache_stats, reset_fn_cache_stats};
use taut_verify::{check_program, check_program_with_config, CheckConfig};

fn has_code(rep: &taut_verify::CheckReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
}

#[test]
fn slice1_positive_custom_eq_ord_bounded_records_and_generic_callers() {
    let src = r#"
pub record GoodId {
    pub v Int
}

impl PartialEq for GoodId {
    pub pure fn eq(self, other GoodId) Bool {
        self.v == other.v
    }
}

impl Eq for GoodId {}

pub record BytePct {
    pub v Int
    where v >= 0 && v <= 100
}

impl PartialEq for BytePct {
    pub pure fn eq(self, other BytePct) Bool {
        self.v == other.v
    }
}

impl Eq for BytePct {}

impl PartialOrd for BytePct {
    pub pure fn partial_cmp(self, other BytePct) Option[Int] {
        Some(self.cmp(other))
    }
}

impl Ord for BytePct {
    pub pure fn cmp(self, other BytePct) Int {
        if self.v < other.v {
            -1
        } else if self.v > other.v {
            1
        } else {
            0
        }
    }
}

impl Bounded for BytePct {
    pub pure fn min_value() BytePct {
        BytePct { v = 0 }
    }
    pub pure fn max_value() BytePct {
        BytePct { v = 100 }
    }
}

pub pure fn check_refl[T Eq](x T) Bool
    ensures result == true
{
    x.eq(x)
}

pub pure fn check_sym[T Eq](x T, y T) Bool
    ensures result == true
{
    x.eq(y) == y.eq(x)
}

pub pure fn check_cmp_eq[T Ord](x T, y T) Bool
    ensures result == true
{
    (x.cmp(y) == 0) == x.eq(y)
}

pub pure fn check_bounded[T Bounded](x T) Bool
    ensures result == true
{
    T.min_value() <= x && x <= T.max_value()
}

pub pure fn check_nonneg[T UnsignedInt](x T) Bool
    ensures result == true
{
    x >= T.zero()
}

pub fn exercise() Bool {
    let g = GoodId { v = 42 }
    let p = BytePct { v = 75 }
    check_refl(g)
        && check_sym(g, GoodId { v = 7 })
        && check_refl(p)
        && check_cmp_eq(p, BytePct { v = 50 })
        && check_bounded(p)
        && check_bounded(10u8)
        && check_nonneg(10u8)
}
"#;
    let rep = check_program(&parse(src).expect("parse positive slice1"));
    assert!(
        rep.ok,
        "Valid custom Eq/Ord/Bounded records and generic callers must verify 100%, got: {:?}",
        rep.diagnostics
    );
    let proved_fns: Vec<&str> = rep.proofs.iter().map(|p| p.id.fn_name.as_str()).collect();
    for expected in [
        "GoodId::Eq::law_refl",
        "GoodId::Eq::law_sym",
        "BytePct::Eq::law_refl",
        "BytePct::Eq::law_sym",
        "BytePct::Ord::law_cmp_eq",
        "BytePct::Bounded::law_bounds",
    ] {
        assert!(
            proved_fns.contains(&expected),
            "expected proof record for `{}`, got proofs: {:?}",
            expected,
            proved_fns
        );
    }
}

#[test]
fn slice1_negative_broken_eq_fails_with_counterexample_and_invalidates_certificate() {
    let src = r#"
pub record BadId {
    pub v Int
}

impl PartialEq for BadId {
    pub pure fn eq(self, other BadId) Bool {
        false
    }
}

impl Eq for BadId {}

pub pure fn check_refl[T Eq](x T) Bool
    ensures result == true
{
    x.eq(x)
}

pub fn call_with_bad() Bool {
    check_refl(BadId { v = 1 })
}
"#;
    let rep = check_program(&parse(src).expect("parse broken Eq"));
    assert!(!rep.ok, "Broken `impl Eq for BadId` MUST fail verification");
    let law_diag = rep
        .diagnostics
        .iter()
        .find(|d| d.code == "E0504" && d.message.contains("law_refl"))
        .unwrap_or_else(|| {
            panic!(
                "expected E0504 for `law_refl` on BadId, got: {:?}",
                rep.diagnostics
            )
        });
    assert!(
        !law_diag.counterexample.is_empty()
            || law_diag
                .notes
                .iter()
                .any(|n| n.contains("counterexample") || n.contains("bitmask") || n.contains("conflict")),
        "broken `law_refl` must produce a diagnostic counterexample or L0 disproof, got: {:?}",
        law_diag
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E0505" && d.message.contains("BadId") && d.message.contains("Eq")),
        "generic caller `check_refl(BadId)` MUST be refused with E0505 certificate invalidation, got: {:?}",
        rep.diagnostics
    );

    // Also test a non-trivial broken `eq` (`self.v > 0 && self.v == other.v`) that produces a
    // concrete Z3 counterexample (`x__v <= 0`).
    let src_z3 = r#"
pub record PartialBadId {
    pub v Int
}

impl PartialEq for PartialBadId {
    pub pure fn eq(self, other PartialBadId) Bool {
        self.v > 0 && self.v == other.v
    }
}

impl Eq for PartialBadId {}
"#;
    let rep_z3 = check_program(&parse(src_z3).expect("parse PartialBadId"));
    assert!(!rep_z3.ok, "PartialBadId MUST fail `law_refl` for v <= 0");
    assert!(
        rep_z3
            .diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("law_refl") && !d.counterexample.is_empty()),
        "expected E0504 with concrete Z3 counterexample for PartialBadId, got: {:?}",
        rep_z3.diagnostics
    );
}

#[test]
fn slice1_negative_asymmetric_eq_fails_law_sym() {
    let src = r#"
pub record AsymId {
    pub v Int
}

impl PartialEq for AsymId {
    pub pure fn eq(self, other AsymId) Bool {
        self.v <= other.v
    }
}

impl Eq for AsymId {}

pub pure fn check_sym[T Eq](x T, y T) Bool
    ensures result == true
{
    x.eq(y) == y.eq(x)
}

pub fn use_asym() Bool {
    check_sym(AsymId { v = 1 }, AsymId { v = 2 })
}
"#;
    let rep = check_program(&parse(src).expect("parse asymmetric Eq"));
    assert!(!rep.ok, "Asymmetric `impl Eq for AsymId` MUST fail `law_sym`");
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("law_sym") && !d.counterexample.is_empty()),
        "expected E0504 with concrete Z3 counterexample on `law_sym`, got: {:?}",
        rep.diagnostics
    );
    assert!(
        has_code(&rep, "E0505"),
        "generic caller using `AsymId` must be refused with E0505, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn slice1_negative_broken_ord_fails_law_cmp_eq() {
    let src = r#"
pub record BadOrd {
    pub v Int
}

impl PartialEq for BadOrd {
    pub pure fn eq(self, other BadOrd) Bool {
        self.v == other.v
    }
}

impl Eq for BadOrd {}

impl PartialOrd for BadOrd {
    pub pure fn partial_cmp(self, other BadOrd) Option[Int] {
        Some(self.cmp(other))
    }
}

impl Ord for BadOrd {
    pub pure fn cmp(self, other BadOrd) Int {
        1
    }
}
"#;
    let rep = check_program(&parse(src).expect("parse broken Ord"));
    assert!(!rep.ok, "Broken `impl Ord for BadOrd` MUST fail `law_cmp_eq`");
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("law_cmp_eq")),
        "expected E0504 for `law_cmp_eq`, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn slice1_negative_broken_bounded_fails_law_bounds_and_refuses_caller() {
    let src_bad_max = r#"
pub record BadPct {
    pub v Int
    where v >= 0 && v <= 100
}

impl PartialEq for BadPct {
    pub pure fn eq(self, other BadPct) Bool { self.v == other.v }
}
impl Eq for BadPct {}
impl PartialOrd for BadPct {
    pub pure fn partial_cmp(self, other BadPct) Option[Int] { Some(self.cmp(other)) }
}
impl Ord for BadPct {
    pub pure fn cmp(self, other BadPct) Int {
        if self.v < other.v { -1 } else if self.v > other.v { 1 } else { 0 }
    }
}
impl Bounded for BadPct {
    pub pure fn min_value() BadPct { BadPct { v = 0 } }
    pub pure fn max_value() BadPct { BadPct { v = 50 } }
}

pub pure fn check_bounded[T Bounded](x T) Bool
    ensures result == true
{
    T.min_value() <= x && x <= T.max_value()
}

pub fn call_bad() Bool {
    check_bounded(BadPct { v = 75 })
}
"#;
    let rep = check_program(&parse(src_bad_max).expect("parse BadPct"));
    assert!(!rep.ok, "BadPct with max_value=50 < 100 MUST fail `law_bounds`");
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("law_bounds") && !d.counterexample.is_empty()),
        "expected E0504 with counterexample on `law_bounds`, got: {:?}",
        rep.diagnostics
    );
    assert!(
        has_code(&rep, "E0505"),
        "generic caller `check_bounded(BadPct)` MUST be refused with E0505, got: {:?}",
        rep.diagnostics
    );

    let src_unconstrained = r#"
pub record FreePct {
    pub v Int
}
impl PartialEq for FreePct {
    pub pure fn eq(self, other FreePct) Bool { self.v == other.v }
}
impl Eq for FreePct {}
impl PartialOrd for FreePct {
    pub pure fn partial_cmp(self, other FreePct) Option[Int] { Some(self.cmp(other)) }
}
impl Ord for FreePct {
    pub pure fn cmp(self, other FreePct) Int {
        if self.v < other.v { -1 } else if self.v > other.v { 1 } else { 0 }
    }
}
impl Bounded for FreePct {
    pub pure fn min_value() FreePct { FreePct { v = 0 } }
    pub pure fn max_value() FreePct { FreePct { v = 100 } }
}
"#;
    let rep2 = check_program(&parse(src_unconstrained).expect("parse FreePct"));
    assert!(!rep2.ok, "FreePct without `where` invariant MUST fail `law_bounds`");
    assert!(
        rep2.diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("law_bounds")),
        "expected E0504 for `law_bounds` on unconstrained FreePct, got: {:?}",
        rep2.diagnostics
    );
}

#[test]
fn slice1_user_defined_verify_law_trait_generic_reuse_zero_hardcoded_rust() {
    // Brand-new user-defined trait `PositiveVal` — completely unknown to Rust compiler!
    // Generic caller `safe_div[T PositiveVal]` proves non-zero division purely from `@verify.law`!
    let ok_src = r#"
import std.verify

pub trait PositiveVal {
    pure fn val(self) Int
    @verify.law pure fn law_positive(x Self) Bool
        ensures result == true
    {
        x.val() > 0
    }
}

pub record PosBox {
    pub n Int
    where n > 0
}

impl PositiveVal for PosBox {
    pub pure fn val(self) Int {
        self.n
    }
}

pub pure fn safe_div[T PositiveVal](num Int, denom T) Int
    requires num >= -1000000 && num <= 1000000
{
    num / denom.val()
}

pub fn run_ok() Int {
    safe_div(100, PosBox { n = 5 })
}
"#;
    let rep_ok = check_program(&parse(ok_src).expect("parse user-defined @verify.law positive"));
    assert!(
        rep_ok.ok,
        "User-defined `@verify.law` trait must prove `PosBox` and discharge division safety in generic `safe_div`, got: {:?}",
        rep_ok.diagnostics
    );

    // Negative control: `ZeroBox` allows n == 0, MUST fail `law_positive` AND refuse `safe_div`!
    let bad_src = r#"
import std.verify

pub trait PositiveVal {
    pure fn val(self) Int
    @verify.law pure fn law_positive(x Self) Bool
        ensures result == true
    {
        x.val() > 0
    }
}

pub record ZeroBox {
    pub n Int
    where n >= 0
}

impl PositiveVal for ZeroBox {
    pub pure fn val(self) Int {
        self.n
    }
}

pub pure fn safe_div[T PositiveVal](num Int, denom T) Int
    requires num >= -1000000 && num <= 1000000
{
    num / denom.val()
}

pub fn run_bad() Int {
    safe_div(100, ZeroBox { n = 0 })
}
"#;
    let rep_bad = check_program(&parse(bad_src).expect("parse user-defined @verify.law negative"));
    assert!(!rep_bad.ok, "ZeroBox MUST fail `PositiveVal::law_positive`");
    assert!(
        rep_bad
            .diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("law_positive")),
        "expected E0504 on `law_positive`, got: {:?}",
        rep_bad.diagnostics
    );
    assert!(
        has_code(&rep_bad, "E0505"),
        "generic `safe_div(100, ZeroBox)` MUST be refused with E0505, got: {:?}",
        rep_bad.diagnostics
    );
}

#[test]
fn slice1_negative_generic_partial_eq_has_no_reflexivity_law() {
    let src = r#"
pub pure fn bad_refl[T PartialEq](x T) Bool
    ensures result == true
{
    x.eq(x)
}
"#;
    let rep = check_program(&parse(src).expect("parse PartialEq negative"));
    assert!(
        !rep.ok,
        "`PartialEq` has no reflexivity `@verify.law` (Float NaN != NaN); `bad_refl` MUST fail closed, got ok!"
    );
}

#[test]
fn slice1_cache_invalidation_on_impl_edit_while_generic_caller_reuses_proof() {
    let src_v1 = r#"
pub record GoodId {
    pub v Int
}

impl PartialEq for GoodId {
    pub pure fn eq(self, other GoodId) Bool {
        self.v == other.v
    }
}

impl Eq for GoodId {}

pub pure fn check_refl[T Eq](x T) Bool
    ensures result == true
{
    x.eq(x)
}
"#;
    let src_v2 = r#"
pub record GoodId {
    pub v Int
}

impl PartialEq for GoodId {
    pub pure fn eq(self, other GoodId) Bool {
        false
    }
}

impl Eq for GoodId {}

pub pure fn check_refl[T Eq](x T) Bool
    ensures result == true
{
    x.eq(x)
}
"#;

    let p1 = parse(src_v1).expect("parse v1");
    let p2 = parse(src_v2).expect("parse v2");
    clear_fn_mem_cache();
    reset_fn_cache_stats();
    let mut cfg = CheckConfig::for_cli();
    cfg.retain_fn_mem_cache = true;
    let r1 = check_program_with_config(&p1, cfg.clone());
    assert!(r1.ok, "v1 must verify cleanly, got: {:?}", r1.diagnostics);

    // Edit ONLY `impl PartialEq for GoodId` -> `impl Eq for GoodId` MUST invalidate and fail
    // with `E0504`, while unaffected generic caller `check_refl[T Eq]` MUST hit per-fn cache!
    reset_fn_cache_stats();
    let r2 = check_program_with_config(&p2, cfg);
    assert!(
        !r2.ok && r2.diagnostics.iter().any(|d| d.code == "E0504" && d.message.contains("law_refl")),
        "editing `impl PartialEq for GoodId` MUST invalidate `impl Eq for GoodId` and report E0504, got: {:?}",
        r2.diagnostics
    );
    let (hits, _misses) = fn_cache_stats();
    assert!(
        hits >= 1,
        "unaffected generic caller `check_refl[T Eq]` must hit per-fn cache on impl edit (hits={})",
        hits
    );
}

#[test]
fn slice1_compositional_derive_eq_composite_records_and_enums() {
    let src = r#"
import std.ffi

@ffi.repr(UInt8)
@derive(Eq)
pub enum ExprTag {
    Sort = 0
    BVar = 1
    FVar = 2
    App = 3
}

@derive(Eq)
pub enum PlainTag {
    One
    Two
    Three
}

@ffi.repr(UInt8)
pub enum CustomEqTag {
    C0 = 0
    C1 = 1
    C2 = 2
}

impl PartialEq for CustomEqTag {
    pub pure fn eq(self, other CustomEqTag) Bool {
        let a = match self { CustomEqTag.C0 => 0 CustomEqTag.C1 => 0 CustomEqTag.C2 => 1 }
        let b = match other { CustomEqTag.C0 => 0 CustomEqTag.C1 => 0 CustomEqTag.C2 => 1 }
        a == b
    }
}
impl Eq for CustomEqTag {}

@derive(Eq)
pub record TagPair {
    pub a ExprTag
    pub b PlainTag
}

@derive(Eq)
pub record OuterComposite {
    pub pair TagPair
    pub custom CustomEqTag
}

pub pure fn check_refl[T Eq](x T) Bool
    ensures result == true
{
    x.eq(x)
}

pub pure fn check_sym[T Eq](x T, y T) Bool
    ensures result == true
{
    x.eq(y) == y.eq(x)
}

pub fn exercise() Bool {
    let p = TagPair { a = ExprTag.App, b = PlainTag.Two }
    let o = OuterComposite { pair = p, custom = CustomEqTag.C0 }
    check_refl(p) && check_sym(p, TagPair { a = ExprTag.Sort, b = PlainTag.One }) && check_refl(o)
}
"#;
    let mut prog = parse(src).expect("parse compositional derive(Eq)");
    taut_syntax::expand_program(&mut prog).expect("expand @derive(Eq)");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "Composite @derive(Eq) records with @derive(Eq) enum & nested record fields must verify cleanly, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn slice1_compositional_negative_broken_field_invalidates_wrapper_transitively() {
    let src = r#"
pub record BadField {
    pub v Int
}

impl PartialEq for BadField {
    pub pure fn eq(self, other BadField) Bool {
        false
    }
}

impl Eq for BadField {}

@derive(Eq)
pub record Wrapper {
    pub f BadField
}

@derive(Eq)
pub record OuterWrapper {
    pub w Wrapper
}

pub pure fn check_refl[T Eq](x T) Bool
    ensures result == true
{
    x.eq(x)
}

pub fn call_bad_outer() Bool {
    check_refl(OuterWrapper { w = Wrapper { f = BadField { v = 1 } } })
}
"#;
    let mut prog = parse(src).expect("parse broken field wrapper");
    taut_syntax::expand_program(&mut prog).expect("expand @derive(Eq)");
    let rep = check_program(&prog);
    assert!(!rep.ok, "Broken field `BadField` MUST fail and invalidate Wrapper & OuterWrapper");
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("BadField")),
        "expected E0504 on BadField, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("Wrapper") && d.message.contains("BadField")),
        "expected compositional E0504 invalidating Wrapper via BadField, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("OuterWrapper") && d.message.contains("Wrapper")),
        "expected transitive compositional E0504 invalidating OuterWrapper via Wrapper, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E0505" && d.message.contains("OuterWrapper")),
        "generic caller `check_refl(OuterWrapper)` MUST be refused with E0505, got: {:?}",
        rep.diagnostics
    );

    // Negative control 2: Valid `GoodField` but broken `BadWrapper` negating field equality.
    let src_bad_wrapper = r#"
@derive(Eq)
pub enum GoodTag {
    A
    B
}

pub record BadWrapper {
    pub tag GoodTag
}

impl PartialEq for BadWrapper {
    pub pure fn eq(self, other BadWrapper) Bool {
        !self.tag.eq(other.tag)
    }
}

impl Eq for BadWrapper {}
"#;
    let mut prog2 = parse(src_bad_wrapper).expect("parse BadWrapper");
    taut_syntax::expand_program(&mut prog2).expect("expand @derive(Eq)");
    let rep2 = check_program(&prog2);
    assert!(
        !rep2.ok && rep2.diagnostics.iter().any(|d| d.code == "E0504" && d.message.contains("BadWrapper")),
        "BadWrapper negating GoodTag.eq MUST fail law_refl with E0504, got: {:?}",
        rep2.diagnostics
    );
}

#[test]
fn slice1_sealed_verify_law_forbids_impl_override_and_dyn_soundness() {
    // Negative 1: concrete impl overriding `@verify.law` with `{ true }` to bypass failing body
    // MUST fail closed with `E0504` (sealed override) AND invalidate certificate (`E0505` on caller).
    let override_bad = r#"
import std.verify
pub trait Beacon {
    pure fn signal(self) Int
    @verify.law pure fn lit(a Self) Bool ensures result == true { a.signal() >= 7 }
}
pub record Lamp { pub watt Int }
impl Beacon for Lamp {
    pub pure fn signal(self) Int { 0 }
    pub pure fn lit(a Lamp) Bool ensures result == true { true }
}
pub pure fn observer[T Beacon](b T) Bool ensures result == true { b.signal() >= 7 }
pub fn main() { discard print(observer(Lamp { watt = 0 })) }
"#;
    let rep1 = check_program(&parse(override_bad).expect("parse override_bad"));
    assert!(!rep1.ok, "overriding `@verify.law` MUST fail closed");
    assert!(
        rep1.diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("cannot override sealed `@verify.law`")),
        "expected E0504 sealed-law override diagnostic, got: {:?}",
        rep1.diagnostics
    );
    assert!(
        rep1.diagnostics
            .iter()
            .any(|d| d.code == "E0504" && d.message.contains("`@verify.law` `lit` failed")),
        "canonical trait law body must still be verified and fail with E0504, got: {:?}",
        rep1.diagnostics
    );
    assert!(
        has_code(&rep1, "E0505"),
        "generic caller using overridden-law impl MUST be refused with E0505, got: {:?}",
        rep1.diagnostics
    );

    // Negative 2: even when canonical law body holds, overriding `@verify.law` is STILL forbidden.
    let override_even_valid = r#"
import std.verify
pub trait Beacon {
    pure fn signal(self) Int
    @verify.law pure fn lit(a Self) Bool ensures result == true { a.signal() >= 7 }
}
pub record BrightLamp { pub watt Int }
impl Beacon for BrightLamp {
    pub pure fn signal(self) Int { 9 }
    pub pure fn lit(a BrightLamp) Bool ensures result == true { true }
}
pub pure fn observer[T Beacon](b T) Bool ensures result == true { b.signal() >= 7 }
pub fn main() { discard print(observer(BrightLamp { watt = 9 })) }
"#;
    let rep2 = check_program(&parse(override_even_valid).expect("parse override_even_valid"));
    assert!(
        !rep2.ok
            && rep2
                .diagnostics
                .iter()
                .any(|d| d.code == "E0504" && d.message.contains("cannot override sealed `@verify.law`"))
            && has_code(&rep2, "E0505"),
        "overriding `@verify.law` must fail E0504 and invalidate certificate E0505 even if signal>=7, got: {:?}",
        rep2.diagnostics
    );

    // Positive: `dyn Beacon` soundly assumes unary `@verify.law` when impl passes.
    let dyn_ok = r#"
import std.verify
pub trait Beacon {
    pure fn signal(self) Int
    @verify.law pure fn lit(a Self) Bool ensures result == true { a.signal() >= 7 }
}
pub record Lamp { pub watt Int }
impl Beacon for Lamp {
    pub pure fn signal(self) Int { 9 }
}
pub pure fn observer(b dyn Beacon) Bool ensures result == true { b.signal() >= 7 }
pub fn main() { discard print(observer(Lamp { watt = 9 })) }
"#;
    let rep_dyn_ok = check_program(&parse(dyn_ok).expect("parse dyn_ok"));
    assert!(
        rep_dyn_ok.ok,
        "`dyn Beacon` with verified impl must pass, got: {:?}",
        rep_dyn_ok.diagnostics
    );

    // Negative: `dyn Beacon` coercion (call arg, return, let) refuses failed `@verify.law` impl (`E0505`).
    let dyn_bad = r#"
import std.verify
pub trait Beacon {
    pure fn signal(self) Int
    @verify.law pure fn lit(a Self) Bool ensures result == true { a.signal() >= 7 }
}
pub record BadLamp { pub watt Int }
impl Beacon for BadLamp {
    pub pure fn signal(self) Int { 0 }
}
pub pure fn observer(b dyn Beacon) Bool ensures result == true { b.signal() >= 7 }
pub fn make_dyn() dyn Beacon { BadLamp { watt = 9 } }
pub fn main() { discard print(observer(BadLamp { watt = 9 })) }
"#;
    let rep_dyn_bad = check_program(&parse(dyn_bad).expect("parse dyn_bad"));
    assert!(!rep_dyn_bad.ok, "bad `dyn Beacon` impl MUST fail");
    assert!(
        has_code(&rep_dyn_bad, "E0504"),
        "expected E0504 on failed law, got: {:?}",
        rep_dyn_bad.diagnostics
    );
    let e0505_count = rep_dyn_bad
        .diagnostics
        .iter()
        .filter(|d| d.code == "E0505")
        .count();
    assert!(
        e0505_count >= 2,
        "expected E0505 at BOTH return coercion and call-arg coercion to `dyn Beacon`, got: {:?}",
        rep_dyn_bad.diagnostics
    );
}
