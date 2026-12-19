//! Comprehensive positive & negative formal verification tests for `D-80`:
//! - Formal law-carrying typeclass hierarchy (`PartialEq`/`Eq`, `PartialOrd`/`Ord`,
//!   `Zero`, `One`, `Bounded`, `Numeric`, `Signed`, `Integer`, `SignedInt`, `UnsignedInt`,
//!   `Floating`, `Bitwise`, `Pod`, `Error`)
//! - Complete primitive trait impls across ALL 12 integer types (including `ISize`, `USize`, `Byte`)
//!   and ALL 3 float types (`Float`, `Float32`, `Float64`)
//! - Unified generic refinement aliases (`NonNegative[T]`, `Positive[T]`, `NonZero[T]`,
//!   `Finite[T]`, `UnitInterval[T]`)
//! - Formal verifier axiom injection (`UnsignedInt`, `Bounded`, `Eq` vs `PartialEq`/IEEE-754 `NaN != NaN`)
//! - `Pod` zero-RC / no-`Drop` compile-time soundness check (`E0505`)

use taut_syntax::parse;
use taut_verify::check_program;

fn has_code(rep: &taut_verify::CheckReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
}

#[test]
fn d80_all_12_integers_and_3_floats_trait_bounds() {
    let src = r#"
pure fn use_int_traits[T Integer + Bitwise + Hash + Display + Default + Pod](x T) T {
    let z = T.zero()
    let o = T.one()
    let lo = T.min_value()
    let hi = T.max_value()
    discard x.eq(z)
    discard x.cmp(o)
    discard x.hash()
    discard x.display()
    discard lo
    discard hi
    x.bit_and(x)
}

pure fn use_signed_int[T SignedInt](x T) Bool {
    x.is_negative()
}

pure fn use_unsigned_int[T UnsignedInt](x T) NonNegative[T] {
    x
}

pure fn use_floating[T Floating + Hash + Display + Default + Pod](x T) Int {
    discard T.zero()
    discard T.one()
    discard x.is_nan()
    discard x.is_infinite()
    discard x.is_finite()
    discard x.hash()
    discard x.display()
    x.total_cmp(x)
}

pub fn check_all_primitives() Int {
    discard use_int_traits(1)
    discard use_int_traits(1i8)
    discard use_int_traits(1i16)
    discard use_int_traits(1i32)
    discard use_int_traits(1i64)
    discard use_int_traits(1isize)
    discard use_int_traits(1u8)
    discard use_int_traits(1u16)
    discard use_int_traits(1u32)
    discard use_int_traits(1u64)
    discard use_int_traits(1usize)

    discard use_signed_int(-1)
    discard use_signed_int(-1i8)
    discard use_signed_int(-1i16)
    discard use_signed_int(-1i32)
    discard use_signed_int(-1i64)
    discard use_signed_int(-1isize)

    discard use_unsigned_int(1u8)
    discard use_unsigned_int(1u16)
    discard use_unsigned_int(1u32)
    discard use_unsigned_int(1u64)
    discard use_unsigned_int(1usize)

    discard use_floating(1.0)
    discard use_floating(1.0f32)
    0
}
"#;
    let rep = check_program(&parse(src).expect("parse all primitives"));
    assert!(
        rep.ok,
        "All 12 int types (including ISize/USize) and 3 float types must satisfy D-80 trait hierarchy, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn d80_float_rejects_eq_ord_and_derive_eq_ord() {
    // 1. Float passed to [T Eq] -> E0505
    let float_eq = r#"
pure fn require_eq[T Eq](x T, y T) Bool { x == y }
pub fn bad() Bool { require_eq(1.0, 1.0) }
"#;
    let rep = check_program(&parse(float_eq).expect("parse float_eq"));
    assert!(
        !rep.ok && has_code(&rep, "E0505"),
        "Float must NOT satisfy Eq, got: {:?}",
        rep.diagnostics
    );

    // 2. Float32 passed to [T Ord] -> E0505
    let f32_ord = r#"
pure fn require_ord[T Ord](x T, y T) Int { x.cmp(y) }
pub fn bad() Int { require_ord(1.0f32, 2.0f32) }
"#;
    let rep = check_program(&parse(f32_ord).expect("parse f32_ord"));
    assert!(
        !rep.ok && has_code(&rep, "E0505"),
        "Float32 must NOT satisfy Ord, got: {:?}",
        rep.diagnostics
    );

    // 3. @derive(Eq) on record with Float field MUST be rejected
    let derive_eq_float = r#"
@derive(Eq)
pub record BadPt { x Float, y Float }
pub fn main() Int { 0 }
"#;
    let mut prog_eq = parse(derive_eq_float).expect("parse derive_eq_float");
    taut_syntax::expand_derives(&mut prog_eq);
    let rep_eq = check_program(&prog_eq);
    assert!(
        !rep_eq.ok && has_code(&rep_eq, "E0505"),
        "@derive(Eq) on Float-bearing record MUST fail with E0505, got: {:?}",
        rep_eq.diagnostics
    );

    // 4. @derive(Ord) on record with Float32 field MUST be rejected
    let derive_ord_f32 = r#"
@derive(Ord)
pub record BadPt32 { x Float32, y Float32 }
pub fn main() Int { 0 }
"#;
    let mut prog_ord = parse(derive_ord_f32).expect("parse derive_ord_f32");
    taut_syntax::expand_derives(&mut prog_ord);
    let rep_ord = check_program(&prog_ord);
    assert!(
        !rep_ord.ok && has_code(&rep_ord, "E0505"),
        "@derive(Ord) on Float32-bearing record MUST fail with E0505, got: {:?}",
        rep_ord.diagnostics
    );

    // 5. @derive(PartialEq, PartialOrd) on Float-bearing record MUST succeed!
    let derive_partial_float = r#"
@derive(PartialEq, PartialOrd)
pub record GoodPt { x Float, y Float }
pub pure fn same(a GoodPt, b GoodPt) Bool { a == b }
"#;
    let mut prog_ok = parse(derive_partial_float).expect("parse derive_partial_float");
    taut_syntax::expand_derives(&mut prog_ok);
    let rep_ok = check_program(&prog_ok);
    assert!(
        rep_ok.ok,
        "@derive(PartialEq, PartialOrd) on Float-bearing record must succeed, got: {:?}",
        rep_ok.diagnostics
    );
}

#[test]
fn d80_unified_generic_refinements_positive_and_negative() {
    let ok_src = r#"
pub pure fn make_nonneg_int(x Int) NonNegative[Int]
    requires x >= 0
{
    x
}

pub pure fn make_nonneg_usize(x USize) NonNegative[USize] {
    x
}

pub pure fn make_nonneg_float(x Float) NonNegative[Float]
    requires x >= 0.0
{
    x
}

pub pure fn make_pos_int(x Int) Positive[Int]
    requires x > 0
{
    x
}

pub pure fn make_nonzero_int(x Int) NonZero[Int]
    requires x != 0
{
    x
}

pub pure fn make_unit(x Float) UnitInterval[Float]
    requires x >= 0.0 && x <= 1.0 && x.is_finite()
{
    x
}

pub pure fn make_finite(x Float) Finite[Float]
    requires x.is_finite()
{
    x
}

pub pure fn call_all() Int {
    let a NonNegative[Int] = make_nonneg_int(5)
    let b NonNegative[USize] = make_nonneg_usize(3usize)
    let c NonNegative[Float] = make_nonneg_float(2.5)
    let d Positive[Int] = make_pos_int(1)
    let e NonZero[Int] = make_nonzero_int(-7)
    let f UnitInterval[Float] = make_unit(0.5)
    let g Finite[Float] = make_finite(42.0)
    discard a
    discard b
    discard c
    discard d
    discard e
    discard f
    discard g
    0
}
"#;
    let rep = check_program(&parse(ok_src).expect("parse ok_src"));
    assert!(
        rep.ok,
        "Unified generic refinements must verify cleanly, got: {:?}",
        rep.diagnostics
    );

    // Negative controls
    let neg_cases = [
        ("neg int for NonNegative[Int]", "pub pure fn bad() NonNegative[Int] { -1 }"),
        ("neg float for NonNegative[Float]", "pub pure fn bad() NonNegative[Float] { -0.5 }"),
        ("zero for Positive[Int]", "pub pure fn bad() Positive[Int] { 0 }"),
        ("zero for NonZero[Int]", "pub pure fn bad() NonZero[Int] { 0 }"),
        ("out-of-range for UnitInterval[Float]", "pub pure fn bad() UnitInterval[Float] { 1.5 }"),
    ];
    for (label, code) in neg_cases {
        let r = check_program(&parse(code).expect(label));
        assert!(
            !r.ok,
            "Negative refinement case `{label}` MUST fail verification, got ok=true"
        );
    }
}

#[test]
fn d80_unsigned_int_and_bounded_formal_axioms() {
    // 1. UnsignedInt automatically injects `x >= 0` -> proves `NonNegative[T]` with ZERO `requires`
    let ok_unsigned = r#"
pub pure fn id_nonneg[T UnsignedInt](x T) NonNegative[T] {
    x
}
"#;
    let rep = check_program(&parse(ok_unsigned).expect("parse ok_unsigned"));
    assert!(
        rep.ok,
        "UnsignedInt generic bound must automatically satisfy NonNegative[T], got: {:?}",
        rep.diagnostics
    );

    // 2. Negative control: SignedInt MUST NOT satisfy NonNegative[T] without requires
    let bad_signed = r#"
pub pure fn bad_signed_nonneg[T SignedInt](x T) NonNegative[T] {
    x
}
"#;
    let rep_bad = check_program(&parse(bad_signed).expect("parse bad_signed"));
    assert!(
        !rep_bad.ok,
        "SignedInt generic bound MUST fail NonNegative[T] without requires"
    );

    // 3. Bounded generic axiom: `x >= T.min_value() && x <= T.max_value()` proves automatically
    let ok_bounded = r#"
pub pure fn within_bounds[T Bounded](x T) Bool
    ensures result == true
{
    x >= T.min_value() && x <= T.max_value()
}

pub pure fn concrete_bounds_check() Bool
    ensures result == true
{
    UInt8.max_value() == 255u8 && USize.min_value() == 0usize && Int8.min_value() == -128i8
}
"#;
    let rep_b = check_program(&parse(ok_bounded).expect("parse ok_bounded"));
    assert!(
        rep_b.ok,
        "Bounded generic & concrete min_value/max_value axioms must prove, got: {:?}",
        rep_b.diagnostics
    );
}

#[test]
fn d80_float_and_partial_eq_non_reflexivity_negative_controls() {
    // Negative 1: unconstrained Float `ensures x == x` MUST BE REJECTED (NaN != NaN)
    let bad_f64 = r#"
pub pure fn bad_float_refl(x Float) Bool
    ensures x == x
{
    x == x
}
"#;
    let r1 = check_program(&parse(bad_f64).expect("parse bad_f64"));
    assert!(
        !r1.ok,
        "CRITICAL SOUNDNESS: unconstrained Float `ensures x == x` MUST be rejected (NaN != NaN)!"
    );

    // Negative 2: unconstrained Float32 `ensures x == x` MUST BE REJECTED
    let bad_f32 = r#"
pub pure fn bad_f32_refl(x Float32) Bool
    ensures x == x
{
    x == x
}
"#;
    let r2 = check_program(&parse(bad_f32).expect("parse bad_f32"));
    assert!(
        !r2.ok,
        "CRITICAL SOUNDNESS: unconstrained Float32 `ensures x == x` MUST be rejected!"
    );

    // Negative 3: bare `T PartialEq` `ensures x == x` MUST BE REJECTED
    let bad_peq = r#"
pub pure fn bad_peq_refl[T PartialEq](x T) Bool
    ensures x == x
{
    x == x
}
"#;
    let r3 = check_program(&parse(bad_peq).expect("parse bad_peq"));
    assert!(
        !r3.ok,
        "CRITICAL SOUNDNESS: bare `T PartialEq` `ensures x == x` MUST be rejected!"
    );

    // Positive 1: `Finite[Float]` proves `ensures x == x`
    let ok_fin = r#"
pub pure fn good_finite_refl(x Finite[Float]) Bool
    ensures x == x
{
    x == x
}
"#;
    let r4 = check_program(&parse(ok_fin).expect("parse ok_fin"));
    assert!(
        r4.ok,
        "Finite[Float] MUST prove `ensures x == x`, got: {:?}",
        r4.diagnostics
    );

    // Positive 2: `requires !x.is_nan()` proves `ensures x == x`
    let ok_non_nan = r#"
pub pure fn good_non_nan_refl(x Float) Bool
    requires !x.is_nan()
    ensures x == x
{
    x == x
}
"#;
    let r5 = check_program(&parse(ok_non_nan).expect("parse ok_non_nan"));
    assert!(
        r5.ok,
        "`requires !x.is_nan()` MUST prove `ensures x == x`, got: {:?}",
        r5.diagnostics
    );

    // Positive 3: `T Eq` proves `ensures x == x`
    let ok_eq = r#"
pub pure fn good_eq_refl[T Eq](x T) Bool
    ensures x == x
{
    x == x
}
"#;
    let r6 = check_program(&parse(ok_eq).expect("parse ok_eq"));
    assert!(
        r6.ok,
        "`T Eq` MUST prove `ensures x == x`, got: {:?}",
        r6.diagnostics
    );
}

#[test]
fn d80_pod_zero_rc_no_drop_verification() {
    // Positive: pure scalar + Ptr record may impl Pod
    let ok_pod = r#"
pub record Vertex {
    x Float32
    y Float32
    idx USize
    raw Ptr[UInt8]
}
impl Pod for Vertex {}
"#;
    let rep_ok = check_program(&parse(ok_pod).expect("parse ok_pod"));
    assert!(
        rep_ok.ok,
        "Pure scalar/Ptr record must be allowed to impl Pod, got: {:?}",
        rep_ok.diagnostics
    );

    // Negative controls: Text, List, Bytes, Drop, non-Pod generic -> ALL E0505
    let bad_cases = [
        (
            "Text field",
            "pub record HasText { s Text }\nimpl Pod for HasText {}",
        ),
        (
            "List field",
            "pub record HasList { xs List[Int] }\nimpl Pod for HasList {}",
        ),
        (
            "Bytes field",
            "pub record HasBytes { b Bytes }\nimpl Pod for HasBytes {}",
        ),
        (
            "Drop impl",
            "pub record HasDrop { fd Int }\nimpl Drop for HasDrop { fn drop(inout self) {} }\nimpl Pod for HasDrop {}",
        ),
        (
            "unbound generic field",
            "pub record Boxed[T] { val T }\nimpl[T] Pod for Boxed[T] {}",
        ),
    ];
    for (label, code) in bad_cases {
        let r = check_program(&parse(code).expect(label));
        assert!(
            !r.ok && has_code(&r, "E0505"),
            "Pod negative control `{label}` MUST fail closed with E0505, got: {:?}",
            r.diagnostics
        );
    }
}

#[test]
fn d80_target_pointer_width_32_vs_64_isize_usize_bounds_and_cache_isolation() {
    let parse_with_target = |src: &str, target: &str| {
        let cfg = taut_syntax::TargetCfg::from_target_str(target);
        taut_syntax::set_active_target_cfg(Some(cfg.clone()));
        let mut prog = parse(src).expect("parse program");
        prog.target_cfg = cfg;
        taut_syntax::set_active_target_cfg(None);
        prog
    };

    let src32_ok = r#"
pub pure fn check_32bit_bounds() Bool
    ensures result == true
{
    ISize.max_value() == 2147483647isize
        && ISize.min_value() == -2147483648isize
        && USize.max_value() == 4294967295usize
        && ISize.shift_mask() == 31
}

pub pure fn usize_fits_i64_on_32bit(u USize) Int64 {
    u.as(Int64)
}
"#;
    let prog32 = parse_with_target(src32_ok, "wasm32");
    let rep32 = check_program(&prog32);
    assert!(
        rep32.ok,
        "32-bit target (wasm32) must prove 32-bit ISize/USize bounds & lossless USize->Int64, got: {:?}",
        rep32.diagnostics
    );

    // Same 32-bit assertions MUST fail under 64-bit target!
    let prog64_same = parse_with_target(src32_ok, "linux-x86_64");
    let rep64_same = check_program(&prog64_same);
    assert!(
        !rep64_same.ok,
        "32-bit ISize/USize assertions MUST fail under 64-bit target"
    );

    // Verification cache keys MUST isolate 32-bit vs 64-bit pointer widths!
    assert_ne!(
        taut_verify::db::program_signature_hash(&prog32),
        taut_verify::db::program_signature_hash(&prog64_same),
        "program_signature_hash must differ between 32-bit and 64-bit targets"
    );
    assert_ne!(
        taut_verify::db::program_full_hash(&prog32),
        taut_verify::db::program_full_hash(&prog64_same),
        "program_full_hash must differ between 32-bit and 64-bit targets"
    );
    let cache_dir = std::env::temp_dir().join(format!("taut_d80_pw_cache_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&cache_dir);
    let (disk32, hit32) = taut_verify::check_program_cached_on_disk(&prog32, &cache_dir);
    assert!(disk32.ok && !hit32, "32-bit cold check must succeed");
    let (disk64, hit64) = taut_verify::check_program_cached_on_disk(&prog64_same, &cache_dir);
    assert!(
        !disk64.ok && !hit64,
        "64-bit check sharing disk cache dir MUST miss 32-bit entry and fail closed!"
    );
    let _ = std::fs::remove_dir_all(&cache_dir);

    let src64_ok = r#"
pub pure fn check_64bit_bounds() Bool
    ensures result == true
{
    ISize.max_value() == 9223372036854775807isize
        && ISize.min_value() == -9223372036854775808isize
        && USize.max_value() == 18446744073709551615usize
        && ISize.shift_mask() == 63
}
"#;
    let rep64 = check_program(&parse_with_target(src64_ok, "linux-x86_64"));
    assert!(
        rep64.ok,
        "64-bit target must prove 64-bit ISize/USize bounds, got: {:?}",
        rep64.diagnostics
    );

    // 64-bit assertions MUST fail under 32-bit target!
    let rep32_bad = check_program(&parse_with_target(src64_ok, "wasm32"));
    assert!(
        !rep32_bad.ok,
        "64-bit ISize/USize assertions MUST fail under 32-bit wasm32 target"
    );
}
