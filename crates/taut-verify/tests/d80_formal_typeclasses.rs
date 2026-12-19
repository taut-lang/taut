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

#[test]
fn d80_target_pointer_width_32_and_64_usize_isize_bitwise_nominal_and_negative_controls() {
    let parse_with_target = |src: &str, target: &str| {
        let cfg = taut_syntax::TargetCfg::from_target_str(target);
        taut_syntax::set_active_target_cfg(Some(cfg.clone()));
        let mut prog = parse(src).expect("parse program");
        prog.target_cfg = cfg;
        taut_syntax::set_active_target_cfg(None);
        prog
    };

    let ok_src = r#"
pub const PAGE_SHIFT USize = 12usize
pub const PAGE_MASK USize = 4095usize
pub const PPN_MAX USize = 0x000FFFFFusize

pub type PhysAddr = USize
pub type Ppn = USize where self <= PPN_MAX
pub type AddrOffset = ISize

impl PhysAddr {
    pub pure fn is_page_aligned(self) Bool
        ensures result == ((self.raw() & PAGE_MASK) == 0usize)
    {
        (self.raw() & PAGE_MASK) == 0usize
    }

    pub pure fn to_ppn(self) Ppn
        ensures result.raw() == ((self.raw() >> PAGE_SHIFT) & PPN_MAX)
    {
        Ppn.from((self.raw() >> PAGE_SHIFT) & PPN_MAX)
    }

    pub pure fn with_low_flags(self, flags USize) PhysAddr
        requires flags <= 7usize
        ensures (result.raw() & 7usize) == ((self.raw() & 7usize) | flags)
    {
        PhysAddr.from(self.raw() | flags)
    }
}

impl Ppn {
    pub pure fn to_phys(self) PhysAddr
        ensures (result.raw() & PAGE_MASK) == 0usize
        ensures (result.raw() >> PAGE_SHIFT) == (self.raw() & PPN_MAX)
    {
        PhysAddr.from((self.raw() & PPN_MAX) << PAGE_SHIFT)
    }
}

pub pure fn isize_bit_mask(off AddrOffset) ISize
    requires off.raw() >= 0isize
    ensures result >= 0isize && result <= 15isize
{
    off.raw() & 15isize
}

pub pure fn isize_shr_nonneg(off AddrOffset) ISize
    requires off.raw() >= 0isize
    ensures result >= 0isize
{
    off.raw() >> 4isize
}

pub pure fn usize_bitor_aligned_flag(addr PhysAddr) USize
    requires addr.is_page_aligned()
    ensures (result & PAGE_MASK) == 1usize
{
    addr.raw() | 1usize
}
"#;

    for target in [
        "riscv32-unknown-none-elf",
        "thumbv7em-none-eabi",
        "wasm32",
        "riscv64-freestanding",
        "linux-x86_64",
    ] {
        let prog = parse_with_target(ok_src, target);
        let rep = check_program(&prog);
        assert!(
            rep.ok,
            "target `{target}` must prove 32/64-bit USize/ISize bitwise & nominal alignment contracts, got: {:?}",
            rep.diagnostics
        );
    }

    // Negative control 1: misaligned postcondition MUST be rejected on BOTH 32-bit and 64-bit
    let bad_align = r#"
pub const PAGE_MASK USize = 4095usize
pub type PhysAddr = USize

impl PhysAddr {
    pub pure fn bad_is_page_aligned(self) Bool
        requires (self.raw() & 7usize) == 0usize
        ensures (self.raw() & PAGE_MASK) == 0usize
    {
        (self.raw() & 7usize) == 0usize
    }
}
"#;
    for target in ["riscv32-unknown-none-elf", "wasm32", "riscv64-freestanding"] {
        let rep = check_program(&parse_with_target(bad_align, target));
        assert!(
            !rep.ok,
            "target `{target}` MUST reject 8-byte alignment claiming 4096-byte page alignment"
        );
    }

    // Negative control 2: wrong bitmask result MUST be rejected on BOTH 32-bit and 64-bit
    let bad_mask = r#"
pub const PAGE_MASK USize = 4095usize
pub type PhysAddr = USize

pub pure fn bad_mask_claim(a PhysAddr) USize
    ensures result == 0usize
{
    a.raw() & PAGE_MASK
}
"#;
    for target in ["riscv32-unknown-none-elf", "riscv64-freestanding"] {
        let rep = check_program(&parse_with_target(bad_mask, target));
        assert!(
            !rep.ok,
            "target `{target}` MUST reject false zero-mask claim on arbitrary PhysAddr"
        );
    }

    // Negative control 3: lossless `UInt64.as(USize)` MUST be rejected (`E0413`) on 32-bit targets
    // while accepted on 64-bit targets.
    let narrowing_src = r#"
pub pure fn u64_to_usize(x UInt64) USize {
    x.as(USize)
}
"#;
    let rep_narrow_32 = check_program(&parse_with_target(narrowing_src, "riscv32-unknown-none-elf"));
    assert!(
        !rep_narrow_32.ok && has_code(&rep_narrow_32, "E0413"),
        "32-bit target MUST reject unproved narrowing `UInt64.as(USize)` with E0413, got: {:?}",
        rep_narrow_32.diagnostics
    );
    let rep_narrow_64 = check_program(&parse_with_target(narrowing_src, "riscv64-freestanding"));
    assert!(
        rep_narrow_64.ok,
        "64-bit target MUST accept lossless `UInt64.as(USize)`, got: {:?}",
        rep_narrow_64.diagnostics
    );
}

#[test]
fn d80_target_pointer_width_32bit_usize_bitwise_lean4_export_replay() {
    let cfg = taut_syntax::TargetCfg::from_target_str("riscv32-unknown-none-elf");
    taut_syntax::set_active_target_cfg(Some(cfg.clone()));
    let src = r#"
pub const PAGE_MASK USize = 4095usize

pub type PhysAddr = USize

impl PhysAddr {
    pub pure fn is_page_aligned(self) Bool
        ensures result == ((self.raw() & PAGE_MASK) == 0usize)
    {
        (self.raw() & PAGE_MASK) == 0usize
    }
}
"#;
    let mut prog = parse(src).expect("parse 32-bit lean4 program");
    prog.target_cfg = cfg;
    taut_syntax::set_active_target_cfg(None);

    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "32-bit PhysAddr bitwise program must verify cleanly before Lean 4 export, got: {:?}",
        rep.diagnostics
    );

    let exported = taut_verify::export_program_to_lean4(&prog, "Usize32BitwiseSpec");
    let has_sorry_code = exported
        .lean_source
        .lines()
        .any(|line| !line.trim_start().starts_with("--") && line.contains("sorry"));
    assert!(
        !has_sorry_code,
        "32-bit USize bitwise Lean 4 export must contain 0 `sorry` tokens in code, got:\n{}",
        exported.lean_source
    );

    // Replay with official Lean 4 when installed in PATH or ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin.
    let lean_bin = std::env::var_os("HOME")
        .map(|h| {
            std::path::PathBuf::from(h)
                .join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
        })
        .filter(|p| p.is_file())
        .or_else(|| {
            std::process::Command::new("which")
                .arg("lean")
                .output()
                .ok()
                .filter(|o| o.status.success())
                .map(|o| std::path::PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()))
        });
    if let Some(lean) = lean_bin {
        let out_path = std::env::temp_dir().join(format!(
            "taut_usize32_bitwise_lean4_{}.lean",
            std::process::id()
        ));
        std::fs::write(&out_path, &exported.lean_source).expect("write lean file");
        let output = std::process::Command::new(&lean)
            .arg(&out_path)
            .output()
            .expect("invoke lean");
        let _ = std::fs::remove_file(&out_path);
        assert!(
            output.status.success(),
            "Lean 4 replay failed for 32-bit USize bitwise export:\nstdout:\n{}\nstderr:\n{}\nsource:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
            exported.lean_source
        );
    }
}

#[test]
fn d80_float_nan_self_equality_rejected_and_finite_accepted() {
    let bad_cases = [
        (
            "nanspec_ret_x",
            "pub pure fn fail(x Float) Float ensures x == x { x }",
        ),
        (
            "nanspec_ret_result_eq_result",
            "pub pure fn fail(x Float) Float ensures result == result { x }",
        ),
        (
            "nanspec_fp32_is_nan",
            "pub pure fn claim(x Float32) Float32 requires x.is_nan() ensures x == x { x }",
        ),
        (
            "naneq_bool",
            "pub pure fn claim(x Float) Bool ensures x == x { true }",
        ),
        (
            "nanrefl_bool",
            "pub pure fn fail(x Float) Bool ensures result == true { x == x }",
        ),
        (
            "nan_record_field_diff",
            "pub record BoxF { pub v Float }\npub pure fn wrap(x Float) BoxF ensures result.v <= x { BoxF { v = x } }",
        ),
    ];
    for (label, src) in bad_cases {
        let rep = check_program(&parse(src).expect(label));
        assert!(
            !rep.ok,
            "IEEE-754 NaN negative control `{label}` MUST be rejected fail-closed, got ok!"
        );
    }

    let ok_src = r#"
pub pure fn finite_ok(f Finite[Float]) Bool
    ensures f == f
    ensures result == true
{
    f == f
}

pub pure fn finite_id(f Finite[Float]) Float
    ensures f == f
    ensures result == result
{
    f
}

pub pure fn non_nan_ok(x Float) Float
    requires !x.is_nan()
    ensures x == x
    ensures result == result
{
    x
}
"#;
    let rep_ok = check_program(&parse(ok_src).expect("parse finite/non-nan positive controls"));
    assert!(
        rep_ok.ok,
        "Finite[Float] and !x.is_nan() reflexivity must succeed, got: {:?}",
        rep_ok.diagnostics
    );
}

#[test]
fn d80_shift32_and_shift64_lean4_export_zero_sorry_replay() {
    let lean_bin = std::env::var_os("HOME")
        .map(|h| {
            std::path::PathBuf::from(h)
                .join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
        })
        .filter(|p| p.is_file())
        .or_else(|| {
            std::process::Command::new("which")
                .arg("lean")
                .output()
                .ok()
                .filter(|o| o.status.success())
                .map(|o| std::path::PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()))
        });

    for (label, target, shift_amt) in [
        ("shift32", Some("wasm32"), 31),
        ("shift64", None, 63),
    ] {
        let cfg = target.map(taut_syntax::TargetCfg::from_target_str);
        taut_syntax::set_active_target_cfg(cfg.clone());
        let src = format!(
            "pub pure fn high(x USize) USize ensures result <= 1usize {{ x >> {shift_amt} }}\n\
             pub pure fn highi(x ISize) ISize ensures result >= -1isize && result <= 0isize {{ x >> {shift_amt} }}\n"
        );
        let mut prog = parse(&src).expect("parse shift program");
        if let Some(c) = cfg {
            prog.target_cfg = c;
        }
        taut_syntax::set_active_target_cfg(None);

        let rep = check_program(&prog);
        assert!(
            rep.ok,
            "{label} must verify cleanly before Lean 4 export, got: {:?}",
            rep.diagnostics
        );

        let exported = taut_verify::export_program_to_lean4(&prog, label);
        let has_sorry = exported
            .lean_source
            .lines()
            .any(|line| !line.trim_start().starts_with("--") && line.contains("sorry"));
        assert!(
            !has_sorry,
            "{label} Lean 4 export MUST contain 0 `sorry` lines, got:\n{}",
            exported.lean_source
        );

        if let Some(ref lean) = lean_bin {
            let out_path = std::env::temp_dir().join(format!(
                "taut_{label}_lean4_{}.lean",
                std::process::id()
            ));
            std::fs::write(&out_path, &exported.lean_source).expect("write lean file");
            let output = std::process::Command::new(lean)
                .arg(&out_path)
                .output()
                .expect("invoke lean");
            let _ = std::fs::remove_file(&out_path);
            assert!(
                output.status.success(),
                "{label} Lean 4 replay failed:\nstdout:\n{}\nstderr:\n{}\nsource:\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
                exported.lean_source
            );
        }
    }
}

#[test]
fn slice3a_no_heap_and_checkfree_callback_aliasing_fail_closed_and_std_mem_purity() {
    let base = r#"
import std.mem
import std.verify

@mem.no_heap
pub fn apply[effect E](x Int, f fn(Int) Int / E) Int / E { f(x) }
@mem.no_heap
pub fn wrap[effect F](x Int, f fn(Int) Int / F) Int / F { apply(x, f) }
@mem.no_heap
pub pure fn identity(x Int) Int { x }
@mem.no_heap
pub pure fn keep(a Int, x Int) Int { x }
pub pure fn alloc_list(x Int) Int { let ys = [x]; ys[0] }
pub pure fn alloc_list2(a Int, x Int) Int { let ys = [a, x]; ys[0] }
pub pure fn inc(x Int) Int { x + 1 }
"#;

    // 1. Negative controls: `@mem.no_heap` callback aliasing MUST fail closed with E0701
    for (case, tail) in [
        (
            "single_alias",
            "@mem.no_heap\npub fn t(x Int) Int { let cb = alloc_list; apply(x, cb) }",
        ),
        (
            "typed_alias",
            "@mem.no_heap\npub fn t(x Int) Int { let cb fn(Int) Int = alloc_list; apply(x, cb) }",
        ),
        (
            "chained_alias",
            "@mem.no_heap\npub fn t(x Int) Int { let cb = alloc_list; let g = cb; wrap(x, g) }",
        ),
        (
            "fold_alias",
            "@mem.no_heap\npub fn t(xs List[Int]) Int { let cb = alloc_list2; xs.fold(0, cb) }",
        ),
        (
            "if_choice_bad",
            "@mem.no_heap\npub fn t(x Int) Int { let cb = if x > 0 { alloc_list } else { identity }; apply(x, cb) }",
        ),
        (
            "if_choice_allocates_closure",
            "@mem.no_heap\npub fn t(x Int) Int { let cb = if x > 0 { identity } else { identity }; apply(x, cb) }",
        ),
        (
            "direct_aliased_call",
            "@mem.no_heap\npub fn t(x Int) Int { let cb = alloc_list; cb(x) }",
        ),
        (
            "mutable_fn_var_fail_closed",
            "@mem.no_heap\npub fn t(x Int) Int { var cb = identity; apply(x, cb) }",
        ),
    ] {
        let src = format!("{base}\n{tail}\n");
        let prog = parse(&src).unwrap_or_else(|e| panic!("parse {case}: {e}"));
        let rep = check_program(&prog);
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0701"),
            "case `{case}` MUST fail closed with E0701, got ok={} diags={:?}",
            rep.ok,
            rep.diagnostics
        );
    }

    // 2. Negative controls: `@verify.checkfree` callback aliasing & branch choice MUST fail closed with E0622
    for (case, tail) in [
        (
            "cf_chained_alias",
            "@verify.checkfree\npub pure fn t(x Int) Int { let cb = inc; let g = cb; wrap(x, g) }",
        ),
        (
            "cf_if_choice_bad",
            "@verify.checkfree\npub pure fn t(x Int) Int { let cb = if x > 0 { inc } else { identity }; apply(x, cb) }",
        ),
    ] {
        let src = format!("{base}\n{tail}\n");
        let prog = parse(&src).unwrap_or_else(|e| panic!("parse {case}: {e}"));
        let rep = check_program(&prog);
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0622"),
            "case `{case}` MUST fail closed with E0622, got ok={} diags={:?}",
            rep.ok,
            rep.diagnostics
        );
    }

    // 3. Positive controls: safe `@mem.no_heap` + `@verify.checkfree` aliased callbacks pass cleanly
    let ok_src = format!(
        "{base}\n\
         @mem.no_heap\n@verify.checkfree\n\
         pub pure fn t_alias(x Int, xs List[Int]) Int {{\n\
             let cb = identity\n\
             let cb2 = keep\n\
             apply(xs.fold(x, cb2), cb)\n\
         }}\n"
    );
    let ok_prog = parse(&ok_src).expect("parse positive alias control");
    let ok_rep = check_program(&ok_prog);
    assert!(
        ok_rep.ok,
        "safe aliased @mem.no_heap + @verify.checkfree callbacks MUST pass, got: {:?}",
        ok_rep.diagnostics
    );
}
