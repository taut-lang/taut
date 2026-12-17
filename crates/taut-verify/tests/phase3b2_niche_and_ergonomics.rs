//! Phase 3B.2 Verification Tests:
//! 1. `?? return` (diverging `return [expr]` as expression): parser, formatter idempotence,
//!    return-type checks (`E0205`), L0/Z3 fallthrough narrowing, `inout self` invariant restoration
//!    on both early return & fallthrough (`E0421`), and `@linear` consumption on early return (`E0821`).
//! 2. `W0451` (`--warn-redundant-checks`) for statically proved infallible `.as?(T)`:
//!    fires on redundant nominal/alias/primitive `.as?(T)`, respects `@allow(redundant_check)` /
//!    `@allow(W0451)`, default OFF, and stays silent on genuine fallible casts & generic bodies.
//! 3. `@layout.niche(const_val)` static disjointness proofs, `LayoutEngine` / `.type.size` /
//!    `.type.align` / `.type.offset_of` determinism, nested `Option[Option[T]]` tagged fallback,
//!    `@mem.no_heap` & `@verify.checkfree` safety, and fail-closed negative controls.

use taut_syntax::fmt::format_taut_source;
use taut_syntax::{expand_program, parse};
use taut_verify::{CheckConfig, check_program, check_program_with_config};

fn parse_expanded(src: &str) -> taut_syntax::Program {
    let mut prog = parse(src).expect("parse source");
    let _ = expand_program(&mut prog);
    prog
}

#[test]
fn coalesce_return_narrowing_fmt_inout_invariant_and_linear_positive_and_negative() {
    let ok_src = r#"
import std.ffi

@ffi.repr(Int32)
pub enum Errno {
    EBADF = 9
    EINVAL = 22
}

@layout.niche(-1i32)
pub type ValidFd = Int32 where self >= 0i32

@linear pub record Lease {
    pub id Int
}

impl Lease {
    pub fn release(self) Int {
        self.id
    }
}

pub record Vault {
    pub balance Int
} where balance >= 0

impl Vault {
    pub fn credit_if_valid(inout self, raw Int32) Result[Int32, Errno] {
        let fd = raw.as?(ValidFd) ?? return Err(Errno.EBADF)
        assert fd.raw() >= 0i32
        self.balance = self.balance + 1
        Ok(fd.raw())
    }

    pub fn noop_on_none(inout self, opt Option[ValidFd]) {
        let fd = opt ?? return
        assert fd.raw() >= 0i32
        self.balance = self.balance + 1
    }
}

pub fn with_linear_cleanup(raw Int32, tok Lease) Result[Int, Errno] {
    defer {
        discard tok.release()
    }
    let fd = raw.as?(ValidFd) ?? return Err(Errno.EBADF)
    Ok(fd.raw().as(Int))
}

pub fn with_linear_consumed_in_return(raw Int32, tok Lease) Result[Int, Int] {
    let fd = raw.as?(ValidFd) ?? return Err(tok.release())
    let tid = tok.release()
    Ok(fd.raw().as(Int) + tid)
}

pub fn match_and_if_return_expr(flag Bool, opt Option[Int]) Int {
    let a = if flag { 10 } else { return -1 }
    let b = match opt {
        Some(v) => v
        None => return -2
    }
    a + b
}
"#;
    let formatted_once = format_taut_source(ok_src);
    let formatted_twice = format_taut_source(&formatted_once);
    assert_eq!(
        formatted_once, formatted_twice,
        "`taut fmt` must be strictly idempotent on `?? return` and `@layout.niche`"
    );

    let rep = check_program(&parse_expanded(&formatted_once));
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "valid `?? return` program must verify cleanly, got: {:?}",
        rep.diagnostics
    );

    // Negative 1: bare `return` (Unit) inside non-Unit returning function -> E0205
    let bad_bare_ret = r#"
pub fn bad_ret(opt Option[Int]) Int {
    let x = opt ?? return
    x
}
"#;
    let rep_bare = check_program(&parse_expanded(bad_bare_ret));
    assert!(
        !rep_bare.ok && rep_bare.diagnostics.iter().any(|d| d.code == "E0205"),
        "bare `?? return` in `Int`-returning fn must fail with E0205, got: {:?}",
        rep_bare.diagnostics
    );

    // Negative 2: unconsumed `@linear` resource leaked across `?? return` -> E0821
    let bad_lin = r#"
@linear pub record Tok {
    pub x Int
}

impl Tok {
    pub fn close(self) Int { self.x }
}

pub fn leak_on_early_return(opt Option[Int], tok Tok) Result[Int, Int] {
    let v = opt ?? return Err(-1)
    Ok(v + tok.close())
}
"#;
    let rep_lin = check_program(&parse_expanded(bad_lin));
    assert!(
        !rep_lin.ok && rep_lin.diagnostics.iter().any(|d| d.code == "E0821"),
        "leaking `@linear` value on `?? return` must fail with E0821, got: {:?}",
        rep_lin.diagnostics
    );

    // Negative 3: `inout self` invariant broken BEFORE `?? return` (not restored on early return) -> E0421
    let bad_inv_early = r#"
pub record Counter {
    pub v Int
} where v >= 0

impl Counter {
    pub fn broken_early(inout self, opt Option[Int]) Result[Int, Int] {
        self.v = -5
        let x = opt ?? return Err(-1)
        self.v = 0
        Ok(x)
    }
}
"#;
    let rep_inv_early = check_program(&parse_expanded(bad_inv_early));
    assert!(
        !rep_inv_early.ok && rep_inv_early.diagnostics.iter().any(|d| d.code == "E0421"),
        "broken `inout self` invariant on `?? return` early exit must fail with E0421, got: {:?}",
        rep_inv_early.diagnostics
    );

    // Negative 4: `inout self` invariant broken AFTER `?? return` (not restored on fallthrough!) -> E0421
    let bad_inv_fall = r#"
pub record Counter {
    pub v Int
} where v >= 0

impl Counter {
    pub fn broken_fallthrough(inout self, opt Option[Int]) {
        let x = opt ?? return
        self.v = -1
        discard x
    }
}
"#;
    let rep_inv_fall = check_program(&parse_expanded(bad_inv_fall));
    assert!(
        !rep_inv_fall.ok && rep_inv_fall.diagnostics.iter().any(|d| d.code == "E0421"),
        "broken `inout self` invariant on fallthrough after `?? return` must fail with E0421, got: {:?}",
        rep_inv_fall.diagnostics
    );
}

#[test]
fn w0451_redundant_try_cast_fires_when_infallible_and_stays_silent_otherwise() {
    let warn_src = r#"
pub type ValidFd = Int32 where self >= 0i32
pub alias NonNeg = Int where self >= 0

pub fn redundant_same_distinct(fd ValidFd) Option[ValidFd] {
    fd.as?(ValidFd)
}

pub fn redundant_l0_distinct(raw Int32) Option[ValidFd] {
    if raw >= 0i32 {
        raw.as?(ValidFd)
    } else {
        None
    }
}

pub fn redundant_l0_u8(x Int) Option[UInt8]
    requires x >= 0 && x <= 255
{
    x.as?(UInt8)
}

pub fn redundant_alias_cast(p NonNeg) Option[NonNeg] {
    p.as?(NonNeg)
}
"#;
    let prog_warn = parse_expanded(warn_src);

    // Default (warn_redundant_checks == false): 0 W0451 warnings
    let rep_def = check_program(&prog_warn);
    assert!(
        rep_def.ok && rep_def.diagnostics.is_empty(),
        "must verify cleanly: {:?}",
        rep_def.diagnostics
    );
    assert!(
        rep_def.warnings.iter().all(|w| w.code != "W0451"),
        "default mode must emit 0 W0451 warnings, got: {:?}",
        rep_def.warnings
    );

    // Opt-in (warn_redundant_checks == true): emits all 4 W0451 warnings
    let warn_cfg = CheckConfig {
        warn_redundant_checks: true,
        ..CheckConfig::default()
    };
    let rep_warn = check_program_with_config(&prog_warn, warn_cfg.clone());
    assert!(
        rep_warn.ok && rep_warn.diagnostics.is_empty(),
        "W0451 must be non-fatal: {:?}",
        rep_warn.diagnostics
    );
    let w_count = rep_warn.warnings.iter().filter(|w| w.code == "W0451").count();
    assert_eq!(
        w_count, 4,
        "expected exactly 4 W0451 warnings for redundant `.as?(T)`, got: {:?}",
        rep_warn.warnings
    );

    // Silent controls: genuine fallible casts, generic polymorphic bodies, and @allow suppressions!
    let silent_src = r#"
pub type ValidFd = Int32 where self >= 0i32

pub fn genuine_fallible_fd(raw Int32) Option[ValidFd] {
    raw.as?(ValidFd)
}

pub fn genuine_fallible_u8(x Int) Option[UInt8] {
    x.as?(UInt8)
}

pub fn generic_polymorphic_exempt[T](x Int, _tag T) Option[UInt8]
    requires x >= 0 && x <= 255
{
    x.as?(UInt8)
}

@allow(redundant_check)
pub fn allow_redundant_name(fd ValidFd) Option[ValidFd] {
    fd.as?(ValidFd)
}

@allow(W0451)
pub fn allow_w0451_code(x Int) Option[UInt8]
    requires x >= 0 && x <= 255
{
    x.as?(UInt8)
}
"#;
    let rep_silent = check_program_with_config(&parse_expanded(silent_src), warn_cfg);
    assert!(
        rep_silent.ok && rep_silent.diagnostics.is_empty(),
        "silent controls must verify cleanly: {:?}",
        rep_silent.diagnostics
    );
    assert!(
        rep_silent.warnings.iter().all(|w| w.code != "W0451"),
        "fallible casts, generics, and @allow(redundant_check|W0451) must emit 0 W0451, got: {:?}",
        rep_silent.warnings
    );
}

#[test]
fn layout_niche_positive_sizes_proofs_and_negative_controls() {
    let ok_src = r#"
import std.ffi
import std.mem
import std.verify

@layout.niche(-1i32)
pub type ValidFd = Int32 where self >= 0i32

@layout.niche(0u64)
pub type NonNullPtr = UInt64 where self != 0u64

@layout.niche(1u64)
pub type PhysPage = UInt64 where (self & 4095u64) == 0u64

@ffi.repr(UInt8)
@layout.niche(255u8)
pub enum Mode {
    Read = 0
    Write = 1
    Exec = 2
}

@ffi.repr(C)
pub record Slot {
    pub fd Option[ValidFd]
    pub flags UInt32
}

pub const SZ_OPT_FD Int = Option[ValidFd].type.size
pub const AL_OPT_FD Int = Option[ValidFd].type.align
pub const SZ_OPT_PTR Int = Option[NonNullPtr].type.size
pub const SZ_OPT_PAGE Int = Option[PhysPage].type.size
pub const SZ_OPT_MODE Int = Option[Mode].type.size
pub const SZ_NESTED_FD Int = Option[Option[ValidFd]].type.size
pub const SZ_SLOT Int = Slot.type.size
pub const OFF_SLOT_FLAGS Int = Slot.type.offset_of(flags)

@mem.no_heap
@verify.checkfree
pub pure fn check_sizes_and_no_heap(raw Int32, m UInt8) Int32 {
    assert SZ_OPT_FD == 4
    assert AL_OPT_FD == 4
    assert SZ_OPT_PTR == 8
    assert SZ_OPT_PAGE == 8
    assert SZ_OPT_MODE == 1
    assert SZ_NESTED_FD > 4
    assert SZ_SLOT == 8
    assert OFF_SLOT_FLAGS == 4
    let opt = raw.as?(ValidFd)
    let _mode_opt = Mode.from_tag(m)
    let s = Slot { fd = opt, flags = 7u32 }
    match s.fd {
        Some(f) => f.raw()
        None => -1i32
    }
}
"#;
    let prog = parse_expanded(ok_src);
    let rep = check_program(&prog);
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "valid `@layout.niche` suite must verify cleanly with @mem.no_heap + @verify.checkfree, got: {:?}",
        rep.diagnostics
    );
    assert_eq!(rep.mir.hir.niche_types.len(), 4, "all 4 niche types must be recorded in VerifiedHir");
    assert_eq!(rep.mir.hir.niche_types["ValidFd"].value_i128, -1);
    assert_eq!(rep.mir.hir.niche_types["NonNullPtr"].value_i128, 0);
    assert_eq!(rep.mir.hir.niche_types["PhysPage"].value_i128, 1);
    assert_eq!(rep.mir.hir.niche_types["Mode"].value_i128, 255);

    // Negative 1: `@layout.niche(0i32)` on `ValidFd` (`0 >= 0` is SAT!) -> E0412
    let neg_valid_fd_sat = r#"
@layout.niche(0i32)
pub type ValidFd = Int32 where self >= 0i32
"#;
    let r1 = check_program(&parse_expanded(neg_valid_fd_sat));
    assert!(
        !r1.ok && r1.diagnostics.iter().any(|d| d.code == "E0412"),
        "@layout.niche(0i32) on `self >= 0i32` must fail closed with E0412, got: {:?}",
        r1.diagnostics
    );

    // Negative 2: `@layout.niche(4096u64)` on `PhysPage` (`(4096 & 4095) == 0` is SAT!) -> E0412
    let neg_phys_sat = r#"
@layout.niche(4096u64)
pub type PhysPage = UInt64 where (self & 4095u64) == 0u64
"#;
    let r2 = check_program(&parse_expanded(neg_phys_sat));
    assert!(
        !r2.ok && r2.diagnostics.iter().any(|d| d.code == "E0412"),
        "@layout.niche(4096u64) on PhysPage must fail closed with E0412, got: {:?}",
        r2.diagnostics
    );

    // Negative 3: `@layout.niche(1u8)` colliding with enum variant `= 1` -> E0412
    let neg_enum_collide = r#"
import std.ffi

@ffi.repr(UInt8)
@layout.niche(1u8)
pub enum Mode {
    Read = 0
    Write = 1
}
"#;
    let r3 = check_program(&parse_expanded(neg_enum_collide));
    assert!(
        !r3.ok && r3.diagnostics.iter().any(|d| d.code == "E0412"),
        "@layout.niche(1u8) colliding with enum variant must fail closed with E0412, got: {:?}",
        r3.diagnostics
    );

    // Negative 4: `@layout.niche(-1)` on unrefined `pub type RawInt = Int` -> E0806
    let neg_unrefined = r#"
@layout.niche(-1)
pub type RawInt = Int
"#;
    let r4 = check_program(&parse_expanded(neg_unrefined));
    assert!(
        !r4.ok && r4.diagnostics.iter().any(|d| d.code == "E0806"),
        "@layout.niche on unrefined `type RawInt = Int` must fail closed with E0806, got: {:?}",
        r4.diagnostics
    );

    // Negative 5: out-of-range niche value (`300` on `UInt8`) -> E0806
    let neg_oor = r#"
@layout.niche(300)
pub type SmallByte = UInt8 where self < 200u8
"#;
    let r5 = check_program(&parse_expanded(neg_oor));
    assert!(
        !r5.ok && r5.diagnostics.iter().any(|d| d.code == "E0806"),
        "out-of-range @layout.niche(300) on UInt8 must fail closed with E0806, got: {:?}",
        r5.diagnostics
    );

    // Negative 6: `@layout.niche` on transparent `alias` -> E0806
    let neg_transparent = r#"
@layout.niche(-1)
pub alias NonNeg = Int where self >= 0
"#;
    let r6 = check_program(&parse_expanded(neg_transparent));
    assert!(
        !r6.ok && r6.diagnostics.iter().any(|d| d.code == "E0806"),
        "@layout.niche on transparent alias must fail closed with E0806, got: {:?}",
        r6.diagnostics
    );

    // Negative 7: `@layout.niche` on `record` -> E0806
    let neg_record = r#"
@layout.niche(0)
pub record NotValid {
    pub x Int
}
"#;
    let r7 = check_program(&parse_expanded(neg_record));
    assert!(
        !r7.ok && r7.diagnostics.iter().any(|d| d.code == "E0806"),
        "@layout.niche on record must fail closed with E0806, got: {:?}",
        r7.diagnostics
    );

    // Negative 8 (P1a): target-dependent pointer-width integers (`USize`, `ISize`, `CSize`,
    // `CLong`, `CULong`) MUST be rejected fail-closed with E0806 on both nominal types and enums.
    for (label, src) in [
        (
            "USize nominal",
            "@layout.niche(0u64)\npub type BadUSize = USize where self != 0usize\n",
        ),
        (
            "ISize nominal",
            "@layout.niche(-1)\npub type BadISize = ISize where self >= 0isize\n",
        ),
        (
            "CSize nominal",
            "import std.ffi\n@layout.niche(0u64)\npub type BadCSize = CSize where self != 0usize\n",
        ),
        (
            "CLong nominal",
            "import std.ffi\n@layout.niche(-1)\npub type BadCLong = CLong where self >= 0\n",
        ),
        (
            "CULong nominal",
            "import std.ffi\n@layout.niche(0u64)\npub type BadCULong = CULong where self != 0u64\n",
        ),
        (
            "USize @ffi.repr enum",
            "import std.ffi\n@ffi.repr(USize)\n@layout.niche(255)\npub enum BadEnum {\n    A = 0\n    B = 1\n}\n",
        ),
    ] {
        let r = check_program(&parse_expanded(src));
        assert!(
            !r.ok && r.diagnostics.iter().any(|d| d.code == "E0806"),
            "{} must fail closed with E0806, got: {:?}",
            label,
            r.diagnostics
        );
    }

    // Positive & Negative 9 (P1b): UInt64 const > i64::MAX (`u64::MAX`) handled as unsigned i128,
    // NOT sign-flipped to -1!
    let u64_max_ok = r#"
@layout.niche(18446744073709551615u64)
pub type BoundedU64 = UInt64 where self < 1000u64
"#;
    let r_u64_ok = check_program(&parse_expanded(u64_max_ok));
    assert!(
        r_u64_ok.ok && r_u64_ok.diagnostics.is_empty(),
        "@layout.niche(u64::MAX) on `self < 1000u64` must verify cleanly, got: {:?}",
        r_u64_ok.diagnostics
    );
    assert_eq!(
        r_u64_ok.mir.hir.niche_types["BoundedU64"].value_i128,
        u64::MAX as i128
    );

    let u64_max_bad = r#"
@layout.niche(18446744073709551615u64)
pub type HighU64 = UInt64 where self >= 100u64
"#;
    let r_u64_bad = check_program(&parse_expanded(u64_max_bad));
    assert!(
        !r_u64_bad.ok && r_u64_bad.diagnostics.iter().any(|d| d.code == "E0412"),
        "@layout.niche(u64::MAX) on `self >= 100u64` is SAT and must fail with E0412, got: {:?}",
        r_u64_bad.diagnostics
    );

    // Positive & Negative 10 (P1b): Chained nominal `where` predicates (`Positive` -> `SmallPos`)
    // AND chained transparent alias base (`PositiveAlias` -> `SmallPos2`).
    let chained_ok = r#"
pub type Positive = Int32 where self >= 0i32

@layout.niche(-1i32)
pub type SmallPos = Positive where self.raw() < 100i32

pub alias PositiveAlias = Int32 where self >= 0i32

@layout.niche(-1i32)
pub type SmallPos2 = PositiveAlias where self < 100i32

pub const SZ_SMALL_POS Int = Option[SmallPos].type.size
pub const SZ_SMALL_POS2 Int = Option[SmallPos2].type.size

pub pure fn check_chained() {
    assert SZ_SMALL_POS == 4
    assert SZ_SMALL_POS2 == 4
}
"#;
    let r_ch_ok = check_program(&parse_expanded(chained_ok));
    assert!(
        r_ch_ok.ok && r_ch_ok.diagnostics.is_empty(),
        "chained nominal `@layout.niche(-1i32)` must inherit `self >= 0i32` and verify cleanly, got: {:?}",
        r_ch_ok.diagnostics
    );
    assert_eq!(r_ch_ok.mir.hir.niche_types["SmallPos"].value_i128, -1);
    assert_eq!(r_ch_ok.mir.hir.niche_types["SmallPos2"].value_i128, -1);

    let chained_bad = r#"
pub type Positive = Int32 where self >= 0i32

@layout.niche(0i32)
pub type BadSmallPos = Positive where self.raw() < 100i32
"#;
    let r_ch_bad = check_program(&parse_expanded(chained_bad));
    assert!(
        !r_ch_bad.ok && r_ch_bad.diagnostics.iter().any(|d| d.code == "E0412"),
        "chained nominal `@layout.niche(0i32)` satisfies both predicates and must fail with E0412, got: {:?}",
        r_ch_bad.diagnostics
    );

    // Positive & Negative 11 (P1c): `@mem.no_heap` accepts `Option.Some(fd)` and
    // `for fd in fds { let o = Some(fd) }` for niche types, while rejecting non-niche `Option.Some(42)` (`E0701`).
    let no_heap_ok = r#"
import std.mem

@layout.niche(-1i32)
pub type ValidFd = Int32 where self >= 0i32

@mem.no_heap
pub fn no_heap_niche_some_forms(fd ValidFd, fds [ValidFd; 2]) Int32 {
    let q = Option.Some(fd)
    var acc Int32 = match q { Some(f) => f.raw(), None => 0i32 }
    for item in fds {
        let o = Some(item)
        acc = acc + match o { Some(f) => f.raw(), None => 0i32 }
    }
    acc
}
"#;
    let r_nh_ok = check_program(&parse_expanded(no_heap_ok));
    assert!(
        r_nh_ok.ok && r_nh_ok.diagnostics.is_empty(),
        "`@mem.no_heap` must accept `Option.Some(fd)` and `for item in fds {{ Some(item) }}`, got: {:?}",
        r_nh_ok.diagnostics
    );

    let no_heap_bad = r#"
import std.mem

@mem.no_heap
pub fn no_heap_tagged_some_rejected() Option[Int] {
    Option.Some(42)
}
"#;
    let r_nh_bad = check_program(&parse_expanded(no_heap_bad));
    assert!(
        !r_nh_bad.ok && r_nh_bad.diagnostics.iter().any(|d| d.code == "E0701"),
        "non-niche `Option.Some(42)` inside `@mem.no_heap` must fail with E0701, got: {:?}",
        r_nh_bad.diagnostics
    );
}
