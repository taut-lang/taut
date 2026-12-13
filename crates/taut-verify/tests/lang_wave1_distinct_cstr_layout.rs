//! Wave 1 Language Ergonomics & Systems Safety Tests (`D-54`, `D-55`, `D-56`):
//! - `D-54`: `@distinct pub type Name = Base [where ...]` (0 implicit inheritance, `.from`/`.raw`,
//!   `@derive(Eq, Ord, Hash, Display, Json, Add, Sub)`, L0/L1 refinement-closure proof, phantom
//!   generics, raw pointers, `const` sentinels, `@static_global`, `@ffi.export`, `@mem.no_cow`,
//!   and `--export-lean4` 0-`sorry` export).
//! - `D-55`: Zero-alloc `.rodata` `c"..."` (`Ptr[UInt8]`) & `b"..."` (`Span[UInt8]`) literals
//!   (lexer NUL rules, bare `c`/`b` idents, L0 bounds-check elision, `E0410` OOB, `@mem.no_heap`,
//!   `@mem.no_cow`, `@static_global`).
//! - `D-56`: `comptime size_of[T]()` / `offset_of[T, field]()` / `align_of[T]()` across LP64,
//!   Win64 LLP64, and 32-bit targets, fail-closed `E0206`, and Lean 4 exact-const export.

use taut_syntax::{IndexTargetKind, LayoutEngine, TargetCfg, lexer::lex, parse};
use taut_verify::{check_program, check_program_strict_overflow, export_program_to_lean4};

fn check_src(src: &str) -> taut_verify::CheckReport {
    let prog = parse(src).expect("parse program");
    check_program(&prog)
}

fn check_src_strict(src: &str) -> taut_verify::CheckReport {
    let prog = parse(src).expect("parse program");
    check_program_strict_overflow(&prog)
}

fn has_code(rep: &taut_verify::CheckReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
}

#[test]
fn d54_distinct_positive_scalars_pointers_phantom_const_static_ffi_and_no_cow() {
    let src = r#"
import std.ffi
import std.mem
import std.verify

@distinct @derive(Eq, Ord, Hash, Display)
pub type UserId = Int where self > 0

@distinct @derive(Eq, Ord, Hash)
pub type BlockId = Int32 where self >= -1

@distinct @derive(Eq, Ord, Hash)
pub type ValidBlockId = Int32 where self >= 0

pub const NO_BLOCK BlockId = BlockId.from(-1)

@distinct @derive(Eq)
pub type GoMutexPtr = MutPtr[UInt8]

@distinct @derive(Eq, Ord, Hash)
pub type Id[T] = Int32 where self >= 0

pub record ExprNode { op Int32 }
pub record StmtNode { kind Int32 }

impl UserId {
    pub pure fn is_admin(self) Bool {
        self.raw() == 1
    }
}

@static_global
var g_default_block BlockId = BlockId.from(0)

@static_global
var g_mutex GoMutexPtr = GoMutexPtr.from(0 as MutPtr[UInt8])

@ffi.export("taut_wave1_inc_block")
pub fn inc_block(b ValidBlockId) Int32
    requires b.raw() < 1000
    ensures result > 0
{
    b.raw() + 1
}

@verify.checkfree
pub pure fn read_block_slot(blocks List[Int], bb ValidBlockId) Int
    requires bb.raw() < len(blocks)
{
    blocks[bb.raw()]
}

pub pure fn classify_block(b BlockId) Int {
    match b {
        NO_BLOCK => 0,
        _ => 1,
    }
}

@mem.no_cow
pub pure fn distinct_non_rc_ok(u UserId, m GoMutexPtr, e Id[ExprNode], s Id[StmtNode]) Bool {
    let u2 = UserId.from(42)
    discard u.is_admin()
    discard e == Id[ExprNode].from(0)
    discard s == Id[StmtNode].from(0)
    discard m == GoMutexPtr.from(0 as MutPtr[UInt8])
    u == u2 || u < u2
}

pub fn use_statics() Int32 {
    unsafe {
        g_default_block = BlockId.from(7)
        discard g_mutex
        g_default_block.raw()
    }
}
"#;
    let rep = check_src_strict(src);
    assert!(
        rep.ok,
        "positive D-54 program must verify cleanly under --strict-overflow, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn d54_distinct_negative_nominal_isolation_and_strict_derives() {
    // 1. UserId cannot be passed where Int is expected
    let rep = check_src(
        r#"
@distinct pub type UserId = Int where self > 0
pub fn takes_int(x Int) Int { x }
pub fn bad(u UserId) Int { takes_int(u) }
"#,
    );
    assert!(!rep.ok, "UserId must NOT implicitly convert to Int");

    // 2. Int cannot be passed where UserId is expected
    let rep = check_src(
        r#"
@distinct pub type UserId = Int where self > 0
pub fn takes_uid(u UserId) Int { u.raw() }
pub fn bad() Int { takes_uid(1) }
"#,
    );
    assert!(!rep.ok, "Int must NOT implicitly convert to UserId");

    // 3. Two distinct types over the same base are incompatible (`UserId` vs `OrderId`)
    let rep = check_src(
        r#"
@distinct @derive(Eq) pub type UserId = Int where self > 0
@distinct @derive(Eq) pub type OrderId = Int where self > 0
pub fn bad(u UserId, o OrderId) Bool { u == o }
"#,
    );
    assert!(!rep.ok, "UserId == OrderId must be rejected");

    // 4. Phantom generics `Id[Expr]` vs `Id[Stmt]` are distinct nominal types
    let rep = check_src(
        r#"
@distinct @derive(Eq) pub type Id[T] = Int32 where self >= 0
pub record ExprNode { op Int32 }
pub record StmtNode { kind Int32 }
pub fn takes_expr(id Id[ExprNode]) Int32 { id.raw() }
pub fn bad(s Id[StmtNode]) Int32 { takes_expr(s) }
"#,
    );
    assert!(!rep.ok, "Id[StmtNode] must NOT convert to Id[ExprNode]");

    // 5. Distinct raw pointers are isolated from each other and from base `MutPtr[UInt8]`
    let rep = check_src(
        r#"
@distinct @derive(Eq) pub type GoMutexPtr = MutPtr[UInt8]
@distinct @derive(Eq) pub type GoRWMutexPtr = MutPtr[UInt8]
pub fn bad_cross(a GoMutexPtr, b GoRWMutexPtr) Bool { a == b }
"#,
    );
    assert!(!rep.ok, "GoMutexPtr == GoRWMutexPtr must be rejected");

    let rep = check_src(
        r#"
@distinct @derive(Eq) pub type GoMutexPtr = MutPtr[UInt8]
pub fn takes_raw(p MutPtr[UInt8]) Bool { p.is_null() }
pub fn bad_raw(m GoMutexPtr) Bool { takes_raw(m) }
"#,
    );
    assert!(!rep.ok, "GoMutexPtr must NOT implicitly convert to MutPtr[UInt8]");

    // 6. Arithmetic rejected without `@derive(Add)`
    let rep = check_src(
        r#"
@distinct @derive(Eq) pub type UserId = Int where self > 0
pub fn bad_add(a UserId, b UserId) UserId { a + b }
"#,
    );
    assert!(!rep.ok, "UserId + UserId must be rejected without @derive(Add)");

    // 7. Mixed `T + Base` rejected even WITH `@derive(Add)`
    let rep = check_src(
        r#"
@distinct @derive(Add) pub type Offset = Int
pub fn bad_mixed(a Offset) Offset { a + 1 }
"#,
    );
    assert!(!rep.ok, "Offset + Int must be rejected even with @derive(Add)");

    // 8. `UserId.from(0)` violates `where self > 0` (`E0412`)
    let rep = check_src(
        r#"
@distinct pub type UserId = Int where self > 0
pub fn bad_ctor() UserId { UserId.from(0) }
"#,
    );
    assert!(!rep.ok && has_code(&rep, "E0412"), "UserId.from(0) must fail with E0412, got: {:?}", rep.diagnostics);

    // 9. Unsupported `@derive(Mul)` rejected with `E0506`
    let rep = check_src(
        r#"
@distinct @derive(Mul) pub type Scale = Int
pub fn main() Int { 0 }
"#,
    );
    assert!(!rep.ok && has_code(&rep, "E0506"), "@derive(Mul) on @distinct must fail with E0506, got: {:?}", rep.diagnostics);

    // 10. Unary negation rejected on `@distinct`
    let rep = check_src(
        r#"
@distinct @derive(Add, Sub) pub type Offset = Int
pub fn bad_neg(a Offset) Offset { -a }
"#,
    );
    assert!(!rep.ok, "unary negation must be rejected on @distinct");
}

#[test]
fn d54_distinct_derive_add_sub_refinement_closure() {
    // Positive: `Aligned8` is closed under `Add` (`a >= 0 && a % 8 == 0 && b >= 0 && b % 8 == 0 => (a+b) >= 0 && (a+b) % 8 == 0`)
    let ok_aligned = check_src(
        r#"
@distinct @derive(Eq, Ord, Hash, Add)
pub type Aligned8 = Int where self >= 0 && self % 8 == 0

pub pure fn bump(a Aligned8, b Aligned8) Aligned8 {
    a + b
}
"#,
    );
    assert!(
        ok_aligned.ok,
        "Aligned8 @derive(Add) closure must verify cleanly, got: {:?}",
        ok_aligned.diagnostics
    );

    // Negative: `Odd` is NOT closed under `Add` (odd + odd is even!)
    let bad_odd = check_src(
        r#"
@distinct @derive(Add)
pub type Odd = Int where self % 2 == 1
pub fn main() Int { 0 }
"#,
    );
    assert!(
        !bad_odd.ok && has_code(&bad_odd, "E0412"),
        "Odd @derive(Add) must fail closed with E0412, got: {:?}",
        bad_odd.diagnostics
    );

    // Negative: `Positive` is NOT closed under `Sub` (1 - 2 = -1 <= 0)
    let bad_pos_sub = check_src(
        r#"
@distinct @derive(Sub)
pub type Positive = Int where self > 0
pub fn main() Int { 0 }
"#,
    );
    assert!(
        !bad_pos_sub.ok && has_code(&bad_pos_sub, "E0412"),
        "Positive @derive(Sub) must fail closed with E0412, got: {:?}",
        bad_pos_sub.diagnostics
    );
}

#[test]
fn d55_cstr_and_bytestr_lexer_verifier_no_heap_no_cow_and_bounds_elision() {
    // 1. Lexer rejects interior NUL in `c"..."`
    assert!(
        lex(r#"let p = c"abc\0def""#).is_err(),
        "c\"...\" must reject interior NUL at lex time"
    );
    // 2. Lexer accepts interior NUL in `b"..."` and preserves bare `c` / `b` idents
    assert!(
        lex(r#"let s = b"abc\0\xff"; let c = 1; let b = 2"#).is_ok(),
        "b\"...\" must accept interior NUL and bare c/b identifiers must still lex"
    );

    // 3. Verifier positive: `@mem.no_heap`, `@mem.no_cow`, `@static_global`, `@verify.checkfree` bounds elision
    let src = r#"
import std.mem
import std.verify

@static_global
var g_env_key Ptr[UInt8] = c"GOROOT"

@mem.no_heap
@mem.no_cow
@verify.checkfree
pub pure fn read_ping_last() UInt8 {
    let hdr = b"PING"
    hdr[3]
}

@mem.no_heap
pub fn use_cstr_and_idents() Int {
    let c = 10
    let b = 20
    let p Ptr[UInt8] = c"PATH"
    discard p.is_null()
    let s = b"AB\0CD"
    c + b + s.len
}
"#;
    let rep = check_src_strict(src);
    assert!(
        rep.ok,
        "D-55 positive program must verify cleanly under --strict-overflow, got: {:?}",
        rep.diagnostics
    );
    let hir = rep.verified_hir().expect("verified hir");
    let has_proved_span_idx = hir.index_ops.values().any(|info| {
        matches!(
            info.kind,
            IndexTargetKind::Span {
                proved_safe: true,
                ..
            }
        )
    });
    assert!(
        has_proved_span_idx,
        "expected L0/L1 proved-safe Span indexing in VerifiedHir.index_ops, got: {:?}",
        hir.index_ops
    );

    // 4. Negative: compile-time OOB on `b"PING"[4]` and `b"PING"[-1]` fail with `E0410`
    let oob_hi = check_src_strict(
        r#"
pub pure fn bad_hi() UInt8 {
    let s = b"PING"
    s[4]
}
"#,
    );
    assert!(
        !oob_hi.ok && has_code(&oob_hi, "E0410"),
        "b\"PING\"[4] must fail with E0410, got: {:?}",
        oob_hi.diagnostics
    );

    let oob_lo = check_src_strict(
        r#"
pub pure fn bad_lo() UInt8 {
    let s = b"PING"
    s[-1]
}
"#,
    );
    assert!(
        !oob_lo.ok && has_code(&oob_lo, "E0410"),
        "b\"PING\"[-1] must fail with E0410, got: {:?}",
        oob_lo.diagnostics
    );
}

#[test]
fn d56_comptime_layout_lp64_win64_wasm32_and_fail_closed() {
    let src = r#"
import std.ffi

@distinct @derive(Eq)
pub type PyTypePtr = MutPtr[UInt8]

@distinct @derive(Eq)
pub type TagId[T] = Int32 where self >= 0

pub record TagMarker { dummy Int32 }

@ffi.repr(C)
pub record PyObjectHdr {
    ob_refcnt Int64
    ob_type   PyTypePtr
}

@ffi.repr(C)
pub record PlatformRec {
    flag   UInt8
    native Int64
    tag    TagId[TagMarker]
    ptr    PyTypePtr
}

pub const SIZE_PY_HDR   Int = comptime size_of[PyObjectHdr]()
pub const ALIGN_PY_HDR  Int = comptime align_of[PyObjectHdr]()
pub const OFF_OB_REFCNT Int = comptime offset_of[PyObjectHdr, ob_refcnt]()
pub const OFF_OB_TYPE   Int = comptime offset_of[PyObjectHdr, ob_type]()
pub const OFF_OB_TYPE_S Int = comptime offset_of[PyObjectHdr]("ob_type")

pub pure fn verify_layout_consts() Bool
    ensures result == true
{
    OFF_OB_REFCNT == 0
        && OFF_OB_TYPE == 8
        && OFF_OB_TYPE_S == 8
        && SIZE_PY_HDR == 16
        && ALIGN_PY_HDR == 8
}
"#;
    let prog = parse(src).expect("parse layout program");
    let clong_src = r#"
import std.ffi

@distinct @derive(Eq)
pub type PyTypePtr = MutPtr[UInt8]

@distinct @derive(Eq)
pub type TagId[T] = Int32 where self >= 0

pub record TagMarker { dummy Int32 }

@ffi.repr(C)
pub record PyObjectHdr {
    ob_refcnt Int64
    ob_type   PyTypePtr
}

@ffi.repr(C)
pub record PlatformRec {
    flag   UInt8
    native CLong
    tag    TagId[TagMarker]
    ptr    PyTypePtr
}
"#;
    let clong_prog = parse(clong_src).expect("parse clong layout program");

    // 1. Target-accurate layout checks across LP64, Win64 LLP64, and Wasm32
    let lp64 = LayoutEngine::from_program_for_target(
        &clong_prog,
        &TargetCfg {
            os: "linux".to_string(),
            arch: "x86_64".to_string(),
            family: "unix".to_string(),
            pointer_width: 64,
        },
    );
    assert_eq!(lp64.offset_of("PyObjectHdr", "ob_refcnt"), Some(0));
    assert_eq!(lp64.offset_of("PyObjectHdr", "ob_type"), Some(8));
    assert_eq!(lp64.struct_layout("PyObjectHdr").unwrap().size, 16);
    assert_eq!(lp64.struct_layout("PyObjectHdr").unwrap().align, 8);
    // LP64: flag(0,1), pad(7), CLong(8,8), TagId(16,4), pad(4), ptr(24,8) -> size 32
    assert_eq!(lp64.offset_of("PlatformRec", "native"), Some(8));
    assert_eq!(lp64.offset_of("PlatformRec", "tag"), Some(16));
    assert_eq!(lp64.offset_of("PlatformRec", "ptr"), Some(24));
    assert_eq!(lp64.struct_layout("PlatformRec").unwrap().size, 32);

    let win64 = LayoutEngine::from_program_for_target(
        &clong_prog,
        &TargetCfg {
            os: "windows".to_string(),
            arch: "x86_64".to_string(),
            family: "windows".to_string(),
            pointer_width: 64,
        },
    );
    // Win64 LLP64: CLong is 4 bytes (align 4), Ptr is 8 bytes (align 8):
    // flag(0,1), pad(3), CLong(4,4), TagId(8,4), pad(4), ptr(16,8) -> size 24!
    assert_eq!(win64.offset_of("PlatformRec", "native"), Some(4));
    assert_eq!(win64.offset_of("PlatformRec", "tag"), Some(8));
    assert_eq!(win64.offset_of("PlatformRec", "ptr"), Some(16));
    assert_eq!(win64.struct_layout("PlatformRec").unwrap().size, 24);

    let wasm32 = LayoutEngine::from_program_for_target(
        &clong_prog,
        &TargetCfg {
            os: "wasm32".to_string(),
            arch: "wasm32".to_string(),
            family: "wasm".to_string(),
            pointer_width: 32,
        },
    );
    // Wasm32: Ptr is 4 bytes (align 4), CLong is 4 bytes:
    // PyObjectHdr: ob_refcnt(0,8), ob_type(8,4), pad(4) -> size 16, align 8
    assert_eq!(wasm32.offset_of("PyObjectHdr", "ob_type"), Some(8));
    // PlatformRec: flag(0,1), pad(3), CLong(4,4), TagId(8,4), ptr(12,4) -> size 16!
    assert_eq!(wasm32.offset_of("PlatformRec", "ptr"), Some(12));
    assert_eq!(wasm32.struct_layout("PlatformRec").unwrap().size, 16);

    // 2. Host verifier proves `verify_layout_consts` statically
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "D-56 layout constants program must verify cleanly, got: {:?}",
        rep.diagnostics
    );

    // 3. Negative: unknown field fails closed BOTH in comptime expansion and in verifier (`E0206`)
    let bad_comptime = parse(
        r#"
import std.ffi

@ffi.repr(C)
pub record PyObjectHdr {
    ob_refcnt Int64
}
pub const BAD Int = comptime offset_of[PyObjectHdr, missing_field]()
"#,
    );
    assert!(
        bad_comptime.is_err(),
        "unknown field in `comptime offset_of` must fail closed at comptime expansion"
    );

    let bad_field = check_src(
        r#"
import std.ffi

@ffi.repr(C)
pub record PyObjectHdr {
    ob_refcnt Int64
}
pub fn bad_off() USize {
    offset_of[PyObjectHdr, missing_field]()
}
"#,
    );
    assert!(
        !bad_field.ok && has_code(&bad_field, "E0206"),
        "unknown field in bare `offset_of` must fail closed with E0206, got: {:?}",
        bad_field.diagnostics
    );
}

#[test]
fn d54_d56_lean4_export_zero_sorry_and_live_machine_check() {
    let src = r#"
import std.ffi

@distinct @derive(Eq, Ord, Hash)
pub type BlockId = Int32 where self >= -1

@distinct @derive(Eq, Ord, Hash)
pub type ValidBlockId = Int32 where self >= 0

@distinct @derive(Eq, Ord, Hash)
pub type Id[T] = Int32 where self >= 0

pub record ExprNode { op Int32 }

pub const NO_BLOCK BlockId = BlockId.from(-1)

@distinct @derive(Eq)
pub type PyTypePtr = MutPtr[UInt8]

@ffi.repr(C)
pub record PyObjectHdr {
    ob_refcnt Int64
    ob_type   PyTypePtr
}

pub const SIZE_PY_HDR Int = comptime size_of[PyObjectHdr]()
pub const OFF_OB_TYPE Int = comptime offset_of[PyObjectHdr, ob_type]()

pub pure fn next_valid_block(bb ValidBlockId) ValidBlockId
    ensures result.raw() >= 1
{
    ValidBlockId.from(bb.raw() + 1)
}

pub pure fn next_expr_id(id Id[ExprNode]) Int
    ensures result >= 0
{
    (id.raw() as Int) + OFF_OB_TYPE
}

pub pure fn is_sentinel(b BlockId) Bool
    ensures result == (b.raw() == NO_BLOCK.raw())
{
    b == NO_BLOCK
}

pub pure fn header_fits_offset() Bool
    ensures result == true
{
    OFF_OB_TYPE == 8 && SIZE_PY_HDR == 16 && OFF_OB_TYPE < SIZE_PY_HDR
}
"#;
    let prog = parse(src).expect("parse lean4 program");
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "D-54/D-56 Lean 4 test program must verify cleanly, got: {:?}",
        rep.diagnostics
    );

    let exported = export_program_to_lean4(&prog, "Wave1Spec");
    let lean = &exported.lean_source;
    assert!(
        !lean.contains("sorry"),
        "expected 0 sorry in Wave1Spec.lean, got:\n{}",
        lean
    );
    assert!(
        lean.contains("def NO_BLOCK : Int := (-1)"),
        "expected NO_BLOCK constant in Lean 4 export, got:\n{}",
        lean
    );
    assert!(
        lean.contains("def OFF_OB_TYPE : Int := 8"),
        "expected OFF_OB_TYPE exact integer constant in Lean 4 export, got:\n{}",
        lean
    );
    assert!(
        lean.contains("def SIZE_PY_HDR : Int := 16"),
        "expected SIZE_PY_HDR exact integer constant in Lean 4 export, got:\n{}",
        lean
    );
    assert!(
        !lean.contains(".raw") && !lean.contains(".from"),
        "distinct .raw/.from must erase cleanly in Lean 4 export, got:\n{}",
        lean
    );
    assert!(
        exported.manifest.obligations.len() >= 4,
        "expected >= 4 exported obligations, got {}",
        exported.manifest.obligations.len()
    );

    // If `lean` is installed on this machine, machine-check TautSpec.lean LIVE!
    if let Ok(ver) = std::process::Command::new("lean").arg("--version").output()
        && ver.status.success()
    {
        let tmp = std::env::temp_dir().join(format!("taut_wave1_lean_{}.lean", std::process::id()));
        std::fs::write(&tmp, lean).expect("write temp lean file");
        let out = std::process::Command::new("lean")
            .arg(&tmp)
            .output()
            .expect("invoke lean");
        let _ = std::fs::remove_file(&tmp);
        assert!(
            out.status.success(),
            "live `lean` check failed on Wave1Spec.lean:\nstdout:\n{}\nstderr:\n{}\n--- source ---\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
            lean
        );
    }
}
