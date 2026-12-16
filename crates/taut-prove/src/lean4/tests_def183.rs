//! Live Lean 4 regression tests for `DEF-183` (D-76 `.Variant` shorthand,
//! `@ffi.repr` `Enum.from_tag` ordering/lowering, and skipped-callee guards).

use super::*;

#[test]
fn lean4_def183_dot_variant_from_tag_and_skipped_callee_guard_machine_check() {
    let src = r#"
@ffi.repr(UInt8)
pub enum WireMode {
    Fast = 1
    Safe = 2
    Strict = 3
}

pub enum CheckStatus {
    Pass
    Fail(Text)
    Skip
}

impl CheckStatus {
    pub pure fn is_pass(self) Bool {
        self.match(.Pass)
    }

    pub pure fn is_fail(self) Bool {
        self.match(.Fail(_))
    }

    pub pure fn format_detail(self) Text {
        match self {
            .Pass => "ok"
            .Fail(msg) => f"fail: {msg}"
            .Skip => "skip"
        }
    }

    // Calls unexported `format_detail` (contains `f"..."` -> `.display()`): must be skipped
    // rather than emitting a dangling `CheckStatus_format_detail` reference!
    pub pure fn summary_line(self) Text {
        self.format_detail()
    }
}

pub pure fn mode_rank(m WireMode) Int
    ensures result >= 1 && result <= 3
{
    match m {
        .Fast => 1
        .Safe => 2
        .Strict => 3
    }
}

pub pure fn is_fast_mode(m WireMode) Bool
    ensures result == (m == .Fast)
{
    m == .Fast
}

pub pure fn decode_mode_rank(raw UInt8) Int {
    match WireMode.from_tag(raw) {
        .Some(m) => mode_rank(m)
        .None => 0
    }
}

pub pure fn unexportable_fmt(x Int) Text {
    f"val={x}"
}

pub pure fn caller_of_unexportable(x Int) Text
    ensures result == unexportable_fmt(x)
{
    unexportable_fmt(x)
}
"#;
    let mut prog = taut_syntax::parse(src).expect("parse DEF-183 program");
    taut_syntax::derive::expand_derives(&mut prog);
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def183_dot_variant_from_tag_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def183Spec").expect("export DEF-183");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();

    // 1. D-76 `.Variant` patterns & expressions must never emit invalid `_anon.<Variant>`.
    assert!(
        !spec.contains("_anon."),
        "DEF-183: `_anon.` must never appear in exported Lean 4:\n{}",
        spec
    );
    assert!(
        spec.contains("WireMode.Fast")
            && spec.contains("CheckStatus.Pass")
            && spec.contains("CheckStatus.Fail"),
        "DEF-183: `.Variant` patterns must qualify to `<Enum>.<Variant>`:\n{}",
        spec
    );

    // 2. `@ffi.repr` `WireMode_from_tag` must be emitted BEFORE callers and invoked without dot.
    let pos_from_tag = spec
        .find("def WireMode_from_tag")
        .expect("WireMode_from_tag def must be emitted");
    let pos_decode = spec
        .find("def decode_mode_rank")
        .expect("decode_mode_rank def must be emitted");
    assert!(
        pos_from_tag < pos_decode,
        "DEF-183: `WireMode_from_tag` must precede `decode_mode_rank`:\n{}",
        spec
    );
    assert!(
        spec.contains("(WireMode_from_tag raw)"),
        "DEF-183: `WireMode.from_tag(raw)` must lower to `(WireMode_from_tag raw)`:\n{}",
        spec
    );
    assert!(
        !spec.contains("WireMode.from_tag"),
        "DEF-183: dotted `WireMode.from_tag` must not appear in Lean 4 output:\n{}",
        spec
    );

    // 3. Callers & theorems referencing unexported pure helpers/methods must be skipped cleanly.
    assert!(
        !spec.contains("def CheckStatus_format_detail")
            && !spec.contains("def CheckStatus_summary_line")
            && !spec.contains("def unexportable_fmt")
            && !spec.contains("def caller_of_unexportable")
            && !spec.contains("theorem caller_of_unexportable"),
        "DEF-183: skipped-callee callers/theorems must not emit dangling references:\n{}",
        spec
    );

    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-183: expected 0 sorry/admit/axiom in Lean 4 export:\n{}",
        spec
    );

    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-183");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len() && manifest.obligations.len() >= 3,
        "DEF-183 live Lean 4 verification failed: {:?}\n--- SPEC ---\n{}",
        rep.failed,
        spec
    );

    // 4. Bridge cone export targeting `decode_mode_rank` must also order `WireMode_from_tag` first.
    let targets: BTreeSet<String> = ["decode_mode_rank".to_string()].into_iter().collect();
    let bridge =
        export::export_verify_lean_bridge_spec(&prog, "Def183BridgeSpec", Some(&targets));
    let b_pos_from_tag = bridge
        .spec_lean
        .find("def WireMode_from_tag")
        .expect("bridge cone must include WireMode_from_tag");
    let b_pos_decode = bridge
        .spec_lean
        .find("def decode_mode_rank")
        .expect("bridge cone must include decode_mode_rank");
    assert!(
        b_pos_from_tag < b_pos_decode && bridge.spec_lean.contains("(WireMode_from_tag raw)"),
        "DEF-183 bridge cone ordering/lowering failed:\n{}",
        bridge.spec_lean
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def188_wrapping_cast_emits_exact_two_complement_mod_machine_check() {
    let src = r#"
pub pure fn wrap_u32_to_i32(x UInt32) Int32
    requires x >= 2147483648u32 && x <= 4294967295u32
    ensures result < 0i32
{
    x.wrapping_as(Int32)
}

pub pure fn wrap_int_to_u8(x Int) UInt8
    ensures result >= 0u8 && result <= 255u8
{
    x.wrapping_as(UInt8)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-188 Lean 4 program");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def188_wrap_cast_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def188Spec").expect("export DEF-188");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(
        spec.contains("% 4294967296") && spec.contains("% 256"),
        "DEF-188: wrapping_as must emit exact modular wrap in Lean 4:\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-188: expected 0 sorry/admit/axiom in Lean 4 export:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-188");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len() && manifest.obligations.len() == 2,
        "DEF-188 live Lean 4 verification failed: {:?}\n--- SPEC ---\n{}",
        rep.failed,
        spec
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn lean4_def192_type_offset_of_folds_to_exact_int_constant_machine_check() {
    let src = r#"
@ffi.repr(C)
pub record PyObjectHdr {
    pub ob_tid UInt64,
    pub ob_flags UInt16,
    pub ob_mutex UInt8,
    pub ob_gc_bits UInt8,
    pub ob_ref_local UInt32,
    pub ob_ref_shared Int64,
    pub ob_type UInt64,
}

pub const ABI_PY_OBJ_HDR_SIZE Int = PyObjectHdr.type.size
pub const ABI_PY_OBJ_HDR_ALIGN Int = PyObjectHdr.type.align
pub const ABI_OFF_OB_TID Int = PyObjectHdr.type.offset_of(ob_tid)
pub const ABI_OFF_OB_FLAGS Int = PyObjectHdr.type.offset_of(ob_flags)
pub const ABI_OFF_OB_REF_LOCAL Int = PyObjectHdr.type.offset_of("ob_ref_local")
pub const ABI_OFF_OB_TYPE Int = PyObjectHdr.type.offset_of(ob_type)

pub pure fn hdr_type_field_offset() Int
    ensures result == 24
    ensures result == ABI_OFF_OB_TYPE
    ensures ABI_OFF_OB_TID == 0
    ensures ABI_OFF_OB_FLAGS == 8
    ensures ABI_OFF_OB_REF_LOCAL == 12
    ensures ABI_PY_OBJ_HDR_SIZE == 32
    ensures ABI_PY_OBJ_HDR_ALIGN == 8
{
    PyObjectHdr.type.offset_of(ob_type)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse DEF-192 Lean 4 program");
    let tmp = std::env::temp_dir().join(format!(
        "taut_lean4_def192_type_offset_of_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let manifest = write_lean4_export_dir(&tmp, &prog, "Def192Spec").expect("export DEF-192");
    let spec = fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(
        !spec.contains("offset_of") && !spec.contains("«type»"),
        "DEF-192: `T.type.offset_of(...)` must fold to integer constants in Lean 4:\n{}",
        spec
    );
    assert!(
        spec.contains("def ABI_OFF_OB_TID : Int := 0")
            && spec.contains("def ABI_OFF_OB_FLAGS : Int := 8")
            && spec.contains("def ABI_OFF_OB_REF_LOCAL : Int := 12")
            && spec.contains("def ABI_OFF_OB_TYPE : Int := 24")
            && spec.contains("def ABI_PY_OBJ_HDR_SIZE : Int := 32"),
        "DEF-192: expected exact folded C-ABI byte offsets in Lean 4:\n{}",
        spec
    );
    assert!(
        contains_unsound_lean_token(&spec).is_none(),
        "DEF-192: expected 0 sorry/admit/axiom in Lean 4 export:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4 DEF-192");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len() && manifest.obligations.len() == 7,
        "DEF-192 live Lean 4 verification failed: {:?}\n--- SPEC ---\n{}",
        rep.failed,
        spec
    );
    let _ = fs::remove_dir_all(&tmp);
}
