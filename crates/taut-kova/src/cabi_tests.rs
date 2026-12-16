//! Deterministic KIR emission unit tests for `DEF-28`: C-ABI narrow-integer & `Bool` return
//! value truncation and sign/zero-extension across all sub-64-bit integer widths and type aliases.

use crate::{KirEmitOptions, emit_kir_from_mir, prepare_ssa_mir_and_meta_for_kova};

fn emit_kir_with_meta(src: &str) -> String {
    let prog = taut_syntax::parse(src).expect("parse taut source");
    let report = taut_verify::check_program(&prog);
    assert!(report.ok, "verify failed: {:?}", report.diagnostics);
    let (mir, meta) =
        prepare_ssa_mir_and_meta_for_kova(&prog, &report, None).expect("prepare ssa mir + meta");
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "cabi_narrow_ret".into(),
            meta: Some(meta),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR");
    kir.kir_text
}

fn assert_call_sequence(kir: &str, fn_name: &str, sym: &str, expected_ops: &[&str]) {
    let header = format!("fn @taut_fn_{}(", fn_name);
    let start = kir
        .find(&header)
        .unwrap_or_else(|| panic!("missing `{}` in KIR:\n{}", header, kir));
    let tail = &kir[start..];
    let end = tail.find("\n}\n").map(|i| i + 3).unwrap_or(tail.len());
    let body = &tail[..end];
    let lines: Vec<&str> = body
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    let call_pat = format!("= call.i64 @{}(", sym);
    let idx = lines
        .iter()
        .position(|l| l.contains(&call_pat))
        .unwrap_or_else(|| panic!("missing `{}` in `{}`:\n{}", call_pat, fn_name, body));
    for (off, want) in expected_ops.iter().enumerate() {
        let got = lines
            .get(idx + 1 + off)
            .copied()
            .unwrap_or("<EOF>");
        assert!(
            got.contains(want),
            "in `{}` after `@{}` call (+{}): expected `{}` in line `{}`, full fn:\n{}",
            fn_name,
            sym,
            off + 1,
            want,
            got,
            body
        );
    }
}

#[test]
fn kova_kir_emits_trunc_and_sext_zext_for_all_narrow_extern_c_returns() {
    let src = r#"
alias AliasedI16 = Int16
alias AliasedU32 = UInt32

extern "C" fn c_ret_i8() Int8
extern "C" fn c_ret_u8() UInt8
extern "C" fn c_ret_cchar() CChar
extern "C" fn c_ret_i16() Int16
extern "C" fn c_ret_u16() UInt16
extern "C" fn c_ret_i32() Int32
extern "C" fn c_ret_u32() UInt32
extern "C" fn c_ret_cint() CInt
extern "C" fn c_ret_cuint() CUInt
extern "C" fn c_ret_alias_i16() AliasedI16
extern "C" fn c_ret_alias_u32() AliasedU32
extern "C" fn c_ret_bool() Bool
extern "C" fn c_ret_i64() Int64

pub fn call_i8() Int { unsafe { c_ret_i8().as!(Int) } }
pub fn call_u8() Int { unsafe { c_ret_u8().as!(Int) } }
pub fn call_cchar() Int { unsafe { c_ret_cchar().as!(Int) } }
pub fn call_i16() Int { unsafe { c_ret_i16().as!(Int) } }
pub fn call_u16() Int { unsafe { c_ret_u16().as!(Int) } }
pub fn call_i32() Int { unsafe { c_ret_i32().as!(Int) } }
pub fn call_u32() Int { unsafe { c_ret_u32().as!(Int) } }
pub fn call_cint() Int { unsafe { c_ret_cint().as!(Int) } }
pub fn call_cuint() Int { unsafe { c_ret_cuint().as!(Int) } }
pub fn call_alias_i16() Int { unsafe { c_ret_alias_i16().as!(Int) } }
pub fn call_alias_u32() Int { unsafe { c_ret_alias_u32().as!(Int) } }
pub fn call_bool() Bool { unsafe { c_ret_bool() } }
pub fn call_i64() Int { unsafe { c_ret_i64().as!(Int) } }
"#;
    let kir = emit_kir_with_meta(src);

    assert_call_sequence(&kir, "call_i8", "c_ret_i8", &["= trunc.i8 ", "= sext.i64 "]);
    assert_call_sequence(&kir, "call_u8", "c_ret_u8", &["= trunc.i8 ", "= zext.i64 "]);
    assert_call_sequence(&kir, "call_cchar", "c_ret_cchar", &["= trunc.i8 ", "= sext.i64 "]);
    assert_call_sequence(&kir, "call_i16", "c_ret_i16", &["= trunc.i16 ", "= sext.i64 "]);
    assert_call_sequence(&kir, "call_u16", "c_ret_u16", &["= trunc.i16 ", "= zext.i64 "]);
    assert_call_sequence(&kir, "call_i32", "c_ret_i32", &["= trunc.i32 ", "= sext.i64 "]);
    assert_call_sequence(&kir, "call_u32", "c_ret_u32", &["= trunc.i32 ", "= zext.i64 "]);
    assert_call_sequence(&kir, "call_cint", "c_ret_cint", &["= trunc.i32 ", "= sext.i64 "]);
    assert_call_sequence(&kir, "call_cuint", "c_ret_cuint", &["= trunc.i32 ", "= zext.i64 "]);
    assert_call_sequence(
        &kir,
        "call_alias_i16",
        "c_ret_alias_i16",
        &["= trunc.i16 ", "= sext.i64 "],
    );
    assert_call_sequence(
        &kir,
        "call_alias_u32",
        "c_ret_alias_u32",
        &["= trunc.i32 ", "= zext.i64 "],
    );
    assert_call_sequence(
        &kir,
        "call_bool",
        "c_ret_bool",
        &["= trunc.i8 ", "= zext.i64 ", "= const.i64 0", "= icmp.ne.i1 "],
    );
    assert!(
        kir.contains("extern fn @c_ret_bool() -> (i64) cc(c)"),
        "Bool extern fn must declare `-> (i64)` before low-byte masking:\n{}",
        kir
    );
    // 64-bit Int64 must NOT emit redundant narrow truncation
    let start_i64 = kir.find("fn @taut_fn_call_i64(").expect("call_i64 fn");
    let end_i64 = kir[start_i64..]
        .find("\n}\n")
        .map(|i| start_i64 + i + 3)
        .unwrap_or(kir.len());
    let body_i64 = &kir[start_i64..end_i64];
    assert!(
        !body_i64.contains("trunc.i"),
        "Int64 extern return should not truncate:\n{}",
        body_i64
    );
}
