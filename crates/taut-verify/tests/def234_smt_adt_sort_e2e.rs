//! DEF-234 Regression Suite: SMT Array & `List[Record]` SoA Element Sort Safety.
//!
//! Verifies that `List[Record]` SoA field arrays and direct non-`Int` container arrays
//! (`List[AdtEnum]`, `List[Bool]`, `List[Option[T]]`, `Map[Int, AdtEnum].get`) ALWAYS use
//! matching SMT sorts across declaration, projection, `push`, index-assignment, and branch
//! invalidation — with paired `WrongTrue` negative controls.

use taut_syntax::{expand_program, parse};
use taut_verify::{CheckConfig, CheckReport, check_program_with_config};

struct Def234Case {
    id: &'static str,
    expect_valid: bool,
    needs_std_imports: bool,
    source: &'static str,
}

fn verify_uncached(src: &str, needs_std_imports: bool) -> CheckReport {
    let prog = if needs_std_imports {
        let tmp = std::env::temp_dir().join(format!(
            "taut_def234_probe_{}_{}",
            std::process::id(),
            src.len() ^ (src.as_ptr() as usize)
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).expect("mkdir tmp probe");
        let fpath = tmp.join("probe.taut");
        std::fs::write(&fpath, src).expect("write tmp probe");
        let loaded = taut_pkg::load_program_with_imports(&fpath).expect("load tmp probe");
        let _ = std::fs::remove_dir_all(&tmp);
        loaded
    } else {
        let mut p = parse(src).expect("parse probe source");
        p.source_files = vec!["def234_probe.taut".to_string()];
        expand_program(&mut p).expect("expand probe source");
        p
    };
    check_program_with_config(
        &prog,
        CheckConfig {
            bypass_fn_cache: true,
            ..CheckConfig::default()
        },
    )
}

const DEF234_CASES: &[Def234Case] = &[
    Def234Case {
        id: "DEF234_1_list_record_adt_bool_int_text_float_opt_fields_valid",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.ffi

@ffi.repr(UInt8)
pub enum OpKind { Reg = 0, Imm = 1, Shift = 2 }
pub enum ShiftMode { Lsl, Lsr, Asr }

pub record AsmOp {
    pub kind OpKind
    pub mode ShiftMode
    pub flag Bool
    pub imm Int
    pub label Text
    pub scale Float64
    pub opt Option[Int]
}

fn enc_shift(sh Int where self >= 0 && self <= 31) Int
    ensures result == sh
{ sh }

pub fn emit_shifted_ok(ops List[AsmOp]) Int
    ensures result >= 0 && result <= 31
{
    if len(ops) < 3 { return 0 }
    if ops[2].kind != OpKind.Shift { return 0 }
    if ops[2].mode != ShiftMode.Lsl { return 0 }
    if !ops[2].flag { return 0 }
    if ops[2].label == "" { return 0 }
    if ops[2].scale < 0.0 { return 0 }
    match ops[2].opt {
        Some(_) => {}
        None => { return 0 }
    }
    let sh = ops[2].imm
    if sh < 0 || sh > 31 { return 0 }
    ghost {
        assert ops[2].kind == OpKind.Shift
        assert ops[2].mode == ShiftMode.Lsl
        assert ops[2].flag
    }
    enc_shift(sh)
}
"#,
    },
    Def234Case {
        id: "DEF234_mut_1_list_record_adt_wrong_variant_must_reject",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
import std.ffi

@ffi.repr(UInt8)
pub enum OpKind { Reg = 0, Imm = 1, Shift = 2 }

pub record AsmOp {
    pub kind OpKind
    pub flag Bool
    pub imm Int
}

pub fn emit_shifted_bad(ops List[AsmOp]) Int {
    if len(ops) < 3 { return 0 }
    if ops[2].kind != OpKind.Shift { return 0 }
    if !ops[2].flag { return 0 }
    ghost { assert ops[2].kind == OpKind.Reg }
    0
}
"#,
    },
    Def234Case {
        id: "DEF234_2_list_record_push_and_index_assign_adt_bool_valid",
        expect_valid: true,
        needs_std_imports: false,
        source: r#"
import std.ffi

@ffi.repr(UInt8)
pub enum OpKind { Reg = 0, Imm = 1, Shift = 2 }

pub record AsmOp {
    pub kind OpKind
    pub flag Bool
    pub imm Int
    pub label Text
}

pub fn push_and_overwrite_ok(ops_in List[AsmOp]) Int
    requires len(ops_in) > 0 && ops_in[0].kind == OpKind.Reg && ops_in[0].flag
    ensures result == 9
{
    var ops = ops_in
    let n0 = len(ops)
    ops.push(AsmOp { kind = OpKind.Shift, flag = false, imm = 7, label = "sh" })
    ghost {
        assert ops[0].kind == OpKind.Reg
        assert ops[0].flag
        assert ops[n0].kind == OpKind.Shift
        assert !ops[n0].flag
        assert ops[n0].imm == 7
    }
    ops[0] = AsmOp { kind = OpKind.Imm, flag = false, imm = 9, label = "im" }
    ghost {
        assert ops[0].kind == OpKind.Imm
        assert !ops[0].flag
        assert ops[n0].kind == OpKind.Shift
    }
    ops[0].imm
}
"#,
    },
    Def234Case {
        id: "DEF234_mut_2_list_record_index_overwrite_adt_must_not_preserve",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
import std.ffi

@ffi.repr(UInt8)
pub enum OpKind { Reg = 0, Imm = 1, Shift = 2 }

pub record AsmOp {
    pub kind OpKind
    pub flag Bool
    pub imm Int
}

pub fn overwrite_adt_bad(ops_in List[AsmOp]) Int
    requires len(ops_in) > 0 && ops_in[0].kind == OpKind.Reg
{
    var ops = ops_in
    ops[0] = AsmOp { kind = OpKind.Imm, flag = false, imm = 1 }
    ghost { assert ops[0].kind == OpKind.Reg }
    0
}
"#,
    },
    Def234Case {
        id: "DEF234_mut_3_list_record_branch_index_overwrite_must_invalidate",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
import std.ffi

@ffi.repr(UInt8)
pub enum OpKind { Reg = 0, Imm = 1, Shift = 2 }

pub record AsmOp {
    pub kind OpKind
    pub flag Bool
    pub imm Int
}

pub fn branch_overwrite_bad(ops_in List[AsmOp], cond Bool) Int
    requires len(ops_in) > 0 && ops_in[0].kind == OpKind.Reg
{
    var ops = ops_in
    if cond {
        ops[0] = AsmOp { kind = OpKind.Imm, flag = false, imm = 1 }
    }
    ghost { assert ops[0].kind == OpKind.Reg }
    0
}
"#,
    },
    Def234Case {
        id: "DEF234_3_direct_list_adt_bool_opt_and_map_adt_get_valid",
        expect_valid: true,
        needs_std_imports: true,
        source: r#"
import std.ffi
import std.collections.Map

@ffi.repr(UInt8)
pub enum OpKind { Reg = 0, Imm = 1, Shift = 2 }

pub fn direct_containers_ok(
    kinds_in List[OpKind],
    flags_in List[Bool],
    opts List[Option[Int]],
    m Map[Int, OpKind],
    sh Int
) Int
    requires len(kinds_in) > 0 && len(flags_in) > 0 && len(opts) > 0
    requires kinds_in[0] == OpKind.Reg && flags_in[0]
    requires sh >= 0 && sh <= 31
    ensures result >= 0 && result <= 31
{
    var kinds = kinds_in
    var flags = flags_in
    let k0 = len(kinds)
    kinds.push(OpKind.Shift)
    flags.push(false)
    let mv = m.get(0)
    match mv {
        Some(_) => {}
        None => {}
    }
    match opts[0] {
        Some(_) => {}
        None => {}
    }
    ghost {
        assert kinds[0] == OpKind.Reg
        assert kinds[k0] == OpKind.Shift
        assert flags[0]
        assert !flags[len(flags) - 1]
    }
    sh
}
"#,
    },
    Def234Case {
        id: "DEF234_mut_4_direct_list_bool_wrong_assert_must_reject",
        expect_valid: false,
        needs_std_imports: false,
        source: r#"
pub fn direct_bool_bad(flags List[Bool]) Int
    requires len(flags) > 0 && flags[0]
{
    ghost { assert !flags[0] }
    0
}
"#,
    },
];

#[test]
fn def234_soa_and_non_int_array_sort_safety() {
    unsafe {
        std::env::set_var("TAUT_NO_CACHE", "1");
    }
    for c in DEF234_CASES {
        let rep = verify_uncached(c.source, c.needs_std_imports);
        if c.expect_valid {
            assert!(
                rep.ok,
                "DEF-234 valid case `{}` failed: {:?}",
                c.id, rep.diagnostics
            );
        } else {
            assert!(
                !rep.ok,
                "DEF-234 negative control `{}` MUST fail closed (0 WrongTrue)!",
                c.id
            );
        }
    }
}
