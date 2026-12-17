use super::*;
use crate::lean4::{verify_lean4_certificates_dir, write_lean4_export_dir};
use crate::modelcheck::{ModelCheckVerdict, check_program_protocols};
use taut_syntax::ComptimeTypePropVal;

#[test]
fn type_domain_resolves_chained_nominal_target_width_containers_and_repr_enums() {
    let src = r#"
pub type SmallU32 = UInt32 where self < 100u32
pub type McuSchedId = SmallU32 where self < 4u32
pub alias WordPtr = USize
pub alias SignedOff = ISize

@ffi.repr(UInt8)
pub enum WireTag {
    Ping = 1,
    Pong = 7,
}
"#;
    let prog = taut_syntax::parse(src).expect("parse");

    let r32 = TypeDomainResolver::from_program_with_ptr_width(&prog, 32);
    let r64 = TypeDomainResolver::from_program_with_ptr_width(&prog, 64);

    let named = |n: &str| TypeExpr::Named {
        name: n.into(),
        version: None,
        args: Vec::new(),
        span: Span::default(),
    };

    // Transitive nominal chain: McuSchedId -> SmallU32 -> UInt32
    let mcu = r32.resolve(&named("McuSchedId"));
    assert!(mcu.unwrapped_alias);
    assert!(mcu.is_unsigned_or_bounded);
    assert!(!mcu.is_repr_unit_enum);
    assert_eq!(
        mcu.underlying_int,
        Some(IntRangeDomain {
            min: 0,
            max: u32::MAX as i128,
            bits: 32,
            signed: false,
        })
    );
    // Refinements MUST be ordered outer-to-inner: `self < 4u32` then `self < 100u32`.
    let unwrap_int_lit = |e: &Expr| -> Option<i64> {
        match &e.kind {
            ExprKind::Int(v) => Some(*v),
            ExprKind::Cast { expr: inner, .. } => match inner.kind {
                ExprKind::Int(v) => Some(v),
                _ => None,
            },
            _ => None,
        }
    };
    assert_eq!(mcu.refinements.len(), 2);
    assert!(
        matches!(
            &mcu.refinements[0].kind,
            ExprKind::Binary { op: BinOp::Lt, right, .. }
                if unwrap_int_lit(right) == Some(4)
        ),
        "expected outer predicate `self < 4u32` first: {:?}",
        mcu.refinements[0]
    );
    assert!(
        matches!(
            &mcu.refinements[1].kind,
            ExprKind::Binary { op: BinOp::Lt, right, .. }
                if unwrap_int_lit(right) == Some(100)
        ),
        "expected inner predicate `self < 100u32` second: {:?}",
        mcu.refinements[1]
    );

    // Target pointer width respected for USize / ISize
    assert_eq!(
        r32.resolve(&named("WordPtr")).underlying_int,
        Some(IntRangeDomain {
            min: 0,
            max: u32::MAX as i128,
            bits: 32,
            signed: false,
        })
    );
    assert_eq!(
        r64.resolve(&named("WordPtr")).underlying_int,
        Some(IntRangeDomain {
            min: 0,
            max: u64::MAX as i128,
            bits: 64,
            signed: false,
        })
    );
    assert_eq!(
        r32.resolve(&named("SignedOff")).underlying_int,
        Some(IntRangeDomain {
            min: i32::MIN as i128,
            max: i32::MAX as i128,
            bits: 32,
            signed: true,
        })
    );
    assert_eq!(
        r64.resolve(&named("SignedOff")).underlying_int,
        Some(IntRangeDomain {
            min: i64::MIN as i128,
            max: i64::MAX as i128,
            bits: 64,
            signed: true,
        })
    );

    // `@ffi.repr(UInt8)` unit enum
    let wt = r64.resolve(&named("WireTag"));
    assert!(wt.is_repr_unit_enum);
    assert_eq!(
        wt.underlying_int,
        Some(IntRangeDomain {
            min: 0,
            max: 255,
            bits: 8,
            signed: false,
        })
    );
    assert_eq!(wt.enum_discriminant_bounds, Some((1, 7)));
    assert!(wt.lean_machine_bounds("tag").is_none());

    // Container element domain (`List`, `[T; N]`, `Span`, `MutSpan`)
    for c_ty in [
        TypeExpr::Named {
            name: "List".into(),
            version: None,
            args: vec![named("McuSchedId")],
            span: Span::default(),
        },
        TypeExpr::Named {
            name: "Span".into(),
            version: None,
            args: vec![named("McuSchedId")],
            span: Span::default(),
        },
        TypeExpr::Named {
            name: "MutSpan".into(),
            version: None,
            args: vec![named("McuSchedId")],
            span: Span::default(),
        },
        TypeExpr::Array {
            elem: Box::new(named("McuSchedId")),
            len: 4,
            span: Span::default(),
        },
    ] {
        let cd = r32.resolve(&c_ty);
        assert!(cd.has_lean_elem_constraints());
        let ed = cd.elem_domain.expect("elem_domain");
        assert_eq!(
            ed.underlying_int.map(|i| (i.min, i.max)),
            Some((0, 4294967295))
        );
        assert_eq!(ed.refinements.len(), 2);
    }
}

#[test]
fn lean4_mcu_sched_id_emits_u32_bounds_and_discharges_with_zero_sorry() {
    let src = r#"
pub const MCU32_SCHED_OFF Int = 16

@derive(Eq, Ord)
pub type McuSchedId = UInt32 where self < 4u32

pub pure fn mcu_sched_word(id McuSchedId, field Int) Int
    requires field >= 0 && field < 5
    ensures result >= 16 && result < 36
{
    MCU32_SCHED_OFF + id.raw().as(Int) * 5 + field
}
"#;
    let prog = taut_syntax::parse(src).expect("parse mcu_sched_word");
    let tmp = std::env::temp_dir().join(format!(
        "taut_phase3_0_mcu_sched_id_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    let manifest =
        write_lean4_export_dir(&tmp, &prog, "McuSchedWordSpec").expect("export lean4");
    let spec = std::fs::read_to_string(tmp.join(&manifest.spec_file)).unwrap();
    assert!(
        spec.contains("0 ≤ id") && spec.contains("id ≤ 4294967295") && spec.contains("id < 4"),
        "expected underlying UInt32 bounds + where refinement in Lean export:\n{}",
        spec
    );
    assert!(
        !spec.contains("sorry"),
        "expected 0 sorry in mcu_sched_word Lean export:\n{}",
        spec
    );
    let rep = verify_lean4_certificates_dir(&tmp).expect("verify lean4");
    assert!(
        rep.ok && rep.verified == manifest.obligations.len() && manifest.obligations.len() == 1,
        "live Lean 4 verification of mcu_sched_word failed: {:?}\n--- SPEC ---\n{}",
        rep.failed,
        spec
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn modelcheck_mir_explore_evaluates_comptime_type_props() {
    let src = r#"
@ffi.repr(C)
pub record MyRec {
    pub tag UInt32,
    pub flags UInt32,
}

pub enum Tick {
    Step,
}

@verify.model_check(init = LayoutMachine.init, step = LayoutMachine.step, invariants = [LayoutMachine.inv_ok], max_states = 32)
pub record LayoutMachine {
    pub bytes Int,
    pub steps Int,
}

impl LayoutMachine {
    pub pure fn init() LayoutMachine {
        LayoutMachine { bytes = 0, steps = 0 }
    }

    pub pure fn step(self, ev Tick) Result[LayoutMachine, Int] {
        match ev {
            Tick.Step => {
                if self.steps < 2 {
                    let word_sz = USize.type.size
                    let rec_sz = MyRec.type.size
                    let fl_off = MyRec.type.offset_of(flags)
                    Ok(LayoutMachine {
                        bytes = word_sz + rec_sz + fl_off,
                        steps = self.steps + 1,
                    })
                } else {
                    Ok(self)
                }
            }
        }
    }

    pub pure fn inv_ok(self) Bool {
        let expected = USize.type.size + MyRec.type.size + MyRec.type.offset_of(flags)
        self.steps == 0 || self.bytes == expected
    }
}
"#;
    let mut prog = taut_syntax::parse(src).expect("parse modelcheck type.size");
    taut_syntax::assign_node_ids(&mut prog);
    let report = check_program_protocols(&prog);
    assert_eq!(
        report.cases.len(),
        1,
        "expected 1 modelcheck case: {:?}",
        report
    );
    assert_eq!(
        report.cases[0].verdict,
        ModelCheckVerdict::ExhaustiveInModel,
        "modelcheck with USize.type.size / MyRec.type.size / offset_of must exhaustively pass: {:?}",
        report.cases[0]
    );
    assert!(
        report.cases[0].states_explored >= 3,
        "expected at least 3 explored states (0, 1, 2): {:?}",
        report.cases[0]
    );

    // Also verify target-aware `program.target_cfg` (`riscv32` -> `USize.type.size == 4`)
    // works independently of thread-local `active_target_cfg()`.
    let mut rv32_prog = taut_syntax::parse("pub const PTR_BYTES Int = USize.type.size").unwrap();
    rv32_prog.target_cfg = taut_syntax::TargetCfg::from_target_str("riscv32-unknown-none-elf");
    taut_syntax::assign_node_ids(&mut rv32_prog);
    let props = collect_comptime_type_props(&rv32_prog);
    assert!(
        props.values().any(|v| matches!(v, ComptimeTypePropVal::Int(4))),
        "expected USize.type.size == 4 for riscv32 Program.target_cfg, got {:?}",
        props
    );
}

#[test]
fn lean4_bridge_and_loop_vcs_emit_machine_bounds_and_elem_refinements() {
    let src = r#"
pub type McuSchedId = UInt32 where self < 4u32

@verify.lean(by = "omega")
pub pure fn bridge_sched_word(id McuSchedId) Int
    ensures result >= 16 && result < 36
{
    16 + id.raw().as(Int) * 5
}

pub pure fn sum_sched_ids(xs List[McuSchedId]) Int
    ensures result >= 0
{
    var acc Int = 0
    var i Int = 0
    while i < len(xs)
        invariant 0 <= i && i <= len(xs) && acc >= 0
        decreases len(xs) - i
    {
        acc = acc + xs[i].raw().as(Int)
        i = i + 1
    }
    acc
}
"#;
    let prog = taut_syntax::parse(src).expect("parse bridge + loop test");
    let bridge = crate::lean4::export_verify_lean_bridge_spec(&prog, "BridgeMcuSpec", None);
    assert!(
        bridge.spec_lean.contains("0 ≤ id")
            && bridge.spec_lean.contains("id ≤ 4294967295")
            && bridge.spec_lean.contains("id < 4"),
        "expected bridge spec to include UInt32 machine bounds + where predicate:\n{}",
        bridge.spec_lean
    );

    let exp = crate::lean4::export_program_to_lean4(&prog, "LoopMcuSpec");
    assert!(
        exp.lean_source.contains("h_elem_xs")
            && exp.lean_source.contains("0 ≤")
            && exp.lean_source.contains("4294967295")
            && exp.lean_source.contains("< 4"),
        "expected loop VC export to include both UInt32 bounds and where refinement on List[McuSchedId] elements:\n{}",
        exp.lean_source
    );
}

#[test]
fn qualified_alias_short_name_never_collides_with_record_or_other_module() {
    let mut prog = taut_syntax::parse(
        r#"
pub type Port = UInt16
pub record PortRec { pub x Int }

@ffi.repr(UInt8)
pub enum WireTag { A = 1, B = 2 }
pub record TagRec { pub y Int }
"#,
    )
    .expect("parse collision fixture");
    for item in &mut prog.items {
        match item {
            Item::TypeAlias(ta) if ta.name == "Port" => ta.name = "a.Port".into(),
            Item::Record(r) if r.name == "PortRec" => r.name = "b.Port".into(),
            Item::Enum(e) if e.name == "WireTag" => e.name = "c.Tag".into(),
            Item::Record(r) if r.name == "TagRec" => r.name = "d.Tag".into(),
            _ => {}
        }
    }
    let resolver = TypeDomainResolver::from_program(&prog);
    let named = |n: &str| TypeExpr::Named {
        name: n.into(),
        version: None,
        args: Vec::new(),
        span: Span::default(),
    };

    // Exact alias in module `a` resolves to UInt16.
    let a_port = resolver.resolve(&named("a.Port"));
    assert!(a_port.unwrapped_alias);
    assert_eq!(a_port.underlying_int.map(|i| (i.min, i.max)), Some((0, 65535)));

    // Record `b.Port` MUST NEVER fall back to `a.Port`!
    let b_port = resolver.resolve(&named("b.Port"));
    assert!(!b_port.unwrapped_alias);
    assert_eq!(b_port.underlying_int, None);

    // Qualified unknown module `x.Port` MUST NEVER fall back to `a.Port`!
    let x_port = resolver.resolve(&named("x.Port"));
    assert!(!x_port.unwrapped_alias);
    assert_eq!(x_port.underlying_int, None);

    // Unqualified `Port` is ambiguous between alias `a.Port` and record `b.Port` -> fail closed.
    let ambig = resolver.resolve(&named("Port"));
    assert!(!ambig.unwrapped_alias);
    assert_eq!(ambig.underlying_int, None);

    // Repr enum `c.Tag` resolves, while record `d.Tag` NEVER falls back to `c.Tag`.
    let c_tag = resolver.resolve(&named("c.Tag"));
    assert!(c_tag.is_repr_unit_enum);
    assert_eq!(c_tag.underlying_int.map(|i| (i.min, i.max)), Some((0, 255)));

    let d_tag = resolver.resolve(&named("d.Tag"));
    assert!(!d_tag.is_repr_unit_enum);
    assert_eq!(d_tag.underlying_int, None);
}

#[test]
fn lean4_verify_lean_bridge_emits_machine_bounds_for_bare_u8_and_unrefined_nominal() {
    let src = r#"
pub type ByteVal = UInt8

@verify.lean(by = "omega")
pub pure fn u8_nonneg(x UInt8) Int
    ensures result >= 0 && result <= 255
{
    x.as(Int)
}

@verify.lean(by = "omega")
pub pure fn byte_val_nonneg(v ByteVal) Int
    ensures result >= 0 && result <= 255
{
    v.raw().as(Int)
}
"#;
    let prog = taut_syntax::parse(src).expect("parse bare u8 bridge fixture");
    let bridge = crate::lean4::export_verify_lean_bridge_spec(&prog, "BareU8Bridge", None);
    assert!(
        bridge.spec_lean.contains("0 ≤ x") && bridge.spec_lean.contains("x ≤ 255"),
        "expected UInt8 machine bounds in bridge spec for bare `x UInt8`:\n{}",
        bridge.spec_lean
    );
    assert!(
        bridge.spec_lean.contains("0 ≤ v") && bridge.spec_lean.contains("v ≤ 255"),
        "expected UInt8 machine bounds in bridge spec for unrefined nominal `ByteVal = UInt8`:\n{}",
        bridge.spec_lean
    );

    // If `lean` is installed on PATH, verify both `@verify.lean(by = "omega")` theorems live!
    if let Ok(ver) = std::process::Command::new("lean").arg("--version").output()
        && ver.status.success()
    {
        let tmp = std::env::temp_dir().join(format!(
            "taut_phase3_0_bare_u8_bridge_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let u8_info = &bridge.fn_obligations["u8_nonneg"];
        let bv_info = &bridge.fn_obligations["byte_val_nonneg"];
        let u8_prop = &u8_info.combined_prop_name;
        let u8_clause = &u8_info.clause_prop_names[0];
        let bv_prop = &bv_info.combined_prop_name;
        let bv_clause = &bv_info.clause_prop_names[0];
        let mut proof_src = bridge.spec_lean.clone();
        proof_src.push_str(&format!(
            "\ntheorem prove_u8_nonneg : taut_obl_{u8_prop} := by\n  dsimp only [taut_obl_{u8_prop}, TautObligation.{u8_prop}, TautObligation.{u8_clause}, u8_nonneg]\n  omega\n\ntheorem prove_byte_val_nonneg : taut_obl_{bv_prop} := by\n  dsimp only [taut_obl_{bv_prop}, TautObligation.{bv_prop}, TautObligation.{bv_clause}, byte_val_nonneg]\n  omega\n"
        ));
        let lean_file = tmp.join("CheckBareU8.lean");
        std::fs::write(&lean_file, &proof_src).unwrap();
        let out = std::process::Command::new("lean")
            .arg(&lean_file)
            .output()
            .expect("run lean");
        let _ = std::fs::remove_dir_all(&tmp);
        assert!(
            out.status.success(),
            "live Lean 4 failed on bare UInt8 / ByteVal bridge proofs:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn comptime_type_props_handles_shadowing_and_skips_unresolved_generic_params() {
    let src = r#"
pub fn shadowed_size(x UInt8) Int {
    let before = x.type.size
    let x = 1000
    let after = x.type.size
    before + after
}

pub fn generic_size[T]() Int {
    T.type.size
}
"#;
    let mut prog = taut_syntax::parse(src).expect("parse shadowing + generic fixture");
    taut_syntax::assign_node_ids(&mut prog);
    let props = collect_comptime_type_props(&prog);

    // Only `before = x.type.size` (with `x: UInt8`) should fold to `Int(1)`.
    // Both `after = x.type.size` (shadowed by untyped `let x = 1000`) and
    // `generic_size[T]` (`T.type.size`) MUST be skipped (never folded to 1 or 8!).
    assert_eq!(
        props.len(),
        1,
        "expected exactly 1 folded type prop (`before = x.type.size`), got: {:?}",
        props
    );
    assert_eq!(
        props.values().next(),
        Some(&ComptimeTypePropVal::Int(1)),
        "expected `before = x.type.size` to fold to 1 byte (UInt8)"
    );
}
