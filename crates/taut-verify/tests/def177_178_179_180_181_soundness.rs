//! Gate 1 Soundness Hotfix Regression Tests (`DEF-177`, `DEF-178`, `DEF-179b`, `DEF-180`, `DEF-181`).
//! Slim 1-positive + 1-negative control pair per invariant.

use taut_mir::{MirInst, MirValue, eval_mir_fn, lower_program_to_ssa_mir};
use taut_syntax::{expand_program, parse};
use taut_verify::{CheckConfig, check_program, check_program_with_config};

fn parse_expanded(src: &str) -> taut_syntax::Program {
    let mut prog = parse(src).unwrap_or_else(|e| panic!("parse failed: {}\n{}", e, src));
    taut_syntax::virtual_std::resolve_virtual_std_imports(&mut prog)
        .unwrap_or_else(|e| panic!("virtual std failed: {}\n{}", e, src));
    expand_program(&mut prog).unwrap_or_else(|e| panic!("expand failed: {:?}\n{}", e, src));
    prog
}

fn fn_has_trap(mir: &taut_mir::MirProgram, fn_name: &str) -> bool {
    let mf = mir
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .unwrap_or_else(|| panic!("MIR function `{}` not found", fn_name));
    mf.blocks
        .iter()
        .any(|bb| bb.insts.iter().any(|i| matches!(i, MirInst::Trap { .. })))
}

// -------------------------------------------------------------------------
// DEF-177: Law of Exclusivity (E0820) on receiver / earlier arg vs nested inout
// -------------------------------------------------------------------------

#[test]
fn def177_nested_inout_exclusivity_pos_and_neg() {
    let common = r#"
pub record Inner {
    xs List[Int]
}
impl Inner {
    pub fn bump(inout self, v Int) Int {
        self.xs.push(v)
        self.xs.len() - 1
    }
    pub fn get_at(self, idx Int) Int {
        if idx >= 0 && idx < self.xs.len() { self.xs[idx] } else { -1 }
    }
}
pub record Outer {
    inner Inner
    other Inner
}
impl Outer {
    pub fn mutate_root(inout self) Int {
        self.inner.bump(99)
    }
}
pub fn pair_read(a Inner, idx Int) Int {
    a.get_at(idx)
}
"#;

    // Negative 1: receiver `o.inner` vs nested `o.inner.bump(42)`
    let neg_same = format!(
        "{}\npub fn bad_same() Int {{\n    var o = Outer {{ inner = Inner {{ xs = [] }}, other = Inner {{ xs = [] }} }}\n    o.inner.get_at(o.inner.bump(42))\n}}\n",
        common
    );
    let rep_same = check_program(&parse_expanded(&neg_same));
    assert!(
        !rep_same.ok && rep_same.diagnostics.iter().any(|d| d.code == "E0820"),
        "DEF-177: `o.inner.get_at(o.inner.bump(42))` must fail with E0820, got: {:?}",
        rep_same.diagnostics
    );

    // Negative 2: receiver `o.inner` vs overlapping parent `o.mutate_root()`
    let neg_parent = format!(
        "{}\npub fn bad_parent() Int {{\n    var o = Outer {{ inner = Inner {{ xs = [] }}, other = Inner {{ xs = [] }} }}\n    o.inner.get_at(o.mutate_root())\n}}\n",
        common
    );
    let rep_parent = check_program(&parse_expanded(&neg_parent));
    assert!(
        !rep_parent.ok && rep_parent.diagnostics.iter().any(|d| d.code == "E0820"),
        "DEF-177: `o.inner.get_at(o.mutate_root())` must fail with E0820, got: {:?}",
        rep_parent.diagnostics
    );

    // Negative 3: earlier borrowed arg `o.inner` vs later nested `o.mutate_root()`
    let neg_arg = format!(
        "{}\npub fn bad_arg() Int {{\n    var o = Outer {{ inner = Inner {{ xs = [] }}, other = Inner {{ xs = [] }} }}\n    pair_read(o.inner, o.mutate_root())\n}}\n",
        common
    );
    let rep_arg = check_program(&parse_expanded(&neg_arg));
    assert!(
        !rep_arg.ok && rep_arg.diagnostics.iter().any(|d| d.code == "E0820"),
        "DEF-177: `pair_read(o.inner, o.mutate_root())` must fail with E0820, got: {:?}",
        rep_arg.diagnostics
    );

    // Positive: sequential `let idx = o.inner.bump(42); o.inner.get_at(idx)` + disjoint fields
    let pos = format!(
        "{}\npub fn good() Int {{\n    var o = Outer {{ inner = Inner {{ xs = [] }}, other = Inner {{ xs = [] }} }}\n    let idx = o.inner.bump(42)\n    let a = o.inner.get_at(idx)\n    let b = o.inner.get_at(o.other.bump(7))\n    a + b\n}}\n",
        common
    );
    let rep_pos = check_program(&parse_expanded(&pos));
    assert!(
        rep_pos.ok && rep_pos.diagnostics.is_empty(),
        "DEF-177: sequential and disjoint-field calls must pass cleanly, got: {:?}",
        rep_pos.diagnostics
    );
}

// -------------------------------------------------------------------------
// DEF-178: `if` / `match` branch refinement join soundness
// -------------------------------------------------------------------------

#[test]
fn def178_if_and_match_refinement_join_pos_and_neg() {
    // Negative control (soundness): mixing `Pow2Align` with unbounded `Int` MUST widen to `Int`,
    // emit zero `W0451`, and NOT fold away `if sz > 65535` in MIR!
    let src_mixed = r#"
pub alias Pow2Align = Int where self >= 1 && self <= 65535

pub fn compute_if(is_ref Bool, ptr_size Pow2Align, pt_size Int) Int {
    let sz = if is_ref {
        ptr_size
    } else if pt_size > 0 {
        pt_size
    } else {
        8
    }
    if sz > 65535 { 1 } else { 0 }
}

pub fn compute_match(tag Int, ptr_size Pow2Align, pt_size Int) Int {
    let sz = match tag {
        0 => ptr_size,
        1 => pt_size,
        _ => 8,
    }
    if sz > 65535 { 1 } else { 0 }
}
"#;
    let warn_cfg = CheckConfig {
        warn_redundant_checks: true,
        ..CheckConfig::default()
    };
    let prog_mixed = parse_expanded(src_mixed);
    let rep_mixed = check_program_with_config(&prog_mixed, warn_cfg.clone());
    assert!(
        rep_mixed.ok && rep_mixed.warnings.iter().all(|w| w.code != "W0451"),
        "DEF-178: mixed Pow2Align + Int branch join must NOT emit W0451, diags={:?}, warnings={:?}",
        rep_mixed.diagnostics,
        rep_mixed.warnings
    );
    assert!(
        rep_mixed.mir.hir.const_if_conds.is_empty(),
        "DEF-178: mixed Pow2Align + Int branch join must NOT fold `sz > 65535`, got {:?}",
        rep_mixed.mir.hir.const_if_conds
    );
    let mir_mixed = lower_program_to_ssa_mir(&prog_mixed, &rep_mixed.mir.to_mir_hints());
    let v_if = eval_mir_fn(
        &mir_mixed,
        "compute_if",
        &[MirValue::Bool(false), MirValue::Int(8), MirValue::Int(70000)],
    )
    .expect("eval compute_if");
    assert_eq!(v_if, MirValue::Int(1), "DEF-178: `sz = 70000 > 65535` must take true branch");
    let v_match = eval_mir_fn(
        &mir_mixed,
        "compute_match",
        &[MirValue::Int(1), MirValue::Int(8), MirValue::Int(70000)],
    )
    .expect("eval compute_match");
    assert_eq!(v_match, MirValue::Int(1), "DEF-178: match `sz = 70000 > 65535` must take true branch");

    // Positive control: identical `Pow2Align` on all arms STILL keeps `Pow2Align` (W0451 + fold)
    let src_same = r#"
pub alias Pow2Align = Int where self >= 1 && self <= 65535

pub fn compute_same(c Bool, a Pow2Align, b Pow2Align) Int {
    let sz = if c { a } else { b }
    if sz > 65535 { 1 } else { 0 }
}
"#;
    let rep_same = check_program_with_config(&parse_expanded(src_same), warn_cfg);
    assert!(
        rep_same.ok
            && rep_same.warnings.iter().any(|w| w.code == "W0451")
            && !rep_same.mir.hir.const_if_conds.is_empty(),
        "DEF-178: homogeneous Pow2Align branches must still keep Pow2Align (W0451 + fold), warnings={:?}, const_if_conds={:?}",
        rep_same.warnings,
        rep_same.mir.hir.const_if_conds
    );
}

// -------------------------------------------------------------------------
// DEF-179b: MIR CFG E0821 on `match call_returning_result_linear()`
// -------------------------------------------------------------------------

#[test]
fn def179b_linear_result_match_cfg_audit_pos_and_neg() {
    let common = r#"
import std.verify

@linear pub record Token {
    id Int
}

@verify.gate
pub fn make_res(ok Bool) Result[Token, Int] {
    if ok { Ok(Token { id = 1 }) } else { Err(403) }
}

pub fn consume(tok Token) Int {
    let Token { id } = tok
    id
}
"#;

    // Positive: `Err(_) => {}` and wildcard `_ => {}` after consuming `Ok(tok)`
    let pos = format!(
        "{}\npub fn good_err_wild(flag Bool) Int {{\n    match make_res(flag) {{\n        Ok(tok) => {{ discard consume(tok) }}\n        Err(_) => {{}}\n    }}\n    0\n}}\npub fn good_catchall(flag Bool) Int {{\n    match make_res(flag) {{\n        Ok(tok) => {{ discard consume(tok) }}\n        _ => {{}}\n    }}\n    0\n}}\n",
        common
    );
    let rep_pos = check_program(&parse_expanded(&pos));
    assert!(
        rep_pos.ok && rep_pos.diagnostics.is_empty(),
        "DEF-179b: matching `Ok(tok) => consume(tok)` with `Err(_) => {{}}` / `_ => {{}}` must pass, got: {:?}",
        rep_pos.diagnostics
    );

    // Negative 1: dropping `Ok(_)` linear payload MUST still fail with E0821
    let neg_ok_drop = format!(
        "{}\npub fn bad_drop_ok(flag Bool) Int {{\n    match make_res(flag) {{\n        Ok(_) => {{}}\n        Err(_) => {{}}\n    }}\n    0\n}}\n",
        common
    );
    let rep_neg1 = check_program(&parse_expanded(&neg_ok_drop));
    assert!(
        !rep_neg1.ok && rep_neg1.diagnostics.iter().any(|d| d.code == "E0821"),
        "DEF-179b: `Ok(_) => {{}}` dropping linear payload must fail with E0821, got: {:?}",
        rep_neg1.diagnostics
    );

    // Negative 2: `Err(_) => {}, _ => {}` leaks linear `Ok` on else edge -> MUST fail with E0821
    let neg_else_leak = format!(
        "{}\npub fn bad_else_ok(flag Bool) Int {{\n    match make_res(flag) {{\n        Err(_) => {{}}\n        _ => {{}}\n    }}\n    0\n}}\n",
        common
    );
    let rep_neg2 = check_program(&parse_expanded(&neg_else_leak));
    assert!(
        !rep_neg2.ok && rep_neg2.diagnostics.iter().any(|d| d.code == "E0821"),
        "DEF-179b: `Err(_) => {{}}, _ => {{}}` leaking linear Ok must fail with E0821, got: {:?}",
        rep_neg2.diagnostics
    );

    // Negative 3 (R1 soundness): nested alias inside `Result[Token, Option[TokAlias]]` MUST NOT
    // misclassify `Err` as non-linear — `Err(_) => {}` MUST still fail with E0821!
    let neg_nested_alias = format!(
        "{}\npub alias TokAlias = Token\n\n@verify.gate\npub fn make_res_alias(ok Bool) Result[Token, Option[TokAlias]] {{\n    if ok {{ Ok(Token {{ id = 1 }}) }} else {{ Err(Some(Token {{ id = 2 }})) }}\n}}\n\npub fn bad_nested_alias_err(flag Bool) Int {{\n    match make_res_alias(flag) {{\n        Ok(tok) => {{ discard consume(tok) }}\n        Err(_) => {{}}\n    }}\n    0\n}}\n",
        common
    );
    let rep_neg3 = check_program(&parse_expanded(&neg_nested_alias));
    assert!(
        !rep_neg3.ok && rep_neg3.diagnostics.iter().any(|d| d.code == "E0821"),
        "DEF-179b: `Result[Token, Option[TokAlias]]` with `Err(_) => {{}}` must fail with E0821, got: {:?}",
        rep_neg3.diagnostics
    );
}

// -------------------------------------------------------------------------
// DEF-180 & DEF-181: `const` wrapping casts & u32->i32 Windows exit-code wrap
// -------------------------------------------------------------------------

#[test]
fn def180_const_wrapping_and_def181_u32_to_i32_wrapping() {
    let src = r#"
const NEG_TAG Int = wrapping { (0xFFF8000000000000u64).as!(Int) }

pub fn get_neg_tag() Int {
    NEG_TAG
}

pub fn wrap_win_exit(code UInt32) Int {
    (wrapping { code.as!(Int32) }).as!(Int)
}

pub fn unchecked_win_exit(code UInt32) Int {
    (code.as!(Int32)).as!(Int)
}
"#;
    let prog = parse_expanded(src);
    let rep = check_program(&prog);
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "DEF-180/181 program must verify cleanly, got: {:?}",
        rep.diagnostics
    );
    let mir = lower_program_to_ssa_mir(&prog, &rep.mir.to_mir_hints());

    // DEF-180: const wrapping cast must NOT trap and must yield exact bit-reinterpreted i64
    assert!(
        !fn_has_trap(&mir, "get_neg_tag"),
        "DEF-180: `get_neg_tag` must not emit a cast trap"
    );
    let tag_v = eval_mir_fn(&mir, "get_neg_tag", &[]).expect("eval get_neg_tag");
    assert_eq!(tag_v, MirValue::Int(0xFFF8_0000_0000_0000u64 as i64));

    // DEF-181 positive: wrapped u32 -> i32 handles Win32 crash exit code 0xC000001D without trap
    assert!(
        !fn_has_trap(&mir, "wrap_win_exit"),
        "DEF-181: `wrap_win_exit` must not emit a cast trap"
    );
    let exit_v = eval_mir_fn(
        &mir,
        "wrap_win_exit",
        &[MirValue::Int(0xC000_001Du32 as i64)],
    )
    .expect("eval wrap_win_exit");
    assert_eq!(exit_v, MirValue::Int((0xC000_001Du32 as i32) as i64));

    // DEF-181 negative control: unwrapped u32 -> i32 STILL traps on 0xC000001D under D-08
    assert!(
        fn_has_trap(&mir, "unchecked_win_exit"),
        "DEF-181 negative: `unchecked_win_exit` must retain D-08 checked cast trap"
    );
    let trap_res = eval_mir_fn(
        &mir,
        "unchecked_win_exit",
        &[MirValue::Int(0xC000_001Du32 as i64)],
    );
    assert!(
        trap_res.is_err(),
        "DEF-181 negative: unwrapped `0xC000001Du32 as Int32` must trap at runtime, got {:?}",
        trap_res
    );
}
