use super::*;
use crate::{MirValue, eval_mir_fn, lower_program_to_mir, lower_program_to_mir_for_audit};
use taut_syntax::{expand_program, parse};

fn run_audit(src: &str) -> Vec<CfgAuditDiagnostic> {
    let mut prog = parse(src).expect("parse");
    expand_program(&mut prog).expect("expand");
    let spec = CfgAuditSpec::from_program(&prog);
    let mir = lower_program_to_mir_for_audit(&prog);
    audit_program_cfg(&mir, &spec)
}

#[test]
fn mir_cfg_linear_audit_detects_branch_leak_and_accepts_balanced_consumption() {
    let bad = r#"
@linear pub record Token { id Int }
pub fn consume(t Token) Int { t.id }
pub fn leaky(flag Bool) Int {
    let tok = Token { id = 1 }
    if flag {
        return consume(tok)
    }
    0
}
"#;
    let diags = run_audit(bad);
    assert!(
        diags.iter().any(|d| d.code == "E0821" && d.fn_name == "leaky"),
        "expected E0821 on leaky branch, got {:?}",
        diags
    );

    let good = r#"
@linear pub record Token { id Int }
pub fn consume(t Token) Int { t.id }
pub fn balanced(flag Bool) Int {
    let tok = Token { id = 1 }
    if flag {
        consume(tok)
    } else {
        consume(tok)
    }
}
"#;
    let ok_diags = run_audit(good);
    assert!(
        ok_diags.iter().all(|d| d.fn_name != "balanced"),
        "balanced linear consumption must produce 0 E0821 diagnostics, got {:?}",
        ok_diags
    );
}

#[test]
fn mir_cfg_totality_audit_rejects_unguarded_ghost_cycle_and_accepts_decreases() {
    let bad = r#"
pub ghost pure fn bad_ghost(n Int) Int {
    var i = n
    while i > 0 {
        i -= 1
    }
    i
}
"#;
    let diags = run_audit(bad);
    assert!(
        diags.iter().any(|d| d.code == "E0433" && d.fn_name == "bad_ghost"),
        "expected E0433 on unguarded ghost CFG cycle, got {:?}",
        diags
    );

    let good = r#"
pub ghost pure fn good_ghost(n Int) Int {
    var i = n
    while i > 0 decreases i {
        i -= 1
    }
    i
}
"#;
    let ok_diags = run_audit(good);
    assert!(
        ok_diags.iter().all(|d| d.fn_name != "good_ghost"),
        "decreases-guarded ghost loop must pass MIR CFG totality audit, got {:?}",
        ok_diags
    );
}

#[test]
fn mir_cfg_unsealed_escape_audit_rejects_call_inside_mutate() {
    let bad = r#"
pub record Pair { a Int, b Int } where a + b == 10
pub fn observe(p Pair) Int { p.a + p.b }
pub fn escape_unsealed(inout p Pair) Int {
    p.a = 3
    let bad = observe(p)
    p.b = 7
    bad
}
"#;
    let diags = run_audit(bad);
    assert!(
        diags.iter().any(|d| d.code == "E0412" && d.fn_name == "escape_unsealed"),
        "expected E0412 on unsealed record escape during multi-field mutation, got {:?}",
        diags
    );
}

#[test]
fn mir_native_u64_div_mod_shr_cmp_and_pure_local_closure_eval() {
    let src = r#"
pub pure fn test_u64_high_bit() Int {
    let hi UInt64 = wrapping { (-1).as(UInt64) }
    let half UInt64 = hi / (2.as(UInt64))
    let rem UInt64 = hi % (10.as(UInt64))
    let shifted UInt64 = hi >> (63.as(UInt64))
    var mut_u UInt64 = hi
    mut_u /= (2.as(UInt64))
    mut_u >>= (62.as(UInt64))
    let cmp_ok = hi > (0.as(UInt64)) && (0.as(UInt64)) < hi
    if cmp_ok && half == (9223372036854775807.as(UInt64)) && rem == (5.as(UInt64)) && shifted == (1.as(UInt64)) && mut_u == (1.as(UInt64)) {
        1
    } else {
        0
    }
}

pub pure fn test_pure_closure(x Int) Int {
    let bias = 10
    let add_bias = |v Int| v + bias
    add_bias(x) + (|z Int| z * 2)(x)
}
"#;
    let mut prog = parse(src).expect("parse");
    expand_program(&mut prog).expect("expand");
    let mir = lower_program_to_mir(&prog);
    for mf in &mir.functions {
        assert!(
            !mf.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(i, MirInst::Unsupported { .. }))),
            "unexpected MirInst::Unsupported in `{}`: {:?}",
            mf.name,
            mf.blocks
        );
    }
    assert_eq!(eval_mir_fn(&mir, "test_u64_high_bit", &[]).unwrap(), MirValue::Int(1));
    assert_eq!(
        eval_mir_fn(&mir, "test_pure_closure", &[MirValue::Int(5)]).unwrap(),
        MirValue::Int(25)
    );
}

#[test]
fn mir_cfg_linear_destructuring_r2_soundness_hardening() {
    // Finding #1: Generic record destructuring silently dropping linear field MUST fail E0821
    let f1_bad = r#"
@linear
pub record Tok {
    pub id Int
}
pub record Box[T] {
    pub value T
}
pub fn drop_generic(b Box[Tok]) Int {
    let Box { value = _ } = b
    0
}
"#;
    let d1 = run_audit(f1_bad);
    assert!(
        d1.iter().any(|d| d.code == "E0821" && d.fn_name == "drop_generic"),
        "Finding #1: generic destructuring dropping linear field must fail closed with E0821, got {:?}",
        d1
    );

    // Finding #2: Nested projected destructuring `let Inner { tok } = outer.inner` MUST fail E0821
    let f2_bad = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Inner {
    pub tok Tok
}
@linear
pub record Outer {
    pub inner Inner
}
pub fn consume_tok(t Tok) Int {
    let Tok { id } = t
    id
}
pub fn consume_outer(o Outer) Int {
    let Outer { inner } = o
    let Inner { tok } = inner
    consume_tok(tok)
}
pub fn double_consume_nested(o Outer) Int {
    let Inner { tok } = o.inner
    consume_tok(tok) + consume_outer(o)
}
"#;
    let d2 = run_audit(f2_bad);
    assert!(
        d2.iter().any(|d| d.code == "E0821" && d.fn_name == "double_consume_nested"),
        "Finding #2: nested projected destructuring must fail closed with E0821, got {:?}",
        d2
    );

    // Finding #3: Destructuring borrowed `inout` linear record MUST fail E0821
    let f3_bad = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Holder {
    pub tok Tok
}
pub fn steal_inout(inout h Holder) Int {
    let Holder { tok } = h
    let Tok { id } = tok
    id
}
"#;
    let d3 = run_audit(f3_bad);
    assert!(
        d3.iter().any(|d| d.code == "E0821" && d.fn_name == "steal_inout"),
        "Finding #3: destructuring inout borrowed linear record must fail with E0821, got {:?}",
        d3
    );

    // Finding #4: Destructuring MaybeLive linear record after partial branch consume MUST fail E0821
    let f4_bad = r#"
@linear
pub record Tok {
    pub id Int
}
pub fn consume_tok(t Tok) Int {
    let Tok { id } = t
    id
}
pub fn maybe_live_destr(flag Bool, t Tok) Int {
    if flag {
        discard consume_tok(t)
    }
    let Tok { id } = t
    id
}
"#;
    let d4 = run_audit(f4_bad);
    assert!(
        d4.iter().any(|d| d.code == "E0821" && d.fn_name == "maybe_live_destr"),
        "Finding #4: destructuring MaybeLive linear record must fail with E0821, got {:?}",
        d4
    );

    // R3 #5: Incomplete `LetRecord` destructuring followed by consuming `o` MUST fail immediately
    let r3_5_bad = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Outer {
    pub tok Tok
    pub count Int
}
pub fn consume_outer(o Outer) Int {
    let Outer { tok, count } = o
    let Tok { id } = tok
    id + count
}
pub fn incomplete_then_consume(o Outer) Int {
    let Outer { count, .. } = o
    count + consume_outer(o)
}
"#;
    let d5 = run_audit(r3_5_bad);
    assert!(
        d5.iter().any(|d| d.code == "E0821" && d.fn_name == "incomplete_then_consume"),
        "R3 #5: incomplete LetRecord followed by consuming outer must fail immediately with E0821, got {:?}",
        d5
    );

    // R3 #6: Intermediate `let tmp = o.inner` and `let tmp = h` MUST NOT bypass projected/borrow guards
    let r3_6_proj = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Inner {
    pub tok Tok
}
@linear
pub record Outer {
    pub inner Inner
}
pub fn consume_tok(t Tok) Int {
    let Tok { id } = t
    id
}
pub fn consume_outer(o Outer) Int {
    let Outer { inner } = o
    let Inner { tok } = inner
    consume_tok(tok)
}
pub fn bypass_proj_via_tmp(o Outer) Int {
    let tmp = o.inner
    let Inner { tok } = tmp
    consume_tok(tok) + consume_outer(o)
}
"#;
    let d6a = run_audit(r3_6_proj);
    assert!(
        d6a.iter().any(|d| d.code == "E0821" && d.fn_name == "bypass_proj_via_tmp"),
        "R3 #6: intermediate `let tmp = o.inner` must fail with E0821 in MIR CFG audit, got {:?}",
        d6a
    );

    let r3_6_borrow = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Holder {
    pub tok Tok
}
pub fn bypass_inout_via_tmp(inout h Holder) Int {
    let tmp = h
    let Holder { tok } = tmp
    let Tok { id } = tok
    id
}
"#;
    let d6b = run_audit(r3_6_borrow);
    assert!(
        d6b.iter().any(|d| d.code == "E0821" && d.fn_name == "bypass_inout_via_tmp"),
        "R3 #6: intermediate `let tmp = h` on inout linear param must fail with E0821 in MIR CFG audit, got {:?}",
        d6b
    );

    // R4 #3: Linear-returning call `let o = make_outer()` tracked Live -> incomplete destructure fails E0821
    let r4_3_bad = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Outer {
    pub tok Tok
    pub count Int
}
pub fn make_outer() Outer {
    Outer { tok = Tok { id = 1 }, count = 2 }
}
pub fn consume_outer(o Outer) Int {
    let Outer { tok, count } = o
    let Tok { id } = tok
    id + count
}
pub fn call_return_incomplete_destr() Int {
    let o = make_outer()
    let Outer { count, .. } = o
    count + consume_outer(o)
}
"#;
    let d_r4_3 = run_audit(r4_3_bad);
    assert!(
        d_r4_3
            .iter()
            .any(|d| d.code == "E0821" && d.fn_name == "call_return_incomplete_destr"),
        "R4 #3: linear-returning call stored in local must trigger E0821 on incomplete destructure, got {:?}",
        d_r4_3
    );

    // R4 #4: Consuming call `pass(o.inner)` / `pass(h)` must fail E0821 in MIR CFG audit too
    let r4_4_bad = r#"
@linear
pub record Tok {
    pub id Int
}
@linear
pub record Inner {
    pub tok Tok
}
@linear
pub record Outer {
    pub inner Inner
}
pub fn pass_inner(i Inner) Inner {
    i
}
pub fn consume_tok(t Tok) Int {
    let Tok { id } = t
    id
}
pub fn consume_outer(o Outer) Int {
    let Outer { inner } = o
    let Inner { tok } = inner
    consume_tok(tok)
}
pub fn bypass_proj_call(o Outer) Int {
    let tmp = pass_inner(o.inner)
    let Inner { tok } = tmp
    consume_tok(tok) + consume_outer(o)
}
pub fn bypass_inout_call(inout i Inner) Int {
    let tmp = pass_inner(i)
    let Inner { tok } = tmp
    consume_tok(tok)
}
"#;
    let d_r4_4 = run_audit(r4_4_bad);
    assert!(
        d_r4_4.iter().any(|d| d.code == "E0821" && d.fn_name == "bypass_proj_call"),
        "R4 #4: `pass_inner(o.inner)` must fail E0821 in MIR CFG audit, got {:?}",
        d_r4_4
    );
    assert!(
        d_r4_4.iter().any(|d| d.code == "E0821" && d.fn_name == "bypass_inout_call"),
        "R4 #4: `pass_inner(i)` on inout linear param must fail E0821 in MIR CFG audit, got {:?}",
        d_r4_4
    );
}

#[test]
fn mir_cfg_linear_ret_does_not_conflate_unrelated_alloc_methods() {
    let src = r#"
@linear
pub record WritableCodeMem {
    pub ptr Int
}
impl WritableCodeMem {
    pub fn alloc(sz Int) WritableCodeMem {
        WritableCodeMem { ptr = sz }
    }
    pub fn release(self) Int {
        let WritableCodeMem { ptr } = self
        ptr
    }
}
pub record ObjKind {
    pub tag Int
}
impl ObjKind {
    pub fn alloc(tag Int) ObjKind {
        ObjKind { tag = tag }
    }
}
pub record Arena {
    pub cursor Int
}
impl Arena {
    pub fn alloc(self, n Int) Int {
        self.cursor + n
    }
}
pub fn use_non_linear_allocs(a Arena) Int {
    let k = ObjKind.alloc(7)
    let x = a.alloc(k.tag)
    x
}
pub fn leak_linear_alloc() Int {
    let m = WritableCodeMem.alloc(64)
    0
}
"#;
    let diags = run_audit(src);
    assert!(
        diags.iter().all(|d| d.fn_name != "use_non_linear_allocs"),
        "non-linear ObjKind.alloc / Arena.alloc must NOT trigger false-positive E0821, got {:?}",
        diags
    );
    assert!(
        diags
            .iter()
            .any(|d| d.code == "E0821" && d.fn_name == "leak_linear_alloc"),
        "unconsumed WritableCodeMem.alloc must still fail closed with E0821, got {:?}",
        diags
    );
}

#[test]
fn mir_cfg_linear_audit_catches_any_substring_named_linear_record_and_self_ctor() {
    // Regression test for Codex R1 P1 #1:
    // A `@linear` type whose name contains `"Any"` (e.g. `AnyToken`) with a `Self`-returning
    // constructor MUST NOT be bypassed by a substring `t.contains("Any")` check.
    let src = r#"
@linear
pub record AnyToken {
    pub id Int
}
impl AnyToken {
    pub fn new() Self {
        AnyToken { id = 1 }
    }
    pub fn try_new() Option[Self] {
        Some(AnyToken { id = 2 })
    }
    pub fn consume(self) Int {
        let AnyToken { id } = self
        id
    }
}
pub fn leak_any_token() Int {
    AnyToken.new().id
}
pub fn leak_opt_any_token() Int {
    let opt = AnyToken.try_new()
    0
}
pub fn ok_any_token() Int {
    AnyToken.new().consume()
}
"#;
    let diags = run_audit(src);
    assert!(
        diags
            .iter()
            .any(|d| d.code == "E0821" && d.fn_name == "leak_any_token"),
        "leaked `AnyToken.new().id` MUST fail closed with E0821, got {:?}",
        diags
    );
    assert!(
        diags
            .iter()
            .any(|d| d.code == "E0821" && d.fn_name == "leak_opt_any_token"),
        "leaked `Option[Self]` from `AnyToken.try_new()` MUST fail closed with E0821, got {:?}",
        diags
    );
    assert!(
        diags.iter().all(|d| d.fn_name != "ok_any_token"),
        "properly consumed `AnyToken.new().consume()` must produce 0 E0821 diagnostics, got {:?}",
        diags
    );
}
