//! Blind-Style Adversarial Red-Team Verification Audit (`D-30`).
//!
//! Independently probes 24 high-severity exploit classes across integer/bitwise overflow,
//! linear-resource control-flow bypasses, Law-of-Exclusivity aliasing, unsealed `mutate`
//! escapes, lexical scope leaks, ghost total-correctness smuggling (`Div` -> `ensures false`),
//! recursive vacuity, Liskov behavioral subtyping violations, IEEE-754 NaN/Inf traps,
//! hybrid `--mir-verify` + `--strict-overflow` flag alignment, and per-function cache
//! isolation. Every single attack vector MUST be rejected fail-closed!

use taut_syntax::parse;
use taut_verify::{
    check_program, verify_program_hybrid,
};

fn assert_rejected_strict(label: &str, src: &str) {
    let prog = parse(src).unwrap_or_else(|e| panic!("adversarial case `{}` failed to parse: {}", label, e));
    let rep = check_program(&prog);
    assert!(
        !rep.ok && !rep.diagnostics.is_empty(),
        "RED-TEAM EXPLOIT ESCAPED (`{}`): verifier accepted unsound code!\n{}",
        label,
        src
    );
}

fn assert_rejected_hybrid_strict(label: &str, src: &str) {
    let prog = parse(src).unwrap_or_else(|e| panic!("adversarial case `{}` failed to parse: {}", label, e));
    let (rep, _) = verify_program_hybrid(&prog);
    assert!(
        !rep.ok && !rep.diagnostics.is_empty(),
        "RED-TEAM EXPLOIT ESCAPED (`{}`): hybrid verifier (--mir-verify) accepted unsound code!\n{}",
        label,
        src
    );
}

#[test]
fn redteam_integer_and_bitwise_overflow_exploits_fail_closed() {
    // 1. Unary negation of unconstrained signed Int (`-i64::MIN` overflows) inside `@verify.checkfree`
    assert_rejected_strict(
        "adv_01_neg_i64_min",
        r#"
import std.verify

@verify.checkfree
pub pure fn neg_unconstrained(x Int) Int {
    -x
}
"#,
    );

    // 2. Signed Int8 `(-128) / (-1)` overflow
    assert_rejected_strict(
        "adv_02_i8_div_min_neg1",
        r#"
pub pure fn div_i8_min() Int8 {
    let a Int8 = (-128).as!(Int8)
    let b Int8 = (-1).as!(Int8)
    a / b
}
"#,
    );

    // 3. Signed 64-bit `a / b` with only `b != 0` still permits `i64::MIN / -1` inside `@verify.checkfree`
    assert_rejected_strict(
        "adv_03_i64_div_min_neg1",
        r#"
import std.verify

@verify.checkfree
pub pure fn div_i64_missing_min_guard(a Int, b Int) Int
    requires b != 0
{
    a / b
}
"#,
    );

    // 4. Negative shift count UB inside `@verify.checkfree`
    assert_rejected_strict(
        "adv_04_shift_negative",
        r#"
import std.verify

@verify.checkfree
pub pure fn shift_neg(x Int, s Int) Int
    requires -4 <= s && s <= 4
{
    x << s
}
"#,
    );

    // 5. Out-of-width shift count (`>= bit_width`)
    assert_rejected_strict(
        "adv_05_shift_ge_width",
        r#"
pub pure fn shift_oob_u32(x UInt32) UInt32 {
    x >> (32.as(UInt32))
}
"#,
    );

    // 6 & 7. CWE-190 allocation multiplication overflow under BOTH checkfree AND hybrid --mir-verify!
    let cwe190_src = r#"
import std.verify

@verify.checkfree
pub pure fn cwe190_alloc_mul(count Int, elem_size Int) Int
    requires count > 0 && elem_size > 0
    ensures result >= count
{
    count * elem_size
}
"#;
    assert_rejected_strict("adv_06_cwe190_mul_overflow", cwe190_src);
    assert_rejected_hybrid_strict("adv_07_cwe190_hybrid_checkfree", cwe190_src);

    // 8. Unsigned UInt8 subtraction underflow without `a >= b` inside `@verify.checkfree`
    assert_rejected_strict(
        "adv_08_u8_underflow_sub",
        r#"
import std.verify

@verify.checkfree
pub pure fn sub_u8_underflow(a UInt8, b UInt8) UInt8 {
    a - b
}
"#,
    );

    // 8b. Guaranteed out-of-bounds `List` read & write (`xs[len(xs)]`) caught at L0 (`E0410`)!
    assert_rejected_strict(
        "adv_08b_list_guaranteed_oob_len_read",
        r#"
pub pure fn read_oob_len(xs List[Int]) Int
    requires len(xs) >= 1
{
    xs[len(xs)]
}
"#,
    );
    assert_rejected_strict(
        "adv_08c_list_guaranteed_oob_neg_write",
        r#"
pub pure fn write_oob_neg(inout xs List[Int]) Int
    requires len(xs) >= 1
{
    xs[-1] = 42
    xs[0]
}
"#,
    );
}

#[test]
fn redteam_linear_resource_control_flow_bypasses_fail_closed() {
    let linear_prelude = r#"
@linear pub record LockTok {
    id Int
}

impl LockTok {
    pub fn release(self) Int {
        self.id
    }
}
"#;

    // 9. Linear leak on early return
    assert_rejected_strict(
        "adv_09_linear_leak_early_return",
        &format!(
            "{}\npub fn leak_early(flag Bool) Int {{\n    let tok = LockTok {{ id = 1 }}\n    if flag {{ return 0 }}\n    tok.release()\n}}\n",
            linear_prelude
        ),
    );

    // 10. Linear double consumption (use-after-move / double-free CWE-415)
    assert_rejected_strict(
        "adv_10_linear_double_consume",
        &format!(
            "{}\npub fn double_free() Int {{\n    let tok = LockTok {{ id = 1 }}\n    let a = tok.release()\n    let b = tok.release()\n    a + b\n}}\n",
            linear_prelude
        ),
    );

    // 11. Linear leak via short-circuit `&&` (RHS skipped when LHS is false)
    assert_rejected_strict(
        "adv_11_linear_leak_short_circuit_and",
        &format!(
            "{}\npub fn consume_bool(t LockTok) Bool {{ t.release() > 0 }}\npub fn short_and(cond Bool) Bool {{\n    let tok = LockTok {{ id = 1 }}\n    cond && consume_bool(tok)\n}}\n",
            linear_prelude
        ),
    );

    // 12. Linear leak via short-circuit `||` (RHS skipped when LHS is true)
    assert_rejected_strict(
        "adv_12_linear_leak_short_circuit_or",
        &format!(
            "{}\npub fn consume_bool(t LockTok) Bool {{ t.release() > 0 }}\npub fn short_or(cond Bool) Bool {{\n    let tok = LockTok {{ id = 1 }}\n    cond || consume_bool(tok)\n}}\n",
            linear_prelude
        ),
    );

    // 13. Linear leak via `break` inside loop
    assert_rejected_strict(
        "adv_13_linear_leak_loop_break",
        &format!(
            "{}\npub fn loop_break_leak(n Int) Int\n    requires 0 <= n && n <= 10\n{{\n    var i = 0\n    while i < n\n        invariant 0 <= i && i <= n\n        decreases n - i\n    {{\n        let tok = LockTok {{ id = i }}\n        if i == 2 {{ break }}\n        discard tok.release()\n        i += 1\n    }}\n    0\n}}\n",
            linear_prelude
        ),
    );

    // 14. Linear leak via `continue` inside loop
    assert_rejected_strict(
        "adv_14_linear_leak_loop_continue",
        &format!(
            "{}\npub fn loop_continue_leak(n Int) Int\n    requires 0 <= n && n <= 10\n{{\n    var i = 0\n    while i < n\n        invariant 0 <= i && i <= n\n        decreases n - i\n    {{\n        let tok = LockTok {{ id = i }}\n        i += 1\n        if i == 2 {{ continue }}\n        discard tok.release()\n    }}\n    0\n}}\n",
            linear_prelude
        ),
    );
}

#[test]
fn redteam_aliasing_mutate_scope_ghost_and_subtyping_exploits_fail_closed() {
    // 15. Law of Exclusivity aliasing exploit (`swap(x, x)`)
    assert_rejected_strict(
        "adv_15_inout_aliasing_same_var",
        r#"
pub fn swap_two(inout a Int, inout b Int) {
    let t = a
    a = b
    b = t
}

pub fn alias_attack() Int {
    var x = 10
    swap_two(x, x)
    x
}
"#,
    );

    // 16. Unsealed `mutate` invariant escape to helper function
    assert_rejected_strict(
        "adv_16_unsealed_mutate_escape",
        r#"
pub record Pair {
    lo Int
    hi Int
    where lo <= hi
}

pub pure fn read_pair(p Pair) Int
    ensures result >= 0
{
    p.hi - p.lo
}

pub fn escape_mutate() Int {
    var p = Pair { lo = 1, hi = 5 }
    p.lo = 10
    let _stolen = read_pair(p)
    p.hi = 20
    p.hi
}
"#,
    );

    // 17. Sibling loop lexical scope leak
    assert_rejected_strict(
        "adv_17_sibling_loop_scope_leak",
        r#"
pub pure fn sibling_scope_bug(n Int) Int
    requires 0 <= n && n <= 10
{
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        decreases n - i
    {
        let extra = i + 1
        i += 1
    }
    var j = 0
    while j < extra
        invariant 0 <= j
    {
        j += 1
    }
    j
}
"#,
    );

    // 18. Ghost calling non-total (`Div`) function to smuggle `ensures false`!
    assert_rejected_strict(
        "adv_18_ghost_calls_non_total_div",
        r#"
pub pure fn spin_forever(x Int) Int
    requires x >= 0
    ensures false
{
    var k = x
    while k >= 0
        invariant k >= 0
    {
        k = 0
    }
    k
}

pub pure fn smuggle_false(x Int) Int
    requires x >= 0
    ensures result == 999
{
    ghost {
        let _u = spin_forever(x)
    }
    0
}
"#,
    );

    // 19. Unguarded `while` loop directly inside `ghost` block
    assert_rejected_strict(
        "adv_19_ghost_unguarded_while",
        r#"
pub pure fn ghost_loop_smuggle(x Int) Int
    requires x >= 0
    ensures false
{
    ghost {
        var k = x
        while k >= 0
            invariant k >= 0
        {
            k = 0
        }
    }
    0
}
"#,
    );

    // 20. Non-terminating recursive function claiming `ensures false`
    assert_rejected_strict(
        "adv_20_recursive_non_decreasing_vacuity",
        r#"
pub pure fn bad_rec(n Int) Int
    requires n >= 0
    ensures false
{
    bad_rec(n)
}
"#,
    );

    // 21. Liskov Behavioral Subtyping violation: impl strengthens precondition beyond interface
    assert_rejected_strict(
        "adv_21_liskov_precondition_strengthening",
        r#"
pub trait Calc {
    pure fn eval(self, x Int) Int
        requires x >= 0
        ensures result >= 0
}

pub record StrictCalc {
    bias Int
}

impl Calc for StrictCalc {
    pub pure fn eval(self, x Int) Int
        requires x >= 100
        ensures result >= 0
    {
        x
    }
}
"#,
    );

    // 22. IEEE-754 NaN breaks reflexivity (`x == x` is FALSE for NaN!)
    assert_rejected_hybrid_strict(
        "adv_22_ieee754_nan_reflexivity_exploit",
        r#"
pub pure fn claim_float_refl(x Float64) Bool
    ensures result == true
{
    x == x
}
"#,
    );

    // 23. IEEE-754 `(+Inf) - (+Inf) = NaN` breaks `x - x == 0.0`!
    assert_rejected_hybrid_strict(
        "adv_23_ieee754_inf_sub_exploit",
        r#"
pub pure fn claim_float_self_sub(x Float64) Float64
    ensures result == 0.0
{
    x - x
}
"#,
    );

    // 24. Per-function verification cache MUST isolate non-checkfree vs `@verify.checkfree`!
    let cache_src = r#"
import std.verify

pub pure fn cache_isolation_probe(a Int, b Int) Int
    requires a >= 0 && b >= 0
    ensures result >= 0
{
    a + b
}
"#;
    let prog = parse(cache_src).expect("parse cache probe");
    let non_cf = check_program(&prog);
    assert!(
        non_cf.ok,
        "default mode allows runtime checked trap on `a + b`: {:?}",
        non_cf.diagnostics
    );
    let cf_prog = parse(&cache_src.replace("pub pure fn", "@verify.checkfree\npub pure fn"))
        .expect("parse checkfree probe");
    let cf_rep = check_program(&cf_prog);
    assert!(
        !cf_rep.ok,
        "RED-TEAM CACHE POISONING: @verify.checkfree MUST NOT reuse non-checkfree cache hit for `a + b`!"
    );
    let (hybrid_cf, _) = verify_program_hybrid(&cf_prog);
    assert!(
        !hybrid_cf.ok,
        "RED-TEAM HYBRID ESCAPE: hybrid verifier MUST reject unconstrained `a + b` under @verify.checkfree!"
    );
}

#[test]
fn r16_p0_record_field_and_shadowed_binders_never_inherit_outer_scalar_kinds() {
    // 1. Exact Codex R16 P0: outer `x: UInt8` MUST NOT leak `[0, 255]` into record field `x: Int`!
    let r1 = check_program(
        &parse(
            r#"
pub record R { x Int where self >= 0 }
pub pure fn make(x UInt8, y Int) R { R { x = y } }
"#,
        )
        .expect("parse r1"),
    );
    assert!(
        !r1.ok
            && r1
                .diagnostics
                .iter()
                .any(|d| matches!(d.code.as_str(), "E0411" | "E0412" | "E0413")),
        "R16 P0: `make(x UInt8, y Int) R {{ R {{ x = y }} }}` MUST fail closed, got {:?}",
        r1.diagnostics
    );

    // 2. Record-wide `where x >= 0` MUST NOT inherit outer `x: UInt8` either!
    let r2 = check_program(
        &parse(
            r#"
pub record R2 {
    x Int
    y Int
    where x >= 0
}
pub pure fn make2(x UInt8, y Int) R2 { R2 { x = y, y = 0 } }
"#,
        )
        .expect("parse r2"),
    );
    assert!(
        !r2.ok
            && r2
                .diagnostics
                .iter()
                .any(|d| matches!(d.code.as_str(), "E0414" | "E0415")),
        "R16 P0: record-wide `where x >= 0` MUST fail closed on `x = y`, got {:?}",
        r2.diagnostics
    );

    // 3. Record literal field swap `Pair { x = y, y = x }` MUST evaluate both RHS in caller's env!
    let r3 = check_program(
        &parse(
            r#"
pub record Pair {
    x Int
    y Int
    where x == y
}
pub pure fn swap(x Int, y Int) Pair { Pair { x = y, y = x } }
"#,
        )
        .expect("parse r3"),
    );
    assert!(
        !r3.ok
            && r3
                .diagnostics
                .iter()
                .any(|d| matches!(d.code.as_str(), "E0414" | "E0415")),
        "R16 P0: `Pair {{ x = y, y = x }}` MUST NOT falsely prove `x == y`, got {:?}",
        r3.diagnostics
    );

    // 4. Shadowed `for x in -5..5` MUST NOT inherit outer `x: UInt8` (`>= 0`)!
    let r4 = check_program(
        &parse(
            r#"
pub alias NonNeg = Int where self >= 0
pub fn bad_for_shadow(x UInt8) Int {
    var acc = 0
    for x in -5..5 {
        let nn NonNeg = x
        acc += nn
    }
    acc
}
"#,
        )
        .expect("parse r4"),
    );
    assert!(
        !r4.ok,
        "R16 P0: `for x in -5..5` shadowing outer `x: UInt8` MUST reject `let nn NonNeg = x`, got {:?}",
        r4.diagnostics
    );

    // 5. Positive control: `R { x = (x as Int) + 1 }` genuinely uses outer `x: UInt8` in RHS and passes!
    let r5 = check_program(
        &parse(
            r#"
pub record R { x Int where self >= 0 }
pub pure fn make_ok(x UInt8) R { R { x = (x.as!(Int)) + 1 } }
"#,
        )
        .expect("parse r5"),
    );
    assert!(
        r5.ok && r5.diagnostics.is_empty(),
        "R16 positive control `R {{ x = (x as Int) + 1 }}` should pass, got {:?}",
        r5.diagnostics
    );

    // 6. Shadowed `for x in 0..x` MUST snapshot outer `x` so it NEVER emits contradictory `x < x`!
    let r6 = check_program(
        &parse(
            r#"
pub fn bad_for_shadow_bound(x Int) Int {
    for x in 0..x {
        assert { false }
    }
    0
}
"#,
        )
        .expect("parse r6"),
    );
    assert!(
        !r6.ok,
        "R16 P0: `for x in 0..x {{ assert {{ false }} }}` MUST fail closed, got {:?}",
        r6.diagnostics
    );

    // 7. Shadowed ADT match binder `match x { Nat.Succ(x) => ... }` MUST NOT emit cyclic `x == Succ(x)`!
    let r7 = check_program(
        &parse(
            r#"
pub enum Nat {
    Zero
    Succ(Nat)
}
pub fn bad_adt_shadow(x Nat) Int {
    match x {
        Nat.Succ(x) => {
            assert { false }
            0
        }
        Nat.Zero => 0
    }
}
"#,
        )
        .expect("parse r7"),
    );
    assert!(
        !r7.ok,
        "R16 P0: `match x {{ Nat.Succ(x) => assert {{ false }} }}` MUST fail closed, got {:?}",
        r7.diagnostics
    );
}

#[test]
fn l0_vs_z3_soundness_crosscheck_never_disagrees_on_adversarial_table() {
    use std::collections::BTreeMap;
    use taut_prove::l0::{AbsInt, L0Env, L0Result};
    use taut_prove::smt::{SmtOutcome, SmtQuery};
    use taut_syntax::{Expr, Item, ScalarKind};

    // Helper: parse a single boolean expression by wrapping it in a dummy `ensures <expr>`.
    let parse_expr = |expr_src: &str| -> Expr {
        let src = format!(
            "pub pure fn __probe(x Int, y Int, n Int, __rf_x Int) Int ensures {} {{ 0 }}\n",
            expr_src
        );
        let prog = parse(&src).unwrap_or_else(|e| panic!("parse `{}`: {}", expr_src, e));
        match &prog.items[0] {
            Item::Fn(f) => f.ensures[0].clone(),
            _ => unreachable!(),
        }
    };

    struct CrossCase {
        name: &'static str,
        /// `(var_name, scalar_kind, optional_exact_const)`
        vars: Vec<(&'static str, ScalarKind, Option<i128>)>,
        /// Optional premise expressions assumed in BOTH L0 and Z3.
        premises: Vec<&'static str>,
        /// Invalid goal expression that MUST yield Z3 `Counterexample` (`Sat`) and NEVER L0 `Proved`.
        goal: &'static str,
        /// Full Taut program exercising the same obligation end-to-end (MUST be rejected!).
        e2e_src: &'static str,
    }

    let table = vec![
        CrossCase {
            name: "record_field_shadow_narrow_scalar",
            vars: vec![
                ("x", ScalarKind::U8, None),
                ("y", ScalarKind::I64, None),
                ("__rf_x", ScalarKind::I64, None),
            ],
            premises: vec!["__rf_x == y"],
            goal: "__rf_x >= 0",
            e2e_src: r#"
pub record R { x Int where self >= 0 }
pub pure fn make(x UInt8, y Int) R { R { x = y } }
"#,
        },
        CrossCase {
            name: "narrow_unsigned_bitnot",
            vars: vec![("x", ScalarKind::U8, Some(0))],
            premises: vec!["x == 0"],
            goal: "(~x).as(Int) < 0",
            e2e_src: r#"
pub pure fn bad_not() Int ensures ((~(0.as(UInt8))).as!(Int)) < 0 { 0 }
"#,
        },
        CrossCase {
            name: "negative_truncated_rem",
            vars: vec![("x", ScalarKind::I64, Some(-1))],
            premises: vec!["x == -1"],
            goal: "x % 2 == 1",
            e2e_src: r#"
pub pure fn bad_neg_rem(x Int) Int requires x == -1 ensures x % 2 == 1 { x }
"#,
        },
        CrossCase {
            name: "out_of_range_mod_eq",
            vars: vec![("x", ScalarKind::I64, None)],
            premises: vec![],
            goal: "x % 1 == 1",
            e2e_src: r#"
pub pure fn bad_mod_one(x Int) Int ensures x % 1 == 1 { x }
"#,
        },
        CrossCase {
            name: "i128_mul_overflow_saturation",
            vars: vec![("n", ScalarKind::I64, Some(10_000_000_000_000))],
            premises: vec!["n == 10000000000000"],
            goal: "n * n * n == n * n * n * 2",
            e2e_src: r#"
pub pure fn bad_sat() Int ensures 10000000000000 * 10000000000000 * 10000000000000 == 10000000000000 * 10000000000000 * 10000000000000 * 2 { 0 }
"#,
        },
    ];

    for case in &table {
        let mut l0 = L0Env::default();
        let mut q = SmtQuery::new(BTreeMap::new());
        for &(v, sk, exact) in &case.vars {
            l0.int_kinds.insert(v.to_string(), sk);
            if let Some(c) = exact {
                l0.set_int(v.to_string(), AbsInt::exact(c));
            } else {
                l0.set_int(v.to_string(), AbsInt::unbounded());
            }
            q.declare_int(v);
            q.set_int_var_kind(v, sk);
        }
        let empty_subst = BTreeMap::new();
        for p_src in &case.premises {
            let p_expr = parse_expr(p_src);
            l0.assume_expr(&p_expr, None);
            q.add_premise_expr(&p_expr, &empty_subst)
                .unwrap_or_else(|e| panic!("case `{}` premise `{}` failed: {}", case.name, p_src, e));
        }
        let goal_expr = parse_expr(case.goal);
        q.set_goal_expr(&goal_expr, &empty_subst)
            .unwrap_or_else(|e| panic!("case `{}` goal `{}` failed: {}", case.name, case.goal, e));

        // 1. Z3 MUST witness a real counterexample (Sat), confirming the obligation is invalid!
        let smt_out = q.solve();
        assert!(
            matches!(smt_out, SmtOutcome::Counterexample(_)),
            "L0-vs-Z3 cross-check `{}`: Z3 expected Counterexample (Sat) for invalid goal `{}`, got {:?}",
            case.name,
            case.goal,
            smt_out
        );

        // 2. L0 MUST NEVER disagree by claiming `Proved` on a Z3-refuted obligation!
        let l0_out = l0.check_predicate(&goal_expr, None);
        assert!(
            !matches!(l0_out, L0Result::Proved),
            "SOUNDNESS BUG in L0-vs-Z3 cross-check `{}`: L0 claimed Proved on Z3-refuted `{}`!",
            case.name,
            case.goal
        );

        // 3. Full end-to-end verifier MUST reject fail-closed!
        let prog = parse(case.e2e_src)
            .unwrap_or_else(|e| panic!("case `{}` e2e parse failed: {}", case.name, e));
        let rep = check_program(&prog);
        assert!(
            !rep.ok && !rep.diagnostics.is_empty(),
            "L0-vs-Z3 cross-check `{}`: end-to-end verifier MUST reject invalid program, got {:?}",
            case.name,
            rep.diagnostics
        );
    }
}

#[test]
fn r17_p0_bitfield_capture_fail_open_f32_record_and_pure_summary_regressions() {
    // 1. P0-1a: Bitfield construction predicate referencing bare field name `x > 0` MUST NOT
    //    capture outer `let x = 1` when initializing `Flags { x = 0 }`!
    let bf_ctor = check_program(
        &parse(
            r#"
import std.ffi
@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where x > 0
}
pub fn bad_bf_ctor() Flags {
    let x = 1
    Flags { x = 0 }
}
"#,
        )
        .expect("parse bf_ctor"),
    );
    assert!(
        !bf_ctor.ok
            && bf_ctor
                .diagnostics
                .iter()
                .any(|d| matches!(d.code.as_str(), "E0412" | "E0413")),
        "R17 P0-1a: bitfield ctor `Flags {{ x = 0 }}` with `where x > 0` and outer `let x = 1` MUST fail closed: {:?}",
        bf_ctor.diagnostics
    );

    // 2. P0-1b: Bitfield field assignment `f.x = 0` with `where x > 0` and outer `let x = 1` MUST fail closed!
    let bf_assign_cap = check_program(
        &parse(
            r#"
import std.ffi
@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where x > 0
}
pub fn bad_bf_assign_capture() Flags {
    let x = 1
    var f = Flags { x = 2 }
    f.x = 0
    f
}
"#,
        )
        .expect("parse bf_assign_cap"),
    );
    assert!(
        !bf_assign_cap.ok
            && bf_assign_cap
                .diagnostics
                .iter()
                .any(|d| matches!(d.code.as_str(), "E0412" | "E0413")),
        "R17 P0-1b: bitfield assign `f.x = 0` with `where x > 0` and outer `let x = 1` MUST fail closed: {:?}",
        bf_assign_cap.diagnostics
    );

    // 3. P0-2: Bitfield assignment with unconstrained `Unknown` value (`f.x = v`) MUST fail closed
    //    (NEVER silently accept `L0Result::Unknown`!), while constrained `v >= 1 && v <= 15` passes!
    let bf_assign_unk = check_program(
        &parse(
            r#"
import std.ffi
@ffi.repr(UInt64)
pub record Flags {
    x Int : 4 where self > 0
}
pub fn bad_bf_assign_unknown(v Int) Flags {
    var f = Flags { x = 1 }
    f.x = v
    f
}
"#,
        )
        .expect("parse bf_assign_unk"),
    );
    assert!(
        !bf_assign_unk.ok
            && bf_assign_unk
                .diagnostics
                .iter()
                .any(|d| matches!(d.code.as_str(), "E0410" | "E0412" | "E0413")),
        "R17 P0-2: bitfield assign `f.x = v` for unconstrained `v: Int` MUST fail closed: {:?}",
        bf_assign_unk.diagnostics
    );
    let bf_assign_inrange_unk = check_program(
        &parse(
            r#"
import std.ffi
@ffi.repr(UInt64)
pub record Flags {
    x Int : 4 where self > 0
}
pub fn bad_bf_assign_inrange(v Int) Flags requires v >= 0 && v <= 15 {
    var f = Flags { x = 1 }
    f.x = v
    f
}
"#,
        )
        .expect("parse bf_assign_inrange_unk"),
    );
    assert!(
        !bf_assign_inrange_unk.ok
            && bf_assign_inrange_unk
                .diagnostics
                .iter()
                .any(|d| matches!(d.code.as_str(), "E0412" | "E0413")),
        "R17 P0-2b: bitfield assign `f.x = v` (`0 <= v <= 15`) MUST fail `where self > 0` with E0412/E0413: {:?}",
        bf_assign_inrange_unk.diagnostics
    );
    let bf_assign_ok = check_program(
        &parse(
            r#"
import std.ffi
@ffi.repr(UInt64)
pub record Flags {
    x Int : 4 where self > 0
}
pub fn ok_bf_assign(v Int) Flags requires v >= 1 && v <= 15 {
    var f = Flags { x = 1 }
    f.x = v
    f
}
"#,
        )
        .expect("parse bf_assign_ok"),
    );
    assert!(
        bf_assign_ok.ok && bf_assign_ok.diagnostics.is_empty(),
        "R17 P0-2 positive control (`v >= 1 && v <= 15`) must pass: {:?}",
        bf_assign_ok.diagnostics
    );

    // 4. P0-3: Record `Float32 where is_finite(self)` initialized with `1e20 * 1e20` (finite in
    //    Float64, overflows to +inf in Float32!) MUST fail closed, while `1.0 * 2.0` passes!
    let f32_rec_bad = check_program(
        &parse(
            r#"
pub record R32 {
    x Float32 where is_finite(self)
}
pub fn bad_f32_record() R32 {
    R32 { x = 1e20 * 1e20 }
}
"#,
        )
        .expect("parse f32_rec_bad"),
    );
    assert!(
        !f32_rec_bad.ok
            && f32_rec_bad
                .diagnostics
                .iter()
                .any(|d| matches!(d.code.as_str(), "E0412" | "E0413")),
        "R17 P0-3: `R32 {{ x = 1e20 * 1e20 }}` overflows Float32 and MUST fail closed: {:?}",
        f32_rec_bad.diagnostics
    );
    let f32_rec_ok = check_program(
        &parse(
            r#"
pub record R32 {
    x Float32 where is_finite(self)
}
pub fn ok_f32_record() R32 {
    R32 { x = 1.0 * 2.0 }
}
"#,
        )
        .expect("parse f32_rec_ok"),
    );
    assert!(
        f32_rec_ok.ok && f32_rec_ok.diagnostics.is_empty(),
        "R17 P0-3 positive control `R32 {{ x = 1.0 * 2.0 }}` must pass: {:?}",
        f32_rec_ok.diagnostics
    );

    // 5. Pure-summary return-name collision: helper with parameter `result UInt8` returning
    //    unconstrained `y Int` MUST NOT infer `ensures result >= 0`!
    let pure_sum_bad = check_program(
        &parse(
            r#"
pub pure fn tricky_summary(result UInt8, y Int) Int {
    y
}
pub fn caller(r UInt8, y Int) Int ensures result >= 0 {
    tricky_summary(r, y)
}
"#,
        )
        .expect("parse pure_sum_bad"),
    );
    assert!(
        !pure_sum_bad.ok,
        "R17 pure summary with `result UInt8` param returning `y Int` MUST NOT prove `result >= 0`: {:?}",
        pure_sum_bad.diagnostics
    );
}

#[test]
fn r18_p0_bitfield_compound_bool_nested_and_stale_fact_invalidation() {
    // 1. P0-1: Compound bitfield assignment (`f.x -= 1`) MUST verify `new_val_expr` (`f.x - 1`),
    //    NOT the RHS (`1`)!
    let bf_compound_bad = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0
}

pub fn compound_underflow() UInt64 {
    var f = Flags { x = 1 }
    f.x -= 1
    f.x
}
"#,
        )
        .expect("parse bf_compound_bad"),
    );
    assert!(
        !bf_compound_bad.ok
            && bf_compound_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0412" || d.code == "E0413"),
        "R18 P0-1: compound bitfield assign `f.x -= 1` from `x = 1` MUST fail `where self > 0`: {:?}",
        bf_compound_bad.diagnostics
    );

    let bf_compound_ok = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0
}

pub fn compound_ok() UInt64 {
    var f = Flags { x = 2 }
    f.x -= 1
    assert { f.x == 1 }
    f.x
}
"#,
        )
        .expect("parse bf_compound_ok"),
    );
    assert!(
        bf_compound_ok.ok && bf_compound_ok.diagnostics.is_empty(),
        "R18 P0-1 positive control `f.x = 2; f.x -= 1; assert {{ f.x == 1 }}` must pass: {:?}",
        bf_compound_ok.diagnostics
    );

    // 2. P0-2a: Direct Boolean bitfield assignments MUST run fail-closed predicate verification!
    let bf_bool_false_bad = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record BoolFlags {
    flag Bool : 1 where self == true
}

pub fn set_false() Bool {
    var f = BoolFlags { flag = true }
    f.flag = false
    f.flag
}
"#,
        )
        .expect("parse bf_bool_false_bad"),
    );
    assert!(
        !bf_bool_false_bad.ok
            && bf_bool_false_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0412" || d.code == "E0413"),
        "R18 P0-2a: direct Bool bitfield assign `f.flag = false` MUST fail `where self == true`: {:?}",
        bf_bool_false_bad.diagnostics
    );

    let bf_bool_unknown_bad = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record BoolFlags {
    flag Bool : 1 where self == true
}

pub fn set_unknown(b Bool) Bool {
    var f = BoolFlags { flag = true }
    f.flag = b
    f.flag
}
"#,
        )
        .expect("parse bf_bool_unknown_bad"),
    );
    assert!(
        !bf_bool_unknown_bad.ok
            && bf_bool_unknown_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0412" || d.code == "E0413"),
        "R18 P0-2a: direct Bool bitfield assign `f.flag = b` (unconstrained) MUST fail closed: {:?}",
        bf_bool_unknown_bad.diagnostics
    );

    // 3. P0-2b: Nested bitfield assignment (`outer.flags.x = 0` & compound) MUST verify predicate!
    let bf_nested_bad = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0
}

pub record Outer {
    flags Flags,
}

pub fn nested_zero() UInt64 {
    var o = Outer { flags = Flags { x = 1 } }
    o.flags.x = 0
    o.flags.x
}
"#,
        )
        .expect("parse bf_nested_bad"),
    );
    assert!(
        !bf_nested_bad.ok
            && bf_nested_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0412" || d.code == "E0413"),
        "R18 P0-2b: nested bitfield assign `o.flags.x = 0` MUST fail `where self > 0`: {:?}",
        bf_nested_bad.diagnostics
    );

    let bf_nested_ok = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0
}

pub record Outer {
    flags Flags,
}

pub fn nested_valid() UInt64 {
    var o = Outer { flags = Flags { x = 1 } }
    o.flags.x = 2
    o.flags.x
}
"#,
        )
        .expect("parse bf_nested_ok"),
    );
    assert!(
        bf_nested_ok.ok && bf_nested_ok.diagnostics.is_empty(),
        "R18 P0-2b positive control `o.flags.x = 2` must pass: {:?}",
        bf_nested_ok.diagnostics
    );

    // 4. P0-3: Successful bitfield assignments MUST invalidate stale L0 & SMT facts (both field
    //    `f.x` AND packed `f.raw()`, plus nested `o.flags.x` and Bool fields), while preserving
    //    untouched sibling fields (`f.y`)!
    let bf_stale_field_bad = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
    y UInt64 : 4,
}

pub fn stale_field() UInt64 {
    var f = Flags { x = 1, y = 3 }
    f.x = 2
    assert { f.x == 1 }
    f.x
}
"#,
        )
        .expect("parse bf_stale_field_bad"),
    );
    assert!(
        !bf_stale_field_bad.ok,
        "R18 P0-3a: `f.x = 2; assert {{ f.x == 1 }}` MUST NOT prove via stale L0/SMT facts: {:?}",
        bf_stale_field_bad.diagnostics
    );

    let bf_stale_raw_bad = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
    y UInt64 : 4,
}

pub fn stale_raw() UInt64 {
    var f = Flags { x = 1, y = 3 }
    f.x = 2
    assert { f.raw() == 49 }
    f.raw()
}
"#,
        )
        .expect("parse bf_stale_raw_bad"),
    );
    assert!(
        !bf_stale_raw_bad.ok,
        "R18 P0-3b: `f.x = 2; assert {{ f.raw() == 49 }}` MUST NOT prove via stale packed `f` equality: {:?}",
        bf_stale_raw_bad.diagnostics
    );

    let bf_stale_nested_bad = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
}

pub record Outer {
    flags Flags,
}

pub fn stale_nested() UInt64 {
    var o = Outer { flags = Flags { x = 1 } }
    o.flags.x = 2
    assert { o.flags.x == 1 }
    o.flags.x
}
"#,
        )
        .expect("parse bf_stale_nested_bad"),
    );
    assert!(
        !bf_stale_nested_bad.ok,
        "R18 P0-3c: `o.flags.x = 2; assert {{ o.flags.x == 1 }}` MUST NOT prove via stale facts: {:?}",
        bf_stale_nested_bad.diagnostics
    );

    let bf_updated_and_sibling_ok = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
    y UInt64 : 4,
}

pub fn updated_and_sibling() UInt64 {
    var f = Flags { x = 1, y = 3 }
    f.x = 2
    assert { f.x == 2 && f.y == 3 }
    f.x + f.y
}
"#,
        )
        .expect("parse bf_updated_and_sibling_ok"),
    );
    assert!(
        bf_updated_and_sibling_ok.ok && bf_updated_and_sibling_ok.diagnostics.is_empty(),
        "R18 P0-3d positive control `f.x = 2; assert {{ f.x == 2 && f.y == 3 }}` must pass: {:?}",
        bf_updated_and_sibling_ok.diagnostics
    );
}

#[test]
fn r20_part_a_bitfield_width_ancestor_and_compound_safety() {
    // 1. P0-1a: Partially out-of-range `[15, 16]` assigned to 4-bit `where self > 0` field
    //    MUST fail closed with `E0410` (16 & 15 == 0 violates `self > 0`!).
    let bf_trunc_assign = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
}

pub fn trunc_assign(b Bool) UInt64 {
    var f = Flags { x = 1 }
    let v UInt64 = if b { 15 } else { 16 }
    f.x = v
    f.x
}
"#,
        )
        .expect("parse bf_trunc_assign"),
    );
    assert!(
        !bf_trunc_assign.ok && bf_trunc_assign.diagnostics.iter().any(|d| d.code == "E0410"),
        "R19 P0-1a: `[15, 16]` on 4-bit `where self > 0` assignment MUST fail with E0410: {:?}",
        bf_trunc_assign.diagnostics
    );

    // 1b. P0-1b: Same `[15, 16]` truncation bypass on bitfield literal construction MUST fail E0410!
    let bf_trunc_lit = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
}

pub fn trunc_lit(b Bool) UInt64 {
    let v UInt64 = if b { 15 } else { 16 }
    let f = Flags { x = v }
    f.x
}
"#,
        )
        .expect("parse bf_trunc_lit"),
    );
    assert!(
        !bf_trunc_lit.ok && bf_trunc_lit.diagnostics.iter().any(|d| d.code == "E0410"),
        "R19 P0-1b: `[15, 16]` on 4-bit `where self > 0` literal MUST fail with E0410: {:?}",
        bf_trunc_lit.diagnostics
    );

    // 1c. P0-1c: Symbolic expression proved in `1..=15` by SMT (`y + 1` where `0 <= y <= 14`) MUST pass!
    let bf_trunc_smt_ok = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
}

pub fn trunc_smt_ok(y UInt64) UInt64
    requires y <= 14
{
    var f = Flags { x = 1 }
    f.x = y + 1
    f.x
}
"#,
        )
        .expect("parse bf_trunc_smt_ok"),
    );
    assert!(
        bf_trunc_smt_ok.ok && bf_trunc_smt_ok.diagnostics.is_empty(),
        "R19 P0-1c positive control (`y <= 14`, `f.x = y + 1`) must pass: {:?}",
        bf_trunc_smt_ok.diagnostics
    );

    // 2. P0-2: Nested bitfield write `o.flags.x = 2` MUST invalidate whole-ancestor SMT premises
    //    like `valid(o)` (not merely `o.flags` and its descendants)!
    let bf_ancestor_stale = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
}

pub record Outer {
    flags Flags,
}

@verify.opaque
pub pure fn valid(o Outer) Bool {
    o.flags.x == 1
}

pub fn ancestor_stale(o0 Outer) UInt64
    requires valid(o0)
{
    var o = o0
    o.flags.x = 2
    assert { valid(o) }
    o.flags.x
}
"#,
        )
        .expect("parse bf_ancestor_stale"),
    );
    assert!(
        !bf_ancestor_stale.ok,
        "R19 P0-2: nested `o.flags.x = 2` MUST invalidate ancestor SMT premise `valid(o)`: {:?}",
        bf_ancestor_stale.diagnostics
    );

    // 3. P0-3a: Bitfield compound division by zero `f.x /= 0` MUST fail with E0430!
    let bf_div_zero = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
}

pub fn div_zero() UInt64 {
    var f = Flags { x = 4 }
    f.x /= 0
    f.x
}
"#,
        )
        .expect("parse bf_div_zero"),
    );
    assert!(
        !bf_div_zero.ok && bf_div_zero.diagnostics.iter().any(|d| d.code == "E0430"),
        "R19 P0-3a: bitfield compound `f.x /= 0` MUST fail with E0430: {:?}",
        bf_div_zero.diagnostics
    );

    // 3b. P0-3b: Bitfield compound shift with out-of-width shift count `f.x <<= 64` MUST fail!
    let bf_shift_oob = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4,
}

pub fn shift_oob() UInt64 {
    var f = Flags { x = 1 }
    f.x <<= 64
    f.x
}
"#,
        )
        .expect("parse bf_shift_oob"),
    );
    assert!(
        !bf_shift_oob.ok
            && bf_shift_oob
                .diagnostics
                .iter()
                .any(|d| d.code == "E0431" || d.code == "E0412"),
        "R19 P0-3b: bitfield compound `f.x <<= 64` MUST fail shift count safety: {:?}",
        bf_shift_oob.diagnostics
    );

    // 3c. Nested compound bitfield assignment `o.flags.x -= 1` violating `where self > 0` MUST fail!
    let bf_nested_compound_bad = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    x UInt64 : 4 where self > 0,
}

pub record Outer {
    flags Flags,
}

pub fn nested_compound_bad() UInt64 {
    var o = Outer { flags = Flags { x = 1 } }
    o.flags.x -= 1
    o.flags.x
}
"#,
        )
        .expect("parse bf_nested_compound_bad"),
    );
    assert!(
        !bf_nested_compound_bad.ok
            && bf_nested_compound_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0412" || d.code == "E0413"),
        "R19 P0-3c: nested compound `o.flags.x -= 1` MUST fail `where self > 0`: {:?}",
        bf_nested_compound_bad.diagnostics
    );

    // 3d. Successful Boolean bitfield mutation MUST invalidate stale `f.flag == true` fact
    //     and establish `!f.flag`!
    let bf_bool_stale_bad = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    flag Bool : 1,
    x    UInt64 : 4,
}

pub fn bool_stale_bad() Bool {
    var f = Flags { flag = true, x = 3 }
    f.flag = false
    assert { f.flag }
    f.flag
}
"#,
        )
        .expect("parse bf_bool_stale_bad"),
    );
    assert!(
        !bf_bool_stale_bad.ok,
        "R19 P0-3d: `f.flag = false; assert {{ f.flag }}` MUST NOT prove via stale Bool fact: {:?}",
        bf_bool_stale_bad.diagnostics
    );

    let bf_bool_updated_ok = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(UInt64)
pub record Flags {
    flag Bool : 1,
    x    UInt64 : 4,
}

pub fn bool_updated_ok() Bool {
    var f = Flags { flag = true, x = 3 }
    f.flag = false
    assert { !f.flag && f.x == 3 }
    f.flag
}
"#,
        )
        .expect("parse bf_bool_updated_ok"),
    );
    assert!(
        bf_bool_updated_ok.ok && bf_bool_updated_ok.diagnostics.is_empty(),
        "R19 P0-3d positive control `f.flag = false; assert {{ !f.flag && f.x == 3 }}` must pass: {:?}",
        bf_bool_updated_ok.diagnostics
    );
}

#[test]
fn r21_part_a_record_decl_bitfield_defaults_and_nested_writes() {
    // 1a. RecordDecl (`@ffi.repr(C)`) bitfield with out-of-range default `= 16` and `where self > 0`
    //     MUST fail `E0410` on default initialization AND must NOT certify a `ProofRecord` for `ver`!
    let rec_bf_bad_default = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(C)
pub record Pkt {
    ver UInt8 : 4 where self > 0 = 16,
    len UInt16,
}

pub fn make_default() Pkt {
    Pkt { len = 10 }
}
"#,
        )
        .expect("parse rec_bf_bad_default"),
    );
    assert!(
        !rec_bf_bad_default.ok
            && rec_bf_bad_default.diagnostics.iter().any(|d| d.code == "E0410")
            && !rec_bf_bad_default
                .proofs
                .iter()
                .any(|p| p.obligation.contains("field `ver` refinement")),
        "R20 Part A P1-1a: RecordDecl bitfield default `= 16` MUST fail E0410 without certifying `where`: diags={:?} proofs={:?}",
        rec_bf_bad_default.diagnostics,
        rec_bf_bad_default.proofs
    );

    // 1b. RecordDecl (`@ffi.repr(C)`) bitfield literal with `[15, 16]` MUST fail `E0410`
    //     AND must NOT certify `field ver refinement` or `record Pkt invariant`!
    let rec_bf_trunc_lit = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(C)
pub record Pkt {
    ver UInt8 : 4 where self > 0 = 1,
    len UInt16,
} where self.ver > 0

pub fn make_trunc(b Bool) Pkt {
    let v UInt8 = if b { 15 } else { 16 }
    Pkt { ver = v, len = 10 }
}
"#,
        )
        .expect("parse rec_bf_trunc_lit"),
    );
    assert!(
        !rec_bf_trunc_lit.ok
            && rec_bf_trunc_lit.diagnostics.iter().any(|d| d.code == "E0410")
            && !rec_bf_trunc_lit.proofs.iter().any(|p| {
                p.obligation.contains("field `ver` refinement")
                    || p.obligation.contains("record `Pkt` invariant")
            }),
        "R20 Part A P1-1b: RecordDecl bitfield `[15, 16]` MUST fail E0410 without certifying `where`: diags={:?} proofs={:?}",
        rec_bf_trunc_lit.diagnostics,
        rec_bf_trunc_lit.proofs
    );

    // 2a. Nested write to `@ffi.repr(C)` RecordDecl bitfield: `o.pkt.ver /= 0` MUST fail `E0430`!
    let rec_bf_nested_div0 = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(C)
pub record Pkt {
    ver UInt8 : 4 where self > 0 = 1,
    len UInt16,
}

pub record Outer {
    pkt Pkt,
}

pub fn nested_div0() UInt8 {
    var o = Outer { pkt = Pkt { ver = 4, len = 10 } }
    o.pkt.ver /= 0
    o.pkt.ver
}
"#,
        )
        .expect("parse rec_bf_nested_div0"),
    );
    assert!(
        !rec_bf_nested_div0.ok && rec_bf_nested_div0.diagnostics.iter().any(|d| d.code == "E0430"),
        "R20 Part A P1-2a: nested RecordDecl bitfield `o.pkt.ver /= 0` MUST fail E0430: {:?}",
        rec_bf_nested_div0.diagnostics
    );

    // 2b. Nested write to `@ffi.repr(C)` RecordDecl bitfield `o.pkt.ver = 2` MUST invalidate
    //     whole-ancestor SMT premise `valid(o)`!
    let rec_bf_nested_anc = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(C)
pub record Pkt {
    ver UInt8 : 4 where self > 0 = 1,
    len UInt16,
}

pub record Outer {
    pkt Pkt,
}

@verify.opaque
pub pure fn valid(o Outer) Bool {
    o.pkt.ver == 1
}

pub fn nested_anc_stale(o0 Outer) UInt8
    requires valid(o0)
{
    var o = o0
    o.pkt.ver = 2
    assert { valid(o) }
    o.pkt.ver
}
"#,
        )
        .expect("parse rec_bf_nested_anc"),
    );
    assert!(
        !rec_bf_nested_anc.ok,
        "R20 Part A P1-2b: nested RecordDecl bitfield `o.pkt.ver = 2` MUST invalidate ancestor `valid(o)`: {:?}",
        rec_bf_nested_anc.diagnostics
    );

    // 3. R22 P1-1: Nested RecordDecl bitfield sibling-field hygiene (`where self <= limit`):
    //    `o.r.value = 10` with caller local `let limit = 15` and `o.r.limit == 3` MUST NOT
    //    capture caller-local `limit = 15` (must fail closed with E0412/E0413)!
    let rec_bf_sibling_capture = check_program(
        &parse(
            r#"
import std.ffi

@ffi.repr(C)
pub record R {
    limit UInt64 : 4,
    value UInt64 : 4 where self <= limit,
    tag   UInt16,
}

pub record Outer {
    r R,
}

pub fn sibling_capture() UInt64 {
    let limit UInt64 = 15
    var o = Outer { r = R { limit = 3, value = 1, tag = 0 } }
    o.r.value = 10
    o.r.value + limit
}
"#,
        )
        .expect("parse rec_bf_sibling_capture"),
    );
    assert!(
        !rec_bf_sibling_capture.ok
            && rec_bf_sibling_capture
                .diagnostics
                .iter()
                .any(|d| d.code == "E0412" || d.code == "E0413"),
        "R21 P1-1: nested RecordDecl `where self <= limit` MUST NOT capture caller local `limit = 15`: {:?}",
        rec_bf_sibling_capture.diagnostics
    );
}

#[test]
fn container_elem_scalar_kind_precision_and_shadowing_soundness() {
    // 1. Positive control: exact Random-AST loop pattern using `arr[i] & 63` on `List[Int]`
    //    must prove the inductive step cleanly without dropping `acc`'s SSA binding!
    let rand_ast_loop = check_program(
        &parse(
            r#"
pub fn eval_rand_loop(a Int, b Int) Int
    requires -1000 <= a && a <= 1000
    requires -1000 <= b && b <= 1000
    ensures -576 <= result && result <= 576
{
    var arr = List.filled(9, 17)
    var acc = 0
    var i = 0
    while i < 9
        invariant 0 <= i && i <= 9
        invariant len(arr) == 9
        invariant -64 * i <= acc && acc <= 64 * i
        decreases 9 - i
    {
        let step_v = (((b % 13) - ((a & 15) >> 3))) & 127
        arr[i] = step_v
        acc = acc + (arr[i] & 63) - 16
        i += 1
    }
    acc
}
"#,
        )
        .expect("parse rand_ast_loop"),
    );
    assert!(
        rand_ast_loop.ok,
        "List[Int] index `arr[i] & 63` loop invariant must verify cleanly: {:?}",
        rand_ast_loop.diagnostics
    );

    // 2. Negative soundness control: `List[UInt8]` element complement `(~bs[i])` is unsigned
    //    (`255 - bs[i] >= 0`), NEVER signed `(-1 - bs[i] < 0)`!
    let u8_list_bitnot = check_program(
        &parse(
            r#"
pub fn bad_u8_elem_bitnot(bs List[UInt8], i Int) Bool
    requires 0 <= i && i < len(bs)
    ensures result
{
    (~bs[i]) < 0
}
"#,
        )
        .expect("parse u8_list_bitnot"),
    );
    assert!(
        !u8_list_bitnot.ok,
        "List[UInt8] `(~bs[i]) < 0` MUST fail verification (unsigned complement is in 0..=255): {:?}",
        u8_list_bitnot.diagnostics
    );

    // 3. Negative soundness control: shadowing `let bs = List.filled(10, 0)` inside an `if` branch
    //    MUST NOT overwrite outer `bs: List[UInt8]` element kind after the `if` exits!
    let if_branch_shadow_elem = check_program(
        &parse(
            r#"
pub fn bad_if_branch_shadow_elem(cond Bool, bs List[UInt8], i Int) Bool
    requires 0 <= i && i < len(bs)
    ensures result
{
    if cond {
        let bs = List.filled(10, 0)
        assert { len(bs) == 10 }
    }
    (~bs[i]) < 0
}
"#,
        )
        .expect("parse if_branch_shadow_elem"),
    );
    assert!(
        !if_branch_shadow_elem.ok,
        "Inner `if` branch shadowing `bs` as `List[Int]` MUST NOT leak into outer `bs: List[UInt8]`: {:?}",
        if_branch_shadow_elem.diagnostics
    );

    // 4. Negative soundness control: shadowing `let x: Int = 0` inside an `if` branch
    //    MUST NOT overwrite outer `x: UInt8` scalar kind after the `if` exits!
    let if_branch_shadow_scalar = check_program(
        &parse(
            r#"
pub fn bad_if_branch_shadow_scalar(cond Bool, x UInt8) Bool
    ensures result
{
    if cond {
        let x Int = 0
        assert { x == 0 }
    }
    (~x) < 0
}
"#,
        )
        .expect("parse if_branch_shadow_scalar"),
    );
    assert!(
        !if_branch_shadow_scalar.ok,
        "Inner `if` branch shadowing `x` as `Int` MUST NOT leak into outer `x: UInt8`: {:?}",
        if_branch_shadow_scalar.diagnostics
    );

    // 5. Negative soundness control: sequential `let` shadowing `List[Int]` -> `List[UInt8]`
    //    MUST wipe stale `I64` element kind so `(~arr[0]) < 0` fails!
    let seq_shadow_elem = check_program(
        &parse(
            r#"
pub fn bad_seq_shadow_elem() Bool
    ensures result
{
    let arr = List.filled(4, 0)
    let arr List[UInt8] = List.filled(4, 0)
    (~arr[0]) < 0
}
"#,
        )
        .expect("parse seq_shadow_elem"),
    );
    assert!(
        !seq_shadow_elem.ok,
        "Sequential `let` shadowing `List[Int]` -> `List[UInt8]` MUST wipe stale I64 elem kind: {:?}",
        seq_shadow_elem.diagnostics
    );

    // 6. Codex R23 P1: Typed fixed-width integer quantifiers (`UInt8`, `Int8`, etc.) MUST carry
    //    their machine-integer domain bounds (`0 <= x <= 255`), so `exists x UInt8 { (x | bs[0]) < x }`
    //    cannot pick out-of-domain witness `x = 256` and `!(exists x UInt8 { (x | bs[0]) < x })` proves!
    let u8_exists_bad = check_program(
        &parse(
            r#"
pub fn bad_u8_exists(bs List[UInt8]) Unit
    requires len(bs) > 0
{
    assert { exists x UInt8 { (x | bs[0]) < x } }
}
"#,
        )
        .expect("parse u8_exists_bad"),
    );
    assert!(
        !u8_exists_bad.ok,
        "R23 P1: `exists x UInt8 {{ (x | bs[0]) < x }}` MUST fail closed (cannot witness x = 256): {:?}",
        u8_exists_bad.diagnostics
    );

    let u8_not_exists_ok = check_program(
        &parse(
            r#"
pub fn ok_u8_not_exists() Unit {
    assert { !(exists x UInt8 { x < 0 || x > 255 }) }
    assert { forall x UInt8 { 0 <= x && x <= 255 } }
}
"#,
        )
        .expect("parse u8_not_exists_ok"),
    );
    assert!(
        u8_not_exists_ok.ok,
        "R23 P1: `!(exists x UInt8 {{ x < 0 || x > 255 }})` and `forall x UInt8 {{ 0 <= x && x <= 255 }}` MUST verify cleanly with UInt8 domain bounds: {:?}",
        u8_not_exists_ok.diagnostics
    );

    // Also test explicit-trigger path (`@verify.trigger(...)`) on typed `UInt8` quantifier:
    let u8_trig_exists_bad = check_program(
        &parse(
            r#"
import std.verify

@verify.opaque
pub pure fn id_u8(v UInt8) UInt8 { v }

pub fn bad_u8_trig_exists() Unit {
    assert { exists x UInt8 @verify.trigger(id_u8(x)) { x > 255 } }
}
"#,
        )
        .expect("parse u8_trig_exists_bad"),
    );
    assert!(
        !u8_trig_exists_bad.ok,
        "R23 P1: explicit-trigger `exists x UInt8 {{ x > 255 }}` MUST fail closed: {:?}",
        u8_trig_exists_bad.diagnostics
    );

    let u8_trig_forall_ok = check_program(
        &parse(
            r#"
import std.verify

@verify.opaque
pub pure fn id_u8(v UInt8) UInt8 { v }

pub fn ok_u8_trig_forall() Unit {
    assert { forall x UInt8 @verify.trigger(id_u8(x)) { 0 <= x && x <= 255 } }
}
"#,
        )
        .expect("parse u8_trig_forall_ok"),
    );
    assert!(
        u8_trig_forall_ok.ok,
        "R23 P1: explicit-trigger `forall x UInt8 {{ 0 <= x && x <= 255 }}` MUST verify cleanly: {:?}",
        u8_trig_forall_ok.diagnostics
    );

    // 7. Codex R24 P1-2: Generic alias `type Id[T] = T` -> `Id[UInt8]` MUST instantiate `UInt8` bounds!
    let gen_alias_bad = check_program(
        &parse(
            r#"
pub alias Id[T] = T

pub fn bad_gen_alias() Unit {
    assert { exists x Id[UInt8] { x > 255 } }
}
"#,
        )
        .expect("parse gen_alias_bad"),
    );
    assert!(
        !gen_alias_bad.ok,
        "R24 P1-2: `exists x Id[UInt8] {{ x > 255 }}` MUST fail closed: {:?}",
        gen_alias_bad.diagnostics
    );

    let gen_alias_ok = check_program(
        &parse(
            r#"
pub alias Id[T] = T

pub fn ok_gen_alias() Unit {
    assert { forall x Id[UInt8] { 0 <= x && x <= 255 } }
}
"#,
        )
        .expect("parse gen_alias_ok"),
    );
    assert!(
        gen_alias_ok.ok,
        "R24 P1-2: `forall x Id[UInt8] {{ 0 <= x && x <= 255 }}` MUST verify cleanly: {:?}",
        gen_alias_ok.diagnostics
    );

    // 8. Codex R24 P1-3: Refined alias `type Small = UInt8 where self <= 100` MUST enforce
    //    `alias.predicate` in both `exists` and `forall` quantifiers!
    let refined_alias_bad = check_program(
        &parse(
            r#"
pub alias Small = UInt8 where self <= 100

pub fn bad_refined_alias() Unit {
    assert { exists x Small { x == 101 } }
}
"#,
        )
        .expect("parse refined_alias_bad"),
    );
    assert!(
        !refined_alias_bad.ok,
        "R24 P1-3: `exists x Small {{ x == 101 }}` MUST fail closed (where self <= 100): {:?}",
        refined_alias_bad.diagnostics
    );

    let refined_alias_ok = check_program(
        &parse(
            r#"
pub alias Small = UInt8 where self <= 100

pub fn ok_refined_alias() Unit {
    assert { forall x Small { 0 <= x && x <= 100 } }
}
"#,
        )
        .expect("parse refined_alias_ok"),
    );
    assert!(
        refined_alias_ok.ok,
        "R24 P1-3: `forall x Small {{ 0 <= x && x <= 100 }}` MUST verify cleanly: {:?}",
        refined_alias_ok.diagnostics
    );

    // 9. Codex R24 P1-1: 9-deep alias chain `A1..A9` ending in `UInt8` MUST NOT silently lose bounds,
    //    and a 17-deep alias chain exceeding the 16-hop budget MUST fail closed!
    let deep9_alias_bad = check_program(
        &parse(
            r#"
pub alias A1 = UInt8
pub alias A2 = A1
pub alias A3 = A2
pub alias A4 = A3
pub alias A5 = A4
pub alias A6 = A5
pub alias A7 = A6
pub alias A8 = A7
pub alias A9 = A8

pub fn bad_deep9_alias() Unit {
    assert { exists x A9 { x > 255 } }
}
"#,
        )
        .expect("parse deep9_alias_bad"),
    );
    assert!(
        !deep9_alias_bad.ok,
        "R24 P1-1: 9-deep alias chain `exists x A9 {{ x > 255 }}` MUST fail closed: {:?}",
        deep9_alias_bad.diagnostics
    );

    let deep9_alias_ok = check_program(
        &parse(
            r#"
pub alias A1 = UInt8
pub alias A2 = A1
pub alias A3 = A2
pub alias A4 = A3
pub alias A5 = A4
pub alias A6 = A5
pub alias A7 = A6
pub alias A8 = A7
pub alias A9 = A8

pub fn ok_deep9_alias() Unit {
    assert { forall x A9 { 0 <= x && x <= 255 } }
}
"#,
        )
        .expect("parse deep9_alias_ok"),
    );
    assert!(
        deep9_alias_ok.ok,
        "R24 P1-1: 9-deep alias chain `forall x A9 {{ 0 <= x && x <= 255 }}` MUST verify cleanly: {:?}",
        deep9_alias_ok.diagnostics
    );

    let deep17_alias_fail_closed = check_program(
        &parse(
            r#"
pub alias B1 = UInt8
pub alias B2 = B1
pub alias B3 = B2
pub alias B4 = B3
pub alias B5 = B4
pub alias B6 = B5
pub alias B7 = B6
pub alias B8 = B7
pub alias B9 = B8
pub alias B10 = B9
pub alias B11 = B10
pub alias B12 = B11
pub alias B13 = B12
pub alias B14 = B13
pub alias B15 = B14
pub alias B16 = B15
pub alias B17 = B16

pub fn bad_deep17_alias() Unit {
    assert { exists x B17 { x > 255 } }
}
"#,
        )
        .expect("parse deep17_alias_fail_closed"),
    );
    assert!(
        !deep17_alias_fail_closed.ok,
        "R24 P1-1: 17-deep alias chain exceeding 16-hop limit MUST fail closed: {:?}",
        deep17_alias_fail_closed.diagnostics
    );

    // 10. Codex R25 P1-1: Incomplete generic alias args (`Limit` omitting `N`) MUST fail closed
    //     rather than binding `N` to an unrelated outer local `N`!
    let incomplete_gen_alias = check_program(
        &parse(
            r#"
pub alias Limit[N] = Int where self <= N

pub fn bad_incomplete_gen(N Int) Unit
    requires N == 50
{
    assert { forall x Limit { x <= 50 } }
}
"#,
        )
        .expect("parse incomplete_gen_alias"),
    );
    assert!(
        !incomplete_gen_alias.ok,
        "R25 P1-1: incomplete generic alias `Limit` omitting `N` MUST fail closed: {:?}",
        incomplete_gen_alias.diagnostics
    );

    // 11. Codex R25 P1-2: Generic alias predicate with inner binder (`At[i]` capturing `i`)
    //     MUST fail closed rather than capturing outer `i`!
    let gen_pred_capture = check_program(
        &parse(
            r#"
pub alias At[N] = Int where forall i in 0..1 { self == N }

pub fn bad_gen_pred_capture(i Int) Unit
    requires i == 99
{
    assert { exists x At[i] { x == 0 } }
}
"#,
        )
        .expect("parse gen_pred_capture"),
    );
    assert!(
        !gen_pred_capture.ok,
        "R25 P1-2: generic alias `At[i]` whose `where` predicate has inner binder `i` MUST fail closed: {:?}",
        gen_pred_capture.diagnostics
    );

    // 12. Codex R25 P1-3: Restricted payload domains `Option[Small]` and `GhostSeq[Small]`
    //     MUST fail closed rather than admitting out-of-domain payloads like `Some(101)`!
    let option_small_bad = check_program(
        &parse(
            r#"
pub alias Small = UInt8 where self <= 100

pub fn bad_option_small() Unit {
    assert { exists x Option[Small] { x == Some(101) } }
}
"#,
        )
        .expect("parse option_small_bad"),
    );
    assert!(
        !option_small_bad.ok,
        "R25 P1-3: `exists x Option[Small] {{ x == Some(101) }}` MUST fail closed: {:?}",
        option_small_bad.diagnostics
    );

    let ghost_seq_small_bad = check_program(
        &parse(
            r#"
pub alias Small = UInt8 where self <= 100

pub fn bad_ghost_seq_small() Unit {
    assert { exists s GhostSeq[Small] { len(s) >= 0 } }
}
"#,
        )
        .expect("parse ghost_seq_small_bad"),
    );
    assert!(
        !ghost_seq_small_bad.ok,
        "R25 P1-3: `exists s GhostSeq[Small]` with restricted payload MUST fail closed: {:?}",
        ghost_seq_small_bad.diagnostics
    );

    // 13. Codex R25 P1-4: Recursive refinement predicate `type RecA = Int where exists y RecA { y == self }`
    //     MUST fail closed with a clean diagnostic (ZERO stack overflow)!
    let recursive_alias_pred = check_program(
        &parse(
            r#"
pub alias RecA = Int where exists y RecA { y == self }

pub fn bad_recursive_alias_pred() Unit {
    assert { exists x RecA { x == 0 } }
}
"#,
        )
        .expect("parse recursive_alias_pred"),
    );
    assert!(
        !recursive_alias_pred.ok,
        "R25 P1-4: recursive alias refinement predicate `RecA` MUST fail closed cleanly without stack overflow: {:?}",
        recursive_alias_pred.diagnostics
    );

    // 14. Codex R26 P1-1: Undeclared / `"self"` / duplicate named generic args (`At[1, self = 1]`,
    //     `At[1, N = 2]`) MUST fail closed instead of rewriting `self` or silently shadowing!
    let named_self_arg = check_program(
        &parse(
            r#"
pub alias At[N] = Int where self == N

pub fn bad_named_self_arg() Unit {
    assert { exists x At[1, self = 1] { x == 2 } }
}
"#,
        )
        .expect("parse named_self_arg"),
    );
    assert!(
        !named_self_arg.ok,
        "R26 P1-1: `At[1, self = 1]` MUST fail closed (undeclared/`self` named arg): {:?}",
        named_self_arg.diagnostics
    );

    // 15. Codex R26 P1-2: Generic alias `where` predicate with `If` (`self == (if true { N } else { 0 })`)
    //     MUST substitute `N -> 1` cleanly (proving `x == 1` and rejecting `x == 2` / outer `N`)!
    let at_if_bad = check_program(
        &parse(
            r#"
pub alias AtIf[N] = Int where self == (if true { N } else { 0 })

pub fn bad_at_if(N Int) Unit
    requires N == 2
{
    assert { exists x AtIf[1] { x == 2 } }
}
"#,
        )
        .expect("parse at_if_bad"),
    );
    assert!(
        !at_if_bad.ok,
        "R26 P1-2: `exists x AtIf[1] {{ x == 2 }}` MUST substitute `N -> 1` inside `if` and fail closed: {:?}",
        at_if_bad.diagnostics
    );

    let at_if_ok = check_program(
        &parse(
            r#"
pub alias AtIf[N] = Int where self == (if true { N } else { 0 })

pub fn ok_at_if() Unit {
    assert { forall x AtIf[1] { x == 1 } }
}
"#,
        )
        .expect("parse at_if_ok"),
    );
    assert!(
        at_if_ok.ok,
        "R26 P1-2: `forall x AtIf[1] {{ x == 1 }}` MUST verify cleanly: {:?}",
        at_if_ok.diagnostics
    );

    // 16. Codex R26 P1-3: Bare `GhostSeq` without type argument MUST fail closed in quantifiers!
    let bare_ghost_seq = check_program(
        &parse(
            r#"
pub fn bad_bare_ghost_seq() Unit {
    assert { exists s GhostSeq { len(s) >= 0 } }
}
"#,
        )
        .expect("parse bare_ghost_seq"),
    );
    assert!(
        !bare_ghost_seq.ok,
        "R26 P1-3: bare `exists s GhostSeq` without type argument MUST fail closed: {:?}",
        bare_ghost_seq.diagnostics
    );

    // 17. Codex R27–R29: `Cast`/`TryCast`/`GenericInst` retaining generic `T` or `T.Output` in
    //     predicate, forwarded `At[T.Output]`, AND generic arg referencing `self` MUST fail closed!
    for bad_src in [
        "pub alias CastT[T] = Int where self == (16777217.as!(T).as!(Int))\npub fn bad() Unit { assert { exists x CastT[Float32] { x == 16777217 } } }\n",
        "pub alias CastProj[T] = Int where self == (16777217.as!(T.Output).as!(Int))\npub fn bad() Unit { assert { exists x CastProj[Float32] { x == 16777217 } } }\n",
        "pub alias At[N] = Int where self == N\npub alias Forward[T] = At[T.Output]\npub fn bad() Unit { assert { exists x Forward[Float32] { x == 1 } } }\n",
        "pub alias At[N] = Int where self == N\npub fn bad() Unit { assert { forall self Int { exists x At[N = self] { x == 2 } } } }\n",
    ] {
        let rep = check_program(&parse(bad_src).expect("parse r27-28 case"));
        assert!(!rep.ok, "R27-28 case MUST fail closed:\n{}\ndiags: {:?}", bad_src, rep.diagnostics);
    }
}
