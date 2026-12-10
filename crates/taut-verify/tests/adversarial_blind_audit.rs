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
    check_program, check_program_strict_overflow, verify_program_hybrid_with_options,
};

fn assert_rejected_strict(label: &str, src: &str) {
    let prog = parse(src).unwrap_or_else(|e| panic!("adversarial case `{}` failed to parse: {}", label, e));
    let rep = check_program_strict_overflow(&prog);
    assert!(
        !rep.ok && !rep.diagnostics.is_empty(),
        "RED-TEAM EXPLOIT ESCAPED (`{}`): verifier accepted unsound code under --strict-overflow!\n{}",
        label,
        src
    );
}

fn assert_rejected_hybrid_strict(label: &str, src: &str) {
    let prog = parse(src).unwrap_or_else(|e| panic!("adversarial case `{}` failed to parse: {}", label, e));
    let (rep, _) = verify_program_hybrid_with_options(&prog, true);
    assert!(
        !rep.ok && !rep.diagnostics.is_empty(),
        "RED-TEAM EXPLOIT ESCAPED (`{}`): hybrid verifier (--mir-verify + --strict-overflow) accepted unsound code!\n{}",
        label,
        src
    );
}

#[test]
fn redteam_integer_and_bitwise_overflow_exploits_fail_closed() {
    // 1. Unary negation of unconstrained signed Int (`-i64::MIN` overflows)
    assert_rejected_strict(
        "adv_01_neg_i64_min",
        r#"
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
    let a Int8 = -128 as Int8
    let b Int8 = -1 as Int8
    a / b
}
"#,
    );

    // 3. Signed 64-bit `a / b` with only `b != 0` still permits `i64::MIN / -1`
    assert_rejected_strict(
        "adv_03_i64_div_min_neg1",
        r#"
pub pure fn div_i64_missing_min_guard(a Int, b Int) Int
    requires b != 0
{
    a / b
}
"#,
    );

    // 4. Negative shift count UB
    assert_rejected_strict(
        "adv_04_shift_negative",
        r#"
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
    x >> (32 as UInt32)
}
"#,
    );

    // 6 & 7. CWE-190 allocation multiplication overflow under BOTH strict-overflow AND hybrid --mir-verify!
    let cwe190_src = r#"
pub pure fn cwe190_alloc_mul(count Int, elem_size Int) Int
    requires count > 0 && elem_size > 0
    ensures result >= count
{
    count * elem_size
}
"#;
    assert_rejected_strict("adv_06_cwe190_mul_overflow", cwe190_src);
    assert_rejected_hybrid_strict("adv_07_cwe190_hybrid_strict_overflow", cwe190_src);

    // 8. Unsigned UInt8 subtraction underflow without `a >= b`
    assert_rejected_strict(
        "adv_08_u8_underflow_sub",
        r#"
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
pub linear record LockTok {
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
    mutate p {
        p.lo = 10
        let _stolen = read_pair(p)
        p.hi = 20
    }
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
pub interface Calc {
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

    // 24. Per-function verification cache MUST isolate `strict_overflow=false` vs `strict_overflow=true`!
    let cache_src = r#"
pub pure fn cache_isolation_probe(a Int, b Int) Int
    requires a >= 0 && b >= 0
    ensures result >= 0
{
    a + b
}
"#;
    let prog = parse(cache_src).expect("parse cache probe");
    let non_strict = check_program(&prog);
    assert!(
        non_strict.ok,
        "non-strict overflow mode should accept mathematical `a + b >= 0`: {:?}",
        non_strict.diagnostics
    );
    let strict = check_program_strict_overflow(&prog);
    assert!(
        !strict.ok,
        "RED-TEAM CACHE POISONING: strict-overflow mode MUST NOT reuse non-strict cache hit for `a + b`!"
    );
    let (hybrid_strict, _) = verify_program_hybrid_with_options(&prog, true);
    assert!(
        !hybrid_strict.ok,
        "RED-TEAM HYBRID ESCAPE: hybrid strict-overflow MUST reject unconstrained `a + b`!"
    );
}
