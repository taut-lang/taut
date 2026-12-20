//! Slice 3a: Higher-Order `[effect E] / E` Soundness & Parity Regression Suite.
//!
//! Covers all three P0 soundness & refactor-parity invariants:
//! 1. Unified `[effect E]` instantiation & named-fn vs forwarding-closure vs wrapper parity
//!    (`E0610` in `pure fn`, `E0860` with specific capability + callback source in `/ io[Cap]`,
//!    zero spurious `E0205`, and effect-poly body capability enforcement).
//! 2. Non-capturing / non-escaping closure `@mem.no_heap` parity (`E0701`), accepting
//!    zero-capture non-escaping closures whose bodies are `@mem.no_heap` while rejecting
//!    capturing, escaping, or heap-allocating closures and non-`@mem.no_heap` named callbacks.
//! 3. `@verify.checkfree` call-chain soundness (`E0622`) across direct calls, higher-order
//!    combinators, named/lambda callbacks, wrapper forwarding, `List.fold`, and recursion.

use taut_syntax::parse;
use taut_verify::check_program;

fn has_code(rep: &taut_verify::CheckReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
}

fn diag_codes(rep: &taut_verify::CheckReport) -> Vec<&str> {
    let mut cs: Vec<&str> = rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
    cs.sort();
    cs.dedup();
    cs
}

// ============================================================================
// 1. Unified `[effect E]` instantiation & named-fn / closure / wrapper parity
// ============================================================================

#[test]
fn effect_poly_named_fn_lambda_and_wrapper_parity_in_io_stdio() {
    let src = r#"
pub fn apply_eff[effect E](x Int, f fn(Int) Int / E) Int / E {
    f(x)
}

pub fn wrap_apply[effect E](x Int, f fn(Int) Int / E) Int / E {
    apply_eff(x, f)
}

pub fn wrap_apply_renamed[effect F](x Int, f fn(Int) Int / F) Int / F {
    apply_eff(x, f)
}

pub fn apply_generic[T, U, effect E](x T, f fn(T) U / E) U / E {
    f(x)
}

pub fn pair_eff[effect E](x Int, f fn(Int) Int / E, g fn(Int) Int / E) Int / E {
    g(f(x))
}

pub fn logged(x Int) Int / io[Stdio] {
    discard print(x)
    x
}

pub fn clock_fn(x Int) Int / io[Clock] {
    discard time_now_ms()
    x
}

pub pure fn id_int(x Int) Int {
    x
}

pub fn call_named(x Int) Int / io[Stdio] {
    apply_eff(x, logged)
}

pub fn call_lambda(x Int) Int / io[Stdio] {
    apply_eff(x, |v| logged(v))
}

pub fn call_wrap_named(x Int) Int / io[Stdio] {
    wrap_apply(x, logged)
}

pub fn call_wrap_lambda(x Int) Int / io[Stdio] {
    wrap_apply(x, |v| logged(v))
}

pub fn call_wrap_renamed_named(x Int) Int / io[Stdio] {
    wrap_apply_renamed(x, logged)
}

pub fn call_local_alias(x Int) Int / io[Stdio] {
    let cb = logged
    apply_eff(x, cb)
}

pub fn call_generic_named(x Int) Int / io[Stdio] {
    apply_generic(x, logged)
}

pub fn call_pair_join(x Int) Int / io[Stdio, Clock] {
    pair_eff(x, logged, clock_fn)
}

pub pure fn call_pure_named_and_lambda(x Int) Int {
    let a = apply_eff(x, id_int)
    let b = apply_eff(a, |v| v)
    wrap_apply(b, id_int)
}
"#;
    let rep = check_program(&parse(src).expect("parse effect poly positive"));
    assert!(
        rep.ok,
        "unified [effect E] positive parity suite must pass, got: {:#?}",
        rep.diagnostics
    );
}

#[test]
fn effect_poly_pure_caller_rejects_impure_callbacks_uniformly_with_e0610() {
    let header = r#"
pub fn apply_eff[effect E](x Int, f fn(Int) Int / E) Int / E { f(x) }
pub fn wrap_apply[effect E](x Int, f fn(Int) Int / E) Int / E { apply_eff(x, f) }
pub fn logged(x Int) Int / io[Stdio] { discard print(x); x }
pub fn sneaky(x Int) Int { discard print(x); x }
"#;
    let cases = [
        ("direct_io", "pub pure fn caller(x Int) Int { logged(x) }"),
        ("apply_named_io", "pub pure fn caller(x Int) Int { apply_eff(x, logged) }"),
        ("apply_lambda_io", "pub pure fn caller(x Int) Int { apply_eff(x, |v| logged(v)) }"),
        ("wrap_named_io", "pub pure fn caller(x Int) Int { wrap_apply(x, logged) }"),
        ("wrap_lambda_io", "pub pure fn caller(x Int) Int { wrap_apply(x, |v| logged(v)) }"),
        ("local_alias_io", "pub pure fn caller(x Int) Int { let cb = logged; apply_eff(x, cb) }"),
        ("apply_named_sneaky", "pub pure fn caller(x Int) Int { apply_eff(x, sneaky) }"),
    ];
    for (name, body) in cases {
        let src = format!("{header}\n{body}\n");
        let rep = check_program(&parse(&src).expect(name));
        assert!(
            !rep.ok,
            "case `{name}` must fail closed in pure caller"
        );
        assert_eq!(
            diag_codes(&rep),
            vec!["E0610"],
            "case `{name}` must produce identical E0610 (no spurious E0205), got: {:#?}",
            rep.diagnostics
        );
    }
}

#[test]
fn effect_poly_capability_mismatch_rejects_uniformly_with_e0860_identifying_stdio() {
    let header = r#"
pub fn apply_eff[effect E](x Int, f fn(Int) Int / E) Int / E { f(x) }
pub fn wrap_apply[effect E](x Int, f fn(Int) Int / E) Int / E { apply_eff(x, f) }
pub fn pair_eff[effect E](x Int, f fn(Int) Int / E, g fn(Int) Int / E) Int / E { g(f(x)) }
pub fn logged(x Int) Int / io[Stdio] { discard print(x); x }
pub fn clock_fn(x Int) Int / io[Clock] { discard time_now_ms(); x }
"#;
    let cases = [
        ("apply_named", "pub fn caller(x Int) Int / io[Clock] { apply_eff(x, logged) }"),
        ("apply_lambda", "pub fn caller(x Int) Int / io[Clock] { apply_eff(x, |v| logged(v)) }"),
        ("wrap_named", "pub fn caller(x Int) Int / io[Clock] { wrap_apply(x, logged) }"),
        ("wrap_lambda", "pub fn caller(x Int) Int / io[Clock] { wrap_apply(x, |v| logged(v)) }"),
        ("local_alias", "pub fn caller(x Int) Int / io[Clock] { let cb = logged; apply_eff(x, cb) }"),
        ("pair_join", "pub fn caller(x Int) Int / io[Clock] { pair_eff(x, clock_fn, logged) }"),
    ];
    for (name, body) in cases {
        let src = format!("{header}\n{body}\n");
        let rep = check_program(&parse(&src).expect(name));
        assert!(
            !rep.ok,
            "case `{name}` must fail closed when io[Stdio] called from / io[Clock]"
        );
        assert_eq!(
            diag_codes(&rep),
            vec!["E0860"],
            "case `{name}` must produce E0860 without spurious E0205, got: {:#?}",
            rep.diagnostics
        );
        assert!(
            rep.diagnostics.iter().any(|d| d.message.contains("Stdio")),
            "case `{name}` diagnostic must identify `Stdio`, got: {:#?}",
            rep.diagnostics
        );
    }

    // Effect-polymorphic body itself MUST NOT perform undeclared concrete IO (`print` -> io[Stdio])
    let sneaky_hof = r#"
pub fn bad_wrap[effect E](x Int, f fn(Int) Int / E) Int / E {
    discard print(x)
    f(x)
}
"#;
    let rep_hof = check_program(&parse(sneaky_hof).expect("parse bad_wrap"));
    assert!(
        !rep_hof.ok && has_code(&rep_hof, "E0860"),
        "effect-poly [effect E] / E body performing undeclared print() must fail with E0860, got: {:#?}",
        rep_hof.diagnostics
    );

    // Concrete non-polymorphic fn param `/ io[Clock]` rejects `io[Stdio]` callback (named & lambda)
    let concrete_bad_named = r#"
pub fn run_clock(f fn(Int) Int / io[Clock], x Int) Int / io[Clock] { f(x) }
pub fn logged(x Int) Int / io[Stdio] { discard print(x); x }
pub fn caller(x Int) Int { run_clock(logged, x) }
"#;
    let rep_cn = check_program(&parse(concrete_bad_named).expect("parse concrete_bad_named"));
    assert!(
        !rep_cn.ok && has_code(&rep_cn, "E0205"),
        "passing io[Stdio] fn to concrete fn(...) / io[Clock] must fail with E0205, got: {:#?}",
        rep_cn.diagnostics
    );

    let concrete_bad_lam = r#"
pub fn run_clock(f fn(Int) Int / io[Clock], x Int) Int / io[Clock] { f(x) }
pub fn logged(x Int) Int / io[Stdio] { discard print(x); x }
pub fn caller(x Int) Int { run_clock(|v| logged(v), x) }
"#;
    let rep_cl = check_program(&parse(concrete_bad_lam).expect("parse concrete_bad_lam"));
    assert!(
        !rep_cl.ok && has_code(&rep_cl, "E0860"),
        "passing io[Stdio] lambda to concrete fn(...) / io[Clock] must fail with E0860, got: {:#?}",
        rep_cl.diagnostics
    );
}

#[test]
fn list_fold_pure_and_impure_callback_parity() {
    let pure_ok = r#"
pub pure fn keep_second(a Int, x Int) Int { x }
pub pure fn fold_lam(xs List[Int]) Int { xs.fold(0, |a, x| x) }
pub pure fn fold_named(xs List[Int]) Int { xs.fold(0, keep_second) }
"#;
    let rep_ok = check_program(&parse(pure_ok).expect("parse list fold pure"));
    assert!(
        rep_ok.ok,
        "List.fold with pure lambda and pure named fn must pass, got: {:#?}",
        rep_ok.diagnostics
    );

    let bad_lam = r#"
pub fn logged_add(a Int, x Int) Int / io[Stdio] { discard print(x); a + x }
pub pure fn caller(xs List[Int]) Int { xs.fold(0, |a, x| logged_add(a, x)) }
"#;
    let rep_bl = check_program(&parse(bad_lam).expect("parse list fold bad lam"));
    assert!(
        !rep_bl.ok && has_code(&rep_bl, "E0610"),
        "List.fold with impure lambda in pure fn must fail with E0610, got: {:#?}",
        rep_bl.diagnostics
    );

    let bad_named = r#"
pub fn sneaky_add(a Int, x Int) Int { discard print(x); a + x }
pub pure fn caller(xs List[Int]) Int { xs.fold(0, sneaky_add) }
"#;
    let rep_bn = check_program(&parse(bad_named).expect("parse list fold bad named"));
    assert!(
        !rep_bn.ok && has_code(&rep_bn, "E0610"),
        "List.fold with impure named fn in pure fn must fail with E0610, got: {:#?}",
        rep_bn.diagnostics
    );
}

// ============================================================================
// 2. Non-capturing / non-escaping closure `@mem.no_heap` parity (`E0701`)
// ============================================================================

#[test]
fn no_heap_accepts_non_capturing_non_escaping_closures_and_rejects_capturing_or_allocating() {
    let ok_src = r#"
import std.mem

@mem.no_heap
pub fn apply_eff[effect E](x Int, f fn(Int) Int / E) Int / E {
    f(x)
}

@mem.no_heap
pub fn wrap_apply[effect E](x Int, f fn(Int) Int / E) Int / E {
    apply_eff(x, f)
}

@mem.no_heap
pub pure fn identity(x Int) Int {
    x
}

@mem.no_heap
pub pure fn keep_second(a Int, x Int) Int {
    x
}

@mem.no_heap
pub fn nh_lambda(x Int) Int {
    apply_eff(x, |v| v)
}

@mem.no_heap
pub fn nh_named(x Int) Int {
    apply_eff(x, identity)
}

@mem.no_heap
pub fn nh_wrap_lambda(x Int) Int {
    wrap_apply(x, |v| v)
}

@mem.no_heap
pub fn nh_forwarding_lambda(x Int) Int {
    apply_eff(x, |v| identity(v))
}

@mem.no_heap
pub fn nh_list_fold_lambda(xs List[Int]) Int {
    xs.fold(0, |a, x| x)
}

@mem.no_heap
pub fn nh_list_fold_named(xs List[Int]) Int {
    xs.fold(0, keep_second)
}
"#;
    let rep_ok = check_program(&parse(ok_src).expect("parse no_heap ok"));
    assert!(
        rep_ok.ok,
        "non-capturing non-escaping closures and @mem.no_heap callbacks must pass, got: {:#?}",
        rep_ok.diagnostics
    );

    let header = r#"
import std.mem
@mem.no_heap
pub fn apply_eff[effect E](x Int, f fn(Int) Int / E) Int / E { f(x) }
pub fn heap_fn(x Int) Int { let ys = [x]; ys[0] }
@mem.no_heap
pub fn escaping_hof(f fn(Int) Int) fn(Int) Int { f }
"#;
    let bad_cases = [
        (
            "capturing_closure",
            "@mem.no_heap\npub fn caller(x Int, k Int) Int { apply_eff(x, |v| v + k) }",
        ),
        (
            "escaping_returned_closure",
            "@mem.no_heap\npub fn caller() fn(Int) Int { |v| v }",
        ),
        (
            "local_non_specialized_closure",
            "@mem.no_heap\npub fn caller(x Int) Int { let f = |v| v; f(x) }",
        ),
        (
            "closure_to_escaping_hof",
            "@mem.no_heap\npub fn caller() fn(Int) Int { escaping_hof(|v| v) }",
        ),
        (
            "allocating_closure_body_list",
            "@mem.no_heap\npub fn caller(x Int) Int { apply_eff(x, |v| { let ys = [v]; ys[0] }) }",
        ),
        (
            "closure_calling_non_no_heap_fn",
            "@mem.no_heap\npub fn caller(x Int) Int { apply_eff(x, |v| heap_fn(v)) }",
        ),
        (
            "named_non_no_heap_callback",
            "@mem.no_heap\npub fn caller(x Int) Int { apply_eff(x, heap_fn) }",
        ),
        (
            "list_fold_capturing_closure",
            "@mem.no_heap\npub fn caller(xs List[Int], k Int) Int { xs.fold(0, |a, x| a + k) }",
        ),
        (
            "list_fold_allocating_body",
            "@mem.no_heap\npub fn caller(xs List[Int]) Int { xs.fold(0, |a, x| { let ys = [x]; ys[0] }) }",
        ),
        (
            "list_map_allocates_result_list",
            "@mem.no_heap\npub fn caller(xs List[Int]) List[Int] { xs.map(|x| x) }",
        ),
    ];
    for (name, body) in bad_cases {
        let src = format!("{header}\n{body}\n");
        let rep = check_program(&parse(&src).expect(name));
        assert!(
            !rep.ok && has_code(&rep, "E0701"),
            "case `{name}` must fail closed with E0701 under @mem.no_heap, got: {:#?}",
            rep.diagnostics
        );
    }
}

// ============================================================================
// 3. `@verify.checkfree` call-chain soundness for callbacks & direct calls
// ============================================================================

#[test]
fn checkfree_accepts_proved_safe_callbacks_and_rejects_unchecked_call_chains() {
    let ok_src = r#"
import std.verify

pub fn apply_eff[effect E](x Int, f fn(Int) Int / E) Int / E {
    f(x)
}

pub fn wrap_apply[effect E](x Int, f fn(Int) Int / E) Int / E {
    apply_eff(x, f)
}

pub fn apply_bounded[effect E](
    x Int,
    f fn(v Int) Int / E requires v < 1000 && v > -1000
) Int / E
    requires x < 1000 && x > -1000
{
    f(x)
}

pub pure fn id_int(v Int) Int {
    v
}

pub pure fn keep_second(a Int, x Int) Int {
    x
}

pub pure fn inc_safe(v Int) Int
    requires v < 1000 && v > -1000
{
    v + 1
}

pub pure fn rec_safe(n Int) Int {
    if n <= 0 { 0 } else { rec_safe(wrapping { n - 1 }) }
}

@verify.checkfree
pub pure fn cf_named_id(x Int) Int {
    apply_eff(x, id_int)
}

@verify.checkfree
pub pure fn cf_lambda_id(x Int) Int {
    apply_eff(x, |v| v)
}

@verify.checkfree
pub pure fn cf_wrap_id(x Int) Int {
    wrap_apply(x, id_int)
}

@verify.checkfree
pub pure fn cf_wrapping_lambda(x Int) Int {
    apply_eff(x, |v| wrapping { v + 1 })
}

@verify.checkfree
pub pure fn cf_direct_safe(x Int) Int
    requires x < 1000 && x > -1000
{
    inc_safe(x)
}

@verify.checkfree
pub pure fn cf_bounded_named(x Int) Int
    requires x < 1000 && x > -1000
{
    apply_bounded(x, inc_safe)
}

@verify.checkfree
pub pure fn cf_bounded_lambda(x Int) Int
    requires x < 1000 && x > -1000
{
    apply_bounded(x, |v| v + 1)
}

@verify.checkfree
pub pure fn cf_list_fold_safe_lambda(xs List[Int]) Int {
    xs.fold(0, |a, x| x)
}

@verify.checkfree
pub pure fn cf_list_fold_safe_named(xs List[Int]) Int {
    xs.fold(0, keep_second)
}

@verify.checkfree
pub pure fn cf_recursive_safe(n Int) Int {
    rec_safe(n)
}
"#;
    let rep_ok = check_program(&parse(ok_src).expect("parse checkfree ok"));
    assert!(
        rep_ok.ok,
        "all check-free callbacks and call chains must pass, got: {:#?}",
        rep_ok.diagnostics
    );
    for fname in [
        "cf_named_id",
        "cf_lambda_id",
        "cf_wrap_id",
        "cf_wrapping_lambda",
        "cf_direct_safe",
        "cf_bounded_named",
        "cf_bounded_lambda",
        "cf_list_fold_safe_lambda",
        "cf_list_fold_safe_named",
        "cf_recursive_safe",
    ] {
        assert!(
            rep_ok.mir.checkfree_verified_fns.contains(fname),
            "expected `{fname}` in checkfree_verified_fns"
        );
    }

    let header = r#"
import std.verify
pub fn apply_eff[effect E](x Int, f fn(Int) Int / E) Int / E { f(x) }
pub fn wrap_apply[effect E](x Int, f fn(Int) Int / E) Int / E { apply_eff(x, f) }
pub fn apply_plus_one[effect E](x Int, f fn(Int) Int / E) Int / E { f(x) + 1 }
pub pure fn id_int(v Int) Int { v }
pub pure fn inc(v Int) Int { v + 1 }
pub pure fn add_unchecked(a Int, x Int) Int { a + x }
pub pure fn rec_bad(n Int) Int { if n <= 0 { 0 } else { inc(rec_bad(wrapping { n - 1 })) } }
"#;
    let bad_e0622_cases = [
        (
            "local_unchecked",
            "@verify.checkfree\npub pure fn caller(x Int) Int { x + 1 }",
        ),
        (
            "direct_unchecked_callee",
            "@verify.checkfree\npub pure fn caller(x Int) Int { inc(x) }",
        ),
        (
            "apply_named_unchecked",
            "@verify.checkfree\npub pure fn caller(x Int) Int { apply_eff(x, inc) }",
        ),
        (
            "apply_lambda_unchecked",
            "@verify.checkfree\npub pure fn caller(x Int) Int { apply_eff(x, |v| v + 1) }",
        ),
        (
            "wrap_named_unchecked",
            "@verify.checkfree\npub pure fn caller(x Int) Int { wrap_apply(x, inc) }",
        ),
        (
            "wrap_lambda_unchecked",
            "@verify.checkfree\npub pure fn caller(x Int) Int { wrap_apply(x, |v| v + 1) }",
        ),
        (
            "local_alias_unchecked",
            "@verify.checkfree\npub pure fn caller(x Int) Int { let f = inc; apply_eff(x, f) }",
        ),
        (
            "combinator_body_unchecked",
            "@verify.checkfree\npub pure fn caller(x Int) Int { apply_plus_one(x, id_int) }",
        ),
        (
            "list_fold_unchecked_lambda",
            "@verify.checkfree\npub pure fn caller(xs List[Int]) Int { xs.fold(0, |a, x| a + x) }",
        ),
        (
            "list_fold_unchecked_named",
            "@verify.checkfree\npub pure fn caller(xs List[Int]) Int { xs.fold(0, add_unchecked) }",
        ),
        (
            "recursive_unchecked_callee",
            "@verify.checkfree\npub pure fn caller(n Int) Int { rec_bad(n) }",
        ),
        (
            "unconstrained_hof_param_checkfree",
            "@verify.checkfree\npub fn caller(x Int, f fn(Int) Int) Int { f(x) }",
        ),
    ];
    for (name, body) in bad_e0622_cases {
        let src = format!("{header}\n{body}\n");
        let rep = check_program(&parse(&src).expect(name));
        assert!(
            !rep.ok && has_code(&rep, "E0622"),
            "case `{name}` MUST fail closed with E0622 under @verify.checkfree, got: {:#?}",
            rep.diagnostics
        );
        assert!(
            !rep.mir.checkfree_verified_fns.contains("caller"),
            "case `{name}` MUST NOT record `caller` in checkfree_verified_fns"
        );
    }

    // Passing a `requires`-bearing callback to an uncontracted HOF MUST fail closed (E0504)
    // so preconditions cannot be silently bypassed on a `@verify.checkfree` path.
    let bypass_req = r#"
import std.verify
pub fn apply_eff[effect E](x Int, f fn(Int) Int / E) Int / E { f(x) }
pub pure fn inc_safe(v Int) Int requires v < 1000 && v > -1000 { v + 1 }
@verify.checkfree
pub pure fn caller(x Int) Int { apply_eff(x, inc_safe) }
"#;
    let rep_br = check_program(&parse(bypass_req).expect("parse bypass_req"));
    assert!(
        !rep_br.ok && has_code(&rep_br, "E0504"),
        "passing precondition-bearing callback to uncontracted HOF must fail with E0504, got: {:#?}",
        rep_br.diagnostics
    );
}

#[test]
fn checkfree_private_helper_closed_world_narrowing_soundness_positive_and_negative() {
    // Positive: private non-exported, non-address-taken helper `safe_slot` whose ONLY call site
    // passes `n = len(xs) > 0` proves `n - 1` overflow-free into `mir.proved_no_overflow` and
    // satisfies `@verify.checkfree`.
    let priv_ok = r#"
import std.verify

fn safe_slot(i Int, n Int) Int {
    if i < 0 { 0 } else if i >= n { n - 1 } else { i }
}

@verify.checkfree
pub pure fn read_clamped(xs List[Int], i Int) Int
    requires len(xs) > 0
{
    let idx = safe_slot(i, len(xs))
    xs[idx]
}
"#;
    let rep_ok = check_program(&parse(priv_ok).expect("parse priv_ok"));
    assert!(
        rep_ok.ok,
        "private helper with all call sites bounded must pass @verify.checkfree, got: {:#?}",
        rep_ok.diagnostics
    );
    assert!(
        !rep_ok.mir.proved_no_overflow.is_empty(),
        "narrowed private helper `n - 1` must be recorded in mir.proved_no_overflow so LLVM/Kova elide the trap"
    );

    // Negative 1: adding a second unconstrained call site widens joined `n` to `[i64::MIN, i64::MAX]` -> E0622!
    let priv_unconstrained_second_caller = r#"
import std.verify

fn safe_slot(i Int, n Int) Int {
    if i < 0 { 0 } else if i >= n { n - 1 } else { i }
}

pub pure fn other(raw_n Int) Int {
    safe_slot(0, raw_n)
}

@verify.checkfree
pub pure fn read_clamped(xs List[Int], i Int) Int
    requires len(xs) > 0
{
    let idx = safe_slot(i, len(xs))
    xs[idx]
}
"#;
    let rep_n1 = check_program(&parse(priv_unconstrained_second_caller).expect("parse neg1"));
    assert!(
        !rep_n1.ok && has_code(&rep_n1, "E0622"),
        "unconstrained second call site to private helper MUST fail closed with E0622, got: {:#?}",
        rep_n1.diagnostics
    );

    // Negative 2: making `safe_slot` `pub` opens it to external unconstrained callers -> E0622!
    let pub_helper = r#"
import std.verify

pub fn safe_slot(i Int, n Int) Int {
    if i < 0 { 0 } else if i >= n { n - 1 } else { i }
}

@verify.checkfree
pub pure fn read_clamped(xs List[Int], i Int) Int
    requires len(xs) > 0
{
    let idx = safe_slot(i, len(xs))
    xs[idx]
}
"#;
    let rep_n2 = check_program(&parse(pub_helper).expect("parse neg2"));
    assert!(
        !rep_n2.ok && has_code(&rep_n2, "E0622"),
        "`pub` helper without `requires` MUST NOT use closed-world narrowing and must fail with E0622, got: {:#?}",
        rep_n2.diagnostics
    );

    // Negative 3: address-taken private helper passed as callback MUST NOT narrow even if direct calls are bounded -> E0622!
    let addr_taken = r#"
import std.verify

pub fn apply_eff[effect E](x Int, f fn(Int) Int / E) Int / E { f(x) }
fn inc_priv(v Int) Int { v + 1 }

pub pure fn bounded_direct() Int { inc_priv(5) }

@verify.checkfree
pub pure fn caller(x Int) Int {
    apply_eff(x, inc_priv)
}
"#;
    let rep_n3 = check_program(&parse(addr_taken).expect("parse neg3"));
    assert!(
        !rep_n3.ok && has_code(&rep_n3, "E0622"),
        "address-taken private helper passed as callback MUST fail closed with E0622, got: {:#?}",
        rep_n3.diagnostics
    );
}

#[test]
fn checkfree_chain_trusts_verified_checkfree_callees_with_pack_bits_and_const_mod() {
    let src = r#"
import std.verify

const ALIGN Int = 16

@verify.checkfree
pub pure fn frame_valid(n Int) Bool {
    n >= 64 && n <= 65536 && (n % ALIGN) == 0
}

@verify.checkfree
pub pure fn pack_hdr(kind Int where 0 <= self && self <= 63) UInt32 {
    pack_bits[UInt32](
        31..6: 0,
        5..0: kind,
    )
}

@verify.checkfree
pub pure fn caller_valid(n Int, kind Int where 0 <= self && self <= 63) UInt32 {
    if frame_valid(n) { pack_hdr(kind) } else { 0u32 }
}
"#;
    let rep = check_program(&parse(src).expect("parse pack_bits/const_mod"));
    assert!(
        rep.ok,
        "`@verify.checkfree` caller invoking already-verified `@verify.checkfree` callees using `pack_bits` and const `%` must pass, got: {:#?}",
        rep.diagnostics
    );
}

#[test]
fn p0_indirect_field_and_unconstrained_callback_fail_closed_under_no_heap_and_checkfree() {
    let header = r#"
import std.mem
import std.verify

pub record Box { pub f fn(Int) Int }
pub record Outer { pub inner Box }
pub record Wrap[T] { pub f T }

@mem.no_heap
pub fn apply[effect E](x Int, f fn(Int) Int / E) Int / E { f(x) }
@mem.no_heap
pub pure fn ident(x Int) Int { x }
pub pure fn alloc_fn(x Int) Int { let ys = [x]; ys[0] }
pub pure fn inc(x Int) Int { x + 1 }
"#;

    // 1. Negative controls under `@verify.checkfree`: EVERY indirect field / local / formal /
    //    nested / generic / container-extracted / transitive indirect call MUST fail with E0622!
    let bad_checkfree_cases = [
        (
            "check_field_call",
            "@verify.checkfree\npub fn test(x Int) Int { let r = Box { f = inc }; (r.f)(x) }",
        ),
        (
            "check_field_indirect",
            "@verify.checkfree\npub fn test(x Int, r Box) Int { (r.f)(x) }",
        ),
        (
            "check_field_caller",
            "@verify.checkfree\npub fn app(x Int, r Box) Int { (r.f)(x) }\npub fn caller(x Int) Int { app(x, Box { f = inc }) }",
        ),
        (
            "check_field_local",
            "@verify.checkfree\npub fn test(x Int) Int { let r = Box { f = inc }; let cb = r.f; cb(x) }",
        ),
        (
            "check_field_pass",
            "@verify.checkfree\npub fn test(x Int, r Box) Int { apply(x, r.f) }",
        ),
        (
            "check_field_nested",
            "@verify.checkfree\npub fn test(x Int, o Outer) Int { (o.inner.f)(x) }",
        ),
        (
            "check_field_generic",
            "@verify.checkfree\npub fn test(x Int, w Wrap[fn(Int) Int]) Int { (w.f)(x) }",
        ),
        (
            "check_field_transitive_helper",
            "pub fn helper(x Int, r Box) Int { (r.f)(x) }\n@verify.checkfree\npub fn test(x Int, r Box) Int { helper(x, r) }",
        ),
        (
            "check_formal",
            "@verify.checkfree\npub fn test(x Int, f fn(Int) Int) Int { f(x) }",
        ),
        (
            "check_viaformal",
            "@verify.checkfree\npub fn test(x Int, f fn(Int) Int) Int { apply(x, f) }",
        ),
        (
            "check_array_elem_call",
            "@verify.checkfree\npub fn test(x Int, fs [fn(Int) Int; 1]) Int { (fs[0])(x) }",
        ),
        (
            "check_tuple_elem_call",
            "@verify.checkfree\npub fn test(x Int, pair (fn(Int) Int, Int)) Int { (pair.0)(x) }",
        ),
        (
            "check_option_match_call",
            "@verify.checkfree\npub fn test(x Int, opt Option[fn(Int) Int]) Int { match opt { Some(cb) => cb(x), None => 0 } }",
        ),
        (
            "check_direct_alias_bad",
            "@verify.checkfree\npub fn test(x Int) Int { let cb = inc; cb(x) }",
        ),
    ];
    for (name, body) in bad_checkfree_cases {
        let src = format!("{header}\n{body}\n");
        let rep = check_program(&parse(&src).unwrap_or_else(|e| panic!("parse {name}: {e}")));
        assert!(
            !rep.ok && has_code(&rep, "E0622"),
            "checkfree case `{name}` MUST fail closed with E0622, got ok={} diags={:#?}",
            rep.ok,
            rep.diagnostics
        );
    }

    // 2. Negative controls under `@mem.no_heap`: EVERY indirect field / unconstrained param /
    //    via-formal / caller / nested / generic / array / tuple / option / unpropagated effect-poly
    //    call MUST fail closed with E0701!
    let bad_no_heap_cases = [
        (
            "heap_formal",
            "@mem.no_heap\npub fn test(x Int, f fn(Int) Int) Int { f(x) }",
        ),
        (
            "heap_caller",
            "@mem.no_heap\npub fn app(x Int, f fn(Int) Int) Int { f(x) }\npub fn caller(x Int) Int { app(x, alloc_fn) }",
        ),
        (
            "heap_viaformal",
            "@mem.no_heap\npub fn test(x Int, f fn(Int) Int) Int { apply(x, f) }",
        ),
        (
            "heap_swallowed_effect_param",
            "@mem.no_heap\npub fn test[effect E](x Int, f fn(Int) Int / E) Int { f(x) }",
        ),
        (
            "heap_unbound_fn_with_effect_param",
            "@mem.no_heap\npub fn test[effect E](x Int, f fn(Int) Int) Int / E { f(x) }",
        ),
        (
            "heap_field_indirect",
            "@mem.no_heap\npub fn test(x Int, r Box) Int { (r.f)(x) }",
        ),
        (
            "heap_field_caller",
            "@mem.no_heap\npub fn app(x Int, r Box) Int { (r.f)(x) }\npub fn caller(x Int) Int { app(x, Box { f = alloc_fn }) }",
        ),
        (
            "heap_field_call",
            "@mem.no_heap\npub fn test(x Int) Int { let r = Box { f = alloc_fn }; (r.f)(x) }",
        ),
        (
            "heap_field_local",
            "@mem.no_heap\npub fn test(x Int) Int { let r = Box { f = alloc_fn }; let cb = r.f; cb(x) }",
        ),
        (
            "heap_field_pass",
            "@mem.no_heap\npub fn test(x Int, r Box) Int { apply(x, r.f) }",
        ),
        (
            "heap_field_nested",
            "@mem.no_heap\npub fn test(x Int, o Outer) Int { (o.inner.f)(x) }",
        ),
        (
            "heap_field_generic",
            "@mem.no_heap\npub fn test(x Int, w Wrap[fn(Int) Int]) Int { (w.f)(x) }",
        ),
        (
            "heap_array_elem_call",
            "@mem.no_heap\npub fn test(x Int, fs [fn(Int) Int; 1]) Int { (fs[0])(x) }",
        ),
        (
            "heap_tuple_elem_call",
            "@mem.no_heap\npub fn test(x Int, pair (fn(Int) Int, Int)) Int { (pair.0)(x) }",
        ),
        (
            "heap_option_match_call",
            "@mem.no_heap\npub fn test(x Int, opt Option[fn(Int) Int]) Int { match opt { Some(cb) => cb(x), None => 0 } }",
        ),
        (
            "heap_direct_alias_bad",
            "@mem.no_heap\npub fn test(x Int) Int { let cb = alloc_fn; cb(x) }",
        ),
        (
            "heap_param_alias_bad",
            "@mem.no_heap\npub fn test(x Int, f fn(Int) Int) Int { let g = f; g(x) }",
        ),
    ];
    for (name, body) in bad_no_heap_cases {
        let src = format!("{header}\n{body}\n");
        let rep = check_program(&parse(&src).unwrap_or_else(|e| panic!("parse {name}: {e}")));
        assert!(
            !rep.ok && has_code(&rep, "E0701"),
            "no_heap case `{name}` MUST fail closed with E0701, got ok={} diags={:#?}",
            rep.ok,
            rep.diagnostics
        );
    }

    // 3. Positive controls: effect-polymorphic HOFs + direct/aliased safe callbacks MUST pass!
    let ok_src = format!(
        "{header}\n\
         @mem.no_heap\n\
         pub fn wrap_poly[effect F](x Int, f fn(Int) Int / F) Int / F {{ let g = f; apply(x, g) }}\n\
         @verify.checkfree\n\
         pub fn ok_check(x Int) Int {{ let cb = ident; wrap_poly(x, cb) }}\n\
         @mem.no_heap\n\
         pub fn ok_heap(x Int) Int {{ let cb = ident; wrap_poly(x, cb) }}\n\
         @mem.no_heap\n\
         @verify.checkfree\n\
         pub fn ok_both_direct(x Int) Int {{ ident(x) }}\n"
    );
    let rep_ok = check_program(&parse(&ok_src).expect("parse positive indirect controls"));
    assert!(
        rep_ok.ok,
        "positive effect-poly HOF & safe direct/aliased callbacks MUST pass, got: {:#?}",
        rep_ok.diagnostics
    );
}
