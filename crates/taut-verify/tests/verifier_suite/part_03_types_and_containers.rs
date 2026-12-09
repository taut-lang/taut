use super::*;


    #[test]
    fn lowers_to_ssa_mir_with_proof_facts_and_last_use_move_liveness() {
        let src = r#"
pub record Box { v Int }

pub pure fn safe_add(a Int, b Int) Int
    requires a >= 0 && a <= 100 && b >= 0 && b <= 100
{
    a + b
}

pub fn make_and_forward(x Int) Box {
    let b = Box { v = x }
    let c = b
    c
}
"#;
        let prog = parse(src).unwrap();
        let rep = check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let mir = taut_mir::lower_program_to_ssa_mir(&prog, &rep.mir.to_mir_hints());
        taut_mir::verify_mir_program(&mir).expect("MIR with proof hints must pass IR verifier");
        let txt = taut_mir::format_mir(&mir);
        assert!(
            txt.contains("binop.Add nsw"),
            "expected overflow-free proof fact to emit binop.Add nsw:\n{}",
            txt
        );
        assert!(
            txt.contains("move.local $b"),
            "expected last-use move pass to convert load.local $b to move.local $b:\n{}",
            txt
        );
    }


    #[test]
    fn mir_verifier_milestone1_parallel_consistency_and_unsupported_fail_closed() {
        // 1. Positive control-flow contracts: BOTH legacy AST verifier and parallel MIR verifier must prove!
        let valid_src = r#"
pub fn if_max(a Int, b Int) Int
    ensures result >= a && result >= b && (result == a || result == b)
{
    if a >= b { a } else { b }
}

pub fn early_return_abs(x Int) Int
    requires x > -9223372036854775807 - 1
    ensures result >= 0 && (result == x || result == -x)
{
    if x < 0 {
        return -x
    }
    x
}

pub fn early_return_in_cond(a Int, b Int) Int
    ensures result >= 10
{
    if {
        if a > 0 { return 77 }
        b > 0
    } { 10 } else { 20 }
}

pub fn short_circuit_and_guards_div(a Int, b Int) Int
    requires a > -9223372036854775807 - 1
    ensures result >= 0 && result <= 1
{
    if b != 0 && (a / b) > 0 { 1 } else { 0 }
}

pub fn short_circuit_or_side_effect(flag Bool, x Int) Int
    ensures result >= 10 && result <= 11
{
    var side = 0
    discard flag || {
        side = 1
        x > 0
    }
    10 + side
}

pub fn short_circuit_and_rhs_early_return(a Int, b Int) Int
    ensures result >= 0
{
    let ok = (a > 0) && {
        if b < 0 { return 42 }
        b > 5
    }
    if ok { 1 } else { 0 }
}

pub fn branch_var_mutation_and_shadow(flag Bool, x Int) Int
    requires x >= 0 && x <= 1000000
    ensures result >= 10
{
    var acc = x
    if flag {
        acc += 10
    } else {
        acc += 20
    }
    let acc = acc + 1
    acc
}
"#;
        let valid_prog = parse(valid_src).unwrap();
        let ast_ok = check_program(&valid_prog);
        assert!(ast_ok.ok, "legacy AST verifier failed valid control-flow suite: {:?}", ast_ok.diagnostics);
        let mir_ok = verify_program_via_mir(&valid_prog);
        assert_eq!(mir_ok.results.len(), 7);
        for r in &mir_ok.results {
            assert_eq!(
                r.outcome,
                MirVerifyOutcome::Proved,
                "parallel MIR verifier failed to prove `{}`: {:?}",
                r.fn_name,
                r.outcome
            );
        }

        // 1b. Path-sensitive precision improvement: MIR CFG models short-circuit edges exactly,
        // so it proves exact flag->side correlations that legacy AST widening over-approximates!
        let exact_sc_prog = parse(r#"
pub fn short_circuit_or_exact(flag Bool, x Int) Int
    ensures flag => result == 10
    ensures !flag => result == 11
{
    var side = 0
    discard flag || {
        side = 1
        x > 0
    }
    10 + side
}
"#).unwrap();
        let exact_sc_mir = verify_program_via_mir(&exact_sc_prog);
        assert_eq!(
            exact_sc_mir.outcome_of("short_circuit_or_exact"),
            Some(&MirVerifyOutcome::Proved),
            "MIR verifier must prove exact path-sensitive short-circuit side effects: {:?}",
            exact_sc_mir.results
        );

        // 2. Buggy control-flow contracts: BOTH legacy AST verifier and parallel MIR verifier must REFUTE!
        let buggy_cases = [
            (
                "bug_else_branch",
                r#"
pub fn bug_else_branch(flag Bool) Int
    ensures result == 10
{
    if flag { 10 } else { 20 }
}
"#,
            ),
            (
                "bug_early_return_branch",
                r#"
pub fn bug_early_return_branch(flag Bool) Int
    ensures result >= 0
{
    if flag { return -1 }
    5
}
"#,
            ),
            (
                "bug_short_circuit_side_effect",
                r#"
pub fn bug_short_circuit_side_effect(a Int, b Int) Int
    ensures result == 0
{
    var side = 0
    discard (a > 0) && {
        side = 1
        b > 0
    }
    side
}
"#,
            ),
            (
                "bug_short_circuit_rhs_early_return",
                r#"
pub fn bug_short_circuit_rhs_early_return(a Int, b Int) Int
    ensures result >= 0
{
    let ok = (a > 0) && {
        if b < 0 { return -5 }
        b > 5
    }
    if ok { 1 } else { 0 }
}
"#,
            ),
            (
                "bug_branch_var_mutation",
                r#"
pub fn bug_branch_var_mutation(flag Bool) Int
    ensures result == 1
{
    var x = 1
    if flag { x = 2 }
    x
}
"#,
            ),
            (
                "bug_reachable_div_by_zero",
                r#"
pub fn bug_reachable_div_by_zero(a Int, b Int) Int
    ensures result == result
{
    if a > 0 || (10 / b) > 0 { 1 } else { 0 }
}
"#,
            ),
        ];

        for (name, src) in buggy_cases {
            let p = parse(src).unwrap();
            let ast_rep = check_program(&p);
            assert!(
                !ast_rep.ok,
                "legacy AST verifier unexpectedly accepted buggy case `{}`",
                name
            );
            let mir_rep = verify_program_via_mir(&p);
            match mir_rep.outcome_of(name) {
                Some(MirVerifyOutcome::Refuted { .. }) => {}
                other => panic!(
                    "parallel MIR verifier expected Refuted for `{}`, got {:?}",
                    name, other
                ),
            }
        }

        // 3. Unsupported constructs outside Milestone 1 MUST fail closed (`Unsupported`), NEVER `Proved`!
        let unsupported_src = r#"
pub fn has_loop(n Int) Int
    requires n >= 0
    ensures result >= 0
{
    var i = 0
    while i < n {
        i += 1
    }
    i
}

pub fn has_float(x Float) Float
    ensures result == x
{
    x
}

pub fn helper(x Int) Int { x + 1 }

pub fn has_call(x Int) Int
    ensures result == x + 1
{
    helper(x)
}
"#;
        let unsup_prog = parse(unsupported_src).unwrap();
        let unsup_rep = verify_program_via_mir(&unsup_prog);
        for fname in ["has_loop", "has_float", "has_call"] {
            match unsup_rep.outcome_of(fname) {
                Some(MirVerifyOutcome::Unsupported(_)) => {}
                other => panic!(
                    "expected Unsupported (fail-closed) for `{}`, got {:?}",
                    fname, other
                ),
            }
        }
    }


    #[test]
    fn mir_verifier_review_round12_p1_and_p2_soundness_regressions() {
        // P1-1: Compound assignment evaluates RHS BEFORE reading LHS (`x += { x = 10; 2 }` => 12, NOT 3)
        let p1_1_src = r#"
pub fn compound_ok() Int
    ensures result == 12
{
    var x = 1
    x += {
        x = 10
        2
    }
    x
}

pub fn compound_bad() Int
    ensures result == 3
{
    var x = 1
    x += {
        x = 10
        2
    }
    x
}
"#;
        let p1_1_prog = parse(p1_1_src).unwrap();
        let p1_1_mir = taut_mir::lower_program_to_mir(&p1_1_prog);
        assert_eq!(
            taut_mir::eval_mir_fn(&p1_1_mir, "compound_ok", &[]).unwrap().as_i64().unwrap(),
            12
        );
        let p1_1_rep = verify_program_via_mir(&p1_1_prog);
        assert_eq!(p1_1_rep.outcome_of("compound_ok"), Some(&MirVerifyOutcome::Proved));
        assert!(
            matches!(p1_1_rep.outcome_of("compound_bad"), Some(MirVerifyOutcome::Refuted { .. })),
            "compound_bad (ensures result == 3) MUST be Refuted, got {:?}",
            p1_1_rep.outcome_of("compound_bad")
        );

        // P1-2: Scalar `match` (Milestone 2) and exact narrow scalar integer casts (Milestone 3)
        // are faithfully lowered (`(256 as UInt8) as Int` -> 0, Refuted for `result == 256`),
        // while non-scalar enum `match` and unmodeled `UInt64` casts MUST still return Unsupported in
        // `verify_program_via_mir` and Err in `eval_mir_fn`, NEVER fabricate bogus values!
        let p1_2_src = r#"
pub enum Color {
    Red
    Blue
}

pub fn match_scalar_refuted(x Int) Int
    ensures result == 11
{
    match x {
        7 => 11
        _ => 22
    }
}

pub fn match_enum_outside_subset(c Color) Int
    ensures result == 11
{
    match c {
        Red => 11
        Blue => 22
    }
}

pub fn narrowing_cast_refuted() Int
    ensures result == 256
{
    (256 as UInt8) as Int
}

pub fn uint64_cast_outside_subset() Int
    ensures result == 1
{
    (1 as UInt64) as Int
}
"#;
        let p1_2_prog = parse(p1_2_src).unwrap();
        let p1_2_mir = taut_mir::lower_program_to_mir(&p1_2_prog);
        assert_eq!(
            taut_mir::eval_mir_fn(&p1_2_mir, "match_scalar_refuted", &[taut_mir::MirValue::Int(0)])
                .unwrap()
                .as_i64()
                .unwrap(),
            22
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&p1_2_mir, "match_scalar_refuted", &[taut_mir::MirValue::Int(7)])
                .unwrap()
                .as_i64()
                .unwrap(),
            11
        );
        assert!(
            taut_mir::eval_mir_fn(&p1_2_mir, "match_enum_outside_subset", &[taut_mir::MirValue::Int(0)]).is_err(),
            "eval_mir_fn must reject unmodeled enum match"
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&p1_2_mir, "narrowing_cast_refuted", &[])
                .unwrap()
                .as_i64()
                .unwrap(),
            0,
            "eval_mir_fn must evaluate (256 as UInt8) as Int to 0"
        );
        assert_eq!(
            taut_mir::eval_mir_fn(&p1_2_mir, "uint64_cast_outside_subset", &[])
                .unwrap()
                .as_i64()
                .unwrap(),
            1,
            "eval_mir_fn models UInt64 CastInt natively"
        );
        let p1_2_rep = verify_program_via_mir(&p1_2_prog);
        assert!(
            matches!(p1_2_rep.outcome_of("match_scalar_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "scalar match with false `result == 11` MUST be Refuted, got {:?}",
            p1_2_rep.outcome_of("match_scalar_refuted")
        );
        assert!(
            matches!(p1_2_rep.outcome_of("match_enum_outside_subset"), Some(MirVerifyOutcome::Unsupported(_))),
            "enum match outside subset MUST be Unsupported, got {:?}",
            p1_2_rep.outcome_of("match_enum_outside_subset")
        );
        assert!(
            matches!(p1_2_rep.outcome_of("narrowing_cast_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "(256 as UInt8) as Int with false `result == 256` MUST be Refuted, got {:?}",
            p1_2_rep.outcome_of("narrowing_cast_refuted")
        );
        assert!(
            matches!(p1_2_rep.outcome_of("uint64_cast_outside_subset"), Some(MirVerifyOutcome::Unsupported(_))),
            "UInt64 cast outside subset MUST be Unsupported, got {:?}",
            p1_2_rep.outcome_of("uint64_cast_outside_subset")
        );

        // P1-3: Signed 64-bit integer overflow consistency (`x + 1` at i64::MAX, `-x` at i64::MIN,
        // `x * x` overflow, `i64::MIN / -1`) MUST NOT be proved unsoundly!
        let p1_3_src = r#"
pub fn inc_unbounded(x Int) Int
    ensures result > x
{
    x + 1
}

pub fn inc_guarded(x Int) Int
    requires x < 9223372036854775807
    ensures result > x
{
    x + 1
}

pub fn abs_unbounded(x Int) Int
    ensures result >= 0
{
    if x < 0 { return -x }
    x
}

pub fn abs_guarded(x Int) Int
    requires x > -9223372036854775807 - 1
    ensures result >= 0 && (result == x || result == -x)
{
    if x < 0 { return -x }
    x
}

pub fn sq_unbounded(x Int) Int
    ensures result >= 0
{
    x * x
}

pub fn sq_guarded(x Int) Int
    requires x >= -1000000 && x <= 1000000
    ensures result >= 0
{
    x * x
}

pub fn div_min_neg1(a Int, b Int) Int
    requires b != 0
    ensures result == result
{
    a / b
}
"#;
        let p1_3_prog = parse(p1_3_src).unwrap();
        let p1_3_rep = verify_program_via_mir(&p1_3_prog);
        match p1_3_rep.outcome_of("inc_unbounded") {
            Some(MirVerifyOutcome::Refuted { counterexample, .. }) => {
                assert_eq!(counterexample.get("x").map(|s| s.as_str()), Some("9223372036854775807"));
            }
            other => panic!("inc_unbounded MUST be Refuted at i64::MAX, got {:?}", other),
        }
        assert_eq!(p1_3_rep.outcome_of("inc_guarded"), Some(&MirVerifyOutcome::Proved));

        match p1_3_rep.outcome_of("abs_unbounded") {
            Some(MirVerifyOutcome::Refuted { counterexample, .. }) => {
                assert_eq!(counterexample.get("x").map(|s| s.as_str()), Some("-9223372036854775808"));
            }
            other => panic!("abs_unbounded MUST be Refuted at i64::MIN, got {:?}", other),
        }
        assert_eq!(p1_3_rep.outcome_of("abs_guarded"), Some(&MirVerifyOutcome::Proved));

        assert!(
            matches!(p1_3_rep.outcome_of("sq_unbounded"), Some(MirVerifyOutcome::Unknown(_))),
            "sq_unbounded (overflowing Mul) MUST fail closed (Unknown), got {:?}",
            p1_3_rep.outcome_of("sq_unbounded")
        );
        assert_eq!(p1_3_rep.outcome_of("sq_guarded"), Some(&MirVerifyOutcome::Proved));

        assert!(
            matches!(p1_3_rep.outcome_of("div_min_neg1"), Some(MirVerifyOutcome::Refuted { .. })),
            "div_min_neg1 MUST refute i64::MIN / -1, got {:?}",
            p1_3_rep.outcome_of("div_min_neg1")
        );

        // P1-4: Short-circuit `=>` exact path sensitivity
        let p1_4_src = r#"
pub fn implies_exact(flag Bool, x Int) Int
    ensures !flag => result == 10
    ensures flag => result == 11
{
    var side = 0
    discard flag => {
        side = 1
        x > 0
    }
    10 + side
}
"#;
        let p1_4_rep = verify_program_via_mir(&parse(p1_4_src).unwrap());
        assert_eq!(p1_4_rep.outcome_of("implies_exact"), Some(&MirVerifyOutcome::Proved));

        // P2-1: Refined type aliases on parameters AND return types (Positive = Int where self > 0)
        let p2_1_src = r#"
pub type Positive = Int where self > 0

pub fn id_pos_ensures(x Positive) Int
    ensures result > 0
{
    x
}

pub fn ok_ret_pos(x Positive) Positive {
    x
}

pub fn bad_ret_pos(x Int) Positive {
    x
}
"#;
        let p2_1_rep = verify_program_via_mir(&parse(p2_1_src).unwrap());
        assert_eq!(
            p2_1_rep.outcome_of("id_pos_ensures"),
            Some(&MirVerifyOutcome::Proved),
            "refined type alias Positive must inject entry assumption x > 0: {:?}",
            p2_1_rep.outcome_of("id_pos_ensures")
        );
        assert_eq!(p2_1_rep.outcome_of("ok_ret_pos"), Some(&MirVerifyOutcome::Proved));
        assert!(
            matches!(p2_1_rep.outcome_of("bad_ret_pos"), Some(MirVerifyOutcome::Refuted { .. })),
            "bad_ret_pos returning unrefined Int as Positive MUST be Refuted, got {:?}",
            p2_1_rep.outcome_of("bad_ret_pos")
        );
    }


    #[test]
    fn mir_verifier_round13_alias_alpha_invariance_unified_i64_and_nonlinear_tactic() {
        // 1. Alpha-renaming invariance for declaration-scoped alias predicates referencing global `const`:
        //    Renaming an unrelated parameter `FLOOR` <-> `limit` MUST yield the exact same outcome!
        let alias_alpha_src = r#"
pub const FLOOR Int = 0
pub type Positive = Int where self > FLOOR

pub fn param_capture_shadow(x Positive, FLOOR Int) Int
    ensures result > FLOOR
{
    x
}

pub fn param_capture_renamed(x Positive, limit Int) Int
    ensures result > limit
{
    x
}

pub fn alias_const_ok_shadow(x Positive, FLOOR Int) Int
    ensures result > 0
{
    x
}

pub fn alias_const_ok_renamed(x Positive, limit Int) Int
    ensures result > 0
{
    x
}

pub fn ret_alias_shadow(x Int, FLOOR Int) Positive
    requires x > FLOOR
{
    x
}

pub fn ret_alias_renamed(x Int, limit Int) Positive
    requires x > limit
{
    x
}

pub fn ret_alias_ok_shadow(x Int, FLOOR Int) Positive
    requires x > 0
{
    x
}

pub fn ret_alias_ok_renamed(x Int, limit Int) Positive
    requires x > 0
{
    x
}
"#;
        let alias_rep = verify_program_via_mir(&parse(alias_alpha_src).unwrap());
        assert!(
            matches!(alias_rep.outcome_of("param_capture_shadow"), Some(MirVerifyOutcome::Refuted { .. })),
            "param FLOOR must NOT capture global const FLOOR in Positive: {:?}",
            alias_rep.outcome_of("param_capture_shadow")
        );
        assert!(
            matches!(alias_rep.outcome_of("param_capture_renamed"), Some(MirVerifyOutcome::Refuted { .. })),
            "alpha-renamed pair must also be Refuted: {:?}",
            alias_rep.outcome_of("param_capture_renamed")
        );
        assert_eq!(alias_rep.outcome_of("alias_const_ok_shadow"), Some(&MirVerifyOutcome::Proved));
        assert_eq!(alias_rep.outcome_of("alias_const_ok_renamed"), Some(&MirVerifyOutcome::Proved));
        assert!(
            matches!(alias_rep.outcome_of("ret_alias_shadow"), Some(MirVerifyOutcome::Refuted { .. })),
            "return-type alias Positive must resolve FLOOR=0, not param FLOOR: {:?}",
            alias_rep.outcome_of("ret_alias_shadow")
        );
        assert!(
            matches!(alias_rep.outcome_of("ret_alias_renamed"), Some(MirVerifyOutcome::Refuted { .. })),
            "alpha-renamed return-type alias pair must also be Refuted: {:?}",
            alias_rep.outcome_of("ret_alias_renamed")
        );
        assert_eq!(alias_rep.outcome_of("ret_alias_ok_shadow"), Some(&MirVerifyOutcome::Proved));
        assert_eq!(alias_rep.outcome_of("ret_alias_ok_renamed"), Some(&MirVerifyOutcome::Proved));

        // 2. Unified 64-bit two's-complement Int arithmetic across body, `requires`, `ensures`,
        //    and type-alias refinement predicates (same expression `x + 1` in all 4 positions!):
        let unified_i64_src = r#"
pub type NotMax = Int where self + 1 > self

pub fn body_and_ensures_wrap_eq(x Int) Int
    ensures result == x + 1
{
    x + 1
}

pub fn ensures_plus_one_gt_refuted_at_max(x Int) Int
    ensures result + 1 > result
{
    x
}

pub fn requires_plus_one_gt_excludes_max(x Int) Int
    requires x + 1 > x
    ensures result < 9223372036854775807
{
    x
}

pub fn alias_not_max_excludes_max(x NotMax) Int
    ensures result < 9223372036854775807
{
    x
}

pub fn ret_not_max_refuted_at_max(x Int) NotMax {
    x
}

pub fn contract_mul_unbounded_fail_closed(x Int) Int
    ensures result == x * x
{
    0
}

pub fn contract_mul_bounded_refuted(x Int) Int
    requires x >= -1000 && x <= 1000
    ensures result == x * x
{
    0
}

pub fn sq_guarded_branched(flag Bool, x Int) Int
    requires x >= -1000000 && x <= 1000000
    ensures result >= 0
{
    if flag {
        x * x
    } else {
        (x - 1) * (x - 1)
    }
}
"#;
        let i64_rep = verify_program_via_mir(&parse(unified_i64_src).unwrap());
        assert_eq!(
            i64_rep.outcome_of("body_and_ensures_wrap_eq"),
            Some(&MirVerifyOutcome::Proved),
            "x + 1 in body and x + 1 in ensures must agree at i64::MAX: {:?}",
            i64_rep.outcome_of("body_and_ensures_wrap_eq")
        );
        match i64_rep.outcome_of("ensures_plus_one_gt_refuted_at_max") {
            Some(MirVerifyOutcome::Refuted { counterexample, .. }) => {
                assert_eq!(counterexample.get("x").map(|s| s.as_str()), Some("9223372036854775807"));
            }
            other => panic!("ensures result + 1 > result MUST be Refuted at i64::MAX, got {:?}", other),
        }
        assert_eq!(
            i64_rep.outcome_of("requires_plus_one_gt_excludes_max"),
            Some(&MirVerifyOutcome::Proved)
        );
        assert_eq!(
            i64_rep.outcome_of("alias_not_max_excludes_max"),
            Some(&MirVerifyOutcome::Proved)
        );
        match i64_rep.outcome_of("ret_not_max_refuted_at_max") {
            Some(MirVerifyOutcome::Refuted { counterexample, .. }) => {
                assert_eq!(counterexample.get("x").map(|s| s.as_str()), Some("9223372036854775807"));
            }
            other => panic!("ret_not_max_refuted_at_max MUST be Refuted at i64::MAX, got {:?}", other),
        }
        assert!(
            matches!(i64_rep.outcome_of("contract_mul_unbounded_fail_closed"), Some(MirVerifyOutcome::Unknown(_))),
            "overflowing Mul in ensures must fail closed (Unknown), got {:?}",
            i64_rep.outcome_of("contract_mul_unbounded_fail_closed")
        );
        assert!(
            matches!(i64_rep.outcome_of("contract_mul_bounded_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "bounded Mul in ensures must refute 0 == x * x, got {:?}",
            i64_rep.outcome_of("contract_mul_bounded_refuted")
        );
        assert_eq!(
            i64_rep.outcome_of("sq_guarded_branched"),
            Some(&MirVerifyOutcome::Proved),
            "branched guarded square must be Proved (including Z3 4.13.3 nonlinear tactic): {:?}",
            i64_rep.outcome_of("sq_guarded_branched")
        );
    }


    #[test]
    fn mir_verify_milestone2_scalar_match_and_inductive_while_suite() {
        let src = r#"
pub fn match_scalar_proved(x Int) Int
    ensures (x == 1 || x == 2) => result == 10
    ensures (x > 5) => result == 100
    ensures result == 10 || result == 100 || result == -1
{
    match x {
        1 | 2 => 10
        n if n > 5 => 100
        _ => -1
    }
}

pub fn match_guard_fallthrough_refuted(x Int) Int
    ensures result == 100
{
    match x {
        n if n > 0 => 100
        _ => 200
    }
}

pub fn match_bool_exhaustive_proved(b Bool) Int
    ensures (b => result == 1) && (!b => result == 0)
{
    match b {
        true => 1
        false => 0
    }
}

pub fn match_non_exhaustive_unsupported(x Int) Int
    requires x == 1 || x == 2
    ensures result == 10 || result == 20
{
    match x {
        1 => 10
        2 => 20
    }
}

pub fn while_sum_proved(n Int) Int
    requires n >= 0 && n <= 100
    ensures result == n * 2
{
    var i = 0
    var acc = 0
    while i < n
        invariant i >= 0 && i <= n && acc == i * 2
        decreases n - i
    {
        i = i + 1
        acc = acc + 2
    }
    acc
}

pub fn while_sum_alpha_renamed(limit Int) Int
    requires limit >= 0 && limit <= 100
    ensures result == limit * 2
{
    var step = 0
    var total = 0
    while step < limit
        invariant step >= 0 && step <= limit && total == step * 2
        decreases limit - step
    {
        step = step + 1
        total = total + 2
    }
    total
}

pub fn while_invariant_false_never_vacuous(n Int) Int
    requires n >= 0 && n <= 10
    ensures result == 999
{
    var i = 0
    while i < n
        invariant false
        decreases n - i
    {
        i = i + 1
    }
    i
}

pub fn while_broken_base_case(n Int) Int
    requires n >= 0 && n <= 10
    ensures result == n
{
    var i = -1
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        i = i + 1
    }
    i
}

pub fn while_broken_inductive_step(n Int) Int
    requires n == 5
    ensures result == n
{
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        i = i + 2
    }
    i
}

pub fn while_broken_decreases_non_decreasing(n Int) Int
    requires n >= 0 && n <= 10
    ensures result >= 0
{
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        i = i
    }
    i
}

pub fn while_broken_decreases_negative(n Int) Int
    requires n >= 0 && n <= 10
    ensures result >= 0
{
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases -1 - i
    {
        i = i + 1
    }
    i
}

pub fn while_i64_wrap_inside_body_refuted() Int
    ensures result >= 9223372036854775806
{
    var x = 9223372036854775806
    var k = 0
    while k < 3
        invariant k >= 0 && k <= 3 && x >= 9223372036854775806
        decreases 3 - k
    {
        x = x + 1
        k = k + 1
    }
    x
}

pub fn while_continue_proved(n Int) Int
    requires n >= 0 && n <= 100
    ensures result == n
{
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        i = i + 1
        if i == 3 {
            continue
        }
    }
    i
}

pub fn while_continue_breaks_decreases_refuted(n Int) Int
    requires n >= 0 && n <= 100
    ensures result == n
{
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        if i == 3 {
            continue
        }
        i = i + 1
    }
    i
}

pub fn while_break_exact_disjunction_proved() Int
    ensures result == 5 || result == 10
{
    var i = 0
    while i < 10
        invariant i >= 0 && i <= 10
        decreases 10 - i
    {
        i = i + 1
        if i == 5 {
            break
        }
    }
    i
}

pub fn while_break_too_strong_refuted() Int
    ensures result == 10
{
    var i = 0
    while i < 10
        invariant i >= 0 && i <= 10
        decreases 10 - i
    {
        i = i + 1
        if i == 5 {
            break
        }
    }
    i
}

pub fn while_shadowed_loop_slot_proved(n Int) Int
    requires n >= 0 && n <= 50
    ensures result == 999 + n
{
    var i = 999
    let inner_res = {
        var i = 0
        while i < n
            invariant i >= 0 && i <= n
            decreases n - i
        {
            let i = 777
            i = i
            break
        }
        0
    }
    let inner_res2 = {
        var i = 0
        while i < n
            invariant i >= 0 && i <= n
            decreases n - i
        {
            i = i + 1
        }
        i
    }
    i + inner_res + inner_res2
}

pub fn while_early_return_violates_ensures_refuted(n Int, abort Bool) Int
    requires n >= 0 && n <= 20
    ensures result >= 0
{
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        if abort {
            return -1
        }
        i = i + 1
    }
    i
}

pub fn while_missing_decreases_unsupported(n Int) Int
    requires n >= 0 && n <= 10
    ensures result == n
{
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
    {
        i = i + 1
    }
    i
}

pub fn while_nested_unsupported(n Int) Int
    requires n >= 0 && n <= 5
    ensures result >= 0
{
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        var j = 0
        while j < n
            invariant j >= 0 && j <= n
            decreases n - j
        {
            j = j + 1
        }
        i = i + 1
    }
    i
}

pub fn while_side_effect_cond_unsupported(n Int) Int
    requires n >= 0 && n <= 5
    ensures result >= 0
{
    var i = 0
    while { i = i + 1; i <= n }
        invariant i >= 0 && i <= n + 1
        decreases n + 1 - i
    {
        let dummy = i
    }
    i
}

pub fn match_ident_shadows_param_refuted(n Int) Int
    requires n > 0
    ensures result == n
{
    match 1 {
        n => n
    }
}

pub fn match_guard_side_effect_fallthrough_proved(x Int) Int
    ensures result == 11
{
    var s = 1
    match x {
        n if { s = 10; false } => 999
        _ => s + 1
    }
}

pub fn while_decreases_i64_wrap_refuted(n Int) Int
    requires n == 9223372036854775807
    ensures result == n
{
    var i = -1
    while i < n
        invariant i >= -1 && i <= n
        decreases n - i
    {
        i = i + 1
    }
    i
}
"#;
        let prog = parse(src).unwrap();
        let rep = verify_program_via_mir(&prog);

        // Scalar match tests
        assert_eq!(rep.outcome_of("match_scalar_proved"), Some(&MirVerifyOutcome::Proved));
        assert!(
            matches!(rep.outcome_of("match_guard_fallthrough_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "expected Refuted, got {:?}",
            rep.outcome_of("match_guard_fallthrough_refuted")
        );
        assert_eq!(rep.outcome_of("match_bool_exhaustive_proved"), Some(&MirVerifyOutcome::Proved));
        assert!(
            matches!(rep.outcome_of("match_non_exhaustive_unsupported"), Some(MirVerifyOutcome::Unsupported(_))),
            "expected Unsupported for non-exhaustive match, got {:?}",
            rep.outcome_of("match_non_exhaustive_unsupported")
        );

        // Inductive while tests: positive + alpha-renamed pair
        assert_eq!(rep.outcome_of("while_sum_proved"), Some(&MirVerifyOutcome::Proved));
        assert_eq!(rep.outcome_of("while_sum_alpha_renamed"), Some(&MirVerifyOutcome::Proved));

        // Soundness negative tests (base case, vacuity, induction, decreases, overflow, continue, break, early return)
        assert!(
            matches!(rep.outcome_of("while_invariant_false_never_vacuous"), Some(MirVerifyOutcome::Refuted { .. })),
            "`invariant false` MUST be Refuted at base case, NEVER Proved! Got {:?}",
            rep.outcome_of("while_invariant_false_never_vacuous")
        );
        assert!(
            matches!(rep.outcome_of("while_broken_base_case"), Some(MirVerifyOutcome::Refuted { .. })),
            "broken base case must be Refuted, got {:?}",
            rep.outcome_of("while_broken_base_case")
        );
        assert!(
            matches!(rep.outcome_of("while_broken_inductive_step"), Some(MirVerifyOutcome::Refuted { .. })),
            "broken inductive step must be Refuted, got {:?}",
            rep.outcome_of("while_broken_inductive_step")
        );
        assert!(
            matches!(rep.outcome_of("while_broken_decreases_non_decreasing"), Some(MirVerifyOutcome::Refuted { .. })),
            "non-decreasing loop must be Refuted, got {:?}",
            rep.outcome_of("while_broken_decreases_non_decreasing")
        );
        assert!(
            matches!(rep.outcome_of("while_broken_decreases_negative"), Some(MirVerifyOutcome::Refuted { .. })),
            "negative decreases must be Refuted, got {:?}",
            rep.outcome_of("while_broken_decreases_negative")
        );
        assert!(
            matches!(rep.outcome_of("while_i64_wrap_inside_body_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "i64 wrapping overflow inside loop body must be Refuted, got {:?}",
            rep.outcome_of("while_i64_wrap_inside_body_refuted")
        );
        assert_eq!(rep.outcome_of("while_continue_proved"), Some(&MirVerifyOutcome::Proved));
        assert!(
            matches!(rep.outcome_of("while_continue_breaks_decreases_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "`continue` before increment must refute decreases, got {:?}",
            rep.outcome_of("while_continue_breaks_decreases_refuted")
        );
        assert_eq!(rep.outcome_of("while_break_exact_disjunction_proved"), Some(&MirVerifyOutcome::Proved));
        assert!(
            matches!(rep.outcome_of("while_break_too_strong_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "`break` at i==5 must refute `result == 10`, got {:?}",
            rep.outcome_of("while_break_too_strong_refuted")
        );
        assert_eq!(
            rep.outcome_of("while_shadowed_loop_slot_proved"),
            Some(&MirVerifyOutcome::Proved),
            "shadowed loop slots must resolve by lexical identity, got {:?}",
            rep.outcome_of("while_shadowed_loop_slot_proved")
        );
        assert!(
            matches!(rep.outcome_of("while_early_return_violates_ensures_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "early return -1 inside loop must refute result >= 0, got {:?}",
            rep.outcome_of("while_early_return_violates_ensures_refuted")
        );

        // Fail-Closed Unsupported loop boundaries
        assert!(
            matches!(rep.outcome_of("while_missing_decreases_unsupported"), Some(MirVerifyOutcome::Unsupported(_))),
            "missing decreases must be Unsupported, got {:?}",
            rep.outcome_of("while_missing_decreases_unsupported")
        );
        assert!(
            matches!(rep.outcome_of("while_nested_unsupported"), Some(MirVerifyOutcome::Unsupported(_))),
            "nested while must be Unsupported, got {:?}",
            rep.outcome_of("while_nested_unsupported")
        );
        assert!(
            matches!(rep.outcome_of("while_side_effect_cond_unsupported"), Some(MirVerifyOutcome::Unsupported(_))),
            "side-effecting while cond must be Unsupported, got {:?}",
            rep.outcome_of("while_side_effect_cond_unsupported")
        );

        // Adversarial boundary & lexical isolation checks
        assert!(
            matches!(rep.outcome_of("match_ident_shadows_param_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "match binding `n` shadowing param `n` must refute `result == n`, got {:?}",
            rep.outcome_of("match_ident_shadows_param_refuted")
        );
        assert_eq!(
            rep.outcome_of("match_guard_side_effect_fallthrough_proved"),
            Some(&MirVerifyOutcome::Proved),
            "side effect in failed match guard must persist into fallback arm, got {:?}",
            rep.outcome_of("match_guard_side_effect_fallthrough_proved")
        );
        assert!(
            matches!(rep.outcome_of("while_decreases_i64_wrap_refuted"), Some(MirVerifyOutcome::Refuted { .. })),
            "wrapping `decreases` (`i64::MAX - (-1) == i64::MIN`) must be Refuted, got {:?}",
            rep.outcome_of("while_decreases_i64_wrap_refuted")
        );
    }


    #[test]
    fn mir_verify_round14_zero_iter_unconfirmed_standalone_loop_and_pure_cond_bindings() {
        let src = r#"
// P1-2a: Zero-iteration loop must preserve entry state (`i == 0`), NEVER report unreachable widened state as Refuted!
pub fn while_false_zero_iter_proved() Int
    ensures result == 0
{
    var i = 0
    while false
        invariant true
        decreases 0
    {
        i = 1
    }
    i
}

// P1-2b: Conditional 0-iteration loop preserves exact entry value `i == 7` when `x <= 0`.
pub fn while_cond_zero_iter_entry_proved(x Int) Int
    requires x <= 0
    ensures result == 7
{
    var i = 7
    while x > 0
        invariant i >= 0
        decreases x
    {
        i = 0
    }
    i
}

// P1-2c: Early return inside an unreachable `while false` body is unreachable.
pub fn while_false_early_return_unreachable_proved() Int
    ensures result == 0
{
    var i = 0
    while false
        invariant true
        decreases 0
    {
        return -1
    }
    i
}

// P1-2d: Weak invariant (`i >= 0`) proves termination (`10 - i >= 0`), cannot prove `result == 10`
// because exit state allows `i >= 10`, BUT concrete execution DOES return 10 -> MUST return `Unknown`,
// NEVER a bogus `Refuted` counterexample!
pub fn while_weak_invariant_returns_unknown_not_refuted() Int
    ensures result == 10
{
    var i = 0
    while i < 10
        invariant i >= 0
        decreases 10 - i
    {
        i = i + 1
    }
    i
}

// P1-2d2: Even weaker `invariant true` fails `decreases 10 - i >= 0` due to unreachable `i = i64::MIN`;
// concrete execution never violates `decreases`, so it MUST also return `Unknown`, NEVER `Refuted`!
pub fn while_true_invariant_returns_unknown_not_refuted() Int
    ensures result == 10
{
    var i = 0
    while i < 10
        invariant true
        decreases 10 - i
    {
        i = i + 1
    }
    i
}

// P1-2e: Weak invariant (`i >= 0`) with genuinely FALSE `ensures result == 9` IS confirmed by
// concrete execution (`result == 10`), reporting confirmed `result = 10` (not widened `11`)!
pub fn while_weak_inv_real_bug_confirmed_refuted() Int
    ensures result == 9
{
    var i = 0
    while i < 10
        invariant i >= 0
        decreases 10 - i
    {
        i = i + 1
    }
    i
}

// P2-2a: Standalone loop obligation in a function with NO `ensures` and NO return refinement MUST NOT be skipped!
pub fn standalone_loop_invariant_false() Int {
    var i = 0
    while i < 5
        invariant false
        decreases 5 - i
    {
        i = i + 1
    }
    i
}

// P2-2b: Standalone valid loop obligation with NO `ensures` MUST be verified and return `Proved`.
pub fn standalone_loop_valid(n Int) Int
    requires n >= 0 && n <= 20
{
    var i = 0
    while i < n
        invariant i >= 0 && i <= n
        decreases n - i
    {
        i = i + 1
    }
    i
}

// P2-3a/b/c: Pure local bindings inside `while` condition (`match` binding and block `let`) MUST NOT be
// rejected as loop-condition side effects!
pub fn countdown_plain(n Int) Int
    requires n >= 0 && n <= 20
    ensures result == 0
{
    var i = n
    while i > 0
        invariant i >= 0
        decreases i
    {
        i = i - 1
    }
    i
}

pub fn countdown_match_cond(n Int) Int
    requires n >= 0 && n <= 20
    ensures result == 0
{
    var i = n
    while match i { v => v > 0 }
        invariant i >= 0
        decreases i
    {
        i = i - 1
    }
    i
}

pub fn countdown_let_cond(n Int) Int
    requires n >= 0 && n <= 20
    ensures result == 0
{
    var i = n
    while { let j = i; j > 0 }
        invariant i >= 0
        decreases i
    {
        i = i - 1
    }
    i
}

// P2-3d: Actual mutation of outer slot inside `while` condition MUST STILL be rejected as Unsupported.
pub fn countdown_mutating_cond(n Int) Int
    requires n >= 0 && n <= 20
    ensures result >= -1
{
    var i = n
    while { i = i - 1; i >= 0 }
        invariant i >= -1
        decreases i + 1
    {
        discard i
    }
    i
}
"#;
        let prog = parse(src).expect("parse round14 mir_verify suite");
        let rep = verify_program_via_mir(&prog);

        assert_eq!(rep.outcome_of("while_false_zero_iter_proved"), Some(&MirVerifyOutcome::Proved));
        assert_eq!(rep.outcome_of("while_cond_zero_iter_entry_proved"), Some(&MirVerifyOutcome::Proved));
        assert_eq!(rep.outcome_of("while_false_early_return_unreachable_proved"), Some(&MirVerifyOutcome::Proved));
        assert!(
            matches!(
                rep.outcome_of("while_weak_invariant_returns_unknown_not_refuted"),
                Some(MirVerifyOutcome::Unknown(_))
            ),
            "weak invariant on true contract MUST be Unknown (never false Refuted), got {:?}",
            rep.outcome_of("while_weak_invariant_returns_unknown_not_refuted")
        );
        assert!(
            matches!(
                rep.outcome_of("while_true_invariant_returns_unknown_not_refuted"),
                Some(MirVerifyOutcome::Unknown(_))
            ),
            "`invariant true` on true contract MUST be Unknown (never false Refuted), got {:?}",
            rep.outcome_of("while_true_invariant_returns_unknown_not_refuted")
        );
        match rep.outcome_of("while_weak_inv_real_bug_confirmed_refuted") {
            Some(MirVerifyOutcome::Refuted { counterexample, .. }) => {
                assert_eq!(
                    counterexample.get("result").map(|s| s.as_str()),
                    Some("10"),
                    "confirmed counterexample must carry actual concrete result 10, got {:?}",
                    counterexample
                );
            }
            other => panic!("expected confirmed Refuted with result=10, got {:?}", other),
        }

        // P2-2 standalone loop obligations
        assert!(
            matches!(
                rep.outcome_of("standalone_loop_invariant_false"),
                Some(MirVerifyOutcome::Refuted { .. })
            ),
            "standalone `invariant false` without `ensures` must be checked & Refuted, got {:?}",
            rep.outcome_of("standalone_loop_invariant_false")
        );
        assert_eq!(
            rep.outcome_of("standalone_loop_valid"),
            Some(&MirVerifyOutcome::Proved),
            "standalone valid loop without `ensures` must be checked & Proved, got {:?}",
            rep.outcome_of("standalone_loop_valid")
        );

        // P2-3 pure bindings vs outer mutation in `while` condition + MIR eval parity
        assert_eq!(rep.outcome_of("countdown_plain"), Some(&MirVerifyOutcome::Proved));
        assert_eq!(rep.outcome_of("countdown_match_cond"), Some(&MirVerifyOutcome::Proved));
        assert_eq!(rep.outcome_of("countdown_let_cond"), Some(&MirVerifyOutcome::Proved));
        assert!(
            matches!(
                rep.outcome_of("countdown_mutating_cond"),
                Some(MirVerifyOutcome::Unsupported(_))
            ),
            "mutating outer slot in while cond must stay Unsupported, got {:?}",
            rep.outcome_of("countdown_mutating_cond")
        );
        let mir = taut_mir::lower_program_to_mir(&prog);
        for fname in ["countdown_plain", "countdown_match_cond", "countdown_let_cond"] {
            let v = taut_mir::eval_mir_fn(&mir, fname, &[taut_mir::eval::MirValue::Int(7)])
                .unwrap_or_else(|e| panic!("eval {} failed: {}", fname, e));
            assert_eq!(v, taut_mir::eval::MirValue::Int(0), "{} must evaluate to 0", fname);
        }
        assert_eq!(
            taut_mir::eval_mir_fn(&mir, "while_false_zero_iter_proved", &[]).unwrap(),
            taut_mir::eval::MirValue::Int(0)
        );
    }


    #[test]
    fn mir_verify_round15_nested_loop_spec_discovery_and_spec_div_fault_confirmation() {
        let src = r#"
pub type BadDiv = Int where 1 / self > 0

pub fn plain_helper(x Int) Int {
    x + 1
}

// P2-1a: Standalone loop spec wrapped inside `(...) as Int` is now verified in Milestone 3 (Refuted!),
// while wrapping inside an unsupported cast `(...) as UInt64` MUST enter report as Unsupported, NOT None!
pub fn loop_spec_in_cast() Int {
    ({
        var i = 0
        while i < 5
            invariant false
            decreases 5 - i
        {
            i = i + 1
        }
        i
    }) as Int
}

pub fn loop_spec_in_unsupported_cast() Int {
    (({
        var i = 0
        while i < 5
            invariant false
            decreases 5 - i
        {
            i = i + 1
        }
        i
    }) as UInt64) as Int
}

// P2-1b: Standalone loop spec wrapped inside Tuple / Call / Assert MUST enter report as Unsupported!
pub fn loop_spec_in_tuple() Int {
    let t = ({
        var i = 0
        while i < 5
            invariant false
            decreases 5 - i
        {
            i = i + 1
        }
        i
    }, 1)
    t.0
}

pub fn loop_spec_in_call() Int {
    plain_helper({
        var i = 0
        while i < 5
            invariant false
            decreases 5 - i
        {
            i = i + 1
        }
        i
    })
}

pub fn loop_spec_in_assert() Int {
    assert {
        var i = 0
        while i < 5
            invariant false
            decreases 5 - i
        {
            i = i + 1
        }
        i == 0
    }
    0
}

// P2-2a: Direct invariant div-by-zero -> Refuted
pub fn inv_base_div_zero_direct() Int {
    var i = 0
    while i < 1
        invariant 1 / i > 0
        decreases 1 - i
    {
        i = i + 1
    }
    i
}

// P2-2b: Same invariant div-by-zero preceded by a 0-iteration `while false` -> MUST still be Refuted!
pub fn inv_base_div_zero_after_zero_iter_loop() Int {
    var i = 0
    while false
        invariant true
        decreases 0
    {
        i = 1
    }
    while i < 1
        invariant 1 / i > 0
        decreases 1 - i
    {
        i = i + 1
    }
    i
}

// P2-2c: Reachable loop-step invariant div-by-zero on backedge -> Refuted
pub fn inv_step_div_zero_after_loop() Int {
    var i = 1
    while false
        invariant true
        decreases 0
    {
        i = 2
    }
    while i > 0
        invariant 1 / i >= 0
        decreases i
    {
        i = i - 1
    }
    i
}

// P2-2d: Reachable `decreases` pre-state div-by-zero on backedge -> Refuted
pub fn dec_pre_div_zero_after_loop() Int {
    var i = 0
    while false
        invariant true
        decreases 0
    {
        i = 1
    }
    while i < 1
        invariant true
        decreases 1 / i
    {
        i = i + 1
    }
    i
}

// P2-2e: Reachable `decreases` post-state div-by-zero on backedge -> Refuted
pub fn dec_post_div_zero_after_loop() Int {
    var i = 1
    while false
        invariant true
        decreases 0
    {
        i = 2
    }
    while i > 0
        invariant i >= 0
        decreases 1 / i
    {
        i = i - 1
    }
    i
}

// P2-2f: Reachable `ensures` div-by-zero after loop -> Refuted (with concrete result=0)
pub fn ensures_div_zero_after_loop() Int
    ensures 1 / result > 0
{
    var i = 0
    while false
        invariant true
        decreases 0
    {
        i = 1
    }
    i
}

// P2-2g: Reachable return-type refinement div-by-zero after loop -> Refuted (with concrete result=0)
pub fn ret_alias_div_zero_after_loop() BadDiv {
    var i = 0
    while false
        invariant true
        decreases 0
    {
        i = 1
    }
    i
}

// P2-2h: Unentered 0-iteration loop with `decreases 1 / i` at `i = 0` MUST stay Proved (no spurious DivFault)
pub fn zero_iter_decreases_div_zero_stays_proved() Int
    ensures result == 0
{
    var i = 0
    while i > 0
        invariant i >= 0
        decreases 1 / i
    {
        i = i - 1
    }
    i
}

// P2-2i: Widened unreachable `i == 0` causes solver to flag `1 / i >= 0`, but concrete trace
// keeps `i == 1` everywhere -> MUST stay Unknown (never false Refuted)!
pub fn unreachable_widened_inv_div_zero_stays_unknown() Int {
    var i = 1
    var k = 0
    while k < 5
        invariant k >= 0 && k <= 5
        decreases 5 - k
    {
        if k < 0 {
            i = 0
        }
        k = k + 1
    }
    while k < 6
        invariant 1 / i >= 0
        decreases 6 - k
    {
        k = k + 1
    }
    i
}

// P2-2j: Three-loop cross-site regression:
// Loop 1 widens `i` (concrete `i == 1`), Loop 2 checks `invariant 1 / i >= 0` (unreachable widened 0),
// Loop 3 has a REAL `invariant 1 / z >= 0` with `z == 0`.
// Concrete confirmation MUST NOT confirm Loop 2's obligation using Loop 3's div-by-zero!
pub fn three_loop_later_div_zero_must_not_refute_earlier_loop() Int {
    var i = 1
    var k = 0
    var z = 0
    while k < 5
        invariant k >= 0 && k <= 5
        decreases 5 - k
    {
        if k < 0 {
            i = 0
        }
        k = k + 1
    }
    while k < 6
        invariant 1 / i >= 0
        decreases 6 - k
    {
        k = k + 1
    }
    while k < 7
        invariant 1 / z >= 0
        decreases 7 - k
    {
        k = k + 1
    }
    i
}

// P2-2k: Two divisions in the SAME invariant: `1 / i >= 0 && 1 / z >= 0` where `1 / i` is only
// widened to 0 (concrete `i == 1`) while `1 / z` genuinely faults (`z == 0`).
// Checking `1 / i` MUST NOT be falsely confirmed as Refuted using the span of `1 / z`!
pub fn same_inv_two_divs_must_match_exact_span() Int {
    var i = 1
    var k = 0
    var z = 0
    while k < 5
        invariant k >= 0 && k <= 5
        decreases 5 - k
    {
        if k < 0 {
            i = 0
        }
        k = k + 1
    }
    while k < 6
        invariant 1 / i >= 0 && 1 / z >= 0
        decreases 6 - k
    {
        k = k + 1
    }
    i
}

// P2-2l: Real MIR body division-by-zero after a loop MUST still be confirmed (same MirInst site)!
pub fn body_div_zero_after_loop_confirmed() Int
    ensures result >= 0
{
    var i = 0
    while false
        invariant true
        decreases 0
    {
        i = 1
    }
    1 / i
}
"#;
        let prog = parse(src).expect("parse round15 mir_verify suite");
        let rep = verify_program_via_mir(&prog);

        assert_eq!(rep.outcome_of("plain_helper"), None);

        // P2-1: `(...) as Int` now enters and verifies `invariant false` -> Refuted!
        // All remaining unsupported wrappers MUST enter the report as Unsupported (never None).
        assert!(
            matches!(rep.outcome_of("loop_spec_in_cast"), Some(MirVerifyOutcome::Refuted { .. })),
            "P2-1 Milestone 3: `loop_spec_in_cast` with `invariant false` should now be Refuted, got {:?}",
            rep.outcome_of("loop_spec_in_cast")
        );
        for fname in [
            "loop_spec_in_unsupported_cast",
            "loop_spec_in_tuple",
            "loop_spec_in_call",
            "loop_spec_in_assert",
        ] {
            assert!(
                matches!(rep.outcome_of(fname), Some(MirVerifyOutcome::Unsupported(_))),
                "P2-1 regression: `{}` with nested loop spec must report Unsupported (not None), got {:?}",
                fname,
                rep.outcome_of(fname)
            );
        }

        // P2-2: All reachable spec div-by-zero errors MUST report Refuted (never Unknown)
        for fname in [
            "inv_base_div_zero_direct",
            "inv_base_div_zero_after_zero_iter_loop",
            "inv_step_div_zero_after_loop",
            "dec_pre_div_zero_after_loop",
            "dec_post_div_zero_after_loop",
            "body_div_zero_after_loop_confirmed",
        ] {
            assert!(
                matches!(rep.outcome_of(fname), Some(MirVerifyOutcome::Refuted { .. })),
                "P2-2 regression: `{}` reachable div-by-zero must return Refuted, got {:?}",
                fname,
                rep.outcome_of(fname)
            );
        }
        for fname in ["ensures_div_zero_after_loop", "ret_alias_div_zero_after_loop"] {
            match rep.outcome_of(fname) {
                Some(MirVerifyOutcome::Refuted { counterexample, .. }) => {
                    assert_eq!(
                        counterexample.get("result").map(|s| s.as_str()),
                        Some("0"),
                        "`{}` must report confirmed concrete result=0, got {:?}",
                        fname,
                        counterexample
                    );
                }
                other => panic!(
                    "P2-2 regression: `{}` must return Refuted with result=0, got {:?}",
                    fname, other
                ),
            }
        }
        assert_eq!(
            rep.outcome_of("zero_iter_decreases_div_zero_stays_proved"),
            Some(&MirVerifyOutcome::Proved),
            "0-iter loop with `decreases 1 / i` must stay Proved"
        );
        for fname in [
            "unreachable_widened_inv_div_zero_stays_unknown",
            "three_loop_later_div_zero_must_not_refute_earlier_loop",
            "same_inv_two_divs_must_match_exact_span",
        ] {
            assert!(
                matches!(rep.outcome_of(fname), Some(MirVerifyOutcome::Unknown(_))),
                "cross-site / unreachable widened div-by-zero `{}` must stay Unknown (never blame earlier site), got {:?}",
                fname,
                rep.outcome_of(fname)
            );
        }
    }


    #[test]
    fn mir_verify_milestone3_casts_records_and_pure_calls_suite() {
        let src = r#"
pub type Pos = Int where self > 0

pub record Point {
    x Int
    y Int
}

pub record BytePair {
    lo UInt8
    hi UInt8
}

pub record BadInvRec {
    x Int
    where x >= 0
}

// --- 1. Exact two's-complement scalar integer casts & narrow widths ---
pub fn cast_u8_wrap_proved() Int
    ensures result == 0
{
    (256 as UInt8) as Int
}

pub fn cast_neg1_u8_proved() Int
    ensures result == 255
{
    (-1 as UInt8) as Int
}

pub fn cast_128_i8_proved() Int
    ensures result == -128
{
    (128 as Int8) as Int
}

pub fn cast_u8_range_proved(x Int) Int
    ensures result >= 0 && result <= 255
{
    (x as UInt8) as Int
}

pub fn cast_i16_range_proved(x Int) Int
    ensures result >= -32768 && result <= 32767
{
    (x as Int16) as Int
}

pub fn narrow_u8_add_proved(a UInt8, b UInt8) Int
    ensures result >= 0 && result <= 255
{
    (a + b) as Int
}

pub fn narrow_u8_inc_wraps_refuted(a UInt8) Int
    ensures result > (a as Int)
{
    (a + (1 as UInt8)) as Int
}

pub fn narrow_i8_after_loop_refuted(a Int8) Int
    ensures a + 1 == (a as Int) + 1
{
    var k = 0
    while false
        invariant true
        decreases 0
    {
        k = 1
    }
    a as Int
}

pub fn refined_alias_cast_unsupported(x Int) Int
    ensures result > 0
{
    (x as Pos) as Int
}

// --- 2. Flat scalar records, value semantics, branch merges & loop mutation ---
pub fn record_value_copy_proved(x Int, y Int) Int
    requires x >= -1000 && x <= 1000 && y >= -1000 && y <= 1000
    ensures result == x + 100 + y + 5
{
    let a = Point { x = x, y = y }
    var b = a
    b.x = 100
    b.y += 5
    a.x + b.x + b.y
}

pub fn record_swap_proved(p Point) Point
    ensures result.x == p.y && result.y == p.x
{
    Point { x = p.y, y = p.x }
}

pub fn record_swap_bug_refuted(p Point) Point
    ensures result.x == p.x
{
    Point { x = p.y, y = p.x }
}

pub fn record_branch_merge_proved(flag Bool) Int
    ensures result == 10 || result == 20
{
    let p = if flag { Point { x = 4, y = 6 } } else { Point { x = 9, y = 11 } }
    p.x + p.y
}

pub fn record_while_loop_proved(n Int) Int
    requires n >= 0 && n <= 1000
    ensures result == n + n
{
    var p = Point { x = 0, y = 0 }
    while p.x < n
        invariant p.x >= 0 && p.x <= n && p.y == p.x + p.x
        decreases n - p.x
    {
        p.x += 1
        p.y += 2
    }
    p.y
}

pub fn record_narrow_field_proved(x Int) Int
    ensures result >= 0 && result <= 255
{
    let bp = BytePair { lo = x as UInt8, hi = 0 as UInt8 }
    bp.lo as Int
}

pub fn record_with_invariant_unsupported(r BadInvRec) Int
    ensures result >= 0
{
    r.x
}

// --- 3. Interprocedural pure fn calls with contract summaries & concrete confirmation ---
pub pure fn double_nonneg(x Int) Int
    requires x >= 0 && x <= 1000
    ensures result == x + x
{
    x + x
}

pub pure fn shift_point(p Point, dx Int) Point
    requires p.x >= -1000 && p.x <= 1000 && dx >= -1000 && dx <= 1000
    ensures result.x == p.x + dx && result.y == p.y
{
    Point { x = p.x + dx, y = p.y }
}

pub pure fn need_pos(x Pos) Int
    ensures result == x
{
    x
}

pub pure fn weak_five() Int
    ensures result >= 0
{
    5
}

pub pure fn absurd_callee(x Int) Int
    requires x > 0
    ensures false
{
    0
}

pub fn impure_helper(x Int) Int {
    x + 1
}

pub pure fn rec_self(n Int) Int
    ensures result == 0
{
    if n <= 0 { 0 } else { rec_self(n - 1) }
}

pub pure fn mut_ping(n Int) Int
    ensures result == 0
{
    if n <= 0 { 0 } else { mut_pong(n - 1) }
}

pub pure fn mut_pong(n Int) Int
    ensures result == 0
{
    if n <= 0 { 0 } else { mut_ping(n - 1) }
}

pub fn caller_double_proved(a Int) Int
    requires a >= 0 && a <= 500
    ensures result == a + a + 1
{
    double_nonneg(a) + 1
}

pub fn caller_shift_record_proved(p Point) Int
    requires p.x >= 0 && p.x <= 100 && p.y >= 0 && p.y <= 100
    ensures result == p.x + 10 + p.y
{
    let q = shift_point(p, 10)
    q.x + q.y
}

pub fn caller_violates_requires_refuted(a Int) Int
    ensures result >= 0
{
    double_nonneg(a)
}

pub fn caller_violates_alias_param_refuted(a Int) Int
    ensures result >= 0
{
    need_pos(a)
}

// Weak callee contract `result >= 0` cannot prove `result == 5`,
// MUST return Unknown (NEVER spurious Refuted) because concrete execution returns 5!
pub fn caller_weak_summary_stays_unknown() Int
    ensures result == 5
{
    weak_five()
}

// Real bug after weak callee contract MUST be confirmed Refuted with concrete result=5!
pub fn caller_weak_summary_real_bug_refuted() Int
    ensures result == 99
{
    weak_five()
}

// Conservative extension: callee's `ensures false` MUST NOT vacuously prove callee's `requires x > 0`!
pub fn caller_absurd_callee_still_refutes_precond() Int
    ensures result == 0
{
    absurd_callee(-1)
}

pub fn caller_impure_unsupported(x Int) Int
    ensures result == x + 1
{
    impure_helper(x)
}
"#;
        let prog = parse(src).expect("parse Milestone 3 mir_verify suite");
        let rep = verify_program_via_mir(&prog);

        // 1. Casts & narrow ints
        for fname in [
            "cast_u8_wrap_proved",
            "cast_neg1_u8_proved",
            "cast_128_i8_proved",
            "cast_u8_range_proved",
            "cast_i16_range_proved",
            "narrow_u8_add_proved",
        ] {
            assert_eq!(
                rep.outcome_of(fname),
                Some(&MirVerifyOutcome::Proved),
                "`{}` must be Proved, got {:?}",
                fname,
                rep.outcome_of(fname)
            );
        }
        match rep.outcome_of("narrow_u8_inc_wraps_refuted") {
            Some(MirVerifyOutcome::Refuted { counterexample, .. }) => {
                assert_eq!(counterexample.get("a").map(|s| s.as_str()), Some("255"));
            }
            other => panic!("narrow_u8_inc_wraps_refuted must be Refuted at a=255, got {:?}", other),
        }
        match rep.outcome_of("narrow_i8_after_loop_refuted") {
            Some(MirVerifyOutcome::Refuted { counterexample, .. }) => {
                assert_eq!(counterexample.get("a").map(|s| s.as_str()), Some("127"));
            }
            other => panic!("narrow_i8_after_loop_refuted must be Refuted at a=127, got {:?}", other),
        }
        assert!(
            matches!(
                rep.outcome_of("refined_alias_cast_unsupported"),
                Some(MirVerifyOutcome::Unsupported(_))
            ),
            "refined alias cast must stay Unsupported, got {:?}",
            rep.outcome_of("refined_alias_cast_unsupported")
        );

        // 2. Records
        for fname in [
            "record_value_copy_proved",
            "record_swap_proved",
            "record_branch_merge_proved",
            "record_while_loop_proved",
            "record_narrow_field_proved",
        ] {
            assert_eq!(
                rep.outcome_of(fname),
                Some(&MirVerifyOutcome::Proved),
                "`{}` must be Proved, got {:?}",
                fname,
                rep.outcome_of(fname)
            );
        }
        assert!(
            matches!(
                rep.outcome_of("record_swap_bug_refuted"),
                Some(MirVerifyOutcome::Refuted { .. })
            ),
            "record_swap_bug_refuted must be Refuted, got {:?}",
            rep.outcome_of("record_swap_bug_refuted")
        );
        assert!(
            matches!(
                rep.outcome_of("record_with_invariant_unsupported"),
                Some(MirVerifyOutcome::Unsupported(_))
            ),
            "record with invariant must stay Unsupported, got {:?}",
            rep.outcome_of("record_with_invariant_unsupported")
        );

        // 3. Interprocedural pure calls
        for fname in [
            "double_nonneg",
            "shift_point",
            "need_pos",
            "weak_five",
            "caller_double_proved",
            "caller_shift_record_proved",
        ] {
            assert_eq!(
                rep.outcome_of(fname),
                Some(&MirVerifyOutcome::Proved),
                "`{}` must be Proved, got {:?}",
                fname,
                rep.outcome_of(fname)
            );
        }
        for fname in [
            "caller_violates_requires_refuted",
            "caller_violates_alias_param_refuted",
            "caller_absurd_callee_still_refutes_precond",
        ] {
            assert!(
                matches!(rep.outcome_of(fname), Some(MirVerifyOutcome::Refuted { .. })),
                "`{}` must be Refuted, got {:?}",
                fname,
                rep.outcome_of(fname)
            );
        }
        assert!(
            matches!(
                rep.outcome_of("caller_weak_summary_stays_unknown"),
                Some(MirVerifyOutcome::Unknown(_))
            ),
            "weak callee contract on true caller ensures MUST be Unknown (never spurious Refuted), got {:?}",
            rep.outcome_of("caller_weak_summary_stays_unknown")
        );
        match rep.outcome_of("caller_weak_summary_real_bug_refuted") {
            Some(MirVerifyOutcome::Refuted { counterexample, .. }) => {
                assert_eq!(counterexample.get("result").map(|s| s.as_str()), Some("5"));
            }
            other => panic!(
                "caller_weak_summary_real_bug_refuted must be Refuted with result=5, got {:?}",
                other
            ),
        }
        for fname in ["rec_self", "mut_ping", "mut_pong", "caller_impure_unsupported"] {
            assert!(
                matches!(rep.outcome_of(fname), Some(MirVerifyOutcome::Unsupported(_))),
                "`{}` must stay Unsupported, got {:?}",
                fname,
                rep.outcome_of(fname)
            );
        }
    }


    #[test]
    fn gpu_barriers_use_conversion_and_guard_exit_semantics() {
        let cases = [
            ("let n = 16777216 + gpu_local_id_x(); let d = ((n as Float32) as Int) - n; if d == 0 { discard gpu_barrier() }", "E0842"),
            ("var x = 0; match 0 { _ if { x = gpu_local_id_x(); false } => {} _ => { if x == 0 { discard gpu_barrier() } } }", "E0842"),
            ("match 0 { _ if { if gpu_local_id_x() == 0 { return }; false } => {} _ => { discard gpu_barrier() } }", "E0842"),
            ("var x = gpu_global_id_x(); match 0 { _ if { x = 0; false } => {} _ => { out[x] = 1.0 as Float32 } }", "E0843"),
            ("var x = 0; x += { x = gpu_local_id_x(); 0 }; if x == 0 { discard gpu_barrier() }", "E0842"),
            ("var x = 0; while { x = gpu_local_id_x(); false } { x = 0 }; if x == 0 { discard gpu_barrier() }", "E0842"),
            ("match (1, 2) { 1 => {} _ => {} }", "E0844"),
            ("let pair = (1, 2); let x = match pair { v => v.1 }; out[gpu_global_id_x()] = x as Float32", "E0844"),
        ];
        for (body, code) in cases {
            let src = format!("import std.nn.gpu\n@gpu.kernel\npub fn probe(inout out List[Float32]) {{ {body} }}");
            let report = check_program(&parse(&src).unwrap());
            assert!(report.diagnostics.iter().any(|d| d.code == code), "{body}: {:?}", report.diagnostics);
            if code == "E0842" {
                assert!(!report.proofs.iter().any(|p| p.obligation.contains("barrier-uniformity")));
            }
        }
    }


    #[test]
    fn portable_kernel_rejects_binary64_storage_and_intermediates() {
        let fixtures = [
            ("", "inout out List[Float32]", "let i = gpu_global_id_x(); out[i] = (((16777216 + i) as Float64) - 16777216.0) as Float32"),
            ("", "inout out List[Float32]", "let x = 16777217.0; out[gpu_global_id_x()] = x as Float32"),
            ("", "inout out List[Float32]", "out[gpu_global_id_x()] = (16777217.0 - 16777216.0) as Float32"),
            ("", "inout out List[Float32]", "let v Float64 = 2.0; out[gpu_global_id_x()] = v as Float32"),
            ("type Wide = Float", "input List[Wide], inout out List[Float32]", "let i = gpu_global_id_x(); out[i] = input[i] as Float32"),
            ("@gpu.struct(\"std430\")\npub record Cell { value Float64 }", "input List[Cell], inout out List[Float32]", "let i = gpu_global_id_x(); out[i] = input[i].value as Float32"),
        ];
        for (declarations, params, body) in fixtures {
            let src = format!("import std.nn.gpu\n{declarations}\n@gpu.kernel\npub fn probe({params}) {{ {body} }}");
            let report = check_program(&parse(&src).unwrap());
            assert!(report.diagnostics.iter().any(|d| d.code == "E0844" && d.message.contains("Float64")), "{src}: {:?}", report.diagnostics);
        }
        let src = "import std.nn.gpu\n@gpu.kernel\npub fn probe(input List[Float32], inout out List[Float32]) { let i = gpu_global_id_x(); out[i] = input[i] + 1.0 }\npub fn host(x Float64) Float64 { x + 1.0 }";
        let report = check_program(&parse(src).unwrap());
        assert!(report.ok, "{:?}", report.diagnostics);
    }

    #[test]
    fn round5_b1_repr_int_enum_type_isolation_exhaustiveness_and_discriminant_validation() {
        // Positive: integer-backed enum with explicit & auto-incrementing discriminants,
        // exhaustive match, `as Int32` / `as Int` cast, List[Op], and exact `size_of` / `align_of`.
        let ok_src = r#"
import std.ffi

@ffi.repr(Int32)
pub enum Op {
    Add = 10
    Sub
    Mul = 20
    Div
}

@ffi.repr(UInt8)
pub enum Flag {
    Off = 0
    On = 1
    Sticky = 255
}

pub fn op_weight(op Op) Int {
    match op {
        Op.Add | Op.Sub => 1
        Op.Mul => 2
        Op.Div => 3
    }
}

pub fn op_code(op Op) Int32 {
    op as Int32
}

pub fn demo() Int {
    let xs List[Op] = [Op.Add, Op.Sub, Op.Mul, Op.Div]
    let f Flag = Flag.Sticky
    let sz = (size_of[Op]() as Int) + (size_of[Flag]() as Int)
    op_weight(xs[0]) + (op_code(Op.Div) as Int) + (f as Int) + sz
}
"#;
        let rep = check_program(&parse(ok_src).expect("parse repr-int enum"));
        assert!(rep.ok, "valid @ffi.repr(Int32) enum failed verify: {:?}", rep.diagnostics);

        // Negative 1: Strong type isolation (cannot implicitly assign Op to Int32)
        let bad_iso = r#"
import std.ffi
@ffi.repr(Int32)
pub enum Op { Add = 10, Sub = 11 }
pub fn bad() Int32 { Op.Add }
"#;
        let r = check_program(&parse(bad_iso).unwrap());
        assert!(!r.ok && r.diagnostics.iter().any(|d| d.code == "E0205"), "expected E0205 type isolation: {:?}", r.diagnostics);

        // Negative 2: Maranget exhaustiveness (missing Op.Mul)
        let bad_exh = r#"
import std.ffi
@ffi.repr(Int32)
pub enum Op { Add = 10, Sub = 11, Mul = 12 }
pub fn bad(op Op) Int {
    match op {
        Op.Add => 1
        Op.Sub => 2
    }
}
"#;
        let r = check_program(&parse(bad_exh).unwrap());
        assert!(!r.ok && r.diagnostics.iter().any(|d| d.code == "E0301"), "expected E0301 non-exhaustive match: {:?}", r.diagnostics);

        // Negative 3: Duplicate discriminant
        let bad_dup = r#"
import std.ffi
@ffi.repr(Int32)
pub enum Op { Add = 10, Sub, Clash = 11 }
"#;
        let r = check_program(&parse(bad_dup).unwrap());
        assert!(!r.ok && r.diagnostics.iter().any(|d| d.code == "E0201" && d.message.contains("duplicate discriminant")), "expected E0201 duplicate discriminant: {:?}", r.diagnostics);

        // Negative 4: Out-of-range discriminant for UInt8 (256)
        let bad_range = r#"
import std.ffi
@ffi.repr(UInt8)
pub enum Flag { High = 255, Overflow }
"#;
        let r = check_program(&parse(bad_range).unwrap());
        assert!(!r.ok && r.diagnostics.iter().any(|d| d.code == "E0201" && d.message.contains("does not fit")), "expected E0201 out-of-range discriminant: {:?}", r.diagnostics);

        // Negative 5: Payload variant rejected on @ffi.repr(Int32)
        let bad_payload = r#"
import std.ffi
@ffi.repr(Int32)
pub enum Op { Add = 1, Imm(Int32) }
"#;
        let r = check_program(&parse(bad_payload).unwrap());
        assert!(!r.ok && r.diagnostics.iter().any(|d| d.code == "E0201" && d.message.contains("payload")), "expected E0201 payload variant rejection: {:?}", r.diagnostics);

        // Negative 6: Soundness — cannot forge an enum via `x as Op` from arbitrary Int32
        let bad_forge = r#"
import std.ffi
@ffi.repr(Int32)
pub enum Op { Add = 10, Sub = 11 }
pub fn bad(x Int32) Op { x as Op }
"#;
        let r = check_program(&parse(bad_forge).unwrap());
        assert!(!r.ok && r.diagnostics.iter().any(|d| d.code == "E0205"), "expected E0205 rejecting Int32 as Op forge: {:?}", r.diagnostics);
    }
