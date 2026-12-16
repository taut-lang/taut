use taut_syntax::parse;
use taut_verify::check_program;

fn check_src(src: &str) -> taut_verify::CheckReport {
    let prog = parse(src).expect("parse failed");
    check_program(&prog)
}

#[test]
fn l0_probe_refutes_remaining_unconstrained_int_without_z3() {
    let src = r#"
pub alias Percent = Int where 0 <= self && self <= 100
pub pure fn remaining(used Int) Percent { 100 - used }
pub fn main() Int {
    let left Percent = remaining(110)
    print(left)
    left
}
"#;
    let rep = check_src(src);
    assert!(!rep.ok, "expected verification to fail for unconstrained `used Int`");
    let e0410 = rep
        .diagnostics
        .iter()
        .find(|d| d.code == "E0410")
        .unwrap_or_else(|| panic!("expected E0410, got: {:?}", rep.diagnostics));
    assert_eq!(
        e0410.counterexample.get("used").map(String::as_str),
        Some("-1"),
        "expected counterexample used=-1, got: {:?}",
        e0410.counterexample
    );
    assert!(
        e0410
            .notes
            .iter()
            .any(|n| n.contains("concrete counterexample found by L0 verifier")),
        "expected L0 concrete probe attribution (zero Z3), got notes: {:?}",
        e0410.notes
    );
}

#[test]
fn l0_probe_allows_valid_percent_param_and_refutes_bad_call_site() {
    let src = r#"
pub alias Percent = Int where 0 <= self && self <= 100
pub pure fn remaining(used Percent) Percent { 100 - used }
pub fn main() Int {
    let left Percent = remaining(110)
    left
}
"#;
    let rep = check_src(src);
    assert!(!rep.ok, "expected remaining(110) to fail refinement check");
    let e0410s: Vec<_> = rep
        .diagnostics
        .iter()
        .filter(|d| d.code == "E0410")
        .collect();
    assert!(
        e0410s
            .iter()
            .any(|d| d.message.contains("argument `used` of `remaining`")),
        "expected E0410 at call site remaining(110), got: {:?}",
        rep.diagnostics
    );
    assert!(
        e0410s.iter().all(|d| d.span.line >= 4),
        "remaining(used Percent) itself must pass without errors, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn l0_probe_refutes_symbolic_call_arg_without_z3() {
    let src = r#"
pub alias Percent = Int where 0 <= self && self <= 100
pub pure fn remaining(used Percent) Percent { 100 - used }
pub pure fn caller(n Int) Percent { remaining(n) }
"#;
    let rep = check_src(src);
    assert!(!rep.ok, "expected caller(n Int) -> remaining(n) to fail");
    let e0410 = rep
        .diagnostics
        .iter()
        .find(|d| d.code == "E0410")
        .unwrap_or_else(|| panic!("expected E0410, got: {:?}", rep.diagnostics));
    assert!(
        e0410.counterexample.contains_key("n"),
        "expected counterexample for `n`, got: {:?}",
        e0410.counterexample
    );
    assert!(
        e0410
            .notes
            .iter()
            .any(|n| n.contains("concrete counterexample found by L0 verifier")),
        "expected L0 concrete probe attribution, got: {:?}",
        e0410.notes
    );
}

#[test]
fn l0_probe_refutes_invalid_ensures_inside_bounded_interval_without_z3() {
    let src = r#"
pub alias Small = Int where 10 <= self && self <= 20
pub pure fn bad_min(x Small) Int
    ensures result >= 15
{
    x
}
"#;
    let rep = check_src(src);
    assert!(!rep.ok, "expected bad_min to fail V1004");
    let v1004 = rep
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .unwrap_or_else(|| panic!("expected V1004, got: {:?}", rep.diagnostics));
    let x_val: i64 = v1004
        .counterexample
        .get("x")
        .expect("expected counterexample for `x`")
        .parse()
        .expect("numeric x");
    assert!(
        (10..15).contains(&x_val),
        "expected x in [10, 14], got {x_val}"
    );
    assert!(
        v1004
            .notes
            .iter()
            .any(|n| n.contains("concrete counterexample found by L0 verifier")),
        "expected L0 concrete probe attribution, got: {:?}",
        v1004.notes
    );
}

#[test]
fn l0_probe_negative_control_opaque_premise_never_falsely_refutes() {
    // `helper` is opaque with `requires helper(x) > 0`. The L0 probe MUST bail out cleanly
    // instead of ignoring the opaque premise and inventing a bogus `x = -1` counterexample.
    let src = r#"
@verify.opaque
pub pure fn helper(x Int) Int { x }

pub pure fn guarded_by_opaque(x Int) Int
    requires helper(x) > 0
    ensures result >= 0
{
    x
}
"#;
    let rep = check_src(src);
    // Whether Z3 says Counterexample or Unknown, the L0 concrete probe MUST NOT have claimed
    // a counterexample on a query with an opaque function premise!
    for d in &rep.diagnostics {
        assert!(
            !d.notes
                .iter()
                .any(|n| n.contains("concrete counterexample found by L0 verifier")),
            "L0 probe must bail out on opaque function premises, got: {:?}",
            d
        );
    }

    // And when `helper` is NOT opaque and actually constrains `x > 0`, it must verify cleanly!
    let src_valid = r#"
pub pure fn non_opaque_pos(x Int) Bool { x > 0 }

pub pure fn guarded_valid(x Int) Int
    requires non_opaque_pos(x)
    ensures result >= 1
{
    x
}
"#;
    let rep_valid = check_src(src_valid);
    assert!(
        rep_valid.ok,
        "valid function guarded by pure predicate must verify without false refutation: {:?}",
        rep_valid.diagnostics
    );
}

#[test]
fn l0_probe_negative_control_contradictory_premises_never_falsely_refutes() {
    // 1. Contradictory `requires` (`x + y > 10 && x + y < 5`) with `ensures`:
    //    S1 anti-vacuity gate MUST catch it with `E0460`, while the L0 concrete probe
    //    MUST NOT falsely emit `E0410`/`E0412` or invent a concrete counterexample.
    let src_vacuous_req = r#"
pub pure fn vacuous(x Int, y Int) Int
    requires x + y > 10 && x + y < 5
    ensures result == 999
{
    x + y
}
"#;
    let rep_req = check_src(src_vacuous_req);
    assert!(
        !rep_req.ok && rep_req.diagnostics.iter().any(|d| d.code == "E0460"),
        "S1 anti-vacuity check must reject contradictory `requires` + `ensures` with E0460, got: {:?}",
        rep_req.diagnostics
    );
    assert!(
        rep_req.diagnostics.iter().all(|d| {
            d.code != "E0410"
                && d.code != "E0412"
                && !d
                    .notes
                    .iter()
                    .any(|n| n.contains("concrete counterexample found by L0 verifier"))
        }),
        "L0 probe must never falsely refute under contradictory premises, got: {:?}",
        rep_req.diagnostics
    );

    // 2. Satisfiable function with contradictory relational branch premises (`x + y > 10 && x + y < 5`):
    //    bypasses L0 1D interval analysis and reaches `try_probe_counterexample` on `assert x + y == 999`,
    //    which MUST return `None` (never invent a counterexample under unsatisfiable path premises),
    //    allowing Z3 to discharge the unreachable branch cleanly (`rep.ok == true`).
    let src_branch = r#"
pub pure fn unreachable_branch(x Int, y Int) Int
    requires x >= -100 && x <= 100 && y >= -100 && y <= 100
{
    if x + y > 10 && x + y < 5 {
        assert x + y == 999
    }
    x + y
}
"#;
    let rep_branch = check_src(src_branch);
    assert!(
        rep_branch.ok,
        "unreachable relational branch must NOT be falsely refuted by L0 probe: {:?}",
        rep_branch.diagnostics
    );
}
