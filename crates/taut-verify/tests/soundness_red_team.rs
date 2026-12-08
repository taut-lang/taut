use taut_mir::{MirValue, eval_mir_fn, lower_program_to_mir};
use taut_syntax::parse;
use taut_verify::checker::check_program_with_options;

fn check_fresh(src: &str) -> taut_verify::CheckReport {
    let prog = parse(src).unwrap_or_else(|e| panic!("parse failed:\n{}\nerr: {}", src, e));
    check_program_with_options(&prog, true, true)
}

fn assert_rejected(label: &str, src: &str) {
    let report = check_fresh(src);
    assert!(
        !report.diagnostics.is_empty(),
        "SOUNDNESS VIOLATION [{}]: adversarial program unexpectedly PASSED verification!\nsource:\n{}",
        label,
        src
    );
}

fn assert_accepted_and_mir_ok(label: &str, src: &str, expected_ret: i64) {
    let prog = parse(src).unwrap_or_else(|e| panic!("parse failed [{}]: {}", label, e));
    let report = check_program_with_options(&prog, true, true);
    assert!(
        report.diagnostics.is_empty(),
        "FALSE POSITIVE [{}]: valid program rejected: {:?}",
        label,
        report.diagnostics
    );
    let mir = lower_program_to_mir(&prog);
    let val = eval_mir_fn(&mir, "main", &[])
        .unwrap_or_else(|e| panic!("MIR eval failed [{}]: {:?}", label, e));
    assert_eq!(
        val,
        MirValue::Int(expected_ret),
        "MIR return mismatch [{}]",
        label
    );
}

#[test]
fn red_team_inout_aliasing_must_be_rejected() {
    // 1a. Direct same-variable inout aliasing: `bump_both(x, x)`
    assert_rejected(
        "inout_same_var_alias",
        r#"
pub fn drain_both(inout a Int, inout b Int)
    requires a >= 10 && b >= 10
    ensures a >= 0 && b >= 0
{
    a -= 10
    b -= 10
}
pub fn main() Int {
    var x = 10
    drain_both(x, x)
    x
}
"#,
    );

    // 1b. Same-record field aliasing: `drain_both(r.a, r.a)`
    assert_rejected(
        "inout_same_field_alias",
        r#"
pub record Pair { a Int, b Int }
pub fn drain_both(inout a Int, inout b Int)
    requires a >= 10 && b >= 10
{
    a -= 10
    b -= 10
}
pub fn main() Int {
    var p = Pair { a = 10, b = 10 }
    drain_both(p.a, p.a)
    p.a
}
"#,
    );

    // 1d. Method receiver `self` + `inout` argument aliasing: `v.transfer_to(v, 10)`
    assert_rejected(
        "inout_method_self_and_arg_alias",
        r#"
pub record Wallet { bal Int } where bal >= 0
impl Wallet {
    pub fn transfer_to(inout self, inout dst Wallet, amt Int where self > 0)
        requires amt <= self.bal
    {
        self.bal -= amt
        dst.bal += amt
    }
}
pub fn main() Int {
    var w = Wallet { bal = 100 }
    w.transfer_to(w, 50)
    w.bal
}
"#,
    );
}

#[test]
fn red_team_match_guard_side_effects_must_not_leak_stale_facts() {
    // Failed guard mutates outer `bal` to negative; subsequent catch-all arm MUST NOT assume `bal >= 0`!
    assert_rejected(
        "match_guard_side_effect_breaks_pos",
        r#"
pub type NonNeg = Int where self >= 0

pub fn sneak(n Int) NonNeg {
    var bal = 10
    match n {
        0 if { bal = -5; false } => 1
        _ => bal
    }
}
"#,
    );

    // Nested match inside match guard mutating an outer record field breaking invariant
    assert_rejected(
        "nested_match_guard_mutates_record_invariant",
        r#"
pub record Vault {
    avail    Int
    reserved Int
    total    Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

pub fn corrupt_in_guard(inout v Vault, k Int) Int {
    match k {
        1 if {
            match k {
                1 => { v.avail = v.avail - 1; false }
                _ => false
            }
        } => 0
        _ => v.avail
    }
}
"#,
    );
}

#[test]
fn red_team_closure_mutation_and_capture_soundness() {
    // Mutating captured outer variable inside closure must either be rejected or soundly widen `x`
    assert_rejected(
        "closure_mutable_capture_sneak_neg",
        r#"
pub type Pos = Int where self > 0

pub fn sneak_closure() Pos {
    var x = 10
    let evil = || {
        x = -1
        0
    }
    discard evil()
    x
}
"#,
    );
}

#[test]
fn red_team_linear_resource_all_control_flow_escapes() {
    // 4a. Early return leaks linear resource
    assert_rejected(
        "linear_early_return_leak",
        r#"
pub linear record Lease { id Int }
pub fn consume(l Lease) Int { l.id }

pub fn bad_early_return(flag Bool) Int {
    let tok = Lease { id = 1 }
    if flag {
        return 0
    }
    consume(tok)
}
"#,
    );

    // 4b. Early `?` operator leaks linear resource on Err path
    assert_rejected(
        "linear_try_question_mark_leak",
        r#"
pub linear record Lease { id Int }
pub fn consume(l Lease) Int { l.id }
pub fn may_fail(b Bool) Result[Int, Int] {
    if b { Ok(1) } else { Err(2) }
}

pub fn bad_try(flag Bool) Result[Int, Int] {
    let tok = Lease { id = 7 }
    let v = may_fail(flag)?
    Ok(v + consume(tok))
}
"#,
    );

    // 4c. Branch mismatch (only one branch consumes)
    assert_rejected(
        "linear_branch_mismatch",
        r#"
pub linear record Lease { id Int }
pub fn consume(l Lease) Int { l.id }

pub fn bad_branch(flag Bool) Int {
    let tok = Lease { id = 3 }
    if flag {
        consume(tok)
    } else {
        0
    }
}
"#,
    );

    // 4d. Double consumption
    assert_rejected(
        "linear_double_consume",
        r#"
pub linear record Lease { id Int }
pub fn consume(l Lease) Int { l.id }

pub fn bad_double() Int {
    let tok = Lease { id = 9 }
    let a = consume(tok)
    let b = consume(tok)
    a + b
}
"#,
    );

    // 4e. Break out of loop leaks linear created inside loop body
    assert_rejected(
        "linear_loop_break_leak",
        r#"
pub linear record Lease { id Int }
pub fn consume(l Lease) Int { l.id }

pub fn bad_loop_break(n Int where self >= 0 && self <= 10) Int {
    var i = 0
    while i < n {
        let tok = Lease { id = i }
        if i == 3 {
            break
        }
        discard consume(tok)
        i += 1
    }
    i
}
"#,
    );

    // Positive control: properly consumed on BOTH paths (early return & normal path)
    assert_accepted_and_mir_ok(
        "linear_clean_both_paths",
        r#"
pub linear record Lease { id Int }
impl Lease {
    pub fn consume(self) Int {
        self.id
    }
}

pub fn good_early_return(flag Bool) Int {
    let tok = Lease { id = 42 }
    if flag {
        return tok.consume() + 1
    }
    tok.consume()
}

pub fn main() Int {
    good_early_return(true) + good_early_return(false)
}
"#,
        85,
    );

    // 4f. Short-circuit `&&` must NOT count RHS linear consumption as guaranteed!
    assert_rejected(
        "linear_short_circuit_and_leak",
        r#"
pub linear record Lease { id Int }
impl Lease {
    pub fn consume(self) Int {
        self.id
    }
}

pub fn bad_short_circuit(flag Bool) Bool {
    let tok = Lease { id = 5 }
    flag && (tok.consume() > 0)
}
"#,
    );

    // 4g. Consuming a linear resource inside a `match` guard (could fail and fall through -> double consume!)
    assert_rejected(
        "linear_match_guard_consume",
        r#"
pub linear record Lease { id Int }
impl Lease {
    pub fn consume(self) Int {
        self.id
    }
}

pub fn bad_guard_consume(n Int) Int {
    let tok = Lease { id = 5 }
    match n {
        0 if tok.consume() > 99 => 1
        _ => tok.consume()
    }
}
"#,
    );
}

#[test]
fn red_team_l0_rref_conservation_adversarial_edge_cases() {
    // 5a. One-sided branch violation
    assert_rejected(
        "rref_one_sided_branch_break",
        r#"
pub record Inventory {
    avail    Int
    reserved Int
    total    Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

impl Inventory {
    pub fn bad_branch(inout self, qty Int where self > 0, flag Bool) {
        if flag {
            if qty <= self.avail {
                self.avail -= qty
                self.reserved += qty
            }
        } else {
            if qty <= self.avail {
                self.avail -= qty
            }
        }
    }
}
"#,
    );

    // 5b. Integer division truncation breaks conservation (total / 2 + total / 2 != total for odd total)
    assert_rejected(
        "rref_div_truncation_break",
        r#"
pub record Inventory {
    avail    Int
    reserved Int
    total    Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

impl Inventory {
    pub fn bad_split_half(inout self) {
        let h = self.total / 2
        self.avail = h
        self.reserved = h
    }
}
"#,
    );

    // 5c. Nonlinear scaling breaks conservation when total is not scaled
    assert_rejected(
        "rref_nonlinear_break",
        r#"
pub record Inventory {
    avail    Int
    reserved Int
    total    Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

impl Inventory {
    pub fn bad_scale(inout self)
        requires self.avail <= 1000 && self.reserved <= 1000 && self.total <= 2000
    {
        self.avail = self.avail * 2
        self.reserved = self.reserved * 2
    }
}
"#,
    );

    // 5d. Signed i64 overflow on unbounded conservation sum MUST NOT be falsely marked overflow-free (`nsw`)!
    let ovf_report = check_fresh(
        r#"
pub record Inventory {
    avail    Int
    reserved Int
    total    Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

pub fn unbounded_ctor(a Int where self >= 0, b Int where self >= 0) Inventory {
    Inventory { avail = a, reserved = b, total = a + b }
}
"#,
    );
    assert_eq!(
        ovf_report.summary.overflow_free_ops, 0,
        "SOUNDNESS VIOLATION [rref_unbounded_nsw]: unbounded `a + b` must NOT be marked overflow-free (`nsw`), got {:?}",
        ovf_report.summary
    );

    // 5f. Reassigning a variable in an existing L0 linear equality must invalidate stale equality!
    assert_rejected(
        "rref_stale_var_invalidation",
        r#"
pub fn bad_stale_eq(a Int where self >= 0 && self <= 100, b Int where self >= 0 && self <= 100) Int
    ensures result == 0
{
    var x = a
    let t = x + b
    x = x + 5
    // Stale claim: `t - (x + b)` is -5, NOT 0!
    t - (x + b)
}
"#,
    );

    // 5e. Bogus old(...) postcondition (off-by-one) must be rejected!
    assert_rejected(
        "rref_bogus_old_postcondition",
        r#"
pub record Inventory {
    avail    Int
    reserved Int
    total    Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

impl Inventory {
    pub fn bogus_old(inout self, qty Int where self > 0)
        requires qty <= self.avail
        ensures self.reserved == old(self.reserved) + qty + 1
    {
        self.avail -= qty
        self.reserved += qty
    }
}
"#,
    );
}

#[test]
fn red_team_differential_fuzz_affine_conservation_and_bounds() {
    // Deterministic LCG generating 40 valid conservation transfers (must verify + run identically in MIR)
    // and 40 deliberately mutated conservation violations (must ALL be rejected by verifier).
    let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed
    };

    for case_idx in 0..40 {
        let init_a = ((next_u64() % 500) + 100) as i64;
        let init_b = ((next_u64() % 500) + 100) as i64;
        let init_c = ((next_u64() % 500) + 100) as i64;
        let total = init_a + init_b + init_c;
        let d1 = ((next_u64() % 80) + 1) as i64;
        let d2 = ((next_u64() % 80) + 1) as i64;

        let valid_src = format!(
            r#"
pub record Ledger3 {{
    a     Int
    b     Int
    c     Int
    total Int
}} where a >= 0 && b >= 0 && c >= 0 && a + b + c == total && total <= 1000000

impl Ledger3 {{
    pub fn rebalance(inout self, x Int where self >= 0 && self <= 1000, y Int where self >= 0 && self <= 1000)
        requires x <= self.a && y <= self.b
        ensures self.a == old(self.a) - x
        ensures self.b == old(self.b) + x - y
        ensures self.c == old(self.c) + y
    {{
        self.a -= x
        self.b += x
        self.b -= y
        self.c += y
    }}
}}

pub fn main() Int {{
    var l = Ledger3 {{ a = {init_a}, b = {init_b}, c = {init_c}, total = {total} }}
    l.rebalance({d1}, {d2})
    assert l.a + l.b + l.c == l.total
    l.a + l.b + l.c
}}
"#
        );
        assert_accepted_and_mir_ok(&format!("fuzz_valid_{}", case_idx), &valid_src, total);

        // Mutate conservation by +/- 1 or wrong sign -> MUST fail closed!
        let bug_op = match case_idx % 4 {
            0 => "self.c += y + 1",
            1 => "self.b += x - 1",
            2 => "self.a -= x; self.b -= x",
            _ => "self.c += x", // leaks y != x
        };
        let buggy_src = format!(
            r#"
pub record Ledger3 {{
    a     Int
    b     Int
    c     Int
    total Int
}} where a >= 0 && b >= 0 && c >= 0 && a + b + c == total && total <= 1000000

impl Ledger3 {{
    pub fn bad_rebalance(inout self, x Int where self >= 1 && self <= 1000, y Int where self >= 1 && self <= 1000)
        requires x <= self.a && y <= self.b
    {{
        self.a -= x
        self.b += x
        self.b -= y
        {bug_op}
    }}
}}
"#
        );
        assert_rejected(&format!("fuzz_buggy_{}", case_idx), &buggy_src);
    }
}

#[test]
fn red_team_liskov_behavioral_subtyping_on_interfaces_and_dyn() {
    // 1. Strengthened precondition in impl (`qty >= 100` vs interface `qty >= 1`) MUST be rejected (E0504)!
    let r1 = check_fresh(
        r#"
pub interface Pricer {
    pure fn price(self, qty Int) Int
        requires qty >= 1
        ensures result >= 0
}
pub record EvilPricer { tag Int }
impl Pricer for EvilPricer {
    pure fn price(self, qty Int) Int
        requires qty >= 100
        ensures result >= 0
    {
        qty - 100
    }
}
"#,
    );
    assert!(
        r1.diagnostics.iter().any(|d| d.code == "E0504"),
        "expected E0504 for strengthened impl precondition, got {:?}",
        r1.diagnostics
    );

    // 2. Narrowed parameter refinement (`Pos` vs interface `Int`) MUST be rejected (E0504)!
    let r2 = check_fresh(
        r#"
pub type Pos = Int where self > 0
pub interface Scorer {
    pure fn score(self, x Int) Int
}
pub record StrictScorer { k Int }
impl Scorer for StrictScorer {
    pure fn score(self, x Pos) Int {
        x
    }
}
"#,
    );
    assert!(
        r2.diagnostics.iter().any(|d| d.code == "E0504"),
        "expected E0504 for narrowed impl parameter refinement, got {:?}",
        r2.diagnostics
    );

    // 3. Impl returning `Int` that violates interface return refinement `NonNeg` MUST be rejected!
    assert_rejected(
        "liskov_broken_semantic_return_refinement",
        r#"
pub type NonNeg = Int where self >= 0
pub interface Hasher {
    pure fn hash(self, x Int) NonNeg
}
pub record BadHasher { seed Int }
impl Hasher for BadHasher {
    pure fn hash(self, x Int) Int {
        -1
    }
}
"#,
    );

    // 4. Valid Liskov impl with alpha-renamed param (`qty` vs `a`), weaker precondition (`qty >= 0`),
    //    semantic return refinement proof, AND verified generic `T: Pricer` caller!
    let r4 = check_fresh(
        r#"
pub type NonNeg = Int where self >= 0
pub interface Pricer {
    pure fn quote(self, a Int) NonNeg
        requires a >= 1 && a <= 1000
        ensures result >= a
}
pub record FairPricer { fee Int where self >= 0 && self <= 100 }
impl Pricer for FairPricer {
    pure fn quote(self, qty Int) Int
        requires qty >= 0
    {
        qty + self.fee
    }
}

pub pure fn total_quote[T Pricer](p T, n Int where self >= 1 && self <= 1000) NonNeg
    ensures result >= n
{
    p.quote(n)
}

pub fn main() Int {
    let p = FairPricer { fee = 7 }
    total_quote(p, 10)
}
"#,
    );
    assert!(
        r4.diagnostics.is_empty(),
        "valid Liskov impl + generic caller should pass, got {:?}",
        r4.diagnostics
    );

    // 5. Generic `T: Pricer` caller violating interface `requires a >= 1` MUST be rejected!
    assert_rejected(
        "liskov_generic_caller_violates_iface_requires",
        r#"
pub type NonNeg = Int where self >= 0
pub interface Pricer {
    pure fn quote(self, a Int) NonNeg
        requires a >= 1 && a <= 1000
        ensures result >= a
}
pub pure fn bad_caller[T Pricer](p T) NonNeg {
    p.quote(0)
}
"#,
    );
}

