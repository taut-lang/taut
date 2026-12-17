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
pub alias NonNeg = Int where self >= 0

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
pub alias Pos = Int where self > 0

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
@linear pub record Lease { id Int }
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
@linear pub record Lease { id Int }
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
@linear pub record Lease { id Int }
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
@linear pub record Lease { id Int }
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
@linear pub record Lease { id Int }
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
@linear pub record Lease { id Int }
impl Lease {
    pub fn open(id Int) Lease {
        Lease { id }
    }
    pub fn consume(self) Int {
        self.id
    }
}

pub fn good_early_return(flag Bool) Int {
    let tok = Lease.open(42)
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
@linear pub record Lease { id Int }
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
@linear pub record Lease { id Int }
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
pub trait Pricer {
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
pub alias Pos = Int where self > 0
pub trait Scorer {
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
pub alias NonNeg = Int where self >= 0
pub trait Hasher {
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
pub alias NonNeg = Int where self >= 0
pub trait Pricer {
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
pub alias NonNeg = Int where self >= 0
pub trait Pricer {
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

#[test]
fn red_team_ghost_total_correctness_and_recursive_decreases() {
    // 1. Vacuous non-terminating `while` loop inside `ghost pure fn` MUST be rejected with E0433!
    let r_vac = check_fresh(
        r#"
pub ghost pure fn vacuous_loop(n Int)
    ensures n == 0
{
    var x = 0
    while x >= 0 invariant x >= 0 {
        x = 0
    }
}
"#,
    );
    assert!(
        r_vac.diagnostics.iter().any(|d| d.code == "E0433"),
        "vacuous ghost while loop MUST fail with E0433, got {:?}",
        r_vac.diagnostics
    );

    // 2. Unbounded `while true` inside `ghost pure fn` MUST be rejected with E0433!
    let r_unbounded = check_fresh(
        r#"
pub ghost pure fn bad_unbounded_loop(n Int)
    ensures n == 0
{
    while true {
        if n == 0 {
            break
        }
    }
}
"#,
    );
    assert!(
        r_unbounded.diagnostics.iter().any(|d| d.code == "E0433"),
        "unbounded ghost while true MUST fail with E0433, got {:?}",
        r_unbounded.diagnostics
    );

    // 3. Terminating `while` with valid `decreases` inside `ghost pure fn` MUST pass!
    let r_ghost_term = check_fresh(
        r#"
pub ghost pure fn lemma_countdown(n Int)
    requires n >= 0
    ensures n >= 0
{
    var i = n
    while i > 0
        invariant i >= 0
        decreases i
    {
        i -= 1
    }
}
"#,
    );
    assert!(
        r_ghost_term.diagnostics.is_empty(),
        "terminating ghost while loop with decreases should pass, got {:?}",
        r_ghost_term.diagnostics
    );

    // 4. Explicit recursive `fn` with `decreases n` (`fact`) -> passes + MIR evaluates!
    assert_accepted_and_mir_ok(
        "recursive_fn_decreases_fact",
        r#"
pub pure fn fact(n Int) Int
    requires n >= 0 && n <= 12
    decreases n
    ensures result >= 1
{
    if n == 0 {
        1
    } else {
        n * fact(n - 1)
    }
}

pub fn main() Int {
    fact(5)
}
"#,
        120,
    );

    // 5. Lexicographic `decreases m, n` (Ackermann) + tuple `decreases (m, n)` -> passes + MIR evaluates!
    assert_accepted_and_mir_ok(
        "recursive_fn_lex_decreases_ackermann",
        r#"
pub pure fn ack(m Int, n Int) Int
    requires m >= 0 && n >= 0
    decreases m, n
    ensures result >= 1
{
    if m == 0 {
        n + 1
    } else if n == 0 {
        ack(m - 1, 1)
    } else {
        ack(m - 1, ack(m, n - 1))
    }
}

pub pure fn ack_tuple(m Int, n Int) Int
    requires m >= 0 && n >= 0
    decreases (m, n)
    ensures result >= 1
{
    if m == 0 {
        n + 1
    } else if n == 0 {
        ack_tuple(m - 1, 1)
    } else {
        ack_tuple(m - 1, ack_tuple(m, n - 1))
    }
}

pub fn main() Int {
    ack(2, 2) + ack_tuple(1, 2)
}
"#,
        11,
    );

    // 6. Mutual recursion with explicit `decreases n` -> passes!
    assert_accepted_and_mir_ok(
        "mutual_recursive_decreases_even_odd",
        r#"
pub pure fn is_even_rec(n Int) Int
    requires n >= 0
    decreases n
{
    if n == 0 { 1 } else { is_odd_rec(n - 1) }
}

pub pure fn is_odd_rec(n Int) Int
    requires n >= 0
    decreases n
{
    if n == 0 { 0 } else { is_even_rec(n - 1) }
}

pub fn main() Int {
    is_even_rec(6) * 10 + is_odd_rec(5)
}
"#,
        11,
    );

    // 7. Non-decreasing recursive call MUST be rejected with E0433!
    let r_bad_rec = check_fresh(
        r#"
pub pure fn bad_rec(n Int) Int
    requires n >= 0
    decreases n
{
    if n == 0 { 0 } else { bad_rec(n) }
}
"#,
    );
    assert!(
        r_bad_rec.diagnostics.iter().any(|d| d.code == "E0433"),
        "non-decreasing recursive call MUST fail with E0433, got {:?}",
        r_bad_rec.diagnostics
    );

    // 8. Negative entry measure (missing `requires n >= 0`) MUST be rejected with E0433!
    let r_bad_neg = check_fresh(
        r#"
pub pure fn bad_neg_entry(n Int) Int
    decreases n
{
    if n <= 0 { 0 } else { bad_neg_entry(n - 1) }
}
"#,
    );
    assert!(
        r_bad_neg.diagnostics.iter().any(|d| d.code == "E0433"),
        "unbounded negative decreases entry MUST fail with E0433, got {:?}",
        r_bad_neg.diagnostics
    );

    // 9. Broken lexicographic recursion (`ack_bad(m, n + 1)`) MUST be rejected with E0433!
    let r_bad_lex = check_fresh(
        r#"
pub pure fn bad_lex(m Int, n Int) Int
    requires m >= 0 && n >= 0
    decreases m, n
{
    if m == 0 { n + 1 } else { bad_lex(m, n + 1) }
}
"#,
    );
    assert!(
        r_bad_lex.diagnostics.iter().any(|d| d.code == "E0433"),
        "broken lexicographic recursion MUST fail with E0433, got {:?}",
        r_bad_lex.diagnostics
    );
}

#[test]
fn red_team_four_theory_kernel_auto_emission_l3_bridge_and_mutex_invariants() {
    use taut_prove::proof_kernel::{
        KernelRule, export_kernel_proof_bundle_with_witnesses, verify_kernel_proof_bundle_dir,
    };

    // --- Part A: ALL 4 Proof Kernel theories auto-emitted & independently audited ---
    let src_4theories = r#"
pub pure fn opaque_hash(x Int) Int {
    (x * 31 + 7) % 1000
}

pub pure fn four_theories_demo(
    xs List[Int],
    a UInt8,
    b UInt8,
    x Int,
    y Int,
    p Bool,
    q Bool,
    r Bool
) Int
    requires len(xs) >= 4
    requires a <= 100 && b <= 100
    requires x >= 0 && x <= 1024 && x == y
    requires (!p || q) && (!q || r) && p
    ensures opaque_hash(x) == opaque_hash(y)
    ensures r && (!p || p)
{
    let sum_u8 UInt8 = a + b
    let masked = x & 255
    let shifted = masked >> 2
    let elem = xs[2]
    elem + (sum_u8.as!(Int)) + shifted
}
"#;
    let prog4 = taut_syntax::parse(src_4theories).expect("parse 4-theories");
    let _ = taut_prove::smt::begin_proof_recording();
    let rep4 = check_program_with_options(&prog4, true, true);
    let smt_certs = taut_prove::smt::end_proof_recording();
    assert!(
        rep4.diagnostics.is_empty(),
        "4-theories program should pass cleanly, got {:?}",
        rep4.diagnostics
    );

    let has_farkas = rep4
        .kernel_witnesses
        .iter()
        .any(|(_, r)| matches!(r, KernelRule::FarkasUnsat { .. }));
    let has_bv = rep4
        .kernel_witnesses
        .iter()
        .any(|(_, r)| matches!(r, KernelRule::BvBoundsUnsat { .. }));
    let has_euf = rep4
        .kernel_witnesses
        .iter()
        .any(|(_, r)| matches!(r, KernelRule::EufUnsat { .. }));
    let has_rup = rep4
        .kernel_witnesses
        .iter()
        .any(|(_, r)| matches!(r, KernelRule::ResolutionUnsat { .. }));
    assert!(
        has_farkas && has_bv && has_euf && has_rup,
        "expected ALL 4 kernel rule families auto-emitted (farkas={}, bv={}, euf={}, rup={}), witnesses={:?}",
        has_farkas,
        has_bv,
        has_euf,
        has_rup,
        rep4.kernel_witnesses
    );

    let tmp_dir = std::env::temp_dir().join("taut_test_4theory_kernel_audit");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir");
    for sc in &smt_certs {
        let prefix = &sc.sha256[..12.min(sc.sha256.len())];
        let fname = format!("vc_{:04}_{}.smt2", sc.index, prefix);
        std::fs::write(tmp_dir.join(fname), &sc.smtlib2).expect("write smt2");
    }
    let exported = export_kernel_proof_bundle_with_witnesses(
        &tmp_dir,
        &rep4.proofs,
        &smt_certs,
        &rep4.kernel_witnesses,
    )
    .expect("export kernel_proofs.json");
    assert!(exported >= 4);
    let audit = verify_kernel_proof_bundle_dir(&tmp_dir).expect("audit kernel bundle");
    assert!(audit.ok, "kernel audit failed: {:?}", audit.failed);
    let _ = std::fs::remove_dir_all(&tmp_dir);

    // --- Part B: Layer-3 `proof fn` -> Layer-1 / business-code bridge ---
    let src_l3_ok = r#"
import std.proof

pub proof fn peano_add_zero_thm(n Int)
ensures n + 0 == n
{
    proof {
        intro n
        induction n
        refl
        rewrite ih
        refl
    }
}

pub proof fn peano_add_succ_thm(a Int, b Int)
ensures a + succ(b) == succ(a + b)
{
    proof {
        intros a b
        induction a
        refl
        rewrite ih
        refl
    }
}

pub fn use_l3_theorem(a Int, b Int) Int
    requires a >= 0 && b >= 0
    ensures result == a + b + 1
{
    assert {
        peano_add_zero_thm(a)
        peano_add_succ_thm(a, b)
        a + (b + 1) == (a + b) + 1
    }
    a + (b + 1)
}

pub fn main() Int {
    use_l3_theorem(7, 5)
}
"#;
    let r_l3 = check_fresh(src_l3_ok);
    assert!(
        r_l3.diagnostics.is_empty(),
        "valid Layer-3 -> Layer-1 bridge should pass, got {:?}",
        r_l3.diagnostics
    );
    assert!(
        r_l3.proofs
            .iter()
            .any(|p| p.obligation.contains("Layer-3 LCF theorem")),
        "expected Layer-3 bridge ProofRecord, got {:?}",
        r_l3.proofs
    );
    // Verify Layer-3 proof fn is in ghost erasure plan AND MIR evaluates cleanly!
    assert!(
        r_l3.mir
            .hir
            .ghost_plan
            .as_ref()
            .is_some_and(|gp| gp.erased_spec_fns.contains("peano_add_zero_thm")
                && gp.erased_spec_fns.contains("peano_add_succ_thm")),
        "expected Layer-3 proof fns registered for 0-byte erasure"
    );
    assert_accepted_and_mir_ok("layer3_to_layer1_bridge", src_l3_ok, 13);

    // Soundness Gate 1: calling Layer-3 Peano Nat theorem with possibly negative `Int` MUST fail with E0752!
    let r_l3_neg = check_fresh(
        r#"
import std.proof

pub proof fn peano_add_zero_thm(n Int)
ensures n + 0 == n
{
    proof {
        intro n
        induction n
        refl
        rewrite ih
        refl
    }
}

pub fn bad_neg_bridge(x Int) Int {
    ghost {
        peano_add_zero_thm(x)
    }
    x
}
"#,
    );
    assert!(
        r_l3_neg.diagnostics.iter().any(|d| d.code == "E0752"),
        "calling Layer-3 Peano theorem on unbounded negative Int MUST fail with E0752, got {:?}",
        r_l3_neg.diagnostics
    );

    // Soundness Gate 2: BROKEN Layer-3 `proof fn` MUST NOT inject its false `ensures` into callers!
    let r_l3_broken = check_fresh(
        r#"
import std.proof

pub proof fn broken_thm(n Int)
ensures n == 0
{
    proof {
        intro n
        refl
    }
}

pub fn bad_caller_trusting_broken(x Int) Int
    requires x >= 0
    ensures result == 0
{
    ghost {
        broken_thm(x)
    }
    x
}
"#,
    );
    assert!(
        r_l3_broken.diagnostics.iter().any(|d| d.code == "E0751"),
        "broken proof fn MUST fail with E0751"
    );
    assert!(
        r_l3_broken
            .diagnostics
            .iter()
            .any(|d| d.code != "E0751" && d.message.contains("ensures")),
        "caller trusting broken proof fn MUST ALSO fail its ensures (Fail-Closed), got {:?}",
        r_l3_broken.diagnostics
    );

    // --- Part C: Concurrent `Mutex[R]` record-invariant enforcement ---
    let r_mutex_ok = check_fresh(
        r#"
pub record SharedLedger {
    avail    Int
    reserved Int
    total    Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

pub fn safe_mutex_transfer(m Mutex[SharedLedger], qty Int where self > 0) Int
    ensures result >= 0
{
    m.lock()
    var s = m.get()
    if qty <= s.avail {
        s.avail -= qty
        s.reserved += qty
    }
    m.set(s)
    m.unlock()
    s.avail + s.reserved
}
"#,
    );
    assert!(
        r_mutex_ok.diagnostics.is_empty(),
        "valid Mutex[SharedLedger] transfer preserving invariant should pass, got {:?}",
        r_mutex_ok.diagnostics
    );

    // Negative: publishing unsealed/broken `s` to `m.set(s)` mid-`mutate` MUST be rejected with E0501!
    let r_mutex_bad = check_fresh(
        r#"
pub record SharedLedger {
    avail    Int
    reserved Int
    total    Int
} where avail >= 0 && reserved >= 0 && avail + reserved == total

pub fn bad_mutex_publish_mid_mutate(m Mutex[SharedLedger], qty Int where self > 0) {
    m.lock()
    var s = m.get()
    if qty <= s.avail {
        s.avail -= qty
        m.set(s)
        s.reserved += qty
    }
    m.unlock()
}
"#,
    );
    assert!(
        r_mutex_bad.diagnostics.iter().any(|d| d.code == "E0501"),
        "publishing broken SharedLedger invariant to Mutex.set MUST fail with E0501, got {:?}",
        r_mutex_bad.diagnostics
    );

    // Negative: `Mutex[Positive]` rejects `m.set(-5)`!
    assert_rejected(
        "mutex_refinement_set_negative",
        r#"
pub alias Positive = Int where self > 0
pub fn bad_mutex_refinement(m Mutex[Positive]) {
    m.set(-5)
}
"#,
    );
}

#[test]
fn red_team_total_partial_unsealed_mutate_and_container_refinements() {
    // =========================================================================
    // Chokepoint 1: Total/Partial (`Tot`/`Div`) termination gate in ghost/proof
    // =========================================================================

    // Probe 1: non-terminating `while` callee called from `assert { ... }` to forge `false`!
    let r_p1 = check_fresh(
        r#"
pub pure fn diverge_while() Int
    ensures false
{
    var x = 0
    while x >= 0 invariant x >= 0 {
        x = 0
    }
    0
}
pub fn exploit_assert_block() Int
    ensures result == 999
{
    assert { diverge_while(); 1 == 2 }
    0
}
"#,
    );
    assert!(
        r_p1.diagnostics.iter().any(|d| d.code == "E0433"),
        "Probe 1 MUST be rejected with E0433, got {:?}",
        r_p1.diagnostics
    );

    // Probe 2: non-terminating recursive fn without `decreases` called from `ghost fn`!
    let r_p2 = check_fresh(
        r#"
pub pure fn loop_rec(n Int) Int
    ensures false
{
    loop_rec(n)
}
pub ghost pure fn bad_lemma()
    ensures 1 == 2
{
    discard loop_rec(0)
}
"#,
    );
    assert!(
        r_p2.diagnostics.iter().any(|d| d.code == "E0433"),
        "Probe 2 MUST be rejected with E0433, got {:?}",
        r_p2.diagnostics
    );

    // Probe 3: `assert ... by { ... }` calling unguarded partial fn!
    let r_p3 = check_fresh(
        r#"
pub pure fn spin_forever() Int
    ensures false
{
    var i = 0
    while i == 0 invariant i == 0 {
        i = 0
    }
    0
}
pub fn exploit_assert_by() Int
    ensures result == 42
{
    assert 1 == 2 by {
        discard spin_forever()
    }
    0
}
"#,
    );
    assert!(
        r_p3.diagnostics.iter().any(|d| d.code == "E0433"),
        "Probe 3 MUST be rejected with E0433, got {:?}",
        r_p3.diagnostics
    );

    // Probe 4: `ghost { ... }` inline block running an unguarded `while` loop without `decreases`!
    let r_p4 = check_fresh(
        r#"
pub fn exploit_inline_ghost_while() Int
    ensures result == 42
{
    ghost {
        var i = 0
        while i >= 0 invariant i >= 0 {
            i = 0
        }
        assert 1 == 2
    }
    0
}
"#,
    );
    assert!(
        r_p4.diagnostics.iter().any(|d| d.code == "E0433"),
        "Probe 4 MUST be rejected with E0433, got {:?}",
        r_p4.diagnostics
    );

    // Positive control 1: calling a provably-total (`decreases`) recursive fn inside `assert { ... }` & `ghost` passes!
    let r_tot_ok = check_fresh(
        r#"
pub pure fn sum_to(n Int) Int
    requires n >= 0
    decreases n
    ensures result >= 0
{
    if n == 0 { 0 } else { n + sum_to(n - 1) }
}
pub fn total_in_assert(k Int) Int
    requires k >= 0
    ensures result >= 0
{
    assert { let s = sum_to(k); s >= 0 }
    sum_to(k)
}
"#,
    );
    assert!(
        r_tot_ok.diagnostics.is_empty(),
        "provably-total callee in assert block must pass, got {:?}",
        r_tot_ok.diagnostics
    );

    // =========================================================================
    // Chokepoint 2: Universal Unsealed-Record Escape Gate (`mutate` / `inout`)
    // =========================================================================

    // Probe 5: `mutate` early `return s` escaping broken record invariant!
    assert_rejected(
        "probe5_mutate_early_return_escape",
        r#"
pub record Ledger {
    a   Int
    b   Int
    sum Int
} where a >= 0 && b >= 0 && a + b == sum

pub fn escape_via_return(x Ledger) Ledger {
    var s = x
    s.a += 10
    return s
    s
}
"#,
    );

    // Probe 10: `mutate` passing unsealed `s` by-value to another fn that relies on `Ledger.where`!
    assert_rejected(
        "probe10_mutate_by_value_call_escape",
        r#"
pub record Ledger {
    a   Int
    b   Int
    sum Int
} where a >= 0 && b >= 0 && a + b == sum

pub pure fn trust_ledger(l Ledger) Int
    ensures result == 0
{
    l.a + l.b - l.sum
}

pub fn escape_via_call(x Ledger) Int {
    var s = x
    var leaked = 0
    s.a += 10
    leaked = trust_ledger(s)
    s.sum += 10
    leaked
}
"#,
    );

    // Probe 10b: `mutate` sending unsealed `s` over `Channel[Ledger]`!
    assert_rejected(
        "probe10b_mutate_channel_send_escape",
        r#"
pub record Ledger {
    a   Int
    b   Int
    sum Int
} where a >= 0 && b >= 0 && a + b == sum

pub fn escape_via_channel(x Ledger, ch Channel[Ledger]) {
    var s = x
    s.a += 10
    ch.send(s)
    s.sum += 10
}
"#,
    );

    // Probe 10c: `inout self` calling `self.check_sum()` while `self` invariant is temporarily broken!
    assert_rejected(
        "probe10c_inout_self_method_escape",
        r#"
pub record Ledger {
    a   Int
    b   Int
    sum Int
} where a >= 0 && b >= 0 && a + b == sum

impl Ledger {
    pub pure fn check_sum(self) Int
        ensures result == 0
    {
        self.a + self.b - self.sum
    }

    pub fn broken_reentrant(inout self) Int {
        self.a += 10
        let leaked = self.check_sum()
        self.sum += 10
        leaked
    }
}
"#,
    );

    // Positive control 2: restoring invariant BEFORE `return` / by-value call / `self.check_sum()` / `ch.send()` passes!
    let r_seal_ok = check_fresh(
        r#"
pub record Ledger {
    a   Int
    b   Int
    sum Int
} where a >= 0 && b >= 0 && a + b == sum

pub pure fn trust_ledger(l Ledger) Int
    ensures result == 0
{
    l.a + l.b - l.sum
}

impl Ledger {
    pub pure fn check_sum(self) Int
        ensures result == 0
    {
        self.a + self.b - self.sum
    }

    pub fn safe_reentrant(inout self, ch Channel[Ledger]) Int
        ensures result == 0
    {
        self.a += 10
        self.sum += 10
        let ok1 = self.check_sum()
        let ok2 = trust_ledger(self)
        ch.send(self)
        ok1 + ok2
    }
}

pub fn safe_early_return(x Ledger) Ledger {
    var s = x
    s.a += 10
    s.sum += 10
    return s
    s
}
"#,
    );
    assert!(
        r_seal_ok.diagnostics.is_empty(),
        "sealed record before return/call/self/channel must pass, got {:?}",
        r_seal_ok.diagnostics
    );

    // =========================================================================
    // Chokepoint 3: Recursive Structural Refinement Gate (Containers & Enums)
    // =========================================================================

    // Probe 6: `List[Pos]` index write `xs[0] = -5`!
    assert_rejected(
        "probe6_list_index_write_refinement",
        r#"
pub alias Pos = Int where self > 0
pub fn bad_list_write() List[Pos] {
    var xs List[Pos] = [1, 2, 3]
    xs[0] = -5
    xs
}
"#,
    );

    // Probe 6b: `List[Pos]` literal `[1, -5]` & `push(xs, -5)`!
    assert_rejected(
        "probe6b_list_literal_refinement",
        r#"
pub alias Pos = Int where self > 0
pub fn bad_list_lit() List[Pos] {
    let xs List[Pos] = [1, -5]
    xs
}
"#,
    );
    assert_rejected(
        "probe6c_list_push_refinement",
        r#"
pub alias Pos = Int where self > 0
pub fn bad_list_push() List[Pos] {
    var xs List[Pos] = [1, 2]
    push(xs, -5)
    xs
}
"#,
    );

    // Probe 7: `Option[Pos]` holding `Some(-5)`!
    assert_rejected(
        "probe7_option_some_refinement",
        r#"
pub alias Pos = Int where self > 0
pub fn bad_opt() Option[Pos] {
    Some(-5)
}
"#,
    );

    // Probe 7b: `Result[Pos, Text]` holding `Ok(-5)` & custom generic `Boxed[Pos]` holding `Wrap(-5)`!
    assert_rejected(
        "probe7b_result_ok_refinement",
        r#"
pub alias Pos = Int where self > 0
pub fn bad_res() Result[Pos, Text] {
    Ok(-5)
}
"#,
    );
    assert_rejected(
        "probe7c_generic_enum_payload_refinement",
        r#"
pub alias Pos = Int where self > 0
pub enum Boxed[T] {
    Wrap(T)
    Empty
}
pub fn bad_boxed() Boxed[Pos] {
    Boxed.Wrap(-5)
}
"#,
    );

    // Positive control 3: valid refined elements in List/Option/Result/Enum/Tuple pass cleanly!
    let r_cont_ok = check_fresh(
        r#"
pub alias Pos = Int where self > 0
pub enum Boxed[T] {
    Wrap(T)
    Empty
}
pub fn valid_containers(k Int where self > 0) Int {
    var xs List[Pos] = [1, 2, k]
    xs[0] = k + 1
    push(xs, 7)
    let o Option[Pos] = if k > 1 { Some(k) } else { None }
    let r Result[Pos, Text] = Ok(k)
    let b Boxed[Pos] = Boxed.Wrap(k)
    let p (Pos, Pos) = (1, k)
    discard (o, r, b)
    xs[0] + p.0
}
"#,
    );
    assert!(
        r_cont_ok.diagnostics.is_empty(),
        "valid refined containers/enums/tuples must pass, got {:?}",
        r_cont_ok.diagnostics
    );
}

#[test]
fn codex_soundness_p0_01_02_04_08_and_p1_02_regressions() {
    // --- P0-01: Remainder congruence vs exact truncating `%` equality ---
    assert_rejected(
        "p0_01_rem_mod_1_eq_1",
        r#"
pub pure fn identity(x Int) Int
    ensures x % 1 == 1
{
    x
}
"#,
    );
    assert_rejected(
        "p0_01_neg_dividend_rem_positive_rhs",
        r#"
pub pure fn neg_rem_bad(x Int) Int
    requires x == -1
    ensures x % 2 == 1
{
    x
}
"#,
    );
    assert_rejected(
        "p0_01_odd_any_sign_not_eq_1",
        r#"
pub pure fn odd_signed_bad(x Int) Int
    requires x % 2 != 0
    ensures x % 2 == 1
{
    x
}
"#,
    );
    let r_rem_ok = check_fresh(
        r#"
pub pure fn identity_zero(x Int) Int
    ensures x % 1 == 0
{
    x
}
pub pure fn neg_rem_ok(x Int) Int
    requires x == -1
    ensures x % 2 == -1
{
    x
}
"#,
    );
    assert!(
        r_rem_ok.ok,
        "valid truncating remainder contracts must pass: {:?}",
        r_rem_ok.diagnostics
    );

    // --- P0-02: No saturating i128 false exact equality ---
    assert_rejected(
        "p0_02_huge_product_saturation_equality",
        r#"
pub pure fn huge_cube_bad(n Int) Bool
    requires n == 10000000000000
    ensures result == true
{
    n * n * n == n * n * n * 2
}
"#,
    );

    // --- P0-04: Narrow unsigned bitwise complement (`~(0 as UInt8)` == 255, NOT -1) ---
    assert_rejected(
        "p0_04_u8_bitnot_const_negative",
        r#"
pub pure fn bad_bitnot_u8() Int
    ensures result < 0
{
    (~(0.as(UInt8))).as!(Int)
}
"#,
    );
    assert_rejected(
        "p0_04_u8_bitnot_param_negative",
        r#"
pub pure fn bad_bitnot_u8_param(x UInt8) Int
    ensures result < 0
{
    (~x).as!(Int)
}
"#,
    );
    let r_bitnot_ok = check_fresh(
        r#"
pub pure fn ok_bitnot_u8() Int
    ensures result == 255
{
    (~(0.as(UInt8))).as!(Int)
}
pub pure fn ok_bitnot_u8_range(x UInt8) Int
    ensures result >= 0 && result <= 255
{
    (~x).as!(Int)
}
"#,
    );
    assert!(
        r_bitnot_ok.ok,
        "narrow unsigned bitwise complement positive controls must pass: {:?}",
        r_bitnot_ok.diagnostics
    );

    // --- P0-08: Inline `proof { trivial }` in a normal runtime function MUST NOT erase it ---
    let r_p08_ok = check_fresh(
        r#"
import std.proof

pub proof fn pure_thm() {
    proof { trivial }
}

pub fn emit() {
    proof { trivial }
    print("observable")
}
"#,
    );
    assert!(
        r_p08_ok.ok,
        "P0-08: runtime fn with inline `proof {{ trivial }}` must verify cleanly: {:?}",
        r_p08_ok.diagnostics
    );
    let ghost_plan = r_p08_ok
        .verified_hir()
        .and_then(|h| h.ghost_plan.as_ref())
        .expect("ghost_plan present");
    assert!(
        ghost_plan.erased_spec_fns.contains("pure_thm"),
        "pure `proof fn` MUST remain in erased_spec_fns"
    );
    assert!(
        !ghost_plan.erased_spec_fns.contains("emit"),
        "P0-08: runtime function `emit` with inline `proof {{ trivial }}` MUST NOT be in erased_spec_fns!"
    );

    // P0-08 Negative 1: inline `proof { trivial }` without `import std.proof` MUST still fail E0750!
    let r_p08_no_imp = check_fresh(
        r#"
pub fn emit_no_import() {
    proof { trivial }
    print("observable")
}
"#,
    );
    assert!(
        !r_p08_no_imp.ok && r_p08_no_imp.diagnostics.iter().any(|d| d.code == "E0750"),
        "P0-08: inline `proof {{ ... }}` without `import std.proof` MUST emit E0750: {:?}",
        r_p08_no_imp.diagnostics
    );

    // P0-08 Negative 2: invalid tactic inside runtime fn MUST still fail E0751!
    let r_p08_bad_tac = check_fresh(
        r#"
import std.proof
pub fn emit_bad_tactic() {
    proof { intro bogus }
    print("observable")
}
"#,
    );
    assert!(
        !r_p08_bad_tac.ok && r_p08_bad_tac.diagnostics.iter().any(|d| d.code == "E0751"),
        "P0-08: invalid inline tactic MUST emit E0751: {:?}",
        r_p08_bad_tac.diagnostics
    );

    // P0-08 Negative 3: runtime body bug after `proof { trivial }` MUST NOT be skipped!
    assert_rejected(
        "p0_08_runtime_body_still_verified",
        r#"
import std.proof
pub fn bad_after_proof(x Int) Int
    ensures result > 100
{
    proof { trivial }
    x
}
"#,
    );

    // --- P1-02: `@verify.opaque` pure Bool helper MUST NOT be unfolded by L0 unless revealed ---
    let r_opaque_unrevealed = check_fresh(
        r#"
import std.verify

@verify.opaque
pub pure fn is_nonneg(x Int) Bool {
    x >= 0
}

pub pure fn bad_uses_opaque(x Int)
    requires x >= 0
    ensures is_nonneg(x)
{
}
"#,
    );
    assert!(
        !r_opaque_unrevealed.ok
            && r_opaque_unrevealed.diagnostics.iter().all(|d| d.code != "E0216")
            && r_opaque_unrevealed
                .diagnostics
                .iter()
                .any(|d| d.message.contains("ensures")),
        "P1-02: unrevealed `@verify.opaque` pure Bool helper MUST fail ensures verification (not be unfolded by L0): {:?}",
        r_opaque_unrevealed.diagnostics
    );
    let r_opaque_revealed = check_fresh(
        r#"
import std.verify

@verify.opaque
pub pure fn is_nonneg(x Int) Bool {
    x >= 0
}

pub pure fn ok_reveals_opaque(x Int)
    requires x >= 0
    ensures is_nonneg(x)
{
    assert is_nonneg(x) by {
        reveal(is_nonneg)
    }
}
"#,
    );
    assert!(
        r_opaque_revealed.ok,
        "P1-02: revealing `@verify.opaque` helper in scoped `assert ... by {{ reveal(...) }}` must succeed: {:?}",
        r_opaque_revealed.diagnostics
    );

    // --- P1-02 Round-2: `ghost { reveal(is_nonneg) }` MUST NOT leak out of ghost block,
    //     and calling `reveal(...)` outside ghost/proof blocks MUST fail E0703! ---
    assert_rejected(
        "p1_02_ghost_reveal_does_not_leak",
        r#"
import std.verify

@verify.opaque
pub pure fn is_nonneg(x Int) Bool {
    x >= 0
}

pub fn bad_ghost_reveal_leak(x Int)
    requires x >= 0
    ensures is_nonneg(x)
{
    ghost {
        reveal(is_nonneg)
    }
}
"#,
    );
    let r_runtime_reveal = check_fresh(
        r#"
import std.verify

@verify.opaque
pub pure fn is_nonneg(x Int) Bool {
    x >= 0
}

pub fn bad_runtime_reveal(x Int)
    requires x >= 0
    ensures is_nonneg(x)
{
    reveal(is_nonneg)
}
"#,
    );
    assert!(
        !r_runtime_reveal.ok && r_runtime_reveal.diagnostics.iter().any(|d| d.code == "E0703"),
        "P1-02: calling `reveal(...)` outside ghost/proof scope MUST fail with E0703: {:?}",
        r_runtime_reveal.diagnostics
    );

    // --- P0-04 Round-2: Unknown-width UInt64, narrow shift wrap, and named UInt8 const folding ---
    assert_rejected(
        "p0_04_u64_if_bitnot_not_clamped_to_i64_max",
        r#"
pub pure fn bad_u64_if_not(b Bool, x UInt64) Bool
    ensures result
{
    (~(if b { x } else { x })) <= (9223372036854775807.as(UInt64))
}
"#,
    );
    assert_rejected(
        "p0_04_int8_shl_bitnot_rejects_unwrapped_neg129",
        r#"
pub pure fn bad_i8_shl_not() Bool
    ensures result
{
    ((~((64.as(Int8)) << 1)).as!(Int)) == -129
}
"#,
    );
    let r_i8_shl_ok = check_fresh(
        r#"
pub pure fn ok_i8_shl_not() Bool
    ensures result
{
    ((~((64.as(Int8)) << 1)).as!(Int)) == 127
}
"#,
    );
    assert!(
        r_i8_shl_ok.ok,
        "P0-04: `((~((64 as Int8) << 1)) as Int) == 127` must verify cleanly: {:?}",
        r_i8_shl_ok.diagnostics
    );
    assert_rejected(
        "p0_04_named_uint8_const_bitnot_not_negative",
        r#"
const Z UInt8 = 0
const INV_Z UInt8 = ~Z

pub pure fn bad_const_not() Bool
    ensures result
{
    ((~Z).as!(Int)) < 0 || (INV_Z.as!(Int)) < 0
}
"#,
    );
    let r_const_u8_ok = check_fresh(
        r#"
const Z UInt8 = 0
const INV_Z UInt8 = ~Z

pub pure fn ok_const_not() Bool
    ensures result
{
    ((~Z).as!(Int)) == 255 && (INV_Z.as!(Int)) == 255
}
"#,
    );
    assert!(
        r_const_u8_ok.ok,
        "P0-04: named `const Z UInt8 = 0`, `~Z == 255` must verify cleanly: {:?}",
        r_const_u8_ok.diagnostics
    );

    // --- P0-08 Round-2: Nested tactic inside call arg MUST NOT escape E0750 / E0751,
    //     and tactic-only fn without `@proof.fn` MUST enforce Peano Nat `E0752` gate! ---
    let r_nested_no_import = check_fresh(
        r#"
pub fn id(x Int) Int { x }
pub fn sneaky() Int {
    id({ proof { intro bogus }; 42 })
}
"#,
    );
    assert!(
        !r_nested_no_import.ok
            && r_nested_no_import.diagnostics.iter().any(|d| d.code == "E0750"),
        "P0-08: nested `proof {{ ... }}` inside call argument without `import std.proof` MUST fail E0750: {:?}",
        r_nested_no_import.diagnostics
    );
    let r_nested_bad_tactic = check_fresh(
        r#"
import std.proof
pub fn id(x Int) Int { x }
pub fn sneaky() Int {
    id({ proof { intro bogus }; 42 })
}
"#,
    );
    assert!(
        !r_nested_bad_tactic.ok
            && r_nested_bad_tactic.diagnostics.iter().any(|d| d.code == "E0751"),
        "P0-08: invalid nested `proof {{ intro bogus }}` inside call argument MUST fail E0751: {:?}",
        r_nested_bad_tactic.diagnostics
    );
    let r_implicit_peano_neg = check_fresh(
        r#"
import std.proof

pub fn implicit_nat_thm(n Int)
    ensures n >= 0
{
    proof {
        intro n
        use n
        refl
    }
}

pub fn bad_caller(x Int) Int
    ensures result >= 0
{
    ghost {
        implicit_nat_thm(x)
    }
    x
}
"#,
    );
    assert!(
        !r_implicit_peano_neg.ok
            && r_implicit_peano_neg.diagnostics.iter().any(|d| d.code == "E0752"),
        "P0-08: calling tactic-only Peano-Nat function without `@proof.fn` on unconstrained signed `Int` MUST enforce E0752: {:?}",
        r_implicit_peano_neg.diagnostics
    );
    let r_implicit_peano_ok = check_fresh(
        r#"
import std.proof

pub fn implicit_nat_thm(n Int)
    ensures n >= 0
{
    proof {
        intro n
        use n
        refl
    }
}

pub fn good_caller(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    ghost {
        implicit_nat_thm(x)
    }
    x
}
"#,
    );
    assert!(
        r_implicit_peano_ok.ok,
        "P0-08: calling tactic-only Peano-Nat function with `requires x >= 0` inside `ghost` should succeed: {:?}",
        r_implicit_peano_ok.diagnostics
    );

    // --- P1-01 Round-2: Float32 `%` rejected consistently upstream with E0205 ---
    let r_f32_mod = check_fresh(
        r#"
pub pure fn bad_f32_mod(a Float32, b Float32) Float32 {
    a % b
}
"#,
    );
    assert!(
        !r_f32_mod.ok && r_f32_mod.diagnostics.iter().any(|d| d.code == "E0205"),
        "P1-01: floating-point `%` MUST be rejected consistently upstream with E0205: {:?}",
        r_f32_mod.diagnostics
    );

    // --- P0-04 Round-3: Narrow `Int8` shift roundtrip `((x << 1) >> 1) == x` MUST FAIL ---
    // At `x = 64`, `(64 as Int8) << 1 == -128`, `>> 1 == -64 != 64`!
    let r_i8_shift_id_bad = check_fresh(
        r#"
pub pure fn bad_i8_shift_id(x Int8) Bool
    ensures result
{
    ((x << 1) >> 1) == x
}
"#,
    );
    assert!(
        !r_i8_shift_id_bad.ok,
        "P0-04: `((x << 1) >> 1) == x` for unconstrained `x: Int8` (x=64 -> -64) MUST FAIL: {:?}",
        r_i8_shift_id_bad.diagnostics
    );
    let r_i8_shift_id_ok = check_fresh(
        r#"
pub pure fn good_i8_shift_id(x Int8) Bool
    requires x >= -64 && x <= 63
    ensures result
{
    ((x << 1) >> 1) == x
}
"#,
    );
    assert!(
        r_i8_shift_id_ok.ok,
        "P0-04: `((x << 1) >> 1) == x` for `x: Int8` in `[-64, 63]` should verify: {:?}",
        r_i8_shift_id_ok.diagnostics
    );

    // --- P0-04 Round-3: Untracked index fallback `[x][0] <= i64::MAX` for `x: UInt64` MUST FAIL ---
    let r_u64_idx_bad = check_fresh(
        r#"
pub pure fn bad_u64_index_top(x UInt64) Bool
    ensures result
{
    [x][0] <= (9223372036854775807.as(UInt64))
}
"#,
    );
    assert!(
        !r_u64_idx_bad.ok,
        "P0-04: `[x][0] <= i64::MAX` for `x: UInt64` MUST NOT fall back to FULL_I64 and prove true: {:?}",
        r_u64_idx_bad.diagnostics
    );

    // --- P0-08 Round-3: Quantified Peano `Nat` domain MUST NOT escape call gate ---
    let r_quant_peano_bad = check_fresh(
        r#"
import std.proof

pub fn bogus()
    ensures forall n Int { n >= 0 }
{
    proof {
        intro n
        use n
        refl
    }
}

pub fn exploit(x Int) Int
    ensures result >= 0
{
    ghost {
        bogus()
    }
    x
}
"#,
    );
    assert!(
        !r_quant_peano_bad.ok
            && r_quant_peano_bad.diagnostics.iter().any(|d| d.code == "E0751"),
        "P0-08: `forall n Int {{ n >= 0 }}` in Peano Layer-3 proof MUST fail E0751 and never bridge: {:?}",
        r_quant_peano_bad.diagnostics
    );

    // --- P0-08 Round-3: Empty overloaded `proof fn f() ensures false {}` MUST NOT alias `f(n Int)` ---
    let r_overload_alias_bad = check_fresh(
        r#"
import std.proof

pub fn f(n Int)
    ensures n == n
{
    proof {
        intro n
        refl
    }
}

pub proof fn f()
    ensures false
{}

pub fn use_empty_overload() Int
    ensures false
{
    ghost {
        f()
    }
    0
}
"#,
    );
    assert!(
        !r_overload_alias_bad.ok
            && r_overload_alias_bad.diagnostics.iter().any(|d| d.code == "E0751"),
        "P0-08: empty `proof fn f() ensures false {{}}` MUST fail E0751 and never alias valid `f(n Int)`: {:?}",
        r_overload_alias_bad.diagnostics
    );
    assert!(
        r_overload_alias_bad
            .diagnostics
            .iter()
            .any(|d| d.code == "E0430" || d.code == "E0602" || d.message.contains("ensures")),
        "P0-08: caller of unverified empty `proof fn f()` MUST NOT inherit `ensures false`: {:?}",
        r_overload_alias_bad.diagnostics
    );

    // --- P0-04 Round-4: Quantifier binder MUST NOT inherit outer `UInt64` scalar kind ---
    let r_quant_shadow_bad = check_fresh(
        r#"
pub fn bad_quant_shadow(x UInt64) Int
    ensures forall x Int { (x | 0) >= 0 }
{
    0
}
"#,
    );
    assert!(
        !r_quant_shadow_bad.ok,
        "P0-04: `forall x Int {{ (x | 0) >= 0 }}` with outer `x UInt64` MUST be rejected (x = -1 refutes): {:?}",
        r_quant_shadow_bad.diagnostics
    );

    // --- P0-08 Round-4: Peano `requires !(forall n UInt64 { n >= 0 })` MUST be guarded at call site ---
    let r_peano_req_bad = check_fresh(
        r#"
import std.proof

pub proof fn absurd_from_peano_req()
    requires !(forall n UInt64 { n >= 0 })
    ensures false
{
    proof {
        intro h
        apply h
        intro n
        use n
        refl
    }
}

pub fn exploit_peano_req() Int
    ensures false
{
    ghost {
        absurd_from_peano_req()
    }
    0
}
"#,
    );
    assert!(
        !r_peano_req_bad.ok
            && r_peano_req_bad.diagnostics.iter().any(|d| d.code == "E0440"),
        "P0-08: calling Peano theorem with `requires !(forall n UInt64 {{ n >= 0 }})` MUST fail E0440 when normalized with `n >= 0`: {:?}",
        r_peano_req_bad.diagnostics
    );

    // --- P0-08 Round-4: Capture-avoiding substitution MUST NOT capture caller arg `n` under `exists n` ---
    let r_capture_bad = check_fresh(
        r#"
import std.proof

pub proof fn has_succ(x UInt64)
    ensures exists n UInt64 { n == succ(x) }
{
    proof {
        intro x
        use succ(x)
        refl
    }
}

pub fn exploit_capture(n UInt64) Int
    ensures false
{
    ghost {
        has_succ(n)
    }
    0
}
"#,
    );
    assert!(
        !r_capture_bad.ok
            && !r_capture_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0751" || d.code == "E0752")
            && r_capture_bad
                .diagnostics
                .iter()
                .any(|d| d.code == "E0430" || d.code == "E0602" || d.message.contains("ensures")),
        "P0-08: instantiating `exists n UInt64 {{ n == succ(x) }}` with arg `n` MUST verify theorem, alpha-rename binder, and NEVER derive `false`: {:?}",
        r_capture_bad.diagnostics
    );

    // --- P0-08 Round-5 (#3): Capture-avoiding substitution MUST recursively rename inside block `Stmt::Let` ---
    let r_block_cap = check_fresh(
        r#"
pub fn has_other(x Int) Int
    ensures exists n Int { let y = n; y != x }
{
    0
}
pub fn exploit_block_capture(n Int) Int
    ensures false
{
    discard has_other(n)
    0
}
"#,
    );
    assert!(
        !r_block_cap.ok
            && r_block_cap
                .diagnostics
                .iter()
                .any(|d| d.code == "E0430" || d.code == "E0602" || d.message.contains("ensures")),
        "P0-08 R5 #3: substituting `x -> n` into `exists n Int {{ let y = n; y != x }}` MUST rename `let y = n` and NEVER derive `false`: {:?}",
        r_block_cap.diagnostics
    );

    // --- P0-08 Round-6 (#4): Match pattern binders MUST alpha-rename under `x -> n` ---
    let r_pat_cap = check_fresh(
        "pub fn pat_id(x Int) Int ensures { let y = match 0 { n => x }\n y == x } { 0 }\npub fn exploit_pat(n Int) Int requires n == 1 ensures false { discard pat_id(n)\n 0 }\n",
    );
    assert!(
        !r_pat_cap.ok && r_pat_cap.diagnostics.iter().any(|d| d.code == "E0430" || d.code == "E0602" || d.message.contains("ensures")),
        "P0-08 R6 #4: substituting `x -> n` into `match 0 {{ n => x }}` MUST alpha-rename pattern binder `n`: {:?}",
        r_pat_cap.diagnostics
    );
}
