use super::*;

    #[test]
    fn mir_verify_milestone3_casts_records_and_pure_calls_suite() {
        let src = r#"
pub alias Pos = Int where self > 0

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

// --- 1. Exact two's-complement scalar integer wrapping casts & narrow widths ---
pub fn cast_u8_wrap_proved() Int
    ensures result == 0
{
    (wrapping { 256.as(UInt8) }).as!(Int)
}

pub fn cast_neg1_u8_proved() Int
    ensures result == 255
{
    (wrapping { (-1).as!(UInt8) }).as!(Int)
}

pub fn cast_128_i8_proved() Int
    ensures result == -128
{
    (wrapping { 128.as(Int8) }).as!(Int)
}

pub fn cast_u8_range_proved(x Int) Int
    ensures result >= 0 && result <= 255
{
    (wrapping { x.as!(UInt8) }).as!(Int)
}

pub fn cast_i16_range_proved(x Int) Int
    ensures result >= -32768 && result <= 32767
{
    (wrapping { x.as!(Int16) }).as!(Int)
}

pub fn narrow_u8_add_proved(a UInt8, b UInt8) Int
    ensures result >= 0 && result <= 255
{
    (a + b).as!(Int)
}

pub fn narrow_u8_inc_wraps_refuted(a UInt8) Int
    ensures result > (a.as!(Int))
{
    (a + (1.as(UInt8))).as!(Int)
}

pub fn narrow_i8_after_loop_refuted(a Int8) Int
    ensures a + 1 == (a.as!(Int)) + 1
{
    var k = 0
    while false
        invariant true
        decreases 0
    {
        k = 1
    }
    a.as!(Int)
}

pub fn refined_alias_cast_unsupported(x Int) Int
    ensures result > 0
{
    (x.as!(Pos)).as!(Int)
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
    let bp = BytePair { lo = wrapping { x.as!(UInt8) }, hi = 0.as(UInt8) }
    bp.lo.as!(Int)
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
            ("let n = 16777216 + gpu_local_id_x(); let d = n.as!(Float32).as!(Int) - n; if d == 0 { discard gpu_barrier() }", "E0842"),
            ("var x = 0; match 0 { _ if { x = gpu_local_id_x(); false } => {} _ => { if x == 0 { discard gpu_barrier() } } }", "E0842"),
            ("match 0 { _ if { if gpu_local_id_x() == 0 { return }; false } => {} _ => { discard gpu_barrier() } }", "E0842"),
            ("var x = gpu_global_id_x(); match 0 { _ if { x = 0; false } => {} _ => { out[x] = 1.0f32 } }", "E0843"),
            ("var x = 0; x += { x = gpu_local_id_x(); 0 }; if x == 0 { discard gpu_barrier() }", "E0842"),
            ("var x = 0; while { x = gpu_local_id_x(); false } { x = 0 }; if x == 0 { discard gpu_barrier() }", "E0842"),
            ("match (1, 2) { 1 => {} _ => {} }", "E0844"),
            ("let pair = (1, 2); let x = match pair { v => v.1 }; out[gpu_global_id_x()] = x.as!(Float32)", "E0844"),
        ];
        for (body, code) in cases {
            let src = format!("import taut_nn.gpu\n@gpu.kernel\npub fn probe(inout out List[Float32]) {{ {body} }}");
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
            ("", "inout out List[Float32]", "let i = gpu_global_id_x(); out[i] = ((16777216 + i).as(Float64) - 16777216.0).as!(Float32)"),
            ("", "inout out List[Float32]", "let x = 16777217.0; out[gpu_global_id_x()] = x.as!(Float32)"),
            ("", "inout out List[Float32]", "out[gpu_global_id_x()] = (16777217.0 - 16777216.0).as!(Float32)"),
            ("", "inout out List[Float32]", "let v Float64 = 2.0; out[gpu_global_id_x()] = v.as!(Float32)"),
            ("alias Wide = Float", "input List[Wide], inout out List[Float32]", "let i = gpu_global_id_x(); out[i] = input[i].as!(Float32)"),
            ("@gpu.struct(\"std430\")\npub record Cell { value Float64 }", "input List[Cell], inout out List[Float32]", "let i = gpu_global_id_x(); out[i] = input[i].value.as!(Float32)"),
        ];
        for (declarations, params, body) in fixtures {
            let src = format!("import taut_nn.gpu\n{declarations}\n@gpu.kernel\npub fn probe({params}) {{ {body} }}");
            let report = check_program(&parse(&src).unwrap());
            assert!(report.diagnostics.iter().any(|d| d.code == "E0844" && d.message.contains("Float64")), "{src}: {:?}", report.diagnostics);
        }
        let src = "import taut_nn.gpu\n@gpu.kernel\npub fn probe(input List[Float32], inout out List[Float32]) { let i = gpu_global_id_x(); out[i] = input[i] + 1.0 }\npub fn host(x Float64) Float64 { x + 1.0 }";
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
    op.as!(Int32)
}

pub fn demo() Int {
    let xs List[Op] = [Op.Add, Op.Sub, Op.Mul, Op.Div]
    let f Flag = Flag.Sticky
    let sz = (size_of[Op]().as!(Int)) + (size_of[Flag]().as!(Int))
    op_weight(xs[0]) + (op_code(Op.Div).as!(Int)) + (f.as!(Int)) + sz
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
pub fn bad(x Int32) Op { x.as!(Op) }
"#;
        let r = check_program(&parse(bad_forge).unwrap());
        assert!(!r.ok && r.diagnostics.iter().any(|d| d.code == "E0205"), "expected E0205 rejecting Int32 as Op forge: {:?}", r.diagnostics);
    }

    #[test]
    fn e1_interprocedural_pure_relational_branch_and_length_summaries_zero_annotations() {
        // Notice ZERO `ensures` annotations on `clamp_idx`, `abs_val`, `append_one`,
        // `add_two`, or `add_one` (and `add_two` is declared BEFORE `add_one`!).
        let src = r#"
pub pure fn clamp_idx(x Int, lo Int, hi Int) Int
    requires lo <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub pure fn abs_val(x Int) Int {
    if x < 0 { -x } else { x }
}

pub pure fn append_one(xs List[Int], v Int) List[Int] {
    push(xs, v)
}

pub pure fn add_two(x Int) Int {
    add_one(x) + 1
}

pub pure fn add_one(x Int) Int {
    x + 1
}

pub fn use_zero_annotation_summaries(xs List[Int], k Int, x Int) Int
    requires len(xs) > 0
    ensures result >= 0
{
    let idx = clamp_idx(k, 0, len(xs) - 1)
    let v = xs[idx]
    let ys = append_one(xs, v)
    let last = ys[len(xs)]
    let a = abs_val(last)
    let b = add_two(a)
    assert(b >= a + 2)
    b
}
"#;
        let prog = parse(src).expect("parse E1 zero-annotation summary program");
        let rep = check_program(&prog);
        assert!(
            rep.ok,
            "E1 zero-annotation interprocedural summaries failed: {:?}",
            rep.diagnostics
        );
        assert!(
            rep.proved_safe_indices.len() >= 2,
            "expected BOTH `xs[idx]` (via clamp_idx) and `ys[len(xs)]` (via append_one) bounds checks proved safe, got: {:?}",
            rep.proved_safe_indices
        );
    }


    #[test]
    fn f1_scoped_assert_by_opaque_and_reveal_positive_and_negative() {
        // Positive: `@verify.opaque` hides body by default, `assert ... by { reveal(...) }`
        // proves the fact inside the isolated scope and exports ONLY the proved assertion.
        let ok_src = r#"
import std.verify

@verify.opaque
pub pure fn fee_formula(amt Int) Int {
    amt * 3 + 7
}

pub fn test_reveal_scoped() Int
    ensures result == 37
{
    assert fee_formula(10) == 37 by {
        reveal(fee_formula)
    }
    fee_formula(10)
}
"#;
        let prog_ok = parse(ok_src).unwrap();
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "F1 positive `assert ... by {{ reveal(...) }}` failed: {:?}",
            rep_ok.diagnostics
        );

        // Negative 1: without `reveal`, `@verify.opaque` body stays hidden -> MUST fail closed!
        let hidden_src = r#"
import std.verify

@verify.opaque
pub pure fn fee_formula(amt Int) Int {
    amt * 3 + 7
}

pub ghost fn test_opaque_stays_hidden() {
    assert fee_formula(10) == 37
}
"#;
        let prog_hidden = parse(hidden_src).unwrap();
        let rep_hidden = check_program(&prog_hidden);
        assert!(
            !rep_hidden.ok && rep_hidden.diagnostics.iter().any(|d| d.code == "E0434"),
            "F1 negative: unrevealed `@verify.opaque` body MUST NOT leak to Z3: {:?}",
            rep_hidden.diagnostics
        );

        // Negative 2: `reveal(fee_formula)` inside `assert ... by { ... }` MUST NOT leak out
        // into subsequent assertions after the `by` block closes!
        let scope_leak_src = r#"
import std.verify

@verify.opaque
pub pure fn fee_formula(amt Int) Int {
    amt * 3 + 7
}

pub ghost fn test_reveal_does_not_leak() {
    assert fee_formula(10) == 37 by {
        reveal(fee_formula)
    }
    assert fee_formula(20) == 67
}
"#;
        let prog_leak = parse(scope_leak_src).unwrap();
        let rep_leak = check_program(&prog_leak);
        assert!(
            !rep_leak.ok && rep_leak.diagnostics.iter().any(|d| d.code == "E0434"),
            "F1 negative: `reveal` inside `assert ... by` MUST stay scoped and not leak: {:?}",
            rep_leak.diagnostics
        );
    }


    #[test]
    fn f2_ghost_mathematical_views_seq_map_set_multiset_smt_and_non_interference() {
        let ok_src = r#"
pub record LedgerState {
    total Int
    ghost balances GhostMap[Int, Int]
    ghost history GhostSeq[Int]
    ghost seen GhostSet[Int]
    ghost counts GhostMultiset[Int]
}

pub fn credit(inout st LedgerState, acct Int, amt Int)
    requires amt > 0
    ensures st.total == old(st.total) + amt
    ensures st.balances.get(acct) == old(st.balances).get(acct) + amt
    ensures st.seen.contains(acct)
    ensures st.counts.count(acct) == old(st.counts).count(acct) + 1
    ensures st.history.len() == old(st.history).len() + 1
{
    st.total = st.total + amt
    ghost {
        let cur = st.balances.get(acct)
        st.balances = st.balances.insert(acct, cur + amt)
        st.history = st.history.push(amt)
        st.seen = st.seen.insert(acct)
        st.counts = st.counts.insert(acct)
    }
}

pub ghost fn verify_ghost_views_algebra() {
    let m0 = GhostMap[Int, Int].empty()
    let m1 = m0.insert(101, 50)
    let m2 = m1.insert(202, 80)
    assert m2.get(101) == 50
    assert m2.get(202) == 80
    assert m2.get(999) == 0

    let s0 = GhostSeq[Int].empty()
    let s1 = s0.push(10).push(20)
    assert s1.len() == 2
    assert s1.get(0) == 10
    assert s1.get(1) == 20

    let a = GhostSet[Int].empty().insert(7)
    let b = a.union(GhostSet[Int].empty().insert(9))
    assert b.contains(7) && b.contains(9)
    assert a.subset(b)

    let ms = GhostMultiset[Int].empty().insert(5).insert(5).remove(5)
    assert ms.count(5) == 1
}
"#;
        let prog_ok = parse(ok_src).unwrap();
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "F2 ghost mathematical views SMT verification failed: {:?}",
            rep_ok.diagnostics
        );

        // Negative 1: false GhostMap assertion rejected fail-closed
        let bad_val = parse(r#"
pub ghost fn bad_map_assertion() {
    let m = GhostMap[Int, Int].empty().insert(1, 42)
    assert m.get(1) == 99
}
"#).unwrap();
        let rep_bad = check_program(&bad_val);
        assert!(
            !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0434"),
            "F2 negative: false GhostMap assertion MUST fail: {:?}",
            rep_bad.diagnostics
        );

        // Negative 2: leaking GhostMap value into production return triggers E0703 non-interference!
        let leak_src = parse(r#"
pub record BoxM {
    ghost m GhostMap[Int, Int]
    x Int
}

pub fn leak_ghost_map(b BoxM) Int {
    b.m.get(1)
}
"#).unwrap();
        let rep_leak = check_program(&leak_src);
        assert!(
            !rep_leak.ok && rep_leak.diagnostics.iter().any(|d| d.code == "E0703"),
            "F2 negative: leaking GhostMap into production return MUST emit E0703: {:?}",
            rep_leak.diagnostics
        );
    }


    #[test]
    fn f3_unbounded_typed_quantifiers_and_triggers_positive_and_negative() {
        let ok_src = r#"
pub pure fn double_it(x Int) Int {
    x + x
}

pub ghost fn test_unbounded_quantifiers_with_triggers(k Int) {
    assert forall x Int @verify.trigger(double_it(x)) { double_it(x) == 2 * x }
    assert exists y Int { y > k && y < k + 2 }
}
"#;
        let prog_ok = parse(ok_src).unwrap();
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "F3 unbounded typed quantifiers + @verify.trigger failed: {:?}",
            rep_ok.diagnostics
        );

        // Negative: false unbounded universal quantifier rejected fail-closed
        let bad_src = parse(r#"
pub ghost fn bad_unbounded_forall() {
    assert forall x Int { x + 1 > 2 * x }
}
"#).unwrap();
        let rep_bad = check_program(&bad_src);
        assert!(
            !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0434"),
            "F3 negative: false unbounded forall MUST fail: {:?}",
            rep_bad.diagnostics
        );
    }


    #[test]
    fn f4_ghost_linear_records_single_consumption_and_zero_drop() {
        let ok_src = r#"
@linear pub ghost record ReservationToken {
    sku Int
    qty Int
}

impl ReservationToken {
    pub fn open(sku Int, qty Int) ReservationToken {
        ReservationToken { sku = sku, qty = qty }
    }
    pub fn consume(self) {}
}

pub fn valid_linear_flow(sku Int, qty Int) Int {
    let tok = ReservationToken.open(sku, qty)
    tok.consume()
    qty
}
"#;
        let prog_ok = parse(ok_src).unwrap();
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "F4 valid @@linear ghost record flow failed: {:?}",
            rep_ok.diagnostics
        );

        // Negative 1: silent drop of `ghost linear` token -> E0821
        let drop_src = parse(r#"
@linear pub ghost record ReservationToken {
    sku Int
    qty Int
}

pub fn dropped_token(sku Int, qty Int) Int {
    let tok = ReservationToken { sku = sku, qty = qty }
    qty
}
"#).unwrap();
        let rep_drop = check_program(&drop_src);
        assert!(
            !rep_drop.ok && rep_drop.diagnostics.iter().any(|d| d.code == "E0821"),
            "F4 negative: dropped ghost linear token MUST emit E0821: {:?}",
            rep_drop.diagnostics
        );

        // Negative 2: double consumption of `ghost linear` token -> E0821
        let double_src = parse(r#"
@linear pub ghost record ReservationToken {
    sku Int
    qty Int
}

impl ReservationToken {
    pub fn consume(self) {}
}

pub fn double_consumed_token(sku Int, qty Int) {
    let tok = ReservationToken { sku = sku, qty = qty }
    tok.consume()
    tok.consume()
}
"#).unwrap();
        let rep_double = check_program(&double_src);
        assert!(
            !rep_double.ok && rep_double.diagnostics.iter().any(|d| d.code == "E0821"),
            "F4 negative: double-consumed ghost linear token MUST emit E0821: {:?}",
            rep_double.diagnostics
        );
    }

    #[test]
    fn d45_houdini_compiler_native_inductive_loop_invariants_positive_and_fail_closed() {
        // 1. Positive: 5 classic zero-annotation multi-variable / branching / piecewise loops
        //    (`cggmp2005`, `gsv2008`, `jm2006`, `bhmr2007`, `gj2007`) proved purely by Houdini!
        let ok_src = r#"
import std.verify

@verify.opaque
pure fn oracle(step Int) Int { step }

pub pure fn cggmp2005() Int {
    var i Int = 1
    var j Int = 10
    while j >= i {
        i = i + 2
        j = j - 1
    }
    ghost { assert j == 6 }
    j
}

pub pure fn gsv2008(y0 Int) Int
    requires -1000 <= y0 && y0 <= 1000
{
    var x Int = -50
    var y Int = y0
    while x < 0 {
        x = x + y
        y = y + 1
    }
    ghost { assert y > 0 }
    y
}

pub pure fn jm2006(i Int, j Int) Int
    requires 0 <= i && i <= 1000 && 0 <= j && j <= 1000
{
    var x Int = i
    var y Int = j
    while x != 0 {
        x = x - 1
        y = y - 1
    }
    if i == j {
        ghost { assert y == 0 }
    }
    y
}

pub pure fn bhmr2007(n Int) Int
    requires 0 <= n && n <= 1000
{
    var i Int = 0
    var a Int = 0
    var b Int = 0
    while i < n {
        if oracle(i) != 0 {
            a = a + 1
            b = b + 2
        } else {
            a = a + 2
            b = b + 1
        }
        i = i + 1
    }
    ghost { assert a + b == 3 * n }
    a + b
}

pub pure fn gj2007() Int {
    var x Int = 0
    var y Int = 50
    while x < 100 {
        if x < 50 {
            x = x + 1
        } else {
            x = x + 1
            y = y + 1
        }
    }
    ghost { assert y == 100 }
    y
}
"#;
        let prog_ok = parse(ok_src).expect("parse houdini ok");
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "Houdini should prove all 5 classic unannotated loops, got: {:?}",
            rep_ok.diagnostics
        );

        // 2. Negative (Fail-Closed Soundness): false post-loop assertion & circular inside-loop assert MUST FAIL!
        let bad_post = r#"
pub pure fn cggmp2005_bug() Int {
    var i Int = 1
    var j Int = 10
    while j >= i {
        i = i + 2
        j = j - 1
    }
    ghost { assert j == 5 }
    j
}
"#;
        let rep_bad1 = check_program(&parse(bad_post).expect("parse bad1"));
        assert!(!rep_bad1.ok, "Houdini MUST reject false post-loop assertion j == 5");

        let bad_circular = r#"
pub pure fn circular_assert_must_fail(n Int) Int
    requires 0 <= n && n <= 100
{
    var i Int = 0
    var x Int = 0
    while i < n {
        ghost { assert x == 42 }
        i = i + 1
    }
    x
}
"#;
        let rep_bad2 = check_program(&parse(bad_circular).expect("parse bad2"));
        assert!(!rep_bad2.ok, "Houdini MUST never circularly assume in-loop assert");
    }

    #[test]
    fn def185_refined_alias_auto_opaque_and_non_vacuous_pure_summary() {
        // Regression for DEF-185:
        // 1. `ctx_init` must preserve refined alias parameter types (`Reg`, `Shift2`) on SMT pure
        //    functions so `auto_opaque` includes their domain guards in universally quantified
        //    contract axioms (preventing globally UNSAT axioms!).
        // 2. `Bool.as(Int)` must encode as `(ite b 1 0)` instead of raw SMT `Bool`.
        // 3. `verify_candidate_ensures_silent` must reject vacuous proofs so speculative pure
        //    summaries never infer false `result < param` and poison callers with inverted intervals.
        let src = r#"
pub alias Reg = Int where 0 <= self && self <= 31
pub alias Shift2 = Int where 0 <= self && self <= 3

pub pure fn a64_logic_reg(is64 Bool, opc Shift2, rd Reg, rn Reg, rm Reg) UInt32
    ensures (((result.as(Int)) >> 31) & 1) == (is64.as(Int))
    ensures (((result.as(Int)) >> 29) & 3) == opc
    ensures (((result.as(Int)) >> 16) & 31) == rm
    ensures (((result.as(Int)) >> 5) & 31) == rn
    ensures ((result.as(Int)) & 31) == rd
{
    pack_bits[UInt32](
        31: is64,
        30..29: opc,
        28..24: 0x0A,
        23..22: 0,
        21: false,
        20..16: rm,
        15..10: 0,
        9..5: rn,
        4..0: rd,
    )
}

pub pure fn a64_mov_reg(is64 Bool, rd Reg, rm Reg) UInt32 {
    a64_logic_reg(is64, 1, rd, 31, rm)
}

fn sink(w UInt32) {}

pub fn main() {
    sink(a64_mov_reg(true, 0, 21))
    sink(a64_mov_reg(false, 31, 0))
}
"#;
        let prog = parse(src).expect("parse DEF-185 repro");
        let rep = check_program(&prog);
        assert!(
            rep.ok && rep.diagnostics.is_empty(),
            "DEF-185: expected 0 false E0410 diagnostics, got: {:?}",
            rep.diagnostics
        );
        // Verify `a64_mov_reg` never inferred an inverted/contradictory interval or bogus `result < rd`.
        if let Some(mov_sum) = rep.mir.fn_summaries.get("a64_mov_reg")
            && let Some((lo, hi)) = mov_sum.inferred_ret_interval
        {
            assert!(
                lo <= hi && lo >= 0 && hi <= u32::MAX as i64,
                "DEF-185: a64_mov_reg inferred invalid interval [{lo}, {hi}]"
            );
        }

        // Soundness negative control: `ghost { assert a64_mov_reg(true, 0, 21) < 0 }` MUST be rejected
        // (before DEF-185, vacuous summary `result < rd` made `result < 0` falsely provable!).
        let bad_src = format!(
            "{}\npub fn bad_caller() {{ ghost {{ assert a64_mov_reg(true, 0, 21) < 0 }} }}\n",
            src
        );
        let bad_rep = check_program(&parse(&bad_src).expect("parse DEF-185 negative"));
        assert!(
            !bad_rep.ok,
            "DEF-185: false `a64_mov_reg(true, 0, 21) < 0` must NEVER be proved!"
        );

        // Vacuous-premise summary guard: a pure fn whose preconditions are contradictory
        // (`requires x > 10 && x < 0`) must NEVER vacuously infer `result < x` via Z3.
        let vac_src = r#"
pub pure fn vacuous_fn(x Int) Int
    requires x > 10 && x < 0
{
    if x >= 0 { x + 1 } else { x + 2 }
}
"#;
        let vac_prog = parse(vac_src).expect("parse vacuous pure fn");
        let vac_rep = check_program(&vac_prog);
        if let Some(vsum) = vac_rep.mir.fn_summaries.get("vacuous_fn")
            && let Some((lo, hi)) = vsum.inferred_ret_interval
        {
            assert!(
                lo <= hi,
                "DEF-185: vacuous pure fn must not infer inverted interval [{lo}, {hi}]"
            );
        }
    }

    #[test]
    fn def186_while_body_early_return_propagates_to_pure_summary() {
        // Regression for DEF-186: early `return` inside a `while` loop MUST propagate to outer
        // `saw_return` so Phase-1 pure-summary inference NEVER summarizes `find_idx` as `result == -1`!
        let src = r#"
pure fn find_idx(xs List[Int], target Int) Int {
    var i = 0
    while i < len(xs) {
        if xs[i] == target {
            return i
        }
        i += 1
    }
    -1
}

pub fn valid_caller(xs List[Int]) Int {
    find_idx(xs, 42)
}
"#;
        let rep = check_program(&parse(src).expect("parse DEF-186 valid"));
        assert!(
            rep.ok,
            "DEF-186 valid find_idx should verify cleanly, got: {:?}",
            rep.diagnostics
        );
        if let Some(sum) = rep.mir.fn_summaries.get("find_idx") {
            assert_ne!(
                sum.inferred_ret_interval,
                Some((-1, -1)),
                "DEF-186: find_idx with early return inside while MUST NOT be summarized as [-1, -1]"
            );
        }

        // Soundness negative control: `ghost { assert find_idx(xs, 42) == -1 }` MUST FAIL!
        let bad_src = format!(
            "{}\npub fn unsound_caller(xs List[Int]) {{ ghost {{ assert find_idx(xs, 42) == -1 }} }}\n",
            src
        );
        let bad_rep = check_program(&parse(&bad_src).expect("parse DEF-186 negative"));
        assert!(
            !bad_rep.ok,
            "DEF-186: false `find_idx(xs, 42) == -1` must NEVER be proved!"
        );
    }

    #[test]
    fn def188_wrapping_cast_two_complement_soundness_negative_and_positive() {
        // Negative 1 (DEF-188 ex-falso repro): `x.wrapping_as(Int32)` on `x >= 0x80000000u32`
        // wraps to negative `Int32`, so `a.as(UInt32)` (`E0413`) and `ensures result == 0u32`
        // (`V1004`) MUST be rejected (NEVER vacuously proved via identity `a == x`)!
        let bad_src = r#"
pub pure fn unsound_wrapping_cast(x UInt32) UInt32
    requires x >= 0x80000000u32
    ensures result == 0u32
{
    let a = x.wrapping_as(Int32)
    a.as(UInt32)
}
"#;
        let bad_rep = check_program(&parse(bad_src).expect("parse DEF-188 negative"));
        assert!(
            !bad_rep.ok,
            "DEF-188: `unsound_wrapping_cast` MUST fail verification, got PASS"
        );
        assert!(
            bad_rep.diagnostics.iter().any(|d| d.code == "E0413")
                && bad_rep.diagnostics.iter().any(|d| d.code == "V1004"),
            "DEF-188: expected both E0413 (negative Int32->UInt32) and V1004 (false ensures), got: {:?}",
            bad_rep.diagnostics
        );

        // Negative 2: static `ghost { assert a >= 0i32 }` MUST be refuted (`E0434`).
        let bad_ghost_src = r#"
pub pure fn unsound_wrapping_cast_ghost(x UInt32) Int32
    requires x >= 0x80000000u32
{
    let a = x.wrapping_as(Int32)
    ghost { assert a >= 0i32 }
    a
}
"#;
        let bad_ghost_rep = check_program(&parse(bad_ghost_src).expect("parse DEF-188 ghost negative"));
        assert!(
            !bad_ghost_rep.ok && bad_ghost_rep.diagnostics.iter().any(|d| d.code == "E0434"),
            "DEF-188: `ghost {{ assert a >= 0i32 }}` on wrapped high UInt32 MUST fail E0434, got: {:?}",
            bad_ghost_rep.diagnostics
        );

        // Negative 2: `wrapping { x.as(Int32) }` must likewise never collapse to identity.
        let bad_wrap_blk = r#"
pub pure fn unsound_wrapping_block_cast(x UInt32) Int32
    requires x >= 0x80000000u32
    ensures result >= 0i32
{
    wrapping { x.as(Int32) }
}
"#;
        let bad_blk_rep = check_program(&parse(bad_wrap_blk).expect("parse DEF-188 block negative"));
        assert!(
            !bad_blk_rep.ok,
            "DEF-188: `wrapping {{ x.as(Int32) }}` must not prove `result >= 0i32` for `x >= 0x80000000u32`"
        );

        // Positive: exact two's-complement wrap semantics in both L0 and L1 SMT.
        let ok_src = r#"
pub pure fn wrap_max_u32_to_i32() Int32
    ensures result == -1i32
{
    (0xFFFFFFFFu32).wrapping_as(Int32)
}

pub pure fn wrap_neg_one_to_u32() UInt32
    ensures result == 0xFFFFFFFFu32
{
    (-1i32).wrapping_as(UInt32)
}

pub pure fn wrap_any_to_u8(x Int) UInt8
    ensures result >= 0u8 && result <= 255u8
{
    x.wrapping_as(UInt8)
}

pub pure fn wrap_hi_u32_is_neg(x UInt32) Int32
    requires x >= 0x80000000u32
    ensures result < 0i32
{
    x.wrapping_as(Int32)
}
"#;
        let ok_rep = check_program(&parse(ok_src).expect("parse DEF-188 positive"));
        assert!(
            ok_rep.ok,
            "DEF-188 positive two's-complement wrapping casts must verify cleanly, got: {:?}",
            ok_rep.diagnostics
        );
    }

    #[test]
    fn def190_u64_shr_and_nonneg_bitor_xor_l0fast_and_negative_control() {
        // Positive: `((u >> 1) | (u & 1u64)).as(Int64)` (and `BitXor` + `u >> 63`) MUST discharge
        // purely in `L0Fast` with ZERO `L1Smt` calls so Ubuntu Z3 4.8.12 never hits `undetermined`.
        let ok_src = r#"
pub pure fn fold_round_to_odd_or(u UInt64) Int64
    ensures result >= 0i64
{
    let half = (u >> 1) | (u & 1u64)
    half.as(Int64)
}

pub pure fn fold_round_to_odd_xor(u UInt64) Int64
    ensures result >= 0i64
{
    let half = (u >> 1) ^ (u & 1u64)
    half.as(Int64)
}

pub pure fn top_bit_only(u UInt64) Int64
    ensures result >= 0i64 && result <= 1i64
{
    (u >> 63).as(Int64)
}
"#;
        let ok_rep = check_program(&parse(ok_src).expect("parse DEF-190 positive"));
        assert!(
            ok_rep.ok,
            "DEF-190 positive `((u >> 1) | (u & 1u64)).as(Int64)` must verify cleanly, got: {:?}",
            ok_rep.diagnostics
        );
        let l1_proofs: Vec<_> = ok_rep
            .proofs
            .iter()
            .filter(|p| p.tier == ProofTier::L1Smt)
            .collect();
        assert!(
            l1_proofs.is_empty(),
            "DEF-190 MUST discharge 100% in L0Fast with ZERO L1Smt proofs, got: {:?}",
            l1_proofs
        );
        assert!(
            ok_rep.proofs.iter().any(|p| p.tier == ProofTier::L0Fast),
            "DEF-190 expected L0Fast proofs recorded, got: {:?}",
            ok_rep.proofs
        );
        assert!(
            !ok_rep.infallible_casts.is_empty(),
            "DEF-190 expected infallible casts recorded in L0"
        );

        // Negative control: unshifted `u.as(Int64)` (and `u >> 0`) MUST still fail closed (`E0413`).
        let bad_src = r#"
pub pure fn unshifted_u64_to_i64(u UInt64) Int64 {
    u.as(Int64)
}

pub pure fn shr0_u64_to_i64(u UInt64) Int64 {
    let x = (u >> 0) | (u & 1u64)
    x.as(Int64)
}
"#;
        let bad_rep = check_program(&parse(bad_src).expect("parse DEF-190 negative"));
        let e0413_count = bad_rep
            .diagnostics
            .iter()
            .filter(|d| d.code == "E0413")
            .count();
        assert!(
            !bad_rep.ok && e0413_count == 2,
            "DEF-190 negative control MUST fail closed with 2 E0413 diagnostics, got: {:?}",
            bad_rep.diagnostics
        );
    }

    #[test]
    fn def191_inherent_pure_methods_in_smt_positive_and_fault_injection() {
        // Positive: inherent pure methods (`self.is_cxx()`, `LangStd.is_cxx(self)`, chained pure
        // method calls inside pure bodies, unfolded ADT match equivalence, and refined nominal
        // `type` preserving `DEF-185` parameter aliases) verify cleanly with zero V1005 errors.
        let ok_src = r#"
pub enum LangStd {
    C89,
    C99,
    C11,
    Cxx11,
    Cxx17,
}

pub record LangOptions {
    pub is_cxx Bool,
    pub is_modern Bool,
}

impl LangStd {
    pub pure fn is_cxx(self) Bool {
        match self {
            LangStd.Cxx11 | LangStd.Cxx17 => true
            _ => false
        }
    }

    pub pure fn is_modern_cxx(self) Bool {
        self.is_cxx() && self == LangStd.Cxx17
    }

    pub fn to_options(self) LangOptions
        ensures result.is_cxx == self.is_cxx()
        ensures result.is_modern == self.is_modern_cxx()
    {
        LangOptions {
            is_cxx = self.is_cxx(),
            is_modern = self.is_modern_cxx(),
        }
    }

    pub fn to_options_ufcs(self) LangOptions
        ensures result.is_cxx == LangStd.is_cxx(self)
    {
        LangOptions {
            is_cxx = LangStd.is_cxx(self),
            is_modern = false,
        }
    }
}

pub fn check_unfolded_method_body(s LangStd) LangOptions
    ensures result.is_cxx == s.is_cxx()
{
    if s == LangStd.Cxx11 || s == LangStd.Cxx17 {
        LangOptions { is_cxx = true, is_modern = false }
    } else {
        LangOptions { is_cxx = false, is_modern = false }
    }
}

pub type Port = Int where self >= 0 && self <= 65535

impl Port {
    pub pure fn is_priv(self) Bool {
        self.raw() < 1024
    }
}

pub fn check_nominal_method(p Port) Bool
    requires p.raw() < 100
    ensures result == p.is_priv()
    ensures result == true
{
    p.is_priv()
}
"#;
        let ok_rep = check_program(&parse(ok_src).expect("parse DEF-191 positive"));
        assert!(
            ok_rep.ok,
            "DEF-191 positive inherent pure methods must verify cleanly, got: {:?}",
            ok_rep.diagnostics
        );

        // Fault-injection negative: wrong implementation violating `result.is_cxx == s.is_cxx()`
        // and `result.is_cxx == LangStd.is_cxx(s)` MUST fail with V1004 (never V1005 or vacuous PASS).
        let bad_src = r#"
pub enum LangStd {
    C89,
    C11,
    Cxx17,
}

pub record LangOptions {
    pub is_cxx Bool,
}

impl LangStd {
    pub pure fn is_cxx(self) Bool {
        match self {
            LangStd.Cxx17 => true
            _ => false
        }
    }
}

pub fn bad_options_method(s LangStd) LangOptions
    ensures result.is_cxx == s.is_cxx()
{
    LangOptions { is_cxx = false }
}

pub fn bad_options_ufcs(s LangStd) LangOptions
    ensures result.is_cxx == LangStd.is_cxx(s)
{
    LangOptions { is_cxx = !s.is_cxx() }
}
"#;
        let bad_rep = check_program(&parse(bad_src).expect("parse DEF-191 negative"));
        assert!(
            !bad_rep.ok,
            "DEF-191 fault-injected ensures MUST fail verification"
        );
        let v1004_count = bad_rep.diagnostics.iter().filter(|d| d.code == "V1004").count();
        let has_v1005 = bad_rep.diagnostics.iter().any(|d| d.code == "V1005");
        assert!(
            v1004_count == 2 && !has_v1005,
            "DEF-191 expected exactly 2 V1004 counterexamples and 0 V1005 indirect-call errors, got: {:?}",
            bad_rep.diagnostics
        );
    }

    #[test]
    fn def193_inline_chained_cast_on_call_inherits_callee_ensures_positive_and_negative() {
        // Positive: inline `read_u8(dp, i).as(UInt64)` and `.as(UInt8)` discharge in `L0Fast`
        // (verified via `@verify.checkfree`), chained `.as(UInt64).as(UInt8)` preserves bounds,
        // and relational callee `ensures` discharge in L1 SMT.
        let ok_src = r#"
import std.verify

pub fn read_u8(addr Int, off Int) Int
    ensures 0 <= result && result <= 255
{
    (addr.wrapping_add(off)) & 255
}

pub fn read_bounded(addr Int, lim Int) Int
    requires lim >= 0 && lim <= 255
    ensures 0 <= result && result <= lim
{
    0
}

@verify.checkfree
pub fn inline_call_cast_u64_and_u8(dp Int, i Int) UInt64
    ensures result <= 255u64
{
    let u = read_u8(dp, i).as(UInt64)
    let b = read_u8(dp, i).as(UInt8)
    let c = read_u8(dp, i).as(UInt64).as(UInt8)
    discard b.as(UInt64) + c.as(UInt64)
    u
}

pub fn inline_call_cast_relational_smt(dp Int, lim Int) UInt8
    requires lim >= 0 && lim <= 255
{
    read_bounded(dp, lim).as(UInt8)
}
"#;
        let ok_rep = check_program(&parse(ok_src).expect("parse DEF-193 positive"));
        assert!(
            ok_rep.ok,
            "DEF-193 positive inline call `.as(T)` casts must verify cleanly, got: {:?}",
            ok_rep.diagnostics
        );

        // Negative: unbounded `read_i64` and possibly-negative `read_maybe_neg` MUST fail closed with E0413!
        let bad_src = r#"
pub fn read_i64(addr Int, off Int) Int {
    addr.wrapping_add(off)
}

pub fn read_maybe_neg(addr Int) Int
    ensures result >= -1 && result <= 255
{
    0
}

pub fn bad_cast_unbounded(dp Int, i Int) UInt64 {
    read_i64(dp, i).as(UInt64)
}

pub fn bad_cast_maybe_neg(dp Int) UInt64 {
    read_maybe_neg(dp).as(UInt64)
}
"#;
        let bad_rep = check_program(&parse(bad_src).expect("parse DEF-193 negative"));
        assert!(
            !bad_rep.ok,
            "DEF-193 unbounded/negative call `.as(UInt64)` MUST fail verification"
        );
        let e0413_count = bad_rep.diagnostics.iter().filter(|d| d.code == "E0413").count();
        assert!(
            e0413_count == 2,
            "DEF-193 expected exactly 2 E0413 diagnostics, got: {:?}",
            bad_rep.diagnostics
        );
    }

    #[test]
    fn r1_p1_def191_shadowed_nominal_param_and_enum_variant_receiver_soundness() {
        // 1. Caller variable `x: TypeA` MUST NOT hijack callee `callee_b(x: TypeB)` contract `x.val()`.
        let ok_and_bad = r#"
import std.verify

pub type TypeA = Int
pub type TypeB = Int

impl TypeA {
    pub pure fn val(self) Int { 1 }
}

impl TypeB {
    pub pure fn val(self) Int { 2 }
}

@verify.opaque
pub pure fn callee_b(x TypeB) Int
    ensures result == x.val()
{
    2
}

pub pure fn ok_caller(x TypeA, y TypeB) Int
    ensures result == 2
{
    callee_b(y)
}

pub pure fn bad_caller(x TypeA, y TypeB) Int
    ensures result == 1
{
    callee_b(y)
}
"#;
        let rep = check_program(&parse(ok_and_bad).expect("parse shadowed nominal param"));
        assert!(!rep.ok, "R1 P1: `bad_caller` (`ensures result == 1`) MUST fail closed");
        assert!(
            rep.diagnostics
                .iter()
                .all(|d| d.message.contains("bad_caller") || d.span.line >= 28),
            "R1 P1: only `bad_caller` should fail, got: {:?}",
            rep.diagnostics
        );

        // 2. Qualified enum value `State.Ready.code()` MUST dispatch to `State.code(State.Ready)`
        //    (== 10), NEVER stripping `State.` to an unrelated static `Ready.code()` (== 99).
        let enum_src = r#"
pub enum State {
    Ready,
    Busy,
}

pub type Ready = Int

impl Ready {
    pub pure fn code() Int { 99 }
}

impl State {
    pub pure fn code(self) Int {
        match self {
            State.Ready => 10
            State.Busy => 20
        }
    }
}

pub pure fn ok_enum_method() Int
    ensures result == 10
{
    State.Ready.code()
}

pub pure fn bad_enum_method() Int
    ensures result == 99
{
    State.Ready.code()
}
"#;
        let erep = check_program(&parse(enum_src).expect("parse State.Ready.code()"));
        assert!(
            !erep.ok,
            "R1 P1: `bad_enum_method` (`State.Ready.code() == 99`) MUST fail closed"
        );
        assert!(
            erep.diagnostics
                .iter()
                .all(|d| d.message.contains("bad_enum_method") || d.span.line >= 28),
            "R1 P1: only `bad_enum_method` should fail, got: {:?}",
            erep.diagnostics
        );
    }
