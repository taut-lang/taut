use super::*;

    #[test]
    fn c_call_ptr_unsafe_firewall_arity_and_type_checks() {
        let ok_src = r#"
fn f0() Int { 7 }
fn f2(a Int, b Int) Int { a + b }
pub fn main() Int {
    let p0 = c_fn_ptr(f0)
    let p2 = c_fn_ptr(f2).as!(Int)
    let a = unsafe { c_call_ptr(p0) }
    let b = unsafe { c_call_ptr(p2, 19, 23) }
    let (r0, r1) = unsafe { c_call_ptr_pair(p2, 10, 20) }
    a + b + r0 + r1
}
"#;
        let ok_rep = check_program(&parse(ok_src).unwrap());
        assert!(ok_rep.ok, "valid c_call_ptr must pass: {:?}", ok_rep.diagnostics);

        let bad_src = r#"
fn f0() Int { 1 }
pure fn bad_pure(p Int) Int {
    unsafe { c_call_ptr(p) }
}
pub fn bad_calls() Int {
    let fp = c_fn_ptr(f0)
    let a = c_call_ptr(fp)
    let (x, y) = c_call_ptr_pair(fp)
    let b = unsafe { c_call_ptr() }
    let c = unsafe { c_call_ptr("not_a_ptr", 1) }
    let d = unsafe { c_call_ptr(fp, "bad_arg") }
    let e = unsafe { c_call_ptr(fp, 1, 2, 3, 4, 5, 6, 7, 8, 9) }
    a + x + y + b + c + d + e
}
"#;
        let bad_rep = check_program(&parse(bad_src).unwrap());
        assert!(!bad_rep.ok);
        let codes: Vec<&str> = bad_rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(
            codes.iter().filter(|&&c| c == "E0800").count() >= 2,
            "expected >=2 E0800 for c_call_ptr / c_call_ptr_pair outside unsafe, got {:?}",
            bad_rep.diagnostics
        );
        assert!(
            codes.iter().filter(|&&c| c == "E0202").count() >= 2,
            "expected >=2 E0202 for 0-arg and 10-arg c_call_ptr, got {:?}",
            bad_rep.diagnostics
        );
        assert!(
            codes.iter().filter(|&&c| c == "E0205").count() >= 2,
            "expected >=2 E0205 for non-pointer fn_ptr & Text arg, got {:?}",
            bad_rep.diagnostics
        );
    }


    #[test]
    fn enforces_package_visibility_test_isolation_and_thread_send() {
        // 1. Two files in the SAME package (file_packages[1] == file_packages[2] == 1):
        //    private helper call is ALLOWED!
        let mut same_pkg = parse("fn pkg_secret() Int { 9 }").unwrap();
        for it in &mut same_pkg.items {
            if let taut_syntax::Item::Fn(f) = it {
                f.span.file_id = 1;
            }
        }
        let mut sibling = parse("pub fn main() Int { pkg_secret() }").unwrap();
        for it in &mut sibling.items {
            if let taut_syntax::Item::Fn(f) = it {
                f.span.file_id = 2;
            }
        }
        same_pkg.items.extend(sibling.items);
        same_pkg.file_packages = vec![0, 1, 1];
        let rep_same = check_program(&same_pkg);
        assert!(
            rep_same.ok,
            "same-package private call must succeed, got {:?}",
            rep_same.diagnostics
        );

        // 2. Production file (file_id 2) calling helper defined in `*_test.taut` (file_id 1):
        //    MUST be rejected with E0107!
        same_pkg.test_file_ids = vec![1];
        let rep_iso = check_program(&same_pkg);
        assert!(!rep_iso.ok);
        assert!(
            rep_iso.diagnostics.iter().any(|d| d.code == "E0107"),
            "expected E0107 for production calling test-only helper, got {:?}",
            rep_iso.diagnostics
        );

        // 3. MVS Send check (E0810): capturing raw `MutPtr` in `thread_spawn` outside `unsafe` MUST fail!
        let bad_send = parse(r#"
pub fn spawn_raw_ptr() Int {
    let p = null_ptr[Int32]()
    let t = thread_spawn(|| {
        if ptr_is_null(p) { 1 } else { 0 }
    })
    thread_join(t)
}
"#)
        .unwrap();
        let rep_send = check_program(&bad_send);
        assert!(!rep_send.ok);
        assert!(
            rep_send.diagnostics.iter().any(|d| d.code == "E0810"),
            "expected E0810 on capturing raw MutPtr across thread_start, got {:?}",
            rep_send.diagnostics
        );
    }


    #[test]
    fn verifies_while_invariants_decreases_and_exit_propagation() {
        // Positive: Base Case + Inductive Step + decreases + exit propagation + list bounds elimination
        let good = parse(r#"
pub fn sum_verified(n Int where self >= 1 && self <= 32) Int {
    var xs List[Int] = list_filled(n, 1)
    var i = 0
    var acc = 0
    while i < n
        invariant 0 <= i && i <= n
        decreases n - i
    {
        xs[i] = i
        acc += xs[i]
        i += 1
    }
    ghost {
        assert i == n
    }
    acc
}
"#)
        .unwrap();
        let rep = check_program(&good);
        assert!(rep.ok, "valid while verification failed: {:?}", rep.diagnostics);
        assert!(
            rep.proved_safe_indices.len() >= 2,
            "expected >= 2 proved safe indices (write + read), got {:?}",
            rep.proved_safe_indices
        );

        // Negative 1: Bad Base Case (`i = -1` violates `0 <= i`) -> E0431
        let bad_base = parse(r#"
pub fn bad_base(n Int where self >= 1) Int {
    var i = -1
    while i < n
        invariant 0 <= i && i <= n
    {
        i += 1
    }
    i
}
"#)
        .unwrap();
        let r_base = check_program(&bad_base);
        assert!(!r_base.ok);
        assert!(
            r_base.diagnostics.iter().any(|d| d.code == "E0431"),
            "expected E0431 for bad while invariant base case, got {:?}",
            r_base.diagnostics
        );

        // Negative 2: Bad Inductive Step (`i += 2` violates `i <= n`) -> E0432
        let bad_step = parse(r#"
pub fn bad_step(n Int where self >= 1) Int {
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
    {
        i += 2
    }
    i
}
"#)
        .unwrap();
        let r_step = check_program(&bad_step);
        assert!(!r_step.ok);
        assert!(
            r_step.diagnostics.iter().any(|d| d.code == "E0432"),
            "expected E0432 for bad while invariant inductive step, got {:?}",
            r_step.diagnostics
        );

        // Negative 3: Non-decreasing `decreases` (`i += 0`) -> E0433
        let bad_dec = parse(r#"
pub fn bad_dec(n Int where self >= 1) Int {
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        decreases n - i
    {
        i += 0
    }
    i
}
"#)
        .unwrap();
        let r_dec = check_program(&bad_dec);
        assert!(!r_dec.ok);
        assert!(
            r_dec.diagnostics.iter().any(|d| d.code == "E0433"),
            "expected E0433 for non-decreasing while decreases clause, got {:?}",
            r_dec.diagnostics
        );
    }


    #[test]
    fn verifies_inout_old_ghost_lemma_float_real_bitvec_and_recursive_fuel() {
        let ws_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("workspace root");
        let adv_path = ws_root.join("examples/refinements/advanced_verification.taut");
        let prog = taut_pkg::load_program_with_imports(&adv_path).unwrap();
        let db = IncrementalDb::new();
        db.set_file("advanced_verification.taut", std::fs::read_to_string(&adv_path).unwrap());
        let rep = db.check_file("advanced_verification.taut").unwrap();
        assert!(rep.ok, "advanced_verification.taut failed: {:?}", rep.diagnostics);
        assert!(rep.proved_safe_indices.len() >= 2);
        assert!(db.vc_cache_entries() > 0, "expected persistent VC cache entries > 0");
        let _ = prog;

        // Negative controls:
        // 1. Wrong `old(x)` postcondition -> V1004
        // 2. Runtime mutation inside `ghost { ... }` -> E0702
        // 3. Unsound `ghost { assert ... }` -> E0434
        // 4. Symbolic Float refinement violation (`a + b` can be 2.0 > 1.0) -> E0410 with Z3 counterexample
        let bad = parse(r#"
pub alias UnitFloat = Float where self >= 0.0 && self <= 1.0

pub fn bad_bump(inout x Int)
    ensures x == old(x) + 2
{
    x += 1
}

pub fn bad_ghost() Int {
    var x = 1
    ghost {
        x += 1
        assert 1 == 2
    }
    x
}

pub pure fn bad_float_sum(a UnitFloat, b UnitFloat) UnitFloat {
    a + b
}
"#)
        .unwrap();
        let r_bad = check_program(&bad);
        assert!(!r_bad.ok);
        let codes: Vec<&str> = r_bad.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"V1004"), "expected V1004 for bad old(x) ensures, got {:?}", codes);
        assert!(codes.contains(&"E0702"), "expected E0702 for ghost runtime mutation, got {:?}", codes);
        assert!(codes.contains(&"E0434"), "expected E0434 for unsound ghost assert, got {:?}", codes);
        assert!(codes.contains(&"E0410"), "expected E0410 for UnitFloat sum > 1.0, got {:?}", codes);
    }


    #[test]
    fn verifies_refinement_casts_as_try_cast_refine_cast_and_is_subtype() {
        let good = parse(r#"
pub alias Range3to5 = Int where self >= 3 && self <= 5
pub alias Range2to6 = Int where self >= 2 && self <= 6
pub alias Range2to4 = Int where self >= 2 && self <= 4

pub pure fn ok_casts(x Range3to5) Int {
    let w1 Range2to6 = x.as(Range2to6)
    let w2 = refine_cast[Range2to6](x)
    let _w Range2to6 = w2
    let n1 Result[Range2to4, Text] = refine_cast[Range2to4](x)
    let n2 Option[Range2to4] = x.as?(Range2to4)
    let sub = comptime if is_subtype[Range3to5, Range2to6]() { 1 } else { 0 }
    let v1 = match n1 { Ok(v) => v  Err(_) => 0 }
    let v2 = match n2 { Some(v) => v  None => 0 }
    w1 + w2 + v1 + v2 + sub
}
"#)
        .unwrap();
        let rep = check_program(&good);
        assert!(rep.ok, "valid refinement casts failed: {:?}", rep.diagnostics);
        let rc_vals: Vec<&str> = rep.refine_cast_types.values().map(|s| s.as_str()).collect();
        assert!(rc_vals.contains(&"Range2to6"), "expected Range2to6 in refine_cast_types: {:?}", rc_vals);
        assert!(
            rc_vals.contains(&"Result[Range2to4, Text]"),
            "expected Result[Range2to4, Text] in refine_cast_types: {:?}",
            rc_vals
        );

        // Negative controls:
        // 1. Narrowing `Range3to5 as Range2to4` without `as?` or `refine_cast` -> E0410
        // 2. Disjoint `Range3to5 -> Range10to20` rejected with E0416 on `as`, `as?`, and `refine_cast`!
        let bad = parse(r#"
pub alias Range3to5   = Int where self >= 3 && self <= 5
pub alias Range2to4   = Int where self >= 2 && self <= 4
pub alias Range10to20 = Int where self >= 10 && self <= 20

pub pure fn bad_casts(x Range3to5) Int {
    let a Range2to4 = x.as(Range2to4)
    let b Range10to20 = x.as(Range10to20)
    let c = x.as?(Range10to20)
    let d = refine_cast[Range10to20](x)
    discard c
    discard d
    a + b
}
"#)
        .unwrap();
        let r_bad = check_program(&bad);
        assert!(!r_bad.ok);
        assert!(
            r_bad.diagnostics.iter().any(|d| d.code == "E0410"),
            "expected E0410 for narrowing Range3to5 as Range2to4, got {:?}",
            r_bad.diagnostics
        );
        let e0416_count = r_bad.diagnostics.iter().filter(|d| d.code == "E0416").count();
        assert!(
            e0416_count >= 3,
            "expected >= 3 E0416 diagnostics for disjoint Range3to5 -> Range10to20 casts, got {:?}",
            r_bad.diagnostics
        );
    }


    #[test]
    fn verifies_mir_overflow_proofs_escape_analysis_and_fip_contract() {
        let good = parse(r#"
import std.mem
pub alias Small = Int where self >= 0 && self <= 1000
pub record Pair { a Int  b Int }

@mem.fip
pub pure fn swap_pair_in_place(p Pair) Pair {
    Pair { a = p.b, b = p.a }
}

pub pure fn bounded_sum(a Small, b Small) Int {
    let local = Pair { a = a + b, b = a * b }
    local.a + local.b
}
"#)
        .unwrap();
        let rep = check_program(&good);
        assert!(rep.ok, "valid MIR/@mem.fip program failed: {:?}", rep.diagnostics);
        assert!(
            rep.mir.fip_verified_fns.contains("swap_pair_in_place"),
            "expected swap_pair_in_place to be @mem.fip verified"
        );
        assert!(
            rep.mir.proved_no_overflow.len() >= 2,
            "expected bounded `a + b` and `a * b` to be proved overflow-free, got {:?}",
            rep.mir.proved_no_overflow
        );
        assert!(
            rep.mir
                .non_escaping_vars
                .get("bounded_sum")
                .is_some_and(|s| s.contains("local")),
            "expected `local` to be proved non-escaping in bounded_sum, got {:?}",
            rep.mir.non_escaping_vars
        );

        // Negative `@mem.fip` violations -> E0620
        let bad = parse(r#"
import std.mem
pub record Pair { a Int  b Int }

@mem.fip
pub pure fn bad_fip_alloc(x Int) Pair {
    let xs = [x, x]
    discard xs
    Pair { a = x, b = x }
}
"#)
        .unwrap();
        let r_bad = check_program(&bad);
        assert!(!r_bad.ok);
        let e0620_count = r_bad.diagnostics.iter().filter(|d| d.code == "E0620").count();
        assert!(
            e0620_count >= 2,
            "expected >= 2 E0620 diagnostics for bad @mem.fip (List + uncredited Record), got {:?}",
            r_bad.diagnostics
        );
    }


    #[test]
    fn verifies_const_param_refinements_quantifiers_arrays_and_higher_order_contracts() {
        // 1. Const-parameterized `Range[LO, HI]` + `refine_cast` + `is_subtype` + Z3 `forall`/`exists` Array invariants + HOF contracts
        let good = parse(r#"
pub alias Range[LO Int, HI Int] = Int where self >= LO && self <= HI

pub pure fn widen_range(x Range[3, 5]) Range[2, 6] {
    let w = refine_cast[Range[2, 6]](x)
    let _w Range[2, 6] = w
    w
}

pub pure fn narrow_range(x Range[3, 5]) Result[Range[2, 4], Text] {
    refine_cast[Range[2, 4]](x)
}

pub pure fn neg_range(x Range[-5, -1]) Range[-10, 0] {
    x.as!(Range[-10, 0])
}

pub pure fn comptime_param_sub() Int {
    let a = comptime if is_subtype[Range[3, 5], Range[2, 6]]() { 1 } else { 0 }
    let b = comptime if is_subtype[Range[3, 5], Range[2, 4]]() { 10 } else { 0 }
    a + b
}

pub fn fill_positive(n Int where self >= 1 && self <= 64) Int {
    var xs List[Int] = list_filled(n, 0)
    ghost {
        assert forall k in 0..n: xs[k] == 0
    }
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i: xs[k] >= 1
        decreases n - i
    {
        xs[i] = i + 1
        i += 1
    }
    ghost {
        assert forall k in 0..n: xs[k] >= 1
        assert exists k in 0..n: xs[k] >= 1
    }
    xs[0]
}

pub pure fn apply_refined(x Range[1, 10], f fn(Range[1, 10]) Range[2, 20]) Range[2, 20] {
    f(x)
}

pub pure fn use_hof(x Range[1, 10]) Range[2, 20] {
    apply_refined(x, |v| v + 1)
}
"#)
        .unwrap();
        let rep = check_program(&good);
        assert!(
            rep.ok,
            "const refinements / quantifiers / HOF program failed: {:?}",
            rep.diagnostics
        );
        let rc_vals: Vec<&str> = rep.refine_cast_types.values().map(|s| s.as_str()).collect();
        assert!(rc_vals.contains(&"Range[2, 6]"), "got {:?}", rc_vals);
        assert!(rc_vals.contains(&"Result[Range[2, 4], Text]"), "got {:?}", rc_vals);

        // 2. Negative controls:
        //    - Disjoint `Range[3, 5]` -> `Range[10, 20]` -> E0416
        //    - Bad `forall` inductive invariant -> E0432
        //    - Bad HOF lambda return (`|v| v - 5` violates `Range[2, 20]`) -> E0410
        //    - Bad indirect HOF call (`f(0)` violates `Range[1, 10]`) -> E0410
        let bad = parse(r#"
pub alias Range[LO Int, HI Int] = Int where self >= LO && self <= HI

pub pure fn bad_disjoint(x Range[3, 5]) Int {
    discard refine_cast[Range[10, 20]](x)
    0
}

pub fn bad_quant_loop(n Int where self >= 1) Int {
    var xs List[Int] = list_filled(n, 0)
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i: xs[k] >= 5
    {
        xs[i] = 1
        i += 1
    }
    0
}

pub pure fn apply_refined(x Range[1, 10], f fn(Range[1, 10]) Range[2, 20]) Range[2, 20] {
    discard f(0)
    f(x)
}

pub pure fn bad_hof(x Range[1, 10]) Range[2, 20] {
    apply_refined(x, |v| v - 5)
}
"#)
        .unwrap();
        let r_bad = check_program(&bad);
        assert!(!r_bad.ok);
        let codes: Vec<&str> = r_bad.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"E0416"), "expected E0416 for disjoint Range[3,5]->Range[10,20], got {:?}", codes);
        assert!(codes.contains(&"E0432"), "expected E0432 for bad forall loop invariant, got {:?}", codes);
        assert!(
            codes.iter().filter(|c| **c == "E0410").count() >= 2,
            "expected >= 2 E0410 for HOF lambda return and HOF call arg violations, got {:?}",
            r_bad.diagnostics
        );
    }


    #[test]
    fn exports_independent_smtlib2_proof_certificates_verified_offline_by_z3_and_evolve_migration() {
        let ws_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("workspace root");
        let adv_path = ws_root.join("examples/refinements/advanced_verification.taut");
        let prog = taut_pkg::load_program_with_imports(&adv_path).unwrap();

        begin_proof_recording();
        let rep = check_program(&prog);
        let certs = end_proof_recording();
        assert!(rep.ok);
        assert!(
            certs.len() >= 3,
            "expected >= 3 exported L1 SMT-LIB2 proof certificates, got {}",
            certs.len()
        );

        let cert_dir = std::env::temp_dir().join(format!("taut_proof_certs_{}", std::process::id()));
        let count = export_proof_certificates(&cert_dir, &certs).unwrap();
        assert_eq!(count, certs.len());
        assert!(cert_dir.join("proof_manifest.json").is_file());

        // Independently re-verify exported `.smt2` certificates directly with `z3` (TCB minimization)!
        for c in certs.iter().take(4) {
            let f = cert_dir.join(format!("vc_{:04}_{}.smt2", c.index, &c.sha256[..12]));
            let out = std::process::Command::new("z3").arg(&f).output().unwrap();
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success() && stdout.trim() == "unsat",
                "independent Z3 re-check of {} failed: stdout={} stderr={}",
                f.display(),
                stdout,
                String::from_utf8_lossy(&out.stderr)
            );
        }
        let _ = std::fs::remove_dir_all(&cert_dir);
    }


    #[test]
    fn verifies_tier2_stack_promotion_arena_safety_incremental_early_cutoff_and_parallel_smt() {
        let src_ok = r#"
import std.mem
pub record Pair {
    x Int
    y Int
}

@mem.arena
pub fn arena_sum(n Int where self >= 0 && self <= 100) Int {
    var xs = list_filled(n, 3)
    var i = 0
    var acc = 0
    while i < n invariant i >= 0 && i <= n {
        let p = Pair { x = xs[i], y = i }
        acc = acc + p.x + p.y
        i += 1
    }
    acc
}
"#;
        let prog = parse(src_ok).unwrap();
        let rep = check_program(&prog);
        assert!(rep.ok, "unexpected diags: {:?}", rep.diagnostics);
        assert!(rep.mir.arena_verified_fns.contains("arena_sum"));
        assert!(
            rep.mir
                .stack_promotable_vars
                .get("arena_sum")
                .is_some_and(|s| s.contains("p")),
            "expected local immutable scalar record `p` to be stack-promotable, got {:?}",
            rep.mir.stack_promotable_vars
        );

        // Negative test: `@mem.arena` function returning heap type `Pair` must fail with E0621
        let src_bad = r#"
import std.mem
pub record Pair {
    x Int
    y Int
}

@mem.arena
pub fn bad_arena_escape() Pair {
    Pair { x = 1, y = 2 }
}
"#;
        let rep_bad = check_program(&parse(src_bad).unwrap());
        assert!(!rep_bad.ok);
        assert!(
            rep_bad.diagnostics.iter().any(|d| d.code == "E0621"),
            "expected E0621 for @mem.arena returning heap type, got {:?}",
            rep_bad.diagnostics
        );

        // Signature-level Early Cutoff in IncrementalDb: edit function body only, keep signature identical!
        let db = IncrementalDb::new();
        let v1 = "pub pure fn add1(x Int) Int { x + 1 }\npub pure fn add2(x Int) Int { x + 2 }\n";
        let v2 = "pub pure fn add1(x Int) Int { x + 1 }\npub pure fn add2(x Int) Int { x + 1 + 1 }\n";
        db.set_file("inc.taut", v1);
        let r1 = db.check_file("inc.taut").unwrap();
        assert!(r1.ok);
        assert_eq!(program_signature_hash(&parse(v1).unwrap()), program_signature_hash(&parse(v2).unwrap()));
        db.set_file("inc.taut", v2);
        let r2 = db.check_file("inc.taut").unwrap();
        assert!(r2.ok);
        let st = db.stats();
        assert!(
            st.early_cutoffs >= 1 && st.fn_cache_hits >= 1,
            "expected early cutoff and unchanged fn cache hit, got {:?}",
            st
        );

        // Parallel Z3 VC batch solver
        let mut qs = Vec::new();
        for k in 1..=4 {
            let mut q = smt::SmtQuery::new(std::collections::BTreeMap::new());
            q.vars.insert("x".into(), smt::SmtSort::Int);
            q.premises.push(format!("(> x {})", k));
            q.goal = format!("(>= x {})", k + 1);
            qs.push(q);
        }
        let outcomes = solve_batch_parallel(&qs);
        assert_eq!(outcomes.len(), 4);
        assert!(outcomes.iter().all(|o| *o == smt::SmtOutcome::Proved));
    }


    #[test]
    fn verifies_effect_polymorphism_z3_adt_sets_proof_audit_repro_test_and_l2_liveness() {
        // 1. Effect Polymorphism (ADR-0001 D04): `[T, U, effect E] / E` works in both pure & impure callers!
        let eff_ok = r#"
pub fn apply_eff[T, U, effect E](x T, f fn(T) U / E) U / E {
    f(x)
}

pub fn log_val(x Int) Int / io {
    discard print(x)
    x
}

pub pure fn pure_caller(v Int) Int {
    apply_eff(v, |n| n + 1)
}

pub fn impure_caller(v Int) Int / io {
    apply_eff(v, |n| log_val(n))
}
"#;
        let rep_eff = check_program(&parse(eff_ok).unwrap());
        assert!(rep_eff.ok, "effect polymorphism failed: {:?}", rep_eff.diagnostics);

        // Negative control: calling `/ io` inside `pure fn` MUST fail with E0610
        let eff_bad = r#"
pub fn log_val(x Int) Int / io {
    discard print(x)
    x
}

pub pure fn illegal_pure(v Int) Int {
    log_val(v)
}
"#;
        let rep_bad = check_program(&parse(eff_bad).unwrap());
        assert!(!rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0610"));

        // 2. Z3 Algebraic Datatype (`Option[Int]`) & Set (`(Array Int Bool)`) SMT Theories!
        let mut q_adt = smt::SmtQuery::new(std::collections::BTreeMap::new());
        q_adt.vars.insert("x".into(), smt::SmtSort::Int);
        q_adt.vars.insert("opt".into(), smt::SmtSort::OptionInt);
        q_adt.premises.push("(> x 5)".into());
        q_adt.premises.push("(= opt (TN_Some x))".into());
        q_adt.goal = "(and ((_ is TN_Some) opt) (> (tn_some_val opt) 5))".into();
        assert_eq!(q_adt.solve(), smt::SmtOutcome::Proved);

        let mut q_set = smt::SmtQuery::new(std::collections::BTreeMap::new());
        q_set.vars.insert("k".into(), smt::SmtSort::Int);
        q_set.vars.insert("__set__s".into(), smt::SmtSort::IntSet);
        q_set.vars.insert("__set__s2".into(), smt::SmtSort::IntSet);
        q_set.premises.push("(= __set__s2 (store __set__s k true))".into());
        q_set.goal = "(select __set__s2 k)".into();
        assert_eq!(q_set.solve(), smt::SmtOutcome::Proved);

        // 3. Independent Multi-Solver Proof Certificate Auditor (`verify_proof_certificates_dir`)
        let cert_dir = std::env::temp_dir().join(format!("taut_audit_p2_{}", std::process::id()));
        begin_proof_recording();
        let _ = q_adt.solve();
        let _ = q_set.solve();
        let certs = end_proof_recording();
        assert!(!certs.is_empty());
        let _ = export_proof_certificates(&cert_dir, &certs).unwrap();
        let audit = verify_proof_certificates_dir(&cert_dir, "auto").unwrap();
        let first = &certs[0];
        let path = cert_dir.join(format!("vc_{:04}_{}.smt2", first.index, &first.sha256[..12]));
        std::fs::write(&path, format!("{}\n; replay annotation\n", first.smtlib2)).unwrap();
        let changed = verify_proof_certificates_dir(&cert_dir, "auto").unwrap();
        assert!(!changed.ok && changed.failed.iter().any(|s| s.contains("SHA-256 mismatch")));
        let _ = std::fs::remove_dir_all(&cert_dir);
        assert!(audit.ok && audit.verified == audit.total && audit.total >= 2, "audit failed: {:?}", audit);

        // 4. Counterexample-to-Test synthesis
        let bad_prog = parse("pub pure fn bad_inc(x Int) Int ensures result > 10 { x + 1 }").unwrap();
        let bad_rep = check_program(&bad_prog);
        assert!(!bad_rep.ok);
        let repro_src = emit_repro_test_from_diagnostics("bad.taut", Some(&bad_prog), &bad_rep.diagnostics);
        assert!(
            repro_src.contains("@test fn repro_bad_inc_1()")
                && repro_src.contains("bad_inc(ce_x)")
                && !repro_src.contains("TODO"),
            "expected concrete runnable repro test without TODO, got:\n{}",
            repro_src
        );

        // 5. L2 Temporal Liveness (`eventually` / `leads_to`) & JSONL Trace Replay
        let live_results = check_builtin_liveness();
        assert!(!live_results.is_empty() && live_results.iter().all(|r| r.passed));
        let trace_path = std::env::temp_dir().join(format!("taut_trace_p2_{}.jsonl", std::process::id()));
        let trace_lines = [
            serde_json::to_string(&TraceEvent::ClaimSlice {
                session_id: "s1".into(),
                worker_id: "w1".into(),
                branch_id: 1,
                exec_epoch: 1,
            }).unwrap(),
            serde_json::to_string(&TraceEvent::ProxyEmit {
                session_id: "s1".into(),
                branch_id: 1,
                exec_epoch: 1,
                run_id: "r1".into(),
                seq: 1,
            }).unwrap(),
        ];
        std::fs::write(&trace_path, trace_lines.join("\n")).unwrap();
        let tr = replay_trace_jsonl_file(&trace_path).unwrap();
        let _ = std::fs::remove_file(&trace_path);
        assert!(tr.ok && tr.events_checked == 2);
    }


    #[test]
    fn verifies_r2_checkfree_linear_tokens_exclusivity_no_await_in_locks_and_repro() {
        // 1. `@verify.checkfree` positive control: all indices proved safe & all ops proved overflow-free + nonzero div
        let cf_ok = parse(
            r#"
import std.verify
@verify.checkfree
pub pure fn safe_kernel(a Int where 0 <= self && self <= 100, b Int where 1 <= self && self <= 100) Int {
    let xs = list_filled(4, 1)
    var s = a + b
    var i = 0
    while i < 4 invariant 0 <= i && i <= 4 && 0 <= s && s <= 200 + 10 * i {
        let v = xs[i]
        if 0 <= v && v <= 10 {
            s = s + v
        }
        i = i + 1
    }
    s / b
}
"#,
        )
        .unwrap();
        let cf_ok_rep = check_program(&cf_ok);
        assert!(cf_ok_rep.ok, "@verify.checkfree positive failed: {:?}", cf_ok_rep.diagnostics);
        assert!(cf_ok_rep.mir.checkfree_verified_fns.contains("safe_kernel"));

        // 2. `@verify.checkfree` negative control: unproved bounds & unproved overflow -> E0622
        let cf_bad = parse(
            r#"
import std.verify
@verify.checkfree
pub pure fn unsafe_kernel(xs List[Int], i Int, x Int, y Int) Int {
    let v = xs[i]
    v + x + y
}
"#,
        )
        .unwrap();
        let cf_bad_rep = check_program(&cf_bad);
        assert!(!cf_bad_rep.ok);
        assert!(
            cf_bad_rep.diagnostics.iter().any(|d| d.code == "E0622"),
            "expected E0622 for unproved @verify.checkfree ops, got {:?}",
            cf_bad_rep.diagnostics
        );

        // 3. `@linear` / `@must_use` resource tokens: positive (consumed) vs negative (dropped / double-consumed -> E0821)
        let lin_ok = parse(
            r#"
import std.mem

@linear
pub record TxToken {
    id Int
}

impl TxToken {
    pub fn open(id Int) TxToken {
        TxToken { id }
    }
}

@mem.consume
pub fn commit(t TxToken) Int {
    t.id
}

pub fn good_tx() Int {
    let tx = TxToken.open(7)
    let id_peek = tx.id
    commit(tx) + id_peek
}
"#,
        )
        .unwrap();
        let lin_ok_rep = check_program(&lin_ok);
        assert!(lin_ok_rep.ok, "linear positive failed: {:?}", lin_ok_rep.diagnostics);

        let lin_drop = parse(
            r#"
@linear
pub record TxToken {
    id Int
}

pub fn leak_tx() Int {
    let tx = TxToken { id = 7 }
    tx.id
}
"#,
        )
        .unwrap();
        let lin_drop_rep = check_program(&lin_drop);
        assert!(
            lin_drop_rep.diagnostics.iter().any(|d| d.code == "E0821" && d.message.contains("dropped without being consumed")),
            "expected E0821 dropped linear token, got {:?}",
            lin_drop_rep.diagnostics
        );

        let lin_double = parse(
            r#"
import std.mem

@linear
pub record TxToken {
    id Int
}

@mem.consume
pub fn commit(t TxToken) Int { t.id }

pub fn double_tx() Int {
    let tx = TxToken { id = 7 }
    let a = commit(tx)
    let b = commit(tx)
    a + b
}
"#,
        )
        .unwrap();
        let lin_double_rep = check_program(&lin_double);
        assert!(
            lin_double_rep.diagnostics.iter().any(|d| d.code == "E0821" && d.message.contains("use-after-consume")),
            "expected E0821 double-consume, got {:?}",
            lin_double_rep.diagnostics
        );

        // 4. Law of Exclusivity (`E0820`): disjoint fields ok, overlapping `inout` projections & `inout`+read rejected
        let excl_prog = parse(
            r#"
pub record Pair {
    a Int
    b Int
}

pub fn bump_both(inout x Int, inout y Int) {
    x += 1
    y += 1
}

pub fn bump_pair_and_field(inout p Pair, inout x Int) {
    p.a += 1
    x += 1
}

pub fn bump_pair_and_read(inout p Pair, q Pair) Int {
    p.a += 1
    q.a
}

pub fn ok_disjoint() {
    var p = Pair { a = 1, b = 2 }
    bump_both(p.a, p.b)
}

pub fn bad_overlap() Int {
    var p = Pair { a = 1, b = 2 }
    bump_pair_and_field(p, p.a)
    bump_pair_and_read(p, p)
}
"#,
        )
        .unwrap();
        let excl_rep = check_program(&excl_prog);
        let e0820_count = excl_rep.diagnostics.iter().filter(|d| d.code == "E0820").count();
        assert!(
            e0820_count >= 2,
            "expected >=2 E0820 exclusivity errors (projection overlap + read alias), got {:?}",
            excl_rep.diagnostics
        );

        // 5. No-`await` while invariant record is unsealed (`D-65`) or inside `mutex_lock` critical section (`E0603`)
        let crit_prog = parse(
            r#"
pub record Counter {
    n Int where self >= 0
}

pub async fn bad_await_in_mutate_and_lock() Int {
    var c = Counter { n = 1 }
    c.n = -1
    let v = yield_val(1).await
    c.n = 1
    let m = mutex_new(10)
    mutex_lock(m)
    let w = yield_val(2).await
    mutex_unlock(m)
    c.n + v + w
}
"#,
        )
        .unwrap();
        let crit_rep = check_program(&crit_prog);
        let e0603_count = crit_rep.diagnostics.iter().filter(|d| d.code == "E0603").count();
        assert!(
            e0603_count >= 2,
            "expected >=2 E0603 errors (mutate + mutex_lock), got {:?}",
            crit_rep.diagnostics
        );
    }


    #[test]
    fn verifies_g0_contextual_keywords_linear_borrow_match_2d_bounds_and_auto_invariants() {
        // 1. De-reserved domain keywords work cleanly as ordinary variable/field/param/pattern names
        let kw_prog = parse(
            r#"
pub record LayoutBox {
    bounds Int
    output Int
    view Int
    stream Int
    protocol Int
    reactive Int
    subscriber Int
    policy Int
    from Int
    bind Int
}

pub pure fn use_domain_names(protocol Int, view Int, bounds Int, output Int, stream Int) Int {
    let reactive = protocol + view
    let subscriber = bounds + output
    let policy = stream + reactive
    let box = LayoutBox {
        bounds = bounds,
        output = output,
        view = view,
        stream = stream,
        protocol = protocol,
        reactive = reactive,
        subscriber = subscriber,
        policy = policy,
        from = 1,
        bind = 2,
    }
    match Some(box.view) {
        Some(from) => from + box.protocol + box.bounds + box.output + box.stream + box.bind,
        None => 0,
    }
}
"#,
        )
        .unwrap();
        let kw_rep = check_program(&kw_prog);
        assert!(kw_rep.ok, "contextual keywords failed: {:?}", kw_rep.diagnostics);

        // 2. `@linear` borrow (`inout self` / `@mem.borrow`) vs consume (by-value) + `Result[LinearT, E]` in `match`
        let lin_borrow_ok = parse(
            r#"
import std.mem
import std.verify

@linear
pub record RenderPass {
    draws Int
}

impl RenderPass {
    pub fn draw(inout self, count Int) {
        self.draws = self.draws + count
    }

    pub fn end_pass(self) Int {
        self.draws
    }
}

@mem.borrow
pub fn inspect_pass(p RenderPass) Int {
    p.draws
}

@verify.gate
pub fn open_pass(ok Bool) Result[RenderPass, Int] {
    if ok {
        Ok(RenderPass { draws = 0 })
    } else {
        Err(1)
    }
}

pub fn good_render(ok Bool) Int {
    let res = open_pass(ok)
    match res {
        Ok(p) => {
            var pass = p
            pass.draw(3)
            let d = inspect_pass(pass)
            pass.draw(2)
            pass.end_pass() + d
        },
        Err(e) => e,
    }
}
"#,
        )
        .unwrap();
        let lin_borrow_rep = check_program(&lin_borrow_ok);
        assert!(
            lin_borrow_rep.ok,
            "linear borrow + match Result[LinearT, E] positive failed: {:?}",
            lin_borrow_rep.diagnostics
        );

        // Negative control: dropping linear payload inside `match Result.Ok(p)` OR using after `end_pass()` -> E0821
        let lin_borrow_bad = parse(
            r#"
@linear
pub record RenderPass {
    draws Int
}

impl RenderPass {
    pub fn draw(inout self, count Int) {
        self.draws = self.draws + count
    }

    pub fn end_pass(self) Int {
        self.draws
    }
}

pub fn open_pass() Result[RenderPass, Int] {
    Ok(RenderPass { draws = 0 })
}

pub fn bad_drop_in_match() Int {
    match open_pass() {
        Ok(p) => {
            var pass = p
            pass.draw(1)
            42
        },
        Err(e) => e,
    }
}

pub fn bad_use_after_end() Int {
    var pass = RenderPass { draws = 0 }
    let n = pass.end_pass()
    pass.draw(1)
    n
}
"#,
        )
        .unwrap();
        let lin_bad_rep = check_program(&lin_borrow_bad);
        let e0821_count = lin_bad_rep.diagnostics.iter().filter(|d| d.code == "E0821").count();
        assert!(
            e0821_count >= 2,
            "expected >=2 E0821 errors (dropped in match + use after consume), got {:?}",
            lin_bad_rep.diagnostics
        );

        // 3. 2D grid bounds (`0 <= y < h && 0 <= x < w => 0 <= y * w + x < len(grid)`) + canonical loop auto-invariants + `List[RefinedT]`
        let grid_prog = parse(
            r#"
pub alias PosInt = Int where self > 0

pub record Grid2D {
    width Int where self > 0
    height Int where self > 0
    cells List[PosInt]
}

pub pure fn grid_read_and_div(
    grid List[PosInt],
    w Int where 1 <= self && self <= 1024,
    h Int where 1 <= self && self <= 1024,
) Int
    requires len(grid) == w * h
{
    var acc = 0
    var y = 0
    while y < h {
        var x = 0
        while x < w {
            let cell = grid[y * w + x]
            acc = acc + 1000 / cell
            x += 1
        }
        y += 1
    }
    acc
}

pub pure fn sum_auto_inv(xs List[Int]) Int {
    var total = 0
    var i = 0
    while i < len(xs) {
        total = total + xs[i]
        i += 1
    }
    total
}
"#,
        )
        .unwrap();
        let grid_rep = check_program(&grid_prog);
        assert!(
            grid_rep.ok,
            "2D grid + List[PosInt] + auto-invariants failed: {:?}",
            grid_rep.diagnostics
        );
        // Both `grid[y * w + x]` AND `xs[i]` must be proved safe without manual `invariant` annotations!
        assert!(
            grid_rep.mir.proved_safe_indices.len() >= 2,
            "expected >=2 proved safe indices (2D grid + auto-inv loop), got {:?}",
            grid_rep.mir.proved_safe_indices
        );
        // `1000 / cell` must also be proved nonzero from `List[PosInt]` (no E0401)!
        assert!(
            grid_rep.proofs.iter().any(|p| p.obligation.contains("!= 0") || p.obligation.contains("div")),
            "expected `1000 / cell` nonzero divisor proof via List[PosInt], proofs={:?}",
            grid_rep.proofs
        );
    }
