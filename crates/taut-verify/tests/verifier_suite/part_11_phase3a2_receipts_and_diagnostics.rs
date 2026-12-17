use super::*;
use std::collections::BTreeSet;
use taut_prove::{
    CounterexampleKind, LeanReceiptState, ObligationCategory, ObligationKind,
};

#[test]
fn phase3a2_structured_obligation_kind_and_canonical_identity_ignore_string_heuristics() {
    let src = r#"
record Counter {
    val Int
    where self.val >= 0
}

// Misleading function name containing "old", "bounds", "overflow", and "ensures" —
// structured `ObligationKind` / `ObligationCategory` MUST ignore name substrings!
pub pure fn old_bounds_overflow_ensures(xs List[Int], i Int, d Int) Int
    requires i >= 0 && i < len(xs) && d > 0
    ensures result >= 0
{
    let _elem = xs[i]
    let q = 100 / d
    assert { q >= 0 }
    q
}

pub fn bump(inout c Counter)
    ensures c.val == old(c.val) + 1
{
    c.val = c.val + 1
}
"#;
    let prog = parse(src).expect("parse");
    let rep = check_program(&prog);
    assert!(rep.ok, "expected verification pass, got: {:?}", rep.diagnostics);

    // 1. Bounds proof inside `old_bounds_overflow_ensures` is strictly `(Safety, Bounds)`.
    let bounds_p = rep
        .proofs
        .iter()
        .find(|p| {
            p.id.fn_name == "old_bounds_overflow_ensures"
                && p.category == ObligationCategory::Bounds
        })
        .expect("expected structured Bounds proof record");
    assert_eq!(bounds_p.kind, ObligationKind::Safety);
    assert!(bounds_p.id.span_line > 0);

    // 2. DivZero proof is strictly `(Safety, DivZero)`.
    let div_p = rep
        .proofs
        .iter()
        .find(|p| {
            p.id.fn_name == "old_bounds_overflow_ensures"
                && p.category == ObligationCategory::DivZero
        })
        .expect("expected structured DivZero proof record");
    assert_eq!(div_p.kind, ObligationKind::Safety);

    // 3. `assert q >= 0` is strictly `(Safety, Assert)`.
    let assert_p = rep
        .proofs
        .iter()
        .find(|p| {
            p.id.fn_name == "old_bounds_overflow_ensures"
                && p.category == ObligationCategory::Assert
        })
        .expect("expected structured Assert proof record");
    assert_eq!(assert_p.kind, ObligationKind::Safety);

    // 4. `ensures result >= 0` on pure fn is strictly `(FunctionalContract, Postcondition)`
    //    (NOT misclassified as StateTransition despite "old" in the function name!).
    let ens_p = rep
        .proofs
        .iter()
        .find(|p| {
            p.id.fn_name == "old_bounds_overflow_ensures"
                && p.category == ObligationCategory::Postcondition
        })
        .expect("expected structured Postcondition proof record");
    assert_eq!(ens_p.kind, ObligationKind::FunctionalContract);

    // 5. `ensures c.val == old(c.val) + 1` on `inout` fn is strictly `(StateTransition, Postcondition)`.
    let st_p = rep
        .proofs
        .iter()
        .find(|p| p.id.fn_name == "bump" && p.category == ObligationCategory::Postcondition)
        .expect("expected StateTransition Postcondition proof record for bump");
    assert_eq!(st_p.kind, ObligationKind::StateTransition);

    // 6. Canonical keys `(fn_name, kind, ordinal, span_line)` are strictly unique.
    let mut keys = BTreeSet::new();
    for p in &rep.proofs {
        let key = p.id.canonical_key();
        assert!(
            keys.insert(key.clone()),
            "duplicate canonical ObligationId key `{}` in {:?}",
            key,
            rep.proofs
        );
    }

    // 7. `extract_trust_cone_raw` and `build_verification_receipt` agree 100% on 5-class counts.
    let raw = extract_trust_cone_raw(
        &prog,
        &rep,
        &TrustReportOptions {
            target: "structured.taut".into(),
            include_std: false,
            include_tests: false,
            translation_validation_count: 1,
        },
    );
    let receipt = build_verification_receipt(
        &prog,
        &rep,
        &ReceiptBuildOptions {
            target: "structured.taut".into(),
            compiler_version: "0.6.1".into(),
            translation_validation_count: 1,
            ..Default::default()
        },
    );
    assert_eq!(raw.obligation_classes, receipt.obligation_classes);
    assert!(raw.obligation_classes.safety >= 3);
    assert!(raw.obligation_classes.functional_contract >= 1);
    assert!(raw.obligation_classes.state_transition >= 1);
    assert_eq!(raw.obligation_classes.domain_theorem, 0);
    assert_eq!(raw.obligation_classes.translation_validation, 1);
}

#[test]
fn phase3a2_honest_lean4_receipt_states_sorry_zero_obl_pin_separation_and_external_axioms() {
    let tmp = std::env::temp_dir().join(format!(
        "taut_p3a2_honest_states_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    let proofs_dir = tmp.join("proofs");
    std::fs::create_dir_all(&proofs_dir).unwrap();
    std::fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"honest_lean_test\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    // Proof files on disk covering sorry, custom axiom, clean domain pin, and receipted good proof.
    std::fs::write(
        proofs_dir.join("SorryProof.lean"),
        "theorem s_thm : True := by\n  sorry\n",
    )
    .unwrap();
    std::fs::write(
        proofs_dir.join("CustomAx.lean"),
        "axiom cheat : True\ntheorem ax_thm : True := cheat\n",
    )
    .unwrap();
    std::fs::write(
        proofs_dir.join("Domain.lean"),
        "theorem dom_thm : True := trivial\n",
    )
    .unwrap();
    let good_lean_src = "theorem good_thm : True := trivial\n";
    std::fs::write(proofs_dir.join("Good.lean"), good_lean_src).unwrap();

    let src = r#"
pub pure fn plain_fn(x Int) Int {
    x + 1
}

@verify.lean("proofs/Missing.lean#m_thm")
pub pure fn not_gen_fn(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    x + 1
}

@verify.lean(proof = "proofs/Good.lean", theorem = "good_thm")
pub pure fn zero_obl_fn(x Int) Int {
    x + 1
}

@verify.lean("proofs/Good.lean#good_thm")
pub unsafe fn unsafe_lean_fn(x Int) Int
    ensures result >= 0
{
    if x >= 0 { x } else { 0 }
}

@verify.lean("proofs/SorryProof.lean#s_thm")
pub pure fn sorry_fn(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    x + 1
}

@verify.lean("proofs/CustomAx.lean#ax_thm")
pub pure fn custom_ax_fn(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    x + 1
}

@verify.lean("proofs/Domain.lean#dom_thm")
pub pure fn domain_pin_fn(x Int) Int {
    x + 1
}

@verify.lean("proofs/Good.lean#good_thm")
pub pure fn certified_fn(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    x + 1
}
"#;
    let src_path = tmp.join("main.taut");
    std::fs::write(&src_path, src).unwrap();
    let mut prog = taut_syntax::parser::parse_with_file_id(src, 0).expect("parse");
    prog.source_files = vec![src_path.to_string_lossy().to_string()];

    // Seal a real cryptographic `.taut/lean4_receipt.json` ONLY for `certified_fn`!
    let cert_fn = prog
        .items
        .iter()
        .find_map(|it| match it {
            taut_syntax::Item::Fn(f) if f.name == "certified_fn" => Some(f.clone()),
            _ => None,
        })
        .expect("find certified_fn");
    let mod_name = module_ident_for_program_file(&prog, 0);
    let mut only = BTreeSet::new();
    only.insert(cert_fn.name.clone());
    let spec_out = export_verify_lean_bridge_spec(&prog, &mod_name, Some(&only));
    let info = spec_out.fn_obligations.get(&cert_fn.name).unwrap();
    let mut receipt_file = Lean4Receipt {
        format: LEAN4_RECEIPT_FORMAT.into(),
        lean_version: "4.36.0".into(),
        spec_defs_path: String::new(),
        spec_defs_sha256: String::new(),
        entries: vec![Lean4ReceiptEntry {
            fn_name: cert_fn.name.clone(),
            source_file: "main.taut".into(),
            taut_fn_sha256: compute_canonical_fn_contract_sha256(&cert_fn),
            obligation_prop: format!("TautObligation.{}", info.combined_prop_name),
            obligation_spec_sha256: lean4::sha256_hex(&spec_out.spec_lean),
            lean_file: "proofs/Good.lean".into(),
            lean_file_sha256: lean4::sha256_hex(good_lean_src),
            imported_lean_files: vec![],
            theorem: "good_thm".into(),
            axioms_used: vec!["propext".into(), "Quot.sound".into()],
            extra_axioms: vec![],
            axioms_clean: true,
            kernel_type_checked: true,
            state: LeanReceiptState::Verified,
            entry_sha256: String::new(),
        }],
        theorem_axioms: BTreeMap::new(),
        receipt_sha256: String::new(),
    };
    seal_lean4_receipt(&mut receipt_file);
    write_lean4_receipt_atomic(&tmp.join(".taut").join("lean4_receipt.json"), &receipt_file)
        .unwrap();

    let (counts, statuses) = collect_program_lean_receipt_statuses(&prog, None, false, false);
    let by_name: BTreeMap<String, _> = statuses
        .into_iter()
        .map(|s| (s.fn_name.clone(), s))
        .collect();

    // 1. Missing Lean file & 0-obligation `@verify.lean` -> `NotGenerated` (NEVER `Verified`!)
    assert_eq!(by_name["not_gen_fn"].state, LeanReceiptState::NotGenerated);
    assert_eq!(by_name["zero_obl_fn"].state, LeanReceiptState::NotGenerated);
    // 2. `unsafe` `@verify.lean` -> `Unsupported`
    assert_eq!(by_name["unsafe_lean_fn"].state, LeanReceiptState::Unsupported);
    // 3. Lean file with `sorry` -> `Pending` (NEVER `Verified`!)
    assert_eq!(by_name["sorry_fn"].state, LeanReceiptState::Pending);
    // 4. Lean file with custom `axiom` -> `ExternalAssumptions` (NEVER `Verified`!)
    assert_eq!(
        by_name["custom_ax_fn"].state,
        LeanReceiptState::ExternalAssumptions
    );
    // 5. Positional 0-`ensures` `@verify.lean("...#thm")` domain theorem cleanly separated as `"domain_theorem_pin"` & `Pending`
    assert_eq!(by_name["domain_pin_fn"].binding_kind, "domain_theorem_pin");
    assert_eq!(by_name["domain_pin_fn"].state, LeanReceiptState::Pending);
    // 6. Cryptographically receipted `certified_fn` -> `Verified` with standard axioms!
    assert_eq!(by_name["certified_fn"].binding_kind, "local_contract");
    assert_eq!(by_name["certified_fn"].state, LeanReceiptState::Verified);
    assert_eq!(
        by_name["certified_fn"].axioms_used,
        vec!["Quot.sound", "propext"]
    );

    // Counts: plain_fn + not_gen_fn + zero_obl_fn = 3 NotGenerated; 1 Unsupported; 2 Pending; 1 Verified; 1 ExternalAssumptions
    assert_eq!(counts.not_generated, 3);
    assert_eq!(counts.unsupported, 1);
    assert_eq!(counts.pending, 2);
    assert_eq!(counts.verified, 1);
    assert_eq!(counts.external_assumptions, 1);

    // Now test `extract_trust_cone_raw` on a clean subset with ONLY `sorry_fn` & `domain_pin_fn`
    // to prove `lean4_certified_contracts == 0` while `domain_theorem_pinned == 1`!
    let neg_src = r#"
import std.verify

@verify.lean("proofs/SorryProof.lean#s_thm")
pub pure fn pinned_sorry_domain(x Int) Int {
    x + 1
}

@verify.lean("proofs/Domain.lean#dom_thm")
pub pure fn pinned_clean_domain(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    x + 1
}
"#;
    let neg_dir = tmp.join("neg_pkg");
    let neg_proofs = neg_dir.join("proofs");
    std::fs::create_dir_all(&neg_proofs).unwrap();
    std::fs::write(
        neg_dir.join("taut.toml"),
        "[package]\nname = \"neg_lean_test\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    std::fs::write(
        neg_proofs.join("SorryProof.lean"),
        "theorem s_thm : True := by\n  sorry\n",
    )
    .unwrap();
    std::fs::write(
        neg_proofs.join("Domain.lean"),
        "theorem dom_thm : True := trivial\n",
    )
    .unwrap();
    let neg_path = neg_dir.join("neg.taut");
    std::fs::write(&neg_path, neg_src).unwrap();
    let neg_prog = taut_pkg::load_program_with_imports(&neg_path).expect("load neg");
    let neg_rep = check_program(&neg_prog);
    assert!(neg_rep.ok, "expected Z3/L0 fallback ok: {:?}", neg_rep.diagnostics);

    let raw = extract_trust_cone_raw(
        &neg_prog,
        &neg_rep,
        &TrustReportOptions {
            target: "neg.taut".into(),
            include_std: false,
            include_tests: false,
            translation_validation_count: 0,
        },
    );
    assert_eq!(
        raw.lean4_certified_contracts, 0,
        "sorry/unreceipted pins MUST NEVER inflate lean4_certified_contracts"
    );
    assert_eq!(raw.domain_theorem_pinned_fns, 2);
    assert_eq!(raw.lean4_receipt_states.verified, 0);
    assert_eq!(raw.lean4_receipt_states.pending, 2);

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn phase3a2_abstract_counterexample_missing_ensures_value_inout_and_opaque() {
    // 1. Value-returning non-pure helper lacking `ensures` -> Abstract counterexample naming callee.
    let src_val = r#"
pub fn fetch_offset(x Int) Int {
    x + 1
}

pub fn caller_val(x Int) Int
    requires x >= 0
    ensures result > 0
{
    let y = fetch_offset(x)
    y
}
"#;
    let prog_val = parse(src_val).expect("parse val");
    let rep_val = check_program(&prog_val);
    assert!(!rep_val.ok, "expected V1004 on caller_val");
    let d_val = rep_val
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("expected V1004 diagnostic");
    assert_eq!(
        d_val.counterexample_kind,
        Some(CounterexampleKind::Abstract),
        "missing-ensures callee must produce Abstract counterexample, got: {:?}",
        d_val
    );
    assert!(
        d_val.notes.iter().any(|n| n.contains("abstract counterexample")
            && n.contains("fetch_offset")
            && n.contains("ensures")),
        "expected actionable abstract counterexample note naming `fetch_offset`, got: {:?}",
        d_val.notes
    );
    assert!(
        d_val
            .notes
            .iter()
            .any(|n| n.starts_with("verdict: abstract counterexample")),
        "expected abstract verdict note, got: {:?}",
        d_val.notes
    );
    let val_json = serde_json::to_string(d_val).unwrap();
    assert!(
        val_json.contains("\"counterexample_kind\":\"abstract\""),
        "expected counterexample_kind=abstract in JSON: {}",
        val_json
    );

    // 2. `inout` mutating helper lacking `ensures` (`inc(c)` pattern) -> Abstract counterexample!
    let src_inout = r#"
record Counter {
    val Int
}

pub fn inc(inout c Counter) {
    c.val = c.val + 1
}

pub fn caller_inc(inout c Counter)
    requires c.val == 0
    ensures c.val == 1
{
    inc(c)
}
"#;
    let prog_inout = parse(src_inout).expect("parse inout");
    let rep_inout = check_program(&prog_inout);
    assert!(!rep_inout.ok, "expected V1004 on caller_inc");
    let d_inout = rep_inout
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("expected V1004 on caller_inc");
    assert_eq!(
        d_inout.counterexample_kind,
        Some(CounterexampleKind::Abstract),
        "missing-ensures inout callee must produce Abstract counterexample, got: {:?}",
        d_inout
    );
    assert!(
        d_inout
            .notes
            .iter()
            .any(|n| n.contains("abstract counterexample") && n.contains("inc") && n.contains("inout")),
        "expected actionable inout abstract note naming `inc`, got: {:?}",
        d_inout.notes
    );

    // 3. `@verify.opaque` helper -> Abstract counterexample naming `@verify.opaque` callee!
    let src_opaque = r#"
@verify.opaque
pub pure fn hidden_step(x Int) Int {
    x + 1
}

pub pure fn caller_opaque(x Int) Int
    requires x >= 0
    ensures result == x + 1
{
    hidden_step(x)
}
"#;
    let prog_opaque = parse(src_opaque).expect("parse opaque");
    let rep_opaque = check_program(&prog_opaque);
    assert!(!rep_opaque.ok, "expected V1004 on caller_opaque");
    let d_opaque = rep_opaque
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("expected V1004 on caller_opaque");
    assert_eq!(
        d_opaque.counterexample_kind,
        Some(CounterexampleKind::Abstract),
        "@verify.opaque callee must produce Abstract counterexample, got: {:?}",
        d_opaque
    );
    assert!(
        d_opaque
            .notes
            .iter()
            .any(|n| n.contains("abstract counterexample")
                && n.contains("hidden_step")
                && n.contains("@verify.opaque")),
        "expected opaque abstract note naming `hidden_step`, got: {:?}",
        d_opaque.notes
    );

    // 4. Scoped `assert { ... }` (`E0434`) & `requires` (`E0440`) depending on missing-ensures callee -> Abstract!
    let src_assert = r#"
pub fn external_num(x Int) Int {
    x + 1
}

pub pure fn need_pos(v Int) Int
    requires v > 0
{
    v
}

pub fn caller_assert(x Int) Int {
    let v = external_num(x)
    assert { v > 0 }
    need_pos(v)
}
"#;
    let prog_assert = parse(src_assert).expect("parse assert");
    let rep_assert = check_program(&prog_assert);
    assert!(!rep_assert.ok, "expected E0434 on caller_assert");
    let d_assert = rep_assert
        .diagnostics
        .iter()
        .find(|d| d.code == "E0434")
        .expect("expected E0434 on caller_assert");
    assert_eq!(
        d_assert.counterexample_kind,
        Some(CounterexampleKind::Abstract),
        "E0434 on unconstrained callee must produce Abstract counterexample, got: {:?}",
        d_assert
    );
    assert!(
        d_assert
            .notes
            .iter()
            .any(|n| n.contains("abstract counterexample") && n.contains("external_num")),
        "expected actionable abstract note naming `external_num`, got: {:?}",
        d_assert.notes
    );

    // Also test direct precondition `E0440` violation without prior assert!
    let src_req = r#"
pub fn external_num(x Int) Int {
    x + 1
}

pub pure fn need_pos(v Int) Int
    requires v > 0
{
    v
}

pub fn caller_req(x Int) Int {
    let v = external_num(x)
    need_pos(v)
}
"#;
    let prog_req = parse(src_req).expect("parse req");
    let rep_req = check_program(&prog_req);
    assert!(!rep_req.ok, "expected E0440 on caller_req");
    let d_req = rep_req
        .diagnostics
        .iter()
        .find(|d| d.code == "E0440")
        .expect("expected E0440 on caller_req");
    assert_eq!(
        d_req.counterexample_kind,
        Some(CounterexampleKind::Abstract),
        "E0440 on unconstrained callee must produce Abstract counterexample, got: {:?}",
        d_req
    );
    assert!(
        d_req
            .notes
            .iter()
            .any(|n| n.contains("abstract counterexample") && n.contains("external_num")),
        "expected actionable abstract note on E0440 naming `external_num`, got: {:?}",
        d_req.notes
    );
}

#[test]
fn phase3a2_concrete_counterexample_never_falsely_blames_callees() {
    // 1. Pure concrete arithmetic bug -> Concrete counterexample, zero false callee blame.
    let src_bug = r#"
pub pure fn buggy_arith(x Int) Int
    requires x >= 0
    ensures result >= 10
{
    x + 1
}
"#;
    let prog_bug = parse(src_bug).expect("parse bug");
    let rep_bug = check_program(&prog_bug);
    assert!(!rep_bug.ok, "expected V1004 on buggy_arith");
    let d_bug = rep_bug
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("expected V1004");
    assert_eq!(
        d_bug.counterexample_kind,
        Some(CounterexampleKind::Concrete),
        "concrete arithmetic bug must be Concrete, got: {:?}",
        d_bug
    );
    assert!(
        d_bug
            .notes
            .iter()
            .any(|n| n.contains("verdict: refuted (concrete counterexample found)")),
        "expected concrete verdict note, got: {:?}",
        d_bug.notes
    );
    assert!(
        !d_bug.notes.iter().any(|n| n.contains("abstract counterexample")),
        "concrete bug must NEVER claim abstract counterexample: {:?}",
        d_bug.notes
    );
    let bug_json = serde_json::to_string(d_bug).unwrap();
    assert!(
        bug_json.contains("\"counterexample_kind\":\"concrete\""),
        "expected counterexample_kind=concrete in JSON: {}",
        bug_json
    );

    // 2. Concrete bug inside a function that ALSO calls an unrelated missing-ensures helper ->
    //    MUST stay Concrete and NEVER falsely blame `unrelated_helper`!
    let src_unrelated = r#"
pub fn unrelated_helper(x Int) Int {
    x + 1
}

pub fn buggy_with_unrelated_call(x Int) Int
    requires x >= 0
    ensures result >= 10
{
    let _unused = unrelated_helper(x)
    x + 1
}
"#;
    let prog_unrel = parse(src_unrelated).expect("parse unrelated");
    let rep_unrel = check_program(&prog_unrel);
    assert!(!rep_unrel.ok, "expected V1004 on buggy_with_unrelated_call");
    let d_unrel = rep_unrel
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("expected V1004");
    assert_eq!(
        d_unrel.counterexample_kind,
        Some(CounterexampleKind::Concrete),
        "unrelated helper must NOT taint concrete bug, got: {:?}",
        d_unrel
    );
    assert!(
        !d_unrel
            .notes
            .iter()
            .any(|n| n.contains("unrelated_helper") || n.contains("abstract counterexample")),
        "concrete bug must NEVER falsely blame `unrelated_helper`: {:?}",
        d_unrel.notes
    );

    // 3. `inout` helper mutates `p.other` only, while caller has concrete bug on untouched `p.val` ->
    //    `precise_mod_fields` ensures `p.val` is NOT tainted, so verdict stays Concrete!
    let src_field = r#"
record Pair {
    val Int
    other Int
}

pub fn touch_other(inout p Pair) {
    p.other = p.other + 1
}

pub fn buggy_untouched_field(inout p Pair)
    requires p.val >= 0
    ensures p.val >= 10
{
    touch_other(p)
}
"#;
    let prog_field = parse(src_field).expect("parse field");
    let rep_field = check_program(&prog_field);
    assert!(!rep_field.ok, "expected V1004 on buggy_untouched_field");
    let d_field = rep_field
        .diagnostics
        .iter()
        .find(|d| d.code == "V1004")
        .expect("expected V1004");
    assert_eq!(
        d_field.counterexample_kind,
        Some(CounterexampleKind::Concrete),
        "untouched field concrete bug must NOT blame `touch_other`, got: {:?}",
        d_field
    );
    assert!(
        !d_field
            .notes
            .iter()
            .any(|n| n.contains("touch_other") || n.contains("abstract counterexample")),
        "untouched field bug must NEVER falsely blame `touch_other`: {:?}",
        d_field.notes
    );
}

#[test]
fn verify_lean_positional_receipt_discharge_and_zero_ensures_domain_pin() {
    use taut_prove::lean4::{
        self, LEAN4_RECEIPT_FORMAT, Lean4Receipt, Lean4ReceiptEntry,
        compute_canonical_fn_contract_sha256, export_verify_lean_bridge_spec,
        module_ident_for_program_file, seal_lean4_receipt, write_lean4_receipt_atomic,
    };
    use taut_prove::{LeanReceiptState, ProofTier};

    let tmp = std::env::temp_dir().join(format!(
        "taut_verify_lean_receipt_parity_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    let proofs_dir = tmp.join("proofs").join("lean4");
    std::fs::create_dir_all(&proofs_dir).unwrap();
    std::fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"lean_pin_parity\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let lean_src = "theorem cube_div6_thm : True := trivial\ntheorem domain_ok_thm : True := trivial\n";
    let lean_path = proofs_dir.join("Foo.lean");
    std::fs::write(&lean_path, lean_src).unwrap();

    // 1. Positive: `@verify.lean("proofs/lean4/Foo.lean#...")` discharges nonlinear `ensures`
    //    via `.taut/lean4_receipt.json` (`ProofTier::Lean4Verified`) AND accepts 0-`ensures`
    //    wired pure domain-theorem pins cleanly (parity with `@verify.pin`)!
    let src = r#"import std.verify

@verify.lean("proofs/lean4/Foo.lean#cube_div6_thm")
pub pure fn cube_div6(n Int) Int
    requires n >= 0
    ensures result % 6 == 0
{
    n * (n + 1) * (n + 2)
}

@verify.lean("proofs/lean4/Foo.lean#domain_ok_thm")
pub pure fn domain_flag(x Int) Bool {
    x >= 0
}

pub fn main() Int {
    let v = cube_div6(3)
    if domain_flag(v) { v } else { 0 }
}
"#;
    let src_path = tmp.join("main.taut");
    std::fs::write(&src_path, src).unwrap();
    let prog = taut_pkg::load_program_with_imports(&src_path).expect("load main.taut");

    let target_fn = prog
        .items
        .iter()
        .find_map(|it| match it {
            taut_syntax::Item::Fn(f) if f.name == "cube_div6" => Some(f.clone()),
            _ => None,
        })
        .expect("find cube_div6");
    let mod_name = module_ident_for_program_file(&prog, target_fn.span.file_id);
    let mut only = BTreeSet::new();
    only.insert(target_fn.name.clone());
    let spec_out = export_verify_lean_bridge_spec(&prog, &mod_name, Some(&only));
    let info = spec_out.fn_obligations.get(&target_fn.name).unwrap();
    let mut receipt = Lean4Receipt {
        format: LEAN4_RECEIPT_FORMAT.into(),
        lean_version: "4.36.0".into(),
        spec_defs_path: String::new(),
        spec_defs_sha256: String::new(),
        entries: vec![Lean4ReceiptEntry {
            fn_name: target_fn.name.clone(),
            source_file: "main.taut".into(),
            taut_fn_sha256: compute_canonical_fn_contract_sha256(&target_fn),
            obligation_prop: format!("TautObligation.{}", info.combined_prop_name),
            obligation_spec_sha256: lean4::sha256_hex(&spec_out.spec_lean),
            lean_file: "proofs/lean4/Foo.lean".into(),
            lean_file_sha256: lean4::sha256_hex(lean_src),
            imported_lean_files: vec![],
            theorem: "cube_div6_thm".into(),
            axioms_used: vec!["propext".into(), "Quot.sound".into()],
            extra_axioms: vec![],
            axioms_clean: true,
            kernel_type_checked: true,
            state: LeanReceiptState::Verified,
            entry_sha256: String::new(),
        }],
        theorem_axioms: BTreeMap::new(),
        receipt_sha256: String::new(),
    };
    seal_lean4_receipt(&mut receipt);
    write_lean4_receipt_atomic(&tmp.join(".taut").join("lean4_receipt.json"), &receipt).unwrap();

    let rep_ok = check_program(&prog);
    assert!(
        rep_ok.ok,
        "wired @verify.lean with valid receipt + 0-ensures domain pin must pass: {:?}",
        rep_ok.diagnostics
    );
    assert!(
        rep_ok
            .proofs
            .iter()
            .any(|p| p.tier == ProofTier::Lean4Verified && p.obligation.contains("cube_div6")),
        "expected ProofTier::Lean4Verified for cube_div6, got: {:?}",
        rep_ok.proofs
    );

    // 2. Tampering the on-disk `.lean` file MUST fail closed with E0766!
    std::fs::write(&lean_path, "-- tampered\ntheorem cube_div6_thm : True := trivial\n").unwrap();
    let rep_tampered = check_program(&prog);
    assert!(
        !rep_tampered.ok && rep_tampered.diagnostics.iter().any(|d| d.code == "E0766"),
        "tampering Foo.lean must fail closed with E0766: {:?}",
        rep_tampered.diagnostics
    );

    // 3. Unwired `@verify.lean("...#thm")` in a binary with `main` MUST fail closed with E0762!
    let dead_src = format!(
        "{src}\n@verify.lean(\"proofs/lean4/Foo.lean#domain_ok_thm\")\npub pure fn unwired_domain(x Int) Bool {{ x == 0 }}\n"
    );
    std::fs::write(&src_path, &dead_src).unwrap();
    std::fs::write(&lean_path, lean_src).unwrap();
    let dead_prog = taut_pkg::load_program_with_imports(&src_path).expect("load dead");
    let rep_dead = check_program(&dead_prog);
    assert!(
        !rep_dead.ok && rep_dead.diagnostics.iter().any(|d| d.code == "E0762"),
        "unwired @verify.lean pin must fail closed with E0762: {:?}",
        rep_dead.diagnostics
    );

    let _ = std::fs::remove_dir_all(&tmp);
}
