use super::*;
use crate::diag::{LeanReceiptState, TheoremAxiomAudit};
use std::path::PathBuf;

fn locate_live_lean_bin() -> Option<PathBuf> {
    if let Some(p) = worker::official_lean_env_override() {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    let brew = PathBuf::from("/opt/homebrew/bin/lean");
    if brew.is_file() {
        return Some(brew);
    }
    std::process::Command::new("lean")
        .arg("--version")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|_| PathBuf::from("lean"))
}

#[test]
fn phase3a2_parse_print_axioms_per_theorem_classifies_all_states() {
    let stdout = "\
'TautSpec.thm_pure' does not depend on any axioms
'TautSpec.thm_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'TautSpec.thm_sorry' depends on axioms: [sorryAx]
'TautSpec.thm_native' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler]
'TautSpec.thm_custom' depends on axioms: [propext, MyPkg.magic_oracle]
";
    let (per_thm, errs) = parse_lean4_print_axioms_per_theorem(stdout);
    assert_eq!(per_thm.len(), 5);

    let pure_a = &per_thm["TautSpec.thm_pure"];
    assert_eq!(pure_a.state, LeanReceiptState::Verified);
    assert!(pure_a.axioms.is_empty());
    assert!(pure_a.extra_axioms.is_empty());

    let core_a = &per_thm["TautSpec.thm_core"];
    assert_eq!(core_a.state, LeanReceiptState::Verified);
    assert_eq!(
        core_a.standard_axioms,
        vec!["Classical.choice", "Quot.sound", "propext"]
    );
    assert!(core_a.extra_axioms.is_empty());

    let sorry_a = &per_thm["TautSpec.thm_sorry"];
    assert_eq!(sorry_a.state, LeanReceiptState::Pending);
    assert!(sorry_a.uses_sorry);
    assert_eq!(sorry_a.extra_axioms, vec!["sorryAx"]);

    let native_a = &per_thm["TautSpec.thm_native"];
    assert_eq!(native_a.state, LeanReceiptState::ExternalAssumptions);
    assert!(native_a.uses_compiler_trust);
    assert!(!native_a.uses_sorry);
    assert_eq!(
        native_a.extra_axioms,
        vec!["Lean.ofReduceBool", "Lean.trustCompiler"]
    );

    let custom_a = &per_thm["TautSpec.thm_custom"];
    assert_eq!(custom_a.state, LeanReceiptState::ExternalAssumptions);
    assert!(!custom_a.uses_compiler_trust);
    assert_eq!(custom_a.extra_axioms, vec!["MyPkg.magic_oracle"]);

    // Strict parser MUST emit fail-closed errors for the 3 non-core theorems.
    assert_eq!(errs.len(), 3, "expected 3 rejection errors, got: {:?}", errs);
}

#[test]
fn phase3a2_zero_obligation_export_is_not_generated_never_verified() {
    let src = "fn plain_add(x Int, y Int) Int {\n    x + y\n}\n";
    let prog = taut_syntax::parse(src).expect("parse");
    let tmp = std::env::temp_dir().join(format!(
        "taut_p3a2_zero_obl_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let out = write_lean4_export_dir(&tmp, &prog, "ZeroObl").expect("export");
    assert_eq!(out.obligations.len(), 0);

    let rep = verify_lean4_certificates_dir(&tmp).expect("audit zero obl");
    assert_eq!(rep.total, 0);
    assert_eq!(rep.verified, 0);
    assert_eq!(rep.lean_state, LeanReceiptState::NotGenerated);
    assert_ne!(rep.lean_state, LeanReceiptState::Verified);
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn phase3a2_sorry_and_custom_axiom_export_states_fail_closed() {
    let src = "pure fn inc_pos(x Int) Int\n    requires x >= 0\n    ensures result >= 1\n{\n    x + 1\n}\n";
    let prog = taut_syntax::parse(src).expect("parse");

    // 1. `sorry` template -> Pending, ok == false, verified == 0.
    let tmp_sorry = std::env::temp_dir().join(format!(
        "taut_p3a2_sorry_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_sorry);
    let out = write_lean4_export_dir(&tmp_sorry, &prog, "SorryMod").expect("export");
    assert!(out.obligations.len() >= 1);
    let spec_path = tmp_sorry.join(&out.spec_file);
    let obl = &out.obligations[0];
    let sorry_lean = format!(
        "namespace SorryMod\ndef inc_pos (x : Int) : Int := x + 1\n{} := by\n  sorry\nend SorryMod\n",
        obl.lean_statement
    );
    fs::write(&spec_path, sorry_lean).unwrap();
    let rep_sorry = verify_lean4_certificates_dir(&tmp_sorry).expect("audit sorry");
    assert!(!rep_sorry.ok);
    assert_eq!(rep_sorry.verified, 0);
    assert_eq!(rep_sorry.lean_state, LeanReceiptState::Pending);
    let _ = fs::remove_dir_all(&tmp_sorry);

    // 2. Custom `axiom` -> ExternalAssumptions, ok == false, verified == 0.
    let tmp_ax = std::env::temp_dir().join(format!(
        "taut_p3a2_custom_ax_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_ax);
    let out_ax = write_lean4_export_dir(&tmp_ax, &prog, "AxMod").expect("export");
    let spec_ax = tmp_ax.join(&out_ax.spec_file);
    let obl_ax = &out_ax.obligations[0];
    let custom_lean = format!(
        "namespace AxMod\ndef inc_pos (x : Int) : Int := x + 1\naxiom cheat : ∀ x : Int, x ≥ 0 → inc_pos x ≥ 1\n{} := cheat\nend AxMod\n",
        obl_ax.lean_statement
    );
    fs::write(&spec_ax, custom_lean).unwrap();
    let rep_ax = verify_lean4_certificates_dir(&tmp_ax).expect("audit custom axiom");
    assert!(!rep_ax.ok);
    assert_eq!(rep_ax.verified, 0);
    assert_eq!(rep_ax.lean_state, LeanReceiptState::ExternalAssumptions);
    let _ = fs::remove_dir_all(&tmp_ax);
}

#[test]
fn phase3a2_live_lean4_kernel_per_theorem_axioms_positive_and_negative_controls() {
    let Some(lean_bin) = locate_live_lean_bin() else {
        eprintln!("skipping live Lean 4 axiom test: no `lean` binary installed");
        return;
    };

    let tmp = std::env::temp_dir().join(format!(
        "taut_p3a2_live_lean_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    // Pin Lean 4.36.0 toolchain so elan matches the workspace toolchain cleanly.
    fs::write(tmp.join("lean-toolchain"), format!("{}\n", LEAN4_DEFAULT_TOOLCHAIN)).unwrap();

    // 1. Live `#print axioms` across all 4 classes: pure, standard core axioms, sorryAx, custom axiom, native_decide.
    let probe_file = tmp.join("AxiomMatrix.lean");
    let probe_src = r#"
axiom custom_oracle : ∀ n : Int, n + 1 > n

theorem thm_pure : (2 : Int) + 2 = 4 := rfl

theorem thm_classical (P : Prop) : P ∨ ¬P := Classical.em P

theorem thm_quot_propext : (fun x : Nat => x + 0) = (fun x : Nat => x) := by
  funext x
  exact Nat.add_zero x

theorem thm_sorry : (1 : Int) = 2 := by
  sorry

theorem thm_custom_ax : ∀ n : Int, n + 1 > n := custom_oracle

theorem thm_native_decide : (100 : Nat) + 23 = 123 := by
  native_decide
"#;
    fs::write(&probe_file, probe_src).unwrap();

    let theorems: Vec<String> = [
        "thm_pure",
        "thm_classical",
        "thm_quot_propext",
        "thm_sorry",
        "thm_custom_ax",
        "thm_native_decide",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();

    let live = audit_lean4_file_axioms_live(&probe_file, &theorems, Some(lean_bin.as_os_str()))
        .expect("live Lean 4 kernel axiom extraction must succeed");

    // Positive pure theorem: 0 axioms -> Verified
    let a_pure = live.get("thm_pure").expect("thm_pure present");
    assert_eq!(a_pure.state, LeanReceiptState::Verified);
    assert!(a_pure.axioms.is_empty());
    assert!(a_pure.extra_axioms.is_empty());

    // Positive classical theorem: standard core axioms (propext / Classical.choice / Quot.sound) -> Verified
    let a_cls = live.get("thm_classical").expect("thm_classical present");
    assert_eq!(a_cls.state, LeanReceiptState::Verified);
    assert!(
        a_cls.standard_axioms.iter().any(|a| a == "Classical.choice" || a == "propext"),
        "expected standard core axioms for thm_classical, got {:?}",
        a_cls
    );
    assert!(a_cls.extra_axioms.is_empty());

    // Positive funext theorem: propext / Quot.sound -> Verified
    let a_qp = live.get("thm_quot_propext").expect("thm_quot_propext present");
    assert_eq!(a_qp.state, LeanReceiptState::Verified);
    assert!(
        a_qp.standard_axioms.iter().any(|a| a == "propext" || a == "Quot.sound"),
        "expected propext/Quot.sound for thm_quot_propext, got {:?}",
        a_qp
    );
    assert!(a_qp.extra_axioms.is_empty());

    // Negative control 1: sorryAx -> Pending
    let a_sorry = live.get("thm_sorry").expect("thm_sorry present");
    assert_eq!(a_sorry.state, LeanReceiptState::Pending);
    assert!(a_sorry.uses_sorry);
    assert!(a_sorry.extra_axioms.contains(&"sorryAx".to_string()));

    // Negative control 2: custom axiom -> ExternalAssumptions
    let a_custom = live.get("thm_custom_ax").expect("thm_custom_ax present");
    assert_eq!(a_custom.state, LeanReceiptState::ExternalAssumptions);
    assert!(!a_custom.uses_sorry);
    assert!(a_custom.extra_axioms.contains(&"custom_oracle".to_string()));

    // Negative control 3: native_decide -> ExternalAssumptions + uses_compiler_trust
    // (Lean 4.36 emits `<thm>._native.native_decide.ax_*`; earlier Lean 4 emits
    // `Lean.ofReduceBool` / `Lean.trustCompiler` — both MUST be flagged as compiler-trust!).
    let a_native = live.get("thm_native_decide").expect("thm_native_decide present");
    assert_eq!(a_native.state, LeanReceiptState::ExternalAssumptions);
    assert!(a_native.uses_compiler_trust);
    assert!(
        a_native.extra_axioms.iter().any(|a| {
            a == "Lean.ofReduceBool" || a == "Lean.trustCompiler" || a.contains("._native.")
        }),
        "expected compiler-trust axiom for native_decide, got {:?}",
        a_native
    );

    // 2. End-to-end exported dir verified by live Lean 4 kernel -> Verified + populated theorem_axioms!
    let cert_dir = tmp.join("cert_ok");
    let taut_src = "pure fn double_ge(x Int) Int\n    requires x >= 0\n    ensures result >= x\n{\n    x + x\n}\n";
    let prog = taut_syntax::parse(taut_src).expect("parse");
    let exported = write_lean4_export_dir(&cert_dir, &prog, "LiveOk").expect("export");
    assert!(exported.obligations.len() >= 1);
    let rep = audit::verify_lean4_certificates_dir_inner(
        &cert_dir,
        true,
        lean_bin.as_os_str(),
    )
    .expect("live Lean 4 kernel certificate audit");
    assert!(rep.ok, "expected live kernel ok, failed: {:?}", rep.failed);
    assert_eq!(rep.solver, "lean4-kernel");
    assert_eq!(rep.verified, rep.total);
    assert!(rep.total >= 1);
    assert_eq!(rep.lean_state, LeanReceiptState::Verified);
    assert!(
        !rep.theorem_axioms.is_empty(),
        "theorem_axioms map must be populated after live kernel replay"
    );
    for (_thm, audit) in &rep.theorem_axioms {
        assert_eq!(audit.state, LeanReceiptState::Verified);
        assert!(audit.extra_axioms.is_empty());
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn phase3a2_receipt_per_theorem_axioms_seal_and_fail_closed() {
    let tmp = std::env::temp_dir().join(format!(
        "taut_p3a2_receipt_seal_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    let lean_dir = tmp.join("proofs").join("lean4");
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(tmp.join("taut.toml"), "[package]\nname = \"ws\"\nversion = \"0.1.0\"\n").unwrap();
    let lean_src = "theorem ok_thm : True := trivial\n";
    fs::write(lean_dir.join("Ok.lean"), lean_src).unwrap();

    let src = "pure fn calc(x Int) Int\n    ensures result == x + 1\n{\n    x + 1\n}\n";
    let src_path = tmp.join("main.taut");
    fs::write(&src_path, src).unwrap();
    let mut prog = taut_syntax::parser::parse_with_file_id(src, 0).expect("parse");
    prog.source_files = vec![src_path.to_string_lossy().to_string()];
    let f = match &prog.items[0] {
        taut_syntax::Item::Fn(f) => f.clone(),
        _ => unreachable!(),
    };
    let mod_name = module_ident_for_program_file(&prog, 0);
    let mut only = BTreeSet::new();
    only.insert(f.name.clone());
    let spec_out = export_verify_lean_bridge_spec(&prog, &mod_name, Some(&only));
    let info = spec_out.fn_obligations.get(&f.name).unwrap();

    let base_entry = Lean4ReceiptEntry {
        fn_name: f.name.clone(),
        source_file: "main.taut".into(),
        taut_fn_sha256: compute_canonical_fn_contract_sha256(&f),
        obligation_prop: format!("TautObligation.{}", info.combined_prop_name),
        obligation_spec_sha256: sha256_hex(&spec_out.spec_lean),
        lean_file: "proofs/lean4/Ok.lean".into(),
        lean_file_sha256: sha256_hex(lean_src),
        imported_lean_files: vec![],
        theorem: "ok_thm".into(),
        axioms_used: vec!["propext".into(), "Quot.sound".into()],
        extra_axioms: vec![],
        axioms_clean: true,
        kernel_type_checked: true,
        state: LeanReceiptState::Verified,
        entry_sha256: String::new(),
    };

    // 1. Clean receipt seals `theorem_axioms` and verifies cleanly.
    let mut receipt = Lean4Receipt {
        format: LEAN4_RECEIPT_FORMAT.into(),
        lean_version: "4.36.0".into(),
        spec_defs_path: String::new(),
        spec_defs_sha256: String::new(),
        entries: vec![base_entry.clone()],
        theorem_axioms: BTreeMap::new(),
        receipt_sha256: String::new(),
    };
    seal_lean4_receipt(&mut receipt);
    assert_eq!(receipt.entries[0].state, LeanReceiptState::Verified);
    assert_eq!(
        receipt.theorem_axioms.get("ok_thm"),
        Some(&TheoremAxiomAudit::from_axioms(
            "ok_thm",
            vec!["Quot.sound".into(), "propext".into()]
        ))
    );
    let receipt_path = tmp.join(".taut").join("lean4_receipt.json");
    write_lean4_receipt_atomic(&receipt_path, &receipt).unwrap();
    let loaded = load_and_validate_lean4_receipt(&receipt_path).expect("valid receipt");
    assert_eq!(loaded.theorem_axioms.len(), 1);
    assert!(matches!(
        verify_fn_against_lean4_receipt(&prog, &f, "proofs/lean4/Ok.lean", Some("ok_thm")),
        Lean4ReceiptVerdict::Verified { .. }
    ));

    // 2. Tampering `theorem_axioms` in JSON fails integrity seal!
    let mut tampered = receipt.clone();
    tampered
        .theorem_axioms
        .get_mut("ok_thm")
        .unwrap()
        .axioms
        .push("fake_ax".into());
    write_lean4_receipt_atomic(&receipt_path, &tampered).unwrap();
    assert!(load_and_validate_lean4_receipt(&receipt_path).is_err());

    // 3. Entry with `Lean.ofReduceBool` seals to `ExternalAssumptions` and is rejected fail-closed!
    let mut native_entry = base_entry.clone();
    native_entry.axioms_used.push("Lean.ofReduceBool".into());
    let mut native_receipt = Lean4Receipt {
        format: LEAN4_RECEIPT_FORMAT.into(),
        lean_version: "4.36.0".into(),
        spec_defs_path: String::new(),
        spec_defs_sha256: String::new(),
        entries: vec![native_entry],
        theorem_axioms: BTreeMap::new(),
        receipt_sha256: String::new(),
    };
    seal_lean4_receipt(&mut native_receipt);
    assert_eq!(
        native_receipt.entries[0].state,
        LeanReceiptState::ExternalAssumptions
    );
    assert_eq!(
        native_receipt.entries[0].extra_axioms,
        vec!["Lean.ofReduceBool"]
    );
    assert_eq!(
        native_receipt.theorem_axioms["ok_thm"].state,
        LeanReceiptState::ExternalAssumptions
    );
    write_lean4_receipt_atomic(&receipt_path, &native_receipt).unwrap();
    assert!(matches!(
        verify_fn_against_lean4_receipt(&prog, &f, "proofs/lean4/Ok.lean", Some("ok_thm")),
        Lean4ReceiptVerdict::Drifted { .. }
    ));

    // 4. Entry with `sorryAx` seals to `Pending` and is rejected fail-closed!
    let mut sorry_entry = base_entry;
    sorry_entry.axioms_used = vec!["sorryAx".into()];
    let mut sorry_receipt = Lean4Receipt {
        format: LEAN4_RECEIPT_FORMAT.into(),
        lean_version: "4.36.0".into(),
        spec_defs_path: String::new(),
        spec_defs_sha256: String::new(),
        entries: vec![sorry_entry],
        theorem_axioms: BTreeMap::new(),
        receipt_sha256: String::new(),
    };
    seal_lean4_receipt(&mut sorry_receipt);
    assert_eq!(sorry_receipt.entries[0].state, LeanReceiptState::Pending);
    write_lean4_receipt_atomic(&receipt_path, &sorry_receipt).unwrap();
    assert!(matches!(
        verify_fn_against_lean4_receipt(&prog, &f, "proofs/lean4/Ok.lean", Some("ok_thm")),
        Lean4ReceiptVerdict::Drifted { .. }
    ));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave1_p0_replace_words_inout_slice_lean4_export_and_negative_controls() {
    let src = r#"
pub pure fn replace_words(inout words List[UInt64], place Int, other Int, value UInt64) UInt64
    requires 0 <= place && place < other && other < len(words)
    ensures len(words) == old(len(words))
    ensures result == old(words[place])
    ensures words[other] == value
    ensures forall watch in 0..len(words): watch == other || words[watch] == old(words[watch])
{
    let prev = words[place]
    words[other] = value
    prev
}
"#;
    let prog = taut_syntax::parse(src).expect("parse replace_words");
    assert!(
        check_single_inout_lean_eligibility(&prog, "replace_words").is_ok(),
        "replace_words must be eligible for single-inout Lean 4 projection"
    );
    let out = export_program_to_lean4(&prog, "ReplaceWordsUnit");
    assert_eq!(
        out.manifest.obligations.len(),
        4,
        "expected 4 individually named ensures obligations, got: {:?}",
        out.manifest.obligations
    );
    for idx in 0..4 {
        assert_eq!(
            out.manifest.obligations[idx].lean_theorem_name,
            format!("taut_obl_replace_words_ensures_{}", idx)
        );
    }
    assert!(
        out.lean_source.contains("def tautSet ")
            && out.lean_source.contains("theorem tautSet_length ")
            && out.lean_source.contains("theorem tautIdx_tautSet_eq ")
            && out.lean_source.contains("theorem tautIdx_tautSet_ne ")
            && out.lean_source.contains("def replace_words ")
            && !out.lean_source.contains("sorry"),
        "unexpected generated Lean 4 spec:\n{}",
        out.lean_source
    );

    // If official Lean 4.36.0 is installed, compile positive & verify all 3 adversarial mutations fail.
    let lean_bin = std::env::var_os("HOME")
        .map(|h| {
            std::path::PathBuf::from(h)
                .join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
        })
        .filter(|p| p.exists());
    let Some(lean_bin) = lean_bin else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!(
        "taut_wave1_replace_words_lean_unit_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let pos_path = tmp.join("Positive.lean");
    fs::write(&pos_path, &out.lean_source).unwrap();
    let pos_res = std::process::Command::new(&lean_bin)
        .arg(&pos_path)
        .output()
        .expect("run lean 4.36.0");
    assert!(
        pos_res.status.success(),
        "Lean 4.36.0 failed on positive replace_words:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&pos_res.stdout),
        String::from_utf8_lossy(&pos_res.stderr)
    );

    let bad_variants: [(&str, &str); 3] = [
        (
            "wrong_write_target",
            r#"
pub pure fn replace_words(inout words List[UInt64], place Int, other Int, value UInt64) UInt64
    requires 0 <= place && place < other && other < len(words)
    ensures len(words) == old(len(words))
    ensures result == old(words[place])
    ensures words[other] == value
    ensures forall watch in 0..len(words): watch == other || words[watch] == old(words[watch])
{
    let prev = words[place]
    words[place] = value
    prev
}
"#,
        ),
        (
            "wrong_return_val",
            r#"
pub pure fn replace_words(inout words List[UInt64], place Int, other Int, value UInt64) UInt64
    requires 0 <= place && place < other && other < len(words)
    ensures len(words) == old(len(words))
    ensures result == old(words[place])
    ensures words[other] == value
    ensures forall watch in 0..len(words): watch == other || words[watch] == old(words[watch])
{
    let prev = words[other]
    words[other] = value
    prev
}
"#,
        ),
        (
            "extra_overwrite_frame",
            r#"
pub pure fn replace_words(inout words List[UInt64], place Int, other Int, value UInt64) UInt64
    requires 0 <= place && place < other && other < len(words)
    ensures len(words) == old(len(words))
    ensures result == old(words[place])
    ensures words[other] == value
    ensures forall watch in 0..len(words): watch == other || words[watch] == old(words[watch])
{
    let prev = words[place]
    words[place] = value
    words[other] = value
    prev
}
"#,
        ),
    ];
    for (tag, bad_src) in bad_variants {
        let bad_prog = taut_syntax::parse(bad_src).expect("parse bad variant");
        let bad_out = export_program_to_lean4(&bad_prog, "BadReplaceWords");
        assert_eq!(bad_out.manifest.obligations.len(), 4);
        let bad_path = tmp.join(format!("{}.lean", tag));
        fs::write(&bad_path, &bad_out.lean_source).unwrap();
        let bad_res = std::process::Command::new(&lean_bin)
            .arg(&bad_path)
            .output()
            .expect("run lean 4.36.0 on bad variant");
        assert!(
            !bad_res.status.success(),
            "adversarial variant `{}` MUST FAIL Lean 4.36.0 verification!",
            tag
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
