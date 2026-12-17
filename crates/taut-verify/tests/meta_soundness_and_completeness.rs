//! Executable 4-Pillar Meta-Verification Suite (Soundness, Relative Completeness & Dual-Kernel Audit).
//!
//! Directly implements the 4-Pillar Meta-Verification Architecture documented in
//! `docs/meta-verification-architecture.md`:
//!   - Pillar 1: Dual Independent Proof Kernel Cross-Audit (Rust kernel + zero-dep Python 3
//!     `scripts/audit_proof_kernel_independent.py` across ALL 4 solver-free theories + tamper rejection).
//!   - Pillar 2: Metamorphic Soundness Fuzzer (100+ sound/unsound mutant pairs verified against
//!     the `taut-mir` reference operational semantics — 0 unsound escapes permitted).
//!   - Pillar 3: Self-Hosted Verified Pure-Taut Reference Kernel (`packages/taut-math-proofs/proof_kernel_ref.taut`).
//!   - Pillar 4: Relative-Completeness 8-Fragment Regression Gate (100% discharge across all
//!     decidable L0/L1/L3 fragments).

use std::path::PathBuf;
use std::process::Command;
use taut_mir::{MirValue, eval_mir_fn, lower_program_to_mir};
use taut_prove::proof_kernel::{
    KernelRule, export_kernel_proof_bundle_with_witnesses, verify_kernel_proof_bundle_dir,
};
use taut_syntax::parse;
use taut_verify::checker::check_program_with_options;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn find_python_exe() -> &'static str {
    let candidates: &[&str] = if cfg!(windows) {
        &["python", "python3"]
    } else {
        &["python3", "python"]
    };
    for &exe in candidates {
        if Command::new(exe)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return exe;
        }
    }
    "python3"
}

fn check_fresh(src: &str) -> taut_verify::CheckReport {
    let prog = parse(src).unwrap_or_else(|e| panic!("parse failed:\n{}\nerr: {}", src, e));
    check_program_with_options(&prog, true, true)
}

#[test]
fn pillar1_dual_independent_kernel_audit_all_four_theories_and_tamper_rejection() {
    let src = r#"
pub pure fn tag_of(x Int) Int {
    (x * 17 + 3) % 97
}

pub pure fn audit_all_four(
    xs List[Int],
    a UInt8,
    b UInt8,
    x Int,
    y Int,
    p Bool,
    q Bool,
    r Bool
) Int
    requires len(xs) >= 8
    requires a <= 120 && b <= 120
    requires x >= 0 && x <= 512 && x == y
    requires (!p || q) && (!q || r) && p
    ensures tag_of(x) == tag_of(y)
    ensures r && (!p || p)
{
    let s UInt8 = a + b
    let m = x & 127
    let k = m >> 1
    let se = (x << 52) >> 52
    let v = xs[3]
    v + (s.as!(Int)) + k + (se & 15)
}
"#;
    let prog = parse(src).expect("parse");
    let _ = taut_prove::smt::begin_proof_recording();
    let rep = check_program_with_options(&prog, true, true);
    let smt_certs = taut_prove::smt::end_proof_recording();
    assert!(
        rep.diagnostics.is_empty(),
        "4-theory audit sample must pass cleanly, got {:?}",
        rep.diagnostics
    );

    let has_farkas = rep
        .kernel_witnesses
        .iter()
        .any(|(_, r)| matches!(r, KernelRule::FarkasUnsat { .. }));
    let has_bv = rep
        .kernel_witnesses
        .iter()
        .any(|(_, r)| matches!(r, KernelRule::BvBoundsUnsat { .. }));
    let has_euf = rep
        .kernel_witnesses
        .iter()
        .any(|(_, r)| matches!(r, KernelRule::EufUnsat { .. }));
    let has_rup = rep
        .kernel_witnesses
        .iter()
        .any(|(_, r)| matches!(r, KernelRule::ResolutionUnsat { .. }));
    assert!(
        has_farkas && has_bv && has_euf && has_rup,
        "all 4 theories must be auto-emitted: farkas={} bv={} euf={} rup={}",
        has_farkas,
        has_bv,
        has_euf,
        has_rup
    );

    let tmp_dir = std::env::temp_dir().join("taut_meta_pillar1_dual_audit");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir");
    for sc in &smt_certs {
        let prefix = &sc.sha256[..12.min(sc.sha256.len())];
        let fname = format!("vc_{:04}_{}.smt2", sc.index, prefix);
        std::fs::write(tmp_dir.join(fname), &sc.smtlib2).expect("write smt2");
    }
    let count = export_kernel_proof_bundle_with_witnesses(
        &tmp_dir,
        &rep.proofs,
        &smt_certs,
        &rep.kernel_witnesses,
    )
    .expect("export bundle");
    assert!(count >= 4);

    // 1. Rust independent kernel audit
    let rust_audit = verify_kernel_proof_bundle_dir(&tmp_dir).expect("rust audit");
    assert!(rust_audit.ok, "Rust kernel audit failed: {:?}", rust_audit.failed);

    // 2. Python 3 zero-dependency independent kernel audit
    let py_exe = find_python_exe();
    let py_script = workspace_root().join("scripts/audit_proof_kernel_independent.py");
    let py_out = Command::new(py_exe)
        .arg(&py_script)
        .arg(&tmp_dir)
        .output()
        .expect("run python independent auditor");
    let py_stdout = String::from_utf8_lossy(&py_out.stdout);
    let py_stderr = String::from_utf8_lossy(&py_out.stderr);
    assert!(
        py_out.status.success(),
        "Python independent kernel audit failed!\nstdout: {}\nstderr: {}",
        py_stdout,
        py_stderr
    );
    for rule_tok in ["farkas_unsat=", "bv_bounds_unsat=", "euf_unsat=", "resolution_unsat="] {
        assert!(
            py_stdout.contains(rule_tok),
            "expected `{}` in independent Python audit output, got: {}",
            rule_tok,
            py_stdout
        );
    }

    // 3. Tamper Injection #1: corrupt SHA-256 -> BOTH Rust and Python MUST reject!
    let bundle_path = tmp_dir.join("kernel_proofs.json");
    let orig_json = std::fs::read_to_string(&bundle_path).expect("read bundle");
    let tampered_sha = orig_json.replacen("\"sha256\": \"", "\"sha256\": \"deadbeef", 1);
    let tampered_sha = tampered_sha.replacen("deadbeef", "00000000", 1);
    let mut val: serde_json::Value = serde_json::from_str(&orig_json).expect("parse json");
    if let Some(s) = val["certificates"][0]["sha256"].as_str() {
        let mut flipped = s.to_string();
        let repl = if flipped.starts_with('a') { "b" } else { "a" };
        flipped.replace_range(0..1, repl);
        val["certificates"][0]["sha256"] = serde_json::Value::String(flipped);
    }
    let _ = tampered_sha;
    std::fs::write(&bundle_path, serde_json::to_string_pretty(&val).unwrap()).expect("write tampered");

    let rust_tamper = verify_kernel_proof_bundle_dir(&tmp_dir).expect("rust audit tampered");
    assert!(!rust_tamper.ok, "Rust kernel MUST reject tampered SHA-256!");
    let py_tamper = Command::new(py_exe)
        .arg(&py_script)
        .arg(&tmp_dir)
        .output()
        .expect("run python on tampered bundle");
    assert!(
        !py_tamper.status.success(),
        "Python independent auditor MUST reject tampered SHA-256!"
    );

    // 4. Tamper Injection #2: forge an unsound Farkas step WITH valid recomputed SHA-256 -> BOTH MUST reject!
    let mut forged = serde_json::from_str::<taut_prove::proof_kernel::KernelProofBundle>(&orig_json)
        .expect("parse bundle struct");
    forged.certificates[0] = taut_prove::proof_kernel::KernelProofCert::new(
        1,
        "forged invalid farkas".into(),
        "L0-FarkasKernel".into(),
        vec![KernelRule::FarkasUnsat {
            constraints: vec![
                taut_prove::proof_kernel::FarkasLinearLe {
                    terms: vec![("x".into(), 1)],
                    rhs: 5,
                },
                taut_prove::proof_kernel::FarkasLinearLe {
                    terms: vec![("x".into(), -1)],
                    rhs: -3,
                },
            ],
            multipliers: vec![1, 1], // RHS = 5 + (-3) = +2 (NOT < 0, SAT at x=4!)
        }],
    );
    std::fs::write(&bundle_path, serde_json::to_string_pretty(&forged).unwrap())
        .expect("write forged");
    let rust_forged = verify_kernel_proof_bundle_dir(&tmp_dir).expect("rust audit forged");
    assert!(!rust_forged.ok, "Rust kernel MUST reject forged SAT Farkas proof!");
    let py_forged = Command::new(py_exe)
        .arg(&py_script)
        .arg(&tmp_dir)
        .output()
        .expect("run python on forged bundle");
    assert!(
        !py_forged.status.success(),
        "Python independent auditor MUST reject forged SAT Farkas proof!"
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn pillar2_metamorphic_soundness_fuzzer_100_plus_pairs_vs_mir_oracle() {
    let mut sound_passed = 0usize;
    let mut unsound_rejected = 0usize;

    // Family 1 (30 pairs): Affine linear interval & difference bounds vs MIR oracle
    for k in 0..30i64 {
        let a = (k * 7 + 3) % 41;
        let b = (k * 11 + 5) % 29;
        let c = (k * 3 + 1) % 13;
        let bound_lo = a + b + c;
        let expected_main = (a + 2) + (b + 3) + c;

        let sound_src = format!(
            r#"
pub pure fn affine_{k}(x Int, y Int) Int
    requires x >= {a} && x <= {a_hi}
    requires y >= {b} && y <= {b_hi}
    ensures result >= {bound_lo} && result == x + y + {c}
{{
    x + y + {c}
}}
pub fn main() Int {{
    affine_{k}({x_in}, {y_in})
}}
"#,
            k = k,
            a = a,
            a_hi = a + 50,
            b = b,
            b_hi = b + 50,
            bound_lo = bound_lo,
            c = c,
            x_in = a + 2,
            y_in = b + 3,
        );
        let prog = parse(&sound_src).expect("parse sound affine");
        let rep = check_program_with_options(&prog, true, true);
        assert!(
            rep.diagnostics.is_empty(),
            "sound affine_{} rejected: {:?}",
            k,
            rep.diagnostics
        );
        let mir = lower_program_to_mir(&prog);
        assert_eq!(
            eval_mir_fn(&mir, "main", &[]).expect("mir eval"),
            MirValue::Int(expected_main)
        );
        sound_passed += 1;

        // Single-fault mutant: tighten `ensures` by +1 (unsound at `x = a, y = b`)!
        let bad_src = format!(
            r#"
pub pure fn affine_bad_{k}(x Int, y Int) Int
    requires x >= {a} && x <= {a_hi}
    requires y >= {b} && y <= {b_hi}
    ensures result >= {bad_lo}
{{
    x + y + {c}
}}
"#,
            k = k,
            a = a,
            a_hi = a + 50,
            b = b,
            b_hi = b + 50,
            bad_lo = bound_lo + 1,
            c = c,
        );
        let rep_bad = check_fresh(&bad_src);
        assert!(
            !rep_bad.diagnostics.is_empty(),
            "UNSOUND ESCAPE in affine_bad_{}!",
            k
        );
        unsound_rejected += 1;
    }

    // Family 2 (25 pairs): Multi-field RREF conservation invariants vs single-field leak mutants
    for k in 0..25i64 {
        let init_a = 100 + k * 5;
        let init_b = 20 + k * 3;
        let total = init_a + init_b;
        let qty = 1 + (k % 15);

        let sound_src = format!(
            r#"
pub record Vault{k} {{
    liquid Int
    locked Int
    total  Int
}} where liquid >= 0 && locked >= 0 && liquid + locked == total

impl Vault{k} {{
    pub fn reserve(inout self, q Int where self > 0) {{
        if q <= self.liquid {{
            self.liquid -= q
            self.locked += q
        }}
    }}
}}

pub fn main() Int {{
    var v = Vault{k} {{ liquid = {init_a}, locked = {init_b}, total = {total} }}
    v.reserve({qty})
    v.liquid + v.locked
}}
"#,
            k = k,
            init_a = init_a,
            init_b = init_b,
            total = total,
            qty = qty,
        );
        let prog = parse(&sound_src).expect("parse sound vault");
        let rep = check_program_with_options(&prog, true, true);
        assert!(
            rep.diagnostics.is_empty(),
            "sound Vault{} rejected: {:?}",
            k,
            rep.diagnostics
        );
        sound_passed += 1;

        // Mutant: add `q + 1` instead of `q` to `locked` -> breaks conservation!
        let bad_src = format!(
            r#"
pub record BadVault{k} {{
    liquid Int
    locked Int
    total  Int
}} where liquid >= 0 && locked >= 0 && liquid + locked == total

impl BadVault{k} {{
    pub fn bad_reserve(inout self, q Int where self > 0) {{
        if q <= self.liquid {{
            self.liquid -= q
            self.locked += q + 1
        }}
    }}
}}
"#,
            k = k,
        );
        let rep_bad = check_fresh(&bad_src);
        assert!(
            !rep_bad.diagnostics.is_empty(),
            "UNSOUND ESCAPE in BadVault{}!",
            k
        );
        unsound_rejected += 1;
    }

    // Family 3 (20 pairs): Fixed-width BV arithmetic & bitwise masking vs overflow/out-of-range mutants
    for k in 0..20i64 {
        let cap_a = 10 + k * 5; // 10..105
        let cap_b = 255 - cap_a; // exact non-wrapping UInt8 budget!
        let sound_src = format!(
            r#"
pub pure fn bv_ok_{k}(a UInt8, b UInt8) Int
    requires a <= {cap_a} && b <= {cap_b}
    ensures result >= 0 && result <= 255
{{
    let s UInt8 = a + b
    (s.as!(Int)) & 255
}}
pub fn main() Int {{
    bv_ok_{k}(5.as(UInt8), 7.as(UInt8))
}}
"#,
            k = k,
            cap_a = cap_a,
            cap_b = cap_b,
        );
        let rep = check_fresh(&sound_src);
        assert!(
            rep.diagnostics.is_empty(),
            "sound bv_ok_{} rejected: {:?}",
            k,
            rep.diagnostics
        );
        sound_passed += 1;

        // Mutant: claim `s <= cap_a + cap_b - 1` (violated at boundary `(cap_a, cap_b)`!)
        let bad_src = format!(
            r#"
pub pure fn bv_bad_{k}(a UInt8, b UInt8) Int
    requires a <= {cap_a} && b <= {cap_b}
    ensures result <= 254
{{
    let s UInt8 = a + b
    s.as!(Int)
}}
"#,
            k = k,
            cap_a = cap_a,
            cap_b = cap_b,
        );
        let rep_bad = check_fresh(&bad_src);
        assert!(
            !rep_bad.diagnostics.is_empty(),
            "UNSOUND ESCAPE in bv_bad_{}!",
            k
        );
        unsound_rejected += 1;
    }

    // Family 4 (15 pairs): EUF congruence + SAT/RUP propositional chains vs missing-premise mutants
    for k in 0..15i64 {
        let shift = k + 1;
        let sound_src = format!(
            r#"
pub pure fn f_{k}(z Int) Int {{ (z * 13 + {shift}) % 997 }}
pub pure fn euf_rup_ok_{k}(x Int, y Int, p Bool, q Bool, r Bool) Int
    requires x == y
    requires (!p || q) && (!q || r) && p
    ensures f_{k}(x) == f_{k}(y) && r
{{
    f_{k}(x)
}}
"#,
            k = k,
            shift = shift,
        );
        let rep = check_fresh(&sound_src);
        assert!(
            rep.diagnostics.is_empty(),
            "sound euf_rup_ok_{} rejected: {:?}",
            k,
            rep.diagnostics
        );
        sound_passed += 1;

        // Mutant: drop `x == y` (so `f(x) == f(y)` is unprovable!)
        let bad_src = format!(
            r#"
pub pure fn f_b_{k}(z Int) Int {{ (z * 13 + {shift}) % 997 }}
pub pure fn euf_rup_bad_{k}(x Int, y Int, p Bool, q Bool, r Bool) Int
    requires (!p || q) && (!q || r) && p
    ensures f_b_{k}(x) == f_b_{k}(y) && r
{{
    f_b_{k}(x)
}}
"#,
            k = k,
            shift = shift,
        );
        let rep_bad = check_fresh(&bad_src);
        assert!(
            !rep_bad.diagnostics.is_empty(),
            "UNSOUND ESCAPE in euf_rup_bad_{}!",
            k
        );
        unsound_rejected += 1;
    }

    // Family 5 (12 pairs): Termination, ghost total correctness, recursive decreases, Mutex[R], Linear, Liskov
    let structural_pairs: Vec<(&str, &str, &str)> = vec![
        (
            "ghost_while_term",
            r#"pub ghost pure fn ok(n Int) requires n >= 0 ensures n >= 0 { var i = n; while i > 0 invariant i >= 0 decreases i { i -= 1 } }"#,
            r#"pub ghost pure fn bad(n Int) ensures n == 0 { var x = 0; while x >= 0 invariant x >= 0 { x = 0 } }"#,
        ),
        (
            "ghost_while_true_forbidden",
            r#"pub ghost pure fn ok(n Int) requires n >= 0 ensures n >= 0 { var i = 0; while i < n invariant i >= 0 && i <= n decreases n - i { i += 1 } }"#,
            r#"pub ghost pure fn bad(n Int) ensures n == 0 { while true { if n == 0 { break } } }"#,
        ),
        (
            "rec_decreases_linear",
            r#"pub pure fn ok(n Int) Int requires n >= 0 decreases n ensures result >= 0 { if n == 0 { 0 } else { 1 + ok(n - 1) } }"#,
            r#"pub pure fn bad(n Int) Int requires n >= 0 decreases n { if n == 0 { 0 } else { bad(n) } }"#,
        ),
        (
            "rec_decreases_lex",
            r#"pub pure fn ok(a Int, b Int) Int requires a >= 0 && b >= 0 decreases a, b { if a == 0 { b } else if b == 0 { ok(a - 1, 2) } else { ok(a, b - 1) } }"#,
            r#"pub pure fn bad(a Int, b Int) Int requires a >= 0 && b >= 0 decreases a, b { if a == 0 { b } else { bad(a, b + 1) } }"#,
        ),
        (
            "rec_decreases_nonneg",
            r#"pub pure fn ok(n Int) Int requires n >= 0 decreases n { if n == 0 { 1 } else { ok(n - 1) } }"#,
            r#"pub pure fn bad(n Int) Int decreases n { if n <= 0 { 1 } else { bad(n - 1) } }"#,
        ),
        (
            "mutex_record_inv",
            r#"pub record R { a Int, b Int, t Int } where a >= 0 && b >= 0 && a + b == t
               pub fn ok(m Mutex[R]) { var s = m.get(); if s.a > 0 { s.a -= 1; s.b += 1 }; m.set(s) }"#,
            r#"pub record R { a Int, b Int, t Int } where a >= 0 && b >= 0 && a + b == t
               pub fn bad(m Mutex[R]) { var s = m.get(); if s.a > 0 { s.a -= 1; m.set(s); s.b += 1 } }"#,
        ),
        (
            "mutex_refinement",
            r#"pub alias Pos = Int where self > 0
               pub fn ok(m Mutex[Pos]) { m.set(42) }"#,
            r#"pub alias Pos = Int where self > 0
               pub fn bad(m Mutex[Pos]) { m.set(0) }"#,
        ),
        (
            "linear_single_use",
            r#"@linear pub record Tok { id Int }
               impl Tok { pub fn open(id Int) Tok { Tok { id } } pub fn consume(self) Int { self.id } }
               pub fn ok(b Bool) Int { let t = Tok.open(1); if b { t.consume() } else { t.consume() } }"#,
            r#"@linear pub record Tok { id Int }
               impl Tok { pub fn open(id Int) Tok { Tok { id } } pub fn consume(self) Int { self.id } }
               pub fn bad(b Bool) Bool { let t = Tok.open(1); b && (t.consume() > 0) }"#,
        ),
        (
            "liskov_contract",
            r#"pub trait I { pure fn f(self, x Int) Int requires x >= 10 ensures result >= x }
               pub record A { k Int where self >= 0 }
               impl I for A { pure fn f(self, x Int) Int requires x >= 0 { x + self.k } }"#,
            r#"pub trait I { pure fn f(self, x Int) Int requires x >= 0 ensures result >= x }
               pub record A { k Int where self >= 0 }
               impl I for A { pure fn f(self, x Int) Int requires x >= 10 { x + self.k } }"#,
        ),
        (
            "layer3_nat_bridge",
            r#"import std.proof
               pub proof fn z(n Int) ensures n + 0 == n { proof { intro n; induction n; refl; rewrite ih; refl } }
               pub fn ok(n Int) Int requires n >= 0 { assert { z(n); n + 0 == n }; n }"#,
            r#"import std.proof
               pub proof fn z(n Int) ensures n + 0 == n { proof { intro n; induction n; refl; rewrite ih; refl } }
               pub fn bad(n Int) Int { ghost { z(n) }; n }"#,
        ),
        (
            "inout_exclusivity",
            r#"pub fn bump(inout a Int, inout b Int) { a += 1; b += 1 }
               pub fn ok() Int { var x = 1; var y = 2; bump(x, y); x + y }"#,
            r#"pub fn bump(inout a Int, inout b Int) { a += 1; b += 1 }
               pub fn bad() Int { var x = 1; bump(x, x); x }"#,
        ),
        (
            "div_zero_guard",
            r#"pub pure fn ok(a Int, b Int) Int requires b != 0 { a / b }"#,
            r#"pub pure fn bad(a Int, b Int) Int { a / b }"#,
        ),
    ];
    for (name, ok_src, bad_src) in structural_pairs {
        let r_ok = check_fresh(ok_src);
        assert!(
            r_ok.diagnostics.is_empty(),
            "sound structural case `{}` rejected: {:?}",
            name,
            r_ok.diagnostics
        );
        sound_passed += 1;

        let r_bad = check_fresh(bad_src);
        assert!(
            !r_bad.diagnostics.is_empty(),
            "UNSOUND ESCAPE in structural case `{}`!",
            name
        );
        unsound_rejected += 1;
    }

    assert!(
        sound_passed >= 100 && unsound_rejected >= 100,
        "expected >= 100 metamorphic pairs, got {}/{}",
        sound_passed,
        unsound_rejected
    );
}

#[test]
fn pillar3_self_hosted_pure_taut_proof_kernel_verifies_cleanly_with_zero_live_bounds() {
    let ref_path = workspace_root().join("packages/taut-math-proofs/proof_kernel_ref.taut");
    let src = std::fs::read_to_string(&ref_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", ref_path.display(), e));
    let prog = parse(&src).expect("parse proof_kernel_ref.taut");
    let rep = check_program_with_options(&prog, true, true);
    assert!(
        rep.diagnostics.is_empty(),
        "self-hosted pure-Taut reference kernel must verify with 0 errors, got {:?}",
        rep.diagnostics
    );
    assert!(
        rep.proved_safe_indices.len() >= 5,
        "expected all 5 list index ops in proof_kernel_ref.taut statically bounds-elided, got {}",
        rep.proved_safe_indices.len()
    );
}

#[test]
fn pillar3b_verified_core_self_hosting_mir_chokepoints_and_linear_sealing() {
    // Verifies the Phase-C Verified Core Self-Hosting module (`verified_core_mir.taut`),
    // confirming 0 diagnostics, static bounds elimination on all Core MIR loops, and
    // AST↔MIR differential agreement + MIR execution of all chokepoints!
    let core_path = workspace_root().join("examples/bootstrap/stage3/verified_core_mir.taut");
    let prog = taut_pkg::load_package(&core_path, taut_pkg::LoadMode::Production)
        .unwrap_or_else(|e| panic!("failed to load verified_core_mir.taut: {}", e));
    let rep = check_program_with_options(&prog, true, true);
    assert!(
        rep.diagnostics.is_empty(),
        "verified_core_mir.taut must verify with 0 diagnostics, got {:?}",
        rep.diagnostics
    );
    assert!(
        rep.proved_safe_indices.len() >= 8,
        "expected >= 8 Core MIR list index ops statically bounds-elided, got {}",
        rep.proved_safe_indices.len()
    );
    let diff = taut_verify::audit_ast_mir_differential(&prog);
    assert!(
        diff.sound_agreement && diff.ast_ok && diff.mir_ok,
        "AST↔MIR differential audit failed on verified_core_mir.taut: {:?}",
        diff
    );

    // Execute the self-hosted Core MIR chokepoints live via MIR evaluator:
    let mir = lower_program_to_mir(&prog);
    assert_eq!(
        eval_mir_fn(
            &mir,
            "check_mir_ghost_termination_gate",
            &[
                MirValue::Int(3),
                MirValue::List(vec![MirValue::Int(1), MirValue::Int(0), MirValue::Int(0)]),
                MirValue::List(vec![MirValue::Int(0), MirValue::Int(0), MirValue::Int(1)]),
                MirValue::List(vec![MirValue::Int(0), MirValue::Int(1)]),
                MirValue::List(vec![MirValue::Int(1), MirValue::Int(2)]),
            ]
        )
        .expect("eval check_mir_ghost_termination_gate"),
        MirValue::Bool(false),
        "self-hosted Core MIR termination gate MUST reject transitive ghost->div call"
    );
    assert_eq!(
        eval_mir_fn(
            &mir,
            "check_mir_ghost_termination_gate",
            &[
                MirValue::Int(3),
                MirValue::List(vec![MirValue::Int(1), MirValue::Int(0), MirValue::Int(0)]),
                MirValue::List(vec![MirValue::Int(0), MirValue::Int(0), MirValue::Int(1)]),
                MirValue::List(vec![MirValue::Int(0)]),
                MirValue::List(vec![MirValue::Int(1)]),
            ]
        )
        .expect("eval check_mir_ghost_termination_gate"),
        MirValue::Bool(true),
        "self-hosted Core MIR termination gate MUST accept ghost->total call"
    );
}

#[test]
fn pillar4_relative_completeness_8_decidable_fragments_100_percent() {
    // 8 decidable fragments that Taut commits to discharging 100% deterministically:
    let fragments: Vec<(&str, &str)> = vec![
        (
            "F1_intervals_and_octagons",
            r#"pub pure fn f(xs List[Int], i Int) Int requires 0 <= i && i < len(xs) { xs[i] }"#,
        ),
        (
            "F2_rref_linear_conservation",
            r#"pub record Bal { a Int, b Int, c Int, tot Int } where a >= 0 && b >= 0 && c >= 0 && a + b + c == tot
               impl Bal { pub fn mv(inout self, q Int where self > 0) { if q <= self.a { self.a -= q; self.b += q } } }"#,
        ),
        (
            "F3_fixed_width_bv_masking",
            r#"pub pure fn f(x Int, a UInt8, b UInt8) Int requires x >= 0 && x <= 1000 && a <= 120 && b <= 120 ensures result >= 0 && result <= 512 { let s UInt8 = a + b; (s.as!(Int)) + ((x & 255) >> 1) }"#,
        ),
        (
            "F4_euf_congruence",
            r#"pub pure fn h(z Int) Int { (z * 7 + 1) % 31 }
               pub pure fn f(a Int, b Int, c Int) Int requires a == b && b == c ensures h(a) == h(c) { h(a) }"#,
        ),
        (
            "F5_propositional_sat_rup",
            r#"pub pure fn f(a Bool, b Bool, c Bool) Bool requires (a || b) && (!a || c) && (!b || c) ensures result == true { c }"#,
        ),
        (
            "F6_recursive_decreases_lex",
            r#"pub pure fn ack(m Int, n Int) Int requires m >= 0 && n >= 0 decreases m, n ensures result >= 1 { if m == 0 { n + 1 } else if n == 0 { ack(m - 1, 1) } else { ack(m - 1, ack(m, n - 1)) } }"#,
        ),
        (
            "F7_layer3_lcf_bridge",
            r#"import std.proof
               pub proof fn add_zero(n Int) ensures n + 0 == n {
                   proof { intro n; induction n; refl; rewrite ih; refl }
               }
               pub proof fn add_succ(a Int, b Int) ensures a + succ(b) == succ(a + b) {
                   proof { intros a b; induction a; refl; rewrite ih; refl }
               }
               pub proof fn add_comm(a Int, b Int) ensures a + b == b + a {
                   proof { intros a b; induction a; rewrite add_zero; refl; rewrite ih; rewrite add_succ; refl }
               }
               pub fn f(x Int, y Int) Int requires x >= 0 && y >= 0 ensures result == y + x {
                   assert { add_comm(x, y); x + y == y + x }
                   x + y
               }"#,
        ),
        (
            "F8_concurrent_mutex_record_invariant",
            r#"pub record Counter { lo Int, hi Int } where lo <= hi
               pub fn f(m Mutex[Counter]) Int ensures result >= 0 {
                   var c = m.get()
                   c.lo += 1; c.hi += 1
                   m.set(c)
                   c.hi - c.lo
               }"#,
        ),
    ];

    for (name, src) in fragments {
        let rep = check_fresh(src);
        assert!(
            rep.diagnostics.is_empty(),
            "COMPLETENESS REGRESSION in decidable fragment `{}`: {:?}",
            name,
            rep.diagnostics
        );
    }
}

#[test]
fn pillar1b_stdlib_dual_kernel_cross_audit() {
    // Audits real stdlib modules (`std/math/math.taut` and `std/collections/algo.taut`) through
    // BOTH the Rust proof kernel (`verify_kernel_proof_bundle_dir`) AND the independent zero-dep
    // Python 3 proof kernel auditor (`scripts/audit_proof_kernel_independent.py`).
    let root = workspace_root();
    let py_exe = find_python_exe();
    let py_script = root.join("scripts/audit_proof_kernel_independent.py");

    let std_modules = [
        ("std_math", "std/math/math.taut"),
        ("std_collections_algo", "std/collections/algo.taut"),
    ];

    for (tag, rel_path) in std_modules {
        let path = root.join(rel_path);
        let prog = taut_pkg::load_package(&path, taut_pkg::LoadMode::Production)
            .unwrap_or_else(|e| panic!("failed to load package {}: {}", rel_path, e));
        let _ = taut_prove::smt::begin_proof_recording();
        let rep = check_program_with_options(&prog, true, true);
        let smt_certs = taut_prove::smt::end_proof_recording();
        assert!(
            rep.diagnostics.is_empty(),
            "stdlib module `{}` must verify with 0 diagnostics, got {:?}",
            rel_path,
            rep.diagnostics
        );

        let tmp_dir = std::env::temp_dir().join(format!("taut_meta_stdlib_audit_{}", tag));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("mkdir");
        for sc in &smt_certs {
            let prefix = &sc.sha256[..12.min(sc.sha256.len())];
            let fname = format!("vc_{:04}_{}.smt2", sc.index, prefix);
            std::fs::write(tmp_dir.join(fname), &sc.smtlib2).expect("write smt2");
        }
        let count = export_kernel_proof_bundle_with_witnesses(
            &tmp_dir,
            &rep.proofs,
            &smt_certs,
            &rep.kernel_witnesses,
        )
        .expect("export stdlib proof bundle");
        assert!(
            count >= 1,
            "expected >= 1 kernel proof certificate for `{}`, got {}",
            rel_path,
            count
        );

        let rust_audit = verify_kernel_proof_bundle_dir(&tmp_dir).expect("rust audit stdlib");
        assert!(
            rust_audit.ok,
            "Rust kernel audit failed on `{}`: {:?}",
            rel_path,
            rust_audit.failed
        );

        let py_out = Command::new(py_exe)
            .arg(&py_script)
            .arg(&tmp_dir)
            .output()
            .expect("run python independent auditor on stdlib");
        assert!(
            py_out.status.success(),
            "Python independent kernel audit failed on `{}`!\nstdout: {}\nstderr: {}",
            rel_path,
            String::from_utf8_lossy(&py_out.stdout),
            String::from_utf8_lossy(&py_out.stderr)
        );

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}

#[test]
fn pillar2b_cartesian_soundness_matrix_construct_x_invariant_with_mir_oracle() {
    // Systematic Cartesian-Product Soundness Matrix:
    //   Axis A (Surface Construct) × Axis B (Invariant Class)
    // Every cell is tested as BOTH:
    //   1. Sound instance -> MUST verify with 0 errors (and match MIR runtime oracle when pure/exec),
    //   2. Unsound instance -> MUST be rejected (0 escapes across all 20 cells!).
    let mut cells_checked = 0usize;

    // -------------------------------------------------------------------------
    // Matrix Slice 1: Refinement (`Pos = Int where self > 0`) × 10 Value/Container Constructs
    // -------------------------------------------------------------------------
    let refinement_matrix: Vec<(&str, &str, &str, Option<i64>)> = vec![
        (
            "refinement_x_let",
            "pub alias Pos = Int where self > 0\npub fn main() Int { let x Pos = 7; x }",
            "pub alias Pos = Int where self > 0\npub fn main() Int { let x Pos = -7; x }",
            Some(7),
        ),
        (
            "refinement_x_assign",
            "pub alias Pos = Int where self > 0\npub fn main() Int { var x Pos = 1; x = 9; x }",
            "pub alias Pos = Int where self > 0\npub fn main() Int { var x Pos = 1; x = 0; x }",
            Some(9),
        ),
        (
            "refinement_x_list_lit",
            "pub alias Pos = Int where self > 0\npub fn main() Int { let xs List[Pos] = [3, 4]; xs[0] + xs[1] }",
            "pub alias Pos = Int where self > 0\npub fn main() Int { let xs List[Pos] = [3, -4]; xs[0] }",
            Some(7),
        ),
        (
            "refinement_x_index_assign",
            "pub alias Pos = Int where self > 0\npub fn main() Int { var xs List[Pos] = [1, 2]; xs[1] = 8; xs[1] }",
            "pub alias Pos = Int where self > 0\npub fn main() Int { var xs List[Pos] = [1, 2]; xs[1] = -8; xs[1] }",
            Some(8),
        ),
        (
            "refinement_x_push",
            "pub alias Pos = Int where self > 0\npub fn main() Int { var xs List[Pos] = [2]; xs = push(xs, 6); xs[1] }",
            "pub alias Pos = Int where self > 0\npub fn main() Int { var xs List[Pos] = [2]; xs = push(xs, -6); xs[0] }",
            Some(6),
        ),
        (
            "refinement_x_method_push",
            "pub alias Pos = Int where self > 0\npub fn main() Int { var xs List[Pos] = [2]; xs.push(6); xs[1] }",
            "pub alias Pos = Int where self > 0\npub fn main() Int { var xs List[Pos] = [2]; xs.push(-6); xs[0] }",
            Some(6),
        ),
        (
            "refinement_x_option_some",
            "pub alias Pos = Int where self > 0\npub fn make(k Int where self > 0) Option[Pos] { Some(k) }\npub fn main() Int { match make(5) { Some(v) => v, None => 0 } }",
            "pub alias Pos = Int where self > 0\npub fn make() Option[Pos] { Some(-5) }",
            Some(5),
        ),
        (
            "refinement_x_result_ok",
            "pub alias Pos = Int where self > 0\npub fn make(k Int where self > 0) Result[Pos, Int] { Ok(k) }\npub fn main() Int { match make(11) { Ok(v) => v, Err(e) => e } }",
            "pub alias Pos = Int where self > 0\npub fn make() Result[Pos, Int] { Ok(0) }",
            Some(11),
        ),
        (
            "refinement_x_result_err",
            "pub alias Pos = Int where self > 0\npub fn make(k Int where self > 0) Result[Int, Pos] { Err(k) }\npub fn main() Int { match make(12) { Ok(v) => v, Err(e) => e } }",
            "pub alias Pos = Int where self > 0\npub fn make() Result[Int, Pos] { Err(-12) }",
            Some(12),
        ),
        (
            "refinement_x_tuple",
            "pub alias Pos = Int where self > 0\npub fn main() Int { let t (Pos, Pos) = (4, 5); t.0 + t.1 }",
            "pub alias Pos = Int where self > 0\npub fn main() Int { let t (Pos, Pos) = (4, -5); t.0 }",
            Some(9),
        ),
        (
            "refinement_x_if_branch",
            "pub alias Pos = Int where self > 0\npub fn pick(b Bool) Option[Pos] { if b { Some(2) } else { Some(3) } }\npub fn main() Int { match pick(true) { Some(v) => v, None => 0 } }",
            "pub alias Pos = Int where self > 0\npub fn pick(b Bool) Option[Pos] { if b { Some(2) } else { Some(-3) } }",
            Some(2),
        ),
    ];

    for (cell, ok_src, bad_src, expected_mir) in refinement_matrix {
        let prog = parse(ok_src).unwrap_or_else(|e| panic!("parse failed `{}`: {}", cell, e));
        let rep = check_program_with_options(&prog, true, true);
        assert!(
            rep.diagnostics.is_empty(),
            "MATRIX SOUND CELL `{}` rejected: {:?}",
            cell,
            rep.diagnostics
        );
        if let Some(exp) = expected_mir {
            let mir = lower_program_to_mir(&prog);
            assert_eq!(
                eval_mir_fn(&mir, "main", &[]).expect("mir eval"),
                MirValue::Int(exp),
                "MIR runtime oracle mismatch in matrix cell `{}`",
                cell
            );
        }
        let rep_bad = check_fresh(bad_src);
        assert!(
            !rep_bad.diagnostics.is_empty(),
            "MATRIX UNSOUND ESCAPE in cell `{}`!",
            cell
        );
        cells_checked += 1;
    }

    // -------------------------------------------------------------------------
    // Matrix Slice 2: `record.where` × 6 Unsealed Escape Sinks
    // -------------------------------------------------------------------------
    let header = r#"
pub record PairSum {
    a   Int
    b   Int
    sum Int
} where a >= 0 && b >= 0 && a + b == sum

pub pure fn read_zero(p PairSum) Int ensures result == 0 { p.a + p.b - p.sum }
impl PairSum {
    pub pure fn check(self) Int ensures result == 0 { self.a + self.b - self.sum }
}
"#;
    let escape_matrix: Vec<(&str, &str, &str)> = vec![
        (
            "record_where_x_return",
            "pub fn f(x PairSum) PairSum { var s = x; s.a += 1; s.sum += 1; return s; s }",
            "pub fn f(x PairSum) PairSum { var s = x; s.a += 1; return s; s }",
        ),
        (
            "record_where_x_by_value_call",
            "pub fn f(x PairSum) Int { var s = x; var r = 0; s.a += 1; s.sum += 1; r = read_zero(s); r }",
            "pub fn f(x PairSum) Int { var s = x; var r = 0; s.a += 1; r = read_zero(s); s.sum += 1; r }",
        ),
        (
            "record_where_x_method_recv",
            "impl PairSum { pub fn m(inout self) Int { self.a += 1; self.sum += 1; self.check() } }",
            "impl PairSum { pub fn m(inout self) Int { self.a += 1; let r = self.check(); self.sum += 1; r } }",
        ),
        (
            "record_where_x_channel_send",
            "pub fn f(x PairSum, ch Channel[PairSum]) { var s = x; s.a += 1; s.sum += 1; ch.send(s) }",
            "pub fn f(x PairSum, ch Channel[PairSum]) { var s = x; s.a += 1; ch.send(s); s.sum += 1 }",
        ),
        (
            "record_where_x_let_copy",
            "pub fn f(x PairSum) Int { var s = x; var r = 0; s.a += 1; s.sum += 1; let c = s; r = c.a; r }",
            "pub fn f(x PairSum) Int { var s = x; var r = 0; s.a += 1; let c = s; r = c.a; s.sum += 1; r }",
        ),
        (
            "record_where_x_list_pack",
            "pub fn f(x PairSum) Int { var s = x; var r = 0; s.a += 1; s.sum += 1; let xs = [s]; r = len(xs); r }",
            "pub fn f(x PairSum) Int { var s = x; var r = 0; s.a += 1; let xs = [s]; r = len(xs); s.sum += 1; r }",
        ),
    ];

    for (cell, ok_body, bad_body) in escape_matrix {
        let ok_src = format!("{}\n{}", header, ok_body);
        let bad_src = format!("{}\n{}", header, bad_body);
        let r_ok = check_fresh(&ok_src);
        assert!(
            r_ok.diagnostics.is_empty(),
            "MATRIX SOUND CELL `{}` rejected: {:?}",
            cell,
            r_ok.diagnostics
        );
        let r_bad = check_fresh(&bad_src);
        assert!(
            !r_bad.diagnostics.is_empty(),
            "MATRIX UNSOUND ESCAPE in cell `{}`!",
            cell
        );
        cells_checked += 1;
    }

    // -------------------------------------------------------------------------
    // Matrix Slice 3: Termination (`Tot`/`Div`) × 4 Proof/Erasure Contexts
    // -------------------------------------------------------------------------
    let term_header = r#"
pub pure fn total_id(n Int) Int requires n >= 0 decreases n ensures result == n {
    if n == 0 { 0 } else { 1 + total_id(n - 1) }
}
pub pure fn partial_div() Int ensures result < 0 {
    var x = 0
    while x >= 0 invariant x >= 0 { x = 0 }
    x
}
"#;
    let term_matrix: Vec<(&str, &str, &str)> = vec![
        (
            "termination_x_ghost_fn",
            "pub ghost pure fn g(n Int) requires n >= 0 ensures total_id(n) == n { discard total_id(n) }",
            "pub ghost pure fn g() ensures partial_div() < 0 { discard partial_div() }",
        ),
        (
            "termination_x_ghost_block",
            "pub fn f(n Int) Int requires n >= 0 { ghost { discard total_id(n) }; n }",
            "pub fn f() Int ensures result == 1 { ghost { let v = partial_div(); assert v < 0 }; 0 }",
        ),
        (
            "termination_x_assert_block",
            "pub fn f(n Int) Int requires n >= 0 { assert { let t = total_id(n); t == n }; n }",
            "pub fn f() Int ensures result == 1 { assert { let v = partial_div(); v < 0 }; 0 }",
        ),
        (
            "termination_x_assert_by",
            "pub fn f(n Int) Int requires n >= 0 { let t = total_id(n); assert t == n by { discard total_id(n) }; n }",
            "pub fn f() Int ensures result == 1 { assert 1 == 2 by { discard partial_div() }; 0 }",
        ),
    ];

    for (cell, ok_body, bad_body) in term_matrix {
        let ok_src = format!("{}\n{}", term_header, ok_body);
        let bad_src = format!("{}\n{}", term_header, bad_body);
        let r_ok = check_fresh(&ok_src);
        assert!(
            r_ok.diagnostics.is_empty(),
            "MATRIX SOUND CELL `{}` rejected: {:?}",
            cell,
            r_ok.diagnostics
        );
        let r_bad = check_fresh(&bad_src);
        assert!(
            r_bad.diagnostics.iter().any(|d| d.code == "E0433"),
            "MATRIX UNSOUND ESCAPE in cell `{}` (expected E0433), got {:?}",
            cell,
            r_bad.diagnostics
        );
        cells_checked += 1;
    }

    // -------------------------------------------------------------------------
    // Matrix Slice 4: `linear record` × 5 Control-Flow Constructs
    // -------------------------------------------------------------------------
    let lin_header = r#"
@linear pub record Lease { id Int }
impl Lease {
    pub fn open(id Int) Lease { Lease { id } }
    pub fn release(self) Int { self.id }
}
"#;
    let linear_matrix: Vec<(&str, &str, &str)> = vec![
        (
            "linear_x_if_else",
            "pub fn f(b Bool) Int { let l = Lease.open(1); if b { l.release() } else { l.release() } }",
            "pub fn f(b Bool) Int { let l = Lease.open(1); if b { l.release() } else { 0 } }",
        ),
        (
            "linear_x_short_circuit",
            "pub fn f(b Bool) Int { let l = Lease.open(2); let v = l.release(); if b && (v > 0) { v } else { 0 } }",
            "pub fn f(b Bool) Bool { let l = Lease.open(2); b && (l.release() > 0) }",
        ),
        (
            "linear_x_match_arms",
            "pub fn f(k Int) Int { let l = Lease.open(3); match k { 0 => l.release(), _ => l.release() } }",
            "pub fn f(k Int) Int { let l = Lease.open(3); match k { 0 => l.release(), _ => 0 } }",
        ),
        (
            "linear_x_early_return",
            "pub fn f(b Bool) Int { let l = Lease.open(4); if b { return l.release() }; l.release() }",
            "pub fn f(b Bool) Int { let l = Lease.open(4); if b { return 0 }; l.release() }",
        ),
        (
            "linear_x_double_consume",
            "pub fn f() Int { let l = Lease.open(5); l.release() }",
            "pub fn f() Int { let l = Lease.open(5); l.release() + l.release() }",
        ),
    ];
    for (cell, ok_body, bad_body) in linear_matrix {
        let r_ok = check_fresh(&format!("{}\n{}", lin_header, ok_body));
        assert!(
            r_ok.diagnostics.is_empty(),
            "MATRIX SOUND CELL `{}` rejected: {:?}",
            cell,
            r_ok.diagnostics
        );
        let r_bad = check_fresh(&format!("{}\n{}", lin_header, bad_body));
        assert!(
            !r_bad.diagnostics.is_empty(),
            "MATRIX UNSOUND ESCAPE in cell `{}`!",
            cell
        );
        cells_checked += 1;
    }

    // -------------------------------------------------------------------------
    // Matrix Slice 5: Closures, Concurrency (`Mutex`/`Channel`), Liskov `impl`, Recursive `decreases` (10 cells)
    // -------------------------------------------------------------------------
    let extra_matrix: Vec<(&str, &str, &str)> = vec![
        (
            "closure_x_refinement_param",
            "pub alias Pos = Int where self > 0\npub fn f(k Pos) Int { let g = |x Pos| x + k; g(3) }",
            "pub alias Pos = Int where self > 0\npub fn f(k Pos) Int { let g = |x Pos| x + k; g(-3) }",
        ),
        (
            "closure_x_spawn_send",
            "pub fn f(n Int) Int { let h = thread_spawn(|| n + 1); thread_join(h) }",
            "pub fn f() Int { var x = 1; let h = thread_spawn(|| { x = 2; x }); thread_join(h) }",
        ),
        (
            "closure_x_outer_mutation_invalidates_stale_fact",
            "pub fn f() Int ensures result >= 0 { var x = 1; let bump = || { x += 1 }; bump(); if x >= 0 { x } else { 0 } }",
            "pub fn f() Int ensures result == 1 { var x = 1; let bump = || { x += 1 }; bump(); x }",
        ),
        (
            "mutex_x_record_where",
            "pub record Bal { a Int, b Int, tot Int } where a >= 0 && b >= 0 && a + b == tot\npub fn f(m Mutex[Bal]) { var s = m.get(); if s.a > 0 { s.a -= 1; s.b += 1 }; m.set(s) }",
            "pub record Bal { a Int, b Int, tot Int } where a >= 0 && b >= 0 && a + b == tot\npub fn f(m Mutex[Bal]) { var s = m.get(); if s.a > 0 { s.a -= 1; m.set(s); s.b += 1 } }",
        ),
        (
            "channel_x_refinement",
            "pub alias Pos = Int where self > 0\npub fn f(ch Channel[Pos]) { ch.send(5) }",
            "pub alias Pos = Int where self > 0\npub fn f(ch Channel[Pos]) { ch.send(-5) }",
        ),
        (
            "liskov_x_precondition",
            "pub trait Calc { pure fn run(self, x Int) Int requires x >= 10 }\npub record Impl { k Int }\nimpl Calc for Impl { pure fn run(self, x Int) Int requires x >= 0 { x + self.k } }",
            "pub trait Calc { pure fn run(self, x Int) Int requires x >= 0 }\npub record Impl { k Int }\nimpl Calc for Impl { pure fn run(self, x Int) Int requires x >= 10 { x + self.k } }",
        ),
        (
            "liskov_x_postcondition",
            "pub trait Calc { pure fn run(self, x Int) Int requires x >= 0 ensures result >= x }\npub record Impl { k Int where self >= 0 }\nimpl Calc for Impl { pure fn run(self, x Int) Int requires x >= 0 ensures result >= x { x + self.k } }",
            "pub trait Calc { pure fn run(self, x Int) Int requires x >= 0 ensures result >= x }\npub record Impl { k Int }\nimpl Calc for Impl { pure fn run(self, x Int) Int requires x >= 0 { x - 1 } }",
        ),
        (
            "liskov_x_param_refinement",
            "pub alias Pos = Int where self > 0\npub trait Calc { pure fn run(self, x Pos) Int }\npub record Impl { k Int }\nimpl Calc for Impl { pure fn run(self, x Int) Int { x + self.k } }",
            "pub alias Pos = Int where self > 0\npub trait Calc { pure fn run(self, x Int) Int }\npub record Impl { k Int }\nimpl Calc for Impl { pure fn run(self, x Pos) Int { x + self.k } }",
        ),
        (
            "decreases_x_lexicographic",
            "pub pure fn ack2(m Int, n Int) Int requires m >= 0 && n >= 0 decreases m, n ensures result >= 1 { if m == 0 { n + 1 } else if n == 0 { ack2(m - 1, 1) } else { ack2(m - 1, ack2(m, n - 1)) } }",
            "pub pure fn ack2(m Int, n Int) Int requires m >= 0 && n >= 0 decreases m, n ensures result >= 1 { if m == 0 { n + 1 } else { ack2(m, n + 1) } }",
        ),
        (
            "decreases_x_mutual_recursion",
            "pub pure fn is_ev(n Int) Bool requires n >= 0 decreases n { if n == 0 { true } else { is_od(n - 1) } }\npub pure fn is_od(n Int) Bool requires n >= 0 decreases n { if n == 0 { false } else { is_ev(n - 1) } }",
            "pub pure fn is_ev(n Int) Bool requires n >= 0 decreases n { if n == 0 { true } else { is_od(n) } }\npub pure fn is_od(n Int) Bool requires n >= 0 decreases n { if n == 0 { false } else { is_ev(n) } }",
        ),
        (
            "signed_shr_x_arithmetic_semantics",
            "pub pure fn shr_neg(x Int) Int requires x == -16 ensures result == -4 { x >> 2 }",
            "pub pure fn shr_neg(x Int) Int requires x == -16 ensures result >= 0 { x >> 2 }",
        ),
        (
            "shift_x_oob_upper_64",
            "pub pure fn shl_ok(x Int) Int { x << 63 }",
            "pub pure fn shl_bad(x Int) Int { x << 64 }",
        ),
        (
            "shift_x_oob_negative",
            "pub pure fn shr_ok(x Int) Int { x >> 0 }",
            "pub pure fn shr_bad(x Int) Int { x >> -1 }",
        ),
        (
            "signed_div_x_i64_min_neg1",
            "pub pure fn div_ok(x Int) Int requires x == -100 ensures result == 100 { x / -1 }",
            "pub pure fn div_bad() Int { let m = -9223372036854775808; m / -1 }",
        ),
        (
            "signed_neg_x_i64_min",
            "pub pure fn neg_ok(x Int) Int requires x > -9223372036854775808 { -x }",
            "pub pure fn neg_bad() Int { let m = -9223372036854775808; -m }",
        ),
    ];
    for (cell, ok_src, bad_src) in extra_matrix {
        let r_ok = check_fresh(ok_src);
        assert!(
            r_ok.diagnostics.is_empty(),
            "MATRIX SOUND CELL `{}` rejected: {:?}",
            cell,
            r_ok.diagnostics
        );
        let r_bad = check_fresh(bad_src);
        assert!(
            !r_bad.diagnostics.is_empty(),
            "MATRIX UNSOUND ESCAPE in cell `{}`!",
            cell
        );
        cells_checked += 1;
    }

    // Cell 42: Mathematical Ghost Int vs Runtime 64-bit Int reconciliation (`@verify.checkfree`):
    // - `ghost pure fn` MUST stay unbounded mathematical Z (zero overflow errors!)
    // - Bounded runtime `@verify.checkfree fn` MUST pass with zero residual traps
    // - Unbounded runtime `@verify.checkfree fn` (`x + 1` on arbitrary `Int`) MUST be rejected with `E0622`!
    let ghost_and_bounded_ok = parse(
        r#"
import std.verify

pub ghost pure fn lemma_unbounded_poly(a Int, b Int)
ensures (a + b) * (a + b) == a * a + 2 * a * b + b * b
{}

@verify.checkfree
pub pure fn inc_bounded(x Int where self >= -1000 && self <= 1000) Int
ensures result == x + 1
{
    x + 1
}
"#,
    )
    .expect("parse cell 42 ok");
    let rep_strict_ok = taut_verify::check_program(&ghost_and_bounded_ok);
    assert!(
        rep_strict_ok.diagnostics.is_empty(),
        "ghost mathematical Z + bounded runtime @verify.checkfree fn must pass: {:?}",
        rep_strict_ok.diagnostics
    );
    let unbounded_runtime_bad = parse(
        r#"
import std.verify

@verify.checkfree
pub pure fn inc_unbounded(x Int) Int
ensures result > x
{
    x + 1
}
"#,
    )
    .expect("parse cell 42 bad");
    let rep_strict_bad = taut_verify::check_program(&unbounded_runtime_bad);
    assert!(
        rep_strict_bad.diagnostics.iter().any(|d| d.code == "E0622"),
        "unbounded runtime `x + 1` MUST be rejected with E0622 under @verify.checkfree, got: {:?}",
        rep_strict_bad.diagnostics
    );
    cells_checked += 1;

    assert_eq!(cells_checked, 42, "expected all 42 Cartesian matrix cells verified");
}

#[test]
fn pillar1d_honest_kernel_certification_zero_placeholders() {
    // Verifies that `kernel_proofs.json` NEVER fabricates dummy placeholder witnesses for unbacked
    // `ProofTier::L0Fast` obligations and transparently reports real certified vs uncertified counts.
    let root = workspace_root();
    let math_path = root.join("std/math/math.taut");
    let prog = taut_pkg::load_package(&math_path, taut_pkg::LoadMode::Production)
        .expect("load std/math/math.taut");
    taut_verify::begin_proof_recording();
    let rep = taut_verify::check_program(&prog);
    let smt_certs = taut_verify::end_proof_recording();
    assert!(rep.ok, "std/math/math.taut failed check: {:?}", rep.diagnostics);

    let bundle = taut_verify::build_kernel_proof_bundle_with_witnesses(
        &rep.proofs,
        &smt_certs,
        &rep.kernel_witnesses,
    );
    assert!(
        bundle.certified_l0_obligations > 0,
        "expected genuine kernel-verified L0 witnesses on std/math/math.taut"
    );
    assert_eq!(
        bundle.certified_l0_obligations + bundle.auxiliary_l0_witnesses + bundle.smt_obligations,
        bundle.count,
        "bundle.count MUST equal real certified_l0 + auxiliary_l0_witnesses + smt_obligations (zero dummy certs!)"
    );
    assert_eq!(
        bundle.uncertified_l0_obligations,
        bundle.total_l0_obligations.saturating_sub(bundle.certified_l0_obligations)
    );
    for cert in &bundle.certificates {
        assert_ne!(
            cert.tier, "L0-Kernel",
            "no unbacked placeholder `L0-Kernel` cert allowed; got {:?}",
            cert
        );
    }

    // Passing empty witnesses MUST yield 0 certificates even with non-empty L0Fast records!
    let unbacked = taut_verify::build_kernel_proof_bundle(&rep.proofs, &[]);
    assert_eq!(unbacked.count, 0);
    assert_eq!(unbacked.certified_l0_obligations, 0);
    assert_eq!(unbacked.primary_l0_matched, 0);
    assert_eq!(unbacked.uncertified_l0_obligations, unbacked.total_l0_obligations);

    // Regression gate: genuine zero-placeholder 1-to-1 primary L0 certification MUST be >= 95%
    // across std/math, std/collections/algo, and packages/taut-math-proofs/proof_kernel_ref.
    for rel in [
        "std/math/math.taut",
        "std/collections/algo.taut",
        "packages/taut-math-proofs/proof_kernel_ref.taut",
    ] {
        let p = root.join(rel);
        let pr = taut_pkg::load_package(&p, taut_pkg::LoadMode::Production)
            .unwrap_or_else(|e| panic!("load {}: {}", rel, e));
        taut_verify::begin_proof_recording();
        let r = taut_verify::check_program(&pr);
        let sc = taut_verify::end_proof_recording();
        assert!(r.ok, "{} failed check: {:?}", rel, r.diagnostics);
        let b = taut_verify::build_kernel_proof_bundle_with_witnesses(
            &r.proofs,
            &sc,
            &r.kernel_witnesses,
        );
        assert!(
            b.primary_l0_matched <= b.total_l0_obligations,
            "1-to-1 matched count cannot exceed total L0 obligations on {}",
            rel
        );
        let pct = (b.primary_l0_matched as f64) * 100.0 / (b.total_l0_obligations.max(1) as f64);
        assert!(
            pct >= 95.0,
            "{} true 1-to-1 primary L0 certification dropped below 95%: {}/{} ({:.1}%)",
            rel,
            b.primary_l0_matched,
            b.total_l0_obligations,
            pct
        );
    }
}

#[test]
fn pillar2c_ast_vs_mir_differential_verification_on_stdlib_and_corpus() {
    // Runs independent AST Verifier vs MIR CFG Verifier (M3+M4+M5) differential audit across:
    //   1. Real stdlib & math proof modules (`std/math`, `std/collections/algo`, `proof_kernel_ref.taut`)
    //   2. Sound + unsound differential corpus covering refinements, List[Pos], Option[Pos],
    //      Result[Pos, Int], records with `where`, Float NaN, and loops.
    // Zero `ast_accepted_mir_refuted` divergences permitted!
    let root = workspace_root();
    for rel in [
        "std/math/math.taut",
        "std/collections/algo.taut",
        "packages/taut-math-proofs/proof_kernel_ref.taut",
    ] {
        let path = root.join(rel);
        let prog = taut_pkg::load_package(&path, taut_pkg::LoadMode::Production)
            .unwrap_or_else(|e| panic!("failed to load `{}`: {}", rel, e));
        let diff = taut_verify::audit_ast_mir_differential(&prog);
        assert!(
            diff.sound_agreement && diff.ast_ok && diff.mir_ok,
            "AST↔MIR differential audit failed on `{}`: {:?}",
            rel,
            diff
        );
    }

    // Dual-refutation corpus: EVERY unsound case MUST be rejected independently by BOTH AST AND MIR!
    let dual_refute_cases: Vec<(&str, &str)> = vec![
        (
            "diff_bad_list_index_write_refinement",
            r#"
pub alias Pos = Int where self > 0
pub fn bad_write() List[Pos] {
    var xs List[Pos] = [1, 2]
    xs[0] = -5
    xs
}
"#,
        ),
        (
            "diff_bad_list_literal_refinement",
            r#"
pub alias Pos = Int where self > 0
pub fn bad_lit() List[Pos] {
    let xs List[Pos] = [1, -5]
    xs
}
"#,
        ),
        (
            "diff_bad_option_some_refinement",
            r#"
pub alias Pos = Int where self > 0
pub pure fn bad_some() Option[Pos] {
    Some(-5)
}
"#,
        ),
        (
            "diff_bad_result_ok_refinement",
            r#"
pub alias Pos = Int where self > 0
pub pure fn bad_ok() Result[Pos, Int] {
    Ok(0)
}
"#,
        ),
        (
            "diff_bad_record_where_ctor",
            r#"
pub record Ordered {
    lo Int
    hi Int
} where lo <= hi
pub pure fn bad_ord(x Int) Ordered {
    Ordered { lo = x + 2, hi = x }
}
"#,
        ),
        (
            "diff_bad_while_postcondition",
            r#"
pub pure fn bad_loop(n Int) Int
    requires n >= 0 && n <= 100
    ensures result == n + 1
{
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        decreases n - i
    {
        i += 1
    }
    i
}
"#,
        ),
    ];

    for (name, src) in dual_refute_cases {
        let prog = parse(src).unwrap_or_else(|e| panic!("parse failed `{}`: {}", name, e));
        let diff = taut_verify::audit_ast_mir_differential(&prog);
        assert!(
            diff.sound_agreement && !diff.ast_ok && !diff.mir_ok,
            "expected BOTH AST and MIR verifiers to independently refute `{}`: {:?}",
            name,
            diff
        );
    }

    // Sound agreement corpus: BOTH AST and MIR prove cleanly!
    let dual_prove_cases: Vec<(&str, &str)> = vec![
        (
            "diff_ok_list_index_write_refinement",
            r#"
pub alias Pos = Int where self > 0
pub fn ok_write(k Int where self > 0 && self < 1000) List[Pos] {
    var xs List[Pos] = [1, 2]
    xs[0] = k + 1
    xs
}
"#,
        ),
        (
            "diff_ok_option_some_refinement",
            r#"
pub alias Pos = Int where self > 0
pub pure fn ok_some(k Int where self > 0) Option[Pos] {
    Some(k)
}
"#,
        ),
        (
            "diff_ok_result_ok_refinement",
            r#"
pub alias Pos = Int where self > 0
pub pure fn ok_res(k Int where self > 0) Result[Pos, Int] {
    Ok(k)
}
"#,
        ),
        (
            "diff_ok_record_where",
            r#"
pub record Ordered {
    lo Int
    hi Int
} where lo <= hi
pub pure fn ok_ord(x Int where self >= -1000 && self <= 1000) Ordered {
    Ordered { lo = x, hi = x + 2 }
}
"#,
        ),
    ];
    for (name, src) in dual_prove_cases {
        let prog = parse(src).unwrap_or_else(|e| panic!("parse failed `{}`: {}", name, e));
        let diff = taut_verify::audit_ast_mir_differential(&prog);
        assert!(
            diff.sound_agreement && diff.ast_ok && diff.mir_ok && diff.mir_summary.mir_proved >= 1,
            "expected BOTH AST and MIR verifiers to prove `{}`: {:?}",
            name,
            diff
        );
    }
}

/// Evaluates a real `KernelRule` certificate using the Self-Hosted Verified Pure-Taut Proof Kernel
/// (`packages/taut-math-proofs/proof_kernel_ref.taut`) via `eval_mir_fn`.
fn eval_rule_with_self_hosted_taut_kernel(
    pkr_mir: &taut_mir::MirProgram,
    rule: &KernelRule,
) -> Option<bool> {
    use std::collections::BTreeMap;
    use taut_prove::proof_kernel::KernelBvOp;

    match rule {
        KernelRule::FarkasUnsat {
            constraints,
            multipliers,
        } => {
            let mut vars: Vec<String> = Vec::new();
            for c in constraints {
                for (v, _) in &c.terms {
                    if !vars.contains(v) {
                        vars.push(v.clone());
                    }
                }
            }
            let n_vars = vars.len() as i64;
            let n_rows = constraints.len() as i64;
            let mut flat = Vec::with_capacity(constraints.len() * vars.len());
            let mut rhss = Vec::with_capacity(constraints.len());
            for c in constraints {
                rhss.push(MirValue::Int(c.rhs));
                for v in &vars {
                    let coeff = c
                        .terms
                        .iter()
                        .filter(|(k, _)| k == v)
                        .map(|(_, a)| *a)
                        .sum::<i64>();
                    flat.push(MirValue::Int(coeff));
                }
            }
            let lams: Vec<MirValue> = multipliers.iter().map(|&m| MirValue::Int(m)).collect();
            let res = eval_mir_fn(
                pkr_mir,
                "check_farkas_matrix_unsat",
                &[
                    MirValue::Int(n_vars),
                    MirValue::Int(n_rows),
                    MirValue::List(flat),
                    MirValue::List(rhss),
                    MirValue::List(lams),
                ],
            )
            .expect("eval check_farkas_matrix_unsat");
            Some(res == MirValue::Bool(true))
        }
        KernelRule::BvBoundsUnsat {
            bits,
            signed,
            op,
            a_lo,
            a_hi,
            b_lo,
            b_hi,
            out_lo,
            out_hi,
            require_no_wrap,
            forbid_lo,
            forbid_hi,
            a_mask,
            b_mask,
        } => {
            if a_mask.is_some() || b_mask.is_some() {
                return None;
            }
            let op_code: i64 = match op {
                KernelBvOp::Add => 0,
                KernelBvOp::Sub => 1,
                KernelBvOp::Mul => 2,
                KernelBvOp::BitAnd => 3,
                KernelBvOp::Shr => 4,
                KernelBvOp::Shl => 6,
                KernelBvOp::Sext => 7,
                _ => return None,
            };
            let (w_lo, w_hi): (i64, i64) = match (*bits, *signed) {
                (8, false) => (0, 255),
                (8, true) => (-128, 127),
                (16, false) => (0, 65535),
                (16, true) => (-32768, 32767),
                (32, false) => (0, u32::MAX as i64),
                (32, true) => (i32::MIN as i64, i32::MAX as i64),
                (64, true) => (i64::MIN, i64::MAX),
                (64, false) => (0, i64::MAX),
                _ => return None,
            };
            let has_forbid = forbid_lo.is_some() && forbid_hi.is_some();
            let flo = forbid_lo.unwrap_or(0) as i64;
            let fhi = forbid_hi.unwrap_or(0) as i64;
            let res = eval_mir_fn(
                pkr_mir,
                "check_bv_bounds_unsat",
                &[
                    MirValue::Int(op_code),
                    MirValue::Int(w_lo),
                    MirValue::Int(w_hi),
                    MirValue::Int(*a_lo as i64),
                    MirValue::Int(*a_hi as i64),
                    MirValue::Int(*b_lo as i64),
                    MirValue::Int(*b_hi as i64),
                    MirValue::Int(*out_lo as i64),
                    MirValue::Int(*out_hi as i64),
                    MirValue::Bool(*require_no_wrap),
                    MirValue::Bool(has_forbid),
                    MirValue::Int(flo),
                    MirValue::Int(fhi),
                ],
            )
            .expect("eval check_bv_bounds_unsat");
            Some(res == MirValue::Bool(true))
        }
        KernelRule::EufUnsat { equalities, diseq } => {
            // Intern ground terms `f(a)` / `f(a, b)` / atoms into flat node arrays for pure-Taut EUF checker.
            let mut term_ids: BTreeMap<String, i64> = BTreeMap::new();
            let mut func_map: BTreeMap<String, i64> = BTreeMap::new();
            let mut func_ids: Vec<i64> = Vec::new();
            let mut arg1s: Vec<i64> = Vec::new();
            let mut arg2s: Vec<i64> = Vec::new();

            fn intern_term(
                raw: &str,
                term_ids: &mut BTreeMap<String, i64>,
                func_map: &mut BTreeMap<String, i64>,
                func_ids: &mut Vec<i64>,
                arg1s: &mut Vec<i64>,
                arg2s: &mut Vec<i64>,
            ) -> i64 {
                let t = raw.trim();
                if let Some(&id) = term_ids.get(t) {
                    return id;
                }
                if let (Some(lp), Some(rp)) = (t.find('('), t.rfind(')')) {
                    if rp > lp && rp == t.len() - 1 {
                        let fname = t[..lp].trim().to_string();
                        let inner = &t[lp + 1..rp];
                        let mut parts: Vec<String> = Vec::new();
                        let mut depth = 0i32;
                        let mut start = 0usize;
                        for (idx, ch) in inner.char_indices() {
                            match ch {
                                '(' => depth += 1,
                                ')' => depth -= 1,
                                ',' if depth == 0 => {
                                    parts.push(inner[start..idx].trim().to_string());
                                    start = idx + 1;
                                }
                                _ => {}
                            }
                        }
                        if start < inner.len() {
                            parts.push(inner[start..].trim().to_string());
                        }
                        if parts.len() == 1 || parts.len() == 2 {
                            let a1 = intern_term(&parts[0], term_ids, func_map, func_ids, arg1s, arg2s);
                            let a2 = if parts.len() == 2 {
                                intern_term(&parts[1], term_ids, func_map, func_ids, arg1s, arg2s)
                            } else {
                                -1
                            };
                            let next_fid = func_map.len() as i64;
                            let fid = *func_map.entry(fname).or_insert(next_fid);
                            let nid = func_ids.len() as i64;
                            func_ids.push(fid);
                            arg1s.push(a1);
                            arg2s.push(a2);
                            term_ids.insert(t.to_string(), nid);
                            return nid;
                        }
                    }
                }
                let nid = func_ids.len() as i64;
                func_ids.push(-1);
                arg1s.push(-1);
                arg2s.push(-1);
                term_ids.insert(t.to_string(), nid);
                nid
            }

            let mut eq_l = Vec::with_capacity(equalities.len());
            let mut eq_r = Vec::with_capacity(equalities.len());
            for (l, r) in equalities {
                eq_l.push(MirValue::Int(intern_term(
                    l,
                    &mut term_ids,
                    &mut func_map,
                    &mut func_ids,
                    &mut arg1s,
                    &mut arg2s,
                )));
                eq_r.push(MirValue::Int(intern_term(
                    r,
                    &mut term_ids,
                    &mut func_map,
                    &mut func_ids,
                    &mut arg1s,
                    &mut arg2s,
                )));
            }
            let dl = intern_term(
                &diseq.0,
                &mut term_ids,
                &mut func_map,
                &mut func_ids,
                &mut arg1s,
                &mut arg2s,
            );
            let dr = intern_term(
                &diseq.1,
                &mut term_ids,
                &mut func_map,
                &mut func_ids,
                &mut arg1s,
                &mut arg2s,
            );
            let n_nodes = func_ids.len() as i64;
            let res = eval_mir_fn(
                pkr_mir,
                "check_euf_congruence_unsat",
                &[
                    MirValue::Int(n_nodes),
                    MirValue::List(func_ids.into_iter().map(MirValue::Int).collect()),
                    MirValue::List(arg1s.into_iter().map(MirValue::Int).collect()),
                    MirValue::List(arg2s.into_iter().map(MirValue::Int).collect()),
                    MirValue::List(eq_l),
                    MirValue::List(eq_r),
                    MirValue::Int(dl),
                    MirValue::Int(dr),
                ],
            )
            .expect("eval check_euf_congruence_unsat");
            Some(res == MirValue::Bool(true))
        }
        KernelRule::ResolutionUnsat { clauses, rup_lemmas } => {
            let mut max_var = 1i64;
            let mut cl_data = Vec::new();
            let mut cl_offs = Vec::new();
            let mut cl_lens = Vec::new();
            for cl in clauses.iter().chain(rup_lemmas.iter()) {
                cl_offs.push(MirValue::Int(cl_data.len() as i64));
                cl_lens.push(MirValue::Int(cl.len() as i64));
                for &lit in cl {
                    let av = (lit as i64).abs();
                    if av > max_var {
                        max_var = av;
                    }
                    cl_data.push(MirValue::Int(lit as i64));
                }
            }
            let res = eval_mir_fn(
                pkr_mir,
                "check_rup_refutation",
                &[
                    MirValue::Int(max_var),
                    MirValue::List(cl_data),
                    MirValue::List(cl_offs),
                    MirValue::List(cl_lens),
                    MirValue::Int(clauses.len() as i64),
                ],
            )
            .expect("eval check_rup_refutation");
            Some(res == MirValue::Bool(true))
        }
        _ => None,
    }
}

#[test]
fn pillar1c_three_way_independent_kernel_audit_rust_python_and_self_hosted_taut() {
    // 3-Way Independent Proof Kernel Cross-Audit across ALL 4 solver-free theories:
    //   1. Rust Kernel (`verify_kernel_proof_bundle_dir`)
    //   2. Zero-dep Python 3 Kernel (`scripts/audit_proof_kernel_independent.py`)
    //   3. Self-Hosted Verified Pure-Taut Kernel (`packages/taut-math-proofs/proof_kernel_ref.taut`)
    // PLUS tamper injection across ALL 4 theories proving ALL 3 kernels reject every forgery!
    let root = workspace_root();
    let pkr_path = root.join("packages/taut-math-proofs/proof_kernel_ref.taut");
    let pkr_prog = taut_pkg::load_package(&pkr_path, taut_pkg::LoadMode::Production)
        .expect("load proof_kernel_ref.taut");
    let pkr_rep = check_program_with_options(&pkr_prog, true, true);
    assert!(
        pkr_rep.diagnostics.is_empty(),
        "self-hosted proof_kernel_ref.taut must verify with 0 diagnostics: {:?}",
        pkr_rep.diagnostics
    );
    let pkr_mir = lower_program_to_mir(&pkr_prog);

    let src = r#"
pub pure fn tag_of(x Int) Int {
    (x * 17 + 3) % 97
}

pub pure fn audit_all_four_3way(
    xs List[Int],
    a UInt8,
    b UInt8,
    x Int,
    y Int,
    p Bool,
    q Bool,
    r Bool
) Int
    requires len(xs) >= 8
    requires a <= 120 && b <= 120
    requires x >= 0 && x <= 512 && x == y
    requires (!p || q) && (!q || r) && p
    ensures tag_of(x) == tag_of(y)
    ensures r && (!p || p)
{
    let s UInt8 = a + b
    let m = x & 127
    let k = m >> 1
    let se = (x << 52) >> 52
    let v = xs[3]
    v + (s.as!(Int)) + k + (se & 15)
}
"#;
    let prog = parse(src).expect("parse");
    let _ = taut_prove::smt::begin_proof_recording();
    let rep = check_program_with_options(&prog, true, true);
    let smt_certs = taut_prove::smt::end_proof_recording();
    assert!(rep.diagnostics.is_empty(), "audit sample failed: {:?}", rep.diagnostics);

    let tmp_dir = std::env::temp_dir().join("taut_meta_pillar1c_three_way");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir");
    for sc in &smt_certs {
        let prefix = &sc.sha256[..12.min(sc.sha256.len())];
        let fname = format!("vc_{:04}_{}.smt2", sc.index, prefix);
        std::fs::write(tmp_dir.join(fname), &sc.smtlib2).expect("write smt2");
    }
    export_kernel_proof_bundle_with_witnesses(
        &tmp_dir,
        &rep.proofs,
        &smt_certs,
        &rep.kernel_witnesses,
    )
    .expect("export bundle");

    // 1. Auditor 1: Rust Kernel
    let rust_ok = verify_kernel_proof_bundle_dir(&tmp_dir).expect("rust audit");
    assert!(rust_ok.ok, "Rust kernel failed: {:?}", rust_ok.failed);

    // 2. Auditor 2: Python 3 Zero-Dep Kernel
    let py_exe = find_python_exe();
    let py_script = root.join("scripts/audit_proof_kernel_independent.py");
    let py_ok = Command::new(py_exe)
        .arg(&py_script)
        .arg(&tmp_dir)
        .output()
        .expect("run python kernel");
    assert!(
        py_ok.status.success(),
        "Python kernel failed: {}",
        String::from_utf8_lossy(&py_ok.stderr)
    );

    // 3. Auditor 3: Self-Hosted Pure-Taut Verified Kernel over EVERY exported 4-theory rule!
    let bundle_json = std::fs::read_to_string(tmp_dir.join("kernel_proofs.json")).expect("read bundle");
    let bundle: taut_prove::proof_kernel::KernelProofBundle =
        serde_json::from_str(&bundle_json).expect("parse bundle");
    let (mut c_farkas, mut c_bv, mut c_euf, mut c_rup) = (0usize, 0usize, 0usize, 0usize);
    for cert in &bundle.certificates {
        for rule in &cert.steps {
            if let Some(verdict) = eval_rule_with_self_hosted_taut_kernel(&pkr_mir, rule) {
                assert!(
                    verdict,
                    "Self-hosted Pure-Taut proof kernel REJECTED valid cert #{}: {:?}",
                    cert.id, rule
                );
                match rule {
                    KernelRule::FarkasUnsat { .. } => c_farkas += 1,
                    KernelRule::BvBoundsUnsat { .. } => c_bv += 1,
                    KernelRule::EufUnsat { .. } => c_euf += 1,
                    KernelRule::ResolutionUnsat { .. } => c_rup += 1,
                    _ => {}
                }
            }
        }
    }
    assert!(
        c_farkas >= 1 && c_bv >= 1 && c_euf >= 1 && c_rup >= 1,
        "Pure-Taut kernel must audit all 4 theories: farkas={} bv={} euf={} rup={}",
        c_farkas,
        c_bv,
        c_euf,
        c_rup
    );

    // 4. 4-Theory Tamper Rejection across ALL THREE independent kernels (Rust + Python + Pure-Taut)!
    use taut_prove::proof_kernel::{FarkasLinearLe, KernelBvOp, KernelProofBundle, KernelProofCert};
    let forged_rules: Vec<(&str, KernelRule)> = vec![
        (
            "forged_farkas_sat",
            KernelRule::FarkasUnsat {
                constraints: vec![
                    FarkasLinearLe { terms: vec![("x".into(), 1)], rhs: 5 },
                    FarkasLinearLe { terms: vec![("x".into(), -1)], rhs: -3 },
                ],
                multipliers: vec![1, 1],
            },
        ),
        (
            "forged_bv_wraparound",
            KernelRule::BvBoundsUnsat {
                bits: 8,
                signed: false,
                op: KernelBvOp::Add,
                a_lo: 0,
                a_hi: 200,
                b_lo: 0,
                b_hi: 100,
                out_lo: 0,
                out_hi: 255,
                require_no_wrap: true,
                forbid_lo: None,
                forbid_hi: None,
                a_mask: None,
                b_mask: None,
            },
        ),
        (
            "forged_bv_sext_overflow",
            KernelRule::BvBoundsUnsat {
                bits: 64,
                signed: true,
                op: KernelBvOp::Sext,
                a_lo: 0,
                a_hi: 4095,
                b_lo: 12,
                b_hi: 12,
                out_lo: 0,
                out_hi: 2047,
                require_no_wrap: true,
                forbid_lo: None,
                forbid_hi: None,
                a_mask: None,
                b_mask: None,
            },
        ),
        (
            "forged_euf_non_entailed",
            KernelRule::EufUnsat {
                equalities: vec![("x".into(), "y".into())],
                diseq: ("f(x)".into(), "g(y)".into()),
            },
        ),
        (
            "forged_rup_sat",
            KernelRule::ResolutionUnsat {
                clauses: vec![vec![1], vec![-1, 2]],
                rup_lemmas: vec![vec![]],
            },
        ),
    ];

    for (tag, bad_rule) in forged_rules {
        // Pure-Taut kernel MUST reject!
        assert_eq!(
            eval_rule_with_self_hosted_taut_kernel(&pkr_mir, &bad_rule),
            Some(false),
            "Pure-Taut proof kernel MUST reject `{}`!",
            tag
        );
        // Rust & Python kernels MUST ALSO reject even with recomputed valid SHA-256!
        let fdir = std::env::temp_dir().join(format!("taut_meta_3way_forged_{}", tag));
        let _ = std::fs::remove_dir_all(&fdir);
        std::fs::create_dir_all(&fdir).expect("mkdir forged");
        let fbundle = KernelProofBundle::from_certs(vec![KernelProofCert::new(
            1,
            format!("forged {}", tag),
            "L0-Forged".into(),
            vec![bad_rule],
        )]);
        std::fs::write(
            fdir.join("kernel_proofs.json"),
            serde_json::to_string_pretty(&fbundle).unwrap(),
        )
        .expect("write forged bundle");
        let r_res = verify_kernel_proof_bundle_dir(&fdir).expect("rust audit forged");
        assert!(!r_res.ok, "Rust kernel MUST reject `{}`!", tag);
        let p_res = Command::new(py_exe)
            .arg(&py_script)
            .arg(&fdir)
            .output()
            .expect("python audit forged");
        assert!(!p_res.status.success(), "Python kernel MUST reject `{}`!", tag);
        let _ = std::fs::remove_dir_all(&fdir);
    }

    let _ = std::fs::remove_dir_all(&tmp_dir);
}
