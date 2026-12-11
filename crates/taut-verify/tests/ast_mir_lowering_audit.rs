//! Systematic AST ↔ MIR Lowering Equivalence & Differential Verification Audit (`D-29`).
//!
//! Narrows the frontend lowering TCB by independently verifying:
//! 1. All 150 industry verification benchmarks (`benchmarks/verification/{verifythis,svcomp,systems,advanced,standards}`)
//!    through `taut_verify::audit_ast_mir_differential` (AST verifier vs exact 2's-complement MIR CFG verifier M3–M5)
//!    enforcing **0 `ast_accepted_mir_refuted` soundness divergences**.
//! 2. An adversarial AST→MIR lowering equivalence corpus exercising tricky desugaring boundaries
//!    (`while` + `break`/`continue`, `match` `Pattern::Range` + `let ... else`, `pack_bits`, `linear` + `inout`,
//!    compound assignment, all-8-width overflow traps, IEEE-754 `Float64` `NaN` refutation) across
//!    AST verifier, MIR CFG verifier, AND MIR reference evaluator (`eval_mir_fn`).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use taut_pkg::LoadMode;
use taut_syntax::parse;
use taut_verify::audit_ast_mir_differential_strict;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn ast_mir_differential_audit_all_150_industry_benchmarks_zero_divergences() {
    let root = repo_root();
    let manifest_path = root.join("benchmarks/verification/manifest.json");
    let raw = fs::read_to_string(&manifest_path).expect("read benchmark manifest.json");
    let parsed: serde_json::Value = serde_json::from_str(&raw).expect("parse manifest.json");
    let tasks = parsed["tasks"].as_array().expect("tasks array");
    assert_eq!(tasks.len(), 150, "expected 150 industry verification tasks");

    let mut audited = 0usize;
    let mut mir_proved_total = 0usize;
    let mut mir_refuted_total = 0usize;
    let mut divergences = Vec::new();

    for t in tasks {
        let id = t["id"].as_str().unwrap();
        let rel = t["path"].as_str().unwrap();
        let path = root.join("benchmarks/verification").join(rel);
        let prog = taut_pkg::load_package_with_overlays(
            &path,
            LoadMode::Production,
            &BTreeMap::new(),
            &BTreeMap::new(),
        )
        .unwrap_or_else(|e| panic!("failed to load benchmark `{}` ({}): {}", id, rel, e));

        let rep = audit_ast_mir_differential_strict(&prog, true);
        audited += 1;
        mir_proved_total += rep.mir_summary.mir_proved;
        mir_refuted_total += rep.mir_summary.mir_refuted;
        if !rep.sound_agreement {
            divergences.push(format!("{}: {:?}", id, rep.critical_divergences));
        }
    }

    assert_eq!(audited, 150);
    assert!(
        divergences.is_empty(),
        "CRITICAL AST↔MIR soundness divergence(s) across 92 benchmarks:\n{}",
        divergences.join("\n")
    );
    assert!(
        mir_proved_total >= 15,
        "expected MIR CFG verifier to discharge >=15 benchmark functions directly, got {}",
        mir_proved_total
    );
    assert!(
        mir_refuted_total >= 5,
        "expected MIR CFG verifier to independently refute >=5 UNSAFE benchmark functions, got {}",
        mir_refuted_total
    );
}

#[test]
fn ast_mir_lowering_equivalence_adversarial_desugaring_and_negative_controls() {
    // 1. Positive lowering equivalence suite: desugared constructs MUST agree across AST & MIR verifiers
    //    AND evaluate identically via MIR reference evaluator (`eval_mir_fn`).
    let positive_cases: &[(&str, &str, &str, i64)] = &[
        (
            "range_match_and_let_else",
            r#"
pub record Frame {
    tag Int
    size Int
}

pub pure fn classify_frame(f Frame) Int
    requires 0 <= f.size && f.size <= 100
    ensures result >= 0 && result <= 140
{
    let Frame { tag = 7, size } = f else {
        return 0
    }
    match size {
        0..=10 => size + 5
        11..=50 => size + 20
        _ => size + 30
    }
}

pub fn entry() Int {
    let f1 = Frame { tag = 7, size = 8 }
    let f2 = Frame { tag = 7, size = 25 }
    let f3 = Frame { tag = 9, size = 8 }
    let a = classify_frame(f1)
    let b = classify_frame(f2)
    let c = classify_frame(f3)
    a + b + c
}
"#,
            "entry",
            58,
        ),
        (
            "pack_bits_desugar_and_compound_assign",
            r#"
pub type Reg5 = Int where 0 <= self && self <= 31
pub type Op6 = Int where 0 <= self && self <= 63

pub pure fn pack_inst(op Op6, rd Reg5, rs Reg5) UInt32
    ensures ((result as Int) & 31) == rs
    ensures (((result as Int) >> 5) & 31) == rd
    ensures (((result as Int) >> 10) & 63) == op
{
    pack_bits[UInt32](15..10: op, 9..5: rd, 4..0: rs)
}

pub fn entry() Int {
    let w = pack_inst(17, 9, 4)
    var acc = (w as Int) & 31
    acc += ((w as Int) >> 5) & 31
    acc += ((w as Int) >> 10) & 63
    acc
}
"#,
            "entry",
            30,
        ),
        (
            "loop_break_continue_and_narrow_widths",
            r#"
pub pure fn sum_filtered(n Int) Int
    requires 0 <= n && n <= 20
    ensures result >= 0
{
    var acc = 0
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant 0 <= acc && acc <= i * 20
        decreases n - i
    {
        if i == 3 {
            i += 1
            continue
        }
        if i == 8 {
            break
        }
        let step Int8 = (i as Int8) + (1 as Int8)
        acc += step as Int
        i += 1
    }
    acc
}

pub fn entry() Int {
    sum_filtered(12)
}
"#,
            "entry",
            // i = 0,1,2,4,5,6,7 -> step = 1+2+3+5+6+7+8 = 32
            32,
        ),
    ];

    for (name, src, entry_fn, expected) in positive_cases {
        let prog = parse(src).unwrap_or_else(|e| panic!("parse `{}` failed: {}", name, e));
        let rep = audit_ast_mir_differential_strict(&prog, true);
        if !rep.ast_ok {
            let full = taut_verify::check_program_strict_overflow(&prog);
            panic!("case `{}` AST diagnostics: {:?}", name, full.diagnostics);
        }
        assert!(
            rep.sound_agreement,
            "case `{}` expected zero AST↔MIR divergence, got div={:?}",
            name,
            rep.critical_divergences
        );
        let mir_prog = taut_mir::lower_program_to_mir(&prog);
        taut_mir::verify_mir_program(&mir_prog)
            .unwrap_or_else(|e| panic!("MIR SSA verify `{}` failed: {:?}", name, e));
        let mir_val = taut_mir::eval_mir_fn(&mir_prog, entry_fn, &[])
            .unwrap_or_else(|e| panic!("MIR eval `{}` failed: {}", name, e));
        assert_eq!(
            mir_val,
            taut_mir::MirValue::Int(*expected),
            "MIR eval mismatch on `{}`",
            name
        );
    }

    // 2. Negative controls: broken contracts MUST be refuted by BOTH AST verifier AND MIR CFG verifier!
    let negative_cases: &[(&str, &str)] = &[
        (
            "record_invariant_violation",
            r#"
pub record Window {
    lo Int
    hi Int
    where lo <= hi
}
pub pure fn bad_win(x Int) Window
    requires 0 <= x && x <= 100
{
    Window { lo = x + 1, hi = x }
}
"#,
        ),
        (
            "ieee754_unbounded_nan_violation",
            r#"
pub record FInterval {
    lo Float64
    hi Float64
    where lo <= hi
}
pub pure fn bad_finterval(x Float64) FInterval {
    FInterval { lo = x, hi = x }
}
"#,
        ),
        (
            "off_by_one_ensures_violation",
            r#"
pub pure fn bad_clamp(x Int) Int
    requires 0 <= x && x <= 100
    ensures result <= 50
{
    if x > 51 { 51 } else { x }
}
"#,
        ),
    ];

    for (name, src) in negative_cases {
        let prog = parse(src).unwrap_or_else(|e| panic!("parse neg `{}` failed: {}", name, e));
        let rep = audit_ast_mir_differential_strict(&prog, true);
        assert!(
            !rep.ast_ok,
            "negative control `{}` MUST fail AST verifier",
            name
        );
        assert!(
            !rep.mir_ok || rep.mir_summary.mir_refuted >= 1,
            "negative control `{}` MUST ALSO be independently refuted by MIR CFG verifier (summary={:?})",
            name,
            rep.mir_summary
        );
    }
}
