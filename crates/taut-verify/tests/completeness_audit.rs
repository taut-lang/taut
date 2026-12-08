//! Executable Exhaustive Capability & Completeness Audit Gate.
//!
//! 1. Verifies the compiler-enforced zero-wildcard enum registry (`crates/taut-verify/src/completeness.rs`)
//!    covers all 12 core enums (170+ variants × 9 layers) and 188 `ScalarKind × Op` cells with zero drift.
//! 2. Empirically runs every inline Taut probe declared in the registry through `parse` ->
//!    `check_program` -> `lower_program_to_mir` -> `verify_mir_program` -> `verify_program_via_mir`,
//!    failing CI immediately if any `Full` claim silently falls back to `MirInst::Unsupported` or
//!    fails verification.
//! 3. Sweeps the Cartesian product of ALL 8 integer `ScalarKind`s (`Int8/16/32/64`, `UInt8/16/32/64`)
//!    × arithmetic/shift/unary/compound operations for static overflow soundness (`E0412`) and
//!    `proved_no_overflow` elision parity.
//! 4. Verifies `docs/completeness-matrix.md` matches the live Rust compiler registry bit-for-bit.

use std::collections::BTreeSet;
use std::path::PathBuf;
use taut_mir::{MirInst, lower_program_to_mir, verify_mir_program};
use taut_syntax::parse;
use taut_verify::completeness::{
    CoverageStatus, PipelineLayer, build_completeness_report, render_completeness_markdown,
};
use taut_verify::{
    MirVerifyOutcome, check_program, check_program_strict_overflow, verify_program_via_mir,
};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn exhaustive_capability_registry_integrity_and_zero_drift() {
    let report = build_completeness_report();
    assert!(
        report.total_enum_variants >= 170,
        "expected >= 170 exhaustive enum variants, got {}",
        report.total_enum_variants
    );
    assert_eq!(
        report.total_enum_cells,
        report.total_enum_variants * PipelineLayer::ALL.len()
    );
    assert_eq!(
        report.total_scalar_op_cells,
        8 * 18 + 4 * 11,
        "ScalarKind × Op Cartesian product must have 144 int + 44 float = 188 cells"
    );

    let mut seen = BTreeSet::new();
    for row in &report.rows {
        assert!(
            seen.insert((row.family.clone(), row.variant.clone())),
            "duplicate capability row: {}::{}",
            row.family,
            row.variant
        );
        for layer in PipelineLayer::ALL {
            assert!(
                row.cells.contains_key(&layer),
                "missing layer {:?} on {}::{}",
                layer,
                row.family,
                row.variant
            );
        }
    }

    // Verify docs/completeness-matrix.md is bit-exact in sync with the live registry.
    let doc_path = workspace_root().join("docs/completeness-matrix.md");
    let expected_md = render_completeness_markdown(&report);
    let actual_md = std::fs::read_to_string(&doc_path).unwrap_or_else(|e| {
        panic!(
            "missing `{}` ({}); run `taut audit-completeness --write-doc docs/completeness-matrix.md`",
            doc_path.display(),
            e
        )
    });
    assert_eq!(
        actual_md, expected_md,
        "`docs/completeness-matrix.md` drifted from live compiler registry! Regenerate via `taut audit-completeness --write-doc docs/completeness-matrix.md`."
    );
}

#[test]
fn live_probes_confirm_every_full_claim_without_mir_unsupported() {
    let report = build_completeness_report();
    let mut probed = 0usize;
    let mut drifts = Vec::new();
    for row in &report.rows {
        let Some(ref src) = row.probe_src else {
            continue;
        };
        probed += 1;
        let prog = parse(src).unwrap_or_else(|e| {
            panic!(
                "probe for {}::{} failed to parse:\n{}\nerr: {}",
                row.family, row.variant, src, e
            )
        });
        if row.cells[&PipelineLayer::AstVerify].is_full() {
            let rep = check_program(&prog);
            if !(rep.ok && rep.diagnostics.is_empty()) {
                drifts.push(format!(
                    "{}::{} claimed AstVerify=Full but failed: {:?}",
                    row.family, row.variant, rep.diagnostics
                ));
            }
        }
        if row.cells[&PipelineLayer::MirLower].is_full() {
            let mir = lower_program_to_mir(&prog);
            if let Err(e) = verify_mir_program(&mir) {
                drifts.push(format!(
                    "{}::{} produced invalid MIR: {:?}",
                    row.family, row.variant, e
                ));
            }
            for f in &mir.functions {
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        if matches!(inst, MirInst::Unsupported { .. }) {
                            drifts.push(format!(
                                "{}::{} claimed MirLower=Full yet lowered to {:?} in `{}`",
                                row.family, row.variant, inst, f.name
                            ));
                        }
                    }
                }
            }
        }
        if row.cells[&PipelineLayer::MirM5Verify].is_full() {
            if let Some(ref fname) = row.probe_fn {
                let m3_rep = verify_program_via_mir(&prog);
                let proved = m3_rep.outcome_of(fname) == Some(&MirVerifyOutcome::Proved) || {
                    let m5_rep = taut_prove::mir_verify::verify_program_via_mir_m5(&prog);
                    m5_rep.outcome_of(fname) == Some(&MirVerifyOutcome::Proved)
                };
                if !proved {
                    let m5_rep = taut_prove::mir_verify::verify_program_via_mir_m5(&prog);
                    drifts.push(format!(
                        "{}::{} claimed MirM5Verify=Full yet `{}` returned M3={:?}, M5={:?}",
                        row.family,
                        row.variant,
                        fname,
                        m3_rep.outcome_of(fname),
                        m5_rep.outcome_of(fname)
                    ));
                }
            }
        }
    }
    assert!(
        drifts.is_empty(),
        "DRIFT DETECTED ({} mismatch(es)):\n  - {}",
        drifts.len(),
        drifts.join("\n  - ")
    );
    assert!(
        probed >= 30,
        "expected >= 30 live executable capability probes, got {}",
        probed
    );
}

#[test]
fn combinatorial_all_eight_int_widths_static_overflow_and_elision_audit() {
    struct WidthSpec {
        ty: &'static str,
        bits: u32,
        signed: bool,
        safe_lo: &'static str,
        safe_hi: &'static str,
        ov_a: &'static str,
        ov_b: &'static str,
    }
    let widths = [
        WidthSpec { ty: "Int8", bits: 8, signed: true, safe_lo: "-50", safe_hi: "50", ov_a: "100", ov_b: "100" },
        WidthSpec { ty: "Int16", bits: 16, signed: true, safe_lo: "-1000", safe_hi: "1000", ov_a: "20000", ov_b: "20000" },
        WidthSpec { ty: "Int32", bits: 32, signed: true, safe_lo: "-10000", safe_hi: "10000", ov_a: "2000000000", ov_b: "2000000000" },
        WidthSpec { ty: "Int64", bits: 64, signed: true, safe_lo: "-10000", safe_hi: "10000", ov_a: "9000000000000000000", ov_b: "9000000000000000000" },
        WidthSpec { ty: "UInt8", bits: 8, signed: false, safe_lo: "0", safe_hi: "100", ov_a: "200", ov_b: "200" },
        WidthSpec { ty: "UInt16", bits: 16, signed: false, safe_lo: "0", safe_hi: "10000", ov_a: "40000", ov_b: "40000" },
        WidthSpec { ty: "UInt32", bits: 32, signed: false, safe_lo: "0", safe_hi: "100000", ov_a: "3000000000", ov_b: "3000000000" },
        WidthSpec { ty: "UInt64", bits: 64, signed: false, safe_lo: "0", safe_hi: "100000", ov_a: "9000000000000000000", ov_b: "3" },
    ];

    for w in &widths {
        // 1. Safe bounded arithmetic + compound assign + shift MUST pass `--strict-overflow` AND record `proved_no_overflow`!
        let safe_src = format!(
            r#"
pub pure fn safe_{ty}(a {ty}, b {ty}) {ty}
    requires a >= {lo} && a <= {hi}
    requires b >= 1 && b <= 3
{{
    var acc = a + b
    acc += 1
    let sh = a << 1
    let sr = sh >> 1
    let q = acc / b
    (q & 15) ^ (sr & 15)
}}
"#,
            ty = w.ty,
            lo = w.safe_lo,
            hi = w.safe_hi,
        );
        let safe_prog = parse(&safe_src).unwrap_or_else(|e| panic!("parse safe {}: {}", w.ty, e));
        let safe_rep = check_program_strict_overflow(&safe_prog);
        assert!(
            safe_rep.ok && safe_rep.diagnostics.is_empty(),
            "safe `{}` failed strict-overflow verification: {:?}",
            w.ty,
            safe_rep.diagnostics
        );
        assert!(
            safe_rep.mir.proved_no_overflow.len() >= 4,
            "safe `{}` must prove >= 4 overflow-free ops for codegen elision, got {}",
            w.ty,
            safe_rep.mir.proved_no_overflow.len()
        );

        // 2. Guaranteed overflowing arithmetic (EVEN WITHOUT explicit type annotation on `let z = ...`!) MUST fail statically with `E0412`!
        let ov_expr = if w.ty == "UInt64" { "x * y" } else { "x + y" };
        let ov_add_src = format!(
            r#"
pub pure fn bad_add_{ty}(x {ty}, y {ty}) Int
    requires x >= {oa} && y >= {ob}
{{
    let z = {ov_expr}
    z as Int
}}
"#,
            ty = w.ty,
            oa = w.ov_a,
            ob = w.ov_b,
            ov_expr = ov_expr,
        );
        let ov_prog = parse(&ov_add_src).unwrap_or_else(|e| panic!("parse ov {}: {}", w.ty, e));
        let ov_rep = check_program(&ov_prog);
        assert!(
            ov_rep.diagnostics.iter().any(|d| d.code == "E0412"),
            "guaranteed `{}` addition overflow MUST be statically rejected with E0412, got {:?}",
            w.ty,
            ov_rep.diagnostics
        );

        // 3. Out-of-width shift `<< {bits}` MUST fail statically with `E0412`!
        let bad_shift_src = format!(
            r#"
pub pure fn bad_shift_{ty}(x {ty}) {ty} {{
    x << {bits}
}}
"#,
            ty = w.ty,
            bits = w.bits,
        );
        let sh_prog = parse(&bad_shift_src).unwrap();
        let sh_rep = check_program(&sh_prog);
        assert!(
            sh_rep.diagnostics.iter().any(|d| d.code == "E0412"),
            "out-of-width shift `{ty} << {bits}` MUST be rejected with E0412, got {:?}",
            sh_rep.diagnostics,
            ty = w.ty,
            bits = w.bits,
        );

        // 4. Unsigned negation on positive value MUST fail statically with `E0412`!
        if !w.signed {
            let bad_neg_src = format!(
                r#"
pub pure fn bad_uneg_{ty}(x {ty}) {ty}
    requires x >= 1
{{
    -x
}}
"#,
                ty = w.ty,
            );
            let neg_prog = parse(&bad_neg_src).unwrap();
            let neg_rep = check_program(&neg_prog);
            assert!(
                neg_rep.diagnostics.iter().any(|d| d.code == "E0412"),
                "negation of positive unsigned `{}` MUST be rejected with E0412, got {:?}",
                w.ty,
                neg_rep.diagnostics
            );
        }
    }

    // Also ensure CoverageStatus helper methods are exercised cleanly
    assert!(CoverageStatus::full().is_full());
    assert!(CoverageStatus::partial("p").is_gap_or_partial());
    assert!(CoverageStatus::gap("g").is_gap_or_partial());
    assert!(!CoverageStatus::na("n").is_applicable());
}
