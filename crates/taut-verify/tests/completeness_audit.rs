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

#[test]
fn layer1_registry_builtins_diagnostics_fmt_idempotence_and_std_ledger() {
    let report = build_completeness_report();

    // 1. All 13 core enums (incl. 7 SimdKind variants) & zero-anomaly BuiltinDecl registry
    assert!(
        report.total_enum_variants >= 177,
        "expected >= 177 exhaustive enum variants across 13 enums (incl. SimdKind), got {}",
        report.total_enum_variants
    );
    assert!(
        report.builtin_registry.total >= 300,
        "expected >= 300 BUILTIN_DECLS entries, got {}",
        report.builtin_registry.total
    );
    assert!(
        report.builtin_registry.zero_target_anomalies.is_empty(),
        "every BuiltinDecl must declare at least one backend target: {:?}",
        report.builtin_registry.zero_target_anomalies
    );
    assert!(
        report.attribute_families.len() >= 11,
        "expected >= 11 attribute families, got {}",
        report.attribute_families.len()
    );
    assert_eq!(
        report.gpu_backend_matrix.len(),
        6,
        "expected 6 GPU capability rows × 6 backends"
    );

    // 2. Live negative-control (`compile_fail`) audit across all 9 diagnostic families (`E01xx`..`E09xx`)!
    assert_eq!(report.diagnostic_families.len(), 9);
    for probe in &report.diagnostic_families {
        let parsed = parse(&probe.probe_src);
        match parsed {
            Err(pe) => {
                assert_eq!(
                    probe.expected_prefix, "E01",
                    "diagnostic family `{}` failed to parse unexpectedly: {}",
                    probe.family, pe
                );
            }
            Ok(mut prog) => {
                let _ = taut_syntax::expand_program(&mut prog);
                let rep = check_program(&prog);
                let matched = rep
                    .diagnostics
                    .iter()
                    .any(|d| d.code.starts_with(&probe.expected_prefix));
                assert!(
                    matched,
                    "negative-control probe for `{}` ({}) MUST emit `{}*`, got {:?}",
                    probe.family, probe.title, probe.expected_prefix, rep.diagnostics
                );
            }
        }
    }

    // 3. `taut fmt` AST round-trip idempotence (`fmt(fmt(src)) == fmt(src)` & AST parity)!
    let fmt_samples = [
        r#"
pub record Point {
    x Int
    y Int
} where x >= 0 && y >= 0

pub enum Shape {
    Empty
    Circle(Int)
    Rect(Int, Int)
}

pub pure fn compute(p Point, s Shape, n Int) Int
    requires n >= 0 && n <= 20
    ensures result >= 0
{
    let t = (p.x + 1, p.y + 2)
    let (a, b) = t
    var acc = a + b
    var i = 0
    while i < n invariant i >= 0 && i <= n && acc >= 0 decreases n - i {
        acc += 1
        i += 1
    }
    let delta = match s {
        Shape.Empty => 0
        Shape.Circle(r) => if r > 0 { r } else { 0 }
        Shape.Rect(w, h) => if w > 0 && h > 0 { w + h } else { 0 }
    }
    acc + delta
}
"#,
        r#"
pub pure fn bitwise_and_closure(a UInt64, b UInt64) UInt64
    requires b >= 1
{
    let q = (a / b) >> 1
    let f = |z UInt64| (z & (255 as UInt64)) | (1 as UInt64)
    f(q)
}
"#,
    ];
    for (idx, sample) in fmt_samples.iter().enumerate() {
        let f1 = taut_syntax::format_taut_source(sample);
        let f2 = taut_syntax::format_taut_source(&f1);
        assert_eq!(
            f1, f2,
            "taut fmt sample #{} is NOT idempotent!\n--- fmt 1 ---\n{}\n--- fmt 2 ---\n{}",
            idx, f1, f2
        );
        let ast_orig = parse(sample).expect("parse original fmt sample");
        let ast_fmt = parse(&f1).expect("parse formatted sample");
        assert_eq!(
            ast_orig.items.len(),
            ast_fmt.items.len(),
            "taut fmt sample #{} changed top-level item count!",
            idx
        );
    }

    // 4. `std/` module coverage ledger (`scan_std_modules`)
    let ledger = taut_verify::completeness::scan_std_modules(&workspace_root());
    assert!(
        ledger.total_modules >= 100,
        "expected >= 100 std/ modules in ledger, got {}",
        ledger.total_modules
    );
    assert!(
        ledger.modules_with_pub_items >= 80,
        "expected >= 80 std/ modules with public items, got {}",
        ledger.modules_with_pub_items
    );
}

#[test]
fn layer2_mir_pairwise_covering_array_100pct_and_seeded_deep_metamorphic_smoke() {
    let pw = taut_verify::pairwise::run_pairwise_in_process_audit();
    assert!(
        pw.failures.is_empty(),
        "Layer-2 MIR 2-way pairwise covering array failures ({}):\n  - {}",
        pw.failures.len(),
        pw.failures.join("\n  - ")
    );
    assert_eq!(
        pw.summary.covered_2way_pairs,
        pw.summary.total_legal_2way_pairs,
        "2-way pairwise covering array MUST cover 100% of legal pairs"
    );
    assert_eq!(pw.legal_passed, pw.summary.legal_case_count);
    assert_eq!(pw.illegal_rejected, pw.summary.illegal_negative_controls);
    assert!(
        pw.m3_m5_proved >= 10,
        "expected >= 10 pairwise cases proved by MIR M3/M5, got {}",
        pw.m3_m5_proved
    );

    // Deterministic seeded deep nested differential + metamorphic smoke (20 cases, < 1s).
    let deep = taut_verify::pairwise::run_deep_differential_audit(0x7A07_C0DE_2026, 20);
    assert!(
        deep.failures.is_empty(),
        "Deep differential/metamorphic smoke failures:\n  - {}",
        deep.failures.join("\n  - ")
    );
    assert_eq!(deep.cases_passed, 20);
    assert_eq!(deep.metamorphic_pairs_verified, 20);
}

#[test]
fn d19_d20_d21_live_capability_probes_positive_and_negative() {
    let report = build_completeness_report();
    assert!(
        report.total_property_rows >= 16,
        "expected >= 16 verification property rows (incl. D-19..D-21), got {}",
        report.total_property_rows
    );

    // 1. D-21: Known-bits disjoint bitfield OR + zero-truncation UInt32 narrowing (positive + negative)
    let bv_ok_src = r#"
pub pure fn encode_add(rd Int where self >= 0 && self <= 31, rn Int where self >= 0 && self <= 31, rm Int where self >= 0 && self <= 31) UInt32
    ensures ((0x8b000000 | (rm << 16)) & (rn << 5)) == 0
    ensures (((0x8b000000 | (rm << 16)) | (rn << 5)) & rd) == 0
{
    let w = 0x8b000000 | (rm << 16) | (rn << 5) | rd
    w as UInt32
}
"#;
    let bv_ok = check_program(&parse(bv_ok_src).expect("parse bv_ok"));
    assert!(bv_ok.ok, "D-21 known-bits disjoint OR must verify: {:?}", bv_ok.diagnostics);
    assert!(
        !bv_ok.mir.infallible_casts.is_empty(),
        "D-21 zero-truncation `w as UInt32` must be recorded in infallible_casts"
    );

    let bv_bad_src = r#"
pub pure fn bad_overlap(a Int where self >= 0 && self <= 31, b Int where self >= 0 && self <= 31) Int
    ensures ((a << 2) & b) == 0
{
    (a << 2) | b
}
"#;
    let bv_bad = check_program(&parse(bv_bad_src).expect("parse bv_bad"));
    assert!(!bv_bad.ok, "D-21 overlapping bitfield OR must be rejected");

    // 2. D-21: Linear record `inout self` mutation + explicit consuming `seal(self)` (positive + negative)
    let lin_ok_src = r#"
@linear pub record UnsealedBlock {
    count Int
}

pub record SealedBlock {
    count Int
}

impl UnsealedBlock {
    pub fn new() UnsealedBlock {
        UnsealedBlock { count = 0 }
    }
    pub fn emit_inst(inout self) {
        self.count = self.count + 1
    }
    pub fn seal(self) SealedBlock {
        SealedBlock { count = self.count }
    }
}

pub fn build_block() SealedBlock {
    var b = UnsealedBlock.new()
    b.emit_inst()
    b.emit_inst()
    b.seal()
}
"#;
    let lin_ok = check_program(&parse(lin_ok_src).expect("parse lin_ok"));
    assert!(lin_ok.ok, "D-21 @linear record inout self + seal must verify: {:?}", lin_ok.diagnostics);

    let lin_bad_src = r#"
@linear pub record UnsealedBlock {
    count Int
}
impl UnsealedBlock {
    pub fn emit_inst(inout self) {
        self.count = self.count + 1
    }
}
pub fn leak_block() Int {
    var b = UnsealedBlock { count = 0 }
    b.emit_inst()
    0
}
"#;
    let lin_bad = check_program(&parse(lin_bad_src).expect("parse lin_bad"));
    assert!(
        !lin_bad.ok && lin_bad.diagnostics.iter().any(|d| d.code == "E0821"),
        "D-21 unconsumed @linear record after inout self must fail with E0821, got {:?}",
        lin_bad.diagnostics
    );

    // 3. D-20: Post-loop `len(xs) == n` inference on OOP `xs.push(...)`
    let loop_len_src = r#"
pub fn fill_and_sum(n Int where self >= 0 && self <= 100) Int {
    var xs List[Int32] = []
    var i = 0
    while i < n {
        xs.push(i as Int32)
        i += 1
    }
    var sum = 0
    var j = 0
    while j < n {
        sum += xs[j] as Int
        j += 1
    }
    sum
}
"#;
    let loop_len = check_program(&parse(loop_len_src).expect("parse loop_len"));
    assert!(
        loop_len.ok && !loop_len.mir.proved_safe_indices.is_empty(),
        "D-20 post-loop len(xs)==n must prove xs[j] bounds-safe in L0: {:?}",
        loop_len.diagnostics
    );

    // 4. D-19: Lexical-scoped zero-copy FFI view non-escape negative control (`E0808`)
    let ffi_escape_src = r#"
import std.ffi

pub fn escape_ptr(xs List[Int32]) Ptr[Int32] {
    ffi.with_list_i32_slice(xs, |p, _n| { p })
}
"#;
    let fake_path = workspace_root().join("examples/__d19_escape_probe.taut");
    let mut ov = std::collections::BTreeMap::new();
    ov.insert(fake_path.clone(), ffi_escape_src.to_string());
    let ffi_prog = taut_pkg::load_package_with_overlays(
        &fake_path,
        taut_pkg::LoadMode::Production,
        &std::collections::BTreeMap::new(),
        &ov,
    )
    .expect("load D-19 escape probe");
    let ffi_rep = check_program(&ffi_prog);
    assert!(
        !ffi_rep.ok && ffi_rep.diagnostics.iter().any(|d| d.code == "E0808"),
        "D-19 lexical FFI slice pointer escape must fail with E0808, got {:?}",
        ffi_rep.diagnostics
    );
}

#[test]
fn wave2_ast_tuple_and_mir_m5_closure_positive_and_negative() {
    // 1. AST Verify: Tuple literal + TupleIndex (`result.0`, `result.1`) + LetTuple premise propagation
    let ast_tup_ok = r#"
pub pure fn make_pair(x Int where self >= 0 && self <= 100, y Int where self >= 0 && self <= 100) (Int, Int)
    ensures result.0 == x + 1 && result.1 == y + 2
{
    let t = (x + 1, y + 2)
    let (a, b) = t
    (a, b)
}

pub pure fn unpack_sum(x Int where self >= 0 && self <= 100) Int
    ensures result == x * 2 + 3
{
    let (a, b) = (x + 1, x + 2)
    a + b
}
"#;
    let r_tup_ok = check_program(&parse(ast_tup_ok).expect("parse ast_tup_ok"));
    assert!(
        r_tup_ok.ok,
        "AST tuple & LetTuple premise propagation must prove cleanly: {:?}",
        r_tup_ok.diagnostics
    );

    let ast_tup_bad = r#"
pub pure fn bad_pair(x Int where self >= 0 && self <= 100) (Int, Int)
    ensures result.0 == x + 2
{
    (x + 1, x)
}
"#;
    let r_tup_bad = check_program(&parse(ast_tup_bad).expect("parse ast_tup_bad"));
    assert!(
        !r_tup_bad.ok && r_tup_bad.diagnostics.iter().any(|d| d.code == "V1004"),
        "wrong tuple ensures MUST fail closed with V1004, got {:?}",
        r_tup_bad.diagnostics
    );

    // 2. MIR M5 Verify (`verify_program_hybrid` + `verify_program_via_mir_m5`):
    //    Assert, List/Index/ArrayRepeat, UnitValue, Float32/Float64, MethodCall, Mutate, For, Try, Impl
    let m5_ok_src = r#"
pub record Counter {
    val Int
    where val >= 0
}

impl Counter {
    pub pure fn bumped(self, d Int where self >= 0 && self <= 10) Int
        requires self.val <= 1000000
        ensures result == self.val + d
    {
        self.val + d
    }
}

pub pure fn m5_assert_unit_list(x Int where self >= 0 && self <= 100) Int
    ensures result >= 4099
{
    assert x >= 0
    let xs = [x, x + 1, x + 2]
    let arr = [x; 4]
    x + 4 KiB + xs.len() + (if arr[0] >= 0 { 0 } else { 0 })
}

pub pure fn m5_f32_f64_finite(a Float32, b Float64) Float64
    requires is_finite(a) && a >= 0.0f32 && a <= 10.0f32
    requires is_finite(b) && b >= 0.0 && b <= 10.0
    ensures is_finite(result) && result >= 0.0
{
    (a as Float64) + b
}

pub pure fn m5_for_and_method(c Counter) Int
    requires c.val <= 100
    ensures result >= 0
{
    var acc = c.bumped(2)
    for i in 0..4 invariant acc >= 0 && acc <= 200 + i * 4 {
        acc += i
    }
    acc
}

pub pure fn m5_mutate_record(c Counter) Int
    requires c.val <= 100
    ensures result == c.val + 5
{
    var copy = c
    copy.val = copy.val + 5
    copy.val
}

pub pure fn m5_opt_helper(x Int where self >= -10 && self <= 100) Option[Int]
    ensures true
{
    if x >= 0 { Some(x + 1) } else { None }
}

pub pure fn m5_try_option(x Int where self >= 0 && self <= 100) Option[Int]
    ensures true
{
    let v = m5_opt_helper(x)?
    Some(v + 1)
}
"#;
    let m5_ok_prog = parse(m5_ok_src).expect("parse m5_ok");
    let (m5_ok_rep, m5_ok_sum) = taut_verify::verify_program_hybrid(&m5_ok_prog);
    assert!(
        m5_ok_rep.ok,
        "Wave 2 MIR M5 hybrid suite must pass: diags={:?} summary={:?}",
        m5_ok_rep.diagnostics,
        m5_ok_sum
    );
    assert!(
        m5_ok_sum.mir_proved >= 6,
        "expected >= 6 functions proved directly by MIR M5, got {:?}",
        m5_ok_sum
    );
    for fname in [
        "Counter.bumped",
        "m5_assert_unit_list",
        "m5_f32_f64_finite",
        "m5_for_and_method",
        "m5_mutate_record",
        "m5_try_option",
    ] {
        assert!(
            m5_ok_sum.mir_proved_fns.iter().any(|n| n == fname),
            "expected `{}` to be proved by MIR M5, got {:?}",
            fname,
            m5_ok_sum.mir_proved_fns
        );
    }

    // Exact element-wise M5 proof for `xs[0]` and `arr[0]` from `[x, x + 1, x + 2]` and `[x; 4]`:
    let m5_exact_list_src = r#"
pub pure fn m5_exact_list_arr(x Int where self >= 0 && self <= 100) Int
    ensures result == x * 2 + 4096 + 3
{
    assert x >= 0
    let xs = [x, x + 1, x + 2]
    let arr = [x; 4]
    xs[0] + arr[3] + 4 KiB + xs.len()
}
"#;
    let m5_exact_rep = taut_prove::mir_verify::verify_program_via_mir_m5(
        &parse(m5_exact_list_src).expect("parse m5_exact_list"),
    );
    assert_eq!(
        m5_exact_rep.outcome_of("m5_exact_list_arr"),
        Some(&taut_prove::mir_verify::MirVerifyOutcome::Proved),
        "M5 must prove exact element-wise List + ArrayRepeat + UnitValue + Assert postcondition: {:?}",
        m5_exact_rep
    );

    // Negative controls: M5 MUST refute bogus `ensures` / `assert` / `for invariant` / `Float32`!
    for (label, bad_src) in [
        (
            "bad_list_index",
            r#"
pub pure fn m5_bad_list(x Int where self >= 0 && self <= 100) Int
    ensures result == x + 99
{
    let xs = [x, x + 1]
    xs[0]
}
"#,
        ),
        (
            "bad_assert",
            r#"
pub pure fn m5_bad_assert(x Int where self >= 0 && self <= 100) Int
    ensures result == x
{
    assert x > 50
    x
}
"#,
        ),
        (
            "bad_for_invariant",
            r#"
pub pure fn m5_bad_for(x Int where self >= 0 && self <= 10) Int
    ensures result >= 0
{
    var acc = x
    for i in 0..4 invariant acc >= 0 && acc <= 10 {
        acc += 5
    }
    acc
}
"#,
        ),
        (
            "bad_f32_ensures",
            r#"
pub pure fn m5_bad_f32(a Float32) Float64
    requires is_finite(a) && a >= 0.0f32 && a <= 5.0f32
    ensures is_finite(result) && result >= 100.0
{
    a as Float64
}
"#,
        ),
    ] {
        let (bad_rep, bad_sum) =
            taut_verify::verify_program_hybrid(&parse(bad_src).expect("parse m5_bad"));
        assert!(
            !bad_rep.ok && bad_sum.mir_refuted >= 1,
            "MIR M5 negative control `{}` must refute with mir_refuted >= 1, got summary={:?} diags={:?}",
            label,
            bad_sum,
            bad_rep.diagnostics
        );
    }
}

#[test]
fn wave3_bv_pack_unpack_signed_imm_float_kernel_positive_and_negative() {
    // 1. Positive: zero-L1 (100% L0Fast + Kernel certified!) bitfield pack/unpack invertibility,
    //    signed imm12/imm19 sign-extension bounds & round-trip identity, and finite float interval cert!
    let ok_src = r#"
pub pure fn pack_unpack_both(
    a Int where self >= 0 && self <= 255,
    b Int where self >= 0 && self <= 255
) Int
    ensures result == a + b
{
    let packed = (a << 8) | b
    let hi = packed >> 8
    let lo = packed & 255
    assert hi == a
    assert lo == b
    assert ((a << 8) | b) >> 8 == a
    assert (((a << 8) | b) & 255) == b
    hi + lo
}

pub pure fn decode_imm12(raw Int) Int
    ensures result >= -2048 && result <= 2047
{
    (raw << 52) >> 52
}

pub pure fn decode_imm19(raw Int) Int
    ensures result >= -262144 && result <= 262143
{
    (raw << 45) >> 45
}

pub pure fn roundtrip_imm12(imm Int where self >= -2048 && self <= 2047) Int
    ensures result == imm
{
    (imm << 52) >> 52
}

pub pure fn float_interval_cert(x Float64) Bool
    requires is_finite(x) && x >= 1.5 && x <= 10.0
    ensures result
{
    x + 2.0 >= 3.0
}

pub pure fn float_interval_sum(x Float64) Float64
    requires is_finite(x) && x >= 1.5 && x <= 10.0
    ensures is_finite(result) && result >= 3.0 && result <= 12.5
{
    x + 2.0
}
"#;
    let _ = taut_prove::smt::begin_proof_recording();
    let rep = taut_verify::checker::check_program_with_options(&parse(ok_src).expect("parse wave3 ok"), true, true);
    let _ = taut_prove::smt::end_proof_recording();
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "Wave 3 BV pack/unpack + signed imm + float kernel suite must verify cleanly: {:?}",
        rep.diagnostics
    );
    let l1_count = rep
        .proofs
        .iter()
        .filter(|p| matches!(p.tier, taut_verify::ProofTier::L1Smt))
        .count();
    assert!(
        l1_count == 0,
        "Expected 100% L0Fast zero-Z3 discharge for Wave 3 pack/unpack/imm12/imm19/float interval, got l1_count={} proofs={:?}",
        l1_count,
        rep.proofs
    );
    assert!(
        rep.kernel_witnesses.iter().any(|(_, r)| matches!(
            r,
            taut_prove::proof_kernel::KernelRule::BvBoundsUnsat {
                op: taut_prove::proof_kernel::KernelBvOp::Sext,
                ..
            }
        )),
        "Expected genuine KernelBvOp::Sext kernel witness in rep.kernel_witnesses: {:?}",
        rep.kernel_witnesses
    );
    for (label, rule) in &rep.kernel_witnesses {
        taut_prove::proof_kernel::verify_kernel_rule(rule, None)
            .unwrap_or_else(|e| panic!("kernel rule `{}` failed verification: {}", label, e));
    }

    // 2. Negative controls: MUST fail closed!
    // (a) Overlapping low bits (`b` up to 300 > 255): `packed >> 8 == a` is FALSE (e.g. a=0, b=256 -> 1 != 0)!
    let bad_overlap = r#"
pub pure fn bad_pack_overlap(
    a Int where self >= 0 && self <= 255,
    b Int where self >= 0 && self <= 300
) Int
    ensures result == a
{
    let packed = (a << 8) | b
    packed >> 8
}
"#;
    let r_ov = check_program(&parse(bad_overlap).expect("parse bad_overlap"));
    assert!(
        !r_ov.ok,
        "Overlapping bitfield pack MUST fail closed, got ok with {:?}",
        r_ov.proofs
    );

    // (b) Out-of-range imm12 (`imm` up to 3000 > 2047): `(imm << 52) >> 52 == imm` is FALSE!
    let bad_sext = r#"
pub pure fn bad_imm12_rt(imm Int where self >= 0 && self <= 3000) Int
    ensures result == imm
{
    (imm << 52) >> 52
}
"#;
    let r_sext = check_program(&parse(bad_sext).expect("parse bad_sext"));
    assert!(
        !r_sext.ok,
        "Out-of-range imm12 sign-ext identity MUST fail closed, got ok with {:?}",
        r_sext.proofs
    );

    // (c) Stale `bit_pack_bindings` after mutating `a` (`var a`): MUST NOT use stale `packed >> 8 == a`!
    let bad_stale = r#"
pub pure fn bad_stale_pack(
    x Int where self >= 0 && self <= 255,
    b Int where self >= 0 && self <= 255
) Int
    ensures result == x + 1
{
    var a = x
    let packed = (a << 8) | b
    a = x + 1
    let hi = packed >> 8
    hi
}
"#;
    let r_stale = check_program(&parse(bad_stale).expect("parse bad_stale"));
    assert!(
        !r_stale.ok,
        "Mutated source var MUST invalidate bit_pack_bindings and fail closed, got ok with {:?}",
        r_stale.proofs
    );
}

#[test]
fn d27_kova_ergonomics_formal_coverage_probes() {
    let report = build_completeness_report();
    assert!(
        report.total_property_rows >= 19,
        "expected >= 19 verification property rows (incl. D-27), got {}",
        report.total_property_rows
    );

    // 1. Positive suite: ALL 4 D-27 constructs MUST discharge in 100% L0Fast (0 L1-Z3),
    //    produce valid MIR (zero MirInst::Unsupported), and pass Rust Proof Kernel audit!
    let ok_src = r#"
import std.ffi

@ffi.repr(UInt8)
@derive(FromRepr, Name)
pub enum RvOpcode {
    Load = 3
    OpImm = 19
    Op = 51
}

const OP_LATENCY List[(Text, Int)] = [
    ("Load", 4),
    ("OpImm", 1),
    ("Op", 2),
]

comptime fn gen_lat_arms() Any {
    var out = []
    for r in OP_LATENCY {
        out.push(quote match_arms {
            RvOpcode.unquote_ident(r.0) => unquote(r.1)
        })
    }
    out
}

pub pure fn op_lat(op RvOpcode) Int
    ensures result >= 1 && result <= 4
{
    match op {
        comptime { gen_lat_arms() }
    }
}

pub pure fn op_lat_for(op RvOpcode) Int
    ensures result >= 1 && result <= 4
{
    match op {
        comptime for (nm, c) in OP_LATENCY {
            RvOpcode.unquote_ident(nm) => unquote(c)
        }
    }
}

pub type Reg5 = Int where 0 <= self && self <= 31
pub type Imm19 = Int where -262144 <= self && self <= 262143

pub pure fn enc_with_enum_and_bool(is_64 Bool, imm Imm19, rd Reg5, op RvOpcode) UInt32
    ensures (((result as Int) >> 31) & 1) == (is_64 as Int)
    ensures (((result as Int) >> 12) & 524287) == (imm & 524287)
    ensures (((result as Int) >> 7) & 31) == rd
    ensures ((result as Int) & 127) == (op as Int)
{
    pack_bits[UInt32](
        31: is_64,
        30..12: imm,
        11..7: rd,
        6..0: op,
    )
}

pub record TaggedVal {
    tag Int
    val Int
}

pub pure fn narrow_let_else(p TaggedVal) Int
    requires p.val >= 10 && p.val <= 100
    ensures result == 0 || result >= 17
{
    let TaggedVal { tag = 7, val } = p else {
        return 0
    }
    assert p.tag == 7
    p.tag + val
}
"#;
    let mut prog = parse(ok_src).expect("parse D-27 formal probe");
    taut_syntax::expand_program(&mut prog).expect("expand D-27 formal probe");
    let _ = taut_prove::smt::begin_proof_recording();
    let rep = taut_verify::checker::check_program_with_options(&prog, true, true);
    let _ = taut_prove::smt::end_proof_recording();
    assert!(
        rep.ok && rep.diagnostics.is_empty(),
        "D-27 formal probe must verify cleanly: {:?}",
        rep.diagnostics
    );
    let l1_count = rep
        .proofs
        .iter()
        .filter(|p| matches!(p.tier, taut_verify::ProofTier::L1Smt))
        .count();
    assert_eq!(
        l1_count, 0,
        "D-27 formal probe must discharge 100% in L0Fast (0 L1-Z3), got l1={} proofs={:?}",
        l1_count, rep.proofs
    );
    assert!(
        rep.kernel_witnesses
            .iter()
            .any(|(_, r)| matches!(r, taut_prove::proof_kernel::KernelRule::BvBoundsUnsat { .. })),
        "pack_bits must emit auditable KernelRule::BvBoundsUnsat witnesses"
    );
    for (label, rule) in &rep.kernel_witnesses {
        taut_prove::proof_kernel::verify_kernel_rule(rule, None)
            .unwrap_or_else(|e| panic!("D-27 kernel witness `{}` failed audit: {}", label, e));
    }

    // Verify MIR lowering (zero Unsupported) & MIR M5 verification on `enc_with_enum_and_bool` / `narrow_let_else`.
    let mir = lower_program_to_mir(&prog);
    verify_mir_program(&mir).expect("D-27 probe MIR must be well-formed");
    for f in &mir.functions {
        for bb in &f.blocks {
            for inst in &bb.insts {
                assert!(
                    !matches!(inst, MirInst::Unsupported { .. }),
                    "D-27 probe `{}` unexpectedly lowered to {:?}",
                    f.name,
                    inst
                );
            }
        }
    }

    // Verify `taut fmt` round-trip idempotence on D-27 syntax.
    let fmt1 = taut_syntax::format_taut_source(ok_src);
    let fmt2 = taut_syntax::format_taut_source(&fmt1);
    assert_eq!(fmt1, fmt2, "taut fmt must be strictly idempotent on D-27 syntax");
    let rep_fmt = check_program(&parse(&fmt1).expect("parse formatted D-27 probe"));
    assert!(
        rep_fmt.ok && rep_fmt.diagnostics.is_empty(),
        "formatted D-27 probe must still verify cleanly: {:?}",
        rep_fmt.diagnostics
    );

    // 2. Negative controls: EVERY single one MUST fail closed!
    // (a) Comptime match arm violates `ensures` (cost=9 > 4)
    let neg_comptime_ensures = r#"
pub enum Op2 { A
 B }
const BAD List[(Text, Int)] = [("A", 1), ("B", 9)]
pub pure fn f(op Op2) Int
    ensures result <= 4
{
    match op {
        comptime for (n, c) in BAD {
            Op2.unquote_ident(n) => unquote(c)
        }
    }
}
"#;
    assert!(
        !check_program(&parse(neg_comptime_ensures).unwrap()).ok,
        "comptime match arm violating ensures MUST fail closed"
    );

    // (b) 8-bit unit enum (`Big = 250`) placed into 7-bit `pack_bits` slot claiming lossless round-trip
    let neg_enum_trunc = r#"
import std.ffi

@ffi.repr(UInt8)
pub enum BigOp {
    Small = 1
    Big = 250
}
pub pure fn bad_pack(op BigOp) UInt32
    ensures ((result as Int) & 127) == (op as Int)
{
    pack_bits[UInt32](6..0: op)
}
"#;
    let r_trunc = check_program(&parse(neg_enum_trunc).unwrap());
    assert!(
        !r_trunc.ok && r_trunc.diagnostics.iter().any(|d| d.code == "E0412" || d.code == "V1005"),
        "8-bit enum truncated into 7-bit pack_bits slot MUST fail closed on ensures, got {:?}",
        r_trunc.diagnostics
    );

    // (c) Off-by-1 contract after `let ... else` record-pattern narrowing
    let neg_let_else = r#"
pub record TaggedVal { tag Int
 val Int }
pub pure fn bad_narrow(p TaggedVal) Int
    requires p.val >= 10 && p.val <= 100
    ensures result == 0 || result >= 18
{
    let TaggedVal { tag = 7, val } = p else {
        return 0
    }
    p.tag + val
}
"#;
    assert!(
        !check_program(&parse(neg_let_else).unwrap()).ok,
        "off-by-1 ensures after let...else record narrowing MUST fail closed"
    );

    // (d) `@derive(FromRepr)` on a Record MUST fail closed with E0216
    let neg_derive_rec = r#"
@derive(FromRepr)
pub record NotAnEnum { x Int }
pub fn main() Int { 0 }
"#;
    let mut rec_prog = parse(neg_derive_rec).unwrap();
    taut_syntax::expand_program(&mut rec_prog).unwrap();
    let r_rec = check_program(&rec_prog);
    assert!(
        !r_rec.ok && r_rec.diagnostics.iter().any(|d| d.code == "E0216"),
        "@derive(FromRepr) on Record MUST emit E0216, got {:?}",
        r_rec.diagnostics
    );

    // (e) Non-diverging `let ... else` MUST fail parse
    let neg_non_div = r#"
pub pure fn bad_else(o Option[Int]) Int {
    let Some(x) = o else {
        let _y = 1
    }
    x
}
"#;
    assert!(
        parse(neg_non_div).is_err(),
        "non-diverging let...else block MUST fail parse"
    );
}
