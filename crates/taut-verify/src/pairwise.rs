//! MIR Core 2-Way Pairwise Covering Array & Deterministic Seeded Deep Differential Fuzzer (`D-16`).
//!
//! Layer 2 of Taut's Layered Completeness Auditor v2:
//! 1. **Deterministic 2-Way Pairwise Covering Array** over 4 orthogonal MIR dimensions
//!    (`MirControl × MirShape × MirOp × MirGuard`) with an explicit mutual-exclusion table
//!    (`ILLEGAL_PAIR_CONTROLS`) where every illegal pair asserts `must_fail(expected_code)`.
//!    Achieves 100.0% coverage of all legal 2-way feature pairs in ~30 compact functions,
//!    verifiable in-process (<1s) AND exportable as a single batched `.taut` module for
//!    one-shot Cranelift JIT, LLVM AOT `-O2`, Post-`O2` LLVM TV, and mandatory Perceus
//!    `live_objects == 0` leak verification.
//! 2. **Deterministic Seeded Deep Differential & Metamorphic Fuzzer** (`--deep --seed <u64> --cases <N>`):
//!    synthesizes bounded-depth nested Taut functions plus semantically equivalent metamorphic twins,
//!    checking `parse -> expand -> assert_post_expansion_closed -> AST verify -> MIR lower/verify -> MIR eval`
//!    and exact metamorphic equivalence.

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use taut_mir::{MirInst, eval_mir_fn, lower_program_to_mir, verify_mir_program};
use taut_syntax::{assert_post_expansion_closed, expand_program, parse};

use crate::{MirVerifyOutcome, check_program, check_program_strict_overflow, verify_program_via_mir};

// =========================================================================
// 1. Orthogonal MIR Dimensions & Mutual-Exclusion Rules
// =========================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MirControl {
    Straight,
    IfElse,
    MatchInt,
    WhileBounded,
    EarlyReturn,
}

impl MirControl {
    pub const ALL: [Self; 5] = [
        Self::Straight,
        Self::IfElse,
        Self::MatchInt,
        Self::WhileBounded,
        Self::EarlyReturn,
    ];
    pub fn name(self) -> &'static str {
        match self {
            Self::Straight => "Straight",
            Self::IfElse => "IfElse",
            Self::MatchInt => "MatchInt",
            Self::WhileBounded => "WhileBounded",
            Self::EarlyReturn => "EarlyReturn",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MirShape {
    Int64,
    NarrowInt,
    UInt64,
    FlatRecord,
    Tuple,
    LocalEnum,
    LocalList,
}

impl MirShape {
    pub const ALL: [Self; 7] = [
        Self::Int64,
        Self::NarrowInt,
        Self::UInt64,
        Self::FlatRecord,
        Self::Tuple,
        Self::LocalEnum,
        Self::LocalList,
    ];
    pub fn name(self) -> &'static str {
        match self {
            Self::Int64 => "Int64",
            Self::NarrowInt => "NarrowInt",
            Self::UInt64 => "UInt64",
            Self::FlatRecord => "FlatRecord",
            Self::Tuple => "Tuple",
            Self::LocalEnum => "LocalEnum",
            Self::LocalList => "LocalList",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MirOp {
    CheckedArith,
    BitwiseShift,
    LocalMut,
    HelperCall,
    PureClosure,
}

impl MirOp {
    pub const ALL: [Self; 5] = [
        Self::CheckedArith,
        Self::BitwiseShift,
        Self::LocalMut,
        Self::HelperCall,
        Self::PureClosure,
    ];
    pub fn name(self) -> &'static str {
        match self {
            Self::CheckedArith => "CheckedArith",
            Self::BitwiseShift => "BitwiseShift",
            Self::LocalMut => "LocalMut",
            Self::HelperCall => "HelperCall",
            Self::PureClosure => "PureClosure",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MirGuard {
    PureContract,
    LinearConsume,
    OverflowElided,
}

impl MirGuard {
    pub const ALL: [Self; 3] = [
        Self::PureContract,
        Self::LinearConsume,
        Self::OverflowElided,
    ];
    pub fn name(self) -> &'static str {
        match self {
            Self::PureContract => "PureContract",
            Self::LinearConsume => "LinearConsume",
            Self::OverflowElided => "OverflowElided",
        }
    }
}

/// Shared declarations header prepended to every standalone pairwise case and the batched module.
pub const PAIRWISE_PRELUDE: &str = r#"
pub record PwPair {
    a Int
    b Int
}

pub enum PwTag {
    Zero
    One(Int)
    Two(Int, Int)
}

@linear pub record PwTok {
    id Int
}

impl PwTok {
    pub pure fn open(id Int) PwTok
        ensures result.id == id
    {
        PwTok { id }
    }

    pub pure fn bump(inout self, d Int)
        requires self.id >= 0 && self.id <= 100000 && d >= 0 && d <= 1000
        ensures self.id == old(self.id) + d
    {
        self.id = self.id + d
    }

    pub pure fn consume(self) Int
        ensures result == self.id
    {
        self.id
    }
}

pub pure fn pw_helper(x Int) Int
    requires x >= -10000 && x <= 10000
    ensures result == x * 2 + 1
{
    x * 2 + 1
}
"#;

/// A single legal 4-tuple selected by the deterministic 2-way pairwise covering array.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PairwiseCase {
    pub id: usize,
    pub fn_name: String,
    pub control: MirControl,
    pub shape: MirShape,
    pub op: MirOp,
    pub guard: MirGuard,
    pub fn_src: String,
    pub sample_args: Vec<i64>,
    pub expect_m3_or_m5_proved: bool,
}

/// Explicit mutual-exclusion negative control asserting `must_fail(expected_code)`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IllegalPairControl {
    pub name: &'static str,
    pub pair_desc: &'static str,
    pub expected_code: &'static str,
    pub src: &'static str,
}

/// All explicit mutual-exclusion negative controls covering forbidden MIR combinations.
pub const ILLEGAL_PAIR_CONTROLS: &[IllegalPairControl] = &[
    IllegalPairControl {
        name: "linear_x_branch_leak",
        pair_desc: "LinearConsume × IfElse (branch leak)",
        expected_code: "E0821",
        src: r#"
@linear pub record Tok { id Int }
pub fn consume(t Tok) Int { t.id }
pub fn bad_leak(c Bool) Int {
    let t = Tok { id = 1 }
    if c { return consume(t) }
    0
}
"#,
    },
    IllegalPairControl {
        name: "linear_x_double_consume",
        pair_desc: "LinearConsume × Straight (double move)",
        expected_code: "E0821",
        src: r#"
@linear pub record Tok { id Int }
pub fn consume(t Tok) Int { t.id }
pub fn bad_double() Int {
    let t = Tok { id = 1 }
    let a = consume(t)
    let b = consume(t)
    a + b
}
"#,
    },
    IllegalPairControl {
        name: "overflow_elided_x_narrow_i8_overflow",
        pair_desc: "OverflowElided × NarrowInt (Int8 add overflow)",
        expected_code: "E0412",
        src: r#"
pub pure fn bad_i8_ov(a Int8, b Int8) Int8
    requires a >= 100 && b >= 100
{
    a + b
}
"#,
    },
    IllegalPairControl {
        name: "overflow_elided_x_u64_mul_overflow",
        pair_desc: "OverflowElided × UInt64 (UInt64 mul overflow)",
        expected_code: "E0412",
        src: r#"
pub pure fn bad_u64_ov(a UInt64, b UInt64) UInt64
    requires a >= 9000000000000000000 && b >= 3
{
    a * b
}
"#,
    },
    IllegalPairControl {
        name: "bitwise_shift_x_out_of_width",
        pair_desc: "BitwiseShift × Int64 (shift >= 64)",
        expected_code: "E0412",
        src: r#"
pub pure fn bad_shift(x Int) Int {
    x << 64
}
"#,
    },
    IllegalPairControl {
        name: "pure_contract_x_impure_io",
        pair_desc: "PureContract × Impure IO call",
        expected_code: "E0610",
        src: r#"
pub pure fn bad_pure_io(x Int) Int {
    print(x)
    x
}
"#,
    },
    IllegalPairControl {
        name: "ghost_x_unguarded_while",
        pair_desc: "Ghost × WhileBounded (missing decreases)",
        expected_code: "E0433",
        src: r#"
pub ghost fn bad_ghost_loop(n Int) Int {
    var i = 0
    while i < n {
        i += 1
    }
    i
}
"#,
    },
    IllegalPairControl {
        name: "record_where_x_broken_invariant",
        pair_desc: "FlatRecord(where) × Unsealed mutation",
        expected_code: "E0421",
        src: r#"
pub record Ordered { lo Int, hi Int } where lo <= hi
pub fn bad_mutate(x Ordered) Ordered {
    var o = x
    o.lo = o.hi + 5
    o
}
"#,
    },
    IllegalPairControl {
        name: "local_list_x_oob_index",
        pair_desc: "LocalList × Checkfree out-of-bounds index",
        expected_code: "E0622",
        src: r#"
import std.verify
@verify.checkfree
pub pure fn bad_oob() Int {
    let xs = [10, 20, 30]
    xs[5]
}
"#,
    },
    IllegalPairControl {
        name: "pure_closure_x_false_ensures",
        pair_desc: "PureClosure × Broken postcondition",
        expected_code: "V1004",
        src: r#"
pub pure fn bad_closure(x Int where self >= 0 && self <= 10) Int
    ensures result == x + 10
{
    let f = |v Int| v + 1
    f(x)
}
"#,
    },
];

/// Summary included in `CompletenessReport` and rendered to `docs/completeness-matrix.md`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PairwiseSummary {
    pub dimensions: Vec<(String, usize)>,
    pub total_legal_2way_pairs: usize,
    pub covered_2way_pairs: usize,
    pub legal_case_count: usize,
    pub illegal_negative_controls: usize,
}

type PairKey = (u8, u8, u8, u8);

fn tuple_pairs(c: usize, s: usize, o: usize, g: usize) -> [PairKey; 6] {
    [
        (0, c as u8, 1, s as u8),
        (0, c as u8, 2, o as u8),
        (0, c as u8, 3, g as u8),
        (1, s as u8, 2, o as u8),
        (1, s as u8, 3, g as u8),
        (2, o as u8, 3, g as u8),
    ]
}

/// Deterministic greedy 2-way pairwise covering array generator (IPO/set-cover style).
/// Covers 100.0% of all 2-way pairs across `(MirControl, MirShape, MirOp, MirGuard)` with
/// zero randomness and minimal test count (~35 compact functions).
pub fn build_mir_pairwise_covering_array() -> (Vec<PairwiseCase>, PairwiseSummary) {
    let mut universe: BTreeSet<PairKey> = BTreeSet::new();
    let mut candidates: Vec<(usize, usize, usize, usize)> = Vec::new();
    for ci in 0..MirControl::ALL.len() {
        for si in 0..MirShape::ALL.len() {
            for oi in 0..MirOp::ALL.len() {
                for gi in 0..MirGuard::ALL.len() {
                    candidates.push((ci, si, oi, gi));
                    for pk in tuple_pairs(ci, si, oi, gi) {
                        universe.insert(pk);
                    }
                }
            }
        }
    }

    let total_pairs = universe.len();
    let mut uncovered = universe;
    let mut selected: Vec<(usize, usize, usize, usize)> = Vec::new();

    while !uncovered.is_empty() {
        let mut best_cand = candidates[0];
        let mut best_gain = 0usize;
        for &cand in &candidates {
            let gain = tuple_pairs(cand.0, cand.1, cand.2, cand.3)
                .iter()
                .filter(|pk| uncovered.contains(pk))
                .count();
            if gain > best_gain {
                best_gain = gain;
                best_cand = cand;
                if gain == 6 {
                    break;
                }
            }
        }
        if best_gain == 0 {
            break;
        }
        selected.push(best_cand);
        for pk in tuple_pairs(best_cand.0, best_cand.1, best_cand.2, best_cand.3) {
            uncovered.remove(&pk);
        }
    }

    let mut cases = Vec::with_capacity(selected.len());
    for (idx, (ci, si, oi, gi)) in selected.into_iter().enumerate() {
        let control = MirControl::ALL[ci];
        let shape = MirShape::ALL[si];
        let op = MirOp::ALL[oi];
        let guard = MirGuard::ALL[gi];
        let fn_name = format!("pw_case_{:02}", idx);
        let (fn_src, expect_m3_or_m5_proved) =
            synthesize_pairwise_fn(&fn_name, control, shape, op, guard);
        cases.push(PairwiseCase {
            id: idx,
            fn_name,
            control,
            shape,
            op,
            guard,
            fn_src,
            sample_args: vec![7, 3],
            expect_m3_or_m5_proved,
        });
    }

    let summary = PairwiseSummary {
        dimensions: vec![
            ("MirControl".into(), MirControl::ALL.len()),
            ("MirShape".into(), MirShape::ALL.len()),
            ("MirOp".into(), MirOp::ALL.len()),
            ("MirGuard".into(), MirGuard::ALL.len()),
        ],
        total_legal_2way_pairs: total_pairs,
        covered_2way_pairs: total_pairs - uncovered.len(),
        legal_case_count: cases.len(),
        illegal_negative_controls: ILLEGAL_PAIR_CONTROLS.len(),
    };
    (cases, summary)
}

pub fn build_pairwise_summary() -> PairwiseSummary {
    build_mir_pairwise_covering_array().1
}

/// Synthesizes one valid, deterministic, pure, overflow-safe Taut function exercising
/// the exact `(control, shape, op, guard)` combination.
fn synthesize_pairwise_fn(
    fn_name: &str,
    control: MirControl,
    shape: MirShape,
    op: MirOp,
    guard: MirGuard,
) -> (String, bool) {
    // 1. Shape setup: produces a bounded Int value `base` in [0, 200] from `(a, b)` where a,b in [0, 20].
    let shape_setup = match shape {
        MirShape::Int64 => "let base = a + b + 5".to_string(),
        MirShape::NarrowInt => {
            "let na = (a as UInt8)\n    let nb = (b as Int16)\n    let base = (na as Int) + (nb as Int) + 5".to_string()
        }
        MirShape::UInt64 => {
            "let ua = (a as UInt64) + (4 as UInt64)\n    let ub = (b as UInt64) + (1 as UInt64)\n    let uq = (ua / ub) & (255 as UInt64)\n    let us = (ua >> 1) & (255 as UInt64)\n    let base = ((uq + us) as Int) & 255".to_string()
        }
        MirShape::FlatRecord => {
            "let rec = PwPair { a = a + 2, b = b + 3 }\n    let base = rec.a + rec.b".to_string()
        }
        MirShape::Tuple => {
            "let tup = (a + 3, b + 4)\n    let (tx, ty) = tup\n    let base = (tx & 255) + (ty & 255)".to_string()
        }
        MirShape::LocalEnum => {
            "let ev = if a >= b { PwTag.Two(a, b) } else { PwTag.One(b + 1) }\n    let base = match ev {\n        PwTag.Zero => 0\n        PwTag.One(v) => (v & 255) + 2\n        PwTag.Two(x, y) => (x & 255) + (y & 255) + 1\n    }".to_string()
        }
        MirShape::LocalList => {
            "let xs = [a + 1, b + 2, a + b + 3]\n    let base = (xs[0] & 255) + (xs[1] & 255) + (xs[2] & 255)".to_string()
        }
    };

    // 2. Operation step: transforms `base` into `step` in [0, 1200] without overflow.
    let op_step = match op {
        MirOp::CheckedArith => "let step = (base * 2) + 7".to_string(),
        MirOp::BitwiseShift => {
            "let step = ((base & 63) + ((a & 7) << 1)) >> 1".to_string()
        }
        MirOp::LocalMut => {
            "var acc = base\n    acc += 3\n    acc += b\n    let step = acc".to_string()
        }
        MirOp::HelperCall => "let step = pw_helper(base)".to_string(),
        MirOp::PureClosure => {
            "let add_b = |v Int| (v & 255) + (b & 31) + 1\n    let raw_cl = add_b(base)\n    let step = if raw_cl >= 0 && raw_cl <= 1000 { raw_cl } else { 0 }".to_string()
        }
    };

    // 3. Control-flow wrapper producing `cf_val` (always >= 0 and bounded).
    let control_body = match control {
        MirControl::Straight => "let cf_val = step + 1".to_string(),
        MirControl::IfElse => {
            "let cf_val = if a > b { step + 2 } else { step + 5 }".to_string()
        }
        MirControl::MatchInt => {
            "let cf_val = match a {\n        0 => step + 1\n        1 | 2 => step + 3\n        _ => step + 7\n    }".to_string()
        }
        MirControl::WhileBounded => {
            "var w_acc = step\n    var wi = 0\n    while wi < 4 invariant wi >= 0 && wi <= 4 && w_acc >= 0 && w_acc <= step + wi * 2 decreases 4 - wi {\n        w_acc += 2\n        wi += 1\n    }\n    let cf_val = w_acc".to_string()
        }
        MirControl::EarlyReturn => {
            if guard == MirGuard::LinearConsume {
                "if a == 0 {\n        let t_early = PwTok.open(step + 1)\n        return t_early.consume()\n    }\n    let cf_val = step + 2".to_string()
            } else {
                "if a == 0 {\n        return step + 1\n    }\n    let cf_val = step + 2".to_string()
            }
        }
    };

    // 4. Guard suffix (linear resource consumption or pure/overflow-elided return).
    let tail_block = match guard {
        MirGuard::LinearConsume => {
            "let tok = PwTok.open(cf_val)\n    tok.consume()".to_string()
        }
        MirGuard::PureContract | MirGuard::OverflowElided => "cf_val".to_string(),
    };

    // Eligibility for M3/M5 verification: non-loop DAGs without LocalList literal length inference
    // gaps, or bounded-while M3 pure-scalar cases.
    let expect_m3_or_m5_proved = match control {
        MirControl::WhileBounded => {
            matches!(shape, MirShape::Int64 | MirShape::NarrowInt)
                && matches!(op, MirOp::CheckedArith | MirOp::LocalMut | MirOp::HelperCall)
                && guard != MirGuard::LinearConsume
        }
        _ => {
            shape != MirShape::LocalList
                && guard != MirGuard::LinearConsume
        }
    };

    let src = format!(
        r#"pub pure fn {fn_name}(a Int, b Int) Int
    requires a >= 0 && a <= 20 && b >= 0 && b <= 20
    ensures result >= 0
{{
    {shape_setup}
    {op_step}
    {control_body}
    {tail_block}
}}
"#
    );
    (src, expect_m3_or_m5_proved)
}

/// Renders ALL legal 2-way pairwise cases into ONE single self-contained `.taut` module
/// with a `pub fn main() Int` checksum harness so JIT, LLVM AOT `-O2`, Post-`O2` TV, and
/// Perceus zero-leak RC audits run in a single batch compilation (`< 3s`!).
pub fn render_batched_pairwise_module() -> (String, Vec<PairwiseCase>) {
    let (cases, _) = build_mir_pairwise_covering_array();
    let mut out = String::with_capacity(16_384);
    out.push_str(PAIRWISE_PRELUDE);
    out.push('\n');
    for c in &cases {
        out.push_str(&c.fn_src);
        out.push('\n');
    }
    out.push_str("pub fn main() Int {\n    var total = 0\n");
    for c in &cases {
        let a = c.sample_args[0];
        let b = c.sample_args[1];
        out.push_str(&format!("    total = total + {}({}, {})\n", c.fn_name, a, b));
    }
    out.push_str("    total\n}\n");
    (out, cases)
}

/// Result of running the in-process Layer-2a 2-way pairwise audit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PairwiseAuditResult {
    pub summary: PairwiseSummary,
    pub legal_passed: usize,
    pub m3_m5_proved: usize,
    pub illegal_rejected: usize,
    pub expected_main_checksum: i64,
    pub failures: Vec<String>,
}

/// Executes EVERY legal 2-way pairwise case through:
///   `parse -> expand -> assert_post_expansion_closed -> check_program_strict_overflow -> MIR lower/verify -> M3/M5 -> eval_mir_fn`
/// AND EVERY explicit illegal mutual-exclusion negative control asserting `must_fail(expected_code)`.
pub fn run_pairwise_in_process_audit() -> PairwiseAuditResult {
    let (cases, summary) = build_mir_pairwise_covering_array();
    let mut failures = Vec::new();
    let mut legal_passed = 0usize;
    let mut m3_m5_proved = 0usize;
    let mut checksum: i64 = 0;

    for c in &cases {
        let full_src = format!("{}\n{}", PAIRWISE_PRELUDE, c.fn_src);
        let mut prog = match parse(&full_src) {
            Ok(p) => p,
            Err(e) => {
                failures.push(format!("{}: parse failed: {}", c.fn_name, e));
                continue;
            }
        };
        if let Err(e) = expand_program(&mut prog) {
            failures.push(format!("{}: expand failed: {:?}", c.fn_name, e));
            continue;
        }
        if let Err(e) = assert_post_expansion_closed(&prog) {
            failures.push(format!("{}: post-expansion closure violated: {:?}", c.fn_name, e));
            continue;
        }
        let rep = if c.guard == MirGuard::OverflowElided {
            check_program_strict_overflow(&prog)
        } else {
            check_program(&prog)
        };
        if !(rep.ok && rep.diagnostics.is_empty()) {
            failures.push(format!(
                "{} ({}/{}/{}/{}): AST verify failed: {:?}",
                c.fn_name,
                c.control.name(),
                c.shape.name(),
                c.op.name(),
                c.guard.name(),
                rep.diagnostics
            ));
            continue;
        }
        let mir = lower_program_to_mir(&prog);
        if let Err(e) = verify_mir_program(&mir) {
            failures.push(format!("{}: invalid MIR: {:?}", c.fn_name, e));
            continue;
        }
        if let Some(mf) = mir.functions.iter().find(|f| f.name == c.fn_name) {
            let unsup: Vec<_> = mf
                .blocks
                .iter()
                .flat_map(|bb| bb.insts.iter())
                .filter(|inst| matches!(inst, MirInst::Unsupported { .. }))
                .collect();
            if !unsup.is_empty() {
                failures.push(format!(
                    "{}: MIR lowering emitted Unsupported: {:?}",
                    c.fn_name, unsup
                ));
                continue;
            }
        }
        if c.expect_m3_or_m5_proved {
            let m3 = verify_program_via_mir(&prog);
            let proved = m3.outcome_of(&c.fn_name) == Some(&MirVerifyOutcome::Proved) || {
                let m5 = taut_prove::mir_verify::verify_program_via_mir_m5(&prog);
                m5.outcome_of(&c.fn_name) == Some(&MirVerifyOutcome::Proved)
            };
            if proved {
                m3_m5_proved += 1;
            } else {
                let m5 = taut_prove::mir_verify::verify_program_via_mir_m5(&prog);
                failures.push(format!(
                    "{} ({}/{}/{}/{}): expected M3/M5 Proved, got M3={:?}, M5={:?}",
                    c.fn_name,
                    c.control.name(),
                    c.shape.name(),
                    c.op.name(),
                    c.guard.name(),
                    m3.outcome_of(&c.fn_name),
                    m5.outcome_of(&c.fn_name),
                ));
                continue;
            }
        }
        let args: Vec<taut_mir::MirValue> = c
            .sample_args
            .iter()
            .map(|&v| taut_mir::MirValue::Int(v))
            .collect();
        match eval_mir_fn(&mir, &c.fn_name, &args).and_then(|v| v.as_i64()) {
            Ok(v) => {
                if v < 0 {
                    failures.push(format!(
                        "{}: runtime MIR eval returned {} violating `ensures result >= 0`!",
                        c.fn_name, v
                    ));
                    continue;
                }
                checksum = checksum.wrapping_add(v);
                legal_passed += 1;
            }
            Err(e) => {
                failures.push(format!("{}: eval_mir_fn failed: {}", c.fn_name, e));
            }
        }
    }

    let mut illegal_rejected = 0usize;
    for neg in ILLEGAL_PAIR_CONTROLS {
        let mut prog = match parse(neg.src) {
            Ok(p) => p,
            Err(e) => {
                if neg.expected_code.starts_with("E01") {
                    illegal_rejected += 1;
                } else {
                    failures.push(format!(
                        "negative control `{}` failed to parse (expected {}): {}",
                        neg.name, neg.expected_code, e
                    ));
                }
                continue;
            }
        };
        let _ = expand_program(&mut prog);
        let rep = check_program(&prog);
        if rep.diagnostics.iter().any(|d| d.code == neg.expected_code) {
            illegal_rejected += 1;
        } else {
            failures.push(format!(
                "negative control `{}` ({}) MUST fail with `{}`, got {:?}",
                neg.name, neg.pair_desc, neg.expected_code, rep.diagnostics
            ));
        }
    }

    PairwiseAuditResult {
        summary,
        legal_passed,
        m3_m5_proved,
        illegal_rejected,
        expected_main_checksum: checksum,
        failures,
    }
}

// =========================================================================
// 2. Deterministic Seeded Deep Nested Differential & Metamorphic Fuzzer (`--deep`)
// =========================================================================

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed ^ 0x9E37_79B9_7F4A_7C15)
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn gen_range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper.max(1)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DeepAuditReport {
    pub seed: u64,
    pub cases_requested: usize,
    pub cases_passed: usize,
    pub metamorphic_pairs_verified: usize,
    pub batched_source: String,
    pub expected_checksum: i64,
    pub failures: Vec<String>,
}

/// Runs deterministic seeded nested differential & metamorphic auditing (`taut audit-completeness --deep`).
/// Generates `cases` bounded-depth nested Taut programs (and semantically identical metamorphic twins)
/// and checks: parse, expansion closure, strict AST verify, MIR IR validity, MIR eval == twin MIR eval.
pub fn run_deep_differential_audit(seed: u64, cases: usize) -> DeepAuditReport {
    let mut rng = SplitMix64::new(seed);
    let mut passed = 0usize;
    let mut meta_verified = 0usize;
    let mut failures = Vec::new();
    let mut batch_fns = String::from(PAIRWISE_PRELUDE);
    let mut main_calls = Vec::new();
    let mut expected_checksum: i64 = 0;

    for idx in 0..cases {
        let a_in = (rng.gen_range(19) + 1) as i64;
        let b_in = (rng.gen_range(19) + 1) as i64;
        let k1 = (rng.gen_range(13) + 1) as i64;
        let k2 = (rng.gen_range(7) + 1) as i64;
        let flavor = rng.gen_range(7);
        let meta_kind = rng.gen_range(4);

        let (body_orig, body_twin) = match flavor {
            0 => {
                // Nested if-else + tuple destructuring + bitwise mask
                let orig = format!(
                    "let t = (a + {k1}, b + {k2})\n    let (x, y) = t\n    let m = if x > y {{ (x - y) + (a & 7) }} else {{ (y - x) + (b & 7) }}\n    m + {k2}"
                );
                let twin = match meta_kind {
                    0 => format!(
                        "let t = (a + {k1}, b + {k2})\n    let (x, y) = t\n    let m = if !(x > y) {{ (y - x) + (b & 7) }} else {{ (x - y) + (a & 7) }}\n    m + {k2}"
                    ),
                    1 => format!(
                        "let t = (a + {k1}, b + {k2})\n    let (x, y) = t\n    let d = if x > y {{ x - y }} else {{ y - x }}\n    let mask = if x > y {{ a & 7 }} else {{ b & 7 }}\n    (d + mask) + {k2}"
                    ),
                    2 => format!(
                        "let t = (a + {k1}, b + {k2})\n    let (x, y) = t\n    let m = if x > y {{ (x - y) + (a & 7) }} else {{ (y - x) + (b & 7) }}\n    let res = m + {k2}\n    let wrap = PwPair {{ a = res, b = 0 }}\n    wrap.a"
                    ),
                    _ => format!(
                        "let t = (a + {k1}, b + {k2})\n    let (x, y) = t\n    let m = if x > y {{ (x - y) + (a & 7) }} else {{ (y - x) + (b & 7) }}\n    ((m + {k1}) - {k1}) + {k2}"
                    ),
                };
                (orig, twin)
            }
            1 => {
                // Nested record + match + pure capture-by-value closure
                let orig = format!(
                    "let p = PwPair {{ a = a + {k1}, b = b + {k2} }}\n    let f = |z Int| (z & 255) + (p.b & 255)\n    let r = match (a & 3) {{\n        0 => f(p.a)\n        1 | 2 => f(p.a + 2)\n        _ => f(p.a + 5)\n    }}\n    if r >= 0 {{ r }} else {{ 0 }}"
                );
                let twin = format!(
                    "let p = PwPair {{ a = a + {k1}, b = b + {k2} }}\n    let r = match (a & 3) {{\n        0 => (p.a + p.b)\n        1 | 2 => ((p.a + 2) + p.b)\n        _ => ((p.a + 5) + p.b)\n    }}\n    let wrap = PwPair {{ a = r, b = 0 }}\n    wrap.a"
                );
                (orig, twin)
            }
            2 => {
                // Bounded while loop + compound assignment + narrow cast
                let trips = (rng.gen_range(5) + 2) as i64;
                let orig = format!(
                    "var acc = (a as UInt8) as Int\n    var i = 0\n    while i < {trips} invariant i >= 0 && i <= {trips} && acc >= 0 && acc <= 255 + i * 30 decreases {trips} - i {{\n        acc += (b & 15) + {k2}\n        i += 1\n    }}\n    acc"
                );
                let twin = format!(
                    "var acc = (a as UInt8) as Int\n    var i = 0\n    while i < {trips} invariant i >= 0 && i <= {trips} && acc >= 0 && acc <= 255 + i * 30 decreases {trips} - i {{\n        let step = (b & 15) + {k2}\n        acc = acc + step\n        i = i + 1\n    }}\n    (acc + {k1}) - {k1}"
                );
                (orig, twin)
            }
            3 => {
                // Local enum + nested match + helper call
                let orig = format!(
                    "let e = if a > b {{ PwTag.Two(a, b + {k1}) }} else {{ PwTag.One(a + {k2}) }}\n    let v = match e {{\n        PwTag.Zero => 0\n        PwTag.One(u) => (u & 63) + 1\n        PwTag.Two(u, w) => (u & 63) + (w & 63)\n    }}\n    pw_helper(v)"
                );
                let twin = format!(
                    "let e = if !(a > b) {{ PwTag.One(a + {k2}) }} else {{ PwTag.Two(a, b + {k1}) }}\n    let v = match e {{\n        PwTag.Two(u, w) => (w & 63) + (u & 63)\n        PwTag.One(u) => 1 + (u & 63)\n        PwTag.Zero => 0\n    }}\n    pw_helper(v)"
                );
                (orig, twin)
            }
            4 => {
                // UInt64 unsigned division/modulo/shift + local list indexing
                let orig = format!(
                    "let ua = ((a + {k1}) as UInt64)\n    let ub = ((b + 1) as UInt64)\n    let q = ((ua / ub) as Int) & 255\n    let r = ((ua % ub) as Int) & 255\n    let xs = [q, r, (q + r)]\n    (xs[0] & 255) + (xs[1] & 255) + (xs[2] & 511)"
                );
                let twin = format!(
                    "let ua = ((a + {k1}) as UInt64)\n    let ub = ((b + 1) as UInt64)\n    let q = ((ua / ub) as Int) & 255\n    let r = ((ua % ub) as Int) & 255\n    let sum_qr = q + r\n    let xs = [q, r, sum_qr]\n    ((xs[2] & 511) + (xs[1] & 255)) + (xs[0] & 255)"
                );
                (orig, twin)
            }
            5 => {
                // Known-bits bitfield pack/unpack invertibility + signed imm12 sign-extension
                let orig = format!(
                    "let packed = (a << 8) | (b + {k2})\n    let hi = packed >> 8\n    let lo = packed & 255\n    let se = ((a + {k1}) << 52) >> 52\n    hi + lo + se"
                );
                let twin = format!(
                    "let lo_v = b + {k2}\n    let hi_v = a\n    let se = a + {k1}\n    (lo_v + hi_v) + se"
                );
                (orig, twin)
            }
            _ => {
                // Linear record (`inout self` mutation + linear `consume`) + Perceus zero-leak
                let orig = format!(
                    "var tok = PwTok.open(a)\n    tok.bump(b)\n    tok.bump({k1})\n    tok.consume()"
                );
                let twin = format!(
                    "var tok = PwTok.open(a + {k1})\n    tok.bump(b)\n    tok.consume()"
                );
                (orig, twin)
            }
        };

        let fn_orig = format!("deep_{:03}_orig", idx);
        let fn_twin = format!("deep_{:03}_twin", idx);
        let decl_pair = format!(
            "pub pure fn {fn_orig}(a Int, b Int) Int\n    requires a >= 1 && a <= 20 && b >= 1 && b <= 20\n    ensures result >= 0\n{{\n    {body_orig}\n}}\n\npub pure fn {fn_twin}(a Int, b Int) Int\n    requires a >= 1 && a <= 20 && b >= 1 && b <= 20\n    ensures result >= 0\n{{\n    {body_twin}\n}}\n"
        );
        let full_src = format!("{}\n{}", PAIRWISE_PRELUDE, decl_pair);
        let mut prog = match parse(&full_src) {
            Ok(p) => p,
            Err(e) => {
                failures.push(format!("deep #{}: parse failed: {}", idx, e));
                continue;
            }
        };
        if let Err(e) = expand_program(&mut prog) {
            failures.push(format!("deep #{}: expand failed: {:?}", idx, e));
            continue;
        }
        if let Err(e) = assert_post_expansion_closed(&prog) {
            failures.push(format!("deep #{}: post-expansion closure failed: {:?}", idx, e));
            continue;
        }
        let rep = check_program(&prog);
        if !(rep.ok && rep.diagnostics.is_empty()) {
            failures.push(format!("deep #{}: AST verify failed: {:?}", idx, rep.diagnostics));
            continue;
        }
        let mir = lower_program_to_mir(&prog);
        if let Err(e) = verify_mir_program(&mir) {
            failures.push(format!("deep #{}: MIR verify failed: {:?}", idx, e));
            continue;
        }
        let args = vec![taut_mir::MirValue::Int(a_in), taut_mir::MirValue::Int(b_in)];
        let v_orig = match eval_mir_fn(&mir, &fn_orig, &args).and_then(|v| v.as_i64()) {
            Ok(v) => v,
            Err(e) => {
                failures.push(format!("deep #{} orig eval failed: {}", idx, e));
                continue;
            }
        };
        let v_twin = match eval_mir_fn(&mir, &fn_twin, &args).and_then(|v| v.as_i64()) {
            Ok(v) => v,
            Err(e) => {
                failures.push(format!("deep #{} twin eval failed: {}", idx, e));
                continue;
            }
        };
        if v_orig != v_twin {
            failures.push(format!(
                "deep #{} METAMORPHIC MISMATCH on ({}, {}): orig={} != twin={}",
                idx, a_in, b_in, v_orig, v_twin
            ));
            continue;
        }
        passed += 1;
        meta_verified += 1;
        expected_checksum = expected_checksum.wrapping_add(v_orig);
        batch_fns.push('\n');
        batch_fns.push_str(&decl_pair);
        main_calls.push(format!(
            "    total = total + {}({}, {}) + ({}({}, {}) - {}({}, {}))",
            fn_orig, a_in, b_in, fn_twin, a_in, b_in, fn_orig, a_in, b_in
        ));
    }

    batch_fns.push_str("\npub fn main() Int {\n    var total = 0\n");
    for line in main_calls {
        batch_fns.push_str(&line);
        batch_fns.push('\n');
    }
    batch_fns.push_str("    total\n}\n");

    DeepAuditReport {
        seed,
        cases_requested: cases,
        cases_passed: passed,
        metamorphic_pairs_verified: meta_verified,
        batched_source: batch_fns,
        expected_checksum,
        failures,
    }
}
