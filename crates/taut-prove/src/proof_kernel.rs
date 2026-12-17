//! Minimal Independent Proof Verification Kernel (M4 TCB Minimization).
//!
//! Zero external process dependencies (`wasm32-unknown-unknown` compatible).
//! Independently audits self-contained proof certificates (`kernel_proofs.json`) emitted by
//! `taut check --emit-proofs <dir>` and invoked via `taut verify-proofs <dir> --solver kernel`.
//!
//! Strictly Fail-Closed:
//! - Every certificate must have a valid canonical SHA-256 digest over its obligation + steps.
//! - Every certificate must contain at least one concrete proof rule step.
//! - Every rule step is checked with exact `i128` arithmetic (overflow-safe) or exact byte-level
//!   integrity matching; any invalid, unsound, or tampered step is immediately rejected.

use crate::diag::{ProofRecord, ProofTier};
use crate::smt::{ExportedProofCert, ProofAuditReport};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::path::Path;

pub const KERNEL_PROOF_FORMAT: &str = "taut-kernel-proof-cert-v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KernelCmp {
    Le,
    Lt,
    Eq,
    Ge,
    Gt,
}

/// A single integer linear inequality `sum_j (coeff_j * var_j) <= rhs` for Farkas' Lemma UNSAT auditing.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FarkasLinearLe {
    /// Sparse `(var_name, coeff)` pairs on the LHS.
    pub terms: Vec<(String, i64)>,
    pub rhs: i64,
}

/// Bit-vector operation audited by `KernelRule::BvBoundsUnsat`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KernelBvOp {
    Add,
    Sub,
    Mul,
    BitAnd,
    BitOr,
    Shl,
    Shr,
    /// Arithmetic sign-extension of a `w`-bit immediate (`(a << (bits - w)) >> (bits - w)`),
    /// where `b_lo == b_hi == w` and `1 <= w < bits`, `signed == true`.
    Sext,
}

mod serde_i128_str {
    use serde::{Deserialize, Deserializer, Serializer, de};

    pub fn serialize<S: Serializer>(val: &i128, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&val.to_string())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<i128, D::Error> {
        struct I128Visitor;
        impl<'de> de::Visitor<'de> for I128Visitor {
            type Value = i128;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("an integer or base-10 integer string")
            }
            fn visit_i64<E: de::Error>(self, v: i64) -> Result<i128, E> {
                Ok(i128::from(v))
            }
            fn visit_u64<E: de::Error>(self, v: u64) -> Result<i128, E> {
                Ok(i128::from(v))
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<i128, E> {
                v.parse::<i128>().map_err(E::custom)
            }
        }
        deserializer.deserialize_any(I128Visitor)
    }

    pub mod opt {
        use super::*;
        pub fn serialize<S: Serializer>(val: &Option<i128>, serializer: S) -> Result<S::Ok, S::Error> {
            match val {
                Some(v) => serializer.serialize_some(&v.to_string()),
                None => serializer.serialize_none(),
            }
        }
        pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Option<i128>, D::Error> {
            let opt = Option::<serde_json::Value>::deserialize(deserializer)?;
            match opt {
                None => Ok(None),
                Some(serde_json::Value::String(s)) => s.parse::<i128>().map(Some).map_err(de::Error::custom),
                Some(serde_json::Value::Number(n)) => {
                    if let Some(i) = n.as_i64() {
                        Ok(Some(i128::from(i)))
                    } else if let Some(u) = n.as_u64() {
                        Ok(Some(i128::from(u)))
                    } else {
                        Err(de::Error::custom("out-of-range integer for i128"))
                    }
                }
                Some(_) => Err(de::Error::custom("expected integer, string, or null")),
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "rule", rename_all = "snake_case")]
pub enum KernelRule {
    /// Proves `[lo, hi]` is non-empty and contained within optional `[req_lo, req_hi]`.
    IntervalContains {
        lo: i64,
        hi: i64,
        req_lo: Option<i64>,
        req_hi: Option<i64>,
    },
    /// Proves exact interval addition `[a_lo, a_hi] + [b_lo, b_hi] == [sum_lo, sum_hi]`.
    IntervalAdd {
        a_lo: i64,
        a_hi: i64,
        b_lo: i64,
        b_hi: i64,
        sum_lo: i64,
        sum_hi: i64,
    },
    /// Proves truncating modular remainder `(a + b) % modulus == r_out` from non-circular premises:
    /// - Non-trivial additive decomposition (`r1 != 0 && r2 != 0`) with sign-compatible dividend
    ///   bounds (`r_out > 0 => dividend_lo >= 0`, `r_out < 0 => dividend_hi <= 0`), OR
    /// - Exact constant dividend (`dividend_lo == Some(v) && dividend_hi == Some(v)` with `v % modulus == r_out`), OR
    /// - Universal mod-1 identity (`modulus == 1 && r_out == 0`).
    /// Circular identity placeholders (`r1 == 0 || r2 == 0` without concrete constant dividend bounds)
    /// are strictly rejected (D-11).
    CongruenceAdd {
        modulus: i64,
        r1: i64,
        r2: i64,
        r_out: i64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        dividend_lo: Option<i64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        dividend_hi: Option<i64>,
    },
    /// Proves exact linear inequality `sum(coeffs[i] * lhs_vals[i]) <cmp> rhs_bound`.
    LinearCombination {
        coeffs: Vec<i64>,
        lhs_vals: Vec<i64>,
        rhs_bound: i64,
        cmp: KernelCmp,
    },
    /// Proves array/list index bounds safety `0 <= idx_lo <= idx_hi < len_lo`.
    BoundsIndexSafe {
        idx_lo: i64,
        idx_hi: i64,
        len_lo: i64,
    },
    /// Proves octagon difference triangle inequality `(x - y) + (y - z) <= xz_hi`.
    OctagonTriangle {
        xy_hi: i64,
        yz_hi: i64,
        xz_hi: i64,
    },
    /// Proves well-founded loop/recursion termination `base_ok && 0 <= measure_after < measure_init`.
    InductionTermination {
        base_ok: bool,
        measure_init: i64,
        measure_after: i64,
    },
    /// Proves syntactic equality substitution `template.replace(lhs, rhs) == substituted`.
    EqualSubst {
        lhs: String,
        rhs: String,
        template: String,
        substituted: String,
    },
    /// Independent solver-free Farkas' Lemma UNSAT certificate for linear integer/real arithmetic:
    /// Proves that `constraints` (each `sum_j a_{i,j} x_j <= b_i`) are mutually unsatisfiable via
    /// non-negative integer multipliers `lambda_i >= 0` satisfying:
    ///   1. For every variable `x_j`: `sum_i lambda_i * a_{i,j} == 0` (exact `i128`), and
    ///   2. `sum_i lambda_i * b_i < 0` (exact `i128`), yielding `0 <= negative` (contradiction).
    FarkasUnsat {
        constraints: Vec<FarkasLinearLe>,
        multipliers: Vec<i64>,
    },
    /// Independent solver-free EUF (Equality & Uninterpreted Functions) Congruence Closure UNSAT
    /// certificate. Proves `equalities` (each `lhs == rhs` over ground first-order terms `f(a, b)`)
    /// entail `diseq.0 == diseq.1`, contradicting `diseq.0 != diseq.1`.
    EufUnsat {
        equalities: Vec<(String, String)>,
        diseq: (String, String),
    },
    /// Independent solver-free fixed-width BitVector bounds & non-wraparound UNSAT certificate.
    /// Proves that for `a in [a_lo, a_hi]` and `b in [b_lo, b_hi]` under `bits`-wide
    /// signed/unsigned semantics (`bits in {8, 16, 32, 64}`), `op(a, b)` is strictly contained
    /// in `[out_lo, out_hi]` (with zero wraparound when `require_no_wrap` is true) and disjoint
    /// from any specified forbidden region `[forbid_lo, forbid_hi]`.
    BvBoundsUnsat {
        bits: u8,
        signed: bool,
        op: KernelBvOp,
        #[serde(with = "serde_i128_str")]
        a_lo: i128,
        #[serde(with = "serde_i128_str")]
        a_hi: i128,
        #[serde(with = "serde_i128_str")]
        b_lo: i128,
        #[serde(with = "serde_i128_str")]
        b_hi: i128,
        #[serde(with = "serde_i128_str")]
        out_lo: i128,
        #[serde(with = "serde_i128_str")]
        out_hi: i128,
        require_no_wrap: bool,
        #[serde(with = "serde_i128_str::opt")]
        forbid_lo: Option<i128>,
        #[serde(with = "serde_i128_str::opt")]
        forbid_hi: Option<i128>,
        /// Optional known possible-ones bitmasks (`actual & !mask == 0`) for tight
        /// disjoint-bitfield `(a & b) == 0` and bit-OR width-fit auditing.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        a_mask: Option<u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        b_mask: Option<u64>,
    },
    /// Independent solver-free Propositional Resolution / RUP (DRAT/LRAT-style Reverse Unit
    /// Propagation) UNSAT certificate for SAT/boolean reasoning.
    ResolutionUnsat {
        clauses: Vec<Vec<i32>>,
        rup_lemmas: Vec<Vec<i32>>,
    },
    /// Independent solver-free L1 Alethe proof-checking certificate (`cvc5 --dump-proofs
    /// --proof-format-mode=alethe`): verifies every `(assume ...)` against declared `premises`
    /// and every `(step ... :rule ...)` down to the empty clause `(cl)`.
    AletheUnsat {
        premises: Vec<String>,
        script: String,
    },
    /// Binds an L1/L2 SMT proof obligation to its exact SHA-256 `.smt2` certificate on disk.
    SmtCertIntegrity {
        smt_file: String,
        sha256: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelProofCert {
    pub id: usize,
    pub obligation: String,
    pub tier: String,
    pub steps: Vec<KernelRule>,
    pub sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelProofBundle {
    pub format: String,
    pub count: usize,
    /// Total `ProofTier::L0Fast` obligations observed during verification.
    #[serde(default)]
    pub total_l0_obligations: usize,
    /// Concrete L0 certificates backed by an independently kernel-verified witness (1-to-1 primary matched).
    #[serde(default)]
    pub certified_l0_obligations: usize,
    /// L0 obligations without an extracted concrete kernel witness (honestly reported, NEVER fabricated!).
    #[serde(default)]
    pub uncertified_l0_obligations: usize,
    /// Auxiliary/extra kernel-verified L0 witnesses beyond 1-to-1 primary obligation matches
    /// (e.g. secondary `nsw` overflow/sub-goal witnesses). Tracked separately so they NEVER inflate
    /// `certified_l0_obligations`.
    #[serde(default)]
    pub auxiliary_l0_witnesses: usize,
    /// Exact 1-to-1 matched primary `ProofTier::L0Fast` obligations (<= `total_l0_obligations`, never inflated by auxiliary `nsw` witnesses).
    #[serde(default)]
    pub primary_l0_matched: usize,
    /// Primary `ProofTier::L0Fast` obligations with no direct 1-to-1 matching kernel witness.
    #[serde(default)]
    pub primary_l0_unmatched: usize,
    /// Exported SMT-LIB2 query certificates (`SmtCertIntegrity`).
    #[serde(default)]
    pub smt_obligations: usize,
    pub certificates: Vec<KernelProofCert>,
}

impl KernelProofBundle {
    /// Constructs a bundle directly from explicit kernel certificates with consistent counts.
    pub fn from_certs(certificates: Vec<KernelProofCert>) -> Self {
        let count = certificates.len();
        let smt_obligations = certificates
            .iter()
            .filter(|c| c.steps.iter().all(|s| matches!(s, KernelRule::SmtCertIntegrity { .. })))
            .count();
        let certified_l0_obligations = count.saturating_sub(smt_obligations);
        Self {
            format: KERNEL_PROOF_FORMAT.to_string(),
            count,
            total_l0_obligations: certified_l0_obligations,
            certified_l0_obligations,
            uncertified_l0_obligations: 0,
            auxiliary_l0_witnesses: 0,
            primary_l0_matched: certified_l0_obligations,
            primary_l0_unmatched: 0,
            smt_obligations,
            certificates,
        }
    }
}

/// Computes the deterministic SHA-256 commitment over a certificate's payload.
pub fn compute_kernel_cert_sha256(obligation: &str, tier: &str, steps: &[KernelRule]) -> String {
    let payload = serde_json::json!({
        "obligation": obligation,
        "tier": tier,
        "steps": steps,
    });
    let canonical = serde_json::to_vec(&payload).unwrap_or_default();
    format!("{:x}", Sha256::digest(&canonical))
}

impl KernelProofCert {
    pub fn new(id: usize, obligation: String, tier: String, steps: Vec<KernelRule>) -> Self {
        let sha256 = compute_kernel_cert_sha256(&obligation, &tier, &steps);
        Self {
            id,
            obligation,
            tier,
            steps,
            sha256,
        }
    }
}

/// Strictly checks a single `KernelRule` step with overflow-safe `i128` arithmetic.
pub fn verify_kernel_rule(rule: &KernelRule, cert_dir: Option<&Path>) -> Result<(), String> {
    match rule {
        KernelRule::IntervalContains {
            lo,
            hi,
            req_lo,
            req_hi,
        } => {
            if lo > hi {
                return Err(format!("empty/inverted interval [{}, {}]", lo, hi));
            }
            if let Some(rl) = req_lo {
                if lo < rl {
                    return Err(format!("interval lower bound {} violates required >= {}", lo, rl));
                }
            }
            if let Some(rh) = req_hi {
                if hi > rh {
                    return Err(format!("interval upper bound {} violates required <= {}", hi, rh));
                }
            }
            Ok(())
        }
        KernelRule::IntervalAdd {
            a_lo,
            a_hi,
            b_lo,
            b_hi,
            sum_lo,
            sum_hi,
        } => {
            if a_lo > a_hi || b_lo > b_hi || sum_lo > sum_hi {
                return Err("inverted interval in IntervalAdd".into());
            }
            let exp_lo = i128::from(*a_lo)
                .checked_add(i128::from(*b_lo))
                .ok_or_else(|| "i128 overflow in IntervalAdd lower bound".to_string())?;
            let exp_hi = i128::from(*a_hi)
                .checked_add(i128::from(*b_hi))
                .ok_or_else(|| "i128 overflow in IntervalAdd upper bound".to_string())?;
            if i128::from(*sum_lo) > exp_lo || i128::from(*sum_hi) < exp_hi {
                return Err(format!(
                    "IntervalAdd unsound: [{}, {}] does not contain [{}, {}]",
                    sum_lo, sum_hi, exp_lo, exp_hi
                ));
            }
            Ok(())
        }
        KernelRule::CongruenceAdd {
            modulus,
            r1,
            r2,
            r_out,
            dividend_lo,
            dividend_hi,
        } => {
            if *modulus <= 0 {
                return Err(format!("invalid non-positive modulus {}", modulus));
            }
            let m = i128::from(*modulus);
            let ro = i128::from(*r_out);
            if ro <= -m || ro >= m {
                return Err(format!(
                    "CongruenceAdd failed: remainder {} out of canonical truncating range (-{}, {})",
                    r_out, modulus, modulus
                ));
            }
            if let (Some(lo), Some(hi)) = (*dividend_lo, *dividend_hi)
                && lo > hi
            {
                return Err(format!(
                    "CongruenceAdd failed: inverted dividend bounds [{}, {}]",
                    lo, hi
                ));
            }
            // Truncating `%` sign soundness: non-zero remainders require explicit dividend sign bounds!
            if ro > 0 && !dividend_lo.is_some_and(|lo| lo >= 0) {
                return Err(format!(
                    "CongruenceAdd failed: positive truncating remainder {} requires non-negative dividend_lo >= 0",
                    r_out
                ));
            }
            if ro < 0 && !dividend_hi.is_some_and(|hi| hi <= 0) {
                return Err(format!(
                    "CongruenceAdd failed: negative truncating remainder {} requires non-positive dividend_hi <= 0",
                    r_out
                ));
            }
            let exact_dividend = match (*dividend_lo, *dividend_hi) {
                (Some(lo), Some(hi)) if lo == hi => Some(i128::from(lo)),
                _ => None,
            };
            let sum = i128::from(*r1)
                .checked_add(i128::from(*r2))
                .ok_or_else(|| "i128 overflow in CongruenceAdd".to_string())?;
            if let Some(v) = exact_dividend {
                if v % m != ro {
                    return Err(format!(
                        "CongruenceAdd failed: exact dividend {} % {} = {} != {}",
                        v, modulus, v % m, r_out
                    ));
                }
                if sum.rem_euclid(m) != ro.rem_euclid(m) {
                    return Err(format!(
                        "CongruenceAdd failed: ({} + {}) != {} (mod {})",
                        r1, r2, r_out, modulus
                    ));
                }
                return Ok(());
            }
            if m == 1 && ro == 0 {
                return Ok(());
            }
            // Reject circular placeholder certificates where either addend is congruent to `0 (mod m)`
            // without exact constant dividend evidence (D-11)!
            if i128::from(*r1).rem_euclid(m) == 0 || i128::from(*r2).rem_euclid(m) == 0 {
                return Err(format!(
                    "CongruenceAdd rejected: circular identity witness ({} + {} == {} mod {}) without exact dividend bounds (D-11)",
                    r1, r2, r_out, modulus
                ));
            }
            if sum.rem_euclid(m) != ro.rem_euclid(m) {
                return Err(format!(
                    "CongruenceAdd failed: ({} + {}) != {} (mod {})",
                    r1, r2, r_out, modulus
                ));
            }
            Ok(())
        }
        KernelRule::LinearCombination {
            coeffs,
            lhs_vals,
            rhs_bound,
            cmp,
        } => {
            if coeffs.is_empty() || coeffs.len() != lhs_vals.len() {
                return Err("LinearCombination requires non-empty equal-length coeffs and lhs_vals".into());
            }
            let mut acc: i128 = 0;
            for (c, v) in coeffs.iter().zip(lhs_vals.iter()) {
                let prod = i128::from(*c)
                    .checked_mul(i128::from(*v))
                    .ok_or_else(|| "i128 overflow in LinearCombination mul".to_string())?;
                acc = acc
                    .checked_add(prod)
                    .ok_or_else(|| "i128 overflow in LinearCombination add".to_string())?;
            }
            let rhs = i128::from(*rhs_bound);
            let ok = match cmp {
                KernelCmp::Le => acc <= rhs,
                KernelCmp::Lt => acc < rhs,
                KernelCmp::Eq => acc == rhs,
                KernelCmp::Ge => acc >= rhs,
                KernelCmp::Gt => acc > rhs,
            };
            if !ok {
                return Err(format!(
                    "LinearCombination failed: lhs={} {:?} rhs={}",
                    acc, cmp, rhs_bound
                ));
            }
            Ok(())
        }
        KernelRule::BoundsIndexSafe {
            idx_lo,
            idx_hi,
            len_lo,
        } => {
            if *idx_lo < 0 || *idx_lo > *idx_hi || *idx_hi >= *len_lo {
                return Err(format!(
                    "BoundsIndexSafe failed: idx=[{}, {}], len_lo={}",
                    idx_lo, idx_hi, len_lo
                ));
            }
            Ok(())
        }
        KernelRule::OctagonTriangle {
            xy_hi,
            yz_hi,
            xz_hi,
        } => {
            let sum = i128::from(*xy_hi)
                .checked_add(i128::from(*yz_hi))
                .ok_or_else(|| "i128 overflow in OctagonTriangle".to_string())?;
            if sum > i128::from(*xz_hi) {
                return Err(format!(
                    "OctagonTriangle failed: {} + {} = {} > {}",
                    xy_hi, yz_hi, sum, xz_hi
                ));
            }
            Ok(())
        }
        KernelRule::InductionTermination {
            base_ok,
            measure_init,
            measure_after,
        } => {
            if !*base_ok || *measure_init < 0 || *measure_after < 0 || *measure_after >= *measure_init
            {
                return Err(format!(
                    "InductionTermination failed: base_ok={}, init={}, after={}",
                    base_ok, measure_init, measure_after
                ));
            }
            Ok(())
        }
        KernelRule::EqualSubst {
            lhs,
            rhs,
            template,
            substituted,
        } => {
            if lhs.is_empty() {
                return Err("EqualSubst lhs cannot be empty".into());
            }
            if template.replace(lhs.as_str(), rhs.as_str()) != *substituted {
                return Err("EqualSubst failed: substituted term mismatch".into());
            }
            Ok(())
        }
        KernelRule::FarkasUnsat {
            constraints,
            multipliers,
        } => {
            if constraints.is_empty() || constraints.len() != multipliers.len() {
                return Err("FarkasUnsat requires non-empty equal-length constraints and multipliers".into());
            }
            let mut combined_vars: std::collections::BTreeMap<&str, i128> =
                std::collections::BTreeMap::new();
            let mut combined_rhs: i128 = 0;
            for (idx, (c, &lam)) in constraints.iter().zip(multipliers.iter()).enumerate() {
                if lam < 0 {
                    return Err(format!(
                        "FarkasUnsat failed: multiplier #{} is negative ({})",
                        idx + 1,
                        lam
                    ));
                }
                let l128 = i128::from(lam);
                let rhs_prod = l128
                    .checked_mul(i128::from(c.rhs))
                    .ok_or_else(|| "i128 overflow in FarkasUnsat rhs product".to_string())?;
                combined_rhs = combined_rhs
                    .checked_add(rhs_prod)
                    .ok_or_else(|| "i128 overflow in FarkasUnsat rhs sum".to_string())?;
                for (var, coeff) in &c.terms {
                    if var.is_empty() {
                        return Err("FarkasUnsat variable name cannot be empty".into());
                    }
                    let prod = l128
                        .checked_mul(i128::from(*coeff))
                        .ok_or_else(|| "i128 overflow in FarkasUnsat term product".to_string())?;
                    let entry = combined_vars.entry(var.as_str()).or_insert(0);
                    *entry = entry
                        .checked_add(prod)
                        .ok_or_else(|| "i128 overflow in FarkasUnsat term sum".to_string())?;
                }
            }
            for (var, coeff_sum) in combined_vars {
                if coeff_sum != 0 {
                    return Err(format!(
                        "FarkasUnsat failed: variable `{}` does not cancel (sum={})",
                        var, coeff_sum
                    ));
                }
            }
            if combined_rhs >= 0 {
                return Err(format!(
                    "FarkasUnsat failed: combined RHS {} is not strictly negative (no contradiction)",
                    combined_rhs
                ));
            }
            Ok(())
        }
        KernelRule::EufUnsat { equalities, diseq } => {
            verify_euf_congruence_unsat(equalities, diseq)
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
        } => verify_bv_bounds_unsat(
            *bits,
            *signed,
            *op,
            *a_lo,
            *a_hi,
            *b_lo,
            *b_hi,
            *out_lo,
            *out_hi,
            *require_no_wrap,
            *forbid_lo,
            *forbid_hi,
            *a_mask,
            *b_mask,
        ),
        KernelRule::ResolutionUnsat {
            clauses,
            rup_lemmas,
        } => verify_resolution_rup_unsat(clauses, rup_lemmas),
        KernelRule::AletheUnsat { premises, script } => {
            crate::alethe::verify_alethe_script(premises, script).map(|_| ())
        }
        KernelRule::SmtCertIntegrity { smt_file, sha256 } => {
            if Path::new(smt_file).file_name().and_then(|s| s.to_str()) != Some(smt_file.as_str()) {
                return Err(format!("invalid certificate filename `{}`", smt_file));
            }
            if sha256.len() != 64 || !sha256.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err(format!("malformed SHA-256 digest for `{}`", smt_file));
            }
            let Some(dir) = cert_dir else {
                return Err("SmtCertIntegrity requires certificate directory context".into());
            };
            let bytes = std::fs::read(dir.join(smt_file))
                .map_err(|e| format!("failed to read `{}`: {}", smt_file, e))?;
            let actual = format!("{:x}", Sha256::digest(&bytes));
            if actual != *sha256 {
                return Err(format!(
                    "SHA-256 mismatch for `{}`: expected {}, got {}",
                    smt_file, sha256, actual
                ));
            }
            let text = String::from_utf8_lossy(&bytes);
            if !text.contains("(check-sat") {
                return Err(format!("`{}` missing `(check-sat)` command", smt_file));
            }
            Ok(())
        }
    }
}

/// Strictly verifies a complete `KernelProofCert` (Fail-Closed).
pub fn verify_kernel_cert(cert: &KernelProofCert, cert_dir: Option<&Path>) -> Result<(), String> {
    if cert.steps.is_empty() {
        return Err(format!("cert #{}: empty proof steps (Fail-Closed)", cert.id));
    }
    let expected_sha = compute_kernel_cert_sha256(&cert.obligation, &cert.tier, &cert.steps);
    if cert.sha256 != expected_sha {
        return Err(format!(
            "cert #{}: certificate SHA-256 tampered (expected {}, got {})",
            cert.id, expected_sha, cert.sha256
        ));
    }
    for (idx, step) in cert.steps.iter().enumerate() {
        verify_kernel_rule(step, cert_dir)
            .map_err(|e| format!("cert #{} step {}: {}", cert.id, idx + 1, e))?;
    }
    Ok(())
}

/// Builds a self-contained `KernelProofBundle` from recorded `ProofRecord`s, exported `.smt2` certs,
/// and concrete in-process `FarkasUnsat` / algebraic `KernelRule` witnesses.
pub fn build_kernel_proof_bundle_with_witnesses(
    proofs: &[ProofRecord],
    smt_certs: &[ExportedProofCert],
    witnesses: &[(String, KernelRule)],
) -> KernelProofBundle {
    let mut certs = Vec::new();
    let mut next_id = 1usize;
    let total_l0_obligations = proofs
        .iter()
        .filter(|p| matches!(p.tier, ProofTier::L0Fast))
        .count();

    let mut witness_counts: std::collections::BTreeMap<String, usize> =
        std::collections::BTreeMap::new();
    let mut wi = 0usize;
    while wi < witnesses.len() {
        let (obligation, rule) = &witnesses[wi];
        // Pair bidirectional equality Farkas witnesses `(ob [<=], r1)` + `(ob [>=], r2)` into
        // ONE multi-step `KernelProofCert { obligation: ob, steps: [r1, r2] }` so offline replay
        // verifies BOTH `lhs <= rhs` and `rhs <= lhs` for the equality obligation!
        if let Some(base_ob) = obligation.strip_suffix(" [<=]")
            && wi + 1 < witnesses.len()
            && let Some(base_ob2) = witnesses[wi + 1].0.strip_suffix(" [>=]")
            && base_ob == base_ob2
            && verify_kernel_rule(rule, None).is_ok()
            && verify_kernel_rule(&witnesses[wi + 1].1, None).is_ok()
        {
            *witness_counts.entry(base_ob.to_string()).or_insert(0) += 1;
            certs.push(KernelProofCert::new(
                next_id,
                base_ob.to_string(),
                "L0-FarkasKernel".into(),
                vec![rule.clone(), witnesses[wi + 1].1.clone()],
            ));
            next_id += 1;
            wi += 2;
            continue;
        }
        if verify_kernel_rule(rule, None).is_ok() {
            let tier_label = match rule {
                KernelRule::FarkasUnsat { .. } => "L0-FarkasKernel",
                KernelRule::BvBoundsUnsat { .. } => "L0-BvKernel",
                KernelRule::EufUnsat { .. } => "L0-EufKernel",
                KernelRule::ResolutionUnsat { .. } => "L0-ResolutionKernel",
                KernelRule::IntervalContains { .. } | KernelRule::IntervalAdd { .. } => {
                    "L0-IntervalKernel"
                }
                KernelRule::CongruenceAdd { .. } => "L0-CongruenceKernel",
                KernelRule::LinearCombination { .. } => "L0-LinearKernel",
                KernelRule::BoundsIndexSafe { .. } => "L0-BoundsKernel",
                KernelRule::OctagonTriangle { .. } => "L0-OctagonKernel",
                KernelRule::InductionTermination { .. } => "L0-InductionKernel",
                KernelRule::EqualSubst { .. } => "L0-SubstKernel",
                KernelRule::AletheUnsat { .. } => "L1-AletheKernel",
                KernelRule::SmtCertIntegrity { .. } => "L1/L2-SMT",
            };
            let norm_ob = obligation
                .strip_prefix("EUF congruence: ")
                .or_else(|| obligation.strip_prefix("SAT/RUP resolution: "))
                .unwrap_or(obligation.as_str())
                .to_string();
            *witness_counts.entry(norm_ob).or_insert(0) += 1;
            certs.push(KernelProofCert::new(
                next_id,
                obligation.clone(),
                tier_label.into(),
                vec![rule.clone()],
            ));
            next_id += 1;
        }
        wi += 1;
    }
    let total_l0_witnesses = certs.len();
    let mut primary_l0_matched = 0usize;
    for p in proofs.iter().filter(|p| matches!(p.tier, ProofTier::L0Fast)) {
        if let Some(cnt) = witness_counts.get_mut(&p.obligation) {
            if *cnt > 0 {
                *cnt -= 1;
                primary_l0_matched += 1;
            }
        }
    }
    let primary_l0_unmatched = total_l0_obligations.saturating_sub(primary_l0_matched);
    // Derive primary certification strictly from 1-to-1 matched obligations; track any extra
    // witnesses (duplicate or auxiliary sub-goal witnesses) separately so primary coverage is
    // never overstated!
    let certified_l0_obligations = primary_l0_matched;
    let uncertified_l0_obligations = primary_l0_unmatched;
    let auxiliary_l0_witnesses = total_l0_witnesses.saturating_sub(primary_l0_matched);

    for sc in smt_certs {
        let prefix = &sc.sha256[..12.min(sc.sha256.len())];
        let fname = format!("vc_{:04}_{}.smt2", sc.index, prefix);
        let file_sha = format!("{:x}", Sha256::digest(sc.smtlib2.as_bytes()));
        certs.push(KernelProofCert::new(
            next_id,
            format!("SMT-LIB2 certificate `{}` (expected unsat)", fname),
            "L1/L2-SMT".into(),
            vec![KernelRule::SmtCertIntegrity {
                smt_file: fname,
                sha256: file_sha,
            }],
        ));
        next_id += 1;
    }
    let smt_obligations = smt_certs.len();

    KernelProofBundle {
        format: KERNEL_PROOF_FORMAT.to_string(),
        count: certs.len(),
        total_l0_obligations,
        certified_l0_obligations,
        uncertified_l0_obligations,
        auxiliary_l0_witnesses,
        primary_l0_matched,
        primary_l0_unmatched,
        smt_obligations,
        certificates: certs,
    }
}

/// Builds a self-contained `KernelProofBundle` from recorded `ProofRecord`s and exported `.smt2` certs.
pub fn build_kernel_proof_bundle(
    proofs: &[ProofRecord],
    smt_certs: &[ExportedProofCert],
) -> KernelProofBundle {
    build_kernel_proof_bundle_with_witnesses(proofs, smt_certs, &[])
}

/// Exports `kernel_proofs.json` into `dir` alongside SMT-LIB2 certificates (including real Farkas witnesses).
pub fn export_kernel_proof_bundle_with_witnesses(
    dir: &Path,
    proofs: &[ProofRecord],
    smt_certs: &[ExportedProofCert],
    witnesses: &[(String, KernelRule)],
) -> Result<usize, String> {
    std::fs::create_dir_all(dir)
        .map_err(|e| format!("failed to create proof dir `{}`: {}", dir.display(), e))?;
    let bundle = build_kernel_proof_bundle_with_witnesses(proofs, smt_certs, witnesses);
    let count = bundle.count;
    let json = serde_json::to_string_pretty(&bundle)
        .map_err(|e| format!("failed to serialize kernel proof bundle: {}", e))?;
    std::fs::write(dir.join("kernel_proofs.json"), json)
        .map_err(|e| format!("failed to write kernel_proofs.json: {}", e))?;
    Ok(count)
}

/// Exports `kernel_proofs.json` into `dir` alongside SMT-LIB2 certificates.
pub fn export_kernel_proof_bundle(
    dir: &Path,
    proofs: &[ProofRecord],
    smt_certs: &[ExportedProofCert],
) -> Result<usize, String> {
    export_kernel_proof_bundle_with_witnesses(dir, proofs, smt_certs, &[])
}

/// Audits `kernel_proofs.json` inside `dir` using ONLY the minimal in-process Rust kernel (zero external binaries).
pub fn verify_kernel_proof_bundle_dir(dir: &Path) -> Result<ProofAuditReport, String> {
    let path = dir.join("kernel_proofs.json");
    let raw = std::fs::read_to_string(&path)
        .map_err(|e| format!("failed to read `{}`: {}", path.display(), e))?;
    let bundle: KernelProofBundle =
        serde_json::from_str(&raw).map_err(|e| format!("invalid kernel_proofs.json: {}", e))?;
    if bundle.format != KERNEL_PROOF_FORMAT {
        return Err(format!("unknown kernel proof format `{}`", bundle.format));
    }
    if bundle.count != bundle.certificates.len() {
        return Err(format!(
            "kernel proof count mismatch: header={}, actual={}",
            bundle.count,
            bundle.certificates.len()
        ));
    }
    let mut verified = 0usize;
    let mut failed = Vec::new();
    for cert in &bundle.certificates {
        match verify_kernel_cert(cert, Some(dir)) {
            Ok(()) => verified += 1,
            Err(e) => failed.push(e),
        }
    }
    Ok(ProofAuditReport {
        ok: failed.is_empty(),
        solver: "taut-kernel-v1".to_string(),
        total: bundle.certificates.len(),
        verified,
        failed,
        lean_state: crate::diag::LeanReceiptState::NotGenerated,
        theorem_axioms: std::collections::BTreeMap::new(),
    })
}

// =========================================================================
// Independent EUF Congruence Closure & BitVector Bounds Auditors (Zero-Dep)
// =========================================================================

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct EufTerm {
    sym: String,
    args: Vec<EufTerm>,
}

fn parse_euf_term(src: &str) -> Result<EufTerm, String> {
    let bytes = src.as_bytes();
    let mut pos = 0usize;

    fn skip_ws(b: &[u8], p: &mut usize) {
        while *p < b.len() && b[*p].is_ascii_whitespace() {
            *p += 1;
        }
    }

    fn parse_rec(b: &[u8], p: &mut usize, depth: usize) -> Result<EufTerm, String> {
        if depth > 64 {
            return Err("EufUnsat term nesting depth limit exceeded".into());
        }
        skip_ws(b, p);
        let start = *p;
        while *p < b.len()
            && (b[*p].is_ascii_alphanumeric() || matches!(b[*p], b'_' | b'.' | b'-'))
        {
            *p += 1;
        }
        if *p == start {
            return Err(format!("EufUnsat expected symbol at byte offset {}", *p));
        }
        let sym = std::str::from_utf8(&b[start..*p])
            .map_err(|_| "EufUnsat non-UTF8 term".to_string())?
            .to_string();
        skip_ws(b, p);
        let mut args = Vec::new();
        if *p < b.len() && b[*p] == b'(' {
            *p += 1;
            skip_ws(b, p);
            if *p < b.len() && b[*p] == b')' {
                *p += 1;
            } else {
                loop {
                    args.push(parse_rec(b, p, depth + 1)?);
                    skip_ws(b, p);
                    if *p < b.len() && b[*p] == b',' {
                        *p += 1;
                        continue;
                    }
                    if *p < b.len() && b[*p] == b')' {
                        *p += 1;
                        break;
                    }
                    return Err(format!(
                        "EufUnsat expected `,` or `)` at byte offset {}",
                        *p
                    ));
                }
            }
        }
        Ok(EufTerm { sym, args })
    }

    let term = parse_rec(bytes, &mut pos, 0)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() {
        return Err(format!(
            "EufUnsat trailing garbage `{}` in term `{}`",
            &src[pos..],
            src
        ));
    }
    Ok(term)
}

fn verify_euf_congruence_unsat(
    equalities: &[(String, String)],
    diseq: &(String, String),
) -> Result<(), String> {
    if equalities.is_empty() {
        return Err("EufUnsat requires at least one ground equality premise".into());
    }
    let mut term_ids: std::collections::BTreeMap<EufTerm, usize> = std::collections::BTreeMap::new();
    let mut apps: Vec<(usize, String, Vec<usize>)> = Vec::new();

    fn intern(
        t: &EufTerm,
        term_ids: &mut std::collections::BTreeMap<EufTerm, usize>,
        apps: &mut Vec<(usize, String, Vec<usize>)>,
    ) -> usize {
        if let Some(&id) = term_ids.get(t) {
            return id;
        }
        let arg_ids: Vec<usize> = t.args.iter().map(|a| intern(a, term_ids, apps)).collect();
        let id = term_ids.len();
        term_ids.insert(t.clone(), id);
        if !arg_ids.is_empty() {
            apps.push((id, t.sym.clone(), arg_ids));
        }
        id
    }

    let mut eq_pairs = Vec::with_capacity(equalities.len());
    for (lhs_s, rhs_s) in equalities {
        let lt = parse_euf_term(lhs_s)?;
        let rt = parse_euf_term(rhs_s)?;
        let lid = intern(&lt, &mut term_ids, &mut apps);
        let rid = intern(&rt, &mut term_ids, &mut apps);
        eq_pairs.push((lid, rid));
    }
    let d_lhs = intern(&parse_euf_term(&diseq.0)?, &mut term_ids, &mut apps);
    let d_rhs = intern(&parse_euf_term(&diseq.1)?, &mut term_ids, &mut apps);

    let mut parent: Vec<usize> = (0..term_ids.len()).collect();
    fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    fn uf_union(parent: &mut [usize], a: usize, b: usize) -> bool {
        let ra = uf_find(parent, a);
        let rb = uf_find(parent, b);
        if ra == rb {
            return false;
        }
        if ra < rb {
            parent[rb] = ra;
        } else {
            parent[ra] = rb;
        }
        true
    }

    for (a, b) in eq_pairs {
        uf_union(&mut parent, a, b);
    }

    // Fixed-point Congruence Closure: `args1 == args2 => f(args1) == f(args2)`.
    loop {
        let mut changed = false;
        let mut sig_table: std::collections::BTreeMap<(&str, Vec<usize>), usize> =
            std::collections::BTreeMap::new();
        for (id, sym, arg_ids) in &apps {
            let canon_args: Vec<usize> = arg_ids.iter().map(|&a| uf_find(&mut parent, a)).collect();
            if let Some(&prev_id) = sig_table.get(&(sym.as_str(), canon_args.clone())) {
                if uf_union(&mut parent, prev_id, *id) {
                    changed = true;
                }
            } else {
                sig_table.insert((sym.as_str(), canon_args), *id);
            }
        }
        if !changed {
            break;
        }
    }

    if uf_find(&mut parent, d_lhs) != uf_find(&mut parent, d_rhs) {
        return Err(format!(
            "EufUnsat failed: equalities do not entail `{} == {}`",
            diseq.0, diseq.1
        ));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn verify_bv_bounds_unsat(
    bits: u8,
    signed: bool,
    op: KernelBvOp,
    a_lo: i128,
    a_hi: i128,
    b_lo: i128,
    b_hi: i128,
    out_lo: i128,
    out_hi: i128,
    require_no_wrap: bool,
    forbid_lo: Option<i128>,
    forbid_hi: Option<i128>,
    a_mask: Option<u64>,
    b_mask: Option<u64>,
) -> Result<(), String> {
    if !matches!(bits, 8 | 16 | 32 | 64) {
        return Err(format!("BvBoundsUnsat unsupported bit-width {}", bits));
    }
    let (dom_lo, dom_hi): (i128, i128) = if signed {
        let half = 1i128 << (bits - 1);
        (-half, half - 1)
    } else {
        (0, (1i128 << bits) - 1)
    };
    if a_lo > a_hi || b_lo > b_hi || out_lo > out_hi {
        return Err("BvBoundsUnsat inverted interval".into());
    }
    if a_lo < dom_lo || a_hi > dom_hi || b_lo < dom_lo || b_hi > dom_hi {
        return Err(format!(
            "BvBoundsUnsat operand interval exceeds {}-bit {} domain [{}, {}]",
            bits,
            if signed { "signed" } else { "unsigned" },
            dom_lo,
            dom_hi
        ));
    }
    if out_lo < dom_lo || out_hi > dom_hi {
        return Err(format!(
            "BvBoundsUnsat claimed output [{}, {}] exceeds {}-bit domain [{}, {}]",
            out_lo, out_hi, bits, dom_lo, dom_hi
        ));
    }
    if let Some(ma) = a_mask {
        if a_lo < 0 || i128::from(ma) > dom_hi || a_hi > i128::from(ma) {
            return Err("BvBoundsUnsat invalid a_mask for operand interval/domain".into());
        }
        if a_lo == a_hi && ((a_lo as u64) & !ma) != 0 {
            return Err("BvBoundsUnsat a_mask inconsistent with constant a".into());
        }
    }
    if let Some(mb) = b_mask {
        if b_lo < 0 || i128::from(mb) > dom_hi || b_hi > i128::from(mb) {
            return Err("BvBoundsUnsat invalid b_mask for operand interval/domain".into());
        }
        if b_lo == b_hi && ((b_lo as u64) & !mb) != 0 {
            return Err("BvBoundsUnsat b_mask inconsistent with constant b".into());
        }
    }

    let (exact_lo, exact_hi): (i128, i128) = match op {
        KernelBvOp::Add => {
            let lo = a_lo
                .checked_add(b_lo)
                .ok_or_else(|| "i128 overflow in BvBoundsUnsat Add lo".to_string())?;
            let hi = a_hi
                .checked_add(b_hi)
                .ok_or_else(|| "i128 overflow in BvBoundsUnsat Add hi".to_string())?;
            (lo, hi)
        }
        KernelBvOp::Sub => {
            let lo = a_lo
                .checked_sub(b_hi)
                .ok_or_else(|| "i128 overflow in BvBoundsUnsat Sub lo".to_string())?;
            let hi = a_hi
                .checked_sub(b_lo)
                .ok_or_else(|| "i128 overflow in BvBoundsUnsat Sub hi".to_string())?;
            (lo, hi)
        }
        KernelBvOp::Mul => {
            let corners = [
                a_lo.checked_mul(b_lo),
                a_lo.checked_mul(b_hi),
                a_hi.checked_mul(b_lo),
                a_hi.checked_mul(b_hi),
            ];
            let mut lo = i128::MAX;
            let mut hi = i128::MIN;
            for c in corners {
                let v = c.ok_or_else(|| "i128 overflow in BvBoundsUnsat Mul".to_string())?;
                if v < lo {
                    lo = v;
                }
                if v > hi {
                    hi = v;
                }
            }
            (lo, hi)
        }
        KernelBvOp::BitAnd => {
            if a_lo < 0 || b_lo < 0 {
                return Err("BvBoundsUnsat BitAnd requires non-negative operand bounds".into());
            }
            if a_lo == a_hi && b_lo == b_hi {
                let v = a_lo & b_lo;
                (v, v)
            } else {
                let mut hi = a_hi.min(b_hi);
                if let (Some(ma), Some(mb)) = (a_mask, b_mask) {
                    hi = hi.min(i128::from(ma & mb));
                }
                (0, hi)
            }
        }
        KernelBvOp::BitOr => {
            if a_lo < 0 || b_lo < 0 {
                return Err("BvBoundsUnsat BitOr requires non-negative operand bounds".into());
            }
            if a_lo == a_hi && b_lo == b_hi {
                let v = a_lo | b_lo;
                (v, v)
            } else {
                let hi_bits = (a_hi as u128) | (b_hi as u128);
                let upper_mask = if hi_bits == 0 {
                    0i128
                } else {
                    let lead = 128 - hi_bits.leading_zeros();
                    ((1u128 << lead) - 1) as i128
                };
                let mut hi = upper_mask.min(dom_hi);
                if let (Some(ma), Some(mb)) = (a_mask, b_mask) {
                    hi = hi.min(i128::from(ma | mb)).min(dom_hi);
                }
                (a_lo.max(b_lo), hi)
            }
        }
        KernelBvOp::Shl => {
            if a_lo < 0 || b_lo < 0 || b_hi >= i128::from(bits) {
                return Err(format!(
                    "BvBoundsUnsat Shl requires non-negative LHS and shift in [0, {})",
                    bits
                ));
            }
            let lo = a_lo
                .checked_shl(b_lo as u32)
                .ok_or_else(|| "i128 overflow in BvBoundsUnsat Shl lo".to_string())?;
            let hi = a_hi
                .checked_shl(b_hi as u32)
                .ok_or_else(|| "i128 overflow in BvBoundsUnsat Shl hi".to_string())?;
            (lo, hi)
        }
        KernelBvOp::Shr => {
            if a_lo < 0 || b_lo < 0 || b_hi >= i128::from(bits) {
                return Err(format!(
                    "BvBoundsUnsat Shr requires non-negative LHS and shift in [0, {})",
                    bits
                ));
            }
            (a_lo >> (b_hi as u32), a_hi >> (b_lo as u32))
        }
        KernelBvOp::Sext => {
            if !signed || b_lo != b_hi || b_lo < 1 || b_lo >= i128::from(bits) {
                return Err(format!(
                    "BvBoundsUnsat Sext requires signed domain and exact width w in [1, {})",
                    bits
                ));
            }
            let w = b_lo as u32;
            let half = 1i128 << (w - 1);
            let sext_lo = -half;
            let sext_hi = half - 1;
            if a_lo >= sext_lo && a_hi <= sext_hi {
                (a_lo, a_hi)
            } else {
                (sext_lo, sext_hi)
            }
        }
    };

    let (wrapped_lo, wrapped_hi) = if exact_lo >= dom_lo && exact_hi <= dom_hi {
        (exact_lo, exact_hi)
    } else if require_no_wrap {
        return Err(format!(
            "BvBoundsUnsat wraparound detected: mathematical range [{}, {}] escapes {}-bit domain [{}, {}]",
            exact_lo, exact_hi, bits, dom_lo, dom_hi
        ));
    } else if !signed && matches!(op, KernelBvOp::Add | KernelBvOp::Sub) {
        let modulus = 1i128 << bits;
        if exact_hi - exact_lo >= modulus {
            return Err("BvBoundsUnsat modular interval spans full bit-width".into());
        }
        let w_lo = exact_lo.rem_euclid(modulus);
        let w_hi = exact_hi.rem_euclid(modulus);
        if w_lo > w_hi {
            return Err(format!(
                "BvBoundsUnsat wrapped interval splits across modulus boundary ({} > {})",
                w_lo, w_hi
            ));
        }
        (w_lo, w_hi)
    } else {
        return Err(format!(
            "BvBoundsUnsat range [{}, {}] exceeds domain [{}, {}] without single-interval wrap proof",
            exact_lo, exact_hi, dom_lo, dom_hi
        ));
    };

    if out_lo > wrapped_lo || out_hi < wrapped_hi {
        return Err(format!(
            "BvBoundsUnsat unsound output bound: [{}, {}] does not contain [{}, {}]",
            out_lo, out_hi, wrapped_lo, wrapped_hi
        ));
    }

    match (forbid_lo, forbid_hi) {
        (Some(flo), Some(fhi)) => {
            if flo > fhi {
                return Err("BvBoundsUnsat inverted forbidden region".into());
            }
            if !(out_hi < flo || out_lo > fhi) {
                return Err(format!(
                    "BvBoundsUnsat failed: output [{}, {}] overlaps forbidden region [{}, {}]",
                    out_lo, out_hi, flo, fhi
                ));
            }
        }
        (Some(_), None) | (None, Some(_)) => {
            return Err("BvBoundsUnsat must specify both forbid_lo and forbid_hi or neither".into());
        }
        (None, None) => {}
    }

    Ok(())
}

/// Solver-free Reverse Unit Propagation (RUP / DRAT-style) UNSAT checker.
/// Independently verifies propositional conflict proofs with zero external solver dependencies.
fn verify_resolution_rup_unsat(
    clauses: &[Vec<i32>],
    rup_lemmas: &[Vec<i32>],
) -> Result<(), String> {
    if clauses.is_empty() {
        return Err("ResolutionUnsat requires at least one input clause".into());
    }
    if rup_lemmas.is_empty() {
        return Err("ResolutionUnsat requires at least one derived RUP lemma ending in []".into());
    }
    for (ci, c) in clauses.iter().enumerate() {
        if c.iter().any(|&lit| lit == 0 || lit == i32::MIN) {
            return Err(format!(
                "ResolutionUnsat clause #{} contains invalid literal 0/i32::MIN",
                ci
            ));
        }
    }
    for (li, l) in rup_lemmas.iter().enumerate() {
        if l.iter().any(|&lit| lit == 0 || lit == i32::MIN) {
            return Err(format!(
                "ResolutionUnsat lemma #{} contains invalid literal 0/i32::MIN",
                li
            ));
        }
    }

    let mut db: Vec<Vec<i32>> = clauses.to_vec();
    let mut derived_empty = false;

    for (step_idx, lemma) in rup_lemmas.iter().enumerate() {
        let mut assignment: std::collections::BTreeMap<i32, bool> = std::collections::BTreeMap::new();
        let mut conflict = false;
        for &lit in lemma {
            let var = lit.abs();
            let want_val = lit < 0;
            if let Some(&prev) = assignment.get(&var) {
                if prev != want_val {
                    conflict = true;
                    break;
                }
            } else {
                assignment.insert(var, want_val);
            }
        }

        while !conflict {
            let mut propagated = false;
            for clause in &db {
                let mut satisfied = false;
                let mut unassigned_lit: Option<i32> = None;
                let mut unassigned_count = 0usize;
                for &lit in clause {
                    let var = lit.abs();
                    match assignment.get(&var) {
                        Some(&val) => {
                            let lit_true = if lit > 0 { val } else { !val };
                            if lit_true {
                                satisfied = true;
                                break;
                            }
                        }
                        None => {
                            unassigned_lit = Some(lit);
                            unassigned_count += 1;
                            if unassigned_count > 1 {
                                break;
                            }
                        }
                    }
                }
                if satisfied {
                    continue;
                }
                if unassigned_count == 0 {
                    conflict = true;
                    break;
                }
                if unassigned_count == 1 {
                    let lit = unassigned_lit.unwrap();
                    assignment.insert(lit.abs(), lit > 0);
                    propagated = true;
                }
            }
            if !propagated {
                break;
            }
        }

        if !conflict {
            return Err(format!(
                "ResolutionUnsat RUP check failed at lemma #{} ({:?}): unit propagation did not reach conflict",
                step_idx, lemma
            ));
        }
        db.push(lemma.clone());
        if lemma.is_empty() {
            derived_empty = true;
            break;
        }
    }

    if !derived_empty {
        return Err("ResolutionUnsat failed: proof did not derive empty clause []".into());
    }
    Ok(())
}

#[cfg(test)]
mod resolution_kernel_tests {
    use super::*;

    #[test]
    fn kernel_audits_valid_rup_resolution_and_rejects_tampered_proofs() {
        let valid = KernelRule::ResolutionUnsat {
            clauses: vec![
                vec![1, 2],
                vec![-1, 3],
                vec![-2, 3],
                vec![-3, 4],
                vec![-3, -4],
            ],
            rup_lemmas: vec![vec![3], vec![]],
        };
        assert!(verify_kernel_rule(&valid, None).is_ok());

        let cert = KernelProofCert::new(
            0,
            "boolean conflict".into(),
            "L1Smt".into(),
            vec![valid],
        );
        assert!(verify_kernel_cert(&cert, None).is_ok());
        let mut tampered = cert.clone();
        tampered.steps = vec![KernelRule::ResolutionUnsat {
            clauses: vec![vec![1, 2]],
            rup_lemmas: vec![vec![]],
        }];
        assert!(verify_kernel_cert(&tampered, None).is_err());

        let bogus_step = KernelRule::ResolutionUnsat {
            clauses: vec![vec![1, 2], vec![-1, 3]],
            rup_lemmas: vec![vec![3], vec![]],
        };
        assert!(verify_kernel_rule(&bogus_step, None).is_err());

        let incomplete = KernelRule::ResolutionUnsat {
            clauses: vec![
                vec![1, 2],
                vec![-1, 3],
                vec![-2, 3],
                vec![-3, 4],
                vec![-3, -4],
            ],
            rup_lemmas: vec![vec![3]],
        };
        assert!(verify_kernel_rule(&incomplete, None).is_err());
    }
}
