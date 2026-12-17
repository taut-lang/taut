use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use taut_syntax::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProofTier {
    L0Fast,
    L1Smt,
    Lean4Verified,
}

/// Canonical 5-class taxonomy of formal verification obligations (Phase 3.0 / 3A.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObligationKind {
    /// Runtime memory/arithmetic safety: bounds, overflow, div-by-zero, cast, non-null, linearity, checkfree.
    #[default]
    Safety,
    /// Local functional contracts: `ensures`, loop invariants/decreases, record `where` restoration, Liskov.
    FunctionalContract,
    /// Stateful / protocol transitions: `inout`, `old()`, `@verify.model_check` state machines.
    StateTransition,
    /// Independent external/pinned domain theorems: `@verify.pin("...lean#thm")` / `@verify.lean` anchors.
    DomainTheorem,
    /// Backend lowering equivalence: `--validate-lowering` MIR <-> LLVM/Kova bit-exact proofs.
    TranslationValidation,
}

impl ObligationKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Safety => "safety",
            Self::FunctionalContract => "functional_contract",
            Self::StateTransition => "state_transition",
            Self::DomainTheorem => "domain_theorem",
            Self::TranslationValidation => "translation_validation",
        }
    }
}

/// Structured sub-category for a verified obligation so downstream reports (`trust_report`,
/// `formal_coverage`, `pkg_meta`, `receipt`) never parse free-text description substrings.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObligationCategory {
    Bounds,
    Overflow,
    DivZero,
    Cast,
    MatchExhaustive,
    Linear,
    Assert,
    Precondition,
    Postcondition,
    Invariant,
    StateTransition,
    DomainTheorem,
    TranslationValidation,
    #[default]
    OtherSafety,
}

impl ObligationCategory {
    /// Maps this structured category onto the 9 canonical `formal_coverage::SAFETY_CATEGORIES`.
    pub fn formal_coverage_bucket(self) -> &'static str {
        match self {
            Self::Bounds => "bounds",
            Self::Overflow => "overflow",
            Self::DivZero => "div0",
            Self::MatchExhaustive => "match_exhaustive",
            Self::Linear => "linear",
            Self::Assert => "assert",
            Self::Cast | Self::Precondition | Self::OtherSafety => "precondition",
            Self::Postcondition | Self::DomainTheorem => "postcondition",
            Self::Invariant | Self::StateTransition | Self::TranslationValidation => "invariant",
        }
    }

    /// True for zero-annotation automatic runtime trap eliminations (bounds, overflow, div0, cast).
    pub fn is_zero_annotation_safety(self) -> bool {
        matches!(self, Self::Bounds | Self::Overflow | Self::DivZero | Self::Cast)
    }
}

/// Canonical structured obligation identity `(fn_name, kind, ordinal, span_line)` (`Phase 3A.2`).
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ObligationId {
    pub fn_name: String,
    pub kind: ObligationKind,
    pub ordinal: u32,
    pub span_line: usize,
}

impl ObligationId {
    pub fn new(
        fn_name: impl Into<String>,
        kind: ObligationKind,
        ordinal: u32,
        span_line: usize,
    ) -> Self {
        Self {
            fn_name: fn_name.into(),
            kind,
            ordinal,
            span_line,
        }
    }

    pub fn canonical_key(&self) -> String {
        format!(
            "{}::{}#{}@L{}",
            self.fn_name,
            self.kind.as_str(),
            self.ordinal,
            self.span_line
        )
    }
}

/// Per-class obligation totals across the 5 orthogonal verification obligation classes.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObligationClassCounts {
    pub safety: usize,
    pub functional_contract: usize,
    pub state_transition: usize,
    pub domain_theorem: usize,
    pub translation_validation: usize,
}

impl ObligationClassCounts {
    pub fn increment(&mut self, kind: ObligationKind) {
        match kind {
            ObligationKind::Safety => self.safety += 1,
            ObligationKind::FunctionalContract => self.functional_contract += 1,
            ObligationKind::StateTransition => self.state_transition += 1,
            ObligationKind::DomainTheorem => self.domain_theorem += 1,
            ObligationKind::TranslationValidation => self.translation_validation += 1,
        }
    }

    pub fn add_assign(&mut self, other: &Self) {
        self.safety += other.safety;
        self.functional_contract += other.functional_contract;
        self.state_transition += other.state_transition;
        self.domain_theorem += other.domain_theorem;
        self.translation_validation += other.translation_validation;
    }

    pub fn total(&self) -> usize {
        self.safety
            + self.functional_contract
            + self.state_transition
            + self.domain_theorem
            + self.translation_validation
    }
}

/// Honest, fail-closed Lean 4 verification state per obligation, theorem, or function (`Phase 3A.2`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LeanReceiptState {
    /// No Lean obligation was generated or exported (including 0-obligation exports).
    #[default]
    NotGenerated,
    /// Function/obligation lies outside the pure Lean 4 modelable subset (`unsafe`, `inout`, impure).
    Unsupported,
    /// Exported/scaffolded, missing kernel receipt, drifted, or still contains `sorry`/`admit`.
    Pending,
    /// Kernel-type-checked by Lean 4 with 0 `sorry` and exclusively standard core axioms
    /// (`propext`, `Quot.sound`, `Classical.choice`).
    Verified,
    /// Relies on compiler-trust or non-core extra axioms (`Lean.ofReduceBool`, `Lean.trustCompiler`,
    /// custom `axiom`, `native_decide`, etc.) — rejected under strict audit.
    ExternalAssumptions,
}

impl LeanReceiptState {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::NotGenerated => "not_generated",
            Self::Unsupported => "unsupported",
            Self::Pending => "pending",
            Self::Verified => "verified",
            Self::ExternalAssumptions => "external_assumptions",
        }
    }

    pub fn is_verified(self) -> bool {
        matches!(self, Self::Verified)
    }
}

/// Aggregated counts across the 5 honest `LeanReceiptState` buckets.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanReceiptStateCounts {
    pub not_generated: usize,
    pub unsupported: usize,
    pub pending: usize,
    pub verified: usize,
    pub external_assumptions: usize,
}

impl LeanReceiptStateCounts {
    pub fn increment(&mut self, state: LeanReceiptState) {
        match state {
            LeanReceiptState::NotGenerated => self.not_generated += 1,
            LeanReceiptState::Unsupported => self.unsupported += 1,
            LeanReceiptState::Pending => self.pending += 1,
            LeanReceiptState::Verified => self.verified += 1,
            LeanReceiptState::ExternalAssumptions => self.external_assumptions += 1,
        }
    }

    pub fn total(&self) -> usize {
        self.not_generated
            + self.unsupported
            + self.pending
            + self.verified
            + self.external_assumptions
    }
}

/// Per-theorem Lean 4 `#print axioms` audit result (`Phase 3A.2`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoremAxiomAudit {
    pub theorem: String,
    /// Complete sorted axiom set reported by Lean 4 `#print axioms <theorem>`.
    pub axioms: Vec<String>,
    /// Subset belonging to the standard Lean 4 core `{propext, Quot.sound, Classical.choice}`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub standard_axioms: Vec<String>,
    /// Non-core / trust / unsound axioms outside the standard core (e.g. `sorryAx`,
    /// `Lean.ofReduceBool`, `Lean.trustCompiler`, custom `axiom`s).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_axioms: Vec<String>,
    #[serde(default)]
    pub uses_sorry: bool,
    #[serde(default)]
    pub uses_compiler_trust: bool,
    pub state: LeanReceiptState,
}

impl TheoremAxiomAudit {
    /// Classifies a Lean 4 theorem's reported `#print axioms` list into standard core axioms
    /// (`propext`, `Quot.sound`, `Classical.choice`) vs non-core/unsound axioms (`sorryAx`,
    /// `Lean.ofReduceBool`, `Lean.trustCompiler`, custom `axiom`s).
    pub fn from_axioms(theorem: impl Into<String>, axioms: Vec<String>) -> Self {
        const STANDARD: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
        Self::from_axioms_with_allowlist(theorem, axioms, STANDARD)
    }

    /// Classifies a theorem's reported axioms against an explicit engine allowlist (e.g.
    /// `taut-lean`'s certified solver bridge axioms `Taut.CertifiedOmega` / `Taut.CertifiedBv`
    /// plus standard core axioms). Unsound / compiler-trust axioms (`sorryAx`,
    /// `Lean.ofReduceBool`, `Lean.trustCompiler`, `._native.`) are ALWAYS rejected regardless of
    /// `allowed`.
    pub fn from_axioms_with_allowlist(
        theorem: impl Into<String>,
        mut axioms: Vec<String>,
        allowed: &[&str],
    ) -> Self {
        axioms.sort();
        axioms.dedup();
        let mut standard_axioms = Vec::new();
        let mut extra_axioms = Vec::new();
        let mut uses_sorry = false;
        let mut uses_compiler_trust = false;
        for a in &axioms {
            if a == "sorryAx" {
                uses_sorry = true;
                extra_axioms.push(a.clone());
                continue;
            }
            if a == "Lean.ofReduceBool"
                || a == "Lean.trustCompiler"
                || a.contains("._native.")
            {
                uses_compiler_trust = true;
                extra_axioms.push(a.clone());
                continue;
            }
            if allowed.contains(&a.as_str()) {
                standard_axioms.push(a.clone());
            } else {
                extra_axioms.push(a.clone());
            }
        }
        let state = if uses_sorry {
            LeanReceiptState::Pending
        } else if !extra_axioms.is_empty() {
            LeanReceiptState::ExternalAssumptions
        } else {
            LeanReceiptState::Verified
        };
        Self {
            theorem: theorem.into(),
            axioms,
            standard_axioms,
            extra_axioms,
            uses_sorry,
            uses_compiler_trust,
            state,
        }
    }
}

/// Honest per-function Lean 4 receipt status surfaced in trust reports, verification receipts,
/// and `taut lean status` (`Phase 3A.2`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanFunctionReceiptStatus {
    pub fn_name: String,
    /// `"local_contract"` (`@verify.lean`) vs `"domain_theorem_pin"` (`@verify.pin`).
    pub binding_kind: String,
    pub state: LeanReceiptState,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_file: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub theorem: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub axioms_used: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_axioms: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Distinguishes concrete bugs from abstract counterexamples caused by unconstrained /
/// uninterpreted callees (missing `ensures`, `@verify.opaque`, or `extern`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CounterexampleKind {
    Concrete,
    Abstract,
}

impl CounterexampleKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Concrete => "concrete",
            Self::Abstract => "abstract",
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofRecord {
    pub obligation: String,
    pub tier: ProofTier,
    pub span: Span,
    #[serde(default)]
    pub kind: ObligationKind,
    #[serde(default)]
    pub category: ObligationCategory,
    #[serde(default)]
    pub id: ObligationId,
}

impl ProofRecord {
    pub fn new(
        obligation: impl Into<String>,
        tier: ProofTier,
        span: Span,
        kind: ObligationKind,
        category: ObligationCategory,
        fn_name: impl Into<String>,
        ordinal: u32,
    ) -> Self {
        Self {
            obligation: obligation.into(),
            tier,
            span,
            kind,
            category,
            id: ObligationId::new(fn_name, kind, ordinal, span.line),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: String,
    pub message: String,
    pub span: Span,
    pub notes: Vec<String>,
    pub counterexample: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample_kind: Option<CounterexampleKind>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CastVerdict {
    /// Statically proved `src <: dst` (zero runtime check, returns `T`).
    Infallible,
    /// Partial overlap: requires runtime check returning `Result[T, Text]`.
    Fallible,
    /// Provably disjoint (`src ∩ dst == ∅`): cast can never succeed (`E0416`).
    Disjoint(String),
}
