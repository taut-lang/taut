use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use taut_syntax::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProofTier {
    L0Fast,
    L1Smt,
    Lean4Verified,
}

/// Canonical 5-class taxonomy of formal verification obligations (Phase 3.0).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObligationKind {
    /// Runtime memory/arithmetic safety: bounds, overflow, div-by-zero, cast, non-null, linearity, checkfree.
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

    /// Classifies a single `ProofRecord` description and tier into its canonical 5-class bucket.
    pub fn classify_proof(obligation: &str, tier: ProofTier) -> Self {
        let lower = obligation.to_ascii_lowercase();
        if lower.contains("translation validation")
            || lower.contains("validate-lowering")
            || lower.contains("mir<->llvm")
            || lower.contains("mir<->kova")
            || lower.contains("lowering equivalence")
        {
            return Self::TranslationValidation;
        }
        if lower.contains("@verify.pin") || lower.contains("domain theorem") {
            return Self::DomainTheorem;
        }
        if lower.contains("old(")
            || lower.contains("inout ")
            || lower.contains("model_check")
            || lower.contains("state machine")
            || lower.contains("protocol ")
        {
            return Self::StateTransition;
        }
        if tier == ProofTier::Lean4Verified
            || lower.contains("lean4 certified")
            || lower.contains("ensures")
            || lower.contains("invariant")
            || lower.contains("decreases")
            || lower.contains("liskov")
            || lower.contains("mutate(")
            || lower.contains("induction")
            || lower.contains("requires")
            || lower.contains("precondition")
            || lower.contains("postcondition")
        {
            return Self::FunctionalContract;
        }
        Self::Safety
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

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofRecord {
    pub obligation: String,
    pub tier: ProofTier,
    pub span: Span,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: String,
    pub message: String,
    pub span: Span,
    pub notes: Vec<String>,
    pub counterexample: BTreeMap<String, String>,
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
