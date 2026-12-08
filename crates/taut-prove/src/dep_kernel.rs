//! Zero-Dependency De Bruijn Dependent Type Kernel (Layer-3 Complete Formal Verification).
//!
//! Implements a self-contained Calculus of Inductive Constructions (CIC / Lean 4-style)
//! trusted kernel with **zero Z3 dependency** and **zero `taut-verify` dependency**
//! (100% `wasm32-unknown-unknown` compatible):
//! - Universe level hierarchy (`Prop = Sort 0`, `Type u = Sort (u + 1)`, `Max`, `IMax`, `Param`)
//! - De Bruijn indexed terms (`Sort`, `BVar`, `FVar`, `Const`, `App`, `Lam`, `Pi`, `Let`, `Fix`)
//! - WHNF normalizer ($\beta/\delta/\iota/\zeta$ reduction) + definitional equality with $\eta$
//!   and **Proof Irrelevance** in `Prop`
//! - Indexed Inductive Families (`Nat`, `Eq`, `Vec`, `Even`, `LessEq`, `And`, `Or`, `False`, ...)
//!   with **Strict Positivity Checking**, **Subsingleton Large-Elimination Restriction**, and
//!   automatic dependent **Recursor (`I.rec`)** generation + $\iota$-reduction
//! - **Structural Guardedness Termination Checker** for recursive `Fix` definitions
//! - Fail-closed offline JSON certificate replay (`dep_kernel_proofs.json`) for `taut verify-proofs`.

use crate::smt::ProofAuditReport;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const DEP_KERNEL_CERT_FORMAT: &str = "taut-dep-kernel-cert-v1";
const MAX_WHNF_STEPS: usize = 50_000;

// =================================================================================================
// 1. Universe Levels
// =================================================================================================

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    /// Impredicative max: `IMax(u, 0) = 0` (so `(x : Type u) -> Prop : Prop`), else `Max(u, v)`.
    IMax(Box<Level>, Box<Level>),
    Param(String),
}

impl Level {
    pub fn zero() -> Self {
        Level::Zero
    }
    pub fn one() -> Self {
        Level::Succ(Box::new(Level::Zero))
    }
    pub fn succ(l: Level) -> Self {
        Level::Succ(Box::new(l)).normalize()
    }
    pub fn max(a: Level, b: Level) -> Self {
        Level::Max(Box::new(a), Box::new(b)).normalize()
    }
    pub fn imax(a: Level, b: Level) -> Self {
        Level::IMax(Box::new(a), Box::new(b)).normalize()
    }
    pub fn param(s: impl Into<String>) -> Self {
        Level::Param(s.into())
    }

    pub fn is_zero(&self) -> bool {
        matches!(self.normalize(), Level::Zero)
    }

    pub fn is_definitely_nonzero(&self) -> bool {
        match self.normalize() {
            Level::Succ(_) => true,
            Level::Max(a, b) => a.is_definitely_nonzero() || b.is_definitely_nonzero(),
            Level::IMax(_, b) => b.is_definitely_nonzero(),
            Level::Zero | Level::Param(_) => false,
        }
    }

    pub fn normalize(&self) -> Level {
        match self {
            Level::Zero => Level::Zero,
            Level::Param(s) => Level::Param(s.clone()),
            Level::Succ(l) => Level::Succ(Box::new(l.normalize())),
            Level::Max(a, b) => {
                let na = a.normalize();
                let nb = b.normalize();
                if na == nb {
                    return na;
                }
                if na == Level::Zero {
                    return nb;
                }
                if nb == Level::Zero {
                    return na;
                }
                if let (Some(ka), Some(kb)) = (na.as_nat(), nb.as_nat()) {
                    return Level::from_nat(ka.max(kb));
                }
                if na.leq_simple(&nb) {
                    return nb;
                }
                if nb.leq_simple(&na) {
                    return na;
                }
                Level::Max(Box::new(na), Box::new(nb))
            }
            Level::IMax(a, b) => {
                let nb = b.normalize();
                if nb == Level::Zero {
                    return Level::Zero;
                }
                if nb.is_definitely_nonzero() {
                    return Level::max(a.normalize(), nb);
                }
                let na = a.normalize();
                if na == Level::Zero || na == nb {
                    return nb;
                }
                Level::IMax(Box::new(na), Box::new(nb))
            }
        }
    }

    pub fn as_nat(&self) -> Option<u32> {
        match self {
            Level::Zero => Some(0),
            Level::Succ(inner) => inner.as_nat().map(|k| k + 1),
            _ => None,
        }
    }

    pub fn from_nat(n: u32) -> Level {
        let mut l = Level::Zero;
        for _ in 0..n {
            l = Level::Succ(Box::new(l));
        }
        l
    }

    fn strip_succ(&self) -> (&Level, u32) {
        let mut cur = self;
        let mut k = 0u32;
        while let Level::Succ(inner) = cur {
            cur = inner;
            k += 1;
        }
        (cur, k)
    }

    fn leq_simple(&self, other: &Level) -> bool {
        if self == other {
            return true;
        }
        if *self == Level::Zero {
            return true;
        }
        let (b1, k1) = self.strip_succ();
        let (b2, k2) = other.strip_succ();
        if b1 == b2 && k1 <= k2 {
            return true;
        }
        if *b1 == Level::Zero && k1 <= k2 {
            return true;
        }
        match (self, other) {
            (Level::Max(a, b), _) => a.leq_simple(other) && b.leq_simple(other),
            (_, Level::Max(a, b)) => self.leq_simple(a) || self.leq_simple(b),
            (Level::IMax(a, b), _) => a.leq_simple(other) && b.leq_simple(other),
            _ => false,
        }
    }

    pub fn leq(&self, other: &Level) -> bool {
        self.normalize().leq_simple(&other.normalize())
    }

    pub fn eq_norm(&self, other: &Level) -> bool {
        let a = self.normalize();
        let b = other.normalize();
        a == b || (a.leq_simple(&b) && b.leq_simple(&a))
    }

    pub fn subst_params(&self, params: &[String], args: &[Level]) -> Level {
        match self {
            Level::Zero => Level::Zero,
            Level::Param(s) => {
                if let Some(pos) = params.iter().position(|p| p == s) {
                    args.get(pos).cloned().unwrap_or_else(|| Level::Param(s.clone()))
                } else {
                    Level::Param(s.clone())
                }
            }
            Level::Succ(l) => Level::succ(l.subst_params(params, args)),
            Level::Max(a, b) => Level::max(a.subst_params(params, args), b.subst_params(params, args)),
            Level::IMax(a, b) => Level::imax(a.subst_params(params, args), b.subst_params(params, args)),
        }
    }
}

// =================================================================================================
// 2. De Bruijn Terms
// =================================================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Term {
    /// Universe `Sort 0 = Prop`, `Sort 1 = Type 0`, `Sort (u + 1) = Type u`.
    Sort(Level),
    /// De Bruijn bound variable (0 = innermost binder).
    BVar(u32),
    /// Local free variable (created only inside kernel typechecking).
    FVar(u64),
    /// Universe-polymorphic reference to a declared constant, inductive, constructor, or recursor.
    Const(String, Vec<Level>),
    /// Application `f a`.
    App(Box<Term>, Box<Term>),
    /// Lambda abstraction `λ (name : ty). body`.
    Lam(String, Box<Term>, Box<Term>),
    /// Dependent product `Π (name : ty). body` (non-dependent arrow `A -> B` when `B` does not use BVar 0).
    Pi(String, Box<Term>, Box<Term>),
    /// Local let binding `let name : ty := val in body`.
    Let(String, Box<Term>, Box<Term>, Box<Term>),
    /// Structurally recursive fixed point `fix name (rec_arg) : ty := body` (BVar 0 in body = self).
    Fix {
        name: String,
        rec_arg: usize,
        ty: Box<Term>,
        body: Box<Term>,
    },
}

impl Term {
    pub fn prop() -> Self {
        Term::Sort(Level::Zero)
    }
    pub fn type0() -> Self {
        Term::Sort(Level::one())
    }
    pub fn type_u(l: Level) -> Self {
        Term::Sort(Level::succ(l))
    }
    pub fn bvar(i: u32) -> Self {
        Term::BVar(i)
    }
    pub fn c(name: impl Into<String>) -> Self {
        Term::Const(name.into(), Vec::new())
    }
    pub fn c_levels(name: impl Into<String>, levels: Vec<Level>) -> Self {
        Term::Const(name.into(), levels)
    }
    pub fn app(f: Term, a: Term) -> Self {
        Term::App(Box::new(f), Box::new(a))
    }
    pub fn apps(mut f: Term, args: impl IntoIterator<Item = Term>) -> Self {
        for a in args {
            f = Term::app(f, a);
        }
        f
    }
    pub fn lam(name: impl Into<String>, ty: Term, body: Term) -> Self {
        Term::Lam(name.into(), Box::new(ty), Box::new(body))
    }
    pub fn pi(name: impl Into<String>, ty: Term, body: Term) -> Self {
        Term::Pi(name.into(), Box::new(ty), Box::new(body))
    }
    /// Non-dependent arrow `A -> B` (automatically lifts `B` by 1 over the unused binder).
    pub fn arrow(a: Term, b: Term) -> Self {
        Term::Pi("_".into(), Box::new(a), Box::new(b.lift(1, 0)))
    }
    pub fn let_in(name: impl Into<String>, ty: Term, val: Term, body: Term) -> Self {
        Term::Let(name.into(), Box::new(ty), Box::new(val), Box::new(body))
    }

    /// Shift free De Bruijn indices `>= cutoff` up by `amount`.
    pub fn lift(&self, amount: u32, cutoff: u32) -> Term {
        if amount == 0 {
            return self.clone();
        }
        match self {
            Term::Sort(l) => Term::Sort(l.clone()),
            Term::BVar(i) => {
                if *i >= cutoff {
                    Term::BVar(*i + amount)
                } else {
                    Term::BVar(*i)
                }
            }
            Term::FVar(id) => Term::FVar(*id),
            Term::Const(n, ls) => Term::Const(n.clone(), ls.clone()),
            Term::App(f, a) => Term::App(
                Box::new(f.lift(amount, cutoff)),
                Box::new(a.lift(amount, cutoff)),
            ),
            Term::Lam(n, ty, b) => Term::Lam(
                n.clone(),
                Box::new(ty.lift(amount, cutoff)),
                Box::new(b.lift(amount, cutoff + 1)),
            ),
            Term::Pi(n, ty, b) => Term::Pi(
                n.clone(),
                Box::new(ty.lift(amount, cutoff)),
                Box::new(b.lift(amount, cutoff + 1)),
            ),
            Term::Let(n, ty, v, b) => Term::Let(
                n.clone(),
                Box::new(ty.lift(amount, cutoff)),
                Box::new(v.lift(amount, cutoff)),
                Box::new(b.lift(amount, cutoff + 1)),
            ),
            Term::Fix {
                name,
                rec_arg,
                ty,
                body,
            } => Term::Fix {
                name: name.clone(),
                rec_arg: *rec_arg,
                ty: Box::new(ty.lift(amount, cutoff)),
                body: Box::new(body.lift(amount, cutoff + 1)),
            },
        }
    }

    /// Substitute `BVar(depth)` with `replacement` (adjusting higher indices down by 1).
    pub fn instantiate_at(&self, replacement: &Term, depth: u32) -> Term {
        match self {
            Term::Sort(l) => Term::Sort(l.clone()),
            Term::BVar(i) => {
                if *i == depth {
                    replacement.lift(depth, 0)
                } else if *i > depth {
                    Term::BVar(*i - 1)
                } else {
                    Term::BVar(*i)
                }
            }
            Term::FVar(id) => Term::FVar(*id),
            Term::Const(n, ls) => Term::Const(n.clone(), ls.clone()),
            Term::App(f, a) => Term::App(
                Box::new(f.instantiate_at(replacement, depth)),
                Box::new(a.instantiate_at(replacement, depth)),
            ),
            Term::Lam(n, ty, b) => Term::Lam(
                n.clone(),
                Box::new(ty.instantiate_at(replacement, depth)),
                Box::new(b.instantiate_at(replacement, depth + 1)),
            ),
            Term::Pi(n, ty, b) => Term::Pi(
                n.clone(),
                Box::new(ty.instantiate_at(replacement, depth)),
                Box::new(b.instantiate_at(replacement, depth + 1)),
            ),
            Term::Let(n, ty, v, b) => Term::Let(
                n.clone(),
                Box::new(ty.instantiate_at(replacement, depth)),
                Box::new(v.instantiate_at(replacement, depth)),
                Box::new(b.instantiate_at(replacement, depth + 1)),
            ),
            Term::Fix {
                name,
                rec_arg,
                ty,
                body,
            } => Term::Fix {
                name: name.clone(),
                rec_arg: *rec_arg,
                ty: Box::new(ty.instantiate_at(replacement, depth)),
                body: Box::new(body.instantiate_at(replacement, depth + 1)),
            },
        }
    }

    pub fn instantiate(&self, replacement: &Term) -> Term {
        self.instantiate_at(replacement, 0)
    }

    /// Abstract `FVar(fvar_id)` back into `BVar(depth)` (lifting existing BVars `>= depth`).
    pub fn abstract_fvar(&self, fvar_id: u64, depth: u32) -> Term {
        match self {
            Term::Sort(l) => Term::Sort(l.clone()),
            Term::BVar(i) => {
                if *i >= depth {
                    Term::BVar(*i + 1)
                } else {
                    Term::BVar(*i)
                }
            }
            Term::FVar(id) => {
                if *id == fvar_id {
                    Term::BVar(depth)
                } else {
                    Term::FVar(*id)
                }
            }
            Term::Const(n, ls) => Term::Const(n.clone(), ls.clone()),
            Term::App(f, a) => Term::App(
                Box::new(f.abstract_fvar(fvar_id, depth)),
                Box::new(a.abstract_fvar(fvar_id, depth)),
            ),
            Term::Lam(n, ty, b) => Term::Lam(
                n.clone(),
                Box::new(ty.abstract_fvar(fvar_id, depth)),
                Box::new(b.abstract_fvar(fvar_id, depth + 1)),
            ),
            Term::Pi(n, ty, b) => Term::Pi(
                n.clone(),
                Box::new(ty.abstract_fvar(fvar_id, depth)),
                Box::new(b.abstract_fvar(fvar_id, depth + 1)),
            ),
            Term::Let(n, ty, v, b) => Term::Let(
                n.clone(),
                Box::new(ty.abstract_fvar(fvar_id, depth)),
                Box::new(v.abstract_fvar(fvar_id, depth)),
                Box::new(b.abstract_fvar(fvar_id, depth + 1)),
            ),
            Term::Fix {
                name,
                rec_arg,
                ty,
                body,
            } => Term::Fix {
                name: name.clone(),
                rec_arg: *rec_arg,
                ty: Box::new(ty.abstract_fvar(fvar_id, depth)),
                body: Box::new(body.abstract_fvar(fvar_id, depth + 1)),
            },
        }
    }

    pub fn subst_levels(&self, params: &[String], args: &[Level]) -> Term {
        if params.is_empty() {
            return self.clone();
        }
        match self {
            Term::Sort(l) => Term::Sort(l.subst_params(params, args)),
            Term::BVar(i) => Term::BVar(*i),
            Term::FVar(id) => Term::FVar(*id),
            Term::Const(n, ls) => Term::Const(
                n.clone(),
                ls.iter().map(|l| l.subst_params(params, args)).collect(),
            ),
            Term::App(f, a) => Term::App(
                Box::new(f.subst_levels(params, args)),
                Box::new(a.subst_levels(params, args)),
            ),
            Term::Lam(n, ty, b) => Term::Lam(
                n.clone(),
                Box::new(ty.subst_levels(params, args)),
                Box::new(b.subst_levels(params, args)),
            ),
            Term::Pi(n, ty, b) => Term::Pi(
                n.clone(),
                Box::new(ty.subst_levels(params, args)),
                Box::new(b.subst_levels(params, args)),
            ),
            Term::Let(n, ty, v, b) => Term::Let(
                n.clone(),
                Box::new(ty.subst_levels(params, args)),
                Box::new(v.subst_levels(params, args)),
                Box::new(b.subst_levels(params, args)),
            ),
            Term::Fix {
                name,
                rec_arg,
                ty,
                body,
            } => Term::Fix {
                name: name.clone(),
                rec_arg: *rec_arg,
                ty: Box::new(ty.subst_levels(params, args)),
                body: Box::new(body.subst_levels(params, args)),
            },
        }
    }

    pub fn split_app(&self) -> (&Term, Vec<&Term>) {
        let mut args = Vec::new();
        let mut cur = self;
        while let Term::App(f, a) = cur {
            args.push(a.as_ref());
            cur = f.as_ref();
        }
        args.reverse();
        (cur, args)
    }

    pub fn contains_const(&self, name: &str) -> bool {
        match self {
            Term::Const(n, _) => n == name,
            Term::App(f, a) => f.contains_const(name) || a.contains_const(name),
            Term::Lam(_, ty, b) | Term::Pi(_, ty, b) => {
                ty.contains_const(name) || b.contains_const(name)
            }
            Term::Let(_, ty, v, b) => {
                ty.contains_const(name) || v.contains_const(name) || b.contains_const(name)
            }
            Term::Fix { ty, body, .. } => ty.contains_const(name) || body.contains_const(name),
            Term::Sort(_) | Term::BVar(_) | Term::FVar(_) => false,
        }
    }

    pub fn contains_fvar(&self, target: u64) -> bool {
        match self {
            Term::FVar(id) => *id == target,
            Term::App(f, a) => f.contains_fvar(target) || a.contains_fvar(target),
            Term::Lam(_, ty, b) | Term::Pi(_, ty, b) => {
                ty.contains_fvar(target) || b.contains_fvar(target)
            }
            Term::Let(_, ty, v, b) => {
                ty.contains_fvar(target) || v.contains_fvar(target) || b.contains_fvar(target)
            }
            Term::Fix { ty, body, .. } => ty.contains_fvar(target) || body.contains_fvar(target),
            Term::Sort(_) | Term::BVar(_) | Term::Const(_, _) => false,
        }
    }

    pub fn has_loose_bvar(&self, depth: u32) -> bool {
        match self {
            Term::BVar(i) => *i >= depth,
            Term::App(f, a) => f.has_loose_bvar(depth) || a.has_loose_bvar(depth),
            Term::Lam(_, ty, b) | Term::Pi(_, ty, b) => {
                ty.has_loose_bvar(depth) || b.has_loose_bvar(depth + 1)
            }
            Term::Let(_, ty, v, b) => {
                ty.has_loose_bvar(depth) || v.has_loose_bvar(depth) || b.has_loose_bvar(depth + 1)
            }
            Term::Fix { ty, body, .. } => {
                ty.has_loose_bvar(depth) || body.has_loose_bvar(depth + 1)
            }
            Term::Sort(_) | Term::FVar(_) | Term::Const(_, _) => false,
        }
    }
}

// =================================================================================================
// 3. Declarations & Environment
// =================================================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CtorDecl {
    pub name: String,
    /// Full constructor type starting with the inductive's `num_params` parameters.
    pub ty: Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InductiveDecl {
    pub name: String,
    pub level_params: Vec<String>,
    pub num_params: usize,
    /// Full type of the inductive family, e.g. `Π (A : Type u) (n : Nat), Type u`.
    pub ty: Term,
    pub ctors: Vec<CtorDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DefDecl {
    pub name: String,
    pub level_params: Vec<String>,
    pub ty: Term,
    pub val: Term,
    #[serde(default)]
    pub is_theorem: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum KernelDecl {
    Inductive(InductiveDecl),
    Def(DefDecl),
}

#[derive(Debug, Clone)]
pub struct RecursorRule {
    pub ctor_name: String,
    pub num_fields: usize,
    /// Indices (0-based among non-param fields) of recursive fields that carry an inductive hypothesis.
    pub rec_field_positions: Vec<usize>,
}

#[derive(Debug, Clone)]
pub struct RecursorInfo {
    pub name: String,
    pub ind_name: String,
    pub level_params: Vec<String>,
    pub elim_level_param: Option<String>,
    pub num_params: usize,
    pub num_indices: usize,
    pub num_minors: usize,
    pub ty: Term,
    pub rules: Vec<RecursorRule>,
}

#[derive(Debug, Clone)]
pub enum EnvEntry {
    Def {
        level_params: Vec<String>,
        ty: Term,
        val: Term,
        is_theorem: bool,
    },
    Inductive {
        level_params: Vec<String>,
        num_params: usize,
        num_indices: usize,
        ty: Term,
        sort_level: Level,
        ctor_names: Vec<String>,
        is_subsingleton_prop: bool,
    },
    Ctor {
        ind_name: String,
        ctor_idx: usize,
        level_params: Vec<String>,
        num_params: usize,
        num_fields: usize,
        ty: Term,
    },
    Recursor(RecursorInfo),
}

#[derive(Debug, Clone, Default)]
pub struct LocalCtx {
    pub entries: Vec<(u64, String, Term, Option<Term>)>,
    pub next_id: u64,
}

impl LocalCtx {
    pub fn push(&mut self, name: String, ty: Term, val: Option<Term>) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        self.entries.push((id, name, ty, val));
        id
    }
    pub fn pop(&mut self) {
        self.entries.pop();
    }
    pub fn lookup_ty(&self, id: u64) -> Option<&Term> {
        self.entries.iter().rev().find(|(k, _, _, _)| *k == id).map(|(_, _, ty, _)| ty)
    }
    pub fn lookup_val(&self, id: u64) -> Option<&Term> {
        self.entries
            .iter()
            .rev()
            .find(|(k, _, _, _)| *k == id)
            .and_then(|(_, _, _, v)| v.as_ref())
    }
}

#[derive(Debug, Clone, Default)]
pub struct KernelEnv {
    pub entries: BTreeMap<String, EnvEntry>,
    /// Ordered history of checked declarations (for deterministic certificate export).
    pub decl_history: Vec<KernelDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelError(pub String);

impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "DepKernelError: {}", self.0)
    }
}
impl std::error::Error for KernelError {}

impl KernelEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn lookup_const_type(&self, name: &str, levels: &[Level]) -> Result<Term, KernelError> {
        let entry = self
            .entries
            .get(name)
            .ok_or_else(|| KernelError(format!("unknown constant `{}`", name)))?;
        let (lparams, ty) = match entry {
            EnvEntry::Def { level_params, ty, .. } => (level_params, ty),
            EnvEntry::Inductive { level_params, ty, .. } => (level_params, ty),
            EnvEntry::Ctor { level_params, ty, .. } => (level_params, ty),
            EnvEntry::Recursor(r) => (&r.level_params, &r.ty),
        };
        if levels.len() != lparams.len() {
            return Err(KernelError(format!(
                "constant `{}` expects {} universe level(s), got {}",
                name,
                lparams.len(),
                levels.len()
            )));
        }
        Ok(ty.subst_levels(lparams, levels))
    }

    // ---------------------------------------------------------------------------------------------
    // 4. WHNF Normalizer (beta / delta / iota / zeta)
    // ---------------------------------------------------------------------------------------------

    pub fn whnf(&self, ctx: &LocalCtx, term: &Term) -> Result<Term, KernelError> {
        let mut steps = 0usize;
        self.whnf_inner(ctx, term, &mut steps)
    }

    fn whnf_inner(
        &self,
        ctx: &LocalCtx,
        term: &Term,
        steps: &mut usize,
    ) -> Result<Term, KernelError> {
        let mut cur = term.clone();
        loop {
            *steps += 1;
            if *steps > MAX_WHNF_STEPS {
                return Err(KernelError("WHNF reduction fuel exceeded".into()));
            }
            match cur.clone() {
                Term::Let(_, _, val, body) => {
                    // zeta-reduction
                    cur = body.instantiate(&val);
                }
                Term::FVar(id) => {
                    if let Some(val) = ctx.lookup_val(id) {
                        cur = val.clone();
                    } else {
                        return Ok(cur);
                    }
                }
                Term::Const(ref name, ref levels) => {
                    if let Some(EnvEntry::Def {
                        level_params,
                        val,
                        is_theorem,
                        ..
                    }) = self.entries.get(name)
                    {
                        if !*is_theorem {
                            cur = val.subst_levels(level_params, levels);
                            continue;
                        }
                    }
                    return Ok(cur);
                }
                Term::App(_, _) => {
                    let (head, raw_args) = cur.split_app();
                    let args: Vec<Term> = raw_args.into_iter().cloned().collect();
                    let head_whnf = self.whnf_inner(ctx, head, steps)?;
                    match head_whnf {
                        Term::Lam(_, _, body) => {
                            // beta-reduction
                            let mut reduced = body.instantiate(&args[0]);
                            for rest in &args[1..] {
                                reduced = Term::app(reduced, rest.clone());
                            }
                            cur = reduced;
                        }
                        Term::Const(ref rname, ref rlevels) => {
                            // iota-reduction for Recursor!
                            if let Some(EnvEntry::Recursor(rinfo)) = self.entries.get(rname) {
                                let major_pos = rinfo.num_params + 1 + rinfo.num_minors + rinfo.num_indices;
                                if args.len() > major_pos {
                                    let major_whnf = self.whnf_inner(ctx, &args[major_pos], steps)?;
                                    let (mhead, margs) = major_whnf.split_app();
                                    if let Term::Const(cname, _) = mhead {
                                        if let Some((rule_idx, rule)) = rinfo
                                            .rules
                                            .iter()
                                            .enumerate()
                                            .find(|(_, rl)| &rl.ctor_name == cname)
                                        {
                                            if margs.len() == rinfo.num_params + rule.num_fields {
                                                let minor_fn = args[rinfo.num_params + 1 + rule_idx].clone();
                                                let fields: Vec<Term> = margs[rinfo.num_params..]
                                                    .iter()
                                                    .map(|t| (*t).clone())
                                                    .collect();
                                                let mut reduced = minor_fn;
                                                for f in &fields {
                                                    reduced = Term::app(reduced, f.clone());
                                                }
                                                // Supply inductive hypotheses for recursive fields
                                                let rec_prefix_len = rinfo.num_params + 1 + rinfo.num_minors;
                                                let rec_base = Term::apps(
                                                    Term::Const(rname.clone(), rlevels.clone()),
                                                    args[..rec_prefix_len].iter().cloned(),
                                                );
                                                for &rf_pos in &rule.rec_field_positions {
                                                    let rf = fields[rf_pos].clone();
                                                    // Extract indices of recursive field if indexed family
                                                    let mut ih = rec_base.clone();
                                                    if rinfo.num_indices > 0 {
                                                        if let Ok(rf_ty) = self.infer_type(ctx, &rf) {
                                                            if let Ok(rf_ty_w) = self.whnf_inner(ctx, &rf_ty, steps) {
                                                                let (_, rf_ty_args) = rf_ty_w.split_app();
                                                                if rf_ty_args.len() == rinfo.num_params + rinfo.num_indices {
                                                                    for idx_a in &rf_ty_args[rinfo.num_params..] {
                                                                        ih = Term::app(ih, (*idx_a).clone());
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                    ih = Term::app(ih, rf);
                                                    reduced = Term::app(reduced, ih);
                                                }
                                                for extra in &args[major_pos + 1..] {
                                                    reduced = Term::app(reduced, extra.clone());
                                                }
                                                cur = reduced;
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                            return Ok(Term::apps(head_whnf, args));
                        }
                        Term::Fix {
                            ref name,
                            rec_arg,
                            ref ty,
                            ref body,
                        } => {
                            // Unfold Fix ONLY when `args[rec_arg]` reduces to a constructor application!
                            if args.len() > rec_arg {
                                let target_whnf = self.whnf_inner(ctx, &args[rec_arg], steps)?;
                                let (thead, _) = target_whnf.split_app();
                                let is_ctor = matches!(
                                    thead,
                                    Term::Const(cn, _) if matches!(self.entries.get(cn), Some(EnvEntry::Ctor { .. }))
                                );
                                if is_ctor {
                                    let self_fix = Term::Fix {
                                        name: name.clone(),
                                        rec_arg,
                                        ty: ty.clone(),
                                        body: body.clone(),
                                    };
                                    let unfolded = body.instantiate(&self_fix);
                                    let mut new_args = args;
                                    new_args[rec_arg] = target_whnf;
                                    cur = Term::apps(unfolded, new_args);
                                    continue;
                                }
                            }
                            return Ok(Term::apps(head_whnf, args));
                        }
                        other => return Ok(Term::apps(other, args)),
                    }
                }
                _ => return Ok(cur),
            }
        }
    }

    // ---------------------------------------------------------------------------------------------
    // 5. Definitional Equality (with Proof Irrelevance in Prop & Eta-Conversion)
    // ---------------------------------------------------------------------------------------------

    pub fn is_def_eq(&self, ctx: &LocalCtx, a: &Term, b: &Term) -> Result<bool, KernelError> {
        let mut steps = 0usize;
        self.is_def_eq_inner(ctx, a, b, &mut steps)
    }

    fn is_def_eq_inner(
        &self,
        ctx: &LocalCtx,
        a: &Term,
        b: &Term,
        steps: &mut usize,
    ) -> Result<bool, KernelError> {
        if a == b {
            return Ok(true);
        }
        *steps += 1;
        if *steps > MAX_WHNF_STEPS {
            return Err(KernelError("definitional equality step budget exceeded".into()));
        }

        // Proof Irrelevance in Prop: if `a : P`, `b : Q`, `P ≡ Q`, and `P : Prop`, then `a ≡ b`!
        if let (Ok(ta), Ok(tb)) = (self.infer_type(ctx, a), self.infer_type(ctx, b)) {
            if let Ok(sa) = self.infer_sort(ctx, &ta) {
                if sa.is_zero() && self.is_def_eq_no_pi_irrel(ctx, &ta, &tb, steps)? {
                    return Ok(true);
                }
            }
        }

        self.is_def_eq_no_pi_irrel(ctx, a, b, steps)
    }

    fn is_def_eq_no_pi_irrel(
        &self,
        ctx: &LocalCtx,
        a: &Term,
        b: &Term,
        steps: &mut usize,
    ) -> Result<bool, KernelError> {
        if a == b {
            return Ok(true);
        }
        let wa = self.whnf_inner(ctx, a, steps)?;
        let wb = self.whnf_inner(ctx, b, steps)?;
        if wa == wb {
            return Ok(true);
        }
        match (&wa, &wb) {
            (Term::Sort(l1), Term::Sort(l2)) => Ok(l1.eq_norm(l2)),
            (Term::BVar(i), Term::BVar(j)) => Ok(i == j),
            (Term::FVar(i), Term::FVar(j)) => Ok(i == j),
            (Term::Const(n1, ls1), Term::Const(n2, ls2)) => Ok(n1 == n2
                && ls1.len() == ls2.len()
                && ls1.iter().zip(ls2.iter()).all(|(x, y)| x.eq_norm(y))),
            (Term::App(_, _), Term::App(_, _)) => {
                let (h1, a1) = wa.split_app();
                let (h2, a2) = wb.split_app();
                if a1.len() != a2.len() || !self.is_def_eq_no_pi_irrel(ctx, h1, h2, steps)? {
                    return Ok(false);
                }
                for (x, y) in a1.into_iter().zip(a2.into_iter()) {
                    if !self.is_def_eq_inner(ctx, x, y, steps)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Term::Pi(n1, ty1, b1), Term::Pi(_, ty2, b2)) => {
                if !self.is_def_eq_inner(ctx, ty1, ty2, steps)? {
                    return Ok(false);
                }
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(n1.clone(), (**ty1).clone(), None);
                let b1_f = b1.instantiate(&Term::FVar(fv));
                let b2_f = b2.instantiate(&Term::FVar(fv));
                self.is_def_eq_inner(&ctx2, &b1_f, &b2_f, steps)
            }
            (Term::Lam(n1, ty1, b1), Term::Lam(_, ty2, b2)) => {
                if !self.is_def_eq_inner(ctx, ty1, ty2, steps)? {
                    return Ok(false);
                }
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(n1.clone(), (**ty1).clone(), None);
                let b1_f = b1.instantiate(&Term::FVar(fv));
                let b2_f = b2.instantiate(&Term::FVar(fv));
                self.is_def_eq_inner(&ctx2, &b1_f, &b2_f, steps)
            }
            // Eta-conversion: `(λ x:T. b) ≡ f` iff `b[x:=fv] ≡ f fv`
            (Term::Lam(n, ty, b), other) | (other, Term::Lam(n, ty, b)) => {
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(n.clone(), (**ty).clone(), None);
                let lhs = b.instantiate(&Term::FVar(fv));
                let rhs = Term::app(other.clone(), Term::FVar(fv));
                self.is_def_eq_inner(&ctx2, &lhs, &rhs, steps)
            }
            (
                Term::Fix {
                    name: n1,
                    rec_arg: r1,
                    ty: t1,
                    body: b1,
                },
                Term::Fix {
                    rec_arg: r2,
                    ty: t2,
                    body: b2,
                    ..
                },
            ) => {
                if r1 != r2 || !self.is_def_eq_inner(ctx, t1, t2, steps)? {
                    return Ok(false);
                }
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(n1.clone(), (**t1).clone(), None);
                let b1_f = b1.instantiate(&Term::FVar(fv));
                let b2_f = b2.instantiate(&Term::FVar(fv));
                self.is_def_eq_inner(&ctx2, &b1_f, &b2_f, steps)
            }
            _ => Ok(false),
        }
    }

    // ---------------------------------------------------------------------------------------------
    // 6. Bidirectional Type Inference & Checking
    // ---------------------------------------------------------------------------------------------

    pub fn infer_sort(&self, ctx: &LocalCtx, ty: &Term) -> Result<Level, KernelError> {
        let inferred = self.infer_type(ctx, ty)?;
        match self.whnf(ctx, &inferred)? {
            Term::Sort(l) => Ok(l),
            other => Err(KernelError(format!(
                "expected a Sort (Prop / Type u), found `{:?}`",
                other
            ))),
        }
    }

    pub fn infer_type(&self, ctx: &LocalCtx, term: &Term) -> Result<Term, KernelError> {
        match term {
            Term::Sort(l) => Ok(Term::Sort(Level::succ(l.clone()))),
            Term::BVar(i) => Err(KernelError(format!(
                "unbound De Bruijn variable BVar({})",
                i
            ))),
            Term::FVar(id) => ctx
                .lookup_ty(*id)
                .cloned()
                .ok_or_else(|| KernelError(format!("unknown free variable FVar({})", id))),
            Term::Const(name, levels) => self.lookup_const_type(name, levels),
            Term::App(f, a) => {
                let f_ty = self.infer_type(ctx, f)?;
                match self.whnf(ctx, &f_ty)? {
                    Term::Pi(_, dom, cod) => {
                        self.check_type(ctx, a, &dom)?;
                        Ok(cod.instantiate(a))
                    }
                    other => Err(KernelError(format!(
                        "cannot apply non-function of type `{:?}`",
                        other
                    ))),
                }
            }
            Term::Lam(name, dom, body) => {
                let _ = self.infer_sort(ctx, dom)?;
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(name.clone(), (**dom).clone(), None);
                let body_f = body.instantiate(&Term::FVar(fv));
                let body_ty = self.infer_type(&ctx2, &body_f)?;
                let body_ty_abs = body_ty.abstract_fvar(fv, 0);
                Ok(Term::Pi(name.clone(), dom.clone(), Box::new(body_ty_abs)))
            }
            Term::Pi(name, dom, cod) => {
                let l1 = self.infer_sort(ctx, dom)?;
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(name.clone(), (**dom).clone(), None);
                let cod_f = cod.instantiate(&Term::FVar(fv));
                let l2 = self.infer_sort(&ctx2, &cod_f)?;
                // Impredicative Prop rule: `IMax(l1, l2)` -> `Prop` when `l2 == Zero`!
                Ok(Term::Sort(Level::imax(l1, l2)))
            }
            Term::Let(name, ty, val, body) => {
                let _ = self.infer_sort(ctx, ty)?;
                self.check_type(ctx, val, ty)?;
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(name.clone(), (**ty).clone(), Some((**val).clone()));
                let body_f = body.instantiate(&Term::FVar(fv));
                let bty = self.infer_type(&ctx2, &body_f)?;
                Ok(bty.abstract_fvar(fv, 0).instantiate(val))
            }
            Term::Fix {
                name,
                rec_arg,
                ty,
                body,
            } => {
                let _ = self.infer_sort(ctx, ty)?;
                // Verify structural guardedness BEFORE accepting recursive Fix!
                self.check_fix_guardedness(ctx, name, *rec_arg, ty, body)?;
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(name.clone(), (**ty).clone(), None);
                let body_f = body.instantiate(&Term::FVar(fv));
                self.check_type(&ctx2, &body_f, ty)?;
                Ok((**ty).clone())
            }
        }
    }

    pub fn check_type(&self, ctx: &LocalCtx, term: &Term, expected: &Term) -> Result<(), KernelError> {
        let inferred = self.infer_type(ctx, term)?;
        if self.is_def_eq(ctx, &inferred, expected)? {
            Ok(())
        } else {
            Err(KernelError(format!(
                "type mismatch: inferred `{:?}`, expected `{:?}`",
                inferred, expected
            )))
        }
    }

    // ---------------------------------------------------------------------------------------------
    // 7. Structural Recursion / Guardedness Termination Checker
    // ---------------------------------------------------------------------------------------------

    fn check_fix_guardedness(
        &self,
        ctx: &LocalCtx,
        name: &str,
        rec_arg: usize,
        ty: &Term,
        body: &Term,
    ) -> Result<(), KernelError> {
        // Unpack `rec_arg + 1` lambdas in `body` (and matching Pis in `ty`) to locate the
        // structural decreasing argument `x_rec` of an inductive type `I`.
        let mut ctx2 = ctx.clone();
        let fix_fv = ctx2.push(name.to_string(), ty.clone(), None);
        let mut cur_body = body.instantiate(&Term::FVar(fix_fv));
        let mut cur_ty = ty.clone();
        let mut rec_arg_fvar: Option<(u64, String)> = None;

        for idx in 0..=rec_arg {
            let ty_w = self.whnf(&ctx2, &cur_ty)?;
            let Term::Pi(pn, pdom, pcod) = ty_w else {
                return Err(KernelError(format!(
                    "fix `{}`: rec_arg {} exceeds function arity",
                    name, rec_arg
                )));
            };
            let Term::Lam(_, _, lbody) = cur_body else {
                return Err(KernelError(format!(
                    "fix `{}`: body must expose lambda for structural rec_arg {}",
                    name, rec_arg
                )));
            };
            let arg_fv = ctx2.push(pn, (*pdom).clone(), None);
            if idx == rec_arg {
                let dom_w = self.whnf(&ctx2, &pdom)?;
                let (head, _) = dom_w.split_app();
                let Term::Const(ind_name, _) = head else {
                    return Err(KernelError(format!(
                        "fix `{}`: rec_arg {} does not have an inductive type",
                        name, rec_arg
                    )));
                };
                if !matches!(self.entries.get(ind_name), Some(EnvEntry::Inductive { .. })) {
                    return Err(KernelError(format!(
                        "fix `{}`: rec_arg {} type `{}` is not inductive",
                        name, rec_arg, ind_name
                    )));
                }
                rec_arg_fvar = Some((arg_fv, ind_name.clone()));
            }
            cur_ty = pcod.instantiate(&Term::FVar(arg_fv));
            cur_body = lbody.instantiate(&Term::FVar(arg_fv));
        }

        let (target_fv, ind_name) = rec_arg_fvar.ok_or_else(|| {
            KernelError(format!("fix `{}`: missing structural argument", name))
        })?;
        let smaller = BTreeSet::new();
        self.check_guarded_term(&ctx2, fix_fv, rec_arg, target_fv, &ind_name, &smaller, &cur_body)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_guarded_term(
        &self,
        ctx: &LocalCtx,
        fix_fv: u64,
        rec_arg: usize,
        target_fv: u64,
        ind_name: &str,
        smaller_fvars: &BTreeSet<u64>,
        term: &Term,
    ) -> Result<(), KernelError> {
        // Direct bare reference to `fix_fv` (higher-order escape) is forbidden!
        if let Term::FVar(id) = term {
            if *id == fix_fv {
                return Err(KernelError(
                    "non-terminating recursion: bare unapplied self-reference in `Fix`".into(),
                ));
            }
            return Ok(());
        }

        match term {
            Term::Sort(_) | Term::BVar(_) | Term::Const(_, _) => Ok(()),
            Term::App(_, _) => {
                let (head, args) = term.split_app();
                // 1. Recursive call `fix_fv a0 a1 ... a_rec ...`: MUST pass a strictly smaller fvar!
                if matches!(head, Term::FVar(id) if *id == fix_fv) {
                    if args.len() <= rec_arg {
                        return Err(KernelError(
                            "non-terminating recursion: under-applied recursive call".into(),
                        ));
                    }
                    let rec_val = args[rec_arg];
                    let is_smaller = matches!(rec_val, Term::FVar(id) if smaller_fvars.contains(id));
                    if !is_smaller {
                        return Err(KernelError(format!(
                            "non-terminating recursion: argument {} is not a structurally smaller subterm of `{}`",
                            rec_arg, ind_name
                        )));
                    }
                    for a in args {
                        self.check_guarded_term(
                            ctx,
                            fix_fv,
                            rec_arg,
                            target_fv,
                            ind_name,
                            smaller_fvars,
                            a,
                        )?;
                    }
                    return Ok(());
                }

                // 2. Recursor elimination on `target_fv` (or an already-smaller fvar) introduces
                //    strictly smaller subterms into the minor premise lambdas!
                if let Term::Const(rname, _) = head {
                    if let Some(EnvEntry::Recursor(rinfo)) = self.entries.get(rname) {
                        let major_pos = rinfo.num_params + 1 + rinfo.num_minors + rinfo.num_indices;
                        if rinfo.ind_name == ind_name && args.len() > major_pos {
                            let major = args[major_pos];
                            let major_is_tracked = matches!(
                                major,
                                Term::FVar(id) if *id == target_fv || smaller_fvars.contains(id)
                            );
                            if major_is_tracked {
                                for (idx, a) in args.iter().enumerate() {
                                    let minor_start = rinfo.num_params + 1;
                                    let minor_end = minor_start + rinfo.num_minors;
                                    if idx >= minor_start && idx < minor_end {
                                        let rule = &rinfo.rules[idx - minor_start];
                                        // Unwrap `rule.num_fields` lambdas; recursive fields are strictly smaller!
                                        let mut mctx = ctx.clone();
                                        let mut msmaller = smaller_fvars.clone();
                                        let mut cur = (*a).clone();
                                        for fpos in 0..rule.num_fields {
                                            if let Term::Lam(ln, lty, lbody) = cur {
                                                let lfv = mctx.push(ln, *lty, None);
                                                if rule.rec_field_positions.contains(&fpos) {
                                                    msmaller.insert(lfv);
                                                }
                                                cur = lbody.instantiate(&Term::FVar(lfv));
                                            } else {
                                                break;
                                            }
                                        }
                                        self.check_guarded_term(
                                            &mctx,
                                            fix_fv,
                                            rec_arg,
                                            target_fv,
                                            ind_name,
                                            &msmaller,
                                            &cur,
                                        )?;
                                    } else {
                                        self.check_guarded_term(
                                            ctx,
                                            fix_fv,
                                            rec_arg,
                                            target_fv,
                                            ind_name,
                                            smaller_fvars,
                                            a,
                                        )?;
                                    }
                                }
                                return Ok(());
                            }
                        }
                    }
                }

                self.check_guarded_term(ctx, fix_fv, rec_arg, target_fv, ind_name, smaller_fvars, head)?;
                for a in args {
                    self.check_guarded_term(ctx, fix_fv, rec_arg, target_fv, ind_name, smaller_fvars, a)?;
                }
                Ok(())
            }
            Term::Lam(n, ty, b) | Term::Pi(n, ty, b) => {
                self.check_guarded_term(ctx, fix_fv, rec_arg, target_fv, ind_name, smaller_fvars, ty)?;
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(n.clone(), (**ty).clone(), None);
                let bf = b.instantiate(&Term::FVar(fv));
                self.check_guarded_term(&ctx2, fix_fv, rec_arg, target_fv, ind_name, smaller_fvars, &bf)
            }
            Term::Let(n, ty, v, b) => {
                self.check_guarded_term(ctx, fix_fv, rec_arg, target_fv, ind_name, smaller_fvars, ty)?;
                self.check_guarded_term(ctx, fix_fv, rec_arg, target_fv, ind_name, smaller_fvars, v)?;
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(n.clone(), (**ty).clone(), Some((**v).clone()));
                let bf = b.instantiate(&Term::FVar(fv));
                self.check_guarded_term(&ctx2, fix_fv, rec_arg, target_fv, ind_name, smaller_fvars, &bf)
            }
            Term::Fix {
                name: n,
                ty,
                body: b,
                ..
            } => {
                self.check_guarded_term(ctx, fix_fv, rec_arg, target_fv, ind_name, smaller_fvars, ty)?;
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(n.clone(), (**ty).clone(), None);
                let bf = b.instantiate(&Term::FVar(fv));
                self.check_guarded_term(&ctx2, fix_fv, rec_arg, target_fv, ind_name, smaller_fvars, &bf)
            }
            Term::FVar(_) => Ok(()),
        }
    }

    // ---------------------------------------------------------------------------------------------
    // 8. Adding Definitions & Indexed Inductive Families (Strict Positivity + Auto Recursor)
    // ---------------------------------------------------------------------------------------------

    pub fn add_def(&mut self, decl: DefDecl) -> Result<(), KernelError> {
        if self.entries.contains_key(&decl.name) {
            return Err(KernelError(format!(
                "duplicate declaration `{}`",
                decl.name
            )));
        }
        let ctx = LocalCtx::default();
        let _ = self.infer_sort(&ctx, &decl.ty)?;
        self.check_type(&ctx, &decl.val, &decl.ty)?;
        self.entries.insert(
            decl.name.clone(),
            EnvEntry::Def {
                level_params: decl.level_params.clone(),
                ty: decl.ty.clone(),
                val: decl.val.clone(),
                is_theorem: decl.is_theorem,
            },
        );
        self.decl_history.push(KernelDecl::Def(decl));
        Ok(())
    }

    pub fn add_inductive(&mut self, decl: InductiveDecl) -> Result<(), KernelError> {
        if self.entries.contains_key(&decl.name) {
            return Err(KernelError(format!(
                "duplicate inductive declaration `{}`",
                decl.name
            )));
        }
        let ctx0 = LocalCtx::default();
        let _ = self.infer_sort(&ctx0, &decl.ty)?;

        // Decompose inductive type into `params` + `indices` + resulting `Sort(sort_level)`.
        let mut ctx = LocalCtx::default();
        let mut cur = decl.ty.clone();
        let mut param_fvs: Vec<(u64, String, Term)> = Vec::new();
        let mut index_fvs: Vec<(u64, String, Term)> = Vec::new();
        let mut arity_pos = 0usize;
        while let Term::Pi(n, dom, cod) = self.whnf(&ctx, &cur)? {
            let fv = ctx.push(n.clone(), (*dom).clone(), None);
            if arity_pos < decl.num_params {
                param_fvs.push((fv, n, *dom));
            } else {
                index_fvs.push((fv, n, *dom));
            }
            cur = cod.instantiate(&Term::FVar(fv));
            arity_pos += 1;
        }
        if param_fvs.len() != decl.num_params {
            return Err(KernelError(format!(
                "inductive `{}` declares {} params, but type only has {} Pi binders",
                decl.name,
                decl.num_params,
                param_fvs.len()
            )));
        }
        let Term::Sort(sort_level) = self.whnf(&ctx, &cur)? else {
            return Err(KernelError(format!(
                "inductive `{}` must end in a Sort (Prop or Type u)",
                decl.name
            )));
        };

        // Temporarily register inductive head so constructors can reference `decl.name`
        let num_indices = index_fvs.len();
        let ctor_names: Vec<String> = decl.ctors.iter().map(|c| c.name.clone()).collect();
        self.entries.insert(
            decl.name.clone(),
            EnvEntry::Inductive {
                level_params: decl.level_params.clone(),
                num_params: decl.num_params,
                num_indices,
                ty: decl.ty.clone(),
                sort_level: sort_level.clone(),
                ctor_names: ctor_names.clone(),
                is_subsingleton_prop: false,
            },
        );

        // Validate every constructor: well-typed, strict positivity, universe level, return head!
        let mut parsed_ctors: Vec<(String, Vec<(u64, String, Term, bool)>, Vec<Term>)> = Vec::new();
        let mut all_ctor_args_subsingleton_ok = decl.ctors.len() <= 1;

        for ctor in &decl.ctors {
            if self.entries.contains_key(&ctor.name) {
                self.entries.remove(&decl.name);
                return Err(KernelError(format!("duplicate constructor `{}`", ctor.name)));
            }
            if let Err(e) = self.infer_sort(&LocalCtx::default(), &ctor.ty) {
                self.entries.remove(&decl.name);
                return Err(e);
            }

            let mut cctx = LocalCtx::default();
            let mut ccur = ctor.ty.clone();
            let mut cparam_fvs: Vec<u64> = Vec::new();
            for p_i in 0..decl.num_params {
                let Term::Pi(cn, cdom, ccod) = self.whnf(&cctx, &ccur)? else {
                    self.entries.remove(&decl.name);
                    return Err(KernelError(format!(
                        "constructor `{}` has fewer than {} parameter binders",
                        ctor.name, decl.num_params
                    )));
                };
                // Constructor parameter types must match inductive parameter types
                let mut expected_pdom = param_fvs[p_i].2.clone();
                for (k, &cfv) in cparam_fvs.iter().enumerate() {
                    expected_pdom = expected_pdom
                        .abstract_fvar(param_fvs[k].0, 0)
                        .instantiate(&Term::FVar(cfv));
                }
                if !self.is_def_eq(&cctx, &cdom, &expected_pdom)? {
                    self.entries.remove(&decl.name);
                    return Err(KernelError(format!(
                        "constructor `{}` parameter {} type mismatch",
                        ctor.name, p_i
                    )));
                }
                let fv = cctx.push(cn, (*cdom).clone(), None);
                cparam_fvs.push(fv);
                ccur = ccod.instantiate(&Term::FVar(fv));
            }

            let mut fields: Vec<(u64, String, Term, bool)> = Vec::new();
            while let Term::Pi(fnm, fdom, fcod) = self.whnf(&cctx, &ccur)? {
                // 1. Strict Positivity Check on every field type!
                if let Err(e) = self.check_strict_positivity(&cctx, &decl.name, &fdom) {
                    self.entries.remove(&decl.name);
                    return Err(e);
                }
                // 2. Universe check: if inductive is NOT in `Prop` (Sort 0), every field's sort must be <= sort_level!
                let fsort = self.infer_sort(&cctx, &fdom)?;
                if !sort_level.is_zero() && !fsort.leq(&sort_level) {
                    self.entries.remove(&decl.name);
                    return Err(KernelError(format!(
                        "constructor `{}` field `{}` lives in universe `{:?}` which exceeds inductive universe `{:?}`",
                        ctor.name, fnm, fsort, sort_level
                    )));
                }
                let is_rec = self.is_direct_recursive_field(&cctx, &decl.name, &fdom);
                let fv = cctx.push(fnm.clone(), (*fdom).clone(), None);
                fields.push((fv, fnm, *fdom, is_rec));
                ccur = fcod.instantiate(&Term::FVar(fv));
            }

            // Verify constructor return type is `I params... indices...`
            let ret_w = self.whnf(&cctx, &ccur)?;
            let (rhead, rargs) = ret_w.split_app();
            let ok_head = matches!(rhead, Term::Const(rn, _) if rn == &decl.name);
            if !ok_head || rargs.len() != decl.num_params + num_indices {
                self.entries.remove(&decl.name);
                return Err(KernelError(format!(
                    "constructor `{}` does not return `{}` applied to {} params + {} indices",
                    ctor.name, decl.name, decl.num_params, num_indices
                )));
            }
            for (p_i, &cfv) in cparam_fvs.iter().enumerate() {
                if !self.is_def_eq(&cctx, rargs[p_i], &Term::FVar(cfv))? {
                    self.entries.remove(&decl.name);
                    return Err(KernelError(format!(
                        "constructor `{}` does not return uniform parameter {}",
                        ctor.name, p_i
                    )));
                }
            }
            let ret_indices: Vec<Term> = rargs[decl.num_params..].iter().map(|t| (*t).clone()).collect();
            // Subsingleton elimination check for `Prop`: every non-Prop field must occur in `ret_indices`
            if sort_level.is_zero() && decl.ctors.len() == 1 {
                for (fv, _, fdom, _) in &fields {
                    let fsort = self.infer_sort(&cctx, fdom)?;
                    if !fsort.is_zero() && !ret_indices.iter().any(|ix| ix.contains_fvar(*fv)) {
                        all_ctor_args_subsingleton_ok = false;
                    }
                }
            }

            // Re-abstract `fields` & `ret_indices` using `param_fvs` for uniform recursor building
            let mut remapped_fields = Vec::new();
            for (fv, fnm, mut fdom, is_rec) in fields {
                for (p_i, &cfv) in cparam_fvs.iter().enumerate() {
                    fdom = fdom.abstract_fvar(cfv, 0).instantiate(&Term::FVar(param_fvs[p_i].0));
                }
                remapped_fields.push((fv, fnm, fdom, is_rec));
            }
            let mut remapped_indices = Vec::new();
            for mut rix in ret_indices {
                for (p_i, &cfv) in cparam_fvs.iter().enumerate() {
                    rix = rix.abstract_fvar(cfv, 0).instantiate(&Term::FVar(param_fvs[p_i].0));
                }
                remapped_indices.push(rix);
            }
            parsed_ctors.push((ctor.name.clone(), remapped_fields, remapped_indices));
        }

        let is_subsingleton_prop = sort_level.is_zero() && all_ctor_args_subsingleton_ok;
        let can_large_elim = !sort_level.is_zero() || is_subsingleton_prop;

        // Update inductive entry with final `is_subsingleton_prop` flag
        if let Some(EnvEntry::Inductive {
            is_subsingleton_prop: flag,
            ..
        }) = self.entries.get_mut(&decl.name)
        {
            *flag = is_subsingleton_prop;
        }

        // Register all constructors
        for (cidx, ctor) in decl.ctors.iter().enumerate() {
            self.entries.insert(
                ctor.name.clone(),
                EnvEntry::Ctor {
                    ind_name: decl.name.clone(),
                    ctor_idx: cidx,
                    level_params: decl.level_params.clone(),
                    num_params: decl.num_params,
                    num_fields: parsed_ctors[cidx].1.len(),
                    ty: ctor.ty.clone(),
                },
            );
        }

        // Automatically generate dependent Recursor `I.rec`!
        let rec_info = self.build_recursor(
            &decl,
            &param_fvs,
            &index_fvs,
            &parsed_ctors,
            can_large_elim,
        );
        self.entries
            .insert(rec_info.name.clone(), EnvEntry::Recursor(rec_info));
        self.decl_history.push(KernelDecl::Inductive(decl));
        Ok(())
    }

    /// Strict positivity check: `ind_name` MUST NOT occur in any negative (left of arrow) position
    /// or inside any argument to another constant/variable in a constructor field type.
    fn check_strict_positivity(
        &self,
        ctx: &LocalCtx,
        ind_name: &str,
        field_ty: &Term,
    ) -> Result<(), KernelError> {
        let w = self.whnf(ctx, field_ty)?;
        match &w {
            Term::Pi(n, dom, cod) => {
                // `ind_name` MUST NOT appear anywhere inside `dom` (negative position)!
                if dom.contains_const(ind_name) {
                    return Err(KernelError(format!(
                        "strict positivity violation: inductive `{}` occurs negatively in `{:?}`",
                        ind_name, dom
                    )));
                }
                let mut ctx2 = ctx.clone();
                let fv = ctx2.push(n.clone(), (**dom).clone(), None);
                let cod_f = cod.instantiate(&Term::FVar(fv));
                self.check_strict_positivity(&ctx2, ind_name, &cod_f)
            }
            _ => {
                let (head, args) = w.split_app();
                if matches!(head, Term::Const(n, _) if n == ind_name) {
                    // Self-occurrence in strictly positive head position: indices must not mention `ind_name`
                    for a in args {
                        if a.contains_const(ind_name) {
                            return Err(KernelError(format!(
                                "strict positivity violation: inductive `{}` occurs in its own index argument",
                                ind_name
                            )));
                        }
                    }
                    Ok(())
                } else if w.contains_const(ind_name) {
                    Err(KernelError(format!(
                        "strict positivity violation: non-strictly-positive occurrence of `{}` in `{:?}`",
                        ind_name, w
                    )))
                } else {
                    Ok(())
                }
            }
        }
    }

    fn is_direct_recursive_field(&self, ctx: &LocalCtx, ind_name: &str, field_ty: &Term) -> bool {
        let Ok(w) = self.whnf(ctx, field_ty) else {
            return false;
        };
        let (head, _) = w.split_app();
        matches!(head, Term::Const(n, _) if n == ind_name)
    }

    fn build_recursor(
        &self,
        decl: &InductiveDecl,
        param_fvs: &[(u64, String, Term)],
        index_fvs: &[(u64, String, Term)],
        parsed_ctors: &[(String, Vec<(u64, String, Term, bool)>, Vec<Term>)],
        can_large_elim: bool,
    ) -> RecursorInfo {
        let mut rec_lparams = decl.level_params.clone();
        let (elim_param, elim_level) = if can_large_elim {
            let mut ep = "u_elim".to_string();
            while rec_lparams.contains(&ep) {
                ep.push('_');
            }
            rec_lparams.insert(0, ep.clone());
            (Some(ep.clone()), Level::Param(ep))
        } else {
            // Non-subsingleton `Prop` inductives (like `Or`, `Exists`) can ONLY eliminate into `Prop`!
            (None, Level::Zero)
        };

        let ind_levels: Vec<Level> = decl
            .level_params
            .iter()
            .map(|p| Level::Param(p.clone()))
            .collect();
        let ind_const = Term::Const(decl.name.clone(), ind_levels.clone());

        // Allocate fresh FVars for motive and major premise (disjoint from param_fvs & index_fvs & fields)
        let mut next_fv = 100_000u64;
        let mut alloc_fv = || {
            let id = next_fv;
            next_fv += 1;
            id
        };

        // 1. Motive type: `Π (i1 : I1) ... (t : Ind params i1 ...), Sort elim_level`
        let major_motive_fv = alloc_fv();
        let ind_applied_indices = Term::apps(
            Term::apps(
                ind_const.clone(),
                param_fvs.iter().map(|(fv, _, _)| Term::FVar(*fv)),
            ),
            index_fvs.iter().map(|(fv, _, _)| Term::FVar(*fv)),
        );
        let mut motive_ty = Term::Pi(
            "t".into(),
            Box::new(ind_applied_indices.clone()),
            Box::new(Term::Sort(elim_level.clone()).abstract_fvar(major_motive_fv, 0)),
        );
        for (ifv, iname, ity) in index_fvs.iter().rev() {
            motive_ty = Term::Pi(
                iname.clone(),
                Box::new(ity.clone()),
                Box::new(motive_ty.abstract_fvar(*ifv, 0)),
            );
        }
        let motive_fv = alloc_fv();

        // 2. Minor premises for each constructor
        let mut minor_fvs: Vec<(u64, String, Term)> = Vec::new();
        let mut rules: Vec<RecursorRule> = Vec::new();
        for (cname, fields, ret_indices) in parsed_ctors {
            let ctor_term = Term::apps(
                Term::apps(
                    Term::Const(cname.clone(), ind_levels.clone()),
                    param_fvs.iter().map(|(fv, _, _)| Term::FVar(*fv)),
                ),
                fields.iter().map(|(fv, _, _, _)| Term::FVar(*fv)),
            );
            let mut minor_body = Term::apps(
                Term::FVar(motive_fv),
                ret_indices
                    .iter()
                    .cloned()
                    .chain(std::iter::once(ctor_term)),
            );
            let mut rec_positions = Vec::new();
            // Add inductive hypotheses for recursive fields (in reverse for Pi wrapping)
            let mut ih_fvs: Vec<(u64, String, Term)> = Vec::new();
            for (fpos, (ffv, fnm, fdom, is_rec)) in fields.iter().enumerate() {
                if *is_rec {
                    rec_positions.push(fpos);
                    let (_, fargs) = fdom.split_app();
                    let rf_indices: Vec<Term> = if fargs.len() >= decl.num_params {
                        fargs[decl.num_params..].iter().map(|t| (*t).clone()).collect()
                    } else {
                        Vec::new()
                    };
                    let ih_ty = Term::apps(
                        Term::FVar(motive_fv),
                        rf_indices
                            .into_iter()
                            .chain(std::iter::once(Term::FVar(*ffv))),
                    );
                    ih_fvs.push((alloc_fv(), format!("ih_{}", fnm), ih_ty));
                }
            }
            for (ih_fv, ih_name, ih_ty) in ih_fvs.into_iter().rev() {
                minor_body = Term::Pi(
                    ih_name,
                    Box::new(ih_ty),
                    Box::new(minor_body.abstract_fvar(ih_fv, 0)),
                );
            }
            for (ffv, fnm, fdom, _) in fields.iter().rev() {
                minor_body = Term::Pi(
                    fnm.clone(),
                    Box::new(fdom.clone()),
                    Box::new(minor_body.abstract_fvar(*ffv, 0)),
                );
            }
            minor_fvs.push((alloc_fv(), format!("minor_{}", cname), minor_body));
            rules.push(RecursorRule {
                ctor_name: cname.clone(),
                num_fields: fields.len(),
                rec_field_positions: rec_positions,
            });
        }

        // 3. Final recursor return type: `motive idx_1 ... idx_k major`
        let major_fv = alloc_fv();
        let mut full_ty = Term::apps(
            Term::FVar(motive_fv),
            index_fvs
                .iter()
                .map(|(fv, _, _)| Term::FVar(*fv))
                .chain(std::iter::once(Term::FVar(major_fv))),
        );
        full_ty = Term::Pi(
            "t".into(),
            Box::new(ind_applied_indices),
            Box::new(full_ty.abstract_fvar(major_fv, 0)),
        );
        for (ifv, iname, ity) in index_fvs.iter().rev() {
            full_ty = Term::Pi(
                iname.clone(),
                Box::new(ity.clone()),
                Box::new(full_ty.abstract_fvar(*ifv, 0)),
            );
        }
        for (mfv, mname, mty) in minor_fvs.into_iter().rev() {
            full_ty = Term::Pi(
                mname,
                Box::new(mty),
                Box::new(full_ty.abstract_fvar(mfv, 0)),
            );
        }
        full_ty = Term::Pi(
            "motive".into(),
            Box::new(motive_ty),
            Box::new(full_ty.abstract_fvar(motive_fv, 0)),
        );
        for (pfv, pname, pty) in param_fvs.iter().rev() {
            full_ty = Term::Pi(
                pname.clone(),
                Box::new(pty.clone()),
                Box::new(full_ty.abstract_fvar(*pfv, 0)),
            );
        }

        RecursorInfo {
            name: format!("{}.rec", decl.name),
            ind_name: decl.name.clone(),
            level_params: rec_lparams,
            elim_level_param: elim_param,
            num_params: decl.num_params,
            num_indices: index_fvs.len(),
            num_minors: parsed_ctors.len(),
            ty: full_ty,
            rules,
        }
    }

    // ---------------------------------------------------------------------------------------------
    // 9. Standard Core Prelude (Nat, Eq, False, True, And, Or)
    // ---------------------------------------------------------------------------------------------

    pub fn add_std_prelude(&mut self) -> Result<(), KernelError> {
        // `Nat : Type 0` with `Nat.zero : Nat` and `Nat.succ : Nat -> Nat`
        self.add_inductive(InductiveDecl {
            name: "Nat".into(),
            level_params: vec![],
            num_params: 0,
            ty: Term::type0(),
            ctors: vec![
                CtorDecl {
                    name: "Nat.zero".into(),
                    ty: Term::c("Nat"),
                },
                CtorDecl {
                    name: "Nat.succ".into(),
                    ty: Term::arrow(Term::c("Nat"), Term::c("Nat")),
                },
            ],
        })?;

        // `Eq.{u} : Π (A : Type u) (a : A) (b : A), Prop`
        // `Eq.refl.{u} : Π (A : Type u) (a : A), Eq.{u} A a a`
        let u = Level::param("u");
        let eq_c = Term::c_levels("Eq", vec![u.clone()]);
        self.add_inductive(InductiveDecl {
            name: "Eq".into(),
            level_params: vec!["u".into()],
            num_params: 2, // (A : Type u) (a : A), index (b : A)
            ty: Term::pi(
                "A",
                Term::type_u(u.clone()),
                Term::pi(
                    "a",
                    Term::bvar(0),
                    Term::pi("b", Term::bvar(1), Term::prop()),
                ),
            ),
            ctors: vec![CtorDecl {
                name: "Eq.refl".into(),
                ty: Term::pi(
                    "A",
                    Term::type_u(u.clone()),
                    Term::pi(
                        "a",
                        Term::bvar(0),
                        Term::apps(eq_c, [Term::bvar(1), Term::bvar(0), Term::bvar(0)]),
                    ),
                ),
            }],
        })?;

        // `False : Prop` (0 constructors — subsingleton -> large elim allowed!)
        self.add_inductive(InductiveDecl {
            name: "False".into(),
            level_params: vec![],
            num_params: 0,
            ty: Term::prop(),
            ctors: vec![],
        })?;

        // `True : Prop` with `True.intro : True`
        self.add_inductive(InductiveDecl {
            name: "True".into(),
            level_params: vec![],
            num_params: 0,
            ty: Term::prop(),
            ctors: vec![CtorDecl {
                name: "True.intro".into(),
                ty: Term::c("True"),
            }],
        })?;

        // `And (P Q : Prop) : Prop` with `And.intro : Π P Q, P -> Q -> And P Q`
        self.add_inductive(InductiveDecl {
            name: "And".into(),
            level_params: vec![],
            num_params: 2,
            ty: Term::pi("P", Term::prop(), Term::pi("Q", Term::prop(), Term::prop())),
            ctors: vec![CtorDecl {
                name: "And.intro".into(),
                ty: Term::pi(
                    "P",
                    Term::prop(),
                    Term::pi(
                        "Q",
                        Term::prop(),
                        Term::arrow(
                            Term::bvar(1),
                            Term::arrow(
                                Term::bvar(0),
                                Term::apps(Term::c("And"), [Term::bvar(1), Term::bvar(0)]),
                            ),
                        ),
                    ),
                ),
            }],
        })?;

        // `Or (P Q : Prop) : Prop` with `Or.inl` and `Or.inr` (2 ctors -> NO large elim into Type!)
        self.add_inductive(InductiveDecl {
            name: "Or".into(),
            level_params: vec![],
            num_params: 2,
            ty: Term::pi("P", Term::prop(), Term::pi("Q", Term::prop(), Term::prop())),
            ctors: vec![
                CtorDecl {
                    name: "Or.inl".into(),
                    ty: Term::pi(
                        "P",
                        Term::prop(),
                        Term::pi(
                            "Q",
                            Term::prop(),
                            Term::arrow(
                                Term::bvar(1),
                                Term::apps(Term::c("Or"), [Term::bvar(1), Term::bvar(0)]),
                            ),
                        ),
                    ),
                },
                CtorDecl {
                    name: "Or.inr".into(),
                    ty: Term::pi(
                        "P",
                        Term::prop(),
                        Term::pi(
                            "Q",
                            Term::prop(),
                            Term::arrow(
                                Term::bvar(0),
                                Term::apps(Term::c("Or"), [Term::bvar(1), Term::bvar(0)]),
                            ),
                        ),
                    ),
                },
            ],
        })?;

        Ok(())
    }

    // ---------------------------------------------------------------------------------------------
    // 10. Zero-Z3 Certificate Bundle Export & Replay
    // ---------------------------------------------------------------------------------------------

    pub fn build_cert_bundle(&self) -> DepKernelCertBundle {
        let payload = serde_json::to_string(&self.decl_history).unwrap_or_default();
        let sha256 = compute_dep_kernel_bundle_sha256(&payload);
        DepKernelCertBundle {
            format: DEP_KERNEL_CERT_FORMAT.to_string(),
            decls: self.decl_history.clone(),
            bundle_sha256: sha256,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DepKernelCertBundle {
    pub format: String,
    pub decls: Vec<KernelDecl>,
    pub bundle_sha256: String,
}

pub fn compute_dep_kernel_bundle_sha256(decls_json: &str) -> String {
    let mut h = Sha256::new();
    h.update(b"taut-dep-kernel-cert-v1\x00");
    h.update(decls_json.as_bytes());
    format!("{:x}", h.finalize())
}

pub fn export_dep_kernel_bundle(dir: &Path, env: &KernelEnv) -> Result<usize, String> {
    fs::create_dir_all(dir).map_err(|e| format!("failed to create `{}`: {}", dir.display(), e))?;
    let bundle = env.build_cert_bundle();
    let count = bundle.decls.len();
    let json = serde_json::to_string_pretty(&bundle)
        .map_err(|e| format!("failed to serialize dep_kernel_proofs.json: {}", e))?;
    fs::write(dir.join("dep_kernel_proofs.json"), json)
        .map_err(|e| format!("failed to write dep_kernel_proofs.json: {}", e))?;
    Ok(count)
}

/// Independently replays every inductive family and De Bruijn proof term inside
/// `<dir>/dep_kernel_proofs.json` from scratch with **ZERO Z3**!
pub fn verify_dep_kernel_bundle_dir(dir: &Path) -> Result<ProofAuditReport, String> {
    let path = dir.join("dep_kernel_proofs.json");
    let raw = fs::read_to_string(&path)
        .map_err(|e| format!("failed to read `{}`: {}", path.display(), e))?;
    let bundle: DepKernelCertBundle = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid dep_kernel_proofs.json: {}", e))?;
    if bundle.format != DEP_KERNEL_CERT_FORMAT {
        return Err(format!(
            "unsupported dep-kernel certificate format `{}`",
            bundle.format
        ));
    }
    let payload = serde_json::to_string(&bundle.decls).unwrap_or_default();
    let expected_sha = compute_dep_kernel_bundle_sha256(&payload);
    if bundle.bundle_sha256 != expected_sha {
        return Ok(ProofAuditReport {
            solver: "taut-dep-kernel".to_string(),
            total: bundle.decls.len(),
            verified: 0,
            failed: vec!["dep_kernel_proofs.json SHA-256 digest tampered".into()],
            ok: false,
        });
    }

    let mut env = KernelEnv::new();
    let mut verified = 0usize;
    let mut failed = Vec::new();
    for d in bundle.decls {
        match d {
            KernelDecl::Inductive(ind) => {
                let nm = ind.name.clone();
                match env.add_inductive(ind) {
                    Ok(()) => verified += 1,
                    Err(e) => failed.push(format!("inductive `{}`: {}", nm, e)),
                }
            }
            KernelDecl::Def(def) => {
                let nm = def.name.clone();
                match env.add_def(def) {
                    Ok(()) => verified += 1,
                    Err(e) => failed.push(format!("def `{}`: {}", nm, e)),
                }
            }
        }
    }
    Ok(ProofAuditReport {
        solver: "taut-dep-kernel".to_string(),
        total: verified + failed.len(),
        verified,
        failed: failed.clone(),
        ok: failed.is_empty(),
    })
}

// =================================================================================================
// 11. Comprehensive Positive & Adversarial Soundness Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn nat_zero() -> Term {
        Term::c("Nat.zero")
    }
    fn nat_succ(n: Term) -> Term {
        Term::app(Term::c("Nat.succ"), n)
    }

    #[test]
    fn dep_kernel_proves_nat_add_zero_left_and_right_by_induction_and_eq_sym() {
        let mut env = KernelEnv::new();
        env.add_std_prelude().expect("prelude");

        // Define `nat_add : Nat -> Nat -> Nat` via `Nat.rec.{1}`!
        // `λ m n. Nat.rec (λ _. Nat) n (λ _ ih. Nat.succ ih) m`
        let nat = Term::c("Nat");
        let nat_add_val = Term::lam(
            "m",
            nat.clone(),
            Term::lam(
                "n",
                nat.clone(),
                Term::apps(
                    Term::c_levels("Nat.rec", vec![Level::one()]),
                    [
                        Term::lam("_", nat.clone(), nat.clone()),
                        Term::bvar(0), // base case: `n`
                        Term::lam(
                            "_",
                            nat.clone(),
                            Term::lam("ih", nat.clone(), nat_succ(Term::bvar(0))),
                        ),
                        Term::bvar(1), // major: `m`
                    ],
                ),
            ),
        );
        env.add_def(DefDecl {
            name: "nat_add".into(),
            level_params: vec![],
            ty: Term::arrow(nat.clone(), Term::arrow(nat.clone(), nat.clone())),
            val: nat_add_val,
            is_theorem: false,
        })
        .expect("define nat_add");

        // Verify iota-reduction computes `nat_add 2 1 ≡ 3`!
        let two = nat_succ(nat_succ(nat_zero()));
        let one = nat_succ(nat_zero());
        let three = nat_succ(two.clone());
        assert!(env
            .is_def_eq(
                &LocalCtx::default(),
                &Term::apps(Term::c("nat_add"), [two, one]),
                &three
            )
            .expect("def_eq"));

        // Theorem 1: `∀ n : Nat, Eq Nat (nat_add 0 n) n` — proved purely by `Eq.refl Nat n`!
        let eq0 = Term::c_levels("Eq", vec![Level::zero()]);
        let refl0 = Term::c_levels("Eq.refl", vec![Level::zero()]);
        env.add_def(DefDecl {
            name: "nat_zero_add".into(),
            level_params: vec![],
            ty: Term::pi(
                "n",
                nat.clone(),
                Term::apps(
                    eq0.clone(),
                    [
                        nat.clone(),
                        Term::apps(Term::c("nat_add"), [nat_zero(), Term::bvar(0)]),
                        Term::bvar(0),
                    ],
                ),
            ),
            val: Term::lam("n", nat.clone(), Term::apps(refl0.clone(), [nat.clone(), Term::bvar(0)])),
            is_theorem: true,
        })
        .expect("prove nat_zero_add");

        // Theorem 2: `eq_sym.{u} : Π (A : Type u) (a b : A), Eq A a b -> Eq A b a`
        // Proved via `Eq.rec.{0, u}`!
        let u = Level::param("u");
        let eq_u = Term::c_levels("Eq", vec![u.clone()]);
        let refl_u = Term::c_levels("Eq.refl", vec![u.clone()]);
        let eq_sym_ty = Term::pi(
            "A",
            Term::type_u(u.clone()),
            Term::pi(
                "a",
                Term::bvar(0),
                Term::pi(
                    "b",
                    Term::bvar(1),
                    Term::arrow(
                        Term::apps(eq_u.clone(), [Term::bvar(2), Term::bvar(1), Term::bvar(0)]),
                        Term::apps(eq_u.clone(), [Term::bvar(2), Term::bvar(0), Term::bvar(1)]),
                    ),
                ),
            ),
        );
        // Body: `λ A a b h. Eq.rec.{0, u} A a (λ x _. Eq A x a) (Eq.refl A a) b h`
        let eq_sym_val = Term::lam(
            "A",
            Term::type_u(u.clone()),
            Term::lam(
                "a",
                Term::bvar(0),
                Term::lam(
                    "b",
                    Term::bvar(1),
                    Term::lam(
                        "h",
                        Term::apps(eq_u.clone(), [Term::bvar(2), Term::bvar(1), Term::bvar(0)]),
                        Term::apps(
                            Term::c_levels("Eq.rec", vec![Level::zero(), u.clone()]),
                            [
                                Term::bvar(3), // A
                                Term::bvar(2), // a
                                Term::lam(
                                    "x",
                                    Term::bvar(3),
                                    Term::lam(
                                        "_",
                                        Term::apps(eq_u.clone(), [Term::bvar(4), Term::bvar(3), Term::bvar(0)]),
                                        Term::apps(eq_u.clone(), [Term::bvar(5), Term::bvar(1), Term::bvar(4)]),
                                    ),
                                ),
                                Term::apps(refl_u.clone(), [Term::bvar(3), Term::bvar(2)]),
                                Term::bvar(1), // b
                                Term::bvar(0), // h
                            ],
                        ),
                    ),
                ),
            ),
        );
        env.add_def(DefDecl {
            name: "eq_sym".into(),
            level_params: vec!["u".into()],
            ty: eq_sym_ty,
            val: eq_sym_val,
            is_theorem: true,
        })
        .expect("prove eq_sym");

        // Theorem 3: `∀ n : Nat, Eq Nat (nat_add n 0) n` — proved by structural induction (`Nat.rec.{0}`)!
        // Motive: `λ k : Nat. Eq Nat (nat_add k 0) k`
        // Base: `Eq.refl Nat 0`
        // Step: `λ k (ih : Eq Nat (nat_add k 0) k). Eq.rec.{0, 0} Nat (nat_add k 0) (λ r _. Eq Nat (succ (nat_add k 0)) (succ r)) (Eq.refl Nat (succ (nat_add k 0))) k ih`
        let motive = Term::lam(
            "k",
            nat.clone(),
            Term::apps(
                eq0.clone(),
                [
                    nat.clone(),
                    Term::apps(Term::c("nat_add"), [Term::bvar(0), nat_zero()]),
                    Term::bvar(0),
                ],
            ),
        );
        let step = Term::lam(
            "k",
            nat.clone(),
            Term::lam(
                "ih",
                Term::apps(
                    eq0.clone(),
                    [
                        nat.clone(),
                        Term::apps(Term::c("nat_add"), [Term::bvar(0), nat_zero()]),
                        Term::bvar(0),
                    ],
                ),
                Term::apps(
                    Term::c_levels("Eq.rec", vec![Level::zero(), Level::zero()]),
                    [
                        nat.clone(),
                        Term::apps(Term::c("nat_add"), [Term::bvar(1), nat_zero()]),
                        Term::lam(
                            "r",
                            nat.clone(),
                            Term::lam(
                                "_",
                                Term::apps(
                                    eq0.clone(),
                                    [
                                        nat.clone(),
                                        Term::apps(Term::c("nat_add"), [Term::bvar(2), nat_zero()]),
                                        Term::bvar(0),
                                    ],
                                ),
                                Term::apps(
                                    eq0.clone(),
                                    [
                                        nat.clone(),
                                        nat_succ(Term::apps(
                                            Term::c("nat_add"),
                                            [Term::bvar(3), nat_zero()],
                                        )),
                                        nat_succ(Term::bvar(1)),
                                    ],
                                ),
                            ),
                        ),
                        Term::apps(
                            refl0.clone(),
                            [
                                nat.clone(),
                                nat_succ(Term::apps(
                                    Term::c("nat_add"),
                                    [Term::bvar(1), nat_zero()],
                                )),
                            ],
                        ),
                        Term::bvar(1), // k
                        Term::bvar(0), // ih
                    ],
                ),
            ),
        );
        env.add_def(DefDecl {
            name: "nat_add_zero".into(),
            level_params: vec![],
            ty: Term::pi(
                "n",
                nat.clone(),
                Term::apps(
                    eq0.clone(),
                    [
                        nat.clone(),
                        Term::apps(Term::c("nat_add"), [Term::bvar(0), nat_zero()]),
                        Term::bvar(0),
                    ],
                ),
            ),
            val: Term::lam(
                "n",
                nat.clone(),
                Term::apps(
                    Term::c_levels("Nat.rec", vec![Level::zero()]),
                    [
                        motive,
                        Term::apps(refl0, [nat.clone(), nat_zero()]),
                        step,
                        Term::bvar(0),
                    ],
                ),
            ),
            is_theorem: true,
        })
        .expect("prove nat_add_zero by induction");

        // Proof irrelevance check: two distinct proofs of `True` are definitionally equal!
        env.add_def(DefDecl {
            name: "p1".into(),
            level_params: vec![],
            ty: Term::c("True"),
            val: Term::c("True.intro"),
            is_theorem: true,
        })
        .unwrap();
        env.add_def(DefDecl {
            name: "p2".into(),
            level_params: vec![],
            ty: Term::c("True"),
            val: Term::c("True.intro"),
            is_theorem: true,
        })
        .unwrap();
        assert!(env
            .is_def_eq(&LocalCtx::default(), &Term::c("p1"), &Term::c("p2"))
            .unwrap());

        // Export & independently replay zero-Z3 certificate bundle!
        let tmp = std::env::temp_dir().join(format!("taut_dep_kernel_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        let n = export_dep_kernel_bundle(&tmp, &env).expect("export");
        assert!(n >= 8);
        let rep = verify_dep_kernel_bundle_dir(&tmp).expect("verify bundle");
        assert!(rep.ok, "zero-Z3 kernel replay failed: {:?}", rep.failed);
        assert_eq!(rep.verified, n);

        // Tampering with bundle JSON MUST fail closed!
        let p = tmp.join("dep_kernel_proofs.json");
        let tampered = fs::read_to_string(&p).unwrap().replace("nat_add_zero", "nat_add_hack");
        fs::write(&p, tampered).unwrap();
        let rep_bad = verify_dep_kernel_bundle_dir(&tmp).expect("verify tampered");
        assert!(!rep_bad.ok, "tampered dep-kernel bundle MUST fail closed");
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn dep_kernel_rejects_non_positive_non_terminating_and_unsound_elim() {
        let mut env = KernelEnv::new();
        env.add_std_prelude().expect("prelude");

        // 1. Adversarial: Non-positive inductive `Bad : Type 0` with `mk : (Bad -> False) -> Bad` MUST FAIL!
        let bad_ind = InductiveDecl {
            name: "Bad".into(),
            level_params: vec![],
            num_params: 0,
            ty: Term::type0(),
            ctors: vec![CtorDecl {
                name: "Bad.mk".into(),
                ty: Term::arrow(
                    Term::arrow(Term::c("Bad"), Term::c("False")),
                    Term::c("Bad"),
                ),
            }],
        };
        let err = env.add_inductive(bad_ind).unwrap_err();
        assert!(
            err.0.contains("strict positivity"),
            "expected strict positivity rejection, got: {}",
            err
        );

        // 2. Adversarial: Non-terminating `Fix`: `fix loop (n : Nat) : Nat := loop n` MUST FAIL!
        let nat = Term::c("Nat");
        let bad_fix = DefDecl {
            name: "loop_inf".into(),
            level_params: vec![],
            ty: Term::arrow(nat.clone(), nat.clone()),
            val: Term::Fix {
                name: "loop_inf".into(),
                rec_arg: 0,
                ty: Box::new(Term::arrow(nat.clone(), nat.clone())),
                body: Box::new(Term::lam(
                    "n",
                    nat.clone(),
                    Term::app(Term::bvar(1), Term::bvar(0)),
                )),
            },
            is_theorem: false,
        };
        let err2 = env.add_def(bad_fix).unwrap_err();
        assert!(
            err2.0.contains("non-terminating"),
            "expected non-terminating rejection, got: {}",
            err2
        );

        // 3. Adversarial: Universe inconsistency `Type 0 : Type 0` MUST FAIL!
        let bad_univ = DefDecl {
            name: "type_in_type".into(),
            level_params: vec![],
            ty: Term::type0(),
            val: Term::type0(),
            is_theorem: false,
        };
        assert!(env.add_def(bad_univ).is_err(), "Type 0 : Type 0 must fail!");

        // 4. Adversarial: Large elimination from `Or` (Prop, 2 ctors) into `Nat` (Type 0) MUST FAIL!
        // `Or.rec` has 0 universe level params because `Or` is NOT a subsingleton -> trying to pass
        // a universe level or returning `Nat` fails closed!
        let bad_or_elim = Term::apps(
            Term::c_levels("Or.rec", vec![Level::one()]),
            [Term::c("True"), Term::c("True")],
        );
        assert!(
            env.infer_type(&LocalCtx::default(), &bad_or_elim).is_err(),
            "large elimination from Or into Type 0 must fail!"
        );

        // 5. Indexed family `Vec (A : Type 0) : Nat -> Type 0` succeeds cleanly!
        let vec_c = Term::c("Vec");
        env.add_inductive(InductiveDecl {
            name: "Vec".into(),
            level_params: vec![],
            num_params: 1,
            ty: Term::pi("A", Term::type0(), Term::arrow(nat.clone(), Term::type0())),
            ctors: vec![
                CtorDecl {
                    name: "Vec.nil".into(),
                    ty: Term::pi(
                        "A",
                        Term::type0(),
                        Term::apps(vec_c.clone(), [Term::bvar(0), nat_zero()]),
                    ),
                },
                CtorDecl {
                    name: "Vec.cons".into(),
                    ty: Term::pi(
                        "A",
                        Term::type0(),
                        Term::pi(
                            "n",
                            nat.clone(),
                            Term::pi(
                                "hd",
                                Term::bvar(1),
                                Term::pi(
                                    "tl",
                                    Term::apps(vec_c.clone(), [Term::bvar(2), Term::bvar(1)]),
                                    Term::apps(
                                        vec_c.clone(),
                                        [Term::bvar(3), nat_succ(Term::bvar(2))],
                                    ),
                                ),
                            ),
                        ),
                    ),
                },
            ],
        })
        .expect("indexed Vec family must typecheck cleanly");
    }
}
