//! Iris-Style Concurrent Separation Logic & Partial Commutative Monoids (PCM) (Layer-3).
//!
//! Zero external dependencies (`wasm32-unknown-unknown` compatible, zero Z3 dependency).
//! Provides:
//! 1. Verified Partial Commutative Monoids (`Pcm` trait + law checker):
//!    - `Frac` (exact rational fractional permissions `q ∈ (0, 1]`)
//!    - `Excl<T>` (exclusive linear token)
//!    - `Agree<T>` (persistent immutable agreement)
//!    - `AuthInt` / `FragInt` (Iris Authoritative Resource Algebra + Frame-Preserving Updates)
//! 2. Separating Conjunction & `GhostCell` points-to (`pts_to(loc, frac, val)`) with fractional
//!    split/join and full-permission (`q == 1`) write soundness.
//! 3. Atomic Invariant Mask Discipline (`InvMask`: forbids re-entrant double-open `E0755` and
//!    unclosed invariant leaks `E0756`).
//! 4. Prophecy Variables (`Prophecy` with linear one-shot `resolve_prophecy`: forbids double
//!    resolution `E0757` and leaked prophecies `E0758`) for non-blocking lock-free linearization points.
//! 5. Program-level static checker `check_program_sep_logic(program)` wired into `taut-verify`
//!    (100% 0-byte runtime erased via `ghost { ... }` / `ghost linear record` in `taut-lower`).

use crate::diag::{Diagnostic, ObligationCategory, ObligationKind, ProofRecord, ProofTier};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

// =================================================================================================
// 1. Partial Commutative Monoids (PCM) & Resource Algebras
// =================================================================================================

pub trait Pcm: Clone + PartialEq + Eq + std::fmt::Debug {
    fn unit() -> Self;
    fn valid(&self) -> bool;
    fn op(&self, other: &Self) -> Self;

    /// Frame-preserving update `self ~~> next`: for every frame `f`,
    /// `valid(self • f)` implies `valid(next • f)`.
    fn is_frame_preserving_update(&self, next: &Self, sample_frames: &[Self]) -> bool {
        if !next.valid() {
            return false;
        }
        sample_frames
            .iter()
            .all(|f| !self.op(f).valid() || next.op(f).valid())
    }
}

/// Checks PCM algebraic laws (unit, commutativity, associativity, validity-downward-closure)
/// across a finite witness set `elems`.
pub fn verify_pcm_laws<P: Pcm>(elems: &[P]) -> Result<(), String> {
    let u = P::unit();
    if !u.valid() {
        return Err("PCM law violation: unit element must be valid".into());
    }
    for a in elems {
        if a.op(&u) != *a || u.op(a) != *a {
            return Err(format!("PCM unit law failed for {:?}", a));
        }
        for b in elems {
            let ab = a.op(b);
            let ba = b.op(a);
            if ab != ba {
                return Err(format!("PCM commutativity failed for {:?} • {:?}", a, b));
            }
            if ab.valid() && (!a.valid() || !b.valid()) {
                return Err(format!(
                    "PCM validity-downward-closure failed for {:?} • {:?}",
                    a, b
                ));
            }
            for c in elems {
                if ab.op(c) != a.op(&b.op(c)) {
                    return Err(format!(
                        "PCM associativity failed for ({:?} • {:?}) • {:?}",
                        a, b, c
                    ));
                }
            }
        }
    }
    Ok(())
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

/// Exact rational fractional permission `num / den` (`Unit = 0/1`, valid iff `0 <= num <= den` and `den > 0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Frac {
    pub num: u64,
    pub den: u64,
    pub invalid: bool,
}

impl Frac {
    pub fn new(num: u64, den: u64) -> Self {
        if den == 0 || num > den {
            return Self {
                num: 0,
                den: 1,
                invalid: true,
            };
        }
        if num == 0 {
            return Self::unit();
        }
        let g = gcd_u64(num, den);
        Self {
            num: num / g,
            den: den / g,
            invalid: false,
        }
    }
    pub fn full() -> Self {
        Self::new(1, 1)
    }
    pub fn half() -> Self {
        Self::new(1, 2)
    }
    pub fn is_full(&self) -> bool {
        !self.invalid && self.num == 1 && self.den == 1
    }
    pub fn is_positive(&self) -> bool {
        !self.invalid && self.num > 0 && self.num <= self.den
    }
    /// Splits `self` into two equal halves `(q/2, q/2)`.
    pub fn split_half(&self) -> Option<(Self, Self)> {
        if !self.is_positive() {
            return None;
        }
        let h = Self::new(self.num, self.den.checked_mul(2)?);
        Some((h, h))
    }
    /// Subtracts `sub` from `self` if `sub <= self` (for partial fractional transfer).
    pub fn checked_sub(&self, sub: &Self) -> Option<Self> {
        if self.invalid || sub.invalid {
            return None;
        }
        let lhs = (self.num as u128) * (sub.den as u128);
        let rhs = (sub.num as u128) * (self.den as u128);
        if lhs < rhs {
            return None;
        }
        let den = (self.den as u128) * (sub.den as u128);
        if den > u64::MAX as u128 {
            return None;
        }
        Some(Self::new((lhs - rhs) as u64, den as u64))
    }
}

impl Pcm for Frac {
    fn unit() -> Self {
        Self {
            num: 0,
            den: 1,
            invalid: false,
        }
    }
    fn valid(&self) -> bool {
        !self.invalid && self.den > 0 && self.num <= self.den
    }
    fn op(&self, other: &Self) -> Self {
        if self.invalid || other.invalid {
            return Self {
                num: 0,
                den: 1,
                invalid: true,
            };
        }
        let num = (self.num as u128) * (other.den as u128) + (other.num as u128) * (self.den as u128);
        let den = (self.den as u128) * (other.den as u128);
        if num > den || den > u64::MAX as u128 {
            return Self {
                num: 0,
                den: 1,
                invalid: true,
            };
        }
        Self::new(num as u64, den as u64)
    }
}

/// Exclusive ownership resource algebra (`Excl(v) • Excl(_) = Invalid`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Excl<T> {
    Unit,
    Own(T),
    Invalid,
}

impl<T: Clone + PartialEq + Eq + std::fmt::Debug> Pcm for Excl<T> {
    fn unit() -> Self {
        Excl::Unit
    }
    fn valid(&self) -> bool {
        !matches!(self, Excl::Invalid)
    }
    fn op(&self, other: &Self) -> Self {
        match (self, other) {
            (Excl::Unit, x) | (x, Excl::Unit) => x.clone(),
            _ => Excl::Invalid,
        }
    }
}

/// Persistent Agreement resource algebra (`Agree(a) • Agree(b) = Agree(a)` iff `a == b`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Agree<T> {
    Unit,
    Val(T),
    Invalid,
}

impl<T: Clone + PartialEq + Eq + std::fmt::Debug> Pcm for Agree<T> {
    fn unit() -> Self {
        Agree::Unit
    }
    fn valid(&self) -> bool {
        !matches!(self, Agree::Invalid)
    }
    fn op(&self, other: &Self) -> Self {
        match (self, other) {
            (Agree::Unit, x) | (x, Agree::Unit) => x.clone(),
            (Agree::Val(a), Agree::Val(b)) if a == b => Agree::Val(a.clone()),
            _ => Agree::Invalid,
        }
    }
}

/// Iris Authoritative Resource Algebra over non-negative additive integer counts (`Auth(n) • Frag(k)`).
/// - `Auth(n) • Auth(_) = Invalid` (authoritative piece is strictly unique!)
/// - `Frag(k1) • Frag(k2) = Frag(k1 + k2)`
/// - `Auth(n) • Frag(k)` is valid iff `k <= n`!
/// - Frame-preserving update: `(Auth(n) • Frag(k)) ~~> (Auth(n + d) • Frag(k + d))` whenever `n + d >= 0 && k + d >= 0`!
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AuthNat {
    Elem { auth: Option<u64>, frag: u64 },
    Invalid,
}

impl AuthNat {
    pub fn auth(n: u64) -> Self {
        AuthNat::Elem {
            auth: Some(n),
            frag: 0,
        }
    }
    pub fn frag(k: u64) -> Self {
        AuthNat::Elem {
            auth: None,
            frag: k,
        }
    }
    pub fn both(n: u64, k: u64) -> Self {
        if k > n {
            AuthNat::Invalid
        } else {
            AuthNat::Elem {
                auth: Some(n),
                frag: k,
            }
        }
    }
    /// Sound local frame-preserving update: increases both `auth` and `frag` by `delta`.
    pub fn fpu_add(&self, delta: u64) -> Option<Self> {
        match self {
            AuthNat::Elem {
                auth: Some(n),
                frag: k,
            } if *k <= *n => Some(AuthNat::Elem {
                auth: Some(n.checked_add(delta)?),
                frag: k.checked_add(delta)?,
            }),
            _ => None,
        }
    }
    /// Sound local frame-preserving update: decreases both `auth` and `frag` by `delta` (requires `frag >= delta`).
    pub fn fpu_sub(&self, delta: u64) -> Option<Self> {
        match self {
            AuthNat::Elem {
                auth: Some(n),
                frag: k,
            } if *k <= *n && *k >= delta => Some(AuthNat::Elem {
                auth: Some(*n - delta),
                frag: *k - delta,
            }),
            _ => None,
        }
    }
}

impl Pcm for AuthNat {
    fn unit() -> Self {
        AuthNat::Elem {
            auth: None,
            frag: 0,
        }
    }
    fn valid(&self) -> bool {
        match self {
            AuthNat::Elem { auth: Some(n), frag: k } => k <= n,
            AuthNat::Elem { auth: None, .. } => true,
            AuthNat::Invalid => false,
        }
    }
    fn op(&self, other: &Self) -> Self {
        match (self, other) {
            (
                AuthNat::Elem { auth: a1, frag: f1 },
                AuthNat::Elem { auth: a2, frag: f2 },
            ) => {
                let auth = match (a1, a2) {
                    (Some(_), Some(_)) => return AuthNat::Invalid,
                    (Some(n), None) | (None, Some(n)) => Some(*n),
                    (None, None) => None,
                };
                let Some(frag) = f1.checked_add(*f2) else {
                    return AuthNat::Invalid;
                };
                if let Some(n) = auth {
                    if frag > n {
                        return AuthNat::Invalid;
                    }
                }
                AuthNat::Elem { auth, frag }
            }
            _ => AuthNat::Invalid,
        }
    }
}

// =================================================================================================
// 2. Separating Heap (`GhostCell`), Atomic Invariant Masks & Linear Prophecies
// =================================================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GhostCellRes {
    /// Fresh allocation identity assigned at `ghost_cell_new` and preserved across splits/joins.
    /// Prevents unsoundly joining fractional halves belonging to distinct allocations.
    pub alloc_id: u64,
    pub frac: Frac,
    pub value: Option<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProphecyState {
    Unresolved,
    Resolved(Option<i64>),
}

#[derive(Debug, Clone, Default)]
pub struct SepLogicState {
    /// Monotonic fresh allocation identity counter for `GhostCell` resources.
    pub next_alloc_id: u64,
    /// Named `GhostCell` ownership slices `loc -> (alloc_id, Frac, abstract value)`.
    pub cells: BTreeMap<String, GhostCellRes>,
    /// Named `AuthNat` resources `name -> AuthNat`.
    pub auth_res: BTreeMap<String, AuthNat>,
    /// Named `Agree<i64>` resources.
    pub agree_res: BTreeMap<String, Agree<i64>>,
    /// Currently OPEN atomic invariants (mask discipline: cannot re-open any name in this set!).
    pub open_invariants: BTreeSet<String>,
    /// Linear prophecy variables `name -> ProphecyState` (must be resolved exactly once!).
    pub prophecies: BTreeMap<String, (ProphecyState, Span)>,
    /// Count of verified separation-logic steps in the current function.
    pub verified_steps: usize,
}

impl SepLogicState {
    pub fn alloc_cell(&mut self, name: String, init: Option<i64>) -> Result<(), String> {
        self.next_alloc_id = self.next_alloc_id.saturating_add(1);
        let alloc_id = self.next_alloc_id;
        self.alloc_cell_with_id(name, init, alloc_id)
    }

    pub fn alloc_cell_with_id(
        &mut self,
        name: String,
        init: Option<i64>,
        alloc_id: u64,
    ) -> Result<(), String> {
        if self.cells.contains_key(&name) {
            return Err(format!("ghost cell `{}` already owned in current linear frame", name));
        }
        self.next_alloc_id = self.next_alloc_id.max(alloc_id);
        self.cells.insert(
            name,
            GhostCellRes {
                alloc_id,
                frac: Frac::full(),
                value: init,
            },
        );
        self.verified_steps += 1;
        Ok(())
    }

    pub fn split_cell(&mut self, name: &str, half_a: String, half_b: String) -> Result<(), String> {
        let cell = self
            .cells
            .remove(name)
            .ok_or_else(|| format!("cannot split unknown/unowned ghost cell `{}`", name))?;
        let Some((fa, fb)) = cell.frac.split_half() else {
            return Err(format!("ghost cell `{}` has non-positive fraction", name));
        };
        self.cells.insert(
            half_a,
            GhostCellRes {
                alloc_id: cell.alloc_id,
                frac: fa,
                value: cell.value,
            },
        );
        self.cells.insert(
            half_b,
            GhostCellRes {
                alloc_id: cell.alloc_id,
                frac: fb,
                value: cell.value,
            },
        );
        self.verified_steps += 1;
        Ok(())
    }

    pub fn join_cells(&mut self, a: &str, b: &str, merged: String) -> Result<(), String> {
        let ca = self
            .cells
            .remove(a)
            .ok_or_else(|| format!("cannot join unknown ghost cell `{}`", a))?;
        let cb = self
            .cells
            .remove(b)
            .ok_or_else(|| format!("cannot join unknown ghost cell `{}`", b))?;
        if ca.alloc_id != cb.alloc_id {
            return Err(format!(
                "ghost cell identity mismatch joining `{}` (alloc #{}) and `{}` (alloc #{}): cannot combine fractions from independent allocations",
                a, ca.alloc_id, b, cb.alloc_id
            ));
        }
        let comb = ca.frac.op(&cb.frac);
        if !comb.valid() {
            return Err(format!(
                "invalid fractional join `{}` ({}/{}) • `{}` ({}/{}) > 1",
                a, ca.frac.num, ca.frac.den, b, cb.frac.num, cb.frac.den
            ));
        }
        if ca.value.is_some() && cb.value.is_some() && ca.value != cb.value {
            return Err(format!(
                "ghost cell value disagreement joining `{}` ({:?}) and `{}` ({:?})",
                a, ca.value, b, cb.value
            ));
        }
        self.cells.insert(
            merged,
            GhostCellRes {
                alloc_id: ca.alloc_id,
                frac: comb,
                value: ca.value.or(cb.value),
            },
        );
        self.verified_steps += 1;
        Ok(())
    }

    pub fn read_cell(&mut self, name: &str) -> Result<Option<i64>, String> {
        let cell = self
            .cells
            .get(name)
            .ok_or_else(|| format!("ghost cell `{}` not owned in current frame", name))?;
        if !cell.frac.is_positive() {
            return Err(format!("ghost cell `{}` lacks positive read permission", name));
        }
        self.verified_steps += 1;
        Ok(cell.value)
    }

    pub fn write_cell(&mut self, name: &str, new_val: Option<i64>) -> Result<(), String> {
        let cell = self
            .cells
            .get_mut(name)
            .ok_or_else(|| format!("ghost cell `{}` not owned in current frame", name))?;
        if !cell.frac.is_full() {
            return Err(format!(
                "fractional permission violation: writing ghost cell `{}` requires full permission 1/1, held {}/{}",
                name, cell.frac.num, cell.frac.den
            ));
        }
        cell.value = new_val;
        self.verified_steps += 1;
        Ok(())
    }

    pub fn open_invariant(&mut self, inv_name: &str) -> Result<(), String> {
        if !self.open_invariants.insert(inv_name.to_string()) {
            return Err(format!(
                "re-entrant atomic invariant mask violation: invariant `{}` is already open in active mask",
                inv_name
            ));
        }
        self.verified_steps += 1;
        Ok(())
    }

    pub fn close_invariant(&mut self, inv_name: &str) -> Result<(), String> {
        if !self.open_invariants.remove(inv_name) {
            return Err(format!(
                "cannot close atomic invariant `{}`: invariant is not currently open",
                inv_name
            ));
        }
        self.verified_steps += 1;
        Ok(())
    }

    pub fn new_prophecy(&mut self, name: String, span: Span) -> Result<(), String> {
        if self.prophecies.contains_key(&name) {
            return Err(format!("prophecy variable `{}` already exists in scope", name));
        }
        self.prophecies
            .insert(name, (ProphecyState::Unresolved, span));
        self.verified_steps += 1;
        Ok(())
    }

    pub fn resolve_prophecy(&mut self, name: &str, val: Option<i64>) -> Result<(), String> {
        let entry = self
            .prophecies
            .get_mut(name)
            .ok_or_else(|| format!("unknown prophecy variable `{}`", name))?;
        if matches!(entry.0, ProphecyState::Resolved(_)) {
            return Err(format!(
                "linear prophecy violation: `{}` was already resolved once",
                name
            ));
        }
        entry.0 = ProphecyState::Resolved(val);
        self.verified_steps += 1;
        Ok(())
    }
}

// =================================================================================================
// 3. Static Program-Level Checker for Separation Logic / PCM / Invariants / Prophecies
// =================================================================================================

fn expr_str_arg(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Str(s) => Some(s.clone()),
        ExprKind::Ident(s) => Some(s.clone()),
        _ => None,
    }
}

fn expr_int_arg(e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::Int(k) => Some(*k),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => {
            if let ExprKind::Int(k) = expr.kind {
                Some(-k)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn check_sep_call(
    cname: &str,
    args: &[CallArg],
    let_binding: Option<&str>,
    span: Span,
    state: &mut SepLogicState,
    alloc_gen: &mut u64,
    diags: &mut Vec<Diagnostic>,
) {
    let short = cname.rsplit('.').next().unwrap_or(cname);
    let mut push_err = |code: &str, msg: String| {
        diags.push(Diagnostic {
            code: code.to_string(),
            message: msg,
            span,
            notes: vec![
                "Iris separation-logic PCM / invariant-mask / linear-prophecy discipline (std.proof.pcm)"
                    .into(),
            ],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    };

    match short {
        "ghost_cell_new" => {
            let name = let_binding
                .map(|s| s.to_string())
                .or_else(|| args.first().and_then(|a| expr_str_arg(&a.value)))
                .unwrap_or_else(|| format!("_cell_{}", span.start));
            let init = args.last().and_then(|a| expr_int_arg(&a.value));
            *alloc_gen = alloc_gen.saturating_add(1);
            if let Err(e) = state.alloc_cell_with_id(name, init, *alloc_gen) {
                push_err("E0754", e);
            }
        }
        "ghost_cell_split" => {
            if args.len() >= 3 {
                if let (Some(src), Some(a), Some(b)) = (
                    expr_str_arg(&args[0].value),
                    expr_str_arg(&args[1].value),
                    expr_str_arg(&args[2].value),
                ) {
                    if let Err(e) = state.split_cell(&src, a, b) {
                        push_err("E0754", e);
                    }
                }
            }
        }
        "ghost_cell_join" => {
            if args.len() >= 3 {
                if let (Some(a), Some(b), Some(m)) = (
                    expr_str_arg(&args[0].value),
                    expr_str_arg(&args[1].value),
                    expr_str_arg(&args[2].value),
                ) {
                    if let Err(e) = state.join_cells(&a, &b, m) {
                        push_err("E0754", e);
                    }
                }
            }
        }
        "ghost_cell_read" => {
            if let Some(c) = args.first().and_then(|a| expr_str_arg(&a.value)) {
                if let Err(e) = state.read_cell(&c) {
                    push_err("E0754", e);
                }
            }
        }
        "ghost_cell_write" => {
            if let Some(c) = args.first().and_then(|a| expr_str_arg(&a.value)) {
                let val = args.get(1).and_then(|a| expr_int_arg(&a.value));
                if let Err(e) = state.write_cell(&c, val) {
                    push_err("E0754", e);
                }
            }
        }
        "pcm_auth_new" => {
            if let (Some(nm), Some(n)) = (
                args.first().and_then(|a| expr_str_arg(&a.value)),
                args.get(1).and_then(|a| expr_int_arg(&a.value)),
            ) {
                if n < 0 {
                    push_err("E0754", format!("AuthNat `{}` requires non-negative initial value", nm));
                } else {
                    state.auth_res.insert(nm, AuthNat::both(n as u64, n as u64));
                    state.verified_steps += 1;
                }
            }
        }
        "pcm_auth_compose" => {
            if let (Some(nm), Some(a_val), Some(f_val)) = (
                args.first().and_then(|a| expr_str_arg(&a.value)),
                args.get(1).and_then(|a| expr_int_arg(&a.value)),
                args.get(2).and_then(|a| expr_int_arg(&a.value)),
            ) {
                if a_val < 0 || f_val < 0 {
                    push_err("E0754", "AuthNat values must be non-negative".into());
                } else {
                    let comb = AuthNat::auth(a_val as u64).op(&AuthNat::frag(f_val as u64));
                    if !comb.valid() {
                        push_err(
                            "E0754",
                            format!(
                                "invalid Auth/Frag PCM composition on `{}`: Frag({}) > Auth({})",
                                nm, f_val, a_val
                            ),
                        );
                    } else {
                        state.auth_res.insert(nm, comb);
                        state.verified_steps += 1;
                    }
                }
            }
        }
        "pcm_auth_fpu_add" => {
            if let (Some(nm), Some(delta)) = (
                args.first().and_then(|a| expr_str_arg(&a.value)),
                args.get(1).and_then(|a| expr_int_arg(&a.value)),
            ) {
                if delta < 0 {
                    push_err("E0754", "pcm_auth_fpu_add delta must be non-negative".into());
                } else if let Some(cur) = state.auth_res.get(&nm).copied() {
                    if let Some(next) = cur.fpu_add(delta as u64) {
                        state.auth_res.insert(nm, next);
                        state.verified_steps += 1;
                    } else {
                        push_err(
                            "E0754",
                            format!("frame-preserving update failed on AuthNat `{}`", nm),
                        );
                    }
                } else {
                    push_err("E0754", format!("unknown AuthNat resource `{}`", nm));
                }
            }
        }
        "pcm_agree_check" => {
            if let (Some(nm), Some(v)) = (
                args.first().and_then(|a| expr_str_arg(&a.value)),
                args.get(1).and_then(|a| expr_int_arg(&a.value)),
            ) {
                let next = match state.agree_res.get(&nm) {
                    Some(prev) => prev.op(&Agree::Val(v)),
                    None => Agree::Val(v),
                };
                if !next.valid() {
                    push_err(
                        "E0754",
                        format!(
                            "Agree PCM conflict on `{}`: conflicting immutable values (got {})",
                            nm, v
                        ),
                    );
                } else {
                    state.agree_res.insert(nm, next);
                    state.verified_steps += 1;
                }
            }
        }
        "open_inv" => {
            if let Some(inv_name) = args.first().and_then(|a| expr_str_arg(&a.value)) {
                if let Err(e) = state.open_invariant(&inv_name) {
                    push_err("E0755", e);
                }
            }
        }
        "close_inv" => {
            if let Some(inv_name) = args.first().and_then(|a| expr_str_arg(&a.value)) {
                if let Err(e) = state.close_invariant(&inv_name) {
                    push_err("E0756", e);
                }
            }
        }
        "new_prophecy" => {
            let name = let_binding
                .map(|s| s.to_string())
                .or_else(|| args.first().and_then(|a| expr_str_arg(&a.value)))
                .unwrap_or_else(|| format!("_proph_{}", span.start));
            if let Err(e) = state.new_prophecy(name, span) {
                push_err("E0757", e);
            }
        }
        "resolve_prophecy" => {
            if let Some(pname) = args.first().and_then(|a| expr_str_arg(&a.value)) {
                let val = args.get(1).and_then(|a| expr_int_arg(&a.value));
                if let Err(e) = state.resolve_prophecy(&pname, val) {
                    push_err("E0757", e);
                }
            }
        }
        _ => {}
    }
}

fn check_sep_fn_exit_obligations(
    fn_name: &str,
    exit_span: Span,
    state: &SepLogicState,
    diags: &mut Vec<Diagnostic>,
) {
    // Fail closed on any unclosed atomic invariant at function exit (`E0756`)!
    for inv in &state.open_invariants {
        diags.push(Diagnostic {
            code: "E0756".into(),
            message: format!(
                "atomic invariant `{}` opened in `{}` was never closed before exit",
                inv, fn_name
            ),
            span: exit_span,
            notes: vec!["call `close_inv(...)` to restore the invariant mask".into()],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    // Fail closed on any unresolved linear prophecy variable at function exit (`E0758`)!
    for (pname, (pst, pspan)) in &state.prophecies {
        if matches!(pst, ProphecyState::Unresolved) {
            diags.push(Diagnostic {
                code: "E0758".into(),
                message: format!(
                    "linear prophecy variable `{}` in `{}` was never resolved",
                    pname, fn_name
                ),
                span: *pspan,
                notes: vec![
                    "linear prophecies must be resolved exactly once via `resolve_prophecy(...)`"
                        .into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }
}

/// Joins separation-logic resource states across `branches` (reachable exits of `if`/`else` or
/// `match`), enforcing compatible atomic invariant masks, linear prophecy resolution, and
/// fractional `GhostCell` ownership across all reachable paths.
fn join_sep_branch_states(
    base_steps: usize,
    branches: &[SepLogicState],
    span: Span,
    diags: &mut Vec<Diagnostic>,
) -> SepLogicState {
    debug_assert!(!branches.is_empty());
    if branches.len() == 1 {
        return branches[0].clone();
    }
    let first = &branches[0];
    let mut joined = SepLogicState {
        next_alloc_id: branches.iter().map(|b| b.next_alloc_id).max().unwrap_or(0),
        verified_steps: base_steps
            + branches
                .iter()
                .map(|b| b.verified_steps.saturating_sub(base_steps))
                .sum::<usize>(),
        ..Default::default()
    };

    // 1. Atomic invariant masks MUST match across all reachable exits (`E0756`).
    let mut all_invs: BTreeSet<String> = BTreeSet::new();
    for b in branches {
        all_invs.extend(b.open_invariants.iter().cloned());
    }
    for inv in &all_invs {
        let open_in_all = branches.iter().all(|b| b.open_invariants.contains(inv));
        if !open_in_all {
            diags.push(Diagnostic {
                code: "E0756".into(),
                message: format!(
                    "atomic invariant mask mismatch across branches: `{}` is open on only some paths",
                    inv
                ),
                span,
                notes: vec![
                    "every branch must exit with the same set of open atomic invariants".into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        // Conservatively retain any open invariant so downstream checks and exit audit stay fail-closed.
        joined.open_invariants.insert(inv.clone());
    }

    // 2. Linear prophecies MUST have consistent resolution state across all reachable exits (`E0758`).
    let mut all_prophecies: BTreeSet<String> = BTreeSet::new();
    for b in branches {
        all_prophecies.extend(b.prophecies.keys().cloned());
    }
    for pname in all_prophecies {
        let present_in_all = branches.iter().all(|b| b.prophecies.contains_key(&pname));
        if present_in_all {
            let pspan = first.prophecies[&pname].1;
            let all_resolved = branches
                .iter()
                .all(|b| matches!(b.prophecies[&pname].0, ProphecyState::Resolved(_)));
            let all_unresolved = branches
                .iter()
                .all(|b| matches!(b.prophecies[&pname].0, ProphecyState::Unresolved));
            if all_resolved {
                let first_val = match first.prophecies[&pname].0 {
                    ProphecyState::Resolved(v) => v,
                    ProphecyState::Unresolved => None,
                };
                let same_val = branches.iter().all(|b| {
                    matches!(b.prophecies[&pname].0, ProphecyState::Resolved(v) if v == first_val)
                });
                joined.prophecies.insert(
                    pname,
                    (
                        ProphecyState::Resolved(if same_val { first_val } else { None }),
                        pspan,
                    ),
                );
            } else if all_unresolved {
                joined
                    .prophecies
                    .insert(pname, (ProphecyState::Unresolved, pspan));
            } else {
                diags.push(Diagnostic {
                    code: "E0758".into(),
                    message: format!(
                        "linear prophecy `{}` is resolved on only some branches",
                        pname
                    ),
                    span,
                    notes: vec![
                        "linear prophecies must be resolved consistently across all reachable paths"
                            .into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                joined
                    .prophecies
                    .insert(pname, (ProphecyState::Unresolved, pspan));
            }
        } else {
            // Prophecy allocated inside only a subset of branches: fail closed if left unresolved.
            for b in branches {
                if let Some((ProphecyState::Unresolved, pspan)) = b.prophecies.get(&pname) {
                    diags.push(Diagnostic {
                        code: "E0758".into(),
                        message: format!(
                            "linear prophecy `{}` allocated inside a branch was never resolved",
                            pname
                        ),
                        span: *pspan,
                        notes: vec![
                            "resolve branch-local prophecies before exiting the branch".into(),
                        ],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    break;
                }
            }
        }
    }

    // 3. `GhostCell` ownership: keep only cells present in ALL reachable branches with matching
    //    `alloc_id` and compatible fractional permission.
    for (cname, c0) in &first.cells {
        if !branches.iter().all(|b| b.cells.contains_key(cname)) {
            continue;
        }
        let same_alloc = branches
            .iter()
            .all(|b| b.cells[cname].alloc_id == c0.alloc_id);
        let same_frac = branches.iter().all(|b| b.cells[cname].frac == c0.frac);
        if !same_alloc || !same_frac {
            diags.push(Diagnostic {
                code: "E0754".into(),
                message: format!(
                    "incompatible `GhostCell` ownership for `{}` across branches",
                    cname
                ),
                span,
                notes: vec![
                    "all reachable branches must exit with identical cell identity and fractional permission"
                        .into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            continue;
        }
        let same_val = branches.iter().all(|b| b.cells[cname].value == c0.value);
        joined.cells.insert(
            cname.clone(),
            GhostCellRes {
                alloc_id: c0.alloc_id,
                frac: c0.frac,
                value: if same_val { c0.value } else { None },
            },
        );
    }

    // 4. `AuthNat` resources present across all branches.
    for (aname, a0) in &first.auth_res {
        if branches.iter().all(|b| b.auth_res.get(aname) == Some(a0)) {
            joined.auth_res.insert(aname.clone(), *a0);
        }
    }
    // 4b. `Agree` PCM resources: retain conditional agreement constraints across the union
    //     of all reachable branches so a later unconditional conflicting `pcm_agree_check`
    //     cannot escape detection (`E0754`).
    let mut all_agrees: BTreeSet<String> = BTreeSet::new();
    for b in branches {
        all_agrees.extend(b.agree_res.keys().cloned());
    }
    for gname in all_agrees {
        let mut combined: Option<Agree<i64>> = None;
        let mut conflict = false;
        for b in branches {
            if let Some(g) = b.agree_res.get(&gname) {
                let next = match &combined {
                    Some(prev) => prev.op(g),
                    None => g.clone(),
                };
                if !next.valid() {
                    conflict = true;
                    combined = Some(Agree::Invalid);
                    break;
                }
                combined = Some(next);
            }
        }
        if conflict {
            diags.push(Diagnostic {
                code: "E0754".into(),
                message: format!("Agree PCM conflict on `{}` across branches", gname),
                span,
                notes: vec!["Agree resources must hold identical immutable values".into()],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            joined.agree_res.insert(gname, Agree::Invalid);
        } else if let Some(val) = combined {
            joined.agree_res.insert(gname, val);
        }
    }

    joined
}

#[derive(Default)]
struct LoopExitStates {
    breaks: Vec<SepLogicState>,
    continues: Vec<SepLogicState>,
}

fn walk_sep_block(
    blk: &Block,
    fn_name: &str,
    state: &mut SepLogicState,
    alloc_gen: &mut u64,
    mut loop_exits: Option<&mut LoopExitStates>,
    diags: &mut Vec<Diagnostic>,
) -> bool {
    for st in &blk.stmts {
        match st {
            Stmt::Ghost {
                body,
                proof_steps: None,
                ..
            } => {
                if !walk_sep_block(body, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
            Stmt::Ghost {
                proof_steps: Some(_),
                ..
            } => {}
            Stmt::Let { name, value, span, .. } => {
                if let ExprKind::Call { callee, args } = &value.kind {
                    // Traverse the full callee expression (including `ExprKind::Field` method
                    // receivers like `({ open_inv("k"); xs }).len()`!).
                    if !walk_sep_expr(
                        callee,
                        callee.span,
                        fn_name,
                        state,
                        alloc_gen,
                        loop_exits.as_deref_mut(),
                        diags,
                    ) {
                        return false;
                    }
                    for a in args {
                        if !walk_sep_expr(&a.value, a.value.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                            return false;
                        }
                    }
                    if let Some(cn) = extract_callee_name(callee) {
                        check_sep_call(&cn, args, Some(name), *span, state, alloc_gen, diags);
                    }
                } else if !walk_sep_expr(value, *span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
            Stmt::LetTuple { value, span, .. } | Stmt::LetRecord { value, span, .. } => {
                if !walk_sep_expr(value, *span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
            Stmt::Assign { target, value, .. } => {
                if !walk_sep_expr(target, target.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
                if !walk_sep_expr(value, value.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
            Stmt::Expr { expr, span, .. } => {
                if !walk_sep_expr(expr, *span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
            Stmt::Assert { cond, proof, .. } => {
                if !walk_sep_expr(cond, cond.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
                if let Some(p) = proof
                    && !walk_sep_block(p, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags)
                {
                    return false;
                }
            }
            Stmt::Return { value, span } => {
                if let Some(e) = value {
                    let _ = walk_sep_expr(e, *span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags);
                }
                check_sep_fn_exit_obligations(fn_name, *span, state, diags);
                return false;
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value
                    && !walk_sep_expr(v, v.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags)
                {
                    return false;
                }
                if let Some(exits) = loop_exits.as_deref_mut() {
                    exits.breaks.push(state.clone());
                }
                return false;
            }
            Stmt::Continue { .. } => {
                if let Some(exits) = loop_exits.as_deref_mut() {
                    exits.continues.push(state.clone());
                }
                return false;
            }
            Stmt::While { cond, body, span, .. } => {
                if !walk_sep_expr(cond, cond.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
                let base_steps = state.verified_steps;
                let entry_st = state.clone();
                let mut body_st = state.clone();
                let mut inner_exits = LoopExitStates::default();
                let body_reaches = walk_sep_block(
                    body,
                    fn_name,
                    &mut body_st,
                    alloc_gen,
                    Some(&mut inner_exits),
                    diags,
                );
                let mut back_edges = inner_exits.continues;
                if body_reaches {
                    back_edges.push(body_st.clone());
                }
                let loop_inv_state = if !back_edges.is_empty() {
                    let mut to_join = Vec::with_capacity(1 + back_edges.len());
                    to_join.push(entry_st.clone());
                    to_join.extend(back_edges);
                    join_sep_branch_states(base_steps, &to_join, *span, diags)
                } else {
                    let mut s = entry_st.clone();
                    s.verified_steps = s.verified_steps.max(body_st.verified_steps);
                    s.next_alloc_id = s.next_alloc_id.max(*alloc_gen);
                    s
                };
                if inner_exits.breaks.is_empty() {
                    *state = loop_inv_state;
                } else {
                    let mut exit_states = Vec::with_capacity(1 + inner_exits.breaks.len());
                    exit_states.push(loop_inv_state);
                    exit_states.extend(inner_exits.breaks);
                    *state = join_sep_branch_states(base_steps, &exit_states, *span, diags);
                }
            }
            Stmt::For { iter, step, body, span, .. } => {
                if !walk_sep_expr(iter, iter.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
                if let Some(s) = step
                    && !walk_sep_expr(s, s.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags)
                {
                    return false;
                }
                let base_steps = state.verified_steps;
                let entry_st = state.clone();
                let mut body_st = state.clone();
                let mut inner_exits = LoopExitStates::default();
                let body_reaches = walk_sep_block(
                    body,
                    fn_name,
                    &mut body_st,
                    alloc_gen,
                    Some(&mut inner_exits),
                    diags,
                );
                let mut back_edges = inner_exits.continues;
                if body_reaches {
                    back_edges.push(body_st.clone());
                }
                let loop_inv_state = if !back_edges.is_empty() {
                    let mut to_join = Vec::with_capacity(1 + back_edges.len());
                    to_join.push(entry_st.clone());
                    to_join.extend(back_edges);
                    join_sep_branch_states(base_steps, &to_join, *span, diags)
                } else {
                    let mut s = entry_st.clone();
                    s.verified_steps = s.verified_steps.max(body_st.verified_steps);
                    s.next_alloc_id = s.next_alloc_id.max(*alloc_gen);
                    s
                };
                if inner_exits.breaks.is_empty() {
                    *state = loop_inv_state;
                } else {
                    let mut exit_states = Vec::with_capacity(1 + inner_exits.breaks.len());
                    exit_states.push(loop_inv_state);
                    exit_states.extend(inner_exits.breaks);
                    *state = join_sep_branch_states(base_steps, &exit_states, *span, diags);
                }
            }
            Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                if !walk_sep_block(body, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
        }
    }
    if let Some(t) = &blk.tail {
        walk_sep_expr(t, t.span, fn_name, state, alloc_gen, loop_exits, diags)
    } else {
        true
    }
}

fn walk_sep_expr(
    expr: &Expr,
    span: Span,
    fn_name: &str,
    state: &mut SepLogicState,
    alloc_gen: &mut u64,
    mut loop_exits: Option<&mut LoopExitStates>,
    diags: &mut Vec<Diagnostic>,
) -> bool {
    // EXHAUSTIVE over every `ExprKind` variant (zero wildcards!) so nested separation-logic
    // obligations (`open_inv`, `prophecy_new`, `ghost_cell_new`, `break`, `return`) inside
    // compound expressions like `{ open_inv("k"); 0 } + 1` can NEVER be silently dropped!
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::Lambda { .. }
        | ExprKind::QuoteExpr(_)
        | ExprKind::QuoteMatchArms(_)
        | ExprKind::QuoteItems(_)
        | ExprKind::Quantifier { .. } => true,
        ExprKind::Binary { op, left, right }
            if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) =>
        {
            // Short-circuit boolean operators evaluate `left`, then either short-circuit
            // without running `right` or evaluate `right`: fork and join both paths!
            if !walk_sep_expr(
                left,
                left.span,
                fn_name,
                state,
                alloc_gen,
                loop_exits.as_deref_mut(),
                diags,
            ) {
                return false;
            }
            let base_steps = state.verified_steps;
            let short_st = state.clone();
            let mut rhs_st = state.clone();
            let rhs_reaches = walk_sep_expr(
                right,
                right.span,
                fn_name,
                &mut rhs_st,
                alloc_gen,
                loop_exits,
                diags,
            );
            let mut reachable = vec![short_st];
            if rhs_reaches {
                reachable.push(rhs_st);
            }
            *state = join_sep_branch_states(base_steps, &reachable, span, diags);
            true
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            walk_sep_expr(left, left.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags)
                && walk_sep_expr(right, right.span, fn_name, state, alloc_gen, loop_exits, diags)
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::MatchPred { scrutinee: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::GenericInst { expr: inner, .. } => {
            walk_sep_expr(inner, inner.span, fn_name, state, alloc_gen, loop_exits, diags)
        }
        ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                if !walk_sep_expr(e, e.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
            true
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, e) in fields {
                if !walk_sep_expr(e, e.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
            true
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            if !walk_sep_expr(base, base.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                return false;
            }
            for (_, e) in fields {
                if !walk_sep_expr(e, e.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
            true
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            walk_sep_expr(iter, iter.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags)
                && walk_sep_block(body, fn_name, state, alloc_gen, loop_exits, diags)
        }
        ExprKind::Call { callee, args } => {
            // Traverse the full callee expression (including `ExprKind::Field` method receivers!).
            if !walk_sep_expr(
                callee,
                callee.span,
                fn_name,
                state,
                alloc_gen,
                loop_exits.as_deref_mut(),
                diags,
            ) {
                return false;
            }
            for a in args {
                if !walk_sep_expr(&a.value, a.value.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                    return false;
                }
            }
            if let Some(cn) = extract_callee_name(callee) {
                if cn == "panic" || cn == "unreachable" {
                    return false;
                }
                check_sep_call(&cn, args, None, span, state, alloc_gen, diags);
            }
            true
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        }
        | ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => {
            if !walk_sep_expr(cond, cond.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                return false;
            }
            let base_steps = state.verified_steps;
            let mut then_st = state.clone();
            let then_reaches = walk_sep_block(
                then_block,
                fn_name,
                &mut then_st,
                alloc_gen,
                loop_exits.as_deref_mut(),
                diags,
            );
            let mut else_st = state.clone();
            let else_reaches = if let Some(eb) = else_branch {
                walk_sep_expr(eb, eb.span, fn_name, &mut else_st, alloc_gen, loop_exits, diags)
            } else {
                true
            };
            let mut reachable = Vec::new();
            if then_reaches {
                reachable.push(then_st);
            }
            if else_reaches {
                reachable.push(else_st);
            }
            if reachable.is_empty() {
                false
            } else {
                *state = join_sep_branch_states(base_steps, &reachable, span, diags);
                true
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            if !walk_sep_expr(scrutinee, scrutinee.span, fn_name, state, alloc_gen, loop_exits.as_deref_mut(), diags) {
                return false;
            }
            if arms.is_empty() {
                return true;
            }
            let base_steps = state.verified_steps;
            let mut reachable = Vec::new();
            for arm in arms {
                let mut arm_st = state.clone();
                if let Some(g) = &arm.guard
                    && !walk_sep_expr(g, g.span, fn_name, &mut arm_st, alloc_gen, loop_exits.as_deref_mut(), diags)
                {
                    continue;
                }
                if walk_sep_expr(
                    &arm.body,
                    arm.body.span,
                    fn_name,
                    &mut arm_st,
                    alloc_gen,
                    loop_exits.as_deref_mut(),
                    diags,
                ) {
                    reachable.push(arm_st);
                }
            }
            if reachable.is_empty() {
                false
            } else {
                *state = join_sep_branch_states(base_steps, &reachable, span, diags);
                true
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            walk_sep_block(b, fn_name, state, alloc_gen, loop_exits, diags)
        }
    }
}

fn extract_callee_name(callee: &Expr) -> Option<String> {
    match &callee.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let prefix = extract_callee_name(target)?;
            Some(format!("{}.{}", prefix, field))
        }
        _ => None,
    }
}

/// Checks every function in `program` for Iris separation-logic PCM / atomic-invariant-mask /
/// linear-prophecy soundness (only active on `ghost { ... }` operations; zero impact on Layer 0–1!).
pub fn check_program_sep_logic(program: &Program) -> (Vec<Diagnostic>, Vec<ProofRecord>) {
    let mut diags = Vec::new();
    let mut proofs = Vec::new();
    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        let diag_before = diags.len();
        let mut state = SepLogicState::default();
        let mut alloc_gen = 0u64;
        let reaches_end = walk_sep_block(&f.body, &f.name, &mut state, &mut alloc_gen, None, &mut diags);
        if reaches_end {
            check_sep_fn_exit_obligations(&f.name, f.span, &state, &mut diags);
        }

        if state.verified_steps > 0 && diags.len() == diag_before {
            proofs.push(ProofRecord::new(
                format!(
                    "Iris separation-logic PCM/invariant/prophecy verified ({} step(s)) in `{}`",
                    state.verified_steps, f.name
                ),
                ProofTier::L0Fast,
                f.span,
                ObligationKind::StateTransition,
                ObligationCategory::StateTransition,
                f.name.clone(),
                0,
            ));
        }
    }
    (diags, proofs)
}

// =================================================================================================
// 4. Positive & Adversarial Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pcm_laws_verified_for_frac_excl_agree_and_auth_nat() {
        // 1. Frac laws
        let fracs = vec![
            Frac::unit(),
            Frac::new(1, 4),
            Frac::half(),
            Frac::new(3, 4),
            Frac::full(),
            Frac::new(2, 1), // invalid
        ];
        verify_pcm_laws(&fracs).expect("Frac PCM laws");
        assert!(Frac::half().op(&Frac::half()).is_full());
        assert!(!Frac::new(3, 4).op(&Frac::half()).valid());

        // 2. Excl laws
        let excls = vec![Excl::Unit, Excl::Own(1i64), Excl::Own(2), Excl::Invalid];
        verify_pcm_laws(&excls).expect("Excl PCM laws");
        assert!(!Excl::Own(1).op(&Excl::Own(1)).valid());

        // 3. Agree laws
        let agrees = vec![Agree::Unit, Agree::Val(7i64), Agree::Val(9), Agree::Invalid];
        verify_pcm_laws(&agrees).expect("Agree PCM laws");
        assert_eq!(Agree::Val(7).op(&Agree::Val(7)), Agree::Val(7));
        assert!(!Agree::Val(7).op(&Agree::Val(9)).valid());

        // 4. AuthNat laws + Frame-Preserving Update (FPU)
        let auths = vec![
            AuthNat::unit(),
            AuthNat::frag(1),
            AuthNat::frag(2),
            AuthNat::auth(2),
            AuthNat::both(2, 1),
            AuthNat::Invalid,
        ];
        verify_pcm_laws(&auths).expect("AuthNat PCM laws");
        assert!(!AuthNat::auth(2).op(&AuthNat::auth(2)).valid());
        assert!(!AuthNat::auth(2).op(&AuthNat::frag(3)).valid());
        let before = AuthNat::both(5, 2);
        let after = before.fpu_add(3).expect("fpu_add");
        assert!(before.is_frame_preserving_update(&after, &auths));
    }

    #[test]
    fn sep_logic_lockfree_cas_with_auth_invariant_prophecy_and_adversarial_rejections() {
        // Positive: lock-free CAS protocol using GhostCell split/join, AuthNat FPU,
        // non-reentrant atomic invariant open/close, and linear one-shot Prophecy!
        let ok_src = r#"
pub fn lockfree_cas_step(x Int) Int {
    ghost {
        let p = new_prophecy()
        let c = ghost_cell_new(0)
        ghost_cell_split(c, c1, c2)
        ghost_cell_read(c1)
        ghost_cell_read(c2)
        ghost_cell_join(c1, c2, c_full)
        ghost_cell_write(c_full, 1)
        pcm_auth_new("counter", 10)
        open_inv("counter_inv")
        pcm_auth_fpu_add("counter", 1)
        resolve_prophecy(p, 1)
        close_inv("counter_inv")
    }
    x + 1
}
"#;
        let prog_ok = taut_syntax::parse(ok_src).expect("parse");
        let (diags, proofs) = check_program_sep_logic(&prog_ok);
        assert!(diags.is_empty(), "valid sep-logic proof failed: {:?}", diags);
        assert_eq!(proofs.len(), 1);

        // Negative 1: Fractional write with q = 1/2 < 1 MUST fail with E0754!
        let bad_frac = r#"
pub fn bad_half_write() Int {
    ghost {
        let c = ghost_cell_new(0)
        ghost_cell_split(c, c1, c2)
        ghost_cell_write(c1, 42)
    }
    0
}
"#;
        let (d1, _) = check_program_sep_logic(&taut_syntax::parse(bad_frac).unwrap());
        assert!(d1.iter().any(|d| d.code == "E0754"), "half-write must fail E0754: {:?}", d1);

        // Negative 2: Re-entrant double-open of same atomic invariant MUST fail with E0755!
        let bad_reent = r#"
pub fn bad_double_open() Int {
    ghost {
        open_inv("shared")
        open_inv("shared")
        close_inv("shared")
    }
    0
}
"#;
        let (d2, _) = check_program_sep_logic(&taut_syntax::parse(bad_reent).unwrap());
        assert!(d2.iter().any(|d| d.code == "E0755"), "double-open must fail E0755: {:?}", d2);

        // Negative 3: Unclosed invariant (`E0756`) + unresolved linear prophecy (`E0758`)!
        let bad_leak = r#"
pub fn bad_leaks() Int {
    ghost {
        let p = new_prophecy()
        open_inv("unclosed")
    }
    0
}
"#;
        let (d3, _) = check_program_sep_logic(&taut_syntax::parse(bad_leak).unwrap());
        assert!(d3.iter().any(|d| d.code == "E0756"), "unclosed inv must fail E0756: {:?}", d3);
        assert!(d3.iter().any(|d| d.code == "E0758"), "leaked prophecy must fail E0758: {:?}", d3);

        // Negative 4: Double resolve of prophecy (`E0757`) + invalid Auth/Frag composition (`E0754`)!
        let bad_proph = r#"
pub fn bad_double_resolve() Int {
    ghost {
        let p = new_prophecy()
        resolve_prophecy(p, 1)
        resolve_prophecy(p, 2)
        pcm_auth_compose("bank", 5, 10)
    }
    0
}
"#;
        let (d4, _) = check_program_sep_logic(&taut_syntax::parse(bad_proph).unwrap());
        assert!(d4.iter().any(|d| d.code == "E0757"), "double resolve must fail E0757: {:?}", d4);
        assert!(d4.iter().any(|d| d.code == "E0754"), "Frag > Auth must fail E0754: {:?}", d4);
    }

    #[test]
    fn sep_logic_p1_03_branch_resource_join_and_p1_04_cell_alloc_identity() {
        // P1-03 Negative 1: Opening an atomic invariant in only one branch without closing MUST fail E0756!
        let bad_branch_inv = r#"
pub fn bad_branch_open_inv(flag Bool) Int {
    ghost {
        if flag {
            open_inv("shared_inv")
        } else {
            let dummy = 0
            discard dummy
        }
    }
    0
}
"#;
        let (diags_inv, _) = check_program_sep_logic(&taut_syntax::parse(bad_branch_inv).unwrap());
        assert!(
            diags_inv.iter().any(|d| d.code == "E0756"),
            "P1-03: opening invariant in one branch without closing MUST fail E0756: {:?}",
            diags_inv
        );

        // P1-03 Positive: Resolving a prophecy in BOTH branches succeeds cleanly!
        let ok_branch_proph = r#"
pub fn ok_both_branches_resolve(flag Bool) Int {
    ghost {
        let p = new_prophecy()
        if flag {
            resolve_prophecy(p, 1)
        } else {
            resolve_prophecy(p, 2)
        }
    }
    0
}
"#;
        let (diags_ok, _) = check_program_sep_logic(&taut_syntax::parse(ok_branch_proph).unwrap());
        assert!(
            diags_ok.is_empty(),
            "P1-03: resolving prophecy in both branches MUST succeed: {:?}",
            diags_ok
        );

        // P1-03 Negative 2: Resolving a prophecy in both branches AND resolving again after `if` MUST fail E0757!
        let bad_double_after_if = r#"
pub fn bad_double_after_branch(flag Bool) Int {
    ghost {
        let p = new_prophecy()
        if flag {
            resolve_prophecy(p, 1)
        } else {
            resolve_prophecy(p, 2)
        }
        resolve_prophecy(p, 3)
    }
    0
}
"#;
        let (diags_dbl, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_double_after_if).unwrap());
        assert!(
            diags_dbl.iter().any(|d| d.code == "E0757"),
            "P1-03: resolving prophecy again after both branches resolved MUST fail E0757: {:?}",
            diags_dbl
        );

        // P1-03 Negative 3: Resolving a prophecy in ONLY ONE branch MUST fail E0758!
        let bad_one_branch_proph = r#"
pub fn bad_one_branch_resolve(flag Bool) Int {
    ghost {
        let p = new_prophecy()
        if flag {
            resolve_prophecy(p, 1)
        }
    }
    0
}
"#;
        let (diags_one, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_one_branch_proph).unwrap());
        assert!(
            diags_one.iter().any(|d| d.code == "E0758"),
            "P1-03: resolving prophecy in only one branch MUST fail E0758: {:?}",
            diags_one
        );

        // P1-04 Negative: Splitting two independent cells initialized to 0 and joining one half
        // from each MUST fail with E0754 (distinct allocation identity `alloc_id`)!
        let bad_cross_join = r#"
pub fn bad_cross_cell_join() Int {
    ghost {
        let c1 = ghost_cell_new(0)
        let c2 = ghost_cell_new(0)
        ghost_cell_split(c1, a1, a2)
        ghost_cell_split(c2, b1, b2)
        ghost_cell_join(a1, b1, forged_full)
        ghost_cell_write(forged_full, 99)
    }
    0
}
"#;
        let (diags_cell, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_cross_join).unwrap());
        assert!(
            diags_cell.iter().any(|d| d.code == "E0754"),
            "P1-04: joining halves from two independent GhostCells MUST fail E0754: {:?}",
            diags_cell
        );

        // P1-03 Round-2 Negative A: opening an atomic invariant before `break` MUST NOT lose
        // the open invariant state (`E0756`)!
        let bad_break_inv = r#"
pub fn bad_loop_break_inv(cond Bool) Int {
    ghost {
        while cond {
            open_inv("k")
            break
        }
    }
    0
}
"#;
        let (diags_brk, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_break_inv).unwrap());
        assert!(
            diags_brk.iter().any(|d| d.code == "E0756"),
            "P1-03: opening invariant before `break` MUST fail E0756: {:?}",
            diags_brk
        );

        // P1-03 Round-2 Negative B: opening an atomic invariant before `continue` MUST fail E0756!
        let bad_cont_inv = r#"
pub fn bad_loop_continue_inv(cond Bool) Int {
    ghost {
        while cond {
            open_inv("k")
            continue
        }
    }
    0
}
"#;
        let (diags_cont, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_cont_inv).unwrap());
        assert!(
            diags_cont.iter().any(|d| d.code == "E0756"),
            "P1-03: opening invariant before `continue` MUST fail E0756: {:?}",
            diags_cont
        );

        // P1-03 Round-2 Negative C: conditional `pcm_agree_check("k", 1)` followed by an
        // unconditional conflicting `pcm_agree_check("k", 2)` MUST fail E0754!
        let bad_cond_agree = r#"
pub fn bad_conditional_agree(flag Bool) Int {
    ghost {
        if flag {
            pcm_agree_check("k", 1)
        }
        pcm_agree_check("k", 2)
    }
    0
}
"#;
        let (diags_agree, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_cond_agree).unwrap());
        assert!(
            diags_agree.iter().any(|d| d.code == "E0754"),
            "P1-03: conditional Agree check followed by conflicting unconditional check MUST fail E0754: {:?}",
            diags_agree
        );

        // P1-04 Round-2 Negative: independent branch-local `ghost_cell_new(0)` allocations in
        // sibling branches MUST receive globally distinct `alloc_id`s (never collide!) -> E0754!
        let bad_branch_alloc_collide = r#"
pub fn bad_sibling_branch_allocs(flag Bool) Int {
    ghost {
        if flag {
            let c = ghost_cell_new(0)
        } else {
            let c = ghost_cell_new(0)
        }
    }
    0
}
"#;
        let (diags_sib, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_branch_alloc_collide).unwrap());
        assert!(
            diags_sib.iter().any(|d| d.code == "E0754"),
            "P1-04: independent GhostCell allocations in sibling branches MUST have distinct alloc_ids and fail E0754 on join: {:?}",
            diags_sib
        );

        // P1-03 Round-3 Negative: nested obligation inside a compound binary expression before
        // `break` (`let x = { open_inv("k"); 0 } + 1; break`) MUST NOT disappear!
        let bad_nested_expr_break = r#"
pub fn bad_nested_inv_break(cond Bool) Int {
    ghost {
        while cond {
            let x = { open_inv("k"); 0 } + 1
            break
        }
    }
    0
}
"#;
        let (diags_nested, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_nested_expr_break).unwrap());
        assert!(
            diags_nested.iter().any(|d| d.code == "E0756"),
            "P1-03: open_inv nested inside compound binary expression before `break` MUST fail E0756: {:?}",
            diags_nested
        );

        // P1-03 Round-3 Negative: nested linear prophecy allocation inside compound expression
        // before `break` MUST fail E0758 (unresolved prophecy)!
        let bad_nested_proph_break = r#"
pub fn bad_nested_proph_break(cond Bool) Int {
    ghost {
        while cond {
            let x = ({ let p = new_prophecy(); 1 } + 2)
            break
        }
    }
    0
}
"#;
        let (diags_nested_p, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_nested_proph_break).unwrap());
        assert!(
            diags_nested_p.iter().any(|d| d.code == "E0758"),
            "P1-03: new_prophecy nested inside compound binary expression before `break` MUST fail E0758: {:?}",
            diags_nested_p
        );

        // P1-03 Round-4 Negative (a): open_inv inside a method-call receiver (`({ open_inv("k"); xs }).len()`)
        // MUST be traversed in both Stmt::Let and expression-statement positions!
        let bad_method_receiver = r#"
pub fn bad_method_receiver(xs List[Int]) Int {
    ghost {
        let z = ({ open_inv("k"); xs }).len()
    }
    0
}
"#;
        let (diags_recv, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_method_receiver).unwrap());
        assert!(
            diags_recv.iter().any(|d| d.code == "E0756"),
            "P1-03: open_inv inside method-call receiver MUST fail E0756: {:?}",
            diags_recv
        );

        // P1-03 Round-4 Negative (b): short-circuit `&&` / `||` MUST fork & join so `flag && { close_inv("k"); true }`
        // fails because the `flag == false` path leaves invariant `"k"` open!
        let bad_short_circuit = r#"
pub fn bad_short_circuit_close(flag Bool) Int {
    ghost {
        open_inv("k")
        let b = flag && { close_inv("k"); true }
    }
    0
}
"#;
        let (diags_sc, _) =
            check_program_sep_logic(&taut_syntax::parse(bad_short_circuit).unwrap());
        assert!(
            diags_sc.iter().any(|d| d.code == "E0756"),
            "P1-03: conditional close_inv on RHS of short-circuit `&&` MUST fail E0756: {:?}",
            diags_sc
        );
    }
}
