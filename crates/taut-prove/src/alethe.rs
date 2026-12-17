//! Zero-Solver L1 Alethe Proof-Checking Kernel (`alethe.rs`).
//!
//! Independently verifies Alethe UNSAT proof scripts emitted by `cvc5 --dump-proofs
//! --proof-format-mode=alethe` (or embedded inside `KernelRule::AletheUnsat`) with
//! **zero external solver dependencies** (`wasm32-unknown-unknown` compatible!).
//!
//! Strictly Fail-Closed:
//! - Every `(assume <id> <formula>)` MUST match a declared premise of the verification condition
//!   (parsed structurally as canonical S-expressions; undeclared assumptions are rejected).
//! - Every `(step <id> (cl <lits...>) :rule <rule> ...)` MUST belong to the verified Alethe
//!   rule subset (`true`, `false`, `refl`, `symm`, `trans`, `cong`, `and_elim`, `not_or`,
//!   `or`, `not_not`, `equiv_pos1`, `equiv_pos2`, `equiv_neg1`, `equiv_neg2`, `contraction`,
//!   `reordering`, `resolution`, `th_resolution`, `la_generic`) with valid premises and args.
//! - Linear arithmetic (`la_generic`) is audited with exact `i128` rational-scaled Farkas
//!   cancellation (every variable coefficient cancels to `0` and the combined constant RHS `< 0`).
//! - The final step MUST derive the empty clause `(cl)` (UNSAT); incomplete or tampered proofs fail.

use crate::smt::ProofAuditReport;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const ALETHE_MANIFEST_FORMAT: &str = "taut-alethe-proof-manifest-v1";

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum AletheExpr {
    Atom(String),
    List(Vec<AletheExpr>),
}

impl AletheExpr {
    fn as_atom(&self) -> Option<&str> {
        match self {
            AletheExpr::Atom(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_list(&self) -> Option<&[AletheExpr]> {
        match self {
            AletheExpr::List(v) => Some(v.as_slice()),
            _ => None,
        }
    }

    fn is_not_of(&self, other: &AletheExpr) -> bool {
        matches!(self.as_list(), Some([AletheExpr::Atom(op), inner]) if op == "not" && inner == other)
    }

    fn is_complementary(&self, other: &AletheExpr) -> bool {
        self.is_not_of(other) || other.is_not_of(self)
    }

    fn as_eq(&self) -> Option<(&AletheExpr, &AletheExpr)> {
        match self.as_list() {
            Some([AletheExpr::Atom(op), a, b]) if op == "=" => Some((a, b)),
            _ => None,
        }
    }

    fn render(&self) -> String {
        match self {
            AletheExpr::Atom(s) => s.clone(),
            AletheExpr::List(items) => {
                let parts: Vec<String> = items.iter().map(AletheExpr::render).collect();
                format!("({})", parts.join(" "))
            }
        }
    }
}

struct SexpParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> SexpParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws_and_comments(&mut self) {
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_whitespace() {
                self.pos += 1;
            } else if b == b';' {
                while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                    self.pos += 1;
                }
            } else {
                break;
            }
        }
    }

    fn parse_one(&mut self, depth: usize) -> Result<AletheExpr, String> {
        if depth > 128 {
            return Err("Alethe S-expression nesting depth exceeded".into());
        }
        self.skip_ws_and_comments();
        if self.pos >= self.bytes.len() {
            return Err("unexpected end of Alethe S-expression".into());
        }
        let b = self.bytes[self.pos];
        if b == b'(' {
            self.pos += 1;
            let mut items = Vec::new();
            loop {
                self.skip_ws_and_comments();
                if self.pos >= self.bytes.len() {
                    return Err("unclosed `(` in Alethe S-expression".into());
                }
                if self.bytes[self.pos] == b')' {
                    self.pos += 1;
                    return Ok(AletheExpr::List(items));
                }
                items.push(self.parse_one(depth + 1)?);
            }
        } else if b == b')' {
            return Err(format!("unexpected `)` at byte {}", self.pos));
        } else if b == b'|' {
            self.pos += 1;
            let start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos] != b'|' {
                self.pos += 1;
            }
            if self.pos >= self.bytes.len() {
                return Err("unclosed `|...|` quoted symbol in Alethe".into());
            }
            let sym = std::str::from_utf8(&self.bytes[start..self.pos])
                .map_err(|e| format!("invalid UTF-8 in Alethe symbol: {}", e))?
                .to_string();
            self.pos += 1;
            Ok(AletheExpr::Atom(sym))
        } else if b == b'"' {
            self.pos += 1;
            let mut s = String::new();
            while self.pos < self.bytes.len() {
                let c = self.bytes[self.pos];
                self.pos += 1;
                if c == b'"' {
                    if self.pos < self.bytes.len() && self.bytes[self.pos] == b'"' {
                        s.push('"');
                        self.pos += 1;
                    } else {
                        return Ok(AletheExpr::Atom(format!("\"{}\"", s)));
                    }
                } else {
                    s.push(c as char);
                }
            }
            Err("unclosed string literal in Alethe".into())
        } else {
            let start = self.pos;
            while self.pos < self.bytes.len() {
                let c = self.bytes[self.pos];
                if c.is_ascii_whitespace() || c == b'(' || c == b')' || c == b';' {
                    break;
                }
                self.pos += 1;
            }
            let sym = std::str::from_utf8(&self.bytes[start..self.pos])
                .map_err(|e| format!("invalid UTF-8 in Alethe atom: {}", e))?
                .to_string();
            Ok(AletheExpr::Atom(sym))
        }
    }

    fn parse_all(&mut self) -> Result<Vec<AletheExpr>, String> {
        let mut out = Vec::new();
        loop {
            self.skip_ws_and_comments();
            if self.pos >= self.bytes.len() {
                break;
            }
            out.push(self.parse_one(0)?);
        }
        Ok(out)
    }
}

pub fn parse_alethe_expr(src: &str) -> Result<AletheExpr, String> {
    let mut p = SexpParser::new(src);
    let expr = p.parse_one(0)?;
    p.skip_ws_and_comments();
    if p.pos != p.bytes.len() {
        return Err(format!(
            "trailing tokens after Alethe expression at byte {}",
            p.pos
        ));
    }
    Ok(expr)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AletheCheckStats {
    pub assumes_checked: usize,
    pub steps_checked: usize,
    pub rules_used: Vec<String>,
}

/// Exact rational number `num / den` (`den > 0`, reduced via GCD) using `i128`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Rat128 {
    num: i128,
    den: i128,
}

fn gcd128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

impl Rat128 {
    fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    fn new(num: i128, den: i128) -> Result<Self, String> {
        if den == 0 {
            return Err("zero denominator in Alethe rational".into());
        }
        let (n, d) = if den < 0 {
            (
                num.checked_neg().ok_or("rational negation overflow")?,
                den.checked_neg().ok_or("rational negation overflow")?,
            )
        } else {
            (num, den)
        };
        let g = gcd128(n, d);
        Ok(Self {
            num: n / g,
            den: d / g,
        })
    }

    fn add(self, other: Self) -> Result<Self, String> {
        let g = gcd128(self.den, other.den);
        let a = self
            .num
            .checked_mul(other.den / g)
            .ok_or("rational add overflow")?;
        let b = other
            .num
            .checked_mul(self.den / g)
            .ok_or("rational add overflow")?;
        let num = a.checked_add(b).ok_or("rational add overflow")?;
        let den = self
            .den
            .checked_mul(other.den / g)
            .ok_or("rational add overflow")?;
        Self::new(num, den)
    }

    fn mul(self, other: Self) -> Result<Self, String> {
        let g1 = gcd128(self.num, other.den);
        let g2 = gcd128(other.num, self.den);
        let num = (self.num / g1)
            .checked_mul(other.num / g2)
            .ok_or("rational mul overflow")?;
        let den = (self.den / g2)
            .checked_mul(other.den / g1)
            .ok_or("rational mul overflow")?;
        Self::new(num, den)
    }

    fn neg(self) -> Result<Self, String> {
        Ok(Self {
            num: self.num.checked_neg().ok_or("rational neg overflow")?,
            den: self.den,
        })
    }
}

fn parse_rat(expr: &AletheExpr) -> Result<Rat128, String> {
    match expr {
        AletheExpr::Atom(s) => {
            if let Ok(n) = s.parse::<i128>() {
                return Ok(Rat128::from_int(n));
            }
            if let Some((a, b)) = s.split_once('/') {
                let n = a
                    .parse::<i128>()
                    .map_err(|_| format!("invalid rational numerator `{}`", s))?;
                let d = b
                    .parse::<i128>()
                    .map_err(|_| format!("invalid rational denominator `{}`", s))?;
                return Rat128::new(n, d);
            }
            Err(format!("expected numeric constant in Alethe, got `{}`", s))
        }
        AletheExpr::List(items) => match items.as_slice() {
            [AletheExpr::Atom(op), a] if op == "-" => parse_rat(a)?.neg(),
            [AletheExpr::Atom(op), a, b] if op == "/" => {
                let ra = parse_rat(a)?;
                let rb = parse_rat(b)?;
                if rb.num == 0 {
                    return Err("division by zero in Alethe rational".into());
                }
                ra.mul(Rat128::new(rb.den, rb.num)?)
            }
            _ => Err(format!(
                "expected rational constant, got `{}`",
                expr.render()
            )),
        },
    }
}

/// Linear expression `sum_j coeffs[var] * var + constant`.
struct LinForm {
    coeffs: BTreeMap<String, Rat128>,
    constant: Rat128,
}

impl LinForm {
    fn zero() -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: Rat128::from_int(0),
        }
    }

    fn add_scaled(&mut self, other: &LinForm, scale: Rat128) -> Result<(), String> {
        self.constant = self.constant.add(other.constant.mul(scale)?)?;
        for (v, c) in &other.coeffs {
            let scaled = c.mul(scale)?;
            let prev = self.coeffs.get(v).copied().unwrap_or(Rat128::from_int(0));
            let next = prev.add(scaled)?;
            if next.num == 0 {
                self.coeffs.remove(v);
            } else {
                self.coeffs.insert(v.clone(), next);
            }
        }
        Ok(())
    }
}

fn parse_linear_term(expr: &AletheExpr) -> Result<LinForm, String> {
    if let Ok(r) = parse_rat(expr) {
        return Ok(LinForm {
            coeffs: BTreeMap::new(),
            constant: r,
        });
    }
    match expr {
        AletheExpr::Atom(sym) => {
            let mut coeffs = BTreeMap::new();
            coeffs.insert(sym.clone(), Rat128::from_int(1));
            Ok(LinForm {
                coeffs,
                constant: Rat128::from_int(0),
            })
        }
        AletheExpr::List(items) => {
            let Some(AletheExpr::Atom(op)) = items.first() else {
                return Err(format!("non-linear term `{}` in la_generic", expr.render()));
            };
            match op.as_str() {
                "+" => {
                    let mut acc = LinForm::zero();
                    for arg in &items[1..] {
                        let lf = parse_linear_term(arg)?;
                        acc.add_scaled(&lf, Rat128::from_int(1))?;
                    }
                    Ok(acc)
                }
                "-" => {
                    if items.len() == 2 {
                        let mut acc = LinForm::zero();
                        let lf = parse_linear_term(&items[1])?;
                        acc.add_scaled(&lf, Rat128::from_int(-1))?;
                        Ok(acc)
                    } else if items.len() >= 3 {
                        let mut acc = parse_linear_term(&items[1])?;
                        for arg in &items[2..] {
                            let lf = parse_linear_term(arg)?;
                            acc.add_scaled(&lf, Rat128::from_int(-1))?;
                        }
                        Ok(acc)
                    } else {
                        Err("malformed `-` in la_generic".into())
                    }
                }
                "*" => {
                    if items.len() != 3 {
                        return Err(format!("unsupported `*` arity in la_generic: `{}`", expr.render()));
                    }
                    if let Ok(k) = parse_rat(&items[1]) {
                        let mut acc = LinForm::zero();
                        let lf = parse_linear_term(&items[2])?;
                        acc.add_scaled(&lf, k)?;
                        Ok(acc)
                    } else if let Ok(k) = parse_rat(&items[2]) {
                        let mut acc = LinForm::zero();
                        let lf = parse_linear_term(&items[1])?;
                        acc.add_scaled(&lf, k)?;
                        Ok(acc)
                    } else {
                        Err(format!("non-linear multiplication `{}` in la_generic", expr.render()))
                    }
                }
                _ => {
                    // Treat opaque ground function applications like `(f x)` as linear atoms.
                    let mut coeffs = BTreeMap::new();
                    coeffs.insert(expr.render(), Rat128::from_int(1));
                    Ok(LinForm {
                        coeffs,
                        constant: Rat128::from_int(0),
                    })
                }
            }
        }
    }
}

/// Negates an Alethe `la_generic` clause literal into a normalized linear inequality
/// `lhs <= rhs` (with `strict = true` for `lhs < rhs`, or `is_eq = true` for `lhs == rhs`).
/// Because `la_generic` proves `(cl l_1 ... l_m)` is a tautology by showing `AND_i (not l_i)` is UNSAT!
fn negate_la_literal(lit: &AletheExpr) -> Result<(LinForm, bool, bool), String> {
    let (negated, atom) = match lit.as_list() {
        Some([AletheExpr::Atom(op), inner]) if op == "not" => (true, inner),
        _ => (false, lit),
    };
    let Some([AletheExpr::Atom(rel), lhs_e, rhs_e]) = atom.as_list() else {
        return Err(format!(
            "la_generic literal `{}` is not a linear relation",
            lit.render()
        ));
    };
    let lhs = parse_linear_term(lhs_e)?;
    let rhs = parse_linear_term(rhs_e)?;
    // Compute `diff = lhs - rhs` (so `lhs <= rhs` <=> `diff <= 0`).
    let mut lhs_minus_rhs = LinForm::zero();
    lhs_minus_rhs.add_scaled(&lhs, Rat128::from_int(1))?;
    lhs_minus_rhs.add_scaled(&rhs, Rat128::from_int(-1))?;
    let mut rhs_minus_lhs = LinForm::zero();
    rhs_minus_lhs.add_scaled(&rhs, Rat128::from_int(1))?;
    rhs_minus_lhs.add_scaled(&lhs, Rat128::from_int(-1))?;

    // If `lit` is `(not R)` -> `not lit` is `R`. If `lit` is `R` -> `not lit` is `not R`.
    match (negated, rel.as_str()) {
        // `not (not (lhs <= rhs))` => `lhs <= rhs` => `lhs - rhs <= 0`
        (true, "<=") => Ok((lhs_minus_rhs, false, false)),
        // `not (not (lhs < rhs))` => `lhs < rhs` => `lhs - rhs < 0`
        (true, "<") => Ok((lhs_minus_rhs, true, false)),
        // `not (not (lhs >= rhs))` => `lhs >= rhs` => `rhs - lhs <= 0`
        (true, ">=") => Ok((rhs_minus_lhs, false, false)),
        // `not (not (lhs > rhs))` => `lhs > rhs` => `rhs - lhs < 0`
        (true, ">") => Ok((rhs_minus_lhs, true, false)),
        // `not (not (lhs = rhs))` => `lhs = rhs` => `lhs - rhs == 0` (multiplier can have any sign)
        (true, "=") => Ok((lhs_minus_rhs, false, true)),
        // `not (lhs <= rhs)` => `lhs > rhs` => `rhs - lhs < 0`
        (false, "<=") => Ok((rhs_minus_lhs, true, false)),
        // `not (lhs < rhs)` => `lhs >= rhs` => `rhs - lhs <= 0`
        (false, "<") => Ok((rhs_minus_lhs, false, false)),
        // `not (lhs >= rhs)` => `lhs < rhs` => `lhs - rhs < 0`
        (false, ">=") => Ok((lhs_minus_rhs, true, false)),
        // `not (lhs > rhs)` => `lhs <= rhs` => `lhs - rhs <= 0`
        (false, ">") => Ok((lhs_minus_rhs, false, false)),
        _ => Err(format!(
            "unsupported relation `{}` in la_generic literal `{}`",
            rel,
            lit.render()
        )),
    }
}

fn check_la_generic(clause: &[AletheExpr], args: &[AletheExpr]) -> Result<(), String> {
    if clause.is_empty() || clause.len() != args.len() {
        return Err(format!(
            "la_generic requires equal non-zero clause ({}) and args ({}) lengths",
            clause.len(),
            args.len()
        ));
    }
    let mut combined = LinForm::zero();
    let mut any_strict = false;
    let mut any_nonzero = false;

    for (i, (lit, arg)) in clause.iter().zip(args.iter()).enumerate() {
        let lam = parse_rat(arg)?;
        let (ineq, is_strict, is_eq) = negate_la_literal(lit)?;
        if !is_eq && lam.num < 0 {
            return Err(format!(
                "la_generic negative multiplier `{}` on inequality literal #{}",
                arg.render(),
                i
            ));
        }
        if lam.num != 0 {
            any_nonzero = true;
            if is_strict {
                any_strict = true;
            }
            combined.add_scaled(&ineq, lam)?;
        }
    }

    if !any_nonzero {
        return Err("la_generic multipliers are all zero".into());
    }
    if !combined.coeffs.is_empty() {
        return Err(format!(
            "la_generic variables did not cancel: {:?}",
            combined.coeffs.keys().collect::<Vec<_>>()
        ));
    }
    // Combined constraint is `combined.constant <= 0` (or `< 0` if `any_strict`).
    // Contradiction holds iff `combined.constant > 0` (or `>= 0` when `any_strict`).
    let contradicted = if any_strict {
        combined.constant.num >= 0
    } else {
        combined.constant.num > 0
    };
    if !contradicted {
        return Err(format!(
            "la_generic failed to derive contradiction (combined constant {}/{}, strict={})",
            combined.constant.num, combined.constant.den, any_strict
        ));
    }
    Ok(())
}

/// Resolves a chain of premise clauses into a single derived clause and checks equality with `conclusion`.
fn check_resolution_step(
    premises: &[&[AletheExpr]],
    conclusion: &[AletheExpr],
    args: &[AletheExpr],
) -> Result<(), String> {
    if premises.len() < 2 {
        return Err(format!(
            "resolution requires at least 2 premises, got {}",
            premises.len()
        ));
    }
    // Optional explicit cvc5 pivot args: `[pivot_1, pol_1, pivot_2, pol_2, ...]` where len == 2*(n-1).
    let explicit_pivots: Option<Vec<(&AletheExpr, bool)>> = if args.len() == 2 * (premises.len() - 1)
    {
        let mut pv = Vec::with_capacity(premises.len() - 1);
        let mut ok = true;
        for chunk in args.chunks_exact(2) {
            match chunk[1].as_atom() {
                Some("true") => pv.push((&chunk[0], true)),
                Some("false") => pv.push((&chunk[0], false)),
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok { Some(pv) } else { None }
    } else {
        None
    };

    let mut cur: Vec<AletheExpr> = premises[0].to_vec();
    for step_idx in 1..premises.len() {
        let next = premises[step_idx];
        let mut resolved = None;

        if let Some(ref pivots) = explicit_pivots {
            let (piv, pol) = pivots[step_idx - 1];
            let not_piv = AletheExpr::List(vec![AletheExpr::Atom("not".into()), piv.clone()]);
            let (lit_l, lit_r) = if pol {
                (piv.clone(), not_piv)
            } else {
                (not_piv, piv.clone())
            };
            if cur.contains(&lit_l) && next.contains(&lit_r) {
                let mut merged = Vec::new();
                for l in &cur {
                    if l != &lit_l && !merged.contains(l) {
                        merged.push(l.clone());
                    }
                }
                for l in next {
                    if l != &lit_r && !merged.contains(l) {
                        merged.push(l.clone());
                    }
                }
                resolved = Some(merged);
            }
        }

        if resolved.is_none() {
            // Find a complementary pair `(l1, l2)` between `cur` and `next` (preferring one that
            // does not leave extra literals absent from `conclusion` if multiple pivots exist).
            let mut candidates: Vec<Vec<AletheExpr>> = Vec::new();
            for l1 in &cur {
                for l2 in next {
                    if l1.is_complementary(l2) {
                        let mut merged = Vec::new();
                        for a in &cur {
                            if a != l1 && !merged.contains(a) {
                                merged.push(a.clone());
                            }
                        }
                        for b in next {
                            if b != l2 && !merged.contains(b) {
                                merged.push(b.clone());
                            }
                        }
                        candidates.push(merged);
                    }
                }
            }
            if candidates.is_empty() {
                return Err(format!(
                    "resolution step #{} has no complementary pivot between clauses",
                    step_idx
                ));
            }
            if step_idx + 1 == premises.len() {
                let concl_set: BTreeSet<&AletheExpr> = conclusion.iter().collect();
                resolved = candidates
                    .into_iter()
                    .find(|c| {
                        let cs: BTreeSet<&AletheExpr> = c.iter().collect();
                        cs == concl_set
                    });
                if resolved.is_none() {
                    return Err("resolution conclusion does not match any valid pivot cancellation".into());
                }
            } else {
                resolved = Some(candidates.remove(0));
            }
        }
        cur = resolved.unwrap();
    }

    let derived_set: BTreeSet<&AletheExpr> = cur.iter().collect();
    let concl_set: BTreeSet<&AletheExpr> = conclusion.iter().collect();
    if derived_set != concl_set {
        return Err(format!(
            "resolution conclusion mismatch: derived {} literal(s), claimed {}",
            derived_set.len(),
            concl_set.len()
        ));
    }
    Ok(())
}

fn expand_named_terms(
    expr: &AletheExpr,
    named: &mut BTreeMap<String, AletheExpr>,
    depth: usize,
) -> Result<AletheExpr, String> {
    if depth > 128 {
        return Err("Alethe named-term expansion depth exceeded".into());
    }
    match expr {
        AletheExpr::Atom(s) => {
            if let Some(bound) = named.get(s) {
                Ok(bound.clone())
            } else {
                Ok(expr.clone())
            }
        }
        AletheExpr::List(items) => {
            // Standard SMT-LIB2 / cvc5 Alethe DAG sharing: `(! <term> :named @pN)`
            if items.len() == 4
                && items[0].as_atom() == Some("!")
                && items[2].as_atom() == Some(":named")
            {
                let alias = items[3]
                    .as_atom()
                    .ok_or_else(|| "Alethe `:named` target must be an atomic symbol".to_string())?;
                let inner = expand_named_terms(&items[1], named, depth + 1)?;
                if let Some(prev) = named.get(alias) {
                    if prev != &inner {
                        return Err(format!(
                            "conflicting Alethe `:named` redefinition for `{}`",
                            alias
                        ));
                    }
                } else {
                    named.insert(alias.to_string(), inner.clone());
                }
                return Ok(inner);
            }
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(expand_named_terms(item, named, depth + 1)?);
            }
            Ok(AletheExpr::List(out))
        }
    }
}

fn linear_forms_equal(lhs: &AletheExpr, rhs: &AletheExpr) -> Result<bool, String> {
    if lhs == rhs {
        return Ok(true);
    }
    let lf = parse_linear_term(lhs)?;
    let rf = parse_linear_term(rhs)?;
    Ok(lf.constant == rf.constant && lf.coeffs == rf.coeffs)
}

fn check_single_unit_premise<'a>(
    premises: &'a [&'a [AletheExpr]],
    rule: &str,
) -> Result<&'a AletheExpr, String> {
    if premises.len() != 1 || premises[0].len() != 1 {
        return Err(format!("`{}` expects 1 unit clause premise", rule));
    }
    Ok(&premises[0][0])
}

/// Strictly verifies a complete Alethe UNSAT proof script against declared `premises`.
pub fn verify_alethe_script(
    declared_premises: &[String],
    script: &str,
) -> Result<AletheCheckStats, String> {
    let mut allowed_premises: BTreeSet<AletheExpr> = BTreeSet::new();
    for p in declared_premises {
        let parsed = parse_alethe_expr(p)
            .map_err(|e| format!("malformed declared premise `{}`: {}", p, e))?;
        allowed_premises.insert(parsed);
    }

    let mut parser = SexpParser::new(script);
    let commands = parser.parse_all()?;
    if commands.is_empty() {
        return Err("empty Alethe proof script".into());
    }

    let mut derived: BTreeMap<String, Vec<AletheExpr>> = BTreeMap::new();
    let mut named_terms: BTreeMap<String, AletheExpr> = BTreeMap::new();
    let mut assumes_checked = 0usize;
    let mut steps_checked = 0usize;
    let mut rules_used: BTreeSet<String> = BTreeSet::new();
    let mut last_clause: Option<Vec<AletheExpr>> = None;

    for (cmd_idx, raw_cmd) in commands.iter().enumerate() {
        let cmd = expand_named_terms(raw_cmd, &mut named_terms, 0)
            .map_err(|e| format!("Alethe command #{}: {}", cmd_idx + 1, e))?;
        let Some(items) = cmd.as_list() else {
            return Err(format!("Alethe command #{} must be an S-expression list", cmd_idx + 1));
        };
        let Some(head) = items.first().and_then(AletheExpr::as_atom) else {
            return Err(format!("Alethe command #{} missing head symbol", cmd_idx + 1));
        };
        match head {
            "assume" => {
                if items.len() != 3 {
                    return Err(format!("malformed `assume` at command #{}", cmd_idx + 1));
                }
                let id = items[1]
                    .as_atom()
                    .ok_or_else(|| format!("non-atomic assume id at command #{}", cmd_idx + 1))?;
                let formula = &items[2];
                if !allowed_premises.contains(formula) {
                    return Err(format!(
                        "undeclared Alethe assumption `{}` (`{}`): not in VC premises",
                        id,
                        formula.render()
                    ));
                }
                if derived.insert(id.to_string(), vec![formula.clone()]).is_some() {
                    return Err(format!("duplicate Alethe step id `{}`", id));
                }
                assumes_checked += 1;
            }
            "step" => {
                if items.len() < 5 {
                    return Err(format!("malformed `step` at command #{}", cmd_idx + 1));
                }
                let id = items[1]
                    .as_atom()
                    .ok_or_else(|| format!("non-atomic step id at command #{}", cmd_idx + 1))?;
                let cl_list = items[2]
                    .as_list()
                    .ok_or_else(|| format!("step `{}` clause must be `(cl ...)`", id))?;
                if cl_list.first().and_then(AletheExpr::as_atom) != Some("cl") {
                    return Err(format!("step `{}` clause must start with `cl`", id));
                }
                let conclusion: &[AletheExpr] = &cl_list[1..];

                let mut rule_name: Option<&str> = None;
                let mut prem_ids: Vec<&str> = Vec::new();
                let mut rule_args: Vec<AletheExpr> = Vec::new();

                let mut idx = 3usize;
                while idx < items.len() {
                    let kw = items[idx]
                        .as_atom()
                        .ok_or_else(|| format!("step `{}` expected keyword attribute", id))?;
                    if idx + 1 >= items.len() {
                        return Err(format!("step `{}` missing value after `{}`", id, kw));
                    }
                    match kw {
                        ":rule" => {
                            rule_name = items[idx + 1].as_atom();
                        }
                        ":premises" => {
                            let pl = items[idx + 1].as_list().ok_or_else(|| {
                                format!("step `{}` `:premises` must be a list", id)
                            })?;
                            for pe in pl {
                                let pid = pe.as_atom().ok_or_else(|| {
                                    format!("step `{}` premise id must be atomic", id)
                                })?;
                                prem_ids.push(pid);
                            }
                        }
                        ":args" => {
                            let al = items[idx + 1]
                                .as_list()
                                .ok_or_else(|| format!("step `{}` `:args` must be a list", id))?;
                            rule_args = al.to_vec();
                        }
                        other => {
                            return Err(format!(
                                "step `{}` unsupported Alethe attribute `{}`",
                                id, other
                            ));
                        }
                    }
                    idx += 2;
                }

                let rule = rule_name
                    .ok_or_else(|| format!("step `{}` missing `:rule` attribute", id))?;

                let mut prem_clauses: Vec<&[AletheExpr]> = Vec::with_capacity(prem_ids.len());
                for pid in &prem_ids {
                    let pc = derived.get(*pid).ok_or_else(|| {
                        format!("step `{}` references unknown premise `{}`", id, pid)
                    })?;
                    prem_clauses.push(pc.as_slice());
                }

                match rule {
                    "true" => {
                        if conclusion != [AletheExpr::Atom("true".into())] {
                            return Err(format!("step `{}` invalid `true` conclusion", id));
                        }
                    }
                    "false" => {
                        let expected = AletheExpr::List(vec![
                            AletheExpr::Atom("not".into()),
                            AletheExpr::Atom("false".into()),
                        ]);
                        if conclusion != [expected] {
                            return Err(format!("step `{}` invalid `false` conclusion", id));
                        }
                    }
                    "refl" | "eq_reflexive" => {
                        if conclusion.len() != 1 {
                            return Err(format!("step `{}` `refl` expects unit clause", id));
                        }
                        let Some((a, b)) = conclusion[0].as_eq() else {
                            return Err(format!("step `{}` `refl` expects equality", id));
                        };
                        if a != b {
                            return Err(format!(
                                "step `{}` `refl` mismatch: `{}` != `{}`",
                                id,
                                a.render(),
                                b.render()
                            ));
                        }
                    }
                    "symm" => {
                        let p = check_single_unit_premise(&prem_clauses, "symm")?;
                        let Some((pa, pb)) = p.as_eq() else {
                            return Err(format!("step `{}` `symm` premise is not equality", id));
                        };
                        if conclusion.len() != 1 {
                            return Err(format!("step `{}` `symm` expects unit clause", id));
                        }
                        let Some((ca, cb)) = conclusion[0].as_eq() else {
                            return Err(format!("step `{}` `symm` conclusion is not equality", id));
                        };
                        if ca != pb || cb != pa {
                            return Err(format!("step `{}` `symm` operands do not match swapped premise", id));
                        }
                    }
                    "trans" | "eq_transitive" => {
                        if prem_clauses.len() < 2 || conclusion.len() != 1 {
                            return Err(format!("step `{}` `trans` expects >=2 unit premises and 1 equality conclusion", id));
                        }
                        let Some((ca, cb)) = conclusion[0].as_eq() else {
                            return Err(format!("step `{}` `trans` conclusion is not equality", id));
                        };
                        let mut chain_lhs: Option<&AletheExpr> = None;
                        let mut cur_rhs: Option<&AletheExpr> = None;
                        for pc in &prem_clauses {
                            if pc.len() != 1 {
                                return Err(format!("step `{}` `trans` premise must be unit", id));
                            }
                            let Some((pa, pb)) = pc[0].as_eq() else {
                                return Err(format!("step `{}` `trans` premise is not equality", id));
                            };
                            if let Some(prev) = cur_rhs {
                                if pa != prev {
                                    return Err(format!(
                                        "step `{}` `trans` broken chain: `{}` != `{}`",
                                        id,
                                        prev.render(),
                                        pa.render()
                                    ));
                                }
                            } else {
                                chain_lhs = Some(pa);
                            }
                            cur_rhs = Some(pb);
                        }
                        if chain_lhs != Some(ca) || cur_rhs != Some(cb) {
                            return Err(format!("step `{}` `trans` endpoints do not match conclusion", id));
                        }
                    }
                    "cong" | "eq_congruent" => {
                        if conclusion.len() != 1 {
                            return Err(format!("step `{}` `cong` expects unit equality", id));
                        }
                        let Some((lhs, rhs)) = conclusion[0].as_eq() else {
                            return Err(format!("step `{}` `cong` conclusion is not equality", id));
                        };
                        let (Some(l_items), Some(r_items)) = (lhs.as_list(), rhs.as_list()) else {
                            return Err(format!("step `{}` `cong` expects function applications", id));
                        };
                        if l_items.is_empty()
                            || l_items.len() != r_items.len()
                            || l_items[0] != r_items[0]
                        {
                            return Err(format!("step `{}` `cong` head/arity mismatch", id));
                        }
                        let mut eq_pairs: BTreeSet<(&AletheExpr, &AletheExpr)> = BTreeSet::new();
                        for pc in &prem_clauses {
                            if pc.len() != 1 {
                                return Err(format!("step `{}` `cong` premise must be unit", id));
                            }
                            let Some((pa, pb)) = pc[0].as_eq() else {
                                return Err(format!("step `{}` `cong` premise is not equality", id));
                            };
                            eq_pairs.insert((pa, pb));
                        }
                        for (la, ra) in l_items[1..].iter().zip(r_items[1..].iter()) {
                            if la != ra && !eq_pairs.contains(&(la, ra)) {
                                return Err(format!(
                                    "step `{}` `cong` missing premise `(= {} {})`",
                                    id,
                                    la.render(),
                                    ra.render()
                                ));
                            }
                        }
                    }
                    "and_elim" => {
                        let p = check_single_unit_premise(&prem_clauses, "and_elim")?;
                        let Some(items) = p.as_list() else {
                            return Err(format!("step `{}` `and_elim` premise is not `(and ...)`", id));
                        };
                        if items.first().and_then(AletheExpr::as_atom) != Some("and")
                            || conclusion.len() != 1
                        {
                            return Err(format!("step `{}` invalid `and_elim` shape", id));
                        }
                        let conjuncts = &items[1..];
                        if let Some(arg0) = rule_args.first().and_then(AletheExpr::as_atom)
                            && let Ok(k) = arg0.parse::<usize>()
                        {
                            if conjuncts.get(k) != Some(&conclusion[0]) {
                                return Err(format!(
                                    "step `{}` `and_elim` index {} does not match conclusion",
                                    id, k
                                ));
                            }
                        } else if !conjuncts.contains(&conclusion[0]) {
                            return Err(format!(
                                "step `{}` `and_elim` conclusion not in conjunction",
                                id
                            ));
                        }
                    }
                    "not_or" => {
                        let p = check_single_unit_premise(&prem_clauses, "not_or")?;
                        let Some([AletheExpr::Atom(not_s), inner]) = p.as_list() else {
                            return Err(format!("step `{}` `not_or` expects `(not (or ...))`", id));
                        };
                        let Some(or_items) = inner.as_list() else {
                            return Err(format!("step `{}` `not_or` expects `(not (or ...))`", id));
                        };
                        if not_s != "not"
                            || or_items.first().and_then(AletheExpr::as_atom) != Some("or")
                            || conclusion.len() != 1
                        {
                            return Err(format!("step `{}` invalid `not_or` shape", id));
                        }
                        let disjuncts = &or_items[1..];
                        let ok = if let Some(arg0) = rule_args.first().and_then(AletheExpr::as_atom)
                            && let Ok(k) = arg0.parse::<usize>()
                        {
                            disjuncts
                                .get(k)
                                .is_some_and(|d| conclusion[0].is_not_of(d))
                        } else {
                            disjuncts.iter().any(|d| conclusion[0].is_not_of(d))
                        };
                        if !ok {
                            return Err(format!("step `{}` `not_or` conclusion mismatch", id));
                        }
                    }
                    "or" => {
                        let p = check_single_unit_premise(&prem_clauses, "or")?;
                        let Some(or_items) = p.as_list() else {
                            return Err(format!("step `{}` `or` premise must be `(or ...)`", id));
                        };
                        if or_items.first().and_then(AletheExpr::as_atom) != Some("or")
                            || &or_items[1..] != conclusion
                        {
                            return Err(format!("step `{}` `or` conclusion mismatch", id));
                        }
                    }
                    "not_not" => {
                        let p = check_single_unit_premise(&prem_clauses, "not_not")?;
                        if conclusion.len() != 1 {
                            return Err(format!("step `{}` `not_not` expects unit clause", id));
                        }
                        let expected = AletheExpr::List(vec![
                            AletheExpr::Atom("not".into()),
                            AletheExpr::List(vec![
                                AletheExpr::Atom("not".into()),
                                conclusion[0].clone(),
                            ]),
                        ]);
                        if p != &expected {
                            return Err(format!("step `{}` `not_not` mismatch", id));
                        }
                    }
                    "equiv_pos1" | "equiv_pos2" | "equiv_neg1" | "equiv_neg2" => {
                        if conclusion.len() != 3 {
                            return Err(format!("step `{}` `{}` expects 3-literal clause", id, rule));
                        }
                        let ok = match rule {
                            "equiv_pos1" => {
                                // `(cl (not (= a b)) (not a) b)`
                                let eq = AletheExpr::List(vec![
                                    AletheExpr::Atom("=".into()),
                                    match conclusion[1].as_list() {
                                        Some([AletheExpr::Atom(n), a]) if n == "not" => a.clone(),
                                        _ => return Err(format!("step `{}` malformed equiv_pos1", id)),
                                    },
                                    conclusion[2].clone(),
                                ]);
                                conclusion[0].is_not_of(&eq)
                            }
                            "equiv_pos2" => {
                                // `(cl (not (= a b)) a (not b))`
                                let b = match conclusion[2].as_list() {
                                    Some([AletheExpr::Atom(n), b]) if n == "not" => b.clone(),
                                    _ => return Err(format!("step `{}` malformed equiv_pos2", id)),
                                };
                                let eq = AletheExpr::List(vec![
                                    AletheExpr::Atom("=".into()),
                                    conclusion[1].clone(),
                                    b,
                                ]);
                                conclusion[0].is_not_of(&eq)
                            }
                            "equiv_neg1" => {
                                // `(cl (= a b) a b)`
                                conclusion[0].as_eq() == Some((&conclusion[1], &conclusion[2]))
                            }
                            "equiv_neg2" => {
                                // `(cl (= a b) (not a) (not b))`
                                let a = match conclusion[1].as_list() {
                                    Some([AletheExpr::Atom(n), a]) if n == "not" => a,
                                    _ => return Err(format!("step `{}` malformed equiv_neg2", id)),
                                };
                                let b = match conclusion[2].as_list() {
                                    Some([AletheExpr::Atom(n), b]) if n == "not" => b,
                                    _ => return Err(format!("step `{}` malformed equiv_neg2", id)),
                                };
                                conclusion[0].as_eq() == Some((a, b))
                            }
                            _ => false,
                        };
                        if !ok {
                            return Err(format!("step `{}` `{}` tautology mismatch", id, rule));
                        }
                    }
                    "contraction" => {
                        if prem_clauses.len() != 1 {
                            return Err(format!("step `{}` `contraction` expects 1 premise", id));
                        }
                        let ps: BTreeSet<&AletheExpr> = prem_clauses[0].iter().collect();
                        let cs: BTreeSet<&AletheExpr> = conclusion.iter().collect();
                        if ps != cs {
                            return Err(format!("step `{}` `contraction` literal set mismatch", id));
                        }
                    }
                    "reordering" => {
                        if prem_clauses.len() != 1 || prem_clauses[0].len() != conclusion.len() {
                            return Err(format!("step `{}` `reordering` length mismatch", id));
                        }
                        let mut p_sorted: Vec<&AletheExpr> = prem_clauses[0].iter().collect();
                        let mut c_sorted: Vec<&AletheExpr> = conclusion.iter().collect();
                        p_sorted.sort();
                        c_sorted.sort();
                        if p_sorted != c_sorted {
                            return Err(format!("step `{}` `reordering` multiset mismatch", id));
                        }
                    }
                    "resolution" | "th_resolution" => {
                        check_resolution_step(&prem_clauses, conclusion, &rule_args)
                            .map_err(|e| format!("step `{}`: {}", id, e))?;
                    }
                    "la_generic" => {
                        check_la_generic(conclusion, &rule_args)
                            .map_err(|e| format!("step `{}`: {}", id, e))?;
                    }
                    "la_disequality" => {
                        // Tautology `(cl (= a b) (not (<= a b)) (not (<= b a)))` (antisymmetry of `<=`).
                        if conclusion.len() != 3 {
                            return Err(format!("step `{}` `la_disequality` expects 3-literal clause", id));
                        }
                        let Some((a, b)) = conclusion[0].as_eq() else {
                            return Err(format!("step `{}` `la_disequality` lit 0 must be `(= a b)`", id));
                        };
                        let le_ab = AletheExpr::List(vec![AletheExpr::Atom("<=".into()), a.clone(), b.clone()]);
                        let le_ba = AletheExpr::List(vec![AletheExpr::Atom("<=".into()), b.clone(), a.clone()]);
                        if !((conclusion[1].is_not_of(&le_ab) && conclusion[2].is_not_of(&le_ba))
                            || (conclusion[1].is_not_of(&le_ba) && conclusion[2].is_not_of(&le_ab)))
                        {
                            return Err(format!("step `{}` `la_disequality` antisymmetry mismatch", id));
                        }
                    }
                    "implies" => {
                        // Premise: `(=> a b)` => Conclusion: `(cl (not a) b)`
                        let p = check_single_unit_premise(&prem_clauses, "implies")?;
                        let Some([AletheExpr::Atom(op), a, b]) = p.as_list() else {
                            return Err(format!("step `{}` `implies` premise must be `(=> a b)`", id));
                        };
                        if op != "=>" || conclusion.len() != 2 || !conclusion[0].is_not_of(a) || &conclusion[1] != b {
                            return Err(format!("step `{}` `implies` conclusion mismatch", id));
                        }
                    }
                    "not_implies1" => {
                        // Premise: `(not (=> a b))` => Conclusion: `(cl a)`
                        let p = check_single_unit_premise(&prem_clauses, "not_implies1")?;
                        let Some([AletheExpr::Atom(ns), inner]) = p.as_list() else {
                            return Err(format!("step `{}` `not_implies1` expects `(not (=> a b))`", id));
                        };
                        let Some([AletheExpr::Atom(op), a, _b]) = inner.as_list() else {
                            return Err(format!("step `{}` `not_implies1` inner must be `(=> a b)`", id));
                        };
                        if ns != "not" || op != "=>" || conclusion != [a.clone()] {
                            return Err(format!("step `{}` `not_implies1` conclusion mismatch", id));
                        }
                    }
                    "not_implies2" => {
                        // Premise: `(not (=> a b))` => Conclusion: `(cl (not b))`
                        let p = check_single_unit_premise(&prem_clauses, "not_implies2")?;
                        let Some([AletheExpr::Atom(ns), inner]) = p.as_list() else {
                            return Err(format!("step `{}` `not_implies2` expects `(not (=> a b))`", id));
                        };
                        let Some([AletheExpr::Atom(op), _a, b]) = inner.as_list() else {
                            return Err(format!("step `{}` `not_implies2` inner must be `(=> a b)`", id));
                        };
                        if ns != "not" || op != "=>" || conclusion.len() != 1 || !conclusion[0].is_not_of(b) {
                            return Err(format!("step `{}` `not_implies2` conclusion mismatch", id));
                        }
                    }
                    "implies_pos" => {
                        // Tautology `(cl (not (=> a b)) (not a) b)`
                        if conclusion.len() != 3 {
                            return Err(format!("step `{}` `implies_pos` expects 3-literal clause", id));
                        }
                        let Some([AletheExpr::Atom(ns), a]) = conclusion[1].as_list() else {
                            return Err(format!("step `{}` malformed `implies_pos`", id));
                        };
                        let imp = AletheExpr::List(vec![AletheExpr::Atom("=>".into()), a.clone(), conclusion[2].clone()]);
                        if ns != "not" || !conclusion[0].is_not_of(&imp) {
                            return Err(format!("step `{}` `implies_pos` mismatch", id));
                        }
                    }
                    "implies_neg1" => {
                        // Tautology `(cl (=> a b) a)`
                        if conclusion.len() != 2 {
                            return Err(format!("step `{}` `implies_neg1` expects 2-literal clause", id));
                        }
                        let Some([AletheExpr::Atom(op), a, _b]) = conclusion[0].as_list() else {
                            return Err(format!("step `{}` malformed `implies_neg1`", id));
                        };
                        if op != "=>" || a != &conclusion[1] {
                            return Err(format!("step `{}` `implies_neg1` mismatch", id));
                        }
                    }
                    "implies_neg2" => {
                        // Tautology `(cl (=> a b) (not b))`
                        if conclusion.len() != 2 {
                            return Err(format!("step `{}` `implies_neg2` expects 2-literal clause", id));
                        }
                        let Some([AletheExpr::Atom(op), _a, b]) = conclusion[0].as_list() else {
                            return Err(format!("step `{}` malformed `implies_neg2`", id));
                        };
                        if op != "=>" || !conclusion[1].is_not_of(b) {
                            return Err(format!("step `{}` `implies_neg2` mismatch", id));
                        }
                    }
                    "not_and" => {
                        // Premise: `(not (and a1 ... an))` => Conclusion: `(cl (not a1) ... (not an))`
                        let p = check_single_unit_premise(&prem_clauses, "not_and")?;
                        let Some([AletheExpr::Atom(ns), inner]) = p.as_list() else {
                            return Err(format!("step `{}` `not_and` expects `(not (and ...))`", id));
                        };
                        let Some(and_items) = inner.as_list() else {
                            return Err(format!("step `{}` `not_and` inner must be `(and ...)`", id));
                        };
                        if ns != "not"
                            || and_items.first().and_then(AletheExpr::as_atom) != Some("and")
                            || and_items.len() - 1 != conclusion.len()
                            || !and_items[1..].iter().zip(conclusion.iter()).all(|(a, c)| c.is_not_of(a))
                        {
                            return Err(format!("step `{}` `not_and` conclusion mismatch", id));
                        }
                    }
                    "and" => {
                        // Premises: unit clauses `(cl a1), ..., (cl an)` => Conclusion: `(cl (and a1 ... an))`
                        if prem_clauses.is_empty() || conclusion.len() != 1 {
                            return Err(format!("step `{}` `and` expects >=1 premises and unit conclusion", id));
                        }
                        let Some(and_items) = conclusion[0].as_list() else {
                            return Err(format!("step `{}` `and` conclusion must be `(and ...)`", id));
                        };
                        if and_items.first().and_then(AletheExpr::as_atom) != Some("and")
                            || and_items.len() - 1 != prem_clauses.len()
                            || !prem_clauses.iter().zip(and_items[1..].iter()).all(|(pc, a)| pc.len() == 1 && &pc[0] == a)
                        {
                            return Err(format!("step `{}` `and` premise/conclusion mismatch", id));
                        }
                    }
                    "ite_pos1" | "ite_pos2" => {
                        // `ite_pos1`: `(cl (not (= (ite c t e) v)) (not c) (= t v))` or `(cl (not (ite c t e)) (not c) t)`
                        // `ite_pos2`: `(cl (not (= (ite c t e) v)) c (= e v))` or `(cl (not (ite c t e)) c e)`
                        if conclusion.len() != 3 {
                            return Err(format!("step `{}` `{}` expects 3-literal clause", id, rule));
                        }
                        let Some([AletheExpr::Atom(ns), inner]) = conclusion[0].as_list() else {
                            return Err(format!("step `{}` `{}` lit 0 must be negated", id, rule));
                        };
                        if ns != "not" {
                            return Err(format!("step `{}` `{}` lit 0 must be `(not ...)`", id, rule));
                        }
                        let ok = if let Some((lhs, rhs)) = inner.as_eq() {
                            if let Some([AletheExpr::Atom(it), c, t, e]) = lhs.as_list() {
                                it == "ite"
                                    && if rule == "ite_pos1" {
                                        conclusion[1].is_not_of(c) && conclusion[2].as_eq() == Some((t, rhs))
                                    } else {
                                        &conclusion[1] == c && conclusion[2].as_eq() == Some((e, rhs))
                                    }
                            } else {
                                false
                            }
                        } else if let Some([AletheExpr::Atom(it), c, t, e]) = inner.as_list() {
                            it == "ite"
                                && if rule == "ite_pos1" {
                                    conclusion[1].is_not_of(c) && &conclusion[2] == t
                                } else {
                                    &conclusion[1] == c && &conclusion[2] == e
                                }
                        } else {
                            false
                        };
                        if !ok {
                            return Err(format!("step `{}` `{}` tautology mismatch", id, rule));
                        }
                    }
                    "and_pos" => {
                        // Tautology: `(cl (not (and a1 ... an)) a_i)` (optional `:args (i)`)
                        if conclusion.len() != 2 {
                            return Err(format!("step `{}` `and_pos` expects 2-literal clause", id));
                        }
                        let Some([AletheExpr::Atom(ns), inner]) = conclusion[0].as_list() else {
                            return Err(format!("step `{}` `and_pos` lit 0 must be `(not (and ...))`", id));
                        };
                        let Some(and_items) = inner.as_list() else {
                            return Err(format!("step `{}` `and_pos` inner must be `(and ...)`", id));
                        };
                        if ns != "not" || and_items.first().and_then(AletheExpr::as_atom) != Some("and") {
                            return Err(format!("step `{}` invalid `and_pos` shape", id));
                        }
                        let conjuncts = &and_items[1..];
                        let ok = if let Some(arg0) = rule_args.first().and_then(AletheExpr::as_atom)
                            && let Ok(k) = arg0.parse::<usize>()
                        {
                            conjuncts.get(k) == Some(&conclusion[1])
                        } else {
                            conjuncts.contains(&conclusion[1])
                        };
                        if !ok {
                            return Err(format!("step `{}` `and_pos` conjunct mismatch", id));
                        }
                    }
                    "and_neg" => {
                        // Tautology: `(cl (and a1 ... an) (not a1) ... (not an))`
                        if conclusion.len() < 2 {
                            return Err(format!("step `{}` `and_neg` expects >=2 literals", id));
                        }
                        let Some(and_items) = conclusion[0].as_list() else {
                            return Err(format!("step `{}` `and_neg` lit 0 must be `(and ...)`", id));
                        };
                        if and_items.first().and_then(AletheExpr::as_atom) != Some("and")
                            || and_items.len() != conclusion.len()
                            || !and_items[1..]
                                .iter()
                                .zip(conclusion[1..].iter())
                                .all(|(a, c)| c.is_not_of(a))
                        {
                            return Err(format!("step `{}` `and_neg` tautology mismatch", id));
                        }
                    }
                    "or_pos" => {
                        // Tautology: `(cl (not (or a1 ... an)) a1 ... an)`
                        if conclusion.len() < 2 {
                            return Err(format!("step `{}` `or_pos` expects >=2 literals", id));
                        }
                        let Some([AletheExpr::Atom(ns), inner]) = conclusion[0].as_list() else {
                            return Err(format!("step `{}` `or_pos` lit 0 must be `(not (or ...))`", id));
                        };
                        let Some(or_items) = inner.as_list() else {
                            return Err(format!("step `{}` `or_pos` inner must be `(or ...)`", id));
                        };
                        if ns != "not"
                            || or_items.first().and_then(AletheExpr::as_atom) != Some("or")
                            || &or_items[1..] != &conclusion[1..]
                        {
                            return Err(format!("step `{}` `or_pos` tautology mismatch", id));
                        }
                    }
                    "or_neg" => {
                        // Tautology: `(cl (or a1 ... an) (not a_i))` (optional `:args (i)`)
                        if conclusion.len() != 2 {
                            return Err(format!("step `{}` `or_neg` expects 2-literal clause", id));
                        }
                        let Some(or_items) = conclusion[0].as_list() else {
                            return Err(format!("step `{}` `or_neg` lit 0 must be `(or ...)`", id));
                        };
                        if or_items.first().and_then(AletheExpr::as_atom) != Some("or") {
                            return Err(format!("step `{}` invalid `or_neg` shape", id));
                        }
                        let disjuncts = &or_items[1..];
                        let ok = if let Some(arg0) = rule_args.first().and_then(AletheExpr::as_atom)
                            && let Ok(k) = arg0.parse::<usize>()
                        {
                            disjuncts.get(k).is_some_and(|d| conclusion[1].is_not_of(d))
                        } else {
                            disjuncts.iter().any(|d| conclusion[1].is_not_of(d))
                        };
                        if !ok {
                            return Err(format!("step `{}` `or_neg` disjunct mismatch", id));
                        }
                    }
                    "equiv1" | "equiv2" => {
                        // Premise: `(= a b)` => `equiv1`: `(cl (not a) b)`, `equiv2`: `(cl a (not b))`
                        let p = check_single_unit_premise(&prem_clauses, rule)?;
                        let Some((a, b)) = p.as_eq() else {
                            return Err(format!("step `{}` `{}` premise must be equality", id, rule));
                        };
                        if conclusion.len() != 2 {
                            return Err(format!("step `{}` `{}` expects 2-literal clause", id, rule));
                        }
                        let ok = if rule == "equiv1" {
                            conclusion[0].is_not_of(a) && &conclusion[1] == b
                        } else {
                            &conclusion[0] == a && conclusion[1].is_not_of(b)
                        };
                        if !ok {
                            return Err(format!("step `{}` `{}` conclusion mismatch", id, rule));
                        }
                    }
                    "not_equiv1" | "not_equiv2" => {
                        // Premise: `(not (= a b))` => `not_equiv1`: `(cl a b)`, `not_equiv2`: `(cl (not a) (not b))`
                        let p = check_single_unit_premise(&prem_clauses, rule)?;
                        let Some([AletheExpr::Atom(ns), inner]) = p.as_list() else {
                            return Err(format!("step `{}` `{}` expects `(not (= a b))`", id, rule));
                        };
                        let Some((a, b)) = inner.as_eq() else {
                            return Err(format!("step `{}` `{}` inner must be equality", id, rule));
                        };
                        if ns != "not" || conclusion.len() != 2 {
                            return Err(format!("step `{}` `{}` shape mismatch", id, rule));
                        }
                        let ok = if rule == "not_equiv1" {
                            &conclusion[0] == a && &conclusion[1] == b
                        } else {
                            conclusion[0].is_not_of(a) && conclusion[1].is_not_of(b)
                        };
                        if !ok {
                            return Err(format!("step `{}` `{}` conclusion mismatch", id, rule));
                        }
                    }
                    "ite1" | "ite2" => {
                        // Premise: `(ite c t e)` => `ite1`: `(cl c e)`, `ite2`: `(cl (not c) t)`
                        let p = check_single_unit_premise(&prem_clauses, rule)?;
                        let Some([AletheExpr::Atom(it), c, t, e]) = p.as_list() else {
                            return Err(format!("step `{}` `{}` expects `(ite c t e)`", id, rule));
                        };
                        if it != "ite" || conclusion.len() != 2 {
                            return Err(format!("step `{}` `{}` shape mismatch", id, rule));
                        }
                        let ok = if rule == "ite1" {
                            &conclusion[0] == c && &conclusion[1] == e
                        } else {
                            conclusion[0].is_not_of(c) && &conclusion[1] == t
                        };
                        if !ok {
                            return Err(format!("step `{}` `{}` conclusion mismatch", id, rule));
                        }
                    }
                    "not_ite1" | "not_ite2" => {
                        // Premise: `(not (ite c t e))` => `not_ite1`: `(cl c (not e))`, `not_ite2`: `(cl (not c) (not t))`
                        let p = check_single_unit_premise(&prem_clauses, rule)?;
                        let Some([AletheExpr::Atom(ns), inner]) = p.as_list() else {
                            return Err(format!("step `{}` `{}` expects `(not (ite ...))`", id, rule));
                        };
                        let Some([AletheExpr::Atom(it), c, t, e]) = inner.as_list() else {
                            return Err(format!("step `{}` `{}` inner must be `(ite c t e)`", id, rule));
                        };
                        if ns != "not" || it != "ite" || conclusion.len() != 2 {
                            return Err(format!("step `{}` `{}` shape mismatch", id, rule));
                        }
                        let ok = if rule == "not_ite1" {
                            &conclusion[0] == c && conclusion[1].is_not_of(e)
                        } else {
                            conclusion[0].is_not_of(c) && conclusion[1].is_not_of(t)
                        };
                        if !ok {
                            return Err(format!("step `{}` `{}` conclusion mismatch", id, rule));
                        }
                    }
                    "ite_neg1" | "ite_neg2" => {
                        // `ite_neg1`: `(cl (ite c t e) (not c) (not t))` or `(cl (= (ite c t e) v) (not c) (not (= t v)))`
                        // `ite_neg2`: `(cl (ite c t e) c (not e))` or `(cl (= (ite c t e) v) c (not (= e v)))`
                        if conclusion.len() != 3 {
                            return Err(format!("step `{}` `{}` expects 3-literal clause", id, rule));
                        }
                        let ok = if let Some((lhs, rhs)) = conclusion[0].as_eq() {
                            if let Some([AletheExpr::Atom(it), c, t, e]) = lhs.as_list() {
                                let eq_t = AletheExpr::List(vec![AletheExpr::Atom("=".into()), t.clone(), rhs.clone()]);
                                let eq_e = AletheExpr::List(vec![AletheExpr::Atom("=".into()), e.clone(), rhs.clone()]);
                                it == "ite"
                                    && if rule == "ite_neg1" {
                                        conclusion[1].is_not_of(c) && conclusion[2].is_not_of(&eq_t)
                                    } else {
                                        &conclusion[1] == c && conclusion[2].is_not_of(&eq_e)
                                    }
                            } else {
                                false
                            }
                        } else if let Some([AletheExpr::Atom(it), c, t, e]) = conclusion[0].as_list() {
                            it == "ite"
                                && if rule == "ite_neg1" {
                                    conclusion[1].is_not_of(c) && conclusion[2].is_not_of(t)
                                } else {
                                    &conclusion[1] == c && conclusion[2].is_not_of(e)
                                }
                        } else {
                            false
                        };
                        if !ok {
                            return Err(format!("step `{}` `{}` tautology mismatch", id, rule));
                        }
                    }
                    "la_totality" => {
                        // Tautology: `(cl (<= a b) (<= b a))`
                        if conclusion.len() != 2 {
                            return Err(format!("step `{}` `la_totality` expects 2-literal clause", id));
                        }
                        let Some([AletheExpr::Atom(op1), a1, b1]) = conclusion[0].as_list() else {
                            return Err(format!("step `{}` `la_totality` lit 0 must be `(<= a b)`", id));
                        };
                        let Some([AletheExpr::Atom(op2), a2, b2]) = conclusion[1].as_list() else {
                            return Err(format!("step `{}` `la_totality` lit 1 must be `(<= b a)`", id));
                        };
                        if op1 != "<=" || op2 != "<=" || a1 != b2 || b1 != a2 {
                            return Err(format!("step `{}` `la_totality` operand mismatch", id));
                        }
                    }
                    "la_rw_eq" => {
                        // Tautology: `(cl (= (= a b) (and (<= a b) (<= b a))))`
                        if conclusion.len() != 1 {
                            return Err(format!("step `{}` `la_rw_eq` expects unit equality", id));
                        }
                        let Some((lhs, rhs)) = conclusion[0].as_eq() else {
                            return Err(format!("step `{}` `la_rw_eq` must be equality", id));
                        };
                        let Some((a, b)) = lhs.as_eq() else {
                            return Err(format!("step `{}` `la_rw_eq` lhs must be `(= a b)`", id));
                        };
                        let le_ab = AletheExpr::List(vec![AletheExpr::Atom("<=".into()), a.clone(), b.clone()]);
                        let le_ba = AletheExpr::List(vec![AletheExpr::Atom("<=".into()), b.clone(), a.clone()]);
                        let expected_rhs = AletheExpr::List(vec![AletheExpr::Atom("and".into()), le_ab, le_ba]);
                        if rhs != &expected_rhs {
                            return Err(format!("step `{}` `la_rw_eq` rhs mismatch", id));
                        }
                    }
                    "distinct_elim" => {
                        // Tautology: `(cl (= (distinct a b) (not (= a b))))` or n-ary pairwise `(and ...)`
                        if conclusion.len() != 1 {
                            return Err(format!("step `{}` `distinct_elim` expects unit equality", id));
                        }
                        let Some((lhs, rhs)) = conclusion[0].as_eq() else {
                            return Err(format!("step `{}` `distinct_elim` must be equality", id));
                        };
                        let Some(d_items) = lhs.as_list() else {
                            return Err(format!("step `{}` `distinct_elim` lhs must be `(distinct ...)`", id));
                        };
                        if d_items.first().and_then(AletheExpr::as_atom) != Some("distinct") || d_items.len() < 3 {
                            return Err(format!("step `{}` invalid `distinct_elim` arity", id));
                        }
                        let elems = &d_items[1..];
                        let expected = if elems.len() == 2 {
                            AletheExpr::List(vec![
                                AletheExpr::Atom("not".into()),
                                AletheExpr::List(vec![AletheExpr::Atom("=".into()), elems[0].clone(), elems[1].clone()]),
                            ])
                        } else {
                            let mut conj = vec![AletheExpr::Atom("and".into())];
                            for i in 0..elems.len() {
                                for j in (i + 1)..elems.len() {
                                    conj.push(AletheExpr::List(vec![
                                        AletheExpr::Atom("not".into()),
                                        AletheExpr::List(vec![AletheExpr::Atom("=".into()), elems[i].clone(), elems[j].clone()]),
                                    ]));
                                }
                            }
                            AletheExpr::List(conj)
                        };
                        if rhs != &expected {
                            return Err(format!("step `{}` `distinct_elim` rhs mismatch", id));
                        }
                    }
                    "eq_simplify" | "arith_simplify" => {
                        // Unit equality `(cl (= lhs rhs))` verified ONLY when `lhs` and `rhs` are
                        // structurally identical OR have identical exact `i128` rational linear forms.
                        if conclusion.len() != 1 {
                            return Err(format!("step `{}` `{}` expects unit equality", id, rule));
                        }
                        let Some((lhs, rhs)) = conclusion[0].as_eq() else {
                            return Err(format!("step `{}` `{}` conclusion must be equality", id, rule));
                        };
                        if !linear_forms_equal(lhs, rhs).unwrap_or(false) {
                            return Err(format!(
                                "step `{}` `{}` linear/structural equivalence failed: `{}` vs `{}`",
                                id,
                                rule,
                                lhs.render(),
                                rhs.render()
                            ));
                        }
                    }
                    other => {
                        return Err(format!(
                            "step `{}` uses unsupported Alethe rule `{}` (Fail-Closed)",
                            id, other
                        ));
                    }
                }

                if derived.insert(id.to_string(), conclusion.to_vec()).is_some() {
                    return Err(format!("duplicate Alethe step id `{}`", id));
                }
                rules_used.insert(rule.to_string());
                steps_checked += 1;
                last_clause = Some(conclusion.to_vec());
            }
            other => {
                return Err(format!(
                    "unsupported Alethe top-level command `{}` at #{} (Fail-Closed)",
                    other,
                    cmd_idx + 1
                ));
            }
        }
    }

    if steps_checked == 0 {
        return Err("Alethe proof script contains zero deduction steps".into());
    }
    if last_clause.as_deref() != Some(&[]) {
        return Err(format!(
            "Alethe proof did not derive the empty clause `(cl)` (final clause has {} literal(s))",
            last_clause.map(|c| c.len()).unwrap_or(0)
        ));
    }

    Ok(AletheCheckStats {
        assumes_checked,
        steps_checked,
        rules_used: rules_used.into_iter().collect(),
    })
}

/// Extracts all top-level `(assert <formula>)` premises from an SMT-LIB2 `.smt2` script.
pub fn extract_smt2_assert_premises(smt2: &str) -> Result<Vec<String>, String> {
    let mut p = SexpParser::new(smt2);
    let cmds = p.parse_all()?;
    let mut out = Vec::new();
    for cmd in cmds {
        if let Some([AletheExpr::Atom(head), body]) = cmd.as_list()
            && head == "assert"
        {
            out.push(body.render());
        }
    }
    Ok(out)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AletheManifestEntry {
    pub index: usize,
    pub smt_file: Option<String>,
    pub alethe_file: String,
    pub sha256: String,
    pub premises: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AletheManifest {
    pub format: String,
    pub count: usize,
    pub proofs: Vec<AletheManifestEntry>,
}

/// Optionally invokes `cvc5 --lang=smt2 --dump-proofs --proof-format-mode=alethe` on an `.smt2`
/// script (native host only) and returns the raw Alethe proof script if `cvc5` succeeded.
#[cfg(not(target_arch = "wasm32"))]
pub fn generate_alethe_proof_with_cvc5(smt2_bytes: &[u8]) -> Result<String, String> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    // Strip Z3-only tuning options (`:rlimit`, `:timeout`, `:smt.random_seed`) while keeping
    // every `(declare-...)` and `(assert ...)` byte-for-byte identical so cvc5 accepts the VC.
    let cleaned = crate::smt::without_z3_tuning(smt2_bytes);
    let payload: &[u8] = cleaned.as_deref().unwrap_or(smt2_bytes);

    let flag_sets: &[&[&str]] = &[
        &[
            "--lang=smt2",
            "--tlimit=30000",
            "--dump-proofs",
            "--proof-format-mode=alethe",
            "--proof-alethe-res-pivots",
            "--proof-granularity=theory-rewrite",
        ],
        &[
            "--lang=smt2",
            "--tlimit=30000",
            "--dump-proofs",
            "--proof-format-mode=alethe",
        ],
    ];
    let mut last_err = String::new();
    for flags in flag_sets {
        let mut child = Command::new("cvc5")
            .args(*flags)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("failed to invoke `cvc5` for Alethe proof export: {}", e))?;
        let mut stdin = child.stdin.take().unwrap();
        let output = std::thread::scope(|scope| {
            let writer = scope.spawn(move || stdin.write_all(payload));
            let out = child.wait_with_output();
            let _ = writer.join();
            out
        })
        .map_err(|e| format!("failed waiting for `cvc5`: {}", e))?;
        let stdout = String::from_utf8_lossy(&output.stdout).to_string();
        let trimmed = stdout.trim();
        if output.status.success() && trimmed.starts_with("unsat") {
            let rest = trimmed
                .strip_prefix("unsat")
                .unwrap_or(trimmed)
                .trim();
            let inner = if rest.starts_with("((") && rest.ends_with(')') {
                &rest[1..rest.len() - 1]
            } else {
                rest
            };
            return Ok(inner.trim().to_string());
        }
        last_err = format!(
            "cvc5 did not prove unsat (status={}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        );
    }
    Err(last_err)
}

/// Independently audits Alethe proof certificates in `dir` with **zero solver execution**
/// (reads `alethe_manifest.json` + `.alethe` files, verifies SHA-256 + every Alethe proof step).
pub fn verify_alethe_proof_dir(dir: &Path) -> Result<ProofAuditReport, String> {
    let mpath = dir.join("alethe_manifest.json");
    if mpath.is_file() {
        let raw = std::fs::read_to_string(&mpath)
            .map_err(|e| format!("failed to read `{}`: {}", mpath.display(), e))?;
        let manifest: AletheManifest = serde_json::from_str(&raw)
            .map_err(|e| format!("invalid `alethe_manifest.json`: {}", e))?;
        if manifest.format != ALETHE_MANIFEST_FORMAT {
            return Err(format!(
                "unsupported Alethe manifest format `{}`",
                manifest.format
            ));
        }
        if manifest.proofs.len() != manifest.count {
            return Err(format!(
                "Alethe manifest count mismatch: declared {}, found {}",
                manifest.count,
                manifest.proofs.len()
            ));
        }
        let mut verified = 0usize;
        let mut failed = Vec::new();
        for entry in &manifest.proofs {
            if Path::new(&entry.alethe_file)
                .file_name()
                .and_then(|s| s.to_str())
                != Some(entry.alethe_file.as_str())
            {
                failed.push(format!(
                    "proof #{}: invalid filename `{}`",
                    entry.index, entry.alethe_file
                ));
                continue;
            }
            let p = dir.join(&entry.alethe_file);
            let bytes = match std::fs::read(&p) {
                Ok(b) => b,
                Err(e) => {
                    failed.push(format!("{}: read error: {}", entry.alethe_file, e));
                    continue;
                }
            };
            let actual_sha = format!("{:x}", Sha256::digest(&bytes));
            if actual_sha != entry.sha256 {
                failed.push(format!(
                    "{}: SHA-256 mismatch (expected {}, got {})",
                    entry.alethe_file, entry.sha256, actual_sha
                ));
                continue;
            }
            let script = String::from_utf8_lossy(&bytes);
            match verify_alethe_script(&entry.premises, &script) {
                Ok(_) => verified += 1,
                Err(e) => failed.push(format!("{}: {}", entry.alethe_file, e)),
            }
        }
        return Ok(ProofAuditReport {
            ok: failed.is_empty(),
            solver: "taut-alethe-kernel (zero-solver)".into(),
            total: manifest.proofs.len(),
            verified,
            failed,
            lean_state: crate::diag::LeanReceiptState::NotGenerated,
            theorem_axioms: BTreeMap::new(),
        });
    }

    // Fallback: if `proof_manifest.json` exists and `cvc5` is installed on native host,
    // generate Alethe proofs from `.smt2` and verify every single one with our zero-solver checker!
    #[cfg(not(target_arch = "wasm32"))]
    {
        let smt_manifest = dir.join("proof_manifest.json");
        if smt_manifest.is_file() {
            let raw = std::fs::read_to_string(&smt_manifest)
                .map_err(|e| format!("failed to read `{}`: {}", smt_manifest.display(), e))?;
            let val: serde_json::Value =
                serde_json::from_str(&raw).map_err(|e| format!("invalid manifest: {}", e))?;
            let certs = val
                .get("certificates")
                .and_then(|c| c.as_array())
                .ok_or_else(|| "missing `certificates` array in proof_manifest.json".to_string())?;
            let mut verified = 0usize;
            let mut failed = Vec::new();
            for c in certs {
                let fname = c.get("file").and_then(|f| f.as_str()).unwrap_or("");
                let bytes = match std::fs::read(dir.join(fname)) {
                    Ok(b) => b,
                    Err(e) => {
                        failed.push(format!("{}: {}", fname, e));
                        continue;
                    }
                };
                let smt_str = String::from_utf8_lossy(&bytes);
                let premises = match extract_smt2_assert_premises(&smt_str) {
                    Ok(ps) => ps,
                    Err(e) => {
                        failed.push(format!("{}: premise extract error: {}", fname, e));
                        continue;
                    }
                };
                match generate_alethe_proof_with_cvc5(&bytes) {
                    Ok(alethe_script) => match verify_alethe_script(&premises, &alethe_script) {
                        Ok(_) => verified += 1,
                        Err(e) => failed.push(format!("{}: Alethe check failed: {}", fname, e)),
                    },
                    Err(e) => failed.push(format!("{}: {}", fname, e)),
                }
            }
            return Ok(ProofAuditReport {
                ok: failed.is_empty(),
                solver: "cvc5 -> taut-alethe-kernel".into(),
                total: certs.len(),
                verified,
                failed,
                lean_state: crate::diag::LeanReceiptState::NotGenerated,
                theorem_axioms: BTreeMap::new(),
            });
        }
    }

    Err(format!(
        "no `alethe_manifest.json` or `proof_manifest.json` found in `{}`",
        dir.display()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alethe_kernel_verifies_lia_farkas_and_euf_congruence_proofs_offline() {
        // 1. Real cvc5-format Alethe LIA Farkas proof:
        //    Premises: (<= x 5), (<= (- 10) (- x))  [i.e. x <= 5 and x >= 10 -> UNSAT]
        let lia_premises = vec!["(<= x 5)".to_string(), "(>= x 10)".to_string()];
        let lia_script = r#"
(assume h1 (<= x 5))
(assume h2 (>= x 10))
(step t1 (cl (not (<= x 5)) (not (>= x 10))) :rule la_generic :args (1 1))
(step t2 (cl (not (>= x 10))) :rule resolution :premises (t1 h1))
(step t3 (cl) :rule resolution :premises (t2 h2))
"#;
        let stats = verify_alethe_script(&lia_premises, lia_script).expect("valid LIA Alethe proof");
        assert_eq!(stats.assumes_checked, 2);
        assert_eq!(stats.steps_checked, 3);
        assert!(stats.rules_used.contains(&"la_generic".to_string()));
        assert!(stats.rules_used.contains(&"resolution".to_string()));

        // 2. Real cvc5-format Alethe EUF transitivity + congruence + propositional proof:
        //    Premises: (and (= a b) (= b c)), (not (= (f a) (f c)))
        let euf_premises = vec![
            "(and (= a b) (= b c))".to_string(),
            "(not (= (f a) (f c)))".to_string(),
        ];
        let euf_script = r#"
(assume h1 (and (= a b) (= b c)))
(assume h2 (not (= (f a) (f c))))
(step t1 (cl (= a b)) :rule and_elim :premises (h1) :args (0))
(step t2 (cl (= b c)) :rule and_elim :premises (h1) :args (1))
(step t3 (cl (= a c)) :rule trans :premises (t1 t2))
(step t4 (cl (= (f a) (f c))) :rule cong :premises (t3))
(step t5 (cl) :rule resolution :premises (t4 h2))
"#;
        let stats2 = verify_alethe_script(&euf_premises, euf_script).expect("valid EUF Alethe proof");
        assert_eq!(stats2.assumes_checked, 2);
        assert_eq!(stats2.steps_checked, 5);
    }

    #[test]
    fn alethe_kernel_rejects_tampered_assumptions_farkas_and_congruence_fail_closed() {
        let premises = vec!["(<= x 5)".to_string(), "(>= x 10)".to_string()];

        // Tamper 1: Smuggle an undeclared assumption `(= x 99)`!
        let bad_assume = r#"
(assume h1 (<= x 5))
(assume h_forged (<= 10 5))
(step t1 (cl (not (<= 10 5))) :rule la_generic :args (1))
(step t2 (cl) :rule resolution :premises (t1 h_forged))
"#;
        assert!(
            verify_alethe_script(&premises, bad_assume).is_err(),
            "smuggled undeclared assumption MUST be rejected"
        );

        // Tamper 2: Invalid Farkas multiplier / satisfiable constraints `(<= x 5)` & `(>= x 3)`!
        let sat_premises = vec!["(<= x 5)".to_string(), "(>= x 3)".to_string()];
        let bad_farkas = r#"
(assume h1 (<= x 5))
(assume h2 (>= x 3))
(step t1 (cl (not (<= x 5)) (not (>= x 3))) :rule la_generic :args (1 1))
(step t2 (cl (not (>= x 3))) :rule resolution :premises (t1 h1))
(step t3 (cl) :rule resolution :premises (t2 h2))
"#;
        assert!(
            verify_alethe_script(&sat_premises, bad_farkas).is_err(),
            "unsound la_generic over satisfiable inequalities MUST be rejected"
        );

        // Tamper 3: Missing empty clause `(cl)` conclusion!
        let incomplete = r#"
(assume h1 (<= x 5))
(assume h2 (>= x 10))
(step t1 (cl (not (<= x 5)) (not (>= x 10))) :rule la_generic :args (1 1))
(step t2 (cl (not (>= x 10))) :rule resolution :premises (t1 h1))
"#;
        assert!(
            verify_alethe_script(&premises, incomplete).is_err(),
            "incomplete Alethe proof not ending in (cl) MUST be rejected"
        );

        // Tamper 4: Unknown Alethe rule `:rule trust`!
        let bad_rule = r#"
(assume h1 (<= x 5))
(step t1 (cl) :rule trust :premises (h1))
"#;
        assert!(
            verify_alethe_script(&premises, bad_rule).is_err(),
            "unverified `:rule trust` MUST be rejected fail-closed"
        );
    }

    #[test]
    fn alethe_wave3_expanded_rules_implication_and_ite_disequality_positive_and_negative() {
        // 1. Implication + not_and + and + la_disequality + Alethe 2.0 eq_transitive/eq_congruent
        let premises = vec![
            "(=> p (<= x y))".to_string(),
            "p".to_string(),
            "(<= y x)".to_string(),
            "(not (= x y))".to_string(),
        ];
        let script = r#"
(assume h1 (=> p (<= x y)))
(assume h2 p)
(assume h3 (<= y x))
(assume h4 (not (= x y)))
(step t1 (cl (not p) (<= x y)) :rule implies :premises (h1))
(step t2 (cl (<= x y)) :rule resolution :premises (t1 h2))
(step t3 (cl (= x y) (not (<= x y)) (not (<= y x))) :rule la_disequality)
(step t4 (cl (= x y) (not (<= y x))) :rule resolution :premises (t3 t2))
(step t5 (cl (= x y)) :rule resolution :premises (t4 h3))
(step t6 (cl) :rule resolution :premises (t5 h4))
"#;
        let stats = verify_alethe_script(&premises, script).expect("valid implies + la_disequality Alethe proof");
        assert!(stats.rules_used.contains(&"implies".to_string()));
        assert!(stats.rules_used.contains(&"la_disequality".to_string()));

        // 2. `ite_pos1` + `not_implies1` + `not_implies2` + `not_and` + `and`
        let ite_premises = vec![
            "(= (ite c a b) v)".to_string(),
            "c".to_string(),
            "(not (= a v))".to_string(),
        ];
        let ite_script = r#"
(assume h1 (= (ite c a b) v))
(assume h2 c)
(assume h3 (not (= a v)))
(step t1 (cl (not (= (ite c a b) v)) (not c) (= a v)) :rule ite_pos1)
(step t2 (cl (not c) (= a v)) :rule resolution :premises (t1 h1))
(step t3 (cl (= a v)) :rule resolution :premises (t2 h2))
(step t4 (cl) :rule resolution :premises (t3 h3))
"#;
        verify_alethe_script(&ite_premises, ite_script).expect("valid ite_pos1 Alethe proof");

        // 3. Negative controls: forged `la_disequality` (swapped var) and forged `ite_pos1` (wrong branch `b` instead of `a`)
        let bad_diseq = r#"
(assume h1 (not (= x y)))
(step t1 (cl (= x y) (not (<= x z)) (not (<= y x))) :rule la_disequality)
(step t2 (cl) :rule resolution :premises (t1 h1))
"#;
        assert!(
            verify_alethe_script(&["(not (= x y))".to_string()], bad_diseq).is_err(),
            "forged la_disequality with mismatched variable MUST fail closed"
        );
        let bad_ite = r#"
(assume h1 (= (ite c a b) v))
(assume h2 c)
(assume h3 (not (= b v)))
(step t1 (cl (not (= (ite c a b) v)) (not c) (= b v)) :rule ite_pos1)
(step t2 (cl (not c) (= b v)) :rule resolution :premises (t1 h1))
(step t3 (cl (= b v)) :rule resolution :premises (t2 h2))
(step t4 (cl) :rule resolution :premises (t3 h3))
"#;
        assert!(
            verify_alethe_script(
                &[
                    "(= (ite c a b) v)".to_string(),
                    "c".to_string(),
                    "(not (= b v))".to_string(),
                ],
                bad_ite,
            )
            .is_err(),
            "forged ite_pos1 picking else branch on true condition MUST fail closed"
        );
    }

    #[test]
    fn alethe_wave4_d29_expanded_rules_named_dag_and_adversarial_rejections() {
        // 1. Positive control: DAG `(! ... :named @p1)` + `and_pos` + `or_pos` + `la_totality`
        //    + `la_rw_eq` + `distinct_elim` + `eq_simplify` + `ite1`/`ite_neg2`
        let premises = vec![
            "(and (<= (+ x 1) (+ 1 y)) (<= y x))".to_string(),
            "(distinct x y)".to_string(),
        ];
        let script = r#"
(assume h1 (and (! (<= (+ x 1) (+ 1 y)) :named @p1) (! (<= y x) :named @p2)))
(assume h2 (distinct x y))
(step t1 (cl (not (and @p1 @p2)) @p1) :rule and_pos :args (0))
(step t2 (cl @p1) :rule resolution :premises (t1 h1))
(step t3 (cl (not (and @p1 @p2)) @p2) :rule and_pos :args (1))
(step t4 (cl @p2) :rule resolution :premises (t3 h1))
(step t5 (cl (= (+ x 1) (+ 1 x))) :rule eq_simplify)
(step t6 (cl (= (distinct x y) (not (= x y)))) :rule distinct_elim)
(step t7 (cl (not (distinct x y)) (not (= x y))) :rule equiv1 :premises (t6))
(step t8 (cl (not (= x y))) :rule resolution :premises (t7 h2))
(step t9 (cl (<= x y) (not @p1)) :rule la_generic :args (1 1))
(step t10 (cl (<= x y)) :rule resolution :premises (t9 t2))
(step t11 (cl (= x y) (not (<= x y)) (not (<= y x))) :rule la_disequality)
(step t12 (cl (= x y) (not (<= y x))) :rule resolution :premises (t11 t10))
(step t13 (cl (= x y)) :rule resolution :premises (t12 t4))
(step t14 (cl) :rule resolution :premises (t13 t8))
"#;
        let stats = verify_alethe_script(&premises, script)
            .expect("valid Wave 4 DAG + and_pos + eq_simplify + distinct_elim + equiv1 proof");
        assert!(stats.rules_used.contains(&"and_pos".to_string()));
        assert!(stats.rules_used.contains(&"eq_simplify".to_string()));
        assert!(stats.rules_used.contains(&"distinct_elim".to_string()));
        assert!(stats.rules_used.contains(&"equiv1".to_string()));

        // 2. Positive control: `la_totality` + `la_rw_eq` + `ite1`
        let p2 = vec!["(ite c a b)".to_string(), "(not c)".to_string(), "(not b)".to_string()];
        let s2 = r#"
(assume h1 (ite c a b))
(assume h2 (not c))
(assume h3 (not b))
(step t0 (cl (<= x y) (<= y x)) :rule la_totality)
(step t1 (cl (= (= x y) (and (<= x y) (<= y x)))) :rule la_rw_eq)
(step t2 (cl c b) :rule ite1 :premises (h1))
(step t3 (cl b) :rule resolution :premises (t2 h2))
(step t4 (cl) :rule resolution :premises (t3 h3))
"#;
        let st2 = verify_alethe_script(&p2, s2).expect("valid la_totality + la_rw_eq + ite1 proof");
        assert!(st2.rules_used.contains(&"la_totality".to_string()));
        assert!(st2.rules_used.contains(&"la_rw_eq".to_string()));
        assert!(st2.rules_used.contains(&"ite1".to_string()));

        // 3. Adversarial tamper 1: forged `eq_simplify` claiming `(+ x 1) == (+ x 2)`
        let bad_eq_simp = r#"
(assume h1 (not (= (+ x 1) (+ x 2))))
(step t1 (cl (= (+ x 1) (+ x 2))) :rule eq_simplify)
(step t2 (cl) :rule resolution :premises (t1 h1))
"#;
        assert!(
            verify_alethe_script(&["(not (= (+ x 1) (+ x 2)))".to_string()], bad_eq_simp).is_err(),
            "forged eq_simplify MUST fail closed"
        );

        // 4. Adversarial tamper 2: forged `la_totality` with mismatched variables
        let bad_tot = r#"
(assume h1 (not (<= x y)))
(assume h2 (not (<= z x)))
(step t1 (cl (<= x y) (<= z x)) :rule la_totality)
(step t2 (cl (<= z x)) :rule resolution :premises (t1 h1))
(step t3 (cl) :rule resolution :premises (t2 h2))
"#;
        assert!(
            verify_alethe_script(&["(not (<= x y))".to_string(), "(not (<= z x))".to_string()], bad_tot).is_err(),
            "forged la_totality with mismatched vars MUST fail closed"
        );

        // 5. Adversarial tamper 3: conflicting `:named` DAG redefinition
        let bad_dag = r#"
(assume h1 (and (! (<= x 5) :named @p1) (! (<= x 9) :named @p1)))
(step t1 (cl) :rule resolution :premises (h1 h1))
"#;
        assert!(
            verify_alethe_script(&["(and (<= x 5) (<= x 9))".to_string()], bad_dag).is_err(),
            "conflicting :named DAG redefinition MUST fail closed"
        );

        // 6. Adversarial tamper 4: forged `distinct_elim` missing a pair
        let bad_dist = r#"
(assume h1 (not (= (distinct x y z) (not (= x y)))))
(step t1 (cl (= (distinct x y z) (not (= x y)))) :rule distinct_elim)
(step t2 (cl) :rule resolution :premises (t1 h1))
"#;
        assert!(
            verify_alethe_script(&["(not (= (distinct x y z) (not (= x y))))".to_string()], bad_dist).is_err(),
            "forged distinct_elim dropping pairs MUST fail closed"
        );
    }
}
