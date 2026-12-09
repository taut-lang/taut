mod ctfe;
mod float;
mod rref;

pub use ctfe::CtfeVal;
pub use float::AffineFloat;
use float::FloatPrec;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use taut_syntax::*;

/// Closed integer interval [min, max] in mathematical integers (i128 to avoid overflow during analysis).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub min: i128,
    pub max: i128,
}

impl Interval {
    pub const FULL_I64: Interval = Interval {
        min: i64::MIN as i128,
        max: i64::MAX as i128,
    };

    pub fn exact(v: i128) -> Self {
        Self { min: v, max: v }
    }

    pub fn is_empty(&self) -> bool {
        self.min > self.max
    }

    pub fn intersect(self, other: Interval) -> Interval {
        Interval {
            min: self.min.max(other.min),
            max: self.max.min(other.max),
        }
    }

    pub fn join(self, other: Interval) -> Interval {
        Interval {
            min: self.min.min(other.min),
            max: self.max.max(other.max),
        }
    }

    pub fn fits_i64(&self) -> bool {
        self.min >= i64::MIN as i128 && self.max <= i64::MAX as i128
    }

    pub fn add(self, other: Interval) -> Interval {
        Interval {
            min: self.min.saturating_add(other.min),
            max: self.max.saturating_add(other.max),
        }
    }

    pub fn sub(self, other: Interval) -> Interval {
        Interval {
            min: self.min.saturating_sub(other.max),
            max: self.max.saturating_sub(other.min),
        }
    }

    pub fn mul(self, other: Interval) -> Interval {
        let products = [
            self.min.saturating_mul(other.min),
            self.min.saturating_mul(other.max),
            self.max.saturating_mul(other.min),
            self.max.saturating_mul(other.max),
        ];
        Interval {
            min: *products.iter().min().unwrap(),
            max: *products.iter().max().unwrap(),
        }
    }
}

/// Congruence domain: `x ≡ rem (mod modulus)`. `modulus == 1` means TOP (unknown).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Congruence {
    pub modulus: i128,
    pub rem: i128,
}

impl Congruence {
    pub const TOP: Congruence = Congruence { modulus: 1, rem: 0 };

    pub fn new(modulus: i128, rem: i128) -> Self {
        let m = modulus.abs().max(1);
        let r = rem.rem_euclid(m);
        Self { modulus: m, rem: r }
    }

    pub fn exact(v: i128) -> Self {
        Self {
            modulus: 0, // 0 denotes exact constant `rem`
            rem: v,
        }
    }

    pub fn gcd(mut a: i128, mut b: i128) -> i128 {
        a = a.abs();
        b = b.abs();
        while b != 0 {
            let t = a % b;
            a = b;
            b = t;
        }
        a
    }

    pub fn add(self, other: Congruence) -> Congruence {
        if self.modulus == 0 && other.modulus == 0 {
            return Congruence::exact(self.rem.saturating_add(other.rem));
        }
        let m = Self::gcd(self.modulus, other.modulus);
        if m == 0 {
            Congruence::TOP
        } else {
            Congruence::new(m, self.rem + other.rem)
        }
    }

    pub fn sub(self, other: Congruence) -> Congruence {
        if self.modulus == 0 && other.modulus == 0 {
            return Congruence::exact(self.rem.saturating_sub(other.rem));
        }
        let m = Self::gcd(self.modulus, other.modulus);
        if m == 0 {
            Congruence::TOP
        } else {
            Congruence::new(m, self.rem - other.rem)
        }
    }

    pub fn mul(self, other: Congruence) -> Congruence {
        if self.modulus == 0 && other.modulus == 0 {
            return Congruence::exact(self.rem.saturating_mul(other.rem));
        }
        if self.modulus == 0 {
            let c = self.rem;
            return Congruence::new((c.abs() * other.modulus).max(1), c * other.rem);
        }
        if other.modulus == 0 {
            let c = other.rem;
            return Congruence::new((c.abs() * self.modulus).max(1), c * self.rem);
        }
        let g = Self::gcd(
            Self::gcd(self.modulus * other.modulus, self.modulus * other.rem),
            other.modulus * self.rem,
        );
        if g == 0 {
            Congruence::TOP
        } else {
            Congruence::new(g, self.rem * other.rem)
        }
    }

    pub fn implies_mod_eq(self, m: i128, r: i128) -> Option<bool> {
        if m <= 0 {
            return None;
        }
        let target = r.rem_euclid(m);
        if self.modulus == 0 {
            return Some(self.rem.rem_euclid(m) == target);
        }
        if self.modulus % m == 0 {
            Some(self.rem.rem_euclid(m) == target)
        } else {
            None
        }
    }

    pub fn meet(self, other: Congruence) -> Congruence {
        if self.modulus == 0 {
            return self;
        }
        if other.modulus == 0 {
            return other;
        }
        if self.modulus >= other.modulus {
            self
        } else {
            other
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AbsInt {
    pub interval: Interval,
    pub cong: Congruence,
    pub non_zero: bool,
}

impl AbsInt {
    pub fn top() -> Self {
        Self {
            interval: Interval::FULL_I64,
            cong: Congruence::TOP,
            non_zero: false,
        }
    }

    pub fn exact(v: i128) -> Self {
        Self {
            interval: Interval::exact(v),
            cong: Congruence::exact(v),
            non_zero: v != 0,
        }
    }

    pub fn refine_interval(mut self, iv: Interval) -> Self {
        self.interval = self.interval.intersect(iv);
        if self.interval.min > 0 || self.interval.max < 0 {
            self.non_zero = true;
        }
        if self.interval.min == self.interval.max {
            self.cong = Congruence::exact(self.interval.min);
        }
        self
    }

    pub fn refine_cong(mut self, c: Congruence) -> Self {
        self.cong = self.cong.meet(c);
        if c.modulus > 1 && c.rem != 0 {
            self.non_zero = true;
        }
        self
    }

    pub fn join(self, other: Self) -> Self {
        let interval = self.interval.join(other.interval);
        let cong = if self.cong == other.cong {
            self.cong
        } else {
            Congruence::TOP
        };
        let non_zero = (self.non_zero && other.non_zero)
            || interval.min > 0
            || interval.max < 0;
        Self {
            interval,
            cong,
            non_zero,
        }
    }
}

/// Internal floating-point precision tag for strictly sound L0 float interval arithmetic
/// and NaN-aware comparison reasoning across `Float64`, `Float32`, `Float16`, and `BFloat16`.

pub fn key_matches_var(key: &str, name: &str) -> bool {
    if key == name {
        return true;
    }
    if let Some(rest) = key.strip_prefix(name) {
        if rest.starts_with('.') {
            return true;
        }
    }
    let name_flat = name.replace('.', "__");
    for pfx in ["__len__", "__arr__", "__set__"] {
        if let Some(after) = key.strip_prefix(pfx) {
            if after == name_flat
                || after
                    .strip_prefix(&name_flat)
                    .is_some_and(|rest| rest.starts_with("__"))
            {
                return true;
            }
        }
    }
    false
}

pub fn rename_key_var(key: &str, old_var: &str, new_var: &str) -> Option<String> {
    if key == old_var {
        return Some(new_var.to_string());
    }
    if let Some(rest) = key.strip_prefix(old_var) {
        if rest.starts_with('.') {
            return Some(format!("{}{}", new_var, rest));
        }
    }
    let old_flat = old_var.replace('.', "__");
    let new_flat = new_var.replace('.', "__");
    for pfx in ["__len__", "__arr__", "__set__"] {
        if let Some(after) = key.strip_prefix(pfx) {
            if after == old_flat {
                return Some(format!("{}{}", pfx, new_flat));
            }
            if let Some(rest) = after.strip_prefix(&old_flat) {
                if rest.starts_with("__") {
                    return Some(format!("{}{}{}", pfx, new_flat, rest));
                }
            }
        }
    }
    None
}

fn rename_proved_call_var(call_key: &str, old_var: &str, new_var: &str) -> Option<String> {
    let open = call_key.find('(')?;
    let close = call_key.rfind(')')?;
    if close <= open {
        return None;
    }
    let mut changed = false;
    let args: Vec<String> = call_key[open + 1..close]
        .split(',')
        .map(|arg| {
            let trimmed = arg.trim();
            if let Some(renamed) = rename_key_var(trimmed, old_var, new_var) {
                changed = true;
                renamed
            } else {
                trimmed.to_string()
            }
        })
        .collect();
    if changed {
        Some(format!("{}({})", &call_key[..open], args.join(",")))
    } else {
        None
    }
}

fn proved_call_mentions_var(call_key: &str, name: &str) -> bool {
    let Some(open) = call_key.find('(') else {
        return false;
    };
    let Some(close) = call_key.rfind(')') else {
        return false;
    };
    if close <= open {
        return false;
    }
    call_key[open + 1..close]
        .split(',')
        .any(|arg| key_matches_var(arg.trim(), name))
}

pub fn collect_pattern_bindings(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s, _) => {
            if s != "None" && s != "_" {
                out.insert(s.clone());
            }
        }
        Pattern::Variant { binding: Some(b), .. } => {
            if b != "_" {
                out.insert(b.clone());
            }
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pattern_bindings(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_bindings(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                out.insert(name.clone());
            }
            collect_pattern_bindings(pat, out);
        }
        _ => {}
    }
}

/// Abstract environment for L0 fast verification.
#[derive(Debug, Clone, Default)]
pub struct L0Env {
    pub ints: BTreeMap<String, AbsInt>,
    pub bools: BTreeMap<String, bool>,
    /// Closed floating-point interval `[min, max]` for fast L0 float refinement checking.
    pub floats: BTreeMap<String, (f64, f64)>,
    /// Float variables statically proved finite (non-NaN, non-Inf) via `is_finite(x)` or bounded intervals.
    pub finite_floats: BTreeSet<String>,
    /// Float variables statically proved strictly positive (`x > 0.0`) or strictly negative (`x < 0.0`).
    pub nonzero_floats: BTreeSet<String>,
    /// Known scalar float precision (`F64` / `F32` / `F16` / `BF16`) of variables and record fields.
    pub float_precisions: BTreeMap<String, ScalarKind>,
    /// Known-bits `(must_ones, possible_ones)` abstract domain for non-negative 64-bit integers
    /// (`actual & !possible_ones == 0` and `actual & must_ones == must_ones`), enabling zero-annotation
    /// L0 proofs of disjoint bitfield ORs (`(lhs & rhs) == 0`) and exact narrow-width `UInt32` fits.
    pub bit_masks: BTreeMap<String, (u64, u64)>,
    /// Symbolic bitfield pack provenance `packed_var -> (hi_expr, shift_k, lo_expr)` recording
    /// non-overlapping packs `(hi << k) | lo` where `0 <= lo < (1 << k)` and `0 <= (hi << k) <= i64::MAX`.
    /// Soundly invalidated in `remove_var_and_fields` whenever `packed_var`, `hi_expr`, or `lo_expr` changes.
    pub bit_pack_bindings: BTreeMap<String, (Expr, u32, Expr)>,
    /// Difference bounds `a - b <= c` stored as `(a, b) -> c`.
    pub diffs: BTreeMap<(String, String), i128>,
    /// Linear difference aliases `var == a - b + c` stored as `var -> (a, b, c)`
    /// (soundly invalidated in `remove_var_and_fields` whenever `var`, `a`, or `b` changes).
    pub diff_aliases: BTreeMap<String, (String, String, i128)>,
    /// Reduced Row Echelon Form (RREF) exact affine linear equalities `(pivot, row)` where
    /// `row[""] + sum_{k != ""} row[k] * val(k) == 0` and `row[pivot] > 0`.
    /// Discharges conservation laws (`avail + reserved == total`) & `old(...)` equalities 100% in L0!
    pub linear_eqs: Vec<(String, BTreeMap<String, i128>)>,
    /// Symbolic product lower bounds `var >= a * b` (used to prove 2D row-major `y * w + x < len(grid)` in L0!).
    pub product_lbs: BTreeMap<String, Vec<(String, String)>>,
    /// Element abstract integer intervals for refined `List[RefinedT]` / `[T; N]` bindings (`list_var -> AbsInt`).
    pub elem_ints: BTreeMap<String, AbsInt>,
    /// Flow-sensitively assumed pure predicate calls (e.g. `is_safe_rel_path(p)`).
    pub proved_calls: BTreeSet<String>,
    /// Pure function declarations available for bounded CTFE and ensures summaries (shared O(1) clone).
    pub pure_fns: Arc<BTreeMap<String, FnDecl>>,
    /// Overloaded pure function declarations (`name -> [overloads]`) for L0 CTFE & summaries (shared O(1) clone).
    pub pure_fn_overloads: Arc<BTreeMap<String, Vec<FnDecl>>>,
    /// Refined type alias predicates available for callee return-type summaries (shared O(1) clone).
    pub type_aliases: Arc<BTreeMap<String, TypeAliasDecl>>,
    /// Higher-order function parameter/local return types (`f -> RetTy`) for L0 refinement summaries.
    pub fn_var_ret_tys: BTreeMap<String, TypeExpr>,
    /// Functions explicitly revealed via `reveal(fn_name)` in the active proof scope,
    /// overriding `@verify.opaque` for L0 CTFE as well as SMT.
    pub revealed_fns: BTreeSet<String>,
    /// Functions in the current function's recursive / mutually-recursive call-graph SCC.
    /// L0 MUST NEVER assume `ensures` or refined return types for calls inside this set
    /// (soundness: recursive hypotheses may only be assumed after proving termination).
    pub rec_cycle_fns: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum L0Result {
    Proved,
    Disproved(String),
    Unknown,
}

impl L0Env {
    fn is_bool_type(&self, ty: &TypeExpr) -> bool {
        let mut cur = ty;
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = cur {
                if args.is_empty() && name == "Bool" {
                    return true;
                }
                if let Some(a) = self.type_aliases.get(name) {
                    cur = &a.base;
                    continue;
                }
            }
            break;
        }
        false
    }

    fn expr_is_bool_like(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Bool(_) => true,
            ExprKind::Ident(v) => self.bools.contains_key(v),
            ExprKind::Unary { op: UnOp::Not, .. } => true,
            ExprKind::Binary { op, .. } => matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or | BinOp::Implies
            ),
            _ => false,
        }
    }

    fn expr_is_float_like(&self, expr: &Expr, self_var: Option<&str>) -> bool {
        if self.expr_float_prec(expr, self_var).is_some() {
            return true;
        }
        match &expr.kind {
            ExprKind::Float(_) => true,
            ExprKind::Ident(v) => {
                let key = if v == "self" {
                    self_var.unwrap_or("self")
                } else {
                    v.as_str()
                };
                self.floats.contains_key(key)
                    || self.finite_floats.contains(key)
                    || self.float_precisions.contains_key(key)
            }
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => self.expr_is_float_like(inner, self_var),
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) =>
            {
                self.expr_is_float_like(left, self_var) || self.expr_is_float_like(right, self_var)
            }
            ExprKind::Cast { ty, .. } => self.resolve_base_scalar(ty).is_some_and(|k| k.is_float()),
            _ => false,
        }
    }

    pub fn resolve_pure_fn<'a>(
        &'a self,
        fname: &str,
        args: &[CallArg],
        self_var: Option<&str>,
    ) -> Option<&'a FnDecl> {
        if let Some(cands) = self.pure_fn_overloads.get(fname) {
            if cands.len() == 1 {
                return Some(&cands[0]);
            }
            let mut matched: Option<&FnDecl> = None;
            for c in cands {
                let Ok(slots) = resolve_call_args(&c.params, args, Span::default()) else {
                    continue;
                };
                let mut ok = true;
                for (p, s) in c.params.iter().zip(slots.iter()) {
                    if s.is_default {
                        continue;
                    }
                    let p_float = self.resolve_base_scalar(&p.ty).is_some_and(|k| k.is_float());
                    let p_int = self.resolve_base_scalar(&p.ty).is_some_and(|k| k.is_int());
                    let p_bool = self.is_bool_type(&p.ty);
                    let a_float = self.expr_is_float_like(&s.arg.value, self_var);
                    let a_bool = self.expr_is_bool_like(&s.arg.value);
                    let a_list = matches!(&s.arg.value.kind, ExprKind::List(_));
                    let a_str = matches!(&s.arg.value.kind, ExprKind::Str(_));
                    if p_float && (!a_float || a_bool || a_list || a_str) {
                        ok = false;
                        break;
                    }
                    if p_int && (a_float || a_bool || a_list || a_str) {
                        ok = false;
                        break;
                    }
                    if p_bool && !a_bool {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    if matched.is_some() {
                        return None;
                    }
                    matched = Some(c);
                }
            }
            return matched;
        }
        self.pure_fns.get(fname)
    }

    fn resolve_pure_fn_ctfe<'a>(&'a self, name: &str, vals: &[CtfeVal]) -> Option<&'a FnDecl> {
        let is_opaque_hidden = |f: &FnDecl| {
            f.attrs.iter().any(|a| {
                let n = a.name.as_str();
                n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
            }) && !self.revealed_fns.contains(&f.name)
        };
        if let Some(cands) = self.pure_fn_overloads.get(name) {
            let mut matched: Option<&FnDecl> = None;
            for f in cands {
                if !f.is_pure || f.params.len() != vals.len() {
                    continue;
                }
                let ok = f.params.iter().zip(vals.iter()).all(|(p, v)| match v {
                    CtfeVal::Int(_) => self.resolve_base_scalar(&p.ty).is_some_and(|k| k.is_int()),
                    CtfeVal::Bool(_) => self.is_bool_type(&p.ty),
                    CtfeVal::Unit => false,
                });
                if ok {
                    if matched.is_some() {
                        return None;
                    }
                    matched = Some(f);
                }
            }
            return matched.filter(|f| !is_opaque_hidden(f));
        }
        self.pure_fns.get(name).filter(|f| !is_opaque_hidden(f))
    }

    pub fn set_int(&mut self, name: impl Into<String>, val: AbsInt) {
        self.ints.insert(name.into(), val);
    }

    /// Soundly derives `(must_ones, possible_ones)` from a non-negative closed interval `[lo..=hi]`.
    pub fn interval_bit_mask(lo: u64, hi: u64) -> (u64, u64) {
        if lo > hi {
            return (0, u64::MAX);
        }
        let diff = lo ^ hi;
        let vary = if diff == 0 {
            0
        } else {
            u64::MAX >> diff.leading_zeros()
        };
        (lo & !vary, hi | vary)
    }

    /// Extracts a non-overlapping bitfield pack `(hi_expr, shift_k, lo_expr)` from either an inline
    /// `(hi << k) | lo` / `lo | (hi << k)` expression or a variable bound in `self.bit_pack_bindings`,
    /// verifying `1 <= k <= 62`, `0 <= lo < (1 << k)`, `hi >= 0`, and `(hi << k) <= i64::MAX`.
    pub fn extract_bit_pack(&self, expr: &Expr, self_var: Option<&str>) -> Option<(Expr, u32, Expr)> {
        if let Some(v) = expr_var_name(expr, self_var)
            && let Some(pack) = self.bit_pack_bindings.get(&v)
        {
            return Some(pack.clone());
        }
        if let ExprKind::Binary {
            op: BinOp::BitOr,
            left,
            right,
        } = &expr.kind
        {
            for (sh_side, lo_side) in [(left.as_ref(), right.as_ref()), (right.as_ref(), left.as_ref())] {
                if let ExprKind::Binary {
                    op: BinOp::Shl,
                    left: hi_expr,
                    right: shift_expr,
                } = &sh_side.kind
                {
                    let Some(k_i) = self.eval_const_int(shift_expr, self_var) else {
                        continue;
                    };
                    if !(1..=62).contains(&k_i) {
                        continue;
                    }
                    let k = k_i as u32;
                    let low_max = (1i128 << k) - 1;
                    let lo_iv = self.eval_abs_int(lo_side, self_var).interval;
                    if lo_iv.min < 0 || lo_iv.max > low_max {
                        continue;
                    }
                    let hi_iv = self.eval_abs_int(hi_expr, self_var).interval;
                    let max_hi = (i64::MAX as i128) >> k;
                    if hi_iv.min < 0 || hi_iv.max > max_hi {
                        continue;
                    }
                    return Some((hi_expr.as_ref().clone(), k, lo_side.clone()));
                }
            }
        }
        None
    }

    /// Simplifies invertible bitfield unpacks and in-range arithmetic sign-extensions in `L0Fast`:
    /// - `((a << k) | b) >> k` -> `a` (when `0 <= b < (1 << k)` and `0 <= a <= (i64::MAX >> k)`)
    /// - `((a << k) | b) & ((1 << k) - 1)` -> `b`
    /// - `(x << s) >> s` -> `x` (when `x` is already proved in `[-2^(64-s-1), 2^(64-s-1)-1]`)
    pub fn simplify_bit_unpack(&self, expr: &Expr, self_var: Option<&str>) -> Option<Expr> {
        let ExprKind::Binary { op, left, right } = &expr.kind else {
            return None;
        };
        match op {
            BinOp::Shr => {
                let k_i = self.eval_const_int(right, self_var)?;
                if !(1..=63).contains(&k_i) {
                    return None;
                }
                let k = k_i as u32;
                // Case 1: Sign-extension identity `(x << s) >> s == x` when `x` already fits in `w = 64 - s` signed bits.
                if let ExprKind::Binary {
                    op: BinOp::Shl,
                    left: inner_x,
                    right: shl_amt,
                } = &left.kind
                    && self.eval_const_int(shl_amt, self_var) == Some(k_i)
                {
                    let w = 64u32 - k;
                    let half = 1i128 << (w - 1);
                    let x_iv = self.eval_abs_int(inner_x, self_var).interval;
                    if x_iv.min >= -half && x_iv.max <= half - 1 {
                        return Some(inner_x.as_ref().clone());
                    }
                }
                // Case 2: High-field bitfield unpack `((a << k) | b) >> k == a`.
                if let Some((hi_expr, pack_k, _lo_expr)) = self.extract_bit_pack(left, self_var)
                    && pack_k == k
                {
                    return Some(hi_expr);
                }
                None
            }
            BinOp::BitAnd => {
                for (packed_side, mask_side) in
                    [(left.as_ref(), right.as_ref()), (right.as_ref(), left.as_ref())]
                {
                    if let Some(mask_val) = self.eval_const_int(mask_side, self_var)
                        && let Some((_hi_expr, pack_k, lo_expr)) =
                            self.extract_bit_pack(packed_side, self_var)
                    {
                        let expected_mask = (1i128 << pack_k) - 1;
                        if mask_val == expected_mask {
                            return Some(lo_expr);
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn expr_mentions_var_matching(expr: &Expr, name: &str) -> bool {
        if let Some(v) = expr_var_name(expr, None)
            && key_matches_var(&v, name)
        {
            return true;
        }
        match &expr.kind {
            ExprKind::Ident(s) => key_matches_var(s, name),
            ExprKind::Binary { left, right, .. }
            | ExprKind::Index { target: left, index: right }
            | ExprKind::Range { start: left, end: right } => {
                Self::expr_mentions_var_matching(left, name)
                    || Self::expr_mentions_var_matching(right, name)
            }
            ExprKind::Unary { expr: e, .. }
            | ExprKind::Field { target: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::TryCast { expr: e, .. }
            | ExprKind::Old(e) => Self::expr_mentions_var_matching(e, name),
            ExprKind::Call { callee, args } => {
                Self::expr_mentions_var_matching(callee, name)
                    || args
                        .iter()
                        .any(|a| Self::expr_mentions_var_matching(&a.value, name))
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                es.iter().any(|e| Self::expr_mentions_var_matching(e, name))
            }
            _ => false,
        }
    }

    pub fn set_bit_mask(&mut self, name: impl Into<String>, must_ones: u64, possible_ones: u64) {
        if (must_ones & !possible_ones) != 0 {
            return;
        }
        let k = name.into();
        if let Some(&(em, ep)) = self.bit_masks.get(&k) {
            let nm = em | must_ones;
            let np = ep & possible_ones;
            if (nm & !np) == 0 {
                self.bit_masks.insert(k, (nm, np));
                return;
            }
        }
        self.bit_masks.insert(k, (must_ones, possible_ones));
    }

    /// Soundly evaluates `(must_ones, possible_ones)` for a non-negative 64-bit integer expression
    /// (`actual & !possible_ones == 0` and `actual & must_ones == must_ones`), returning `None`
    /// whenever the expression is not statically proved non-negative (`>= 0`) or might exceed `i64::MAX`.
    pub fn eval_bit_mask(&self, expr: &Expr, self_var: Option<&str>) -> Option<(u64, u64)> {
        self.eval_bit_mask_inner(expr, self_var, 0)
    }

    fn eval_bit_mask_inner(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        depth: usize,
    ) -> Option<(u64, u64)> {
        if depth > 6 {
            return None;
        }
        if let Some(v) = expr_var_name(expr, self_var) {
            let iv = self.get_int(&v).interval;
            let iv_mask = if iv.min >= 0 && iv.max >= iv.min && iv.max <= i64::MAX as i128 {
                Some(Self::interval_bit_mask(iv.min as u64, iv.max as u64))
            } else {
                None
            };
            return match (self.bit_masks.get(&v).copied(), iv_mask) {
                (Some((m1, p1)), Some((m2, p2))) => {
                    let m = m1 | m2;
                    let p = p1 & p2;
                    if (m & !p) == 0 {
                        Some((m, p))
                    } else {
                        Some((m2, p2))
                    }
                }
                (Some(mp), None) => Some(mp),
                (None, Some(mp)) => Some(mp),
                (None, None) => None,
            };
        }
        match &expr.kind {
            ExprKind::Int(n) => {
                if *n >= 0 {
                    let u = *n as u64;
                    Some((u, u))
                } else {
                    None
                }
            }
            ExprKind::Cast { expr: inner, ty } => {
                let inner_mask = self.eval_bit_mask_inner(inner, self_var, depth + 1);
                if let TypeExpr::Named { name, .. } = ty {
                    if let Some(sk) = ScalarKind::from_name(name) {
                        if sk.is_int() {
                            if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                                if let Some((im, ip)) = inner_mask {
                                    if (im as i128) >= lo && (ip as i128) <= hi && hi <= i64::MAX as i128 {
                                        return Some((im, ip));
                                    }
                                    // Unsigned narrowing cast truncates to low `w` bits.
                                    if lo == 0 && hi <= i64::MAX as i128 {
                                        let width_mask = hi as u64;
                                        return Some((im & width_mask, ip & width_mask));
                                    }
                                }
                                if lo == 0 && hi <= i64::MAX as i128 {
                                    return Some((0, hi as u64));
                                }
                                return None;
                            }
                        }
                    }
                }
                inner_mask
            }
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Shl => {
                    let k = self.eval_const_int(right, self_var)?;
                    if !(0..=62).contains(&k) {
                        return None;
                    }
                    let (lm, lp) = self.eval_bit_mask_inner(left, self_var, depth + 1)?;
                    let shift = k as u32;
                    // Reject if any possible 1-bit could shift into sign bit 63 or beyond.
                    if (lp >> (63 - shift)) != 0 {
                        return None;
                    }
                    Some((lm << shift, lp << shift))
                }
                BinOp::Shr => {
                    let k = self.eval_const_int(right, self_var)?;
                    if !(0..=62).contains(&k) {
                        return None;
                    }
                    let (lm, lp) = self.eval_bit_mask_inner(left, self_var, depth + 1)?;
                    let shift = k as u32;
                    Some((lm >> shift, lp >> shift))
                }
                BinOp::BitAnd => {
                    let (lm, lp) = self.eval_bit_mask_inner(left, self_var, depth + 1)?;
                    let (rm, rp) = self.eval_bit_mask_inner(right, self_var, depth + 1)?;
                    Some((lm & rm, lp & rp))
                }
                BinOp::BitOr => {
                    let (lm, lp) = self.eval_bit_mask_inner(left, self_var, depth + 1)?;
                    let (rm, rp) = self.eval_bit_mask_inner(right, self_var, depth + 1)?;
                    let poss = lp | rp;
                    if poss > i64::MAX as u64 {
                        return None;
                    }
                    Some((lm | rm, poss))
                }
                BinOp::BitXor => {
                    let (lm, lp) = self.eval_bit_mask_inner(left, self_var, depth + 1)?;
                    let (rm, rp) = self.eval_bit_mask_inner(right, self_var, depth + 1)?;
                    let must = (lm & !rp) | (rm & !lp);
                    let poss = (lp & !rm) | (rp & !lm);
                    if poss > i64::MAX as u64 {
                        return None;
                    }
                    Some((must, poss))
                }
                _ => {
                    let iv = self.eval_abs_int(expr, self_var).interval;
                    if iv.min >= 0 && iv.max >= iv.min && iv.max <= i64::MAX as i128 {
                        Some(Self::interval_bit_mask(iv.min as u64, iv.max as u64))
                    } else {
                        None
                    }
                }
            },
            ExprKind::Call { callee, args } if depth < 4 => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if let Some(fdecl) = self.resolve_pure_fn(fname, args, self_var) {
                        if !self.rec_cycle_fns.contains(&fdecl.name)
                            && fdecl.body.stmts.is_empty()
                            && let Some(body_expr) = &fdecl.body.tail
                            && Self::is_bitwise_mask_expr(body_expr)
                            && let Ok(slots) = resolve_call_args(&fdecl.params, args, Span::default())
                        {
                            let mut next_cycle = self.rec_cycle_fns.clone();
                            next_cycle.insert(fdecl.name.clone());
                            let mut call_env = L0Env {
                                pure_fns: self.pure_fns.clone(),
                                pure_fn_overloads: self.pure_fn_overloads.clone(),
                                type_aliases: self.type_aliases.clone(),
                                revealed_fns: self.revealed_fns.clone(),
                                rec_cycle_fns: next_cycle,
                                ..Default::default()
                            };
                            for (p, s) in fdecl.params.iter().zip(slots.iter()) {
                                let a_expr = &s.arg.value;
                                call_env.set_int(p.name.clone(), self.eval_abs_int(a_expr, self_var));
                                if let Some((am, ap)) = self.eval_bit_mask_inner(a_expr, self_var, depth + 1) {
                                    call_env.set_bit_mask(p.name.clone(), am, ap);
                                }
                            }
                            if let Some(res_mask) = call_env.eval_bit_mask_inner(body_expr, None, depth + 1) {
                                return Some(res_mask);
                            }
                        }
                    }
                }
                let iv = self.eval_abs_int(expr, self_var).interval;
                if iv.min >= 0 && iv.max >= iv.min && iv.max <= i64::MAX as i128 {
                    Some(Self::interval_bit_mask(iv.min as u64, iv.max as u64))
                } else {
                    None
                }
            }
            _ => {
                let iv = self.eval_abs_int(expr, self_var).interval;
                if iv.min >= 0 && iv.max >= iv.min && iv.max <= i64::MAX as i128 {
                    Some(Self::interval_bit_mask(iv.min as u64, iv.max as u64))
                } else {
                    None
                }
            }
        }
    }

    fn is_bitwise_mask_expr(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::Ident(_) => true,
            ExprKind::Cast { expr: inner, .. } => Self::is_bitwise_mask_expr(inner),
            ExprKind::Binary { op, left, right } => {
                matches!(
                    op,
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
                ) && Self::is_bitwise_mask_expr(left)
                    && Self::is_bitwise_mask_expr(right)
            }
            ExprKind::Call { callee, args } => {
                matches!(&callee.kind, ExprKind::Ident(_))
                    && args.iter().all(|a| Self::is_bitwise_mask_expr(&a.value))
            }
            _ => false,
        }
    }

    pub fn record_product_lb(&mut self, var: String, a: String, b: String) {
        let entry = self.product_lbs.entry(var).or_default();
        if !entry.iter().any(|(x, y)| (x == &a && y == &b) || (x == &b && y == &a)) {
            entry.push((a, b));
        }
    }

    pub fn record_diff(&mut self, a: String, b: String, bound: i128) {
        if a == b {
            return;
        }
        self.diffs
            .entry((a, b))
            .and_modify(|cur| {
                if bound < *cur {
                    *cur = bound;
                }
            })
            .or_insert(bound);
    }

    /// Shortest-path difference-bound closure up to `max_hops` edges in `self.diffs`.
    /// Returns `(bound, edges)` proving `src - dst <= bound` where each edge `(u, v, d)` satisfies
    /// `u - v <= d` and the chain forms an exact Farkas witness from `src` to `dst`.
    pub fn diff_path_upper_bound(
        &self,
        src: &str,
        dst: &str,
        max_hops: usize,
    ) -> Option<(i128, Vec<(String, String, i128)>)> {
        if src == dst {
            return Some((0, Vec::new()));
        }
        if max_hops == 0 || self.diffs.is_empty() {
            return None;
        }
        if let Some(&d) = self.diffs.get(&(src.to_string(), dst.to_string())) {
            if max_hops == 1 {
                return Some((d, vec![(src.to_string(), dst.to_string(), d)]));
            }
        }
        // Bellman-Ford relaxation bounded by `max_hops` (deterministic over BTreeMap order).
        let mut best: BTreeMap<String, (i128, Vec<(String, String, i128)>)> = BTreeMap::new();
        best.insert(src.to_string(), (0, Vec::new()));
        for _ in 0..max_hops {
            let snapshot: Vec<(String, i128, Vec<(String, String, i128)>)> = best
                .iter()
                .map(|(k, (d, path))| (k.clone(), *d, path.clone()))
                .collect();
            let mut changed = false;
            for (u, dist_u, path_u) in snapshot {
                for ((ea, eb), &w) in &self.diffs {
                    if ea != &u {
                        continue;
                    }
                    // Prevent cyclic vertex reuse in witness chain.
                    if eb == src || path_u.iter().any(|(_, pv, _)| pv == eb) {
                        continue;
                    }
                    let Some(nd) = dist_u.checked_add(w) else {
                        continue;
                    };
                    let improve = best.get(eb).is_none_or(|(cur, _)| nd < *cur);
                    if improve {
                        let mut npath = path_u.clone();
                        npath.push((ea.clone(), eb.clone(), w));
                        best.insert(eb.clone(), (nd, npath));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        best.remove(dst)
    }

    /// Decomposes an affine expression `v`, `v + c`, `c + v`, `v - c` (including nested constants)
    /// into `(v, offset)`.
    pub fn expr_var_offset(&self, expr: &Expr, self_var: Option<&str>) -> Option<(String, i128)> {
        if let Some(v) = expr_var_name(expr, self_var) {
            return Some((v, 0));
        }
        if let ExprKind::Binary { op, left, right } = &expr.kind {
            match op {
                BinOp::Add => {
                    if let (Some((v, c0)), Some(c)) = (
                        self.expr_var_offset(left, self_var),
                        self.eval_const_int(right, self_var),
                    ) {
                        return c0.checked_add(c).map(|s| (v, s));
                    }
                    if let (Some(c), Some((v, c0))) = (
                        self.eval_const_int(left, self_var),
                        self.expr_var_offset(right, self_var),
                    ) {
                        return c0.checked_add(c).map(|s| (v, s));
                    }
                }
                BinOp::Sub => {
                    if let (Some((v, c0)), Some(c)) = (
                        self.expr_var_offset(left, self_var),
                        self.eval_const_int(right, self_var),
                    ) {
                        return c0.checked_sub(c).map(|s| (v, s));
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Decomposes `a - b + c` (e.g. `hi - lo + 1`, `hi - lo`, `(hi + 1) - lo`) into `(a, b, c)`.
    fn expr_var_diff_offset(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
    ) -> Option<(String, String, i128)> {
        match &expr.kind {
            ExprKind::Binary {
                op: BinOp::Sub,
                left,
                right,
            } => {
                if let (Some((a, ca)), Some((b, cb))) = (
                    self.expr_var_offset(left, self_var),
                    self.expr_var_offset(right, self_var),
                ) {
                    if a != b {
                        return ca.checked_sub(cb).map(|c| (a, b, c));
                    }
                }
                if let (Some((a, b, c0)), Some(c)) = (
                    self.expr_var_diff_offset(left, self_var),
                    self.eval_const_int(right, self_var),
                ) {
                    return c0.checked_sub(c).map(|s| (a, b, s));
                }
                None
            }
            ExprKind::Binary {
                op: BinOp::Add,
                left,
                right,
            } => {
                if let (Some((a, b, c0)), Some(c)) = (
                    self.expr_var_diff_offset(left, self_var),
                    self.eval_const_int(right, self_var),
                ) {
                    return c0.checked_add(c).map(|s| (a, b, s));
                }
                if let (Some(c), Some((a, b, c0))) = (
                    self.eval_const_int(left, self_var),
                    self.expr_var_diff_offset(right, self_var),
                ) {
                    return c0.checked_add(c).map(|s| (a, b, s));
                }
                None
            }
            _ => None,
        }
    }

    /// Propagates tightened interval bounds on `var` (where `var == a - b + c0`) back into `self.diffs`.
    fn propagate_diff_alias_bounds(&mut self, var: &str) {
        let Some((a, b, c0)) = self.diff_aliases.get(var).cloned() else {
            return;
        };
        let iv = self.get_int(var).interval;
        let lim = (i64::MAX as i128) / 2;
        if iv.min > -lim && iv.min <= lim {
            // a - b + c0 >= iv.min  ==>  b - a <= c0 - iv.min
            if let Some(d_ba) = c0.checked_sub(iv.min) {
                self.record_diff(b.clone(), a.clone(), d_ba);
            }
        }
        if iv.max < lim && iv.max >= -lim {
            // a - b + c0 <= iv.max  ==>  a - b <= iv.max - c0
            if let Some(d_ab) = iv.max.checked_sub(c0) {
                self.record_diff(a, b, d_ab);
            }
        }
    }

    fn unwrap_half_expr<'a>(&self, e: &'a Expr, self_var: Option<&str>) -> Option<&'a Expr> {
        match &e.kind {
            ExprKind::Binary {
                op: BinOp::Div,
                left,
                right,
            } if self.eval_const_int(right, self_var) == Some(2) => Some(left),
            ExprKind::Binary {
                op: BinOp::Shr,
                left,
                right,
            } if self.eval_const_int(right, self_var) == Some(1) => Some(left),
            _ => None,
        }
    }

    /// Recognizes binary-search midpoint expressions:
    /// `lo + (hi - lo) / 2`, `lo + ((hi - lo) >> 1)`, `(lo + hi) / 2`, `(lo + hi) >> 1`.
    fn match_midpoint_expr(&self, expr: &Expr, self_var: Option<&str>) -> Option<(String, String)> {
        // Form 1: `(lo + hi) / 2` or `(lo + hi) >> 1`
        if let Some(inner) = self.unwrap_half_expr(expr, self_var) {
            if let ExprKind::Binary {
                op: BinOp::Add,
                left,
                right,
            } = &inner.kind
            {
                if let (Some(a), Some(b)) = (
                    expr_var_name(left, self_var),
                    expr_var_name(right, self_var),
                ) {
                    if a != b {
                        return Some((a, b));
                    }
                }
            }
        }
        // Form 2: `lo + (hi - lo) / 2` or `(hi - lo) / 2 + lo`
        if let ExprKind::Binary {
            op: BinOp::Add,
            left,
            right,
        } = &expr.kind
        {
            for (base_e, half_e) in [(left, right), (right, left)] {
                if let (Some(lo), Some(inner)) = (
                    expr_var_name(base_e, self_var),
                    self.unwrap_half_expr(half_e, self_var),
                ) {
                    if let ExprKind::Binary {
                        op: BinOp::Sub,
                        left: hi_e,
                        right: lo_e2,
                    } = &inner.kind
                    {
                        if let (Some(hi), Some(lo2)) = (
                            expr_var_name(hi_e, self_var),
                            expr_var_name(lo_e2, self_var),
                        ) {
                            if lo == lo2 && lo != hi {
                                return Some((lo, hi));
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn var_lt(&self, a: &str, b: &str) -> bool {
        if let Some((d, _)) = self.diff_path_upper_bound(a, b, 4) {
            if d <= -1 {
                return true;
            }
        }
        let ai = self.get_int(a).interval;
        let bi = self.get_int(b).interval;
        ai.max < bi.min
    }

    fn var_non_neg(&self, v: &str) -> bool {
        self.get_int(v).interval.min >= 0
    }

    /// Proves `row * stride + col < bound` when `bound >= stride * height` (or `height * stride`)
    /// and `0 <= row < height && 0 <= col < stride`.
    fn try_prove_2d_index_lt(&self, left: &Expr, right: &Expr, self_var: Option<&str>) -> bool {
        // Decompose `left` as `(p1 * p2) + c` or `c + (p1 * p2)`
        let (mul_a, mul_b, add_c) = match &left.kind {
            ExprKind::Binary {
                op: BinOp::Add,
                left: l,
                right: r,
            } => {
                if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: ma,
                    right: mb,
                } = &l.kind
                {
                    (ma.as_ref(), mb.as_ref(), r.as_ref())
                } else if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: ma,
                    right: mb,
                } = &r.kind
                {
                    (ma.as_ref(), mb.as_ref(), l.as_ref())
                } else {
                    return false;
                }
            }
            _ => return false,
        };
        let (Some(a), Some(b), Some(c)) = (
            expr_var_name(mul_a, self_var),
            expr_var_name(mul_b, self_var),
            expr_var_name(add_c, self_var),
        ) else {
            return false;
        };
        if !self.var_non_neg(&a) || !self.var_non_neg(&b) || !self.var_non_neg(&c) {
            return false;
        }
        // Gather candidate `(d1, d2)` products such that `right >= d1 * d2`
        let mut candidates: Vec<(String, String)> = Vec::new();
        if let ExprKind::Binary {
            op: BinOp::Mul,
            left: ra,
            right: rb,
        } = &right.kind
        {
            if let (Some(x), Some(y)) =
                (expr_var_name(ra, self_var), expr_var_name(rb, self_var))
            {
                candidates.push((x, y));
            }
        }
        if let Some(rname) = expr_var_name(right, self_var) {
            if let Some(prods) = self.product_lbs.get(&rname) {
                candidates.extend(prods.iter().cloned());
            }
            // Also check vars `m` with `m <= rname` (diffs[(m, rname)] <= 0)
            for ((m, target), &d) in &self.diffs {
                if target == &rname && d <= 0 {
                    if let Some(prods) = self.product_lbs.get(m) {
                        candidates.extend(prods.iter().cloned());
                    }
                }
            }
        }
        for (d1, d2) in candidates {
            // Orientation 1: `stride` is `b`, `row` is `a`, `col` is `c` -> need `a < h && c < b`
            if b == d1 && self.var_lt(&a, &d2) && self.var_lt(&c, &b) {
                return true;
            }
            if b == d2 && self.var_lt(&a, &d1) && self.var_lt(&c, &b) {
                return true;
            }
            // Orientation 2: `stride` is `a`, `row` is `b`, `col` is `c` -> need `b < h && c < a`
            if a == d1 && self.var_lt(&b, &d2) && self.var_lt(&c, &a) {
                return true;
            }
            if a == d2 && self.var_lt(&b, &d1) && self.var_lt(&c, &a) {
                return true;
            }
        }
        false
    }

    pub fn get_int(&self, name: &str) -> AbsInt {
        if let Some(v) = self.ints.get(name) {
            return *v;
        }
        if name.starts_with("__len__") {
            return AbsInt {
                interval: Interval {
                    min: 0,
                    max: i64::MAX as i128,
                },
                cong: Congruence::TOP,
                non_zero: false,
            };
        }
        AbsInt::top()
    }

    pub fn set_float(&mut self, name: impl Into<String>, lo: f64, hi: f64) {
        if lo.is_finite() && hi.is_finite() && lo <= hi {
            let n = name.into();
            self.finite_floats.insert(n.clone());
            self.floats.insert(n, (lo, hi));
        }
    }

    /// Removes ALL L0 facts keyed by `name` as well as any dotted record field (`name.*`)
    /// or symbolic length (`__len__<name>`, `__len__<name>__*`) derived from `name`.
    /// Must be called whenever a variable is shadowed (`let p = other`) or widened.
    pub fn remove_var_and_fields(&mut self, name: &str) {
        self.ints.retain(|k, _| !key_matches_var(k, name));
        self.bools.retain(|k, _| !key_matches_var(k, name));
        self.floats.retain(|k, _| !key_matches_var(k, name));
        self.finite_floats.retain(|k| !key_matches_var(k, name));
        self.nonzero_floats.retain(|k| !key_matches_var(k, name));
        self.float_precisions.retain(|k, _| !key_matches_var(k, name));
        self.bit_masks.retain(|k, _| !key_matches_var(k, name));
        self.bit_pack_bindings.retain(|k, (hi, _, lo)| {
            !key_matches_var(k, name)
                && !Self::expr_mentions_var_matching(hi, name)
                && !Self::expr_mentions_var_matching(lo, name)
        });
        self.diffs
            .retain(|(a, b), _| !key_matches_var(a, name) && !key_matches_var(b, name));
        self.diff_aliases.retain(|k, (a, b, _)| {
            !key_matches_var(k, name) && !key_matches_var(a, name) && !key_matches_var(b, name)
        });
        self.eliminate_linear_var_matching(name);
        self.product_lbs.retain(|k, pairs| {
            if key_matches_var(k, name) {
                return false;
            }
            pairs.retain(|(a, b)| !key_matches_var(a, name) && !key_matches_var(b, name));
            !pairs.is_empty()
        });
        self.elem_ints.retain(|k, _| !key_matches_var(k, name));
        self.fn_var_ret_tys.retain(|k, _| !key_matches_var(k, name));
        self.proved_calls
            .retain(|c| !proved_call_mentions_var(c, name));
    }

    /// Transfers all L0 facts keyed by `old_sym` (including `old_sym.*`, `__len__<old_sym>*`,
    /// `diffs`, `product_lbs`, `proved_calls`) to `new_sym`, merging with any existing facts on `new_sym`.
    pub fn rename_symbol(&mut self, old_sym: &str, new_sym: &str) {
        if old_sym == new_sym {
            return;
        }
        let int_moves: Vec<(String, String, AbsInt)> = self
            .ints
            .iter()
            .filter_map(|(k, &v)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, v)))
            .collect();
        for (ok, nk, v) in int_moves {
            self.ints.remove(&ok);
            if let Some(existing) = self.ints.get(&nk).copied() {
                let lo = existing.interval.min.max(v.interval.min);
                let hi = existing.interval.max.min(v.interval.max);
                let interval = if lo <= hi {
                    Interval { min: lo, max: hi }
                } else {
                    v.interval
                };
                let cong = if v.cong.modulus > existing.cong.modulus {
                    v.cong
                } else {
                    existing.cong
                };
                self.ints.insert(
                    nk,
                    AbsInt {
                        interval,
                        cong,
                        non_zero: existing.non_zero || v.non_zero || lo > 0 || hi < 0,
                    },
                );
            } else {
                self.ints.insert(nk, v);
            }
        }
        let bool_moves: Vec<(String, String, bool)> = self
            .bools
            .iter()
            .filter_map(|(k, &b)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, b)))
            .collect();
        for (ok, nk, b) in bool_moves {
            self.bools.remove(&ok);
            self.bools.entry(nk).or_insert(b);
        }
        let float_moves: Vec<(String, String, (f64, f64))> = self
            .floats
            .iter()
            .filter_map(|(k, &iv)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, iv)))
            .collect();
        for (ok, nk, (lo, hi)) in float_moves {
            self.floats.remove(&ok);
            if let Some(&(elo, ehi)) = self.floats.get(&nk) {
                let nlo = elo.max(lo);
                let nhi = ehi.min(hi);
                if !nlo.is_nan() && !nhi.is_nan() && nlo <= nhi {
                    self.floats.insert(nk, (nlo, nhi));
                }
            } else {
                self.floats.insert(nk, (lo, hi));
            }
        }
        let fin_moves: Vec<(String, String)> = self
            .finite_floats
            .iter()
            .filter_map(|k| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk)))
            .collect();
        for (ok, nk) in fin_moves {
            self.finite_floats.remove(&ok);
            self.finite_floats.insert(nk);
        }
        let nz_moves: Vec<(String, String)> = self
            .nonzero_floats
            .iter()
            .filter_map(|k| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk)))
            .collect();
        for (ok, nk) in nz_moves {
            self.nonzero_floats.remove(&ok);
            self.nonzero_floats.insert(nk);
        }
        let prec_moves: Vec<(String, String, ScalarKind)> = self
            .float_precisions
            .iter()
            .filter_map(|(k, &sk)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, sk)))
            .collect();
        for (ok, nk, sk) in prec_moves {
            self.float_precisions.remove(&ok);
            self.float_precisions.entry(nk).or_insert(sk);
        }
        let mask_moves: Vec<(String, String, (u64, u64))> = self
            .bit_masks
            .iter()
            .filter_map(|(k, &mp)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, mp)))
            .collect();
        for (ok, nk, (m, p)) in mask_moves {
            self.bit_masks.remove(&ok);
            if let Some(&(em, ep)) = self.bit_masks.get(&nk) {
                let nm = em | m;
                let np = ep & p;
                if (nm & !np) == 0 {
                    self.bit_masks.insert(nk, (nm, np));
                }
            } else {
                self.bit_masks.insert(nk, (m, p));
            }
        }
        self.bit_pack_bindings.retain(|k, (hi, _, lo)| {
            !key_matches_var(k, old_sym)
                && !Self::expr_mentions_var_matching(hi, old_sym)
                && !Self::expr_mentions_var_matching(lo, old_sym)
        });
        let diff_moves: Vec<((String, String), (String, String), i128)> = self
            .diffs
            .iter()
            .filter_map(|((a, b), &c)| {
                let na = rename_key_var(a, old_sym, new_sym);
                let nb = rename_key_var(b, old_sym, new_sym);
                if na.is_some() || nb.is_some() {
                    Some((
                        (a.clone(), b.clone()),
                        (na.unwrap_or_else(|| a.clone()), nb.unwrap_or_else(|| b.clone())),
                        c,
                    ))
                } else {
                    None
                }
            })
            .collect();
        for (ok, nk, c) in diff_moves {
            self.diffs.remove(&ok);
            if nk.0 != nk.1 {
                self.diffs
                    .entry(nk)
                    .and_modify(|prev| *prev = (*prev).min(c))
                    .or_insert(c);
            }
        }
        let old_aliases = std::mem::take(&mut self.diff_aliases);
        for (k, (a, b, c)) in old_aliases {
            let nk = rename_key_var(&k, old_sym, new_sym).unwrap_or(k);
            let na = rename_key_var(&a, old_sym, new_sym).unwrap_or(a);
            let nb = rename_key_var(&b, old_sym, new_sym).unwrap_or(b);
            if nk != na && nk != nb && na != nb {
                self.diff_aliases.insert(nk, (na, nb, c));
            }
        }
        let old_lin = std::mem::take(&mut self.linear_eqs);
        for (_, row) in old_lin {
            let mut nrow: BTreeMap<String, i128> = BTreeMap::new();
            let mut ok = true;
            for (k, c) in row {
                let nk = if k.is_empty() {
                    k
                } else {
                    rename_key_var(&k, old_sym, new_sym).unwrap_or(k)
                };
                let entry = nrow.entry(nk).or_insert(0);
                if let Some(s) = entry.checked_add(c) {
                    *entry = s;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                self.add_linear_eq(nrow);
            }
        }
        let old_prods = std::mem::take(&mut self.product_lbs);
        for (k, pairs) in old_prods {
            let nk = rename_key_var(&k, old_sym, new_sym).unwrap_or(k);
            for (a, b) in pairs {
                let na = rename_key_var(&a, old_sym, new_sym).unwrap_or(a);
                let nb = rename_key_var(&b, old_sym, new_sym).unwrap_or(b);
                self.record_product_lb(nk.clone(), na, nb);
            }
        }
        let elem_moves: Vec<(String, String, AbsInt)> = self
            .elem_ints
            .iter()
            .filter_map(|(k, &v)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, v)))
            .collect();
        for (ok, nk, v) in elem_moves {
            self.elem_ints.remove(&ok);
            self.elem_ints.entry(nk).or_insert(v);
        }
        let fn_moves: Vec<(String, String, TypeExpr)> = self
            .fn_var_ret_tys
            .iter()
            .filter_map(|(k, t)| rename_key_var(k, old_sym, new_sym).map(|nk| (k.clone(), nk, t.clone())))
            .collect();
        for (ok, nk, t) in fn_moves {
            self.fn_var_ret_tys.remove(&ok);
            self.fn_var_ret_tys.entry(nk).or_insert(t);
        }
        let call_moves: Vec<(String, String)> = self
            .proved_calls
            .iter()
            .filter_map(|c| rename_proved_call_var(c, old_sym, new_sym).map(|nc| (c.clone(), nc)))
            .collect();
        for (oc, nc) in call_moves {
            self.proved_calls.remove(&oc);
            self.proved_calls.insert(nc);
        }
    }

    /// Assume a predicate holds (for parameter refinements, `requires`, `if` guards, `assert`).
    pub fn assume_expr(&mut self, expr: &Expr, self_var: Option<&str>) {
        match &expr.kind {
            ExprKind::Binary { op, left, right } => match op {
                BinOp::And => {
                    self.assume_expr(left, self_var);
                    self.assume_expr(right, self_var);
                }
                BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::Ne => {
                    self.assume_cmp(*op, left, right, self_var);
                }
                _ => {}
            },
            ExprKind::Ident(name) => {
                let key = resolve_self(name, self_var);
                self.bools.insert(key, true);
            }
            ExprKind::Call { callee, args } => {
                if matches!(&callee.kind, ExprKind::Ident(f) if f == "is_finite") && args.len() == 1 {
                    if let Some(v) = expr_var_name(&args[0].value, self_var) {
                        self.finite_floats.insert(v);
                    }
                }
                if let Some(ck) = canonical_pred_call(callee, args, self_var) {
                    self.proved_calls.insert(ck);
                }
            }
            ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } => match &inner.kind {
                ExprKind::Ident(name) => {
                    let key = resolve_self(name, self_var);
                    self.bools.insert(key, false);
                }
                ExprKind::Unary {
                    op: UnOp::Not,
                    expr: double,
                } => self.assume_expr(double, self_var),
                ExprKind::Binary { op, left, right } => match op {
                    BinOp::Or => {
                        let nl = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: left.clone(),
                            },
                            span: left.span,
                         id: Default::default() };
                        let nr = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: right.clone(),
                            },
                            span: right.span,
                         id: Default::default() };
                        self.assume_expr(&nl, self_var);
                        self.assume_expr(&nr, self_var);
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        // IEEE-754 soundness: `!(x < y)` implies `x >= y` ONLY for integers OR when
                        // BOTH floating-point operands are statically proved non-NaN (`is_finite`).
                        // Otherwise `NaN < y` is false (entering `else`) yet `NaN >= y` is ALSO false!
                        let is_float_ord = self.expr_is_float(left, self_var)
                            || self.expr_is_float(right, self_var);
                        if !is_float_ord
                            || (self.eval_is_finite(left, self_var)
                                && self.eval_is_finite(right, self_var))
                        {
                            let flipped = match op {
                                BinOp::Lt => BinOp::Ge,
                                BinOp::Le => BinOp::Gt,
                                BinOp::Gt => BinOp::Le,
                                BinOp::Ge => BinOp::Lt,
                                _ => unreachable!(),
                            };
                            self.assume_cmp(flipped, left, right, self_var);
                        }
                    }
                    BinOp::Eq => self.assume_cmp(BinOp::Ne, left, right, self_var),
                    BinOp::Ne => self.assume_cmp(BinOp::Eq, left, right, self_var),
                    _ => {}
                },
                _ => {}
            },
            _ => {}
        }
    }

    fn assume_cmp(&mut self, op: BinOp, left: &Expr, right: &Expr, self_var: Option<&str>) {
        let is_float_cmp =
            self.expr_is_float(left, self_var) || self.expr_is_float(right, self_var);
        if is_float_cmp {
            // For positive float comparisons (`a < b`, `a <= b`, `a > b`, `a >= b`, `a == b`),
            // neither operand can be `NaN` when the comparison holds, so relational ordering in
            // `self.diffs` is sound; skip integer-only `mod`/interval/product refinements.
            if let (Some(a), Some(b)) = (
                expr_var_name(left, self_var),
                expr_var_name(right, self_var),
            ) {
                match op {
                    BinOp::Le => {
                        self.diffs.insert((a, b), 0);
                    }
                    BinOp::Lt => {
                        self.diffs.insert((a, b), -1);
                    }
                    BinOp::Ge => {
                        self.diffs.insert((b, a), 0);
                    }
                    BinOp::Gt => {
                        self.diffs.insert((b, a), -1);
                    }
                    BinOp::Eq => {
                        self.diffs.insert((a.clone(), b.clone()), 0);
                        self.diffs.insert((b, a), 0);
                    }
                    _ => {}
                }
            }
            return;
        }
        // Record exact affine integer equalities `lhs - rhs == 0` in the RREF linear basis
        // (proves conservation laws like `avail + reserved == total` & `old(...)` relations in L0).
        if op == BinOp::Eq {
            if let (Some(var), Some((m, p))) = (
                expr_var_name(left, self_var),
                self.eval_bit_mask(right, self_var),
            ) {
                self.set_bit_mask(var, m, p);
            } else if let (Some((m, p)), Some(var)) = (
                self.eval_bit_mask(left, self_var),
                expr_var_name(right, self_var),
            ) {
                self.set_bit_mask(var, m, p);
            }
            // Record non-overlapping bitfield packs (`packed == (hi << k) | lo`) and propagate
            // invertible unpacks (`hi == packed >> k`, `lo == packed & ((1 << k) - 1)`) into RREF!
            for (var_side, val_side) in [(left, right), (right, left)] {
                if let Some(var) = expr_var_name(var_side, self_var) {
                    if let Some((hi_e, k, lo_e)) = self.extract_bit_pack(val_side, self_var)
                        && !Self::expr_mentions_var_matching(&hi_e, &var)
                        && !Self::expr_mentions_var_matching(&lo_e, &var)
                    {
                        self.bit_pack_bindings.insert(var.clone(), (hi_e, k, lo_e));
                    }
                    if let Some(unpacked) = self.simplify_bit_unpack(val_side, self_var) {
                        let u_abs = self.eval_abs_int(&unpacked, self_var);
                        let cur = self.get_int(&var);
                        self.set_int(
                            var.clone(),
                            AbsInt {
                                interval: cur.interval.intersect(u_abs.interval),
                                cong: cur.cong.meet(u_abs.cong),
                                non_zero: cur.non_zero || u_abs.non_zero,
                            },
                        );
                        if let Some((um, up)) = self.eval_bit_mask(&unpacked, self_var) {
                            self.set_bit_mask(var.clone(), um, up);
                        }
                        if let (Some(lf), Some(rf)) = (
                            Self::extract_linear_form(var_side, self_var),
                            Self::extract_linear_form(&unpacked, self_var),
                        ) && let Some(diff) = Self::sub_linear_forms(&lf, &rf)
                        {
                            self.add_linear_eq(diff);
                        }
                    }
                }
            }
            if let (Some(lf), Some(rf)) = (
                Self::extract_linear_form(left, self_var),
                Self::extract_linear_form(right, self_var),
            ) {
                if let Some(diff) = Self::sub_linear_forms(&lf, &rf) {
                    self.add_linear_eq(diff);
                }
            }
        }
        // Pattern: `x % m == r` or `x % 2 != 0`
        if let ExprKind::Binary {
            op: BinOp::Mod,
            left: mod_lhs,
            right: mod_rhs,
        } = &left.kind
        {
            if let (Some(var), Some(m), Some(r)) = (
                expr_var_name(mod_lhs, self_var),
                self.eval_const_int(mod_rhs, self_var),
                self.eval_const_int(right, self_var),
            ) {
                if op == BinOp::Eq && m > 0 {
                    let cur = self.get_int(&var);
                    self.set_int(var, cur.refine_cong(Congruence::new(m, r)));
                    return;
                }
                if op == BinOp::Ne && m == 2 && r == 0 {
                    let cur = self.get_int(&var);
                    self.set_int(var, cur.refine_cong(Congruence::new(2, 1)));
                    return;
                }
                if op == BinOp::Ne && m == 2 && r == 1 {
                    let cur = self.get_int(&var);
                    self.set_int(var, cur.refine_cong(Congruence::new(2, 0)));
                    return;
                }
            }
        }

        // Pattern: `var <op> const` or `const <op> var`
        if let (Some(var), Some(c)) = (
            expr_var_name(left, self_var),
            self.eval_const_int(right, self_var),
        ) {
            let mut cur = self.get_int(&var);
            match op {
                BinOp::Gt => cur = cur.refine_interval(Interval { min: c + 1, max: i64::MAX as i128 }),
                BinOp::Ge => cur = cur.refine_interval(Interval { min: c, max: i64::MAX as i128 }),
                BinOp::Lt => cur = cur.refine_interval(Interval { min: i64::MIN as i128, max: c - 1 }),
                BinOp::Le => cur = cur.refine_interval(Interval { min: i64::MIN as i128, max: c }),
                BinOp::Eq => cur = cur.refine_interval(Interval::exact(c)),
                BinOp::Ne => {
                    if c == 0 {
                        cur.non_zero = true;
                    }
                    if cur.interval.min == c && c < i64::MAX as i128 {
                        cur = cur.refine_interval(Interval {
                            min: c + 1,
                            max: cur.interval.max,
                        });
                    } else if cur.interval.max == c && c > i64::MIN as i128 {
                        cur = cur.refine_interval(Interval {
                            min: cur.interval.min,
                            max: c - 1,
                        });
                    }
                }
                _ => {}
            }
            self.set_int(var.clone(), cur);
            self.propagate_diff_alias_bounds(&var);
            return;
        }
        if let (Some(c), Some(var)) = (
            self.eval_const_int(left, self_var),
            expr_var_name(right, self_var),
        ) {
            let flipped = match op {
                BinOp::Gt => BinOp::Lt,
                BinOp::Ge => BinOp::Le,
                BinOp::Lt => BinOp::Gt,
                BinOp::Le => BinOp::Ge,
                other => other,
            };
            self.assume_cmp(flipped, right, left, self_var);
            let _ = (c, var);
            return;
        }

        // Difference bound: `a + ca <op> b + cb` (subsumes `a <= b`, `a < b`, `i == len(xs) - 1`, `j == len(xs)`)
        if let (Some((a, ca)), Some((b, cb))) = (
            self.expr_var_offset(left, self_var),
            self.expr_var_offset(right, self_var),
        ) {
            if a != b {
                match op {
                    BinOp::Le => {
                        if let Some(d) = cb.checked_sub(ca) {
                            self.record_diff(a, b, d);
                        }
                    }
                    BinOp::Lt => {
                        if let Some(d) = cb.checked_sub(ca).and_then(|v| v.checked_sub(1)) {
                            self.record_diff(a, b, d);
                        }
                    }
                    BinOp::Ge => {
                        if let Some(d) = ca.checked_sub(cb) {
                            self.record_diff(b, a, d);
                        }
                    }
                    BinOp::Gt => {
                        if let Some(d) = ca.checked_sub(cb).and_then(|v| v.checked_sub(1)) {
                            self.record_diff(b, a, d);
                        }
                    }
                    BinOp::Eq => {
                        if let Some(d1) = cb.checked_sub(ca) {
                            self.record_diff(a.clone(), b.clone(), d1);
                        }
                        if let Some(d2) = ca.checked_sub(cb) {
                            self.record_diff(b, a, d2);
                        }
                    }
                    _ => {}
                }
            }
        }

        // Linear difference alias (`let m = hi - lo + 1`) and binary-search midpoint (`let mid = lo + (hi - lo) / 2`)
        if op == BinOp::Eq {
            if let Some(var) = expr_var_name(left, self_var) {
                if let Some((a, b, c0)) = self.expr_var_diff_offset(right, self_var) {
                    if var != a && var != b && a != b {
                        self.diff_aliases.insert(var.clone(), (a.clone(), b.clone(), c0));
                        let mut cur = self.get_int(&var);
                        if let Some((d_ba, _)) = self.diff_path_upper_bound(&b, &a, 3) {
                            // b - a <= d_ba  ==>  a - b >= -d_ba  ==>  var >= c0 - d_ba
                            if let Some(lo_b) = c0.checked_sub(d_ba) {
                                cur = cur.refine_interval(Interval {
                                    min: lo_b,
                                    max: i64::MAX as i128,
                                });
                            }
                        }
                        if let Some((d_ab, _)) = self.diff_path_upper_bound(&a, &b, 3) {
                            // a - b <= d_ab  ==>  var <= d_ab + c0
                            if let Some(hi_b) = d_ab.checked_add(c0) {
                                cur = cur.refine_interval(Interval {
                                    min: i64::MIN as i128,
                                    max: hi_b,
                                });
                            }
                        }
                        self.set_int(var.clone(), cur);
                        self.propagate_diff_alias_bounds(&var);
                    }
                } else if let Some((a, b)) = self.match_midpoint_expr(right, self_var) {
                    // Determine ordered `(lo, hi)` pair with `lo >= 0` and `lo <= hi` (or `lo < hi`).
                    let pair = if self.get_int(&a).interval.min >= 0 {
                        if let Some((d, _)) = self.diff_path_upper_bound(&a, &b, 3) {
                            if d <= 0 { Some((a.clone(), b.clone(), d)) } else { None }
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                    .or_else(|| {
                        if self.get_int(&b).interval.min >= 0 {
                            if let Some((d, _)) = self.diff_path_upper_bound(&b, &a, 3) {
                                if d <= 0 { Some((b.clone(), a.clone(), d)) } else { None }
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    });
                    if let Some((lo, hi, d_lo_hi)) = pair {
                        if var != lo && var != hi {
                            self.record_diff(lo.clone(), var.clone(), 0); // lo <= mid
                            if d_lo_hi <= -1 {
                                self.record_diff(var.clone(), hi.clone(), -1); // mid < hi
                            } else {
                                self.record_diff(var.clone(), hi.clone(), 0); // mid <= hi
                            }
                            let lo_min = self.get_int(&lo).interval.min;
                            let hi_max = self.get_int(&hi).interval.max;
                            let cur = self.get_int(&var).refine_interval(Interval {
                                min: lo_min,
                                max: if d_lo_hi <= -1 {
                                    hi_max.saturating_sub(1)
                                } else {
                                    hi_max
                                },
                            });
                            self.set_int(var, cur);
                        }
                    }
                }
            }
        }

        // Symbolic product lower bounds: `var == a * b` / `var >= a * b` (and flipped `a * b == var` / `a * b <= var`)
        if matches!(op, BinOp::Eq | BinOp::Ge) {
            if let Some(lhs_v) = expr_var_name(left, self_var) {
                if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: m1,
                    right: m2,
                } = &right.kind
                {
                    if let (Some(a), Some(b)) =
                        (expr_var_name(m1, self_var), expr_var_name(m2, self_var))
                    {
                        self.record_product_lb(lhs_v, a, b);
                    }
                }
            }
        }
        if matches!(op, BinOp::Eq | BinOp::Le) {
            if let Some(rhs_v) = expr_var_name(right, self_var) {
                if let ExprKind::Binary {
                    op: BinOp::Mul,
                    left: m1,
                    right: m2,
                } = &left.kind
                {
                    if let (Some(a), Some(b)) =
                        (expr_var_name(m1, self_var), expr_var_name(m2, self_var))
                    {
                        self.record_product_lb(rhs_v, a, b);
                    }
                }
            }
        }

        // General interval refinement: `var <op> expr` refines `var` using `eval_abs_int(expr).interval`
        if let Some(var) = expr_var_name(left, self_var) {
            let ri = self.eval_abs_int(right, self_var).interval;
            let mut cur = self.get_int(&var);
            match op {
                BinOp::Le => cur = cur.refine_interval(Interval { min: i64::MIN as i128, max: ri.max }),
                BinOp::Lt => cur = cur.refine_interval(Interval { min: i64::MIN as i128, max: ri.max.saturating_sub(1) }),
                BinOp::Ge => cur = cur.refine_interval(Interval { min: ri.min, max: i64::MAX as i128 }),
                BinOp::Gt => cur = cur.refine_interval(Interval { min: ri.min.saturating_add(1), max: i64::MAX as i128 }),
                BinOp::Eq => cur = cur.refine_interval(ri),
                _ => {}
            }
            self.set_int(var.clone(), cur);
            self.propagate_diff_alias_bounds(&var);
        } else if let Some(var) = expr_var_name(right, self_var) {
            let li = self.eval_abs_int(left, self_var).interval;
            let mut cur = self.get_int(&var);
            match op {
                BinOp::Ge => cur = cur.refine_interval(Interval { min: i64::MIN as i128, max: li.max }),
                BinOp::Gt => cur = cur.refine_interval(Interval { min: i64::MIN as i128, max: li.max.saturating_sub(1) }),
                BinOp::Le => cur = cur.refine_interval(Interval { min: li.min, max: i64::MAX as i128 }),
                BinOp::Lt => cur = cur.refine_interval(Interval { min: li.min.saturating_add(1), max: i64::MAX as i128 }),
                BinOp::Eq => cur = cur.refine_interval(li),
                _ => {}
            }
            self.set_int(var.clone(), cur);
            self.propagate_diff_alias_bounds(&var);
        }
    }

    /// Evaluate abstract integer semantics of an expression.
    pub fn eval_abs_int(&self, expr: &Expr, self_var: Option<&str>) -> AbsInt {
        match &expr.kind {
            ExprKind::Int(n) => AbsInt::exact(*n as i128),
            ExprKind::UnitValue { value, unit } => {
                AbsInt::exact(taut_syntax::unit_value_scaled(*value, unit) as i128)
            }
            ExprKind::Cast { expr: inner, ty } => {
                let a = self.eval_abs_int(inner, self_var);
                if let TypeExpr::Named { name, .. } = ty {
                    if let Some(sk) = taut_syntax::ScalarKind::from_name(name) {
                        if sk.is_int() {
                            if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                                if a.interval.min >= lo && a.interval.max <= hi {
                                    return a;
                                }
                                if sk == taut_syntax::ScalarKind::U64 {
                                    if let ExprKind::Int(n) = &inner.kind {
                                        return AbsInt::exact((*n as u64) as i128);
                                    }
                                }
                                return AbsInt {
                                    interval: Interval { min: lo, max: hi },
                                    cong: Congruence::TOP,
                                    non_zero: false,
                                };
                            }
                        }
                    }
                }
                a
            }
            ExprKind::Ident(s) => {
                let key = resolve_self(s, self_var);
                self.get_int(&key)
            }
            ExprKind::Old(_) => {
                if let Some(k) = expr_var_name(expr, self_var) {
                    self.get_int(&k)
                } else {
                    AbsInt::top()
                }
            }
            ExprKind::Call { callee, args }
                if (matches!(&callee.kind, ExprKind::Ident(s) if s == "len") && args.len() == 1)
                    || (matches!(&callee.kind, ExprKind::Field { field, .. } if matches!(field.as_str(), "len" | "byte_len"))
                        && args.is_empty()) =>
            {
                let target_expr = match &callee.kind {
                    ExprKind::Field { target, .. } => target.as_ref(),
                    _ => &args[0].value,
                };
                if let ExprKind::List(elems) = &target_expr.kind {
                    return AbsInt::exact(elems.len() as i128);
                }
                if let ExprKind::Str(s) = &target_expr.kind {
                    return AbsInt::exact(s.len() as i128);
                }
                if let Some(k) = expr_var_name(expr, self_var) {
                    self.get_int(&k)
                } else {
                    AbsInt {
                        interval: Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        },
                        cong: Congruence::TOP,
                        non_zero: false,
                    }
                }
            }
            ExprKind::Index { target, .. } => {
                if let Some(base) = expr_var_name(target, self_var) {
                    if let Some(elem_abs) = self.elem_ints.get(&base) {
                        return *elem_abs;
                    }
                }
                AbsInt::top()
            }
            ExprKind::Field { target, field } => {
                if let Some(base) = expr_var_name(target, self_var) {
                    let key = format!("{}.{}", base, field);
                    self.get_int(&key)
                } else {
                    AbsInt::top()
                }
            }
            ExprKind::TupleIndex { target, index } => {
                if let Some(base) = expr_var_name(target, self_var) {
                    let key = format!("{}.{}", base, index);
                    self.get_int(&key)
                } else {
                    AbsInt::top()
                }
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => {
                let a = self.eval_abs_int(inner, self_var);
                AbsInt {
                    interval: Interval {
                        min: a.interval.max.saturating_neg(),
                        max: a.interval.min.saturating_neg(),
                    },
                    cong: Congruence::exact(-1).mul(a.cong),
                    non_zero: a.non_zero,
                }
            }
            ExprKind::Unary {
                op: UnOp::BitNot,
                expr: inner,
            } => {
                let a = self.eval_abs_int(inner, self_var);
                let lo = a.interval.max.saturating_neg().saturating_sub(1);
                let hi = a.interval.min.saturating_neg().saturating_sub(1);
                AbsInt {
                    interval: Interval { min: lo, max: hi },
                    cong: Congruence::exact(-1).sub(a.cong),
                    non_zero: hi < 0 || lo > 0,
                }
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.eval_abs_int(left, self_var);
                let r = self.eval_abs_int(right, self_var);
                match op {
                    BinOp::Add => {
                        let iv = l.interval.add(r.interval);
                        let cg = l.cong.add(r.cong);
                        let nz = iv.min > 0 || iv.max < 0 || (cg.modulus > 1 && cg.rem != 0);
                        AbsInt {
                            interval: iv,
                            cong: cg,
                            non_zero: nz,
                        }
                    }
                    BinOp::Sub => {
                        let mut iv = l.interval.sub(r.interval);
                        if let (Some((a, ca)), Some((b, cb))) = (
                            self.expr_var_offset(left, self_var),
                            self.expr_var_offset(right, self_var),
                        ) {
                            if let Some(c) = ca.checked_sub(cb) {
                                if a == b {
                                    iv = Interval::exact(c);
                                } else {
                                    if let Some((d, _)) = self.diff_path_upper_bound(&b, &a, 3) {
                                        if let Some(lb) = d.checked_neg().and_then(|nd| nd.checked_add(c)) {
                                            if lb <= iv.max {
                                                iv.min = iv.min.max(lb);
                                            }
                                        }
                                    }
                                    if let Some((d, _)) = self.diff_path_upper_bound(&a, &b, 3) {
                                        if let Some(ub) = d.checked_add(c) {
                                            if ub >= iv.min {
                                                iv.max = iv.max.min(ub);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let cg = l.cong.sub(r.cong);
                        let nz = iv.min > 0 || iv.max < 0 || (cg.modulus > 1 && cg.rem != 0);
                        AbsInt {
                            interval: iv,
                            cong: cg,
                            non_zero: nz,
                        }
                    }
                    BinOp::Mul => {
                        let iv = l.interval.mul(r.interval);
                        let cg = l.cong.mul(r.cong);
                        let nz = (l.non_zero && r.non_zero)
                            || iv.min > 0
                            || iv.max < 0
                            || (cg.modulus > 1 && cg.rem != 0);
                        AbsInt {
                            interval: iv,
                            cong: cg,
                            non_zero: nz,
                        }
                    }
                    BinOp::Div => {
                        if r.interval.min == r.interval.max && r.interval.min > 0 {
                            let d = r.interval.min;
                            return AbsInt {
                                interval: Interval {
                                    min: l.interval.min / d,
                                    max: l.interval.max / d,
                                },
                                cong: if l.interval.min == l.interval.max {
                                    Congruence::exact(l.interval.min / d)
                                } else {
                                    Congruence::TOP
                                },
                                non_zero: (l.interval.min / d) > 0 || (l.interval.max / d) < 0,
                            };
                        }
                        AbsInt::top()
                    }
                    BinOp::Mod => {
                        if r.interval.min == r.interval.max && r.interval.min > 0 {
                            let m = r.interval.min;
                            if l.cong.modulus == 0 {
                                return AbsInt::exact(l.cong.rem % m);
                            }
                            if l.cong.modulus % m == 0 {
                                let rem = l.cong.rem.rem_euclid(m);
                                if l.interval.min >= 0 {
                                    return AbsInt::exact(rem);
                                }
                                return AbsInt {
                                    interval: Interval {
                                        min: -(m - 1),
                                        max: m - 1,
                                    },
                                    cong: Congruence::new(m, rem),
                                    non_zero: rem != 0,
                                };
                            }
                            return AbsInt {
                                interval: Interval {
                                    min: if l.interval.min >= 0 { 0 } else { -(m - 1) },
                                    max: m - 1,
                                },
                                cong: Congruence::TOP,
                                non_zero: false,
                            };
                        }
                        AbsInt::top()
                    }
                    BinOp::BitAnd => {
                        // Invertible low-field bitfield unpack `((a << k) | b) & ((1 << k) - 1) == b`:
                        if let Some(lo_expr) = self.simplify_bit_unpack(expr, self_var) {
                            return self.eval_abs_int(&lo_expr, self_var);
                        }
                        if let (Some((lm, lp)), Some((rm, rp))) = (
                            self.eval_bit_mask(left, self_var),
                            self.eval_bit_mask(right, self_var),
                        ) {
                            let lo = (lm & rm) as i128;
                            let mut hi = (lp & rp) as i128;
                            if l.interval.min >= 0 && l.interval.max < hi {
                                hi = l.interval.max;
                            }
                            if r.interval.min >= 0 && r.interval.max < hi {
                                hi = r.interval.max;
                            }
                            if lo <= hi {
                                return AbsInt {
                                    interval: Interval { min: lo, max: hi },
                                    cong: Congruence::TOP,
                                    non_zero: lo > 0,
                                };
                            }
                        }
                        if r.interval.min >= 0 && r.interval.max <= i64::MAX as i128 {
                            return AbsInt {
                                interval: Interval {
                                    min: 0,
                                    max: r.interval.max,
                                },
                                cong: Congruence::TOP,
                                non_zero: false,
                            };
                        }
                        if l.interval.min >= 0 && l.interval.max <= i64::MAX as i128 {
                            return AbsInt {
                                interval: Interval {
                                    min: 0,
                                    max: l.interval.max,
                                },
                                cong: Congruence::TOP,
                                non_zero: false,
                            };
                        }
                        AbsInt::top()
                    }
                    BinOp::BitOr => {
                        if let (Some((lm, lp)), Some((rm, rp))) = (
                            self.eval_bit_mask(left, self_var),
                            self.eval_bit_mask(right, self_var),
                        ) {
                            let poss = lp | rp;
                            if poss <= i64::MAX as u64 {
                                let lo = ((lm | rm) as i128)
                                    .max(l.interval.min.max(r.interval.min));
                                let hi = poss as i128;
                                if lo <= hi {
                                    return AbsInt {
                                        interval: Interval { min: lo, max: hi },
                                        cong: Congruence::TOP,
                                        non_zero: lo > 0,
                                    };
                                }
                            }
                        }
                        AbsInt::top()
                    }
                    BinOp::BitXor => {
                        if let (Some((lm, lp)), Some((rm, rp))) = (
                            self.eval_bit_mask(left, self_var),
                            self.eval_bit_mask(right, self_var),
                        ) {
                            let must = (lm & !rp) | (rm & !lp);
                            let poss = (lp & !rm) | (rp & !lm);
                            if poss <= i64::MAX as u64 && must <= poss {
                                return AbsInt {
                                    interval: Interval {
                                        min: must as i128,
                                        max: poss as i128,
                                    },
                                    cong: Congruence::TOP,
                                    non_zero: must > 0,
                                };
                            }
                        }
                        AbsInt::top()
                    }
                    BinOp::Shr => {
                        if r.interval.min == r.interval.max {
                            let k = r.interval.min;
                            // Signed immediate arithmetic sign-extension `(x << s) >> s` for `s in 1..=63`:
                            // exact output width is `w = 64 - s`, bounded in `[-2^(w-1), 2^(w-1) - 1]`
                            // (e.g., `imm12` `s=52` -> `[-2048, 2047]`, `imm19` `s=45` -> `[-262144, 262143]`).
                            if (1..=63).contains(&k)
                                && let ExprKind::Binary {
                                    op: BinOp::Shl,
                                    left: inner_x,
                                    right: shl_amt,
                                } = &left.kind
                                && self.eval_const_int(shl_amt, self_var) == Some(k)
                            {
                                let w = (64 - k) as u32;
                                let half = 1i128 << (w - 1);
                                let sext_lo = -half;
                                let sext_hi = half - 1;
                                let x_abs = self.eval_abs_int(inner_x, self_var);
                                if x_abs.interval.min >= sext_lo && x_abs.interval.max <= sext_hi {
                                    return x_abs;
                                }
                                return AbsInt {
                                    interval: Interval {
                                        min: sext_lo,
                                        max: sext_hi,
                                    },
                                    cong: Congruence::TOP,
                                    non_zero: false,
                                };
                            }
                            // Invertible high-field bitfield unpack `((a << k) | b) >> k == a`:
                            if (1..=62).contains(&k)
                                && let Some((hi_expr, pack_k, _)) = self.extract_bit_pack(left, self_var)
                                && pack_k == k as u32
                            {
                                return self.eval_abs_int(&hi_expr, self_var);
                            }
                            if (0..=62).contains(&k)
                                && l.interval.min >= i64::MIN as i128
                                && l.interval.max <= i64::MAX as i128
                            {
                                let shift = k as u32;
                                let lo = (l.interval.min as i64) >> shift;
                                let hi = (l.interval.max as i64) >> shift;
                                return AbsInt {
                                    interval: Interval {
                                        min: lo as i128,
                                        max: hi as i128,
                                    },
                                    cong: Congruence::TOP,
                                    non_zero: lo > 0 || hi < 0,
                                };
                            }
                        }
                        AbsInt::top()
                    }
                    BinOp::Shl => {
                        if r.interval.min == r.interval.max {
                            let k = r.interval.min;
                            if (0..=62).contains(&k) && l.interval.min >= 0 {
                                let factor = 1i128 << (k as u32);
                                if let (Some(lo), Some(hi)) = (
                                    l.interval.min.checked_mul(factor),
                                    l.interval.max.checked_mul(factor),
                                ) {
                                    if hi <= i64::MAX as i128 {
                                        return AbsInt {
                                            interval: Interval { min: lo, max: hi },
                                            cong: Congruence::TOP,
                                            non_zero: lo > 0,
                                        };
                                    }
                                }
                            }
                        }
                        AbsInt::top()
                    }
                    _ => AbsInt::top(),
                }
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::GenericInst { expr: inner, .. } = &callee.kind {
                    if matches!(&inner.kind, ExprKind::Ident(n) if n == "refine_cast") && args.len() == 1 {
                        return self.eval_abs_int(&args[0].value, self_var);
                    }
                }
                if let ExprKind::Field { field, .. } = &callee.kind {
                    if matches!(field.as_str(), "len" | "byte_len" | "size") && args.is_empty() {
                        return AbsInt::top().refine_interval(Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        });
                    }
                    if field == "byte_at" && args.len() == 1 {
                        return AbsInt::top().refine_interval(Interval { min: -1, max: 255 });
                    }
                }
                if let ExprKind::Ident(fname) = &callee.kind {
                    // Built-in core domain facts: `len(x) >= 0`, `byte_at(s, i) in [-1, 255]`
                    if fname == "len" && args.len() == 1 {
                        return AbsInt::top().refine_interval(Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        });
                    }
                    if fname == "byte_at" && args.len() == 2 {
                        return AbsInt::top().refine_interval(Interval { min: -1, max: 255 });
                    }
                    // 1. Try exact bounded CTFE if all args evaluate to exact constants!
                    let mut const_args = Vec::new();
                    let mut all_const = true;
                    for a in args {
                        if let Some(v) = self.eval_const_int(&a.value, self_var) {
                            const_args.push(CtfeVal::Int(v));
                        } else if let Some(b) = self.eval_const_bool(&a.value, self_var) {
                            const_args.push(CtfeVal::Bool(b));
                        } else {
                            all_const = false;
                            break;
                        }
                    }
                    if all_const {
                        if let Some(CtfeVal::Int(v)) = self.ctfe_call(fname, &const_args, 256) {
                            return AbsInt::exact(v);
                        }
                    }
                    // 2. Otherwise use callee return-type refinement & `ensures` summary bounds on `result`
                    // (strictly gated outside the caller's recursive SCC to prevent circular soundness bugs!).
                    if let Some(fdecl) = self.resolve_pure_fn(fname, args, self_var) {
                        if !self.rec_cycle_fns.contains(&fdecl.name) {
                            let mut summary_env = L0Env {
                                pure_fns: self.pure_fns.clone(),
                                pure_fn_overloads: self.pure_fn_overloads.clone(),
                                type_aliases: self.type_aliases.clone(),
                                ..Default::default()
                            };
                            if let Some(TypeExpr::Named { name: rty, args: rargs, .. }) = &fdecl.ret_ty {
                                if let Some(alias) = self.type_aliases.get(rty) {
                                    if let Some(pred) = instantiate_alias_predicate(alias, rargs) {
                                        summary_env.assume_expr(&pred, Some("result"));
                                    }
                                }
                            }
                            for ens in &fdecl.ensures {
                                summary_env.assume_expr(ens, Some("result"));
                            }
                            let mut out = summary_env.get_int("result");
                            if fdecl.body.stmts.is_empty()
                                && let Some(body_expr) = &fdecl.body.tail
                                && Self::is_bitwise_mask_expr(body_expr)
                                && let Ok(slots) = resolve_call_args(&fdecl.params, args, Span::default())
                            {
                                let mut next_cycle = self.rec_cycle_fns.clone();
                                next_cycle.insert(fdecl.name.clone());
                                let mut call_env = L0Env {
                                    pure_fns: self.pure_fns.clone(),
                                    pure_fn_overloads: self.pure_fn_overloads.clone(),
                                    type_aliases: self.type_aliases.clone(),
                                    revealed_fns: self.revealed_fns.clone(),
                                    rec_cycle_fns: next_cycle,
                                    ..Default::default()
                                };
                                for (p, s) in fdecl.params.iter().zip(slots.iter()) {
                                    call_env.set_int(p.name.clone(), self.eval_abs_int(&s.arg.value, self_var));
                                    if let Some((am, ap)) = self.eval_bit_mask(&s.arg.value, self_var) {
                                        call_env.set_bit_mask(p.name.clone(), am, ap);
                                    }
                                }
                                if let Some((rm, rp)) = call_env.eval_bit_mask_inner(body_expr, None, 1) {
                                    if rp <= i64::MAX as u64 {
                                        out = out.refine_interval(Interval {
                                            min: rm as i128,
                                            max: rp as i128,
                                        });
                                    }
                                }
                            }
                            return out;
                        }
                    }
                    // 3. Higher-order function value call `f(args)` -> apply declared return refinement!
                    if let Some(TypeExpr::Named { name: rty, args: rargs, .. }) =
                        self.fn_var_ret_tys.get(fname)
                    {
                        if let Some(alias) = self.type_aliases.get(rty) {
                            if let Some(pred) = instantiate_alias_predicate(alias, rargs) {
                                let mut summary_env = L0Env {
                                    pure_fns: self.pure_fns.clone(),
                                    pure_fn_overloads: self.pure_fn_overloads.clone(),
                                    type_aliases: self.type_aliases.clone(),
                                    ..Default::default()
                                };
                                summary_env.assume_expr(&pred, Some("result"));
                                return summary_env.get_int("result");
                            }
                        }
                    }
                }
                AbsInt::top()
            }
            ExprKind::Block(blk) => {
                let Some(benv) = self.eval_block_env(blk, self_var) else {
                    return AbsInt::top();
                };
                if let Some(tail) = &blk.tail {
                    benv.eval_abs_int(tail, self_var)
                } else {
                    AbsInt::top()
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let mut then_env = self.clone();
                then_env.assume_expr(cond, self_var);
                let then_val = then_env
                    .eval_block_env(then_block, self_var)
                    .and_then(|tb_env| then_block.tail.as_deref().map(|e| tb_env.eval_abs_int(e, self_var)))
                    .unwrap_or_else(AbsInt::top);
                if let Some(eb) = else_branch {
                    let mut else_env = self.clone();
                    let neg_cond = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: cond.clone(),
                        },
                        span: cond.span,
                     id: Default::default() };
                    else_env.assume_expr(&neg_cond, self_var);
                    let else_val = else_env.eval_abs_int(eb, self_var);
                    then_val.join(else_val)
                } else {
                    AbsInt::top()
                }
            }
            ExprKind::Match { arms, .. } => {
                let mut joined: Option<AbsInt> = None;
                for arm in arms {
                    // Skip diverging arm blocks (`{ return ... }`, `{ continue }`, `{ break }`)
                    if let ExprKind::Block(b) = &arm.body.kind {
                        if b.tail.is_none()
                            && matches!(
                                b.stmts.last(),
                                Some(Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. })
                            )
                        {
                            continue;
                        }
                    }
                    let mut bound = BTreeSet::new();
                    for pat in &arm.patterns {
                        collect_pattern_bindings(pat, &mut bound);
                    }
                    let av = if bound.is_empty() {
                        self.eval_abs_int(&arm.body, self_var)
                    } else {
                        let mut arm_env = self.clone();
                        for b in &bound {
                            arm_env.remove_var_and_fields(b);
                        }
                        arm_env.eval_abs_int(&arm.body, self_var)
                    };
                    joined = Some(match joined {
                        Some(acc) => acc.join(av),
                        None => av,
                    });
                }
                joined.unwrap_or_else(AbsInt::top)
            }
            _ => AbsInt::top(),
        }
    }

    pub fn eval_const_int(&self, expr: &Expr, self_var: Option<&str>) -> Option<i128> {
        let abs = self.eval_abs_int(expr, self_var);
        if abs.interval.min == abs.interval.max {
            Some(abs.interval.min)
        } else {
            None
        }
    }

    pub fn eval_const_bool(&self, expr: &Expr, self_var: Option<&str>) -> Option<bool> {
        match &expr.kind {
            ExprKind::Bool(b) => Some(*b),
            ExprKind::Ident(s) => self.bools.get(&resolve_self(s, self_var)).copied(),
            _ => match self.check_predicate(expr, self_var) {
                L0Result::Proved => Some(true),
                L0Result::Disproved(_) => Some(false),
                L0Result::Unknown => None,
            },
        }
    }

    /// Check whether `pred` is statically proved or disproved by L0 (<1ms, zero Z3!).
    pub fn check_predicate(&self, pred: &Expr, self_var: Option<&str>) -> L0Result {
        match &pred.kind {
            ExprKind::Bool(true) => L0Result::Proved,
            ExprKind::Bool(false) => L0Result::Disproved("constant `false`".into()),
            ExprKind::Ident(name) => {
                let key = resolve_self(name, self_var);
                match self.bools.get(&key) {
                    Some(true) => L0Result::Proved,
                    Some(false) => L0Result::Disproved(format!("`{}` is known false", key)),
                    None => L0Result::Unknown,
                }
            }
            ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } => match self.check_predicate(inner, self_var) {
                L0Result::Proved => L0Result::Disproved("negated predicate is true".into()),
                L0Result::Disproved(_) => L0Result::Proved,
                L0Result::Unknown => L0Result::Unknown,
            },
            ExprKind::Binary { op, left, right } => match op {
                BinOp::And => match self.check_predicate(left, self_var) {
                    L0Result::Disproved(r) => L0Result::Disproved(r),
                    L0Result::Proved => self.check_predicate(right, self_var),
                    L0Result::Unknown => match self.check_predicate(right, self_var) {
                        L0Result::Disproved(r) => L0Result::Disproved(r),
                        _ => L0Result::Unknown,
                    },
                },
                BinOp::Or => match self.check_predicate(left, self_var) {
                    L0Result::Proved => L0Result::Proved,
                    L0Result::Disproved(r1) => match self.check_predicate(right, self_var) {
                        L0Result::Proved => L0Result::Proved,
                        L0Result::Disproved(r2) => {
                            L0Result::Disproved(format!("both branches false: {}; {}", r1, r2))
                        }
                        L0Result::Unknown => L0Result::Unknown,
                    },
                    L0Result::Unknown => match self.check_predicate(right, self_var) {
                        L0Result::Proved => L0Result::Proved,
                        _ => L0Result::Unknown,
                    },
                },
                BinOp::Implies => {
                    let mut branch = self.clone();
                    branch.assume_expr(left, self_var);
                    branch.check_predicate(right, self_var)
                }
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    self.check_cmp(*op, left, right, self_var)
                }
                _ => L0Result::Unknown,
            },
            ExprKind::Call { callee, args } => {
                if matches!(&callee.kind, ExprKind::Ident(f) if f == "is_finite") && args.len() == 1 {
                    if self.eval_is_finite(&args[0].value, self_var) {
                        return L0Result::Proved;
                    }
                    if let ExprKind::Float(x) = args[0].value.kind {
                        if !x.is_finite() {
                            return L0Result::Disproved("floating-point literal is NaN or Inf".into());
                        }
                    }
                }
                if let Some(ck) = canonical_pred_call(callee, args, self_var) {
                    if self.proved_calls.contains(&ck) {
                        return L0Result::Proved;
                    }
                }
                if let ExprKind::Ident(fname) = &callee.kind {
                    let mut const_args = Vec::new();
                    for a in args {
                        if let Some(v) = self.eval_const_int(&a.value, self_var) {
                            const_args.push(CtfeVal::Int(v));
                        } else if let Some(b) = self.eval_const_bool(&a.value, self_var) {
                            const_args.push(CtfeVal::Bool(b));
                        } else {
                            return L0Result::Unknown;
                        }
                    }
                    if let Some(CtfeVal::Bool(b)) = self.ctfe_call(fname, &const_args, 256) {
                        return if b {
                            L0Result::Proved
                        } else {
                            L0Result::Disproved(format!("evaluated `{}(...) == false`", fname))
                        };
                    }
                }
                L0Result::Unknown
            }
            _ => L0Result::Unknown,
        }
    }

    fn check_cmp(&self, op: BinOp, left: &Expr, right: &Expr, self_var: Option<&str>) -> L0Result {
        // 1. Congruence check for `expr % m == r` or `expr % m != r`
        if let ExprKind::Binary {
            op: BinOp::Mod,
            left: mod_lhs,
            right: mod_rhs,
        } = &left.kind
        {
            if let (Some(m), Some(r)) = (
                self.eval_const_int(mod_rhs, self_var),
                self.eval_const_int(right, self_var),
            ) {
                let lhs_abs = self.eval_abs_int(mod_lhs, self_var);
                if let Some(is_eq) = lhs_abs.cong.implies_mod_eq(m, r) {
                    return match op {
                        BinOp::Eq => {
                            if is_eq {
                                L0Result::Proved
                            } else {
                                L0Result::Disproved(format!(
                                    "congruence mismatch: expected ≡ {} (mod {}), got ≡ {} (mod {})",
                                    r, m, lhs_abs.cong.rem, lhs_abs.cong.modulus
                                ))
                            }
                        }
                        BinOp::Ne => {
                            if !is_eq {
                                L0Result::Proved
                            } else {
                                L0Result::Disproved(format!(
                                    "congruence violation: value is ≡ {} (mod {})",
                                    r, m
                                ))
                            }
                        }
                        _ => L0Result::Unknown,
                    };
                }
            }
        }

        // 2. Multi-hop offset-aware difference bound check (`a + ca <op> b + cb`)
        let is_float_cmp =
            self.expr_is_float(left, self_var) || self.expr_is_float(right, self_var);
        if !is_float_cmp {
            if let (Some((a, ca)), Some((b, cb))) = (
                self.expr_var_offset(left, self_var),
                self.expr_var_offset(right, self_var),
            ) {
                if a == b {
                    let ok = match op {
                        BinOp::Eq => ca == cb,
                        BinOp::Ne => ca != cb,
                        BinOp::Le => ca <= cb,
                        BinOp::Lt => ca < cb,
                        BinOp::Ge => ca >= cb,
                        BinOp::Gt => ca > cb,
                        _ => false,
                    };
                    return if ok {
                        L0Result::Proved
                    } else {
                        L0Result::Disproved(format!("`{} + {} {} {} + {}` is always false", a, ca, op.symbol(), b, cb))
                    };
                }
                if matches!(op, BinOp::Le | BinOp::Lt) {
                    if let Some((bound, _)) = self.diff_path_upper_bound(&a, &b, 4) {
                        // a + ca <= b + cb  <=>  a - b <= cb - ca
                        if let Some(req) = cb.checked_sub(ca) {
                            if (op == BinOp::Le && bound <= req)
                                || (op == BinOp::Lt && req.checked_sub(1).is_some_and(|r1| bound <= r1))
                            {
                                return L0Result::Proved;
                            }
                        }
                    }
                }
                if matches!(op, BinOp::Ge | BinOp::Gt) {
                    if let Some((bound, _)) = self.diff_path_upper_bound(&b, &a, 4) {
                        // a + ca >= b + cb  <=>  b - a <= ca - cb
                        if let Some(req) = ca.checked_sub(cb) {
                            if (op == BinOp::Ge && bound <= req)
                                || (op == BinOp::Gt && req.checked_sub(1).is_some_and(|r1| bound <= r1))
                            {
                                return L0Result::Proved;
                            }
                        }
                    }
                }
                if op == BinOp::Eq {
                    // a + ca == b + cb  <=>  (a - b <= cb - ca) && (b - a <= ca - cb)
                    if let (Some(req_ab), Some(req_ba)) = (cb.checked_sub(ca), ca.checked_sub(cb))
                        && self.diff_path_upper_bound(&a, &b, 4).is_some_and(|(d, _)| d <= req_ab)
                        && self.diff_path_upper_bound(&b, &a, 4).is_some_and(|(d, _)| d <= req_ba)
                    {
                        return L0Result::Proved;
                    }
                }
            } else if let (Some((a, ca)), Some(c)) = (
                self.expr_var_offset(left, self_var),
                self.eval_const_int(right, self_var),
            ) {
                // Relational lower bound: `b >= lo` and `b - a <= d` ==> `a + ca >= lo - d + ca`
                if matches!(op, BinOp::Ge | BinOp::Gt) {
                    let target = if op == BinOp::Gt { c.saturating_add(1) } else { c };
                    for (b, b_abs) in &self.ints {
                        if b == &a || b_abs.interval.min <= (i64::MIN as i128) / 2 {
                            continue;
                        }
                        if let Some((d, _)) = self.diff_path_upper_bound(b, &a, 3) {
                            if let Some(lb) = b_abs.interval.min.checked_sub(d).and_then(|v| v.checked_add(ca)) {
                                if lb >= target {
                                    return L0Result::Proved;
                                }
                            }
                        }
                    }
                }
            }
        } else if let (Some(a), Some(b)) = (
            expr_var_name(left, self_var),
            expr_var_name(right, self_var),
        ) {
            if a == b {
                let may_be_nan = !self.eval_is_finite(left, self_var);
                if may_be_nan {
                    return match op {
                        BinOp::Lt | BinOp::Gt => {
                            L0Result::Disproved(format!("`{} {} {}` is always false", a, op.symbol(), b))
                        }
                        _ => L0Result::Unknown,
                    };
                }
                return match op {
                    BinOp::Eq | BinOp::Le | BinOp::Ge => L0Result::Proved,
                    BinOp::Ne | BinOp::Lt | BinOp::Gt => {
                        L0Result::Disproved(format!("`{} {} {}` is always false", a, op.symbol(), b))
                    }
                    _ => L0Result::Unknown,
                };
            }
            if let Some(&bound) = self.diffs.get(&(a.clone(), b.clone())) {
                match op {
                    BinOp::Le if bound <= 0 => return L0Result::Proved,
                    BinOp::Lt if bound <= -1 => return L0Result::Proved,
                    _ => {}
                }
            }
            if let Some(&bound) = self.diffs.get(&(b.clone(), a.clone())) {
                match op {
                    BinOp::Ge if bound <= 0 => return L0Result::Proved,
                    BinOp::Gt if bound <= -1 => return L0Result::Proved,
                    _ => {}
                }
            }
        }

        // 2b. 2D Row-Major Index In-Bounds Theorem:
        // If `0 <= row < h` and `0 <= col < w`, then `row * w + col < w * h` (and `< bound` whenever `bound >= w * h`)!
        if !is_float_cmp {
            // 2a. Exact RREF Affine Linear Equality Prover (`avail + reserved == total`, `old(...)` conservation)
            if !self.linear_eqs.is_empty() {
                if let (Some(lf), Some(rf)) = (
                    Self::extract_linear_form(left, self_var),
                    Self::extract_linear_form(right, self_var),
                ) {
                    if let Some(diff) = Self::sub_linear_forms(&lf, &rf) {
                        if let Some(red) = self.reduce_linear_form(&diff) {
                            let vars: Vec<(&String, &i128)> =
                                red.iter().filter(|(k, v)| !k.is_empty() && **v != 0).collect();
                            let c0 = red.get("").copied().unwrap_or(0);
                            if vars.is_empty() {
                                return match op {
                                    BinOp::Eq => {
                                        if c0 == 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear equality refuted in L0".into())
                                        }
                                    }
                                    BinOp::Ne => {
                                        if c0 != 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear inequality refuted in L0".into())
                                        }
                                    }
                                    BinOp::Le => {
                                        if c0 <= 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear bound refuted in L0".into())
                                        }
                                    }
                                    BinOp::Lt => {
                                        if c0 < 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear bound refuted in L0".into())
                                        }
                                    }
                                    BinOp::Ge => {
                                        if c0 >= 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear bound refuted in L0".into())
                                        }
                                    }
                                    BinOp::Gt => {
                                        if c0 > 0 {
                                            L0Result::Proved
                                        } else {
                                            L0Result::Disproved("linear bound refuted in L0".into())
                                        }
                                    }
                                    _ => L0Result::Unknown,
                                };
                            } else if vars.len() == 2 {
                                // Check if `red` has the form `k * (u - v) + c0` with `k > 0` (so `u - v` bound decides!)
                                let (k1, &c1) = vars[0];
                                let (k2, &c2) = vars[1];
                                if c1.checked_add(c2) == Some(0) && c1 != 0 {
                                    let (u, v, scale) = if c1 > 0 {
                                        (k1.as_str(), k2.as_str(), c1)
                                    } else {
                                        (k2.as_str(), k1.as_str(), c2)
                                    };
                                    // `red = scale * (u - v) + c0`, with `scale > 0`.
                                    if matches!(op, BinOp::Ge | BinOp::Gt) {
                                        // Need `scale * (u - v) + c0 >= 0` (or `> 0`), i.e., `scale * (v - u) <= c0` (or `< c0`).
                                        if let Some((d, _)) = self.diff_path_upper_bound(v, u, 3) {
                                            if let Some(lhs_ub) = scale.checked_mul(d) {
                                                if (op == BinOp::Ge && lhs_ub <= c0)
                                                    || (op == BinOp::Gt && lhs_ub < c0)
                                                {
                                                    return L0Result::Proved;
                                                }
                                            }
                                        }
                                    } else if matches!(op, BinOp::Le | BinOp::Lt) {
                                        // Need `scale * (u - v) + c0 <= 0` (or `< 0`).
                                        if let Some((d, _)) = self.diff_path_upper_bound(u, v, 3) {
                                            if let Some(lhs_ub) =
                                                scale.checked_mul(d).and_then(|x| x.checked_add(c0))
                                            {
                                                if (op == BinOp::Le && lhs_ub <= 0)
                                                    || (op == BinOp::Lt && lhs_ub < 0)
                                                {
                                                    return L0Result::Proved;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if op == BinOp::Lt && self.try_prove_2d_index_lt(left, right, self_var) {
                return L0Result::Proved;
            }
            if op == BinOp::Gt && self.try_prove_2d_index_lt(right, left, self_var) {
                return L0Result::Proved;
            }
        }

        // 2c. Float interval comparison check (`NonNegFloat` / `FiniteFloat` bounds in <0.01ms!)
        if is_float_cmp {
            let cmp_prec = Self::combine_float_prec(
                self.expr_float_prec(left, self_var),
                self.expr_float_prec(right, self_var),
            );
            if cmp_prec == Some(FloatPrec::SubF32) {
                return L0Result::Unknown;
            }
            let cmp_sk = match cmp_prec {
                Some(FloatPrec::F32) => Some(ScalarKind::F32),
                _ => Some(ScalarKind::F64),
            };
            if let (Some((l0, l1)), Some((r0, r1))) = (
                self.eval_abs_float_with_prec(left, self_var, cmp_sk),
                self.eval_abs_float_with_prec(right, self_var, cmp_sk),
            ) {
                match op {
                    BinOp::Ge if l0 >= r1 => return L0Result::Proved,
                    BinOp::Gt if l0 > r1 => return L0Result::Proved,
                    BinOp::Le if l1 <= r0 => return L0Result::Proved,
                    BinOp::Lt if l1 < r0 => return L0Result::Proved,
                    _ => {}
                }
            }
            // Never fall through to integer `eval_abs_int` for floating-point comparisons!
            return L0Result::Unknown;
        }

        // 3. Interval check
        let l = self.eval_abs_int(left, self_var);
        let r = self.eval_abs_int(right, self_var);
        let li = l.interval;
        let ri = r.interval;

        match op {
            BinOp::Lt => {
                if li.max < ri.min {
                    L0Result::Proved
                } else if li.min >= ri.max {
                    L0Result::Disproved(format!("`{} < {}` is false", li.min, ri.max))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Le => {
                if li.max <= ri.min {
                    L0Result::Proved
                } else if li.min > ri.max {
                    L0Result::Disproved(format!("`{} <= {}` is false", li.min, ri.max))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Gt => {
                if li.min > ri.max {
                    L0Result::Proved
                } else if li.max <= ri.min {
                    L0Result::Disproved(format!("`{} > {}` is false", li.max, ri.min))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Ge => {
                if li.min >= ri.max {
                    L0Result::Proved
                } else if li.max < ri.min {
                    L0Result::Disproved(format!("`{} >= {}` is false", li.max, ri.min))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Eq => {
                // Bitfield pack/unpack invertibility & in-range sign-extension identity in `L0Fast`:
                // e.g. `((a << k) | b) >> k == a`, `((a << k) | b) & ((1 << k) - 1) == b`, `((x << s) >> s) == x`.
                let l_eff = self.simplify_bit_unpack(left, self_var);
                let r_eff = self.simplify_bit_unpack(right, self_var);
                if l_eff.is_some() || r_eff.is_some() {
                    let le = l_eff.as_ref().unwrap_or(left);
                    let re = r_eff.as_ref().unwrap_or(right);
                    if le.kind == re.kind
                        || (expr_var_name(le, self_var).is_some()
                            && expr_var_name(le, self_var) == expr_var_name(re, self_var))
                    {
                        return L0Result::Proved;
                    }
                    if let (Some(lf), Some(rf)) = (
                        Self::extract_linear_form(le, self_var),
                        Self::extract_linear_form(re, self_var),
                    ) && let Some(diff) = Self::sub_linear_forms(&lf, &rf)
                        && self.linear_implies_zero(&diff)
                    {
                        return L0Result::Proved;
                    }
                }
                if li.min == li.max && ri.min == ri.max && li.min == ri.min {
                    L0Result::Proved
                } else if li.max < ri.min || ri.max < li.min {
                    L0Result::Disproved(format!(
                        "disjoint intervals `[{}..={}] == [{}..={}]`",
                        li.min, li.max, ri.min, ri.max
                    ))
                } else {
                    L0Result::Unknown
                }
            }
            BinOp::Ne => {
                if (ri.min == 0 && ri.max == 0 && l.non_zero)
                    || (li.min == 0 && li.max == 0 && r.non_zero)
                    || li.max < ri.min
                    || ri.max < li.min
                {
                    L0Result::Proved
                } else if li.min == li.max && ri.min == ri.max && li.min == ri.min {
                    L0Result::Disproved(format!("`{} != {}` is false", li.min, ri.min))
                } else {
                    L0Result::Unknown
                }
            }
            _ => L0Result::Unknown,
        }
    }

}

fn canonical_pred_call(callee: &Expr, args: &[CallArg], self_var: Option<&str>) -> Option<String> {
    let ExprKind::Ident(fname) = &callee.kind else {
        return None;
    };
    if args.iter().any(|a| a.name.is_some()) {
        return None;
    }
    let mut parts = Vec::with_capacity(args.len());
    for a in args {
        if let Some(v) = expr_var_name(&a.value, self_var) {
            parts.push(v);
        } else if let ExprKind::Int(n) = &a.value.kind {
            parts.push(n.to_string());
        } else {
            return None;
        }
    }
    Some(format!("{}({})", fname, parts.join(",")))
}

fn resolve_self(name: &str, self_var: Option<&str>) -> String {
    if name == "self" {
        self_var.unwrap_or("self").to_string()
    } else {
        name.to_string()
    }
}

pub fn expr_var_name(expr: &Expr, self_var: Option<&str>) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(resolve_self(s, self_var)),
        ExprKind::Field { target, field } => {
            let base = expr_var_name(target, self_var)?;
            Some(format!("{}.{}", base, field))
        }
        ExprKind::TupleIndex { target, index } => {
            let base = expr_var_name(target, self_var)?;
            Some(format!("{}.{}", base, index))
        }
        ExprKind::Old(inner) => {
            let base = expr_var_name(inner, self_var)?;
            Some(format!("old__{}", base.replace('.', "__")))
        }
        ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(s) if s == "len") && args.len() == 1 =>
        {
            let target = expr_var_name(&args[0].value, self_var)?;
            Some(format!("__len__{}", target.replace('.', "__")))
        }
        ExprKind::Call { callee, args } if args.is_empty() => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if matches!(field.as_str(), "len" | "byte_len") {
                    let t = expr_var_name(target, self_var)?;
                    return Some(format!("__len__{}", t.replace('.', "__")));
                }
            }
            None
        }
        _ => None,
    }
}

