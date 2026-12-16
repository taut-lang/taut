//! In-Process `grind` Decision Engine for `L0Fast` (`S3`):
//! 1. **Certificate-Producing Rational Farkas / Fourier-Motzkin Solver** over `ints`, `diffs`,
//!    `linear_eqs`, `linear_ineqs`, and sound non-negative constant division/shift/mod linearization
//!    (`a >= 0, d >= 2 => d*q <= a <= d*q + d - 1`), emitting independently verified
//!    `KernelRule::FarkasUnsat` certificates!
//! 2. **CutSat Integer Divisibility Tightening** (exact GCD cuts `sum (g*c_j) x_j <= b => sum c_j x_j <= floor(b/g)`)
//!    for integer-only parity/divisibility obligations (`2*k != 2*m + 1`) when rational Farkas is insufficient.
//! 3. **In-Process EUF Congruence Closure** over ground equalities, symmetric zero-diffs,
//!    exact constants, and pure function/operator terms, emitting independently verified
//!    `KernelRule::EufUnsat` certificates!

use super::*;
use crate::proof_kernel::{FarkasLinearLe, KernelRule, verify_kernel_rule};

/// Maximum linear inequalities kept in `L0Env::linear_ineqs`.
const MAX_LINEAR_INEQS: usize = 48;
/// Maximum EUF ground equalities kept in `L0Env::euf_eqs`.
const MAX_EUF_EQS: usize = 48;
/// Maximum variables in a localized Fourier-Motzkin subproblem.
const MAX_FM_VARS: usize = 24;
/// Maximum active rows during Fourier-Motzkin elimination.
const MAX_FM_ROWS: usize = 160;
/// Maximum pairwise combinations per eliminated variable.
const MAX_FM_PAIRS: usize = 64;

#[derive(Debug, Clone)]
struct FmRow {
    /// Non-zero variable coefficients for `sum c_j * x_j <= rhs`.
    terms: BTreeMap<String, i128>,
    rhs: i128,
    /// Sparse `(orig_constraint_idx, positive_multiplier)` tracking exact Farkas provenance.
    prov: Vec<(usize, i128)>,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.saturating_abs();
    b = b.saturating_abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn merge_prov(
    p1: &[(usize, i128)],
    m1: i128,
    p2: &[(usize, i128)],
    m2: i128,
) -> Option<Vec<(usize, i128)>> {
    let mut map: BTreeMap<usize, i128> = BTreeMap::new();
    for &(idx, c) in p1 {
        let prod = c.checked_mul(m1)?;
        if prod != 0 {
            let e = map.entry(idx).or_insert(0);
            *e = e.checked_add(prod)?;
        }
    }
    for &(idx, c) in p2 {
        let prod = c.checked_mul(m2)?;
        if prod != 0 {
            let e = map.entry(idx).or_insert(0);
            *e = e.checked_add(prod)?;
        }
    }
    let mut out: Vec<(usize, i128)> = map.into_iter().filter(|(_, v)| *v > 0).collect();
    if out.is_empty() {
        return None;
    }
    out.sort_unstable_by_key(|(idx, _)| *idx);
    Some(out)
}

fn reduce_fm_row_by_prov_gcd(row: &mut FmRow) {
    let mut g = 0i128;
    for &(_, lam) in &row.prov {
        g = gcd_i128(g, lam);
        if g == 1 {
            return;
        }
    }
    if g > 1 {
        let all_divisible = row.rhs % g == 0 && row.terms.values().all(|&c| c % g == 0);
        if all_divisible {
            row.rhs /= g;
            for c in row.terms.values_mut() {
                *c /= g;
            }
            for (_, lam) in &mut row.prov {
                *lam /= g;
            }
        }
    }
}

/// Strictly injective, unforgeable canonical synthetic variable name for `floor(a_lin / d)`.
/// Uses the `$div:` prefix (cannot appear in any user Taut identifier) and exact length-prefixed
/// raw keys so e.g. `x_1_y / 2` (`$div:2:c=0;5:x_1_y=1`) and `(x + y) / 2`
/// (`$div:2:c=0;1:x=1;1:y=1`) can NEVER collide.
fn canonical_div_var_name(a_lin: &BTreeMap<String, i128>, d: i128) -> String {
    let c0 = a_lin.get("").copied().unwrap_or(0);
    let mut s = format!("$div:{}:c={}", d, c0);
    for (k, &v) in a_lin {
        if !k.is_empty() && v != 0 {
            s.push_str(&format!(";{}:{}={}", k.len(), k, v));
        }
    }
    s
}

/// Checks whether `s` is a valid ground EUF term symbol / leaf accepted by `proof_kernel`.
fn is_valid_euf_ident(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
}

fn euf_term_mentions_var_where<F: Fn(&str) -> bool>(term: &str, pred: &F) -> bool {
    let bytes = term.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'.' | b'-') {
            let start = i;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'.' | b'-'))
            {
                i += 1;
            }
            // Only treat leaf tokens (not followed immediately by '(') as variable/field references.
            let mut j = i;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            let is_fn_sym = j < bytes.len() && bytes[j] == b'(';
            if !is_fn_sym {
                if let Ok(tok) = std::str::from_utf8(&bytes[start..i]) {
                    if pred(tok) {
                        return true;
                    }
                }
            }
        } else {
            i += 1;
        }
    }
    false
}

fn rename_euf_term_var(term: &str, old_sym: &str, new_sym: &str) -> String {
    let bytes = term.as_bytes();
    let mut out = String::with_capacity(term.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'.' | b'-') {
            let start = i;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'.' | b'-'))
            {
                i += 1;
            }
            let mut j = i;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            let is_fn_sym = j < bytes.len() && bytes[j] == b'(';
            let tok = &term[start..i];
            if !is_fn_sym {
                if let Some(renamed) = rename_key_var(tok, old_sym, new_sym) {
                    out.push_str(&renamed);
                } else {
                    out.push_str(tok);
                }
            } else {
                out.push_str(tok);
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

impl L0Env {
    /// Extracts a linear form (`sum c_j * x_j + c0`) while soundly linearizing integer
    /// division `a / d`, right shift `a >> k`, and modulo `a % d` for constant `d >= 2`
    /// whenever `a` is statically proved non-negative (`eval_abs_int(a).interval.min >= 0`).
    ///
    /// Appends the exact linear inequalities `d * q - a <= 0` and `a - d * q - (d - 1) <= 0`
    /// into `extra_ineqs` (using the `row[""] + sum row[k]*k <= 0` convention).
    pub(super) fn extract_linear_form_with_divs(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        extra_ineqs: &mut Vec<BTreeMap<String, i128>>,
    ) -> Option<BTreeMap<String, i128>> {
        match &expr.kind {
            ExprKind::Int(n) => {
                let mut m = BTreeMap::new();
                if *n != 0 {
                    m.insert(String::new(), *n as i128);
                }
                Some(m)
            }
            ExprKind::Ident(_) | ExprKind::Field { .. } | ExprKind::Old(_) | ExprKind::Call { .. } => {
                if let Some(arg0) = self.distinct_ctor_arg(expr) {
                    return self.extract_linear_form_with_divs(arg0, self_var, extra_ineqs);
                }
                if let ExprKind::Call { callee, args } = &expr.kind
                    && args.is_empty()
                    && let ExprKind::Field { target, field } = &callee.kind
                    && (field == "raw" || field == "tag")
                {
                    return self.extract_linear_form_with_divs(target, self_var, extra_ineqs);
                }
                let k = expr_var_name(expr, self_var)?;
                let mut m = BTreeMap::new();
                m.insert(k, 1);
                Some(m)
            }
            ExprKind::Cast { expr: inner, ty, .. } => {
                if let Some(sk) = self.resolve_base_scalar(ty)
                    && sk.is_int()
                    && let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128())
                {
                    let iv = self.eval_abs_int(inner, self_var).interval;
                    if iv.min >= lo && iv.max <= hi {
                        return self.extract_linear_form_with_divs(inner, self_var, extra_ineqs);
                    }
                }
                None
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => {
                let mut m = self.extract_linear_form_with_divs(inner, self_var, extra_ineqs)?;
                for v in m.values_mut() {
                    *v = v.checked_neg()?;
                }
                Some(m)
            }
            ExprKind::Block(b) if b.stmts.is_empty() => {
                self.extract_linear_form_with_divs(b.tail.as_deref()?, self_var, extra_ineqs)
            }
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Add => {
                    let mut l = self.extract_linear_form_with_divs(left, self_var, extra_ineqs)?;
                    let r = self.extract_linear_form_with_divs(right, self_var, extra_ineqs)?;
                    for (k, v) in r {
                        let e = l.entry(k).or_insert(0);
                        *e = e.checked_add(v)?;
                    }
                    l.retain(|_, v| *v != 0);
                    Some(l)
                }
                BinOp::Sub => {
                    let l = self.extract_linear_form_with_divs(left, self_var, extra_ineqs)?;
                    let r = self.extract_linear_form_with_divs(right, self_var, extra_ineqs)?;
                    Self::sub_linear_forms(&l, &r)
                }
                BinOp::Mul => {
                    let l = self.extract_linear_form_with_divs(left, self_var, extra_ineqs)?;
                    let r = self.extract_linear_form_with_divs(right, self_var, extra_ineqs)?;
                    let l_const = l.keys().all(|k| k.is_empty());
                    let r_const = r.keys().all(|k| k.is_empty());
                    if l_const {
                        let c = l.get("").copied().unwrap_or(0);
                        let mut out = BTreeMap::new();
                        if c != 0 {
                            for (k, v) in r {
                                out.insert(k, v.checked_mul(c)?);
                            }
                        }
                        Some(out)
                    } else if r_const {
                        let c = r.get("").copied().unwrap_or(0);
                        let mut out = BTreeMap::new();
                        if c != 0 {
                            for (k, v) in l {
                                out.insert(k, v.checked_mul(c)?);
                            }
                        }
                        Some(out)
                    } else {
                        None
                    }
                }
                BinOp::Div | BinOp::Shr | BinOp::Mod => {
                    let d = match op {
                        BinOp::Div | BinOp::Mod => {
                            let v = self.eval_const_int(right, self_var)?;
                            if !(2..=1_000_000).contains(&v) {
                                return None;
                            }
                            v
                        }
                        BinOp::Shr => {
                            let k = self.eval_const_int(right, self_var)?;
                            if !(1..=20).contains(&k) {
                                return None;
                            }
                            1i128 << (k as u32)
                        }
                        _ => unreachable!(),
                    };
                    if self.eval_abs_int(left, self_var).interval.min < 0 {
                        return None;
                    }
                    let a_lin = self.extract_linear_form_with_divs(left, self_var, extra_ineqs)?;
                    let q_var = canonical_div_var_name(&a_lin, d);
                    // Constraint 1: `d * q_var - a_lin <= 0`
                    let mut c1 = BTreeMap::new();
                    c1.insert(q_var.clone(), d);
                    for (k, &v) in &a_lin {
                        let e = c1.entry(k.clone()).or_insert(0);
                        *e = e.checked_sub(v)?;
                    }
                    c1.retain(|_, v| *v != 0);
                    // Constraint 2: `a_lin - d * q_var - (d - 1) <= 0`
                    let mut c2 = a_lin.clone();
                    {
                        let e = c2.entry(q_var.clone()).or_insert(0);
                        *e = e.checked_sub(d)?;
                    }
                    {
                        let e = c2.entry(String::new()).or_insert(0);
                        *e = e.checked_sub(d - 1)?;
                    }
                    c2.retain(|_, v| *v != 0);
                    extra_ineqs.push(c1);
                    extra_ineqs.push(c2);
                    if *op == BinOp::Mod {
                        // `a % d == a - d * q_var`
                        let mut rem = a_lin;
                        let e = rem.entry(q_var).or_insert(0);
                        *e = e.checked_sub(d)?;
                        rem.retain(|_, v| *v != 0);
                        Some(rem)
                    } else {
                        let mut out = BTreeMap::new();
                        out.insert(q_var, 1);
                        Some(out)
                    }
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Records a linear inequality `row[""] + sum_{k != ""} row[k] * k <= 0` into `self.linear_ineqs`.
    pub fn record_linear_ineq(&mut self, mut row: BTreeMap<String, i128>) {
        row.retain(|_, v| *v != 0);
        let var_count = row.keys().filter(|k| !k.is_empty()).count();
        if var_count == 0 {
            return;
        }
        // Normalize positive GCD (preserve inequality direction: divide only by positive `g > 1`
        // that divides all variable coefficients AND constant term, or tighten constant via
        // `c0_new = (c0 + g - 1) / g` — wait: keep exact rational GCD so Farkas stays 100% rational!).
        let mut g = 0i128;
        for &v in row.values() {
            g = gcd_i128(g, v);
        }
        if g > 1 {
            for v in row.values_mut() {
                *v /= g;
            }
        }
        let c0 = row.get("").copied().unwrap_or(0);
        // Check if an existing row has identical variable terms; keep the tighter constant (larger `c0`).
        for existing in &mut self.linear_ineqs {
            let ex_c0 = existing.get("").copied().unwrap_or(0);
            let same_vars = existing.iter().filter(|(k, _)| !k.is_empty()).count() == var_count
                && row
                    .iter()
                    .filter(|(k, _)| !k.is_empty())
                    .all(|(k, v)| existing.get(k) == Some(v));
            if same_vars {
                if c0 > ex_c0 {
                    if c0 == 0 {
                        existing.remove("");
                    } else {
                        existing.insert(String::new(), c0);
                    }
                }
                return;
            }
        }
        if self.linear_ineqs.len() < MAX_LINEAR_INEQS {
            self.linear_ineqs.push(row);
        }
    }

    /// Records linear inequality facts from a comparison `left <op> right`, including
    /// non-negative constant division/shift/mod linearization (`i < n / 2`, `p == (i - 1) / 2`).
    /// Any temporary synthetic `__div*` variables are immediately projected out via Fourier-Motzkin
    /// so `self.linear_ineqs` ONLY ever stores inequalities over real program variables (sound under mutation!).
    pub(super) fn assume_linear_ineq_cmp(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) {
        if !matches!(op, BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt | BinOp::Eq) {
            return;
        }
        let mut extra = Vec::new();
        let (Some(lf), Some(rf)) = (
            self.extract_linear_form_with_divs(left, self_var, &mut extra),
            self.extract_linear_form_with_divs(right, self_var, &mut extra),
        ) else {
            return;
        };
        let Some(diff) = Self::sub_linear_forms(&lf, &rf) else {
            return;
        };
        let var_count = diff.keys().filter(|k| !k.is_empty()).count();
        if var_count == 0 {
            return;
        }
        let has_synth = !extra.is_empty() || diff.keys().any(|k| k.starts_with("$div:"));
        if has_synth {
            let mut tmp = L0Env::default();
            for ineq in extra {
                tmp.record_linear_ineq(ineq);
            }
            match op {
                BinOp::Le => tmp.record_linear_ineq(diff),
                BinOp::Lt => {
                    let mut r = diff;
                    if let Some(nc) = r.get("").copied().unwrap_or(0).checked_add(1) {
                        r.insert(String::new(), nc);
                        tmp.record_linear_ineq(r);
                    }
                }
                BinOp::Ge => {
                    if let Some(neg) = Self::sub_linear_forms(&rf, &lf) {
                        tmp.record_linear_ineq(neg);
                    }
                }
                BinOp::Gt => {
                    if let Some(mut neg) = Self::sub_linear_forms(&rf, &lf)
                        && let Some(nc) = neg.get("").copied().unwrap_or(0).checked_add(1)
                    {
                        neg.insert(String::new(), nc);
                        tmp.record_linear_ineq(neg);
                    }
                }
                BinOp::Eq => {
                    tmp.record_linear_ineq(diff);
                    if let Some(neg) = Self::sub_linear_forms(&rf, &lf) {
                        tmp.record_linear_ineq(neg);
                    }
                }
                _ => {}
            }
            tmp.eliminate_linear_ineqs_where(|k| k.starts_with("$div:"));
            for row in tmp.linear_ineqs {
                if !row.keys().any(|k| k.starts_with("$div:")) {
                    self.record_linear_ineq(row);
                }
            }
            return;
        }
        // Only record non-trivial multi-variable or scaled inequalities (single `1*x` or `x - y`
        // are already handled by `ints` and `diffs`).
        let is_simple_diff = var_count == 2
            && diff
                .iter()
                .filter(|(k, _)| !k.is_empty())
                .all(|(_, &v)| v == 1 || v == -1)
            && diff
                .iter()
                .filter(|(k, _)| !k.is_empty())
                .map(|(_, &v)| v)
                .sum::<i128>()
                == 0;
        if var_count == 1 || is_simple_diff {
            return;
        }
        match op {
            BinOp::Le => self.record_linear_ineq(diff),
            BinOp::Lt => {
                let mut r = diff;
                if let Some(nc) = r.get("").copied().unwrap_or(0).checked_add(1) {
                    r.insert(String::new(), nc);
                    self.record_linear_ineq(r);
                }
            }
            BinOp::Ge => {
                if let Some(neg) = Self::sub_linear_forms(&rf, &lf) {
                    self.record_linear_ineq(neg);
                }
            }
            BinOp::Gt => {
                if let Some(mut neg) = Self::sub_linear_forms(&rf, &lf)
                    && let Some(nc) = neg.get("").copied().unwrap_or(0).checked_add(1)
                {
                    neg.insert(String::new(), nc);
                    self.record_linear_ineq(neg);
                }
            }
            _ => {}
        }
    }

    pub(super) fn eliminate_linear_ineq_var_matching(&mut self, name: &str) {
        self.eliminate_linear_ineqs_where(|k| key_matches_var(k, name));
    }

    pub(super) fn eliminate_linear_ineq_exact_var(&mut self, name: &str) {
        self.eliminate_linear_ineqs_where(|k| k == name);
    }

    fn eliminate_linear_ineqs_where<F: Fn(&str) -> bool>(&mut self, pred: F) {
        if self.linear_ineqs.is_empty() {
            return;
        }
        let mut to_elim: Vec<String> = Vec::new();
        for row in &self.linear_ineqs {
            for k in row.keys() {
                if !k.is_empty() && pred(k) && !to_elim.contains(k) {
                    to_elim.push(k.clone());
                }
            }
        }
        if to_elim.is_empty() {
            return;
        }
        let mut rows = std::mem::take(&mut self.linear_ineqs);
        for v in to_elim {
            let mut pos = Vec::new();
            let mut neg = Vec::new();
            let mut keep = Vec::new();
            for r in rows {
                let c = r.get(&v).copied().unwrap_or(0);
                if c > 0 {
                    pos.push((c, r));
                } else if c < 0 {
                    neg.push((-c, r));
                } else {
                    keep.push(r);
                }
            }
            if pos.len().saturating_mul(neg.len()) <= 24 {
                for (a, pr) in &pos {
                    for (b, nr) in &neg {
                        let g = gcd_i128(*a, *b);
                        let mp = b / g;
                        let mn = a / g;
                        let mut comb = BTreeMap::new();
                        let mut ok = true;
                        for (k, &cv) in pr {
                            if let Some(p) = cv.checked_mul(mp) {
                                *comb.entry(k.clone()).or_insert(0) += p;
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            for (k, &cv) in nr {
                                if let Some(p) = cv.checked_mul(mn) {
                                    let e = comb.entry(k.clone()).or_insert(0);
                                    if let Some(s) = e.checked_add(p) {
                                        *e = s;
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok {
                            comb.retain(|_, cv| *cv != 0);
                            if comb.keys().any(|k| !k.is_empty()) && keep.len() < MAX_LINEAR_INEQS {
                                keep.push(comb);
                            }
                        }
                    }
                }
            }
            rows = keep;
        }
        for r in rows {
            self.record_linear_ineq(r);
        }
    }

    pub(super) fn rename_linear_ineqs(&mut self, old_sym: &str, new_sym: &str) {
        let old = std::mem::take(&mut self.linear_ineqs);
        for row in old {
            let mut nrow = BTreeMap::new();
            let mut ok = true;
            for (k, c) in row {
                let nk = if k.is_empty() {
                    k
                } else {
                    rename_key_var(&k, old_sym, new_sym).unwrap_or(k)
                };
                let e = nrow.entry(nk).or_insert(0i128);
                if let Some(s) = (*e).checked_add(c) {
                    *e = s;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                self.record_linear_ineq(nrow);
            }
        }
    }

    /// Shifts `self.linear_ineqs` soundly across an overflow-free `var = var + delta`.
    pub fn shift_linear_ineqs_for_var(&self, var: &str, delta: i128) -> Vec<BTreeMap<String, i128>> {
        let mut out = Vec::new();
        for row in &self.linear_ineqs {
            if let Some(&cv) = row.get(var) {
                if cv == 0 {
                    continue;
                }
                let mut nrow = row.clone();
                if let Some(shift) = cv.checked_mul(delta)
                    && let Some(new_c0) = nrow.get("").copied().unwrap_or(0).checked_sub(shift)
                {
                    if new_c0 == 0 {
                        nrow.remove("");
                    } else {
                        nrow.insert(String::new(), new_c0);
                    }
                    out.push(nrow);
                }
            }
        }
        out
    }

    /// Computes post-assignment linear inequalities for `var = var / d` (`d >= 2`, pre-`var >= 0`)
    /// by linking `d * var_new <= var_old <= d * var_new + (d - 1)` against pre-assignment
    /// equalities (`linear_eqs`), `diffs`, and `linear_ineqs`, then eliminating `var_old`.
    pub fn compute_div_self_linear_ineqs(&self, var: &str, d: i128) -> Vec<BTreeMap<String, i128>> {
        if !(2..=1_000_000).contains(&d) || self.get_int(var).interval.min < 0 {
            return Vec::new();
        }
        let prev = {
            let mut idx = 0usize;
            loop {
                let cand = format!("$prev_div_{}", idx);
                let used = self.linear_ineqs.iter().any(|r| r.contains_key(&cand))
                    || self.diffs.keys().any(|(a, b)| a == &cand || b == &cand)
                    || self.linear_eqs.iter().any(|(_, r)| r.contains_key(&cand));
                if !used {
                    break cand;
                }
                idx += 1;
            }
        };
        let prev_ref = prev.as_str();
        let mut tmp = L0Env::default();
        // Copy inequalities mentioning `var` (renaming `var -> prev_ref`).
        for row in &self.linear_ineqs {
            if row.contains_key(var) {
                let mut nr = BTreeMap::new();
                for (k, &v) in row {
                    nr.insert(if k == var { prev_ref.to_string() } else { k.clone() }, v);
                }
                tmp.record_linear_ineq(nr);
            }
        }
        // Copy diffs involving `var` (e.g., `var <= __dec_entry` and `__dec_entry <= var`).
        for ((a, b), &w) in &self.diffs {
            if a == var || b == var {
                let mut nr = BTreeMap::new();
                let na = if a == var { prev_ref.to_string() } else { a.clone() };
                let nb = if b == var { prev_ref.to_string() } else { b.clone() };
                if na != nb && let Some(nw) = w.checked_neg() {
                    nr.insert(na, 1);
                    nr.insert(nb, -1);
                    if nw != 0 {
                        nr.insert(String::new(), nw);
                    }
                    tmp.record_linear_ineq(nr);
                }
            }
        }
        // Copy linear equalities mentioning `var` as pairs of inequalities.
        for (_, row) in &self.linear_eqs {
            if row.contains_key(var) {
                let mut pos = BTreeMap::new();
                let mut neg = BTreeMap::new();
                let mut ok = true;
                for (k, &v) in row {
                    let nk = if k == var { prev_ref.to_string() } else { k.clone() };
                    pos.insert(nk.clone(), v);
                    if let Some(nv) = v.checked_neg() {
                        neg.insert(nk, nv);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    tmp.record_linear_ineq(pos);
                    tmp.record_linear_ineq(neg);
                }
            }
        }
        // Add `d * var - prev <= 0` and `prev - d * var - (d - 1) <= 0`.
        let mut lo_row = BTreeMap::new();
        lo_row.insert(var.to_string(), d);
        lo_row.insert(prev_ref.to_string(), -1);
        tmp.record_linear_ineq(lo_row);

        let mut hi_row = BTreeMap::new();
        hi_row.insert(prev_ref.to_string(), 1);
        hi_row.insert(var.to_string(), -d);
        hi_row.insert(String::new(), -(d - 1));
        tmp.record_linear_ineq(hi_row);

        // Strict decrease theorem for all integers `v >= 1, d >= 2`: `v / d <= v - 1`.
        if self.get_int(var).interval.min >= 1 {
            let mut dec_row = BTreeMap::new();
            dec_row.insert(var.to_string(), 1);
            dec_row.insert(prev_ref.to_string(), -1);
            dec_row.insert(String::new(), 1);
            tmp.record_linear_ineq(dec_row);
        }

        tmp.eliminate_linear_ineq_exact_var(prev_ref);
        tmp.linear_ineqs
    }

    /// Formats an expression as a canonical ground first-order EUF term accepted by `proof_kernel`.
    pub fn expr_to_euf_term_str(&self, expr: &Expr, self_var: Option<&str>, depth: usize) -> Option<String> {
        if depth > 10 {
            return None;
        }
        match &expr.kind {
            ExprKind::Int(n) => Some(n.to_string()),
            ExprKind::Bool(b) => Some(if *b { "true".into() } else { "false".into() }),
            ExprKind::Ident(n) => {
                let k = resolve_self(n, self_var);
                is_valid_euf_ident(&k).then_some(k)
            }
            ExprKind::Old(_) => {
                let k = expr_var_name(expr, self_var)?;
                is_valid_euf_ident(&k).then_some(k)
            }
            ExprKind::Field { target, field } => {
                if let Some(k) = expr_var_name(expr, self_var)
                    && is_valid_euf_ident(&k)
                {
                    return Some(k);
                }
                if is_valid_euf_ident(field) && !field.contains('.') && !field.contains('-') {
                    let t = self.expr_to_euf_term_str(target, self_var, depth + 1)?;
                    return Some(format!("fld.{}({})", field, t));
                }
                None
            }
            ExprKind::Index { target, index } => {
                let t = self.expr_to_euf_term_str(target, self_var, depth + 1)?;
                let i = self.expr_to_euf_term_str(index, self_var, depth + 1)?;
                Some(format!("op.select({}, {})", t, i))
            }
            ExprKind::Call { callee, args } => {
                if let Some(k) = expr_var_name(expr, self_var)
                    && is_valid_euf_ident(&k)
                {
                    return Some(k);
                }
                if let ExprKind::Ident(fname) = &callee.kind
                    && is_valid_euf_ident(fname)
                    && !fname.contains('.')
                    && !fname.contains('-')
                    && args.len() <= 6
                {
                    let mut parts = Vec::with_capacity(args.len());
                    for a in args {
                        parts.push(self.expr_to_euf_term_str(&a.value, self_var, depth + 1)?);
                    }
                    // Strictly separate user function symbols (`fn.<name>`) from arithmetic
                    // operators (`op.add`, `op.mul`, ...) so e.g. `fn add(a, b)` can NEVER collide
                    // with `a + b`.
                    return Some(format!("fn.{}({})", fname, parts.join(", ")));
                }
                None
            }
            ExprKind::Binary { op, left, right }
                if !self.expr_is_float(left, self_var) && !self.expr_is_float(right, self_var) =>
            {
                let lt = self.expr_to_euf_term_str(left, self_var, depth + 1)?;
                let rt = self.expr_to_euf_term_str(right, self_var, depth + 1)?;
                match op {
                    BinOp::Add => {
                        let (a, b) = if lt <= rt { (lt, rt) } else { (rt, lt) };
                        Some(format!("op.add({}, {})", a, b))
                    }
                    BinOp::Mul => {
                        let (a, b) = if lt <= rt { (lt, rt) } else { (rt, lt) };
                        Some(format!("op.mul({}, {})", a, b))
                    }
                    BinOp::Sub => Some(format!("op.sub({}, {})", lt, rt)),
                    BinOp::Div => Some(format!("op.div({}, {})", lt, rt)),
                    BinOp::Mod => Some(format!("op.mod({}, {})", lt, rt)),
                    _ => None,
                }
            }
            ExprKind::Block(b) if b.stmts.is_empty() => {
                self.expr_to_euf_term_str(b.tail.as_deref()?, self_var, depth + 1)
            }
            _ => None,
        }
    }

    pub fn record_euf_eq(&mut self, lhs: String, rhs: String) {
        if lhs == rhs || lhs.is_empty() || rhs.is_empty() {
            return;
        }
        let pair = if lhs <= rhs { (lhs, rhs) } else { (rhs, lhs) };
        if !self.euf_eqs.contains(&pair) && self.euf_eqs.len() < MAX_EUF_EQS {
            self.euf_eqs.push(pair);
        }
    }

    pub(super) fn invalidate_euf_var_matching(&mut self, name: &str) {
        self.euf_eqs.retain(|(l, r)| {
            !euf_term_mentions_var_where(l, &|tok| key_matches_var(tok, name))
                && !euf_term_mentions_var_where(r, &|tok| key_matches_var(tok, name))
        });
    }

    pub(super) fn invalidate_euf_exact_var(&mut self, name: &str) {
        self.euf_eqs.retain(|(l, r)| {
            !euf_term_mentions_var_where(l, &|tok| tok == name)
                && !euf_term_mentions_var_where(r, &|tok| tok == name)
        });
    }

    /// Invalidates ONLY `op.select(<arr>, ...)` EUF terms when an array element `arr[idx] = val`
    /// is written, preserving length facts like `__len__arr == op.mul(cols, rows)`.
    pub fn invalidate_euf_array_selects(&mut self, arr_path: &str) {
        let prefix = format!("op.select({},", arr_path);
        let prefix_sp = format!("op.select({} ,", arr_path);
        self.euf_eqs.retain(|(l, r)| {
            !l.contains(&prefix)
                && !r.contains(&prefix)
                && !l.contains(&prefix_sp)
                && !r.contains(&prefix_sp)
        });
    }

    pub(super) fn rename_euf_eqs(&mut self, old_sym: &str, new_sym: &str) {
        let old = std::mem::take(&mut self.euf_eqs);
        for (l, r) in old {
            let nl = rename_euf_term_var(&l, old_sym, new_sym);
            let nr = rename_euf_term_var(&r, old_sym, new_sym);
            self.record_euf_eq(nl, nr);
        }
    }

    /// In-process EUF Congruence Closure prover emitting a verified `KernelRule::EufUnsat`.
    pub fn grind_prove_euf_eq(
        &self,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) -> Option<KernelRule> {
        let lt = self.expr_to_euf_term_str(left, self_var, 0)?;
        let rt = self.expr_to_euf_term_str(right, self_var, 0)?;
        if lt == rt {
            // Identical ground EUF terms (e.g. commutativity `a * b == b * a` or syntactic eq).
            let rule = KernelRule::EufUnsat {
                equalities: vec![(lt.clone(), rt.clone())],
                diseq: (lt, rt),
            };
            return verify_kernel_rule(&rule, None).ok().map(|()| rule);
        }

        let mut eqs: Vec<(String, String)> = Vec::new();
        for (a, b) in &self.euf_eqs {
            if eqs.len() < 64 {
                eqs.push((a.clone(), b.clone()));
            }
        }
        // Symmetric zero-diffs `a <= b && b <= a` -> `a == b`
        for ((a, b), &d) in &self.diffs {
            if d <= 0
                && a < b
                && is_valid_euf_ident(a)
                && is_valid_euf_ident(b)
                && self.diffs.get(&(b.clone(), a.clone())).is_some_and(|&d2| d2 <= 0)
                && eqs.len() < 80
            {
                eqs.push((a.clone(), b.clone()));
            }
        }
        // Exact integer bindings `v == c`
        for (v, abs) in &self.ints {
            if let Some(c) = abs.interval.is_exact()
                && is_valid_euf_ident(v)
                && eqs.len() < 96
            {
                eqs.push((v.clone(), c.to_string()));
            }
        }
        // 2-variable zero-constant linear equalities `a == b`
        for (_, row) in &self.linear_eqs {
            if row.get("").copied().unwrap_or(0) == 0 && row.len() == 2 {
                let mut it = row.iter();
                if let (Some((k1, &c1)), Some((k2, &c2))) = (it.next(), it.next())
                    && c1.checked_add(c2) == Some(0)
                    && is_valid_euf_ident(k1)
                    && is_valid_euf_ident(k2)
                    && eqs.len() < 112
                {
                    eqs.push((k1.clone(), k2.clone()));
                }
            }
        }
        if eqs.is_empty() {
            return None;
        }
        let rule = KernelRule::EufUnsat {
            equalities: eqs,
            diseq: (lt, rt),
        };
        verify_kernel_rule(&rule, None).ok().map(|()| rule)
    }

    /// Builds a localized constraint list for proving `goal_row <= 0` (`goal_row[""] + sum <= 0`),
    /// where the negated goal `-(goal_row) <= -1` (i.e. `goal_row >= 1`) is constraint #0.
    fn build_localized_linear_constraints(
        &self,
        neg_goal_terms: BTreeMap<String, i128>,
        neg_goal_rhs: i128,
        extra_ineqs: &[BTreeMap<String, i128>],
    ) -> Vec<(BTreeMap<String, i128>, i128)> {
        // 1. Cone-of-influence variable expansion (2 hops, capped at `MAX_FM_VARS`).
        let mut active_vars: BTreeSet<String> = neg_goal_terms.keys().cloned().collect();
        for ineq in extra_ineqs {
            for k in ineq.keys() {
                if !k.is_empty() && active_vars.len() < MAX_FM_VARS {
                    active_vars.insert(k.clone());
                }
            }
        }
        for _ in 0..2 {
            let mut next_vars = active_vars.clone();
            for ((a, b), _) in &self.diffs {
                if active_vars.contains(a) || active_vars.contains(b) {
                    if next_vars.len() < MAX_FM_VARS {
                        next_vars.insert(a.clone());
                    }
                    if next_vars.len() < MAX_FM_VARS {
                        next_vars.insert(b.clone());
                    }
                }
            }
            for (_, row) in &self.linear_eqs {
                if row.keys().any(|k| !k.is_empty() && active_vars.contains(k)) {
                    for k in row.keys() {
                        if !k.is_empty() && next_vars.len() < MAX_FM_VARS {
                            next_vars.insert(k.clone());
                        }
                    }
                }
            }
            for row in &self.linear_ineqs {
                if row.keys().any(|k| !k.is_empty() && active_vars.contains(k)) {
                    for k in row.keys() {
                        if !k.is_empty() && next_vars.len() < MAX_FM_VARS {
                            next_vars.insert(k.clone());
                        }
                    }
                }
            }
            if next_vars.len() == active_vars.len() {
                break;
            }
            active_vars = next_vars;
        }

        let mut constraints: Vec<(BTreeMap<String, i128>, i128)> = Vec::new();
        let mut push_le = |terms: BTreeMap<String, i128>, rhs: i128| {
            if constraints.len() >= 80 {
                return;
            }
            if !(i64::MIN as i128..=i64::MAX as i128).contains(&rhs) {
                return;
            }
            if terms
                .iter()
                .any(|(k, &v)| k.is_empty() || !(i64::MIN as i128..=i64::MAX as i128).contains(&v))
            {
                return;
            }
            constraints.push((terms, rhs));
        };

        // Constraint #0: negated goal!
        push_le(neg_goal_terms, neg_goal_rhs);

        // Extra division-linearization inequalities directly attached to the goal.
        for ineq in extra_ineqs {
            let rhs = match ineq.get("").copied().unwrap_or(0).checked_neg() {
                Some(v) => v,
                None => continue,
            };
            let terms: BTreeMap<String, i128> = ineq
                .iter()
                .filter(|(k, v)| !k.is_empty() && **v != 0)
                .map(|(k, &v)| (k.clone(), v))
                .collect();
            if !terms.is_empty() {
                push_le(terms, rhs);
            }
        }

        // Relevant interval bounds from `self.ints` (plus `__len__* >= 0` implicitly via `get_int`).
        let lim = (i64::MAX as i128) / 2;
        for v in &active_vars {
            let iv = self.get_int(v).interval;
            if iv.min > -lim && iv.min <= lim
                && let Some(neg_lo) = iv.min.checked_neg()
            {
                let mut t = BTreeMap::new();
                t.insert(v.clone(), -1);
                push_le(t, neg_lo);
            }
            if iv.max < lim && iv.max >= -lim {
                let mut t = BTreeMap::new();
                t.insert(v.clone(), 1);
                push_le(t, iv.max);
            }
        }

        // Relevant difference bounds `a - b <= d`.
        for ((a, b), &d) in &self.diffs {
            if active_vars.contains(a) && active_vars.contains(b) && d > -lim && d < lim {
                let mut t = BTreeMap::new();
                t.insert(a.clone(), 1);
                t.insert(b.clone(), -1);
                push_le(t, d);
            }
        }

        // Relevant linear equalities `row == 0` -> `terms <= -c0` and `-terms <= c0`.
        for (_, row) in &self.linear_eqs {
            if row.keys().filter(|k| !k.is_empty()).all(|k| active_vars.contains(k)) {
                let c0 = row.get("").copied().unwrap_or(0);
                let mut pos = BTreeMap::new();
                let mut neg = BTreeMap::new();
                let mut ok = true;
                for (k, &v) in row {
                    if k.is_empty() || v == 0 {
                        continue;
                    }
                    pos.insert(k.clone(), v);
                    if let Some(nv) = v.checked_neg() {
                        neg.insert(k.clone(), nv);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && !pos.is_empty() && let Some(nc0) = c0.checked_neg() {
                    push_le(pos, nc0);
                    push_le(neg, c0);
                }
            }
        }

        // Relevant linear inequalities `row <= 0`.
        for row in &self.linear_ineqs {
            if row.keys().filter(|k| !k.is_empty()).all(|k| active_vars.contains(k)) {
                let Some(rhs) = row.get("").copied().unwrap_or(0).checked_neg() else {
                    continue;
                };
                let terms: BTreeMap<String, i128> = row
                    .iter()
                    .filter(|(k, v)| !k.is_empty() && **v != 0)
                    .map(|(k, &v)| (k.clone(), v))
                    .collect();
                if !terms.is_empty() {
                    push_le(terms, rhs);
                }
            }
        }

        constraints
    }

    /// Runs bounded Fourier-Motzkin elimination with exact Farkas multiplier provenance.
    /// Returns a verified `KernelRule::FarkasUnsat` if the constraints are rationally UNSAT.
    fn solve_fm_farkas(orig: &[(BTreeMap<String, i128>, i128)]) -> Option<KernelRule> {
        if orig.is_empty() {
            return None;
        }
        let mut active: Vec<FmRow> = orig
            .iter()
            .enumerate()
            .map(|(idx, (t, rhs))| FmRow {
                terms: t.clone(),
                rhs: *rhs,
                prov: vec![(idx, 1)],
            })
            .collect();

        let build_cert = |prov: &[(usize, i128)]| -> Option<KernelRule> {
            let mut constraints = Vec::with_capacity(prov.len());
            let mut multipliers = Vec::with_capacity(prov.len());
            for &(idx, lam) in prov {
                let lam64 = i64::try_from(lam).ok()?;
                if lam64 <= 0 {
                    continue;
                }
                let (tmap, rhs) = &orig[idx];
                let rhs64 = i64::try_from(*rhs).ok()?;
                let mut terms = Vec::with_capacity(tmap.len());
                for (k, &v) in tmap {
                    terms.push((k.clone(), i64::try_from(v).ok()?));
                }
                constraints.push(FarkasLinearLe { terms, rhs: rhs64 });
                multipliers.push(lam64);
            }
            if constraints.is_empty() {
                return None;
            }
            let rule = KernelRule::FarkasUnsat {
                constraints,
                multipliers,
            };
            verify_kernel_rule(&rule, None).ok().map(|()| rule)
        };

        for _ in 0..MAX_FM_VARS {
            // Check for immediate 0 <= negative contradiction.
            for r in &active {
                if r.terms.is_empty() && r.rhs < 0 {
                    if let Some(cert) = build_cert(&r.prov) {
                        return Some(cert);
                    }
                }
            }
            // Count positive/negative occurrences per variable.
            let mut var_counts: BTreeMap<String, (usize, usize)> = BTreeMap::new();
            for r in &active {
                for (k, &c) in &r.terms {
                    let e = var_counts.entry(k.clone()).or_insert((0, 0));
                    if c > 0 {
                        e.0 += 1;
                    } else if c < 0 {
                        e.1 += 1;
                    }
                }
            }
            if var_counts.is_empty() {
                break;
            }
            // Drop pure-sign variables first (they can never cancel!).
            let pure_var = var_counts
                .iter()
                .find(|(_, (p, n))| *p == 0 || *n == 0)
                .map(|(k, _)| k.clone());
            if let Some(pv) = pure_var {
                active.retain(|r| !r.terms.contains_key(&pv));
                continue;
            }
            // Pick variable minimizing `pos * neg` (deterministic tie-break by BTreeMap order).
            let (elim_var, (pc, nc)) = var_counts
                .into_iter()
                .min_by_key(|(_, (p, n))| p.saturating_mul(*n))?;
            if pc.saturating_mul(nc) > MAX_FM_PAIRS {
                return None;
            }

            let mut pos = Vec::with_capacity(pc);
            let mut neg = Vec::with_capacity(nc);
            let mut next_map: BTreeMap<Vec<(String, i128)>, FmRow> = BTreeMap::new();

            let mut insert_dedup = |row: FmRow| {
                if row.terms.is_empty() && row.rhs >= 0 {
                    return;
                }
                let key: Vec<(String, i128)> =
                    row.terms.iter().map(|(k, &v)| (k.clone(), v)).collect();
                match next_map.get_mut(&key) {
                    Some(prev) => {
                        if row.rhs < prev.rhs {
                            *prev = row;
                        }
                    }
                    None => {
                        if next_map.len() < MAX_FM_ROWS {
                            next_map.insert(key, row);
                        }
                    }
                }
            };

            for r in active {
                let c = r.terms.get(&elim_var).copied().unwrap_or(0);
                if c > 0 {
                    pos.push((c, r));
                } else if c < 0 {
                    neg.push((-c, r));
                } else {
                    insert_dedup(r);
                }
            }

            for (a, pr) in &pos {
                for (b, nr) in &neg {
                    let g = gcd_i128(*a, *b);
                    let mp = b / g;
                    let mn = a / g;
                    let Some(rhs1) = pr.rhs.checked_mul(mp) else {
                        continue;
                    };
                    let Some(rhs2) = nr.rhs.checked_mul(mn) else {
                        continue;
                    };
                    let Some(rhs) = rhs1.checked_add(rhs2) else {
                        continue;
                    };
                    let Some(prov) = merge_prov(&pr.prov, mp, &nr.prov, mn) else {
                        continue;
                    };
                    let mut terms = BTreeMap::new();
                    let mut ok = true;
                    for (k, &cv) in &pr.terms {
                        if k == &elim_var {
                            continue;
                        }
                        let Some(p) = cv.checked_mul(mp) else {
                            ok = false;
                            break;
                        };
                        if p != 0 {
                            terms.insert(k.clone(), p);
                        }
                    }
                    if ok {
                        for (k, &cv) in &nr.terms {
                            if k == &elim_var {
                                continue;
                            }
                            let Some(p) = cv.checked_mul(mn) else {
                                ok = false;
                                break;
                            };
                            let e = terms.entry(k.clone()).or_insert(0);
                            if let Some(s) = e.checked_add(p) {
                                *e = s;
                            } else {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if !ok {
                        continue;
                    }
                    terms.retain(|_, cv| *cv != 0);
                    let mut comb = FmRow { terms, rhs, prov };
                    reduce_fm_row_by_prov_gcd(&mut comb);
                    if comb.terms.is_empty() && comb.rhs < 0 {
                        if let Some(cert) = build_cert(&comb.prov) {
                            return Some(cert);
                        }
                    }
                    insert_dedup(comb);
                }
            }
            active = next_map.into_values().collect();
            if active.is_empty() {
                break;
            }
        }
        None
    }

    /// Bounded CutSat integer divisibility solver (strictly over $\mathbb{Z}$):
    /// applies exact integer GCD tightening (`sum (g*c_j) x_j <= b => sum c_j x_j <= floor(b/g)`)
    /// during Fourier-Motzkin elimination to discharge integer-only parity/divisibility goals
    /// such as `2*k != 2*m + 1`.
    fn solve_fm_cutsat_int(orig: &[(BTreeMap<String, i128>, i128)]) -> bool {
        let mut active: Vec<(BTreeMap<String, i128>, i128)> = orig
            .iter()
            .map(|(t, rhs)| {
                let mut g = 0i128;
                for &c in t.values() {
                    g = gcd_i128(g, c);
                }
                if g > 1 {
                    let nt: BTreeMap<String, i128> =
                        t.iter().map(|(k, &c)| (k.clone(), c / g)).collect();
                    (nt, rhs.div_euclid(g))
                } else {
                    (t.clone(), *rhs)
                }
            })
            .collect();

        for _ in 0..MAX_FM_VARS {
            if active.iter().any(|(t, rhs)| t.is_empty() && *rhs < 0) {
                return true;
            }
            let mut var_counts: BTreeMap<String, (usize, usize)> = BTreeMap::new();
            for (t, _) in &active {
                for (k, &c) in t {
                    let e = var_counts.entry(k.clone()).or_insert((0, 0));
                    if c > 0 {
                        e.0 += 1;
                    } else if c < 0 {
                        e.1 += 1;
                    }
                }
            }
            if var_counts.is_empty() {
                break;
            }
            if let Some((pv, _)) = var_counts.iter().find(|(_, (p, n))| *p == 0 || *n == 0) {
                let pv = pv.clone();
                active.retain(|(t, _)| !t.contains_key(&pv));
                continue;
            }
            let Some((elim_var, (pc, nc))) = var_counts
                .into_iter()
                .min_by_key(|(_, (p, n))| p.saturating_mul(*n))
            else {
                break;
            };
            if pc.saturating_mul(nc) > MAX_FM_PAIRS {
                return false;
            }
            let mut pos = Vec::with_capacity(pc);
            let mut neg = Vec::with_capacity(nc);
            let mut next_map: BTreeMap<Vec<(String, i128)>, i128> = BTreeMap::new();

            for (t, rhs) in active {
                let c = t.get(&elim_var).copied().unwrap_or(0);
                if c > 0 {
                    pos.push((c, t, rhs));
                } else if c < 0 {
                    neg.push((-c, t, rhs));
                } else if !t.is_empty() || rhs < 0 {
                    let key: Vec<(String, i128)> = t.into_iter().collect();
                    next_map
                        .entry(key)
                        .and_modify(|prev| *prev = (*prev).min(rhs))
                        .or_insert(rhs);
                }
            }
            for (a, pt, prhs) in &pos {
                for (b, nt, nrhs) in &neg {
                    let g = gcd_i128(*a, *b);
                    let mp = b / g;
                    let mn = a / g;
                    let Some(rhs) = prhs
                        .checked_mul(mp)
                        .and_then(|x| nrhs.checked_mul(mn).and_then(|y| x.checked_add(y)))
                    else {
                        continue;
                    };
                    let mut terms = BTreeMap::new();
                    let mut ok = true;
                    for (k, &cv) in pt {
                        if k == &elim_var {
                            continue;
                        }
                        if let Some(p) = cv.checked_mul(mp) {
                            if p != 0 {
                                terms.insert(k.clone(), p);
                            }
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        for (k, &cv) in nt {
                            if k == &elim_var {
                                continue;
                            }
                            if let Some(p) = cv.checked_mul(mn) {
                                let e = terms.entry(k.clone()).or_insert(0);
                                if let Some(s) = e.checked_add(p) {
                                    *e = s;
                                } else {
                                    ok = false;
                                    break;
                                }
                            } else {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if !ok {
                        continue;
                    }
                    terms.retain(|_, cv| *cv != 0);
                    let mut cg = 0i128;
                    for &cv in terms.values() {
                        cg = gcd_i128(cg, cv);
                    }
                    let rhs_tight = if cg > 1 {
                        for cv in terms.values_mut() {
                            *cv /= cg;
                        }
                        rhs.div_euclid(cg)
                    } else {
                        rhs
                    };
                    if terms.is_empty() {
                        if rhs_tight < 0 {
                            return true;
                        }
                        continue;
                    }
                    if next_map.len() < MAX_FM_ROWS {
                        let key: Vec<(String, i128)> = terms.into_iter().collect();
                        next_map
                            .entry(key)
                            .and_modify(|prev| *prev = (*prev).min(rhs_tight))
                            .or_insert(rhs_tight);
                    }
                }
            }
            active = next_map
                .into_iter()
                .map(|(k, rhs)| (k.into_iter().collect(), rhs))
                .collect();
        }
        false
    }

    fn prove_linear_le_farkas(
        &self,
        diff: &BTreeMap<String, i128>,
        extra_ineqs: &[BTreeMap<String, i128>],
    ) -> Option<KernelRule> {
        // Prove `diff[""] + sum diff[k]*k <= 0` by refuting `-(diff[""] + sum diff[k]*k) <= -1`
        // i.e. `sum (-diff[k])*k <= diff[""] - 1`.
        let c0 = diff.get("").copied().unwrap_or(0);
        let neg_rhs = c0.checked_sub(1)?;
        let mut neg_terms = BTreeMap::new();
        for (k, &v) in diff {
            if !k.is_empty() && v != 0 {
                neg_terms.insert(k.clone(), v.checked_neg()?);
            }
        }
        if neg_terms.is_empty() {
            return None;
        }
        let constraints = self.build_localized_linear_constraints(neg_terms, neg_rhs, extra_ineqs);
        Self::solve_fm_farkas(&constraints)
    }

    fn prove_linear_le_cutsat(
        &self,
        diff: &BTreeMap<String, i128>,
        extra_ineqs: &[BTreeMap<String, i128>],
    ) -> bool {
        let c0 = diff.get("").copied().unwrap_or(0);
        let Some(neg_rhs) = c0.checked_sub(1) else {
            return false;
        };
        let mut neg_terms = BTreeMap::new();
        for (k, &v) in diff {
            if !k.is_empty() && v != 0 {
                let Some(nv) = v.checked_neg() else {
                    return false;
                };
                neg_terms.insert(k.clone(), nv);
            }
        }
        if neg_terms.is_empty() {
            return false;
        }
        let constraints = self.build_localized_linear_constraints(neg_terms, neg_rhs, extra_ineqs);
        Self::solve_fm_cutsat_int(&constraints)
    }

    /// In-process `grind` rational Farkas prover for integer comparison `left <op> right`.
    /// Returns a genuinely verified `KernelRule::FarkasUnsat` certificate on success.
    /// In-process bounded Fourier-Motzkin + Farkas solver returning ALL verified `KernelRule::FarkasUnsat`
    /// certificates required to establish `left <op> right`:
    /// - Single-direction comparisons (`<=`, `<`, `>=`, `>`, `!=`) return 1 `FarkasUnsat` certificate;
    /// - Equality (`==`) returns BOTH `[lhs <= rhs, rhs <= lhs]` `FarkasUnsat` certificates so
    ///   independent replay establishes the full equality without dropping either direction.
    pub fn grind_prove_cmp_farkas_all(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) -> Option<Vec<KernelRule>> {
        if self.expr_is_float(left, self_var) || self.expr_is_float(right, self_var) {
            return None;
        }
        let mut extra = Vec::new();
        let lf = self.extract_linear_form_with_divs(left, self_var, &mut extra)?;
        let rf = self.extract_linear_form_with_divs(right, self_var, &mut extra)?;
        let diff = Self::sub_linear_forms(&lf, &rf)?;
        match op {
            BinOp::Le => self.prove_linear_le_farkas(&diff, &extra).map(|r| vec![r]),
            BinOp::Lt => {
                let mut d = diff;
                let nc = d.get("").copied().unwrap_or(0).checked_add(1)?;
                d.insert(String::new(), nc);
                self.prove_linear_le_farkas(&d, &extra).map(|r| vec![r])
            }
            BinOp::Ge => {
                let neg = Self::sub_linear_forms(&rf, &lf)?;
                self.prove_linear_le_farkas(&neg, &extra).map(|r| vec![r])
            }
            BinOp::Gt => {
                let mut neg = Self::sub_linear_forms(&rf, &lf)?;
                let nc = neg.get("").copied().unwrap_or(0).checked_add(1)?;
                neg.insert(String::new(), nc);
                self.prove_linear_le_farkas(&neg, &extra).map(|r| vec![r])
            }
            BinOp::Eq => {
                let r1 = self.prove_linear_le_farkas(&diff, &extra)?;
                let neg = Self::sub_linear_forms(&rf, &lf)?;
                let r2 = self.prove_linear_le_farkas(&neg, &extra)?;
                Some(vec![r1, r2])
            }
            BinOp::Ne => {
                let mut d_lt = diff.clone();
                if let Some(nc) = d_lt.get("").copied().unwrap_or(0).checked_add(1) {
                    d_lt.insert(String::new(), nc);
                    if let Some(r) = self.prove_linear_le_farkas(&d_lt, &extra) {
                        return Some(vec![r]);
                    }
                }
                let mut d_gt = Self::sub_linear_forms(&rf, &lf)?;
                let nc = d_gt.get("").copied().unwrap_or(0).checked_add(1)?;
                d_gt.insert(String::new(), nc);
                self.prove_linear_le_farkas(&d_gt, &extra).map(|r| vec![r])
            }
            _ => None,
        }
    }

    /// Single-certificate wrapper over `grind_prove_cmp_farkas_all`.
    /// Returns `Some(rule)` ONLY when a single `FarkasUnsat` step suffices (never drops the
    /// second half of a `BinOp::Eq` proof).
    pub fn grind_prove_cmp_farkas(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) -> Option<KernelRule> {
        let mut rules = self.grind_prove_cmp_farkas_all(op, left, right, self_var)?;
        if rules.len() == 1 {
            rules.pop()
        } else {
            None
        }
    }

    /// In-process CutSat integer divisibility prover (fallback after rational Farkas for
    /// integer-only parity/divisibility goals like `2 * k != 2 * m + 1`).
    pub fn grind_prove_cmp_cutsat(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) -> bool {
        if self.expr_is_float(left, self_var) || self.expr_is_float(right, self_var) {
            return false;
        }
        let mut extra = Vec::new();
        let (Some(lf), Some(rf)) = (
            self.extract_linear_form_with_divs(left, self_var, &mut extra),
            self.extract_linear_form_with_divs(right, self_var, &mut extra),
        ) else {
            return false;
        };
        let Some(diff) = Self::sub_linear_forms(&lf, &rf) else {
            return false;
        };
        match op {
            BinOp::Ne => {
                // Refute `diff == 0` via simultaneous `diff <= 0` and `-diff <= 0` in CutSat!
                let Some(neg) = Self::sub_linear_forms(&rf, &lf) else {
                    return false;
                };
                let c0 = diff.get("").copied().unwrap_or(0);
                let Some(neg_c0) = c0.checked_neg() else {
                    return false;
                };
                let terms_pos: BTreeMap<String, i128> = diff
                    .iter()
                    .filter(|(k, v)| !k.is_empty() && **v != 0)
                    .map(|(k, &v)| (k.clone(), v))
                    .collect();
                if terms_pos.is_empty() {
                    return c0 != 0;
                }
                let mut extra_eq = extra;
                extra_eq.push(neg);
                let constraints =
                    self.build_localized_linear_constraints(terms_pos, neg_c0, &extra_eq);
                Self::solve_fm_cutsat_int(&constraints)
            }
            BinOp::Le => self.prove_linear_le_cutsat(&diff, &extra),
            BinOp::Lt => {
                let mut d = diff;
                if let Some(nc) = d.get("").copied().unwrap_or(0).checked_add(1) {
                    d.insert(String::new(), nc);
                    self.prove_linear_le_cutsat(&d, &extra)
                } else {
                    false
                }
            }
            BinOp::Ge => Self::sub_linear_forms(&rf, &lf)
                .is_some_and(|neg| self.prove_linear_le_cutsat(&neg, &extra)),
            BinOp::Gt => Self::sub_linear_forms(&rf, &lf).is_some_and(|mut neg| {
                if let Some(nc) = neg.get("").copied().unwrap_or(0).checked_add(1) {
                    neg.insert(String::new(), nc);
                    self.prove_linear_le_cutsat(&neg, &extra)
                } else {
                    false
                }
            }),
            _ => false,
        }
    }
}

#[cfg(test)]
mod grind_tests {
    use super::*;

    fn parse_expr_str(s: &str) -> Expr {
        let src = format!("pub pure fn _t() Bool {{ {} }}", s);
        let prog = taut_syntax::parse(&src).expect("parse expr");
        match &prog.items[0] {
            Item::Fn(f) => f.body.tail.as_deref().expect("tail").clone(),
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn farkas_proves_heap_child_and_parent_with_div_linearization() {
        let mut env = L0Env::default();
        env.set_int("n", AbsInt::from_interval(Interval { min: 0, max: 1_000_000 }));
        env.set_int("i", AbsInt::from_interval(Interval { min: 0, max: 1_000_000 }));
        let cond = parse_expr_str("i < n / 2");
        env.assume_expr(&cond, None);

        let goal = parse_expr_str("2 * i + 1 < n");
        let ExprKind::Binary { op, left, right } = &goal.kind else {
            panic!("expected cmp");
        };
        let cert = env
            .grind_prove_cmp_farkas(*op, left, right, None)
            .expect("expected verified FarkasUnsat cert for 2*i+1 < n");
        assert!(verify_kernel_rule(&cert, None).is_ok());

        // Negative control: `2 * i + 2 < n` is FALSE when n = 2, i = 0!
        let bad = parse_expr_str("2 * i + 2 < n");
        let ExprKind::Binary { op, left, right } = &bad.kind else {
            panic!("expected cmp");
        };
        assert!(env.grind_prove_cmp_farkas(*op, left, right, None).is_none());
    }

    #[test]
    fn farkas_proves_div_self_termination_measure() {
        let mut env = L0Env::default();
        env.set_int("rem", AbsInt::from_interval(Interval { min: 1, max: 1_000_000 }));
        env.set_int("__dec_entry", AbsInt::from_interval(Interval { min: 1, max: 1_000_000 }));
        let eq = parse_expr_str("__dec_entry == rem");
        env.assume_expr(&eq, None);

        let post_ineqs = env.compute_div_self_linear_ineqs("rem", 2);
        env.widen_var_and_fields("rem");
        env.set_int("rem", AbsInt::from_interval(Interval { min: 0, max: 500_000 }));
        for r in post_ineqs {
            env.record_linear_ineq(r);
        }

        let goal = parse_expr_str("rem < __dec_entry");
        let ExprKind::Binary { op, left, right } = &goal.kind else {
            panic!("expected cmp");
        };
        let cert = env
            .grind_prove_cmp_farkas(*op, left, right, None)
            .expect("rem = rem / 2 must strictly decrease __dec_entry via Farkas");
        assert!(verify_kernel_rule(&cert, None).is_ok());
    }

    #[test]
    fn cutsat_proves_parity_diseq_and_rejects_satisfiable() {
        let env = L0Env::default();
        let goal = parse_expr_str("2 * k != 2 * m + 1");
        let ExprKind::Binary { op, left, right } = &goal.kind else {
            panic!("expected cmp");
        };
        assert!(env.grind_prove_cmp_cutsat(*op, left, right, None));

        let bad = parse_expr_str("2 * k != 2 * m");
        let ExprKind::Binary { op, left, right } = &bad.kind else {
            panic!("expected cmp");
        };
        assert!(!env.grind_prove_cmp_cutsat(*op, left, right, None));
    }

    #[test]
    fn euf_proves_congruence_and_commutativity() {
        let mut env = L0Env::default();
        env.record_euf_eq("__len__a".into(), "op.mul(cols, rows)".into());
        let goal = parse_expr_str("len(a) == rows * cols");
        let ExprKind::Binary { op, left, right } = &goal.kind else {
            panic!("expected cmp");
        };
        assert_eq!(*op, BinOp::Eq);
        let cert = env
            .grind_prove_euf_eq(left, right, None)
            .expect("expected verified EufUnsat cert");
        assert!(verify_kernel_rule(&cert, None).is_ok());
    }

    #[test]
    fn r1_p0_1_div_synth_name_is_injective_and_rejects_x_1_y_collision() {
        let mut env = L0Env::default();
        env.set_int("x_1_y", AbsInt::from_interval(Interval { min: 0, max: 1000 }));
        env.set_int("x", AbsInt::from_interval(Interval { min: 0, max: 1000 }));
        env.set_int("y", AbsInt::from_interval(Interval { min: 0, max: 1000 }));
        // Counterexample: x_1_y = 2, x = 0, y = 0 => 2/2 = 1 == (0+0)/2 + 1.
        let bad = parse_expr_str("x_1_y / 2 != (x + y) / 2 + 1");
        let ExprKind::Binary { op, left, right } = &bad.kind else {
            panic!("expected cmp");
        };
        assert!(!env.grind_prove_cmp_cutsat(*op, left, right, None));
        assert!(env.grind_prove_cmp_farkas_all(*op, left, right, None).is_none());
    }

    #[test]
    fn r1_p0_2_euf_separates_user_fn_add_from_binary_plus() {
        let env = L0Env::default();
        let bad = parse_expr_str("add(a, b) == a + b");
        let ExprKind::Binary { op, left, right } = &bad.kind else {
            panic!("expected cmp");
        };
        assert_eq!(*op, BinOp::Eq);
        assert_eq!(
            env.expr_to_euf_term_str(left, None, 0).as_deref(),
            Some("fn.add(a, b)")
        );
        assert_eq!(
            env.expr_to_euf_term_str(right, None, 0).as_deref(),
            Some("op.add(a, b)")
        );
        assert!(env.grind_prove_euf_eq(left, right, None).is_none());
    }

    #[test]
    fn r1_p1_4_div_self_fresh_prev_avoids_existing_synth_var() {
        let mut env = L0Env::default();
        env.set_int("v", AbsInt::from_interval(Interval { min: 1, max: 100 }));
        env.set_int("k", AbsInt::from_interval(Interval { min: 0, max: 100 }));
        // Inject pre-existing `$prev_div_0` and `__l0_prev_div__` rows that must NOT collide.
        let mut collide_row = BTreeMap::new();
        collide_row.insert("v".into(), 1);
        collide_row.insert("$prev_div_0".into(), 1);
        collide_row.insert("__l0_prev_div__".into(), -1);
        env.record_linear_ineq(collide_row);

        let post = env.compute_div_self_linear_ineqs("v", 2);
        // Every post row must be free of `$prev_div_1` (the fresh temp) while NOT collapsing
        // `$prev_div_0` into `v`!
        assert!(post.iter().all(|r| !r.contains_key("$prev_div_1")));
        // Pre-existing constraint `v + $prev_div_0 - __l0_prev_div__ <= 0` combined with
        // `2 * v_new <= v` yields `2 * v_new + $prev_div_0 - __l0_prev_div__ <= 0` (preserving both)!
        assert!(post.iter().any(|r| {
            r.get("v") == Some(&2)
                && r.get("$prev_div_0") == Some(&1)
                && r.get("__l0_prev_div__") == Some(&-1)
        }));
    }

    #[test]
    fn r1_p1_5_equality_farkas_emits_both_directions_and_merges_two_step_cert() {
        let mut env = L0Env::default();
        env.set_int("a", AbsInt::from_interval(Interval { min: 0, max: 100 }));
        env.set_int("b", AbsInt::from_interval(Interval { min: 0, max: 100 }));
        env.assume_expr(&parse_expr_str("a <= b"), None);
        env.assume_expr(&parse_expr_str("b <= a"), None);

        let eq = parse_expr_str("a == b");
        let ExprKind::Binary { op, left, right } = &eq.kind else {
            panic!("expected cmp");
        };
        // Single-rule wrapper refuses to drop the second half of `==`.
        assert!(env.grind_prove_cmp_farkas(*op, left, right, None).is_none());
        // Full prover emits BOTH `lhs <= rhs` and `rhs <= lhs` FarkasUnsat proofs!
        let rules = env
            .grind_prove_cmp_farkas_all(*op, left, right, None)
            .expect("both Farkas directions");
        assert_eq!(rules.len(), 2);
        assert!(verify_kernel_rule(&rules[0], None).is_ok());
        assert!(verify_kernel_rule(&rules[1], None).is_ok());

        // Bundle builder merges `(ob [<=], r1)` + `(ob [>=], r2)` into ONE 2-step cert!
        let witnesses = vec![
            ("eq_goal [<=]".to_string(), rules[0].clone()),
            ("eq_goal [>=]".to_string(), rules[1].clone()),
        ];
        let bundle =
            crate::proof_kernel::build_kernel_proof_bundle_with_witnesses(&[], &[], &witnesses);
        assert_eq!(bundle.certificates.len(), 1);
        assert_eq!(bundle.certificates[0].obligation, "eq_goal");
        assert_eq!(bundle.certificates[0].steps.len(), 2);
        assert!(crate::proof_kernel::verify_kernel_cert(&bundle.certificates[0], None).is_ok());
    }
}
