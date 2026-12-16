use super::*;

impl L0Env {
    /// Records an integer disequality `a != b` and immediately sharpens any existing
    /// weak difference bound (`a <= b && a != b ==> a < b`, `b <= a && a != b ==> b < a`).
    pub fn record_diseq(&mut self, a: String, b: String) {
        if a == b {
            self.diseqs.insert((a, b));
            return;
        }
        let pair = if a <= b {
            (a.clone(), b.clone())
        } else {
            (b.clone(), a.clone())
        };
        self.diseqs.insert(pair);
        if self
            .diff_path_upper_bound(&a, &b, 2)
            .is_some_and(|(d, _)| d == 0)
        {
            self.record_diff(a.clone(), b.clone(), -1);
        }
        if self
            .diff_path_upper_bound(&b, &a, 2)
            .is_some_and(|(d, _)| d == 0)
        {
            self.record_diff(b, a, -1);
        }
    }

    /// Returns `true` if `a != b` is explicitly tracked in this environment.
    pub fn has_diseq(&self, a: &str, b: &str) -> bool {
        if self.diseqs.is_empty() {
            return false;
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        self.diseqs
            .iter()
            .any(|(x, y)| x.as_str() == lo && y.as_str() == hi)
    }

    /// Fast L0 contradiction detector for S1 precondition vacuity checks and dead-branch guards.
    /// Returns a human-readable explanation if the abstract state is mathematically unsatisfiable.
    pub fn has_contradiction(&self) -> Option<String> {
        for (k, abs) in &self.ints {
            if abs.interval.is_empty() {
                return Some(format!(
                    "contradictory integer bounds on `{}`: [{}..={}]",
                    k, abs.interval.min, abs.interval.max
                ));
            }
            if abs.interval.is_exact() == Some(0) && abs.non_zero {
                return Some(format!("`{}` cannot be simultaneously 0 and non-zero", k));
            }
        }
        for (k, &(lo, hi)) in &self.floats {
            if lo > hi {
                return Some(format!(
                    "contradictory float bounds on `{}`: [{}..={}]",
                    k, lo, hi
                ));
            }
        }
        for ((a, b), &d_ab) in &self.diffs {
            if a == b && d_ab < 0 {
                return Some(format!("contradictory self-bound `{} - {} <= {}`", a, b, d_ab));
            }
            if let Some((d_ba, _)) = self.diff_path_upper_bound(b, a, 3)
                && d_ab.checked_add(d_ba).is_some_and(|sum| sum < 0)
            {
                return Some(format!(
                    "contradictory relational constraints between `{}` and `{}`",
                    a, b
                ));
            }
        }
        for (a, b) in &self.diseqs {
            if a == b {
                return Some(format!("contradictory disequality `{} != {}`", a, b));
            }
            let eq_via_diffs = self
                .diff_path_upper_bound(a, b, 3)
                .is_some_and(|(d, _)| d <= 0)
                && self
                    .diff_path_upper_bound(b, a, 3)
                    .is_some_and(|(d, _)| d <= 0);
            let eq_via_exact = match (
                self.get_int(a).interval.is_exact(),
                self.get_int(b).interval.is_exact(),
            ) {
                (Some(va), Some(vb)) => va == vb,
                _ => false,
            };
            if eq_via_diffs || eq_via_exact {
                return Some(format!(
                    "contradictory equality and disequality on `{}` and `{}`",
                    a, b
                ));
            }
        }
        None
    }

    /// Refines `var` from `var + c_off <op> other_abs` (propagating interval, congruence,
    /// non-zero, bitmask, and difference-alias bounds).
    fn refine_var_with_cmp(
        &mut self,
        var: String,
        c_off: i128,
        op: BinOp,
        other_abs: AbsInt,
        other_mask: Option<(u64, u64)>,
    ) {
        let oi = other_abs.interval;
        if oi.is_empty() {
            return;
        }
        let lo_shifted = if oi.is_unbounded_min() {
            None
        } else {
            oi.min
                .checked_sub(c_off)
                .filter(|&v| v > i128::MIN && v < i128::MAX)
        };
        let hi_shifted = if oi.is_unbounded_max() {
            None
        } else {
            oi.max
                .checked_sub(c_off)
                .filter(|&v| v > i128::MIN && v < i128::MAX)
        };

        let mut cur = self.get_int(&var);
        match op {
            BinOp::Le => {
                if let Some(hi) = hi_shifted {
                    cur = cur.refine_interval(Interval {
                        min: cur.interval.min,
                        max: hi,
                    });
                }
            }
            BinOp::Lt => {
                if let Some(hi1) = hi_shifted
                    .and_then(|hi| hi.checked_sub(1))
                    .filter(|&v| v > i128::MIN)
                {
                    cur = cur.refine_interval(Interval {
                        min: cur.interval.min,
                        max: hi1,
                    });
                }
            }
            BinOp::Ge => {
                if let Some(lo) = lo_shifted {
                    cur = cur.refine_interval(Interval {
                        min: lo,
                        max: cur.interval.max,
                    });
                }
            }
            BinOp::Gt => {
                if let Some(lo1) = lo_shifted
                    .and_then(|lo| lo.checked_add(1))
                    .filter(|&v| v < i128::MAX)
                {
                    cur = cur.refine_interval(Interval {
                        min: lo1,
                        max: cur.interval.max,
                    });
                }
            }
            BinOp::Eq => {
                let target_iv = Interval {
                    min: lo_shifted.unwrap_or(i128::MIN),
                    max: hi_shifted.unwrap_or(i128::MAX),
                };
                cur = cur.refine_interval(target_iv);
                if c_off == 0 {
                    cur = cur.refine_cong(other_abs.cong);
                    if other_abs.non_zero {
                        cur.non_zero = true;
                    }
                    if let Some((m, p)) = other_mask {
                        self.set_bit_mask(var.clone(), m, p);
                    }
                }
            }
            BinOp::Ne => {
                if c_off == 0
                    && let Some(c) = oi.is_exact()
                {
                    if c == 0 {
                        cur.non_zero = true;
                    }
                    if cur.interval.min == c && c < cur.interval.max {
                        if let Some(c1) = c.checked_add(1).filter(|&v| v < i128::MAX) {
                            cur = cur.refine_interval(Interval {
                                min: c1,
                                max: cur.interval.max,
                            });
                        }
                    } else if cur.interval.max == c && c > cur.interval.min {
                        if let Some(c1) = c.checked_sub(1).filter(|&v| v > i128::MIN) {
                            cur = cur.refine_interval(Interval {
                                min: cur.interval.min,
                                max: c1,
                            });
                        }
                    }
                }
            }
            _ => {}
        }
        self.set_int(var.clone(), cur);
        self.propagate_diff_alias_bounds(&var);
    }

    /// Bidirectional relational interval refinement: refines BOTH `left` and `right` from
    /// `left <op> right` (e.g., `if a < b` refines both `a.max <= b.max - 1` AND `b.min >= a.min + 1`,
    /// `if a == b` intersects intervals, congruences, non-zero, and bitmasks on both sides,
    /// and `if i + 1 < len(xs)` refines both `i` and `len(xs)`).
    pub(super) fn refine_both_sides_cmp(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
    ) {
        let l_abs = self.eval_abs_int(left, self_var);
        let r_abs = self.eval_abs_int(right, self_var);
        let (l_mask, r_mask) = if op == BinOp::Eq {
            (
                self.eval_bit_mask(left, self_var),
                self.eval_bit_mask(right, self_var),
            )
        } else {
            (None, None)
        };
        if let Some((lvar, l_off)) = self.expr_var_offset(left, self_var) {
            self.refine_var_with_cmp(lvar, l_off, op, r_abs, r_mask);
        }
        if let Some((rvar, r_off)) = self.expr_var_offset(right, self_var) {
            let flipped = match op {
                BinOp::Lt => BinOp::Gt,
                BinOp::Le => BinOp::Ge,
                BinOp::Gt => BinOp::Lt,
                BinOp::Ge => BinOp::Le,
                other => other,
            };
            self.refine_var_with_cmp(rvar, r_off, flipped, l_abs, l_mask);
        }
    }

    /// Evaluates relational comparison `a + ca <op> b + cb` using `diffs` closure and `diseqs`.
    pub(super) fn check_relational_cmp(
        &self,
        op: BinOp,
        a: &str,
        ca: i128,
        b: &str,
        cb: i128,
    ) -> L0Result {
        let ab = self.diff_path_upper_bound(a, b, 4).map(|(d, _)| d);
        let ba = self.diff_path_upper_bound(b, a, 4).map(|(d, _)| d);
        let req_ab = cb.checked_sub(ca);
        let req_ba = ca.checked_sub(cb);
        let a_le_b = req_ab.is_some_and(|r| ab.is_some_and(|d| d <= r));
        let a_lt_b = req_ab
            .and_then(|r| r.checked_sub(1))
            .is_some_and(|r1| ab.is_some_and(|d| d <= r1));
        let a_ge_b = req_ba.is_some_and(|r| ba.is_some_and(|d| d <= r));
        let a_gt_b = req_ba
            .and_then(|r| r.checked_sub(1))
            .is_some_and(|r1| ba.is_some_and(|d| d <= r1));
        let known_ne = (ca == cb && self.has_diseq(a, b)) || a_lt_b || a_gt_b;
        let known_eq = a_le_b && a_ge_b;

        match op {
            BinOp::Le if a_le_b => return L0Result::Proved,
            BinOp::Lt if a_lt_b => return L0Result::Proved,
            BinOp::Ge if a_ge_b => return L0Result::Proved,
            BinOp::Gt if a_gt_b => return L0Result::Proved,
            BinOp::Eq if known_eq => return L0Result::Proved,
            BinOp::Ne if known_ne => return L0Result::Proved,
            _ => {}
        }

        // Only emit relational `Disproved` when the environment itself is consistent
        // (avoids spurious failures inside unreachable dead branches).
        if self.has_contradiction().is_some() {
            return L0Result::Unknown;
        }
        match op {
            BinOp::Le if a_gt_b => L0Result::Disproved(format!(
                "relational contradiction: `{}` > `{}` disproves `<=`",
                a, b
            )),
            BinOp::Lt if a_ge_b => L0Result::Disproved(format!(
                "relational contradiction: `{}` >= `{}` disproves `<`",
                a, b
            )),
            BinOp::Ge if a_lt_b => L0Result::Disproved(format!(
                "relational contradiction: `{}` < `{}` disproves `>=`",
                a, b
            )),
            BinOp::Gt if a_le_b => L0Result::Disproved(format!(
                "relational contradiction: `{}` <= `{}` disproves `>`",
                a, b
            )),
            BinOp::Eq if known_ne => L0Result::Disproved(format!(
                "relational contradiction: `{}` != `{}` disproves `==`",
                a, b
            )),
            BinOp::Ne if known_eq => L0Result::Disproved(format!(
                "relational contradiction: `{}` == `{}` disproves `!=`",
                a, b
            )),
            _ => L0Result::Unknown,
        }
    }
}
