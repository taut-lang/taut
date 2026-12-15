use super::*;

impl L0Env {
    pub(super) fn normalize_linear_row(row: &mut BTreeMap<String, i128>, canonical_sign: bool) {
        row.retain(|_, v| *v != 0);
        if row.is_empty() {
            return;
        }
        let mut g: i128 = 0;
        for &v in row.values() {
            g = Congruence::gcd(g, v);
        }
        if g > 1 {
            for v in row.values_mut() {
                *v /= g;
            }
        }
        if canonical_sign {
            let lead_neg = row
                .iter()
                .find(|(k, _)| !k.is_empty())
                .or_else(|| row.iter().next())
                .is_some_and(|(_, &v)| v < 0);
            if lead_neg {
                for v in row.values_mut() {
                    if let Some(neg) = v.checked_neg() {
                        *v = neg;
                    } else {
                        row.clear();
                        return;
                    }
                }
            }
        }
    }

    pub fn extract_linear_form(
        expr: &Expr,
        self_var: Option<&str>,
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
                let k = expr_var_name(expr, self_var)?;
                let mut m = BTreeMap::new();
                m.insert(k, 1);
                Some(m)
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => {
                let mut m = Self::extract_linear_form(inner, self_var)?;
                for v in m.values_mut() {
                    *v = v.checked_neg()?;
                }
                Some(m)
            }
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Add => {
                    let mut l = Self::extract_linear_form(left, self_var)?;
                    let r = Self::extract_linear_form(right, self_var)?;
                    for (k, v) in r {
                        let e = l.entry(k).or_insert(0);
                        *e = e.checked_add(v)?;
                    }
                    l.retain(|_, v| *v != 0);
                    Some(l)
                }
                BinOp::Sub => {
                    let l = Self::extract_linear_form(left, self_var)?;
                    let r = Self::extract_linear_form(right, self_var)?;
                    Self::sub_linear_forms(&l, &r)
                }
                BinOp::Mul => {
                    let l = Self::extract_linear_form(left, self_var)?;
                    let r = Self::extract_linear_form(right, self_var)?;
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
                _ => None,
            },
            _ => None,
        }
    }

    pub fn sub_linear_forms(
        l: &BTreeMap<String, i128>,
        r: &BTreeMap<String, i128>,
    ) -> Option<BTreeMap<String, i128>> {
        let mut out = l.clone();
        for (k, &v) in r {
            let e = out.entry(k.clone()).or_insert(0);
            *e = e.checked_sub(v)?;
        }
        out.retain(|_, v| *v != 0);
        Some(out)
    }

    pub(super) fn combine_rows(
        target: &BTreeMap<String, i128>,
        scale_t: i128,
        pivot_row: &BTreeMap<String, i128>,
        scale_p: i128,
    ) -> Option<BTreeMap<String, i128>> {
        let mut out = BTreeMap::new();
        for (k, &v) in target {
            let nv = v.checked_mul(scale_t)?;
            if nv != 0 {
                out.insert(k.clone(), nv);
            }
        }
        for (k, &v) in pivot_row {
            let pv = v.checked_mul(scale_p)?;
            let e = out.entry(k.clone()).or_insert(0);
            *e = e.checked_sub(pv)?;
        }
        out.retain(|_, v| *v != 0);
        Some(out)
    }

    /// Reduces `target` modulo `self.linear_eqs` preserving overall sign (every pivot coeff is `> 0`).
    pub fn reduce_linear_form(&self, target: &BTreeMap<String, i128>) -> Option<BTreeMap<String, i128>> {
        let mut cur = target.clone();
        Self::normalize_linear_row(&mut cur, false);
        for (piv, row) in &self.linear_eqs {
            if let Some(&c_t) = cur.get(piv) {
                if c_t != 0 {
                    let c_p = *row.get(piv)?;
                    if c_p <= 0 {
                        return None;
                    }
                    cur = Self::combine_rows(&cur, c_p, row, c_t)?;
                    Self::normalize_linear_row(&mut cur, false);
                }
            }
        }
        Some(cur)
    }

    /// Returns `true` iff `self.linear_eqs` proves `row == 0`.
    pub fn linear_implies_zero(&self, row: &BTreeMap<String, i128>) -> bool {
        self.reduce_linear_form(row)
            .is_some_and(|r| r.is_empty())
    }

    /// Adds an exact affine equality `row == 0` into the RREF basis (keeping every pivot coeff `> 0`).
    pub fn add_linear_eq(&mut self, row: BTreeMap<String, i128>) {
        if self.linear_eqs.len() >= 48 {
            return;
        }
        let Some(mut cur) = self.reduce_linear_form(&row) else {
            return;
        };
        Self::normalize_linear_row(&mut cur, true);
        let Some(piv) = cur.keys().find(|k| !k.is_empty()).cloned() else {
            return;
        };
        let Some(&c_new) = cur.get(&piv) else {
            return;
        };
        if c_new <= 0 {
            return;
        }
        for (epiv, erow) in &mut self.linear_eqs {
            if let Some(c_e) = erow.get(&piv).copied() {
                if c_e != 0 {
                    if let Some(mut updated) = Self::combine_rows(erow, c_new, &cur, c_e) {
                        Self::normalize_linear_row(&mut updated, false);
                        if updated.get(epiv).copied().unwrap_or(0) < 0 {
                            for v in updated.values_mut() {
                                if let Some(neg) = v.checked_neg() {
                                    *v = neg;
                                } else {
                                    updated.clear();
                                    break;
                                }
                            }
                        }
                        if updated.get(epiv).copied().unwrap_or(0) > 0 {
                            *erow = updated;
                        }
                    }
                }
            }
        }
        self.linear_eqs.push((piv, cur));
    }

    pub fn add_linear_var_eq(&mut self, a: &str, b: &str) {
        if a == b {
            return;
        }
        let mut row = BTreeMap::new();
        row.insert(a.to_string(), 1);
        row.insert(b.to_string(), -1);
        self.add_linear_eq(row);
    }

    /// Projects out all variables matching `name` (or its fields) from `self.linear_eqs`
    /// via exact Gaussian elimination, preserving all implied relations among remaining variables.
    pub fn eliminate_linear_var_matching(&mut self, name: &str) {
        self.eliminate_linear_vars_where(|k| key_matches_var(k, name));
    }

    /// Projects out ONLY the exact variable `name` (leaving dotted fields `name.*` intact)
    /// from `self.linear_eqs` via exact Gaussian elimination.
    pub fn eliminate_linear_exact_var(&mut self, name: &str) {
        self.eliminate_linear_vars_where(|k| k == name);
    }

    fn eliminate_linear_vars_where<F: Fn(&str) -> bool>(&mut self, pred: F) {
        if self.linear_eqs.is_empty() {
            return;
        }
        let mut to_elim: Vec<String> = Vec::new();
        for (_, row) in &self.linear_eqs {
            for k in row.keys() {
                if !k.is_empty() && pred(k) && !to_elim.contains(k) {
                    to_elim.push(k.clone());
                }
            }
        }
        if to_elim.is_empty() {
            return;
        }
        let mut raw_rows: Vec<BTreeMap<String, i128>> =
            std::mem::take(&mut self.linear_eqs).into_iter().map(|(_, r)| r).collect();
        for v in to_elim {
            if let Some(pidx) = raw_rows.iter().position(|r| r.get(&v).copied().unwrap_or(0) != 0) {
                let piv = raw_rows.swap_remove(pidx);
                let c_p = piv[&v];
                let mut next_rows = Vec::with_capacity(raw_rows.len());
                for r in raw_rows {
                    let c_r = r.get(&v).copied().unwrap_or(0);
                    if c_r == 0 {
                        next_rows.push(r);
                    } else if let Some(mut nr) = Self::combine_rows(&r, c_p, &piv, c_r) {
                        Self::normalize_linear_row(&mut nr, true);
                        if nr.keys().any(|k| !k.is_empty()) {
                            next_rows.push(nr);
                        }
                    }
                }
                raw_rows = next_rows;
            }
        }
        for r in raw_rows {
            self.add_linear_eq(r);
        }
    }

    /// Soundly transforms `self.linear_eqs` across `target_key = rhs_expr` (including self-updates
    /// like `self.avail = self.avail - qty` and `self.reserved = self.reserved + qty`).
    pub fn apply_linear_assign(
        &mut self,
        target_key: &str,
        rhs_expr: &Expr,
        self_var: Option<&str>,
    ) {
        let Some(rhs_orig) = Self::extract_linear_form(rhs_expr, self_var) else {
            self.eliminate_linear_var_matching(target_key);
            return;
        };
        const PREV_KEY: &str = "__l0_prev_assign__";
        let old_rows = std::mem::take(&mut self.linear_eqs);
        for (_, row) in old_rows {
            let mut nrow = BTreeMap::new();
            for (k, c) in row {
                let nk = if k == target_key {
                    PREV_KEY.to_string()
                } else {
                    k
                };
                *nrow.entry(nk).or_insert(0) += c;
            }
            self.add_linear_eq(nrow);
        }
        let mut eq: BTreeMap<String, i128> = BTreeMap::new();
        eq.insert(target_key.to_string(), 1);
        for (k, c) in rhs_orig {
            let nk = if k == target_key {
                PREV_KEY.to_string()
            } else {
                k
            };
            let e = eq.entry(nk).or_insert(0);
            if let Some(d) = (*e).checked_sub(c) {
                *e = d;
            } else {
                self.eliminate_linear_var_matching(PREV_KEY);
                return;
            }
        }
        self.add_linear_eq(eq);
        self.eliminate_linear_var_matching(PREV_KEY);
    }

}
