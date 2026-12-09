use super::*;

impl CheckerCtx {
    pub(super) fn record_farkas_audit(
        &mut self,
        obligation: impl Into<String>,
        rule: taut_prove::proof_kernel::KernelRule,
    ) {
        self.farkas_kernel_audited += 1;
        if self.record_kernel_witnesses {
            self.kernel_witnesses.push((obligation.into(), rule));
        }
    }

    /// Audits an L0-discharged list bounds proof (`0 <= index < len(lpath)`) directly with the
    /// minimal-TCB in-process `FarkasUnsat` integer kernel (no Z3 trust required).
    /// Supports bitwise-masked indices, affine offset indices (`xs[lo + 7]`, `xs[j - 1]`),
    /// multi-hop difference-bound witness chains (up to 4 hops), relational lower bounds,
    /// and exact interval proofs. Returns the verified upper-bound `KernelRule::FarkasUnsat`.
    pub(super) fn try_audit_list_bounds_farkas(
        &self,
        lpath: &str,
        index: &Expr,
        env: &L0Env,
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{FarkasLinearLe, KernelRule, verify_kernel_rule};

        if let ExprKind::Binary {
            op: BinOp::BitAnd,
            left,
            right,
        } = &index.kind
        {
            return self
                .try_audit_list_bounds_farkas(lpath, right, env)
                .or_else(|| self.try_audit_list_bounds_farkas(lpath, left, env));
        }

        let var_offset = env.expr_var_offset(index, None);
        let idx_iv = env.eval_abs_int(index, None).interval;

        // 1. Farkas refutation of `index <= -1`:
        let lower_ok = if idx_iv.min >= 0 {
            let lo = idx_iv.min.min(i64::MAX as i128) as i64;
            verify_kernel_rule(
                &KernelRule::FarkasUnsat {
                    constraints: vec![
                        FarkasLinearLe { terms: vec![("idx".into(), -1)], rhs: -lo },
                        FarkasLinearLe { terms: vec![("idx".into(), 1)], rhs: -1 },
                    ],
                    multipliers: vec![1, 1],
                },
                None,
            )
            .is_ok()
        } else if let Some((ref idx_var, offset)) = var_offset {
            let mut found = false;
            if let Some(neg_rhs) = (-1i128).checked_sub(offset) {
                if (i64::MIN as i128..=i64::MAX as i128).contains(&neg_rhs) {
                    for (base, base_abs) in &env.ints {
                        let base_min = base_abs.interval.min;
                        if base_min < 0 {
                            continue;
                        }
                        let Some((d_bv, edges)) = env.diff_path_upper_bound(base, idx_var, 4) else {
                            continue;
                        };
                        let Some(lb) = base_min.checked_sub(d_bv).and_then(|v| v.checked_add(offset))
                        else {
                            continue;
                        };
                        if lb < 0 {
                            continue;
                        }
                        let b_lo = base_min.min(i64::MAX as i128) as i64;
                        let mut constraints = Vec::with_capacity(edges.len() + 2);
                        constraints.push(FarkasLinearLe {
                            terms: vec![(base.clone(), -1)],
                            rhs: -b_lo,
                        });
                        let mut edges_ok = true;
                        for (eu, ev, w) in &edges {
                            if !(i64::MIN as i128..=i64::MAX as i128).contains(w) {
                                edges_ok = false;
                                break;
                            }
                            constraints.push(FarkasLinearLe {
                                terms: vec![(eu.clone(), 1), (ev.clone(), -1)],
                                rhs: *w as i64,
                            });
                        }
                        if !edges_ok {
                            continue;
                        }
                        constraints.push(FarkasLinearLe {
                            terms: vec![(idx_var.clone(), 1)],
                            rhs: neg_rhs as i64,
                        });
                        let multipliers = vec![1; constraints.len()];
                        if verify_kernel_rule(
                            &KernelRule::FarkasUnsat {
                                constraints,
                                multipliers,
                            },
                            None,
                        )
                        .is_ok()
                        {
                            found = true;
                            break;
                        }
                    }
                }
            }
            found
        } else {
            false
        };
        if !lower_ok {
            return None;
        }

        // 2. Farkas refutation of `len - index <= 0` from multi-hop DBM chains (including offsets)
        //    or exact intervals:
        let len_key = format!("__len__{}", lpath.replace('.', "__"));
        if let Some((idx_var, offset)) = var_offset {
            if let Some((d, edges)) = env.diff_path_upper_bound(&idx_var, &len_key, 4) {
                if d.checked_add(offset).is_some_and(|s| s <= -1)
                    && (i64::MIN as i128..=i64::MAX as i128).contains(&offset)
                {
                    if edges.is_empty() {
                        // Direct `len(xs) + offset` with `offset <= -1`
                        let rule = KernelRule::FarkasUnsat {
                            constraints: vec![
                                FarkasLinearLe {
                                    terms: vec![("idx".into(), 1), (len_key.clone(), -1)],
                                    rhs: offset as i64,
                                },
                                FarkasLinearLe {
                                    terms: vec![(len_key.clone(), 1), ("idx".into(), -1)],
                                    rhs: 0,
                                },
                            ],
                            multipliers: vec![1, 1],
                        };
                        if verify_kernel_rule(&rule, None).is_ok() {
                            return Some(rule);
                        }
                    } else {
                        let mut constraints = Vec::with_capacity(edges.len() + 1);
                        let mut edges_ok = true;
                        for (eu, ev, w) in edges {
                            if !(i64::MIN as i128..=i64::MAX as i128).contains(&w) {
                                edges_ok = false;
                                break;
                            }
                            constraints.push(FarkasLinearLe {
                                terms: vec![(eu, 1), (ev, -1)],
                                rhs: w as i64,
                            });
                        }
                        if edges_ok {
                            // Negation of `idx_var + offset < len_key` is `len_key - idx_var <= offset`
                            constraints.push(FarkasLinearLe {
                                terms: vec![(len_key.clone(), 1), (idx_var, -1)],
                                rhs: offset as i64,
                            });
                            let multipliers = vec![1; constraints.len()];
                            let rule = KernelRule::FarkasUnsat {
                                constraints,
                                multipliers,
                            };
                            if verify_kernel_rule(&rule, None).is_ok() {
                                return Some(rule);
                            }
                        }
                    }
                }
            }
        }
        let len_iv = env.get_int(&len_key).interval;
        if idx_iv.max < len_iv.min
            && (i64::MIN as i128..=i64::MAX as i128).contains(&idx_iv.max)
            && (i64::MIN as i128..=i64::MAX as i128).contains(&len_iv.min)
            && len_iv.min > i64::MIN as i128
        {
            let rule = KernelRule::FarkasUnsat {
                constraints: vec![
                    FarkasLinearLe { terms: vec![("idx".into(), 1)], rhs: idx_iv.max as i64 },
                    FarkasLinearLe { terms: vec![("len".into(), -1)], rhs: -(len_iv.min as i64) },
                    FarkasLinearLe {
                        terms: vec![("len".into(), 1), ("idx".into(), -1)],
                        rhs: 0,
                    },
                ],
                multipliers: vec![1, 1, 1],
            };
            if verify_kernel_rule(&rule, None).is_ok() {
                return Some(rule);
            }
        }
        None
    }

    /// Audits an L0-proved overflow-free integer operation (`+`, `-`, linear `*`) with the
    /// minimal-TCB in-process `FarkasUnsat` kernel.
    pub(super) fn try_audit_overflow_farkas(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        target_sk: Option<ScalarKind>,
        env: &L0Env,
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{FarkasLinearLe, KernelRule, verify_kernel_rule};

        let (ty_min, ty_max) = crate::mir::scalar_int_bounds(target_sk);
        if ty_min < i64::MIN as i128 || ty_max > i64::MAX as i128 {
            return None;
        }
        let neg_ty_max_p1 = -(ty_max + 1); // `i64::MIN` when `ty_max == i64::MAX` (exact i64!)
        if !(i64::MIN as i128..=i64::MAX as i128).contains(&neg_ty_max_p1) {
            return None;
        }
        let li = env.eval_abs_int(left, None).interval;
        let ri = env.eval_abs_int(right, None).interval;
        let in_i64_neg = |v: i128| v > i64::MIN as i128 && v <= i64::MAX as i128;

        match op {
            BinOp::Add => {
                // 1. Exact interval proof for `a + b in [ty_min, ty_max]`:
                if in_i64_neg(li.min)
                    && in_i64_neg(li.max)
                    && in_i64_neg(ri.min)
                    && in_i64_neg(ri.max)
                {
                    if let (Some(lo), Some(hi)) =
                        (li.min.checked_add(ri.min), li.max.checked_add(ri.max))
                    {
                        if lo >= ty_min && hi <= ty_max {
                            let upper_rule = KernelRule::FarkasUnsat {
                                constraints: vec![
                                    FarkasLinearLe { terms: vec![("a".into(), 1)], rhs: li.max as i64 },
                                    FarkasLinearLe { terms: vec![("b".into(), 1)], rhs: ri.max as i64 },
                                    FarkasLinearLe {
                                        terms: vec![("a".into(), -1), ("b".into(), -1)],
                                        rhs: neg_ty_max_p1 as i64,
                                    },
                                ],
                                multipliers: vec![1, 1, 1],
                            };
                            let lower_rhs = if lo >= 0 {
                                Some(-1i64)
                            } else if ty_min > i64::MIN as i128 {
                                Some((ty_min - 1) as i64)
                            } else {
                                None
                            };
                            if let Some(lrhs) = lower_rhs {
                                let lower_rule = KernelRule::FarkasUnsat {
                                    constraints: vec![
                                        FarkasLinearLe { terms: vec![("a".into(), -1)], rhs: -(li.min as i64) },
                                        FarkasLinearLe { terms: vec![("b".into(), -1)], rhs: -(ri.min as i64) },
                                        FarkasLinearLe {
                                            terms: vec![("a".into(), 1), ("b".into(), 1)],
                                            rhs: lrhs,
                                        },
                                    ],
                                    multipliers: vec![1, 1, 1],
                                };
                                if verify_kernel_rule(&upper_rule, None).is_ok()
                                    && verify_kernel_rule(&lower_rule, None).is_ok()
                                {
                                    return Some(upper_rule);
                                }
                            }
                        }
                    }
                }
                // 2. Symbolic relational `Int` proof: `x + c` where `x >= 0`, `c > 0`, `x - y <= -c`:
                if matches!(target_sk, None | Some(ScalarKind::I64)) {
                    let check_rel = |var_expr: &Expr, c_val: i64, v_min: i128| -> Option<KernelRule> {
                        if c_val <= 0 || v_min < 0 {
                            return None;
                        }
                        let v = expr_simple_path(var_expr)?;
                        let ((_, y), &d) = env
                            .diffs
                            .iter()
                            .find(|((a, _), d)| a == &v && **d <= -(c_val as i128) && **d >= i64::MIN as i128)?;
                        let neg_rhs = (i64::MIN as i128).checked_add(c_val as i128)?;
                        if !(i64::MIN as i128..=i64::MAX as i128).contains(&neg_rhs) {
                            return None;
                        }
                        // Refute `v + c >= i64::MAX + 1` <=> `-v <= i64::MIN + c`:
                        let upper_rule = KernelRule::FarkasUnsat {
                            constraints: vec![
                                FarkasLinearLe {
                                    terms: vec![(v.clone(), 1), (y.clone(), -1)],
                                    rhs: d as i64,
                                },
                                FarkasLinearLe {
                                    terms: vec![(y.clone(), 1)],
                                    rhs: i64::MAX,
                                },
                                FarkasLinearLe {
                                    terms: vec![(v, -1)],
                                    rhs: neg_rhs as i64,
                                },
                            ],
                            multipliers: vec![1, 1, 1],
                        };
                        if verify_kernel_rule(&upper_rule, None).is_ok() {
                            return Some(upper_rule);
                        }
                        None
                    };
                    if let ExprKind::Int(c) = right.kind {
                        if let Some(r) = check_rel(left, c, li.min) {
                            return Some(r);
                        }
                    }
                    if let ExprKind::Int(c) = left.kind {
                        if let Some(r) = check_rel(right, c, ri.min) {
                            return Some(r);
                        }
                    }
                }
                None
            }
            BinOp::Sub => {
                // 1. Exact interval proof for `a - b in [ty_min, ty_max]`:
                if in_i64_neg(li.min)
                    && in_i64_neg(li.max)
                    && in_i64_neg(ri.min)
                    && in_i64_neg(ri.max)
                {
                    if let (Some(lo), Some(hi)) =
                        (li.min.checked_sub(ri.max), li.max.checked_sub(ri.min))
                    {
                        if lo >= ty_min && hi <= ty_max {
                            let upper_rule = KernelRule::FarkasUnsat {
                                constraints: vec![
                                    FarkasLinearLe { terms: vec![("a".into(), 1)], rhs: li.max as i64 },
                                    FarkasLinearLe { terms: vec![("b".into(), -1)], rhs: -(ri.min as i64) },
                                    FarkasLinearLe {
                                        terms: vec![("a".into(), -1), ("b".into(), 1)],
                                        rhs: neg_ty_max_p1 as i64,
                                    },
                                ],
                                multipliers: vec![1, 1, 1],
                            };
                            let lower_rhs = if lo >= 0 {
                                Some(-1i64)
                            } else if ty_min > i64::MIN as i128 {
                                Some((ty_min - 1) as i64)
                            } else {
                                None
                            };
                            if let Some(lrhs) = lower_rhs {
                                let lower_rule = KernelRule::FarkasUnsat {
                                    constraints: vec![
                                        FarkasLinearLe { terms: vec![("a".into(), -1)], rhs: -(li.min as i64) },
                                        FarkasLinearLe { terms: vec![("b".into(), 1)], rhs: ri.max as i64 },
                                        FarkasLinearLe {
                                            terms: vec![("a".into(), 1), ("b".into(), -1)],
                                            rhs: lrhs,
                                        },
                                    ],
                                    multipliers: vec![1, 1, 1],
                                };
                                if verify_kernel_rule(&upper_rule, None).is_ok()
                                    && verify_kernel_rule(&lower_rule, None).is_ok()
                                {
                                    return Some(upper_rule);
                                }
                            }
                        }
                    }
                }
                // 2. Symbolic relational `Int` proof: `y - x` where `0 <= x <= y`:
                if matches!(target_sk, None | Some(ScalarKind::I64)) {
                    if let (Some(y), Some(x)) = (expr_simple_path(left), expr_simple_path(right)) {
                        if li.min >= 0 && ri.min >= 0 {
                            if let Some((d, edges)) = env.diff_path_upper_bound(&x, &y, 4) {
                                if d <= 0 && !edges.is_empty() {
                                    let mut lower_constraints = Vec::with_capacity(edges.len() + 1);
                                    let mut edges_ok = true;
                                    for (eu, ev, w) in edges {
                                        if !(i64::MIN as i128..=i64::MAX as i128).contains(&w) {
                                            edges_ok = false;
                                            break;
                                        }
                                        lower_constraints.push(FarkasLinearLe {
                                            terms: vec![(eu, 1), (ev, -1)],
                                            rhs: w as i64,
                                        });
                                    }
                                    if edges_ok {
                                        lower_constraints.push(FarkasLinearLe {
                                            terms: vec![(y.clone(), 1), (x.clone(), -1)],
                                            rhs: -1,
                                        });
                                        let lower_rule = KernelRule::FarkasUnsat {
                                            multipliers: vec![1; lower_constraints.len()],
                                            constraints: lower_constraints,
                                        };
                                        let upper_rule = KernelRule::FarkasUnsat {
                                            constraints: vec![
                                                FarkasLinearLe { terms: vec![(y.clone(), 1)], rhs: i64::MAX },
                                                FarkasLinearLe { terms: vec![(x.clone(), -1)], rhs: 0 },
                                                FarkasLinearLe {
                                                    terms: vec![(y, -1), (x, 1)],
                                                    rhs: i64::MIN,
                                                },
                                            ],
                                            multipliers: vec![1, 1, 1],
                                        };
                                        if verify_kernel_rule(&lower_rule, None).is_ok()
                                            && verify_kernel_rule(&upper_rule, None).is_ok()
                                        {
                                            return Some(lower_rule);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // `x - c` where `x >= 0` and `0 <= c <= i64::MAX`:
                    if let ExprKind::Int(c) = right.kind {
                        if c >= 0 && li.min >= 0 && li.max <= i64::MAX as i128 {
                            let rhs_up = (i64::MIN as i128).saturating_sub(c as i128);
                            let _ = rhs_up;
                            // Upper: `x <= i64::MAX` and `-x <= i64::MIN` (since `c >= 0`, `x - c >= i64::MAX + 1 => x >= i64::MAX + 1`)
                            let upper_rule = KernelRule::FarkasUnsat {
                                constraints: vec![
                                    FarkasLinearLe { terms: vec![("x".into(), 1)], rhs: i64::MAX },
                                    FarkasLinearLe { terms: vec![("x".into(), -1)], rhs: i64::MIN },
                                ],
                                multipliers: vec![1, 1],
                            };
                            // Lower: `-x <= 0` and `x <= -1` (since `x >= 0`, `x - c <= -c - 1 => x <= -1`, and `-c >= -i64::MAX > i64::MIN`)
                            let lower_rule = KernelRule::FarkasUnsat {
                                constraints: vec![
                                    FarkasLinearLe { terms: vec![("x".into(), -1)], rhs: 0 },
                                    FarkasLinearLe { terms: vec![("x".into(), 1)], rhs: -1 },
                                ],
                                multipliers: vec![1, 1],
                            };
                            if verify_kernel_rule(&upper_rule, None).is_ok()
                                && verify_kernel_rule(&lower_rule, None).is_ok()
                            {
                                return Some(upper_rule);
                            }
                        }
                    }
                }
                None
            }
            BinOp::Mul => {
                // Linear constant multiplication `k * x` or `x * k` with `k > 0`:
                let (k_opt, x_iv) = if li.min == li.max && li.min > 0 && li.min <= i64::MAX as i128 {
                    (Some(li.min as i64), ri)
                } else if ri.min == ri.max && ri.min > 0 && ri.min <= i64::MAX as i128 {
                    (Some(ri.min as i64), li)
                } else {
                    (None, li)
                };
                if let Some(k) = k_opt {
                    if in_i64_neg(x_iv.min) && in_i64_neg(x_iv.max) {
                        if let (Some(lo), Some(hi)) = (
                            (k as i128).checked_mul(x_iv.min),
                            (k as i128).checked_mul(x_iv.max),
                        ) {
                            if lo >= ty_min && hi <= ty_max {
                                let upper_rule = KernelRule::FarkasUnsat {
                                    constraints: vec![
                                        FarkasLinearLe { terms: vec![("x".into(), 1)], rhs: x_iv.max as i64 },
                                        FarkasLinearLe {
                                            terms: vec![("x".into(), -k)],
                                            rhs: neg_ty_max_p1 as i64,
                                        },
                                    ],
                                    multipliers: vec![k, 1],
                                };
                                let lower_rhs = if lo >= 0 {
                                    Some(-1i64)
                                } else if ty_min > i64::MIN as i128 {
                                    Some((ty_min - 1) as i64)
                                } else {
                                    None
                                };
                                if let Some(lrhs) = lower_rhs {
                                    let lower_rule = KernelRule::FarkasUnsat {
                                        constraints: vec![
                                            FarkasLinearLe {
                                                terms: vec![("x".into(), -1)],
                                                rhs: -(x_iv.min as i64),
                                            },
                                            FarkasLinearLe { terms: vec![("x".into(), k)], rhs: lrhs },
                                        ],
                                        multipliers: vec![k, 1],
                                    };
                                    if verify_kernel_rule(&upper_rule, None).is_ok()
                                        && verify_kernel_rule(&lower_rule, None).is_ok()
                                    {
                                        return Some(upper_rule);
                                    }
                                }
                            }
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Audits an L0-proved NonZero integer division/modulo denominator with `FarkasUnsat`.
    pub(super) fn try_audit_nonzero_div_farkas(
        &self,
        denom: &Expr,
        env: &L0Env,
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{FarkasLinearLe, KernelRule, verify_kernel_rule};

        let iv = env.eval_abs_int(denom, None).interval;
        let rule = if iv.min >= 1 {
            let lo = iv.min.min(i64::MAX as i128) as i64;
            KernelRule::FarkasUnsat {
                constraints: vec![
                    FarkasLinearLe { terms: vec![("denom".into(), -1)], rhs: -lo },
                    FarkasLinearLe { terms: vec![("denom".into(), 1)], rhs: 0 },
                ],
                multipliers: vec![1, 1],
            }
        } else if iv.max <= -1 {
            let hi = iv.max.max(i64::MIN as i128) as i64;
            KernelRule::FarkasUnsat {
                constraints: vec![
                    FarkasLinearLe { terms: vec![("denom".into(), 1)], rhs: hi },
                    FarkasLinearLe { terms: vec![("denom".into(), -1)], rhs: 0 },
                ],
                multipliers: vec![1, 1],
            }
        } else {
            return None;
        };
        if verify_kernel_rule(&rule, None).is_ok() {
            Some(rule)
        } else {
            None
        }
    }

    /// Extracts a genuine, zero-placeholder, independently kernel-verifiable witness
    /// (`EufUnsat`, `ResolutionUnsat`, `FarkasUnsat`, `IntervalContains`, or `CongruenceAdd`)
    /// for an L0-discharged predicate. Returns `None` if no exact sound witness can be constructed
    /// (NEVER fabricates dummy witnesses).
    pub(super) fn try_audit_l0_predicate_kernel(
        &self,
        pred: &Expr,
        self_var: Option<&str>,
        env: &L0Env,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        context: &str,
    ) -> Option<(String, taut_prove::proof_kernel::KernelRule)> {
        if let Some(euf_rule) = self.try_audit_euf_congruence_kernel(pred, self_var, env, smt_premises) {
            return Some((format!("EUF congruence: {}", context), euf_rule));
        }
        if let Some(rup_rule) = self.try_audit_resolution_rup_kernel(pred, self_var, smt_premises) {
            return Some((format!("SAT/RUP resolution: {}", context), rup_rule));
        }
        if let Some(rule) = self.try_extract_l0_arith_witness(pred, self_var, env, 0) {
            return Some((context.to_string(), rule));
        }
        None
    }

    pub(super) fn farkas_lower_bound_witness(
        var_name: &str,
        lo: i128,
        req_lo: i128,
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{FarkasLinearLe, KernelRule, verify_kernel_rule};
        if lo < req_lo {
            return None;
        }
        let neg_lo = lo.checked_neg()?;
        let neg_goal_rhs = req_lo.checked_sub(1)?;
        let neg_lo_i64 = i64::try_from(neg_lo).ok()?;
        let neg_goal_i64 = i64::try_from(neg_goal_rhs).ok()?;
        let rule = KernelRule::FarkasUnsat {
            constraints: vec![
                FarkasLinearLe { terms: vec![(var_name.to_string(), -1)], rhs: neg_lo_i64 },
                FarkasLinearLe { terms: vec![(var_name.to_string(), 1)], rhs: neg_goal_i64 },
            ],
            multipliers: vec![1, 1],
        };
        if verify_kernel_rule(&rule, None).is_ok() { Some(rule) } else { None }
    }

    pub(super) fn farkas_upper_bound_witness(
        var_name: &str,
        hi: i128,
        req_hi: i128,
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{FarkasLinearLe, KernelRule, verify_kernel_rule};
        if hi > req_hi {
            return None;
        }
        let hi_i64 = i64::try_from(hi).ok()?;
        let neg_goal_rhs = req_hi.checked_add(1)?.checked_neg()?;
        let neg_goal_i64 = i64::try_from(neg_goal_rhs).ok()?;
        let rule = KernelRule::FarkasUnsat {
            constraints: vec![
                FarkasLinearLe { terms: vec![(var_name.to_string(), 1)], rhs: hi_i64 },
                FarkasLinearLe { terms: vec![(var_name.to_string(), -1)], rhs: neg_goal_i64 },
            ],
            multipliers: vec![1, 1],
        };
        if verify_kernel_rule(&rule, None).is_ok() { Some(rule) } else { None }
    }

    fn try_extract_l0_cmp_witness(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        self_var: Option<&str>,
        env: &L0Env,
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{FarkasLinearLe, KernelRule, verify_kernel_rule};

        // 1. Modular congruence (`a % m == r`)
        if op == BinOp::Eq {
            if let ExprKind::Binary { op: BinOp::Mod, left: a, right: m_expr } = &left.kind {
                if let (Some(m), Some(r)) = (env.eval_const_int(m_expr, self_var), env.eval_const_int(right, self_var)) {
                    if m > 0 {
                        let a_abs = env.eval_abs_int(a, self_var);
                        if a_abs.cong.modulus > 0 && a_abs.cong.modulus % m == 0 {
                            let rem = a_abs.cong.rem.rem_euclid(m);
                            if rem == r.rem_euclid(m) {
                                let rule = KernelRule::CongruenceAdd {
                                    modulus: m as i64,
                                    r1: rem as i64,
                                    r2: 0,
                                    r_out: r as i64,
                                };
                                if verify_kernel_rule(&rule, None).is_ok() {
                                    return Some(rule);
                                }
                            }
                        }
                    }
                }
            }
        }

        // 1b. Disjoint bitfield AND-zero proof (`(lhs & rhs) == 0` or `0 == (lhs & rhs)`):
        // Certifies zero bitfield overlap genuinely via `KernelRule::BvBoundsUnsat` with known bitmasks!
        if op == BinOp::Eq {
            let bitand_pair = match (&left.kind, &right.kind) {
                (ExprKind::Binary { op: BinOp::BitAnd, left: a, right: b }, _)
                    if env.eval_const_int(right, self_var) == Some(0) =>
                {
                    Some((a.as_ref(), b.as_ref()))
                }
                (_, ExprKind::Binary { op: BinOp::BitAnd, left: a, right: b })
                    if env.eval_const_int(left, self_var) == Some(0) =>
                {
                    Some((a.as_ref(), b.as_ref()))
                }
                _ => None,
            };
            if let Some((a, b)) = bitand_pair {
                if let (Some((_, ma)), Some((_, mb))) = (
                    env.eval_bit_mask(a, self_var),
                    env.eval_bit_mask(b, self_var),
                ) {
                    if (ma & mb) == 0 {
                        let a_iv = env.eval_abs_int(a, self_var).interval;
                        let b_iv = env.eval_abs_int(b, self_var).interval;
                        let a_lo = a_iv.min.max(0);
                        let a_hi = a_iv.max.min(i128::from(ma));
                        let b_lo = b_iv.min.max(0);
                        let b_hi = b_iv.max.min(i128::from(mb));
                        if a_lo <= a_hi && b_lo <= b_hi {
                            let rule = KernelRule::BvBoundsUnsat {
                                bits: 64,
                                signed: true,
                                op: taut_prove::proof_kernel::KernelBvOp::BitAnd,
                                a_lo,
                                a_hi,
                                b_lo,
                                b_hi,
                                out_lo: 0,
                                out_hi: 0,
                                require_no_wrap: true,
                                forbid_lo: Some(1),
                                forbid_hi: Some(i64::MAX as i128),
                                a_mask: Some(ma),
                                b_mask: Some(mb),
                            };
                            if verify_kernel_rule(&rule, None).is_ok() {
                                return Some(rule);
                            }
                        }
                    }
                }
            }
        }

        // 1c. Bitfield pack/unpack invertibility (`((a << k) | b) >> k == a`,
        // `((a << k) | b) & ((1 << k) - 1) == b`) and in-range sign-extension identity
        // (`(x << s) >> s == x`): certified genuinely via `KernelRule::BvBoundsUnsat`!
        if op == BinOp::Eq {
            for (cand_side, other_side) in [(left, right), (right, left)] {
                if let Some(unpacked) = env.simplify_bit_unpack(cand_side, self_var)
                    && (unpacked.kind == other_side.kind
                        || (taut_prove::l0::expr_var_name(&unpacked, self_var).is_some()
                            && taut_prove::l0::expr_var_name(&unpacked, self_var)
                                == taut_prove::l0::expr_var_name(other_side, self_var)))
                {
                    // Certify disjointness of the packed bitfields or sign-extension width via BvBoundsUnsat!
                    if let ExprKind::Binary {
                        op: BinOp::Shr,
                        left: shr_lhs,
                        right: shr_rhs,
                    } = &cand_side.kind
                    {
                        if let Some(s) = env.eval_const_int(shr_rhs, self_var)
                            && (1..=63).contains(&s)
                        {
                            if let ExprKind::Binary {
                                op: BinOp::Shl,
                                left: inner_x,
                                right: shl_rhs,
                            } = &shr_lhs.kind
                                && env.eval_const_int(shl_rhs, self_var) == Some(s)
                            {
                                let w = 64 - s;
                                let x_iv = env.eval_abs_int(inner_x, self_var).interval;
                                let rule = KernelRule::BvBoundsUnsat {
                                    bits: 64,
                                    signed: true,
                                    op: taut_prove::proof_kernel::KernelBvOp::Sext,
                                    a_lo: x_iv.min,
                                    a_hi: x_iv.max,
                                    b_lo: w,
                                    b_hi: w,
                                    out_lo: x_iv.min,
                                    out_hi: x_iv.max,
                                    require_no_wrap: true,
                                    forbid_lo: None,
                                    forbid_hi: None,
                                    a_mask: None,
                                    b_mask: None,
                                };
                                if verify_kernel_rule(&rule, None).is_ok() {
                                    return Some(rule);
                                }
                            } else if let Some((hi_e, pack_k, lo_e)) =
                                env.extract_bit_pack(shr_lhs, self_var)
                            {
                                let hi_iv = env.eval_abs_int(&hi_e, self_var).interval;
                                let lo_iv = env.eval_abs_int(&lo_e, self_var).interval;
                                let a_lo = (hi_iv.min.max(0)) << pack_k;
                                let a_hi = (hi_iv.max.max(0)) << pack_k;
                                let b_lo = lo_iv.min.max(0);
                                let b_hi = lo_iv.max.max(0);
                                let ma = (i64::MAX as u64) & (!((1u64 << pack_k) - 1));
                                let mb = (1u64 << pack_k) - 1;
                                if a_lo <= a_hi && b_lo <= b_hi && a_hi <= i128::from(ma) && b_hi <= i128::from(mb) {
                                    let rule = KernelRule::BvBoundsUnsat {
                                        bits: 64,
                                        signed: true,
                                        op: taut_prove::proof_kernel::KernelBvOp::BitAnd,
                                        a_lo,
                                        a_hi,
                                        b_lo,
                                        b_hi,
                                        out_lo: 0,
                                        out_hi: 0,
                                        require_no_wrap: true,
                                        forbid_lo: Some(1),
                                        forbid_hi: Some(i64::MAX as i128),
                                        a_mask: Some(ma),
                                        b_mask: Some(mb),
                                    };
                                    if verify_kernel_rule(&rule, None).is_ok() {
                                        return Some(rule);
                                    }
                                }
                            }
                        }
                    } else if let ExprKind::Binary {
                        op: BinOp::BitAnd,
                        left: al,
                        right: ar,
                    } = &cand_side.kind
                    {
                        for packed_side in [al.as_ref(), ar.as_ref()] {
                            if let Some((hi_e, pack_k, lo_e)) =
                                env.extract_bit_pack(packed_side, self_var)
                            {
                                let hi_iv = env.eval_abs_int(&hi_e, self_var).interval;
                                let lo_iv = env.eval_abs_int(&lo_e, self_var).interval;
                                let a_lo = (hi_iv.min.max(0)) << pack_k;
                                let a_hi = (hi_iv.max.max(0)) << pack_k;
                                let b_lo = lo_iv.min.max(0);
                                let b_hi = lo_iv.max.max(0);
                                let ma = (i64::MAX as u64) & (!((1u64 << pack_k) - 1));
                                let mb = (1u64 << pack_k) - 1;
                                if a_lo <= a_hi && b_lo <= b_hi && a_hi <= i128::from(ma) && b_hi <= i128::from(mb) {
                                    let rule = KernelRule::BvBoundsUnsat {
                                        bits: 64,
                                        signed: true,
                                        op: taut_prove::proof_kernel::KernelBvOp::BitAnd,
                                        a_lo,
                                        a_hi,
                                        b_lo,
                                        b_hi,
                                        out_lo: 0,
                                        out_hi: 0,
                                        require_no_wrap: true,
                                        forbid_lo: Some(1),
                                        forbid_hi: Some(i64::MAX as i128),
                                        a_mask: Some(ma),
                                        b_mask: Some(mb),
                                    };
                                    if verify_kernel_rule(&rule, None).is_ok() {
                                        return Some(rule);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // 1d. IEEE-754 finite float interval comparison witness via exact order-preserving binary64 key!
        if matches!(op, BinOp::Ge | BinOp::Gt | BinOp::Le | BinOp::Lt) {
            if let (Some((l0, l1)), Some((r0, r1))) = (
                env.eval_abs_float(left, self_var),
                env.eval_abs_float(right, self_var),
            ) {
                let ieee_key = |x: f64| -> Option<i64> {
                    if !x.is_finite() {
                        return None;
                    }
                    if x == 0.0 {
                        return Some(0);
                    }
                    let u = x.to_bits() as i64;
                    if u < 0 {
                        Some(-(u & i64::MAX))
                    } else {
                        Some(u)
                    }
                };
                if let (Some(kl0), Some(kl1), Some(kr0), Some(kr1)) =
                    (ieee_key(l0), ieee_key(l1), ieee_key(r0), ieee_key(r1))
                {
                    let rule_opt = match op {
                        BinOp::Ge if kl0 >= kr1 => Some(KernelRule::IntervalContains {
                            lo: kl0,
                            hi: kl1,
                            req_lo: Some(kr1),
                            req_hi: None,
                        }),
                        BinOp::Gt if kl0 > kr1 => kr1.checked_add(1).map(|r| KernelRule::IntervalContains {
                            lo: kl0,
                            hi: kl1,
                            req_lo: Some(r),
                            req_hi: None,
                        }),
                        BinOp::Le if kl1 <= kr0 => Some(KernelRule::IntervalContains {
                            lo: kl0,
                            hi: kl1,
                            req_lo: None,
                            req_hi: Some(kr0),
                        }),
                        BinOp::Lt if kl1 < kr0 => kr0.checked_sub(1).map(|r| KernelRule::IntervalContains {
                            lo: kl0,
                            hi: kl1,
                            req_lo: None,
                            req_hi: Some(r),
                        }),
                        _ => None,
                    };
                    if let Some(rule) = rule_opt
                        && verify_kernel_rule(&rule, None).is_ok()
                    {
                        return Some(rule);
                    }
                }
            }
        }

        // 2. Difference-bound / Octagon chain (`u + c1 <= v + c2` etc.)
        if let (Some((u, c1)), Some((v, c2))) = (
            env.expr_var_offset(left, self_var),
            env.expr_var_offset(right, self_var),
        ) {
            if u == v {
                let d = c1.checked_sub(c2)?;
                let ok = match op {
                    BinOp::Le => d <= 0,
                    BinOp::Lt => d < 0,
                    BinOp::Ge => d >= 0,
                    BinOp::Gt => d > 0,
                    BinOp::Eq => d == 0,
                    BinOp::Ne => d != 0,
                    _ => false,
                };
                if ok {
                    if let Ok(di) = i64::try_from(d) {
                        let (req_lo, req_hi) = match op {
                            BinOp::Le => (None, Some(0)),
                            BinOp::Lt => (None, Some(-1)),
                            BinOp::Ge => (Some(0), None),
                            BinOp::Gt => (Some(1), None),
                            BinOp::Eq => (Some(0), Some(0)),
                            BinOp::Ne => if di > 0 { (Some(1), None) } else { (None, Some(-1)) },
                            _ => (None, None),
                        };
                        let rule = KernelRule::IntervalContains { lo: di, hi: di, req_lo, req_hi };
                        if verify_kernel_rule(&rule, None).is_ok() {
                            return Some(rule);
                        }
                    }
                }
            } else {
                let build_diff_farkas = |src: String, dst: String, req: i128| -> Option<KernelRule> {
                    let (d_sd, edges) = env.diff_path_upper_bound(&src, &dst, 4)?;
                    if d_sd > req || edges.is_empty() {
                        return None;
                    }
                    let neg_rhs = req.checked_add(1)?.checked_neg()?;
                    let neg_rhs_i64 = i64::try_from(neg_rhs).ok()?;
                    let mut constraints = Vec::with_capacity(edges.len() + 1);
                    for (eu, ev, w) in edges {
                        let wi = i64::try_from(w).ok()?;
                        constraints.push(FarkasLinearLe {
                            terms: vec![(eu, 1), (ev, -1)],
                            rhs: wi,
                        });
                    }
                    constraints.push(FarkasLinearLe {
                        terms: vec![(src, -1), (dst, 1)],
                        rhs: neg_rhs_i64,
                    });
                    let rule = KernelRule::FarkasUnsat {
                        multipliers: vec![1; constraints.len()],
                        constraints,
                    };
                    verify_kernel_rule(&rule, None).ok().map(|()| rule)
                };
                if op == BinOp::Eq {
                    if let (Some(req_uv), Some(req_vu)) = (c2.checked_sub(c1), c1.checked_sub(c2)) {
                        if let (Some(r_uv), Some(_r_vu)) = (
                            build_diff_farkas(u.clone(), v.clone(), req_uv),
                            build_diff_farkas(v.clone(), u.clone(), req_vu),
                        ) {
                            return Some(r_uv);
                        }
                    }
                } else {
                    let canon = match op {
                        BinOp::Le => c2.checked_sub(c1).map(|req| (u.clone(), v.clone(), req)),
                        BinOp::Lt => c2.checked_sub(c1).and_then(|d| d.checked_sub(1)).map(|req| (u.clone(), v.clone(), req)),
                        BinOp::Ge => c1.checked_sub(c2).map(|req| (v.clone(), u.clone(), req)),
                        BinOp::Gt => c1.checked_sub(c2).and_then(|d| d.checked_sub(1)).map(|req| (v.clone(), u.clone(), req)),
                        _ => None,
                    };
                    if let Some((src, dst, req)) = canon {
                        if let Some(rule) = build_diff_farkas(src, dst, req) {
                            return Some(rule);
                        }
                    }
                }
            }
        }

        // 3. Direct interval bound against a constant RHS (`lhs <op> c`)
        if let Some(c) = env.eval_const_int(right, self_var) {
            let li = env.eval_abs_int(left, self_var).interval;
            let vlabel = expr_simple_path(left).unwrap_or_else(|| "lhs".to_string());
            let cand = match op {
                BinOp::Ge if li.min >= c => Self::farkas_lower_bound_witness(&vlabel, li.min, c),
                BinOp::Gt if li.min > c => c.checked_add(1).and_then(|r| Self::farkas_lower_bound_witness(&vlabel, li.min, r)),
                BinOp::Le if li.max <= c => Self::farkas_upper_bound_witness(&vlabel, li.max, c),
                BinOp::Lt if li.max < c => c.checked_sub(1).and_then(|r| Self::farkas_upper_bound_witness(&vlabel, li.max, r)),
                BinOp::Eq if li.min == c && li.max == c => {
                    i64::try_from(c).ok().map(|ci| KernelRule::IntervalContains {
                        lo: ci, hi: ci, req_lo: Some(ci), req_hi: Some(ci),
                    })
                }
                BinOp::Ne if li.min > c => c.checked_add(1).and_then(|r| Self::farkas_lower_bound_witness(&vlabel, li.min, r)),
                BinOp::Ne if li.max < c => c.checked_sub(1).and_then(|r| Self::farkas_upper_bound_witness(&vlabel, li.max, r)),
                _ => None,
            };
            if let Some(rule) = cand {
                if verify_kernel_rule(&rule, None).is_ok() {
                    return Some(rule);
                }
            }
        }

        // 4. General difference interval (`diff = lhs - rhs`)
        let diff_expr = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Sub,
                left: Box::new(left.clone()),
                right: Box::new(right.clone()),
            },
            span: left.span,
            id: Default::default(),
        };
        let d = env.eval_abs_int(&diff_expr, self_var).interval;
        let cand = match op {
            BinOp::Ge if d.min >= 0 => Self::farkas_lower_bound_witness("diff", d.min, 0),
            BinOp::Gt if d.min >= 1 => Self::farkas_lower_bound_witness("diff", d.min, 1),
            BinOp::Le if d.max <= 0 => Self::farkas_upper_bound_witness("diff", d.max, 0),
            BinOp::Lt if d.max <= -1 => Self::farkas_upper_bound_witness("diff", d.max, -1),
            BinOp::Eq if d.min == 0 && d.max == 0 => Some(KernelRule::IntervalContains {
                lo: 0, hi: 0, req_lo: Some(0), req_hi: Some(0),
            }),
            BinOp::Ne if d.min >= 1 => Self::farkas_lower_bound_witness("diff", d.min, 1),
            BinOp::Ne if d.max <= -1 => Self::farkas_upper_bound_witness("diff", d.max, -1),
            _ => None,
        };
        if let Some(rule) = cand {
            if verify_kernel_rule(&rule, None).is_ok() {
                return Some(rule);
            }
        }

        // 5. Exact interval disjointness (`lhs.max <= rhs.min` etc.) using separate operand bounds
        let li = env.eval_abs_int(left, self_var).interval;
        let ri = env.eval_abs_int(right, self_var).interval;
        let pair_rule = match op {
            BinOp::Le if li.max <= ri.min => {
                if let (Ok(lhi), Some(neg_rlo)) = (i64::try_from(li.max), ri.min.checked_neg().and_then(|v| i64::try_from(v).ok())) {
                    Some(KernelRule::FarkasUnsat {
                        constraints: vec![
                            FarkasLinearLe { terms: vec![("lhs".into(), 1)], rhs: lhi },
                            FarkasLinearLe { terms: vec![("rhs".into(), -1)], rhs: neg_rlo },
                            FarkasLinearLe { terms: vec![("lhs".into(), -1), ("rhs".into(), 1)], rhs: -1 },
                        ],
                        multipliers: vec![1, 1, 1],
                    })
                } else { None }
            }
            BinOp::Lt if li.max < ri.min => {
                if let (Ok(lhi), Some(neg_rlo)) = (i64::try_from(li.max), ri.min.checked_neg().and_then(|v| i64::try_from(v).ok())) {
                    Some(KernelRule::FarkasUnsat {
                        constraints: vec![
                            FarkasLinearLe { terms: vec![("lhs".into(), 1)], rhs: lhi },
                            FarkasLinearLe { terms: vec![("rhs".into(), -1)], rhs: neg_rlo },
                            FarkasLinearLe { terms: vec![("lhs".into(), -1), ("rhs".into(), 1)], rhs: 0 },
                        ],
                        multipliers: vec![1, 1, 1],
                    })
                } else { None }
            }
            BinOp::Ge if li.min >= ri.max => {
                if let (Some(neg_llo), Ok(rhi)) = (li.min.checked_neg().and_then(|v| i64::try_from(v).ok()), i64::try_from(ri.max)) {
                    Some(KernelRule::FarkasUnsat {
                        constraints: vec![
                            FarkasLinearLe { terms: vec![("lhs".into(), -1)], rhs: neg_llo },
                            FarkasLinearLe { terms: vec![("rhs".into(), 1)], rhs: rhi },
                            FarkasLinearLe { terms: vec![("lhs".into(), 1), ("rhs".into(), -1)], rhs: -1 },
                        ],
                        multipliers: vec![1, 1, 1],
                    })
                } else { None }
            }
            BinOp::Gt if li.min > ri.max => {
                if let (Some(neg_llo), Ok(rhi)) = (li.min.checked_neg().and_then(|v| i64::try_from(v).ok()), i64::try_from(ri.max)) {
                    Some(KernelRule::FarkasUnsat {
                        constraints: vec![
                            FarkasLinearLe { terms: vec![("lhs".into(), -1)], rhs: neg_llo },
                            FarkasLinearLe { terms: vec![("rhs".into(), 1)], rhs: rhi },
                            FarkasLinearLe { terms: vec![("lhs".into(), 1), ("rhs".into(), -1)], rhs: 0 },
                        ],
                        multipliers: vec![1, 1, 1],
                    })
                } else { None }
            }
            _ => None,
        };
        if let Some(rule) = pair_rule {
            if verify_kernel_rule(&rule, None).is_ok() {
                return Some(rule);
            }
        }
        // 6. One-sided or bounded float interval bound (`lhs >= c` / `lhs <= c`, e.g. `ensures result >= 0.0`)
        if let (Some((llo, lhi)), Some((rlo, rhi))) = (
            env.eval_abs_float(left, self_var),
            env.eval_abs_float(right, self_var),
        ) {
            let scale = 1000.0;
            let frule = match op {
                BinOp::Ge if llo.is_finite() && rhi.is_finite() && llo >= rhi => {
                    let lo_i = (llo.clamp(-1e12, 1e12) * scale).floor() as i128;
                    let req_i = (rhi.clamp(-1e12, 1e12) * scale).ceil() as i128;
                    Self::farkas_lower_bound_witness("fval", lo_i, req_i)
                }
                BinOp::Le if lhi.is_finite() && rlo.is_finite() && lhi <= rlo => {
                    let hi_i = (lhi.clamp(-1e12, 1e12) * scale).ceil() as i128;
                    let req_i = (rlo.clamp(-1e12, 1e12) * scale).floor() as i128;
                    Self::farkas_upper_bound_witness("fval", hi_i, req_i)
                }
                _ => None,
            };
            if let Some(rule) = frule {
                if verify_kernel_rule(&rule, None).is_ok() {
                    return Some(rule);
                }
            }
        }
        None
    }

    fn try_extract_l0_arith_witness(
        &self,
        pred: &Expr,
        self_var: Option<&str>,
        env: &L0Env,
        depth: usize,
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{KernelRule, verify_kernel_rule};
        if depth > 8 {
            return None;
        }
        match &pred.kind {
            ExprKind::Bool(true) => {
                let rule = KernelRule::ResolutionUnsat {
                    clauses: vec![vec![1], vec![-1]],
                    rup_lemmas: vec![vec![]],
                };
                if verify_kernel_rule(&rule, None).is_ok() { Some(rule) } else { None }
            }
            ExprKind::Binary { op: BinOp::And, left, right } => {
                if let (
                    ExprKind::Binary { op: BinOp::Ge, left: ll, right: lr },
                    ExprKind::Binary { op: BinOp::Le, left: rl, right: rr },
                ) = (&left.kind, &right.kind)
                {
                    if ll == rl {
                        if let (Some(req_lo), Some(req_hi)) = (
                            env.eval_const_int(lr, self_var),
                            env.eval_const_int(rr, self_var),
                        ) {
                            let iv = env.eval_abs_int(ll, self_var).interval;
                            if iv.min >= req_lo && iv.max <= req_hi {
                                if let (Ok(lo), Ok(hi), Ok(rlo), Ok(rhi)) = (
                                    i64::try_from(iv.min),
                                    i64::try_from(iv.max),
                                    i64::try_from(req_lo),
                                    i64::try_from(req_hi),
                                ) {
                                    let rule = KernelRule::IntervalContains {
                                        lo,
                                        hi,
                                        req_lo: Some(rlo),
                                        req_hi: Some(rhi),
                                    };
                                    if verify_kernel_rule(&rule, None).is_ok() {
                                        return Some(rule);
                                    }
                                }
                            }
                        }
                    }
                }
                self.try_extract_l0_arith_witness(left, self_var, env, depth + 1)
                    .or_else(|| self.try_extract_l0_arith_witness(right, self_var, env, depth + 1))
            }
            ExprKind::Binary { op: BinOp::Or, left, right } => {
                if matches!(env.check_predicate(left, self_var), L0Result::Proved) {
                    if let Some(r) = self.try_extract_l0_arith_witness(left, self_var, env, depth + 1) {
                        return Some(r);
                    }
                }
                if matches!(env.check_predicate(right, self_var), L0Result::Proved) {
                    return self.try_extract_l0_arith_witness(right, self_var, env, depth + 1);
                }
                None
            }
            ExprKind::Binary { op: BinOp::Implies, left, right } => {
                let mut sub_env = env.clone();
                sub_env.assume_expr(left, self_var);
                self.try_extract_l0_arith_witness(right, self_var, &sub_env, depth + 1)
            }
            ExprKind::Unary { op: UnOp::Not, expr: inner } => {
                if let ExprKind::Binary { op, left, right } = &inner.kind {
                    let flipped = match op {
                        BinOp::Eq => Some(BinOp::Ne),
                        BinOp::Ne => Some(BinOp::Eq),
                        BinOp::Lt => Some(BinOp::Ge),
                        BinOp::Le => Some(BinOp::Gt),
                        BinOp::Gt => Some(BinOp::Le),
                        BinOp::Ge => Some(BinOp::Lt),
                        _ => None,
                    };
                    if let Some(fop) = flipped {
                        return self.try_extract_l0_cmp_witness(fop, left, right, self_var, env);
                    }
                }
                None
            }
            ExprKind::Binary {
                op: op @ (BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt | BinOp::Eq | BinOp::Ne),
                left,
                right,
            } => self.try_extract_l0_cmp_witness(*op, left, right, self_var, env),
            _ => None,
        }
    }

    /// Audits a fixed-width integer arithmetic or bitwise operation (`Add`/`Sub`/`Mul`/`BitAnd`/`BitOr`/`Shr`)
    /// directly with the minimal-TCB in-process `BvBoundsUnsat` kernel (zero Z3 trust required).
    pub(super) fn try_audit_bv_bounds_kernel(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        sk: Option<ScalarKind>,
        env: &L0Env,
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{KernelBvOp, KernelRule, verify_kernel_rule};

        let bv_op = match op {
            BinOp::Add => KernelBvOp::Add,
            BinOp::Sub => KernelBvOp::Sub,
            BinOp::Mul => KernelBvOp::Mul,
            BinOp::BitAnd => KernelBvOp::BitAnd,
            BinOp::BitOr => KernelBvOp::BitOr,
            BinOp::Shl => KernelBvOp::Shl,
            BinOp::Shr => KernelBvOp::Shr,
            _ => return None,
        };
        let (bits, signed): (u8, bool) = match sk.unwrap_or(ScalarKind::I64) {
            ScalarKind::I8 => (8, true),
            ScalarKind::I16 => (16, true),
            ScalarKind::I32 => (32, true),
            ScalarKind::I64 => (64, true),
            ScalarKind::U8 => (8, false),
            ScalarKind::U16 => (16, false),
            ScalarKind::U32 => (32, false),
            ScalarKind::U64 => (64, false),
            _ => return None,
        };
        // Recognize arithmetic sign-extension `(x << s) >> s` for `1 <= s < bits` -> `KernelBvOp::Sext`!
        if op == BinOp::Shr && signed {
            if let Some(s) = env.eval_const_int(right, None)
                && s >= 1
                && s < i128::from(bits)
                && let ExprKind::Binary {
                    op: BinOp::Shl,
                    left: inner_x,
                    right: shl_amt,
                } = &left.kind
                && env.eval_const_int(shl_amt, None) == Some(s)
            {
                let w = i128::from(bits) - s;
                let (dom_lo, dom_hi) = {
                    let half = 1i128 << (bits - 1);
                    (-half, half - 1)
                };
                let x_iv = env.eval_abs_int(inner_x, None).interval;
                let a_lo = x_iv.min.max(dom_lo);
                let a_hi = x_iv.max.min(dom_hi);
                if a_lo <= a_hi {
                    let half = 1i128 << ((w as u32) - 1);
                    let sext_lo = -half;
                    let sext_hi = half - 1;
                    let (out_lo, out_hi) = if a_lo >= sext_lo && a_hi <= sext_hi {
                        (a_lo, a_hi)
                    } else {
                        (sext_lo, sext_hi)
                    };
                    let rule = KernelRule::BvBoundsUnsat {
                        bits,
                        signed: true,
                        op: KernelBvOp::Sext,
                        a_lo,
                        a_hi,
                        b_lo: w,
                        b_hi: w,
                        out_lo,
                        out_hi,
                        require_no_wrap: true,
                        forbid_lo: None,
                        forbid_hi: None,
                        a_mask: None,
                        b_mask: None,
                    };
                    if verify_kernel_rule(&rule, None).is_ok() {
                        return Some(rule);
                    }
                }
            }
        }
        let (dom_lo, dom_hi): (i128, i128) = if signed {
            let half = 1i128 << (bits - 1);
            (-half, half - 1)
        } else {
            (0, (1i128 << bits) - 1)
        };
        let a_iv = env.eval_abs_int(left, None).interval;
        let b_iv = env.eval_abs_int(right, None).interval;
        if a_iv.min < dom_lo || a_iv.max > dom_hi || b_iv.min < dom_lo || b_iv.max > dom_hi {
            return None;
        }
        let (a_mask, b_mask) = if matches!(bv_op, KernelBvOp::BitAnd | KernelBvOp::BitOr) {
            let ma = env
                .eval_bit_mask(left, None)
                .map(|(_, p)| p)
                .filter(|&m| a_iv.min >= 0 && i128::from(m) <= dom_hi && a_iv.max <= i128::from(m));
            let mb = env
                .eval_bit_mask(right, None)
                .map(|(_, p)| p)
                .filter(|&m| b_iv.min >= 0 && i128::from(m) <= dom_hi && b_iv.max <= i128::from(m));
            (ma, mb)
        } else {
            (None, None)
        };
        let (out_lo, out_hi): (i128, i128) = match bv_op {
            KernelBvOp::Add => (a_iv.min.checked_add(b_iv.min)?, a_iv.max.checked_add(b_iv.max)?),
            KernelBvOp::Sub => (a_iv.min.checked_sub(b_iv.max)?, a_iv.max.checked_sub(b_iv.min)?),
            KernelBvOp::Mul => {
                let cs = [
                    a_iv.min.checked_mul(b_iv.min)?,
                    a_iv.min.checked_mul(b_iv.max)?,
                    a_iv.max.checked_mul(b_iv.min)?,
                    a_iv.max.checked_mul(b_iv.max)?,
                ];
                (*cs.iter().min()?, *cs.iter().max()?)
            }
            KernelBvOp::BitAnd => {
                if a_iv.min < 0 || b_iv.min < 0 {
                    return None;
                }
                if a_iv.min == a_iv.max && b_iv.min == b_iv.max {
                    let v = a_iv.min & b_iv.min;
                    (v, v)
                } else {
                    let mut hi = a_iv.max.min(b_iv.max);
                    if let (Some(ma), Some(mb)) = (a_mask, b_mask) {
                        hi = hi.min(i128::from(ma & mb));
                    }
                    (0, hi)
                }
            }
            KernelBvOp::BitOr => {
                if a_iv.min < 0 || b_iv.min < 0 {
                    return None;
                }
                if a_iv.min == a_iv.max && b_iv.min == b_iv.max {
                    let v = a_iv.min | b_iv.min;
                    (v, v)
                } else {
                    let hi_bits = (a_iv.max as u128) | (b_iv.max as u128);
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
                    (a_iv.min.max(b_iv.min), hi)
                }
            }
            KernelBvOp::Shl => {
                if a_iv.min < 0 || b_iv.min < 0 || b_iv.max >= i128::from(bits) {
                    return None;
                }
                (
                    a_iv.min.checked_shl(b_iv.min as u32)?,
                    a_iv.max.checked_shl(b_iv.max as u32)?,
                )
            }
            KernelBvOp::Shr => {
                if a_iv.min < 0 || b_iv.min < 0 || b_iv.max >= i128::from(bits) {
                    return None;
                }
                (a_iv.min >> (b_iv.max as u32), a_iv.max >> (b_iv.min as u32))
            }
            KernelBvOp::Sext => return None,
        };
        if out_lo < dom_lo || out_hi > dom_hi {
            return None;
        }
        let rule = KernelRule::BvBoundsUnsat {
            bits,
            signed,
            op: bv_op,
            a_lo: a_iv.min,
            a_hi: a_iv.max,
            b_lo: b_iv.min,
            b_hi: b_iv.max,
            out_lo,
            out_hi,
            require_no_wrap: true,
            forbid_lo: None,
            forbid_hi: None,
            a_mask,
            b_mask,
        };
        if verify_kernel_rule(&rule, None).is_ok() {
            Some(rule)
        } else {
            None
        }
    }

    /// Formats an AST expression into ground first-order EUF term syntax accepted by
    /// `KernelRule::EufUnsat` (`a`, `r.f`, `f(x, y)`, `42`, `-7`).
    fn expr_to_euf_term(expr: &Expr, self_var: Option<&str>, depth: usize) -> Option<String> {
        if depth > 12 {
            return None;
        }
        match &expr.kind {
            ExprKind::Ident(n) => {
                let s = if n == "self" {
                    self_var.unwrap_or("self")
                } else {
                    n.as_str()
                };
                if !s.is_empty()
                    && s.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
                {
                    Some(s.to_string())
                } else {
                    None
                }
            }
            ExprKind::Int(n) => Some(n.to_string()),
            ExprKind::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                if let ExprKind::Int(n) = inner.kind {
                    n.checked_neg().map(|v| v.to_string())
                } else {
                    let arg = Self::expr_to_euf_term(inner, self_var, depth + 1)?;
                    Some(format!("neg({})", arg))
                }
            }
            ExprKind::Field { target, field } => {
                let base = Self::expr_to_euf_term(target, self_var, depth + 1)?;
                if !base.contains('(')
                    && field
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    Some(format!("{}.{}", base, field))
                } else {
                    Some(format!("field_{}({})", field, base))
                }
            }
            ExprKind::Call { callee, args } => {
                let fname = match &callee.kind {
                    ExprKind::Ident(n) => n.clone(),
                    ExprKind::Field { target, field } => {
                        if let ExprKind::Ident(t) = &target.kind {
                            format!("{}.{}", t, field)
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                };
                if !fname
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
                {
                    return None;
                }
                let mut fargs = Vec::with_capacity(args.len());
                for a in args {
                    fargs.push(Self::expr_to_euf_term(&a.value, self_var, depth + 1)?);
                }
                if fargs.is_empty() {
                    Some(format!("{}()", fname))
                } else {
                    Some(format!("{}({})", fname, fargs.join(",")))
                }
            }
            ExprKind::Binary { op, left, right } => {
                let sym = match op {
                    BinOp::Add => "add",
                    BinOp::Sub => "sub",
                    BinOp::Mul => "mul",
                    BinOp::Div => "div",
                    BinOp::Mod => "mod",
                    _ => return None,
                };
                let l = Self::expr_to_euf_term(left, self_var, depth + 1)?;
                let r = Self::expr_to_euf_term(right, self_var, depth + 1)?;
                Some(format!("{}({},{})", sym, l, r))
            }
            ExprKind::Index { target, index } => {
                let t = Self::expr_to_euf_term(target, self_var, depth + 1)?;
                let i = Self::expr_to_euf_term(index, self_var, depth + 1)?;
                Some(format!("idx({},{})", t, i))
            }
            _ => None,
        }
    }

    fn collect_euf_equalities_from_expr(
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        out: &mut Vec<(String, String)>,
    ) {
        if out.len() >= 48 {
            return;
        }
        match &expr.kind {
            ExprKind::Binary { op: BinOp::And, left, right } => {
                Self::collect_euf_equalities_from_expr(left, subst, out);
                Self::collect_euf_equalities_from_expr(right, subst, out);
            }
            ExprKind::Binary { op: BinOp::Eq, left, right } => {
                let sv = subst.get("self").map(|s| s.as_str());
                if let (Some(l), Some(r)) = (
                    Self::expr_to_euf_term(left, sv, 0),
                    Self::expr_to_euf_term(right, sv, 0),
                ) {
                    if l != r {
                        out.push((l, r));
                    }
                }
            }
            _ => {}
        }
    }

    /// Audits an equality obligation (`lhs == rhs`) directly with the zero-Z3 `EufUnsat`
    /// Congruence Closure kernel whenever ground equality premises entail `lhs == rhs`.
    pub(super) fn try_audit_euf_congruence_kernel(
        &self,
        pred: &Expr,
        self_var: Option<&str>,
        env: &L0Env,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{KernelRule, verify_kernel_rule};

        let ExprKind::Binary { op: BinOp::Eq, left, right } = &pred.kind else {
            return None;
        };
        let d_lhs = Self::expr_to_euf_term(left, self_var, 0)?;
        let d_rhs = Self::expr_to_euf_term(right, self_var, 0)?;
        let mut equalities: Vec<(String, String)> = Vec::new();
        for (p, s) in smt_premises {
            Self::collect_euf_equalities_from_expr(p, s, &mut equalities);
            if equalities.len() >= 48 {
                break;
            }
        }
        // Symmetric 0-difference bounds (`a - b <= 0 && b - a <= 0` => `a == b`)
        for ((a, b), &w) in &env.diffs {
            if w == 0 && env.diffs.get(&(b.clone(), a.clone())) == Some(&0) && a < b {
                if equalities.len() >= 64 {
                    break;
                }
                if a.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.'))
                    && b.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.'))
                {
                    equalities.push((a.clone(), b.clone()));
                }
            }
        }
        // Exact constant bindings from L0 intervals (`x == c`)
        for (v, abs) in &env.ints {
            if equalities.len() >= 80 {
                break;
            }
            if abs.interval.min == abs.interval.max
                && v.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.'))
            {
                equalities.push((v.clone(), abs.interval.min.to_string()));
            }
        }
        if equalities.is_empty() {
            return None;
        }
        let rule = KernelRule::EufUnsat {
            equalities,
            diseq: (d_lhs, d_rhs),
        };
        if verify_kernel_rule(&rule, None).is_ok() {
            Some(rule)
        } else {
            None
        }
    }

    /// Checks whether a predicate contains propositional structure (`!`, `&&`, `||`, `=>`, `Bool` var/lit)
    /// making it a candidate for solver-free `ResolutionUnsat` (SAT/RUP) auditing.
    fn expr_is_propositional_candidate(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Bool(_) => true,
            ExprKind::Ident(n) => self.cur_bool_vars.contains(n),
            ExprKind::Unary { op: UnOp::Not, .. } => true,
            ExprKind::Binary {
                op: BinOp::And | BinOp::Or | BinOp::Implies,
                ..
            } => true,
            _ => false,
        }
    }

    fn prop_atom_key(expr: &Expr, self_var: Option<&str>) -> Option<String> {
        match &expr.kind {
            ExprKind::Ident(n) => Some(if n == "self" {
                self_var.unwrap_or("self").to_string()
            } else {
                n.clone()
            }),
            ExprKind::Int(n) => Some(n.to_string()),
            ExprKind::Field { target, field } => {
                Some(format!("{}.{}", Self::prop_atom_key(target, self_var)?, field))
            }
            ExprKind::Binary { op, left, right }
                if !matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) =>
            {
                let l = Self::prop_atom_key(left, self_var)?;
                let r = Self::prop_atom_key(right, self_var)?;
                Some(format!("({:?} {} {})", op, l, r))
            }
            ExprKind::Call { callee, args } => {
                let c = Self::prop_atom_key(callee, self_var)?;
                let mut a_keys = Vec::with_capacity(args.len());
                for a in args {
                    a_keys.push(Self::prop_atom_key(&a.value, self_var)?);
                }
                Some(format!("{}({})", c, a_keys.join(",")))
            }
            _ => None,
        }
    }

    /// Converts a propositional formula (optionally negated) into CNF clauses over `atom_map`,
    /// bounded to 32 clauses to stay strictly O(1) fast.
    fn expr_to_cnf_clauses(
        expr: &Expr,
        negate: bool,
        self_var: Option<&str>,
        atom_map: &mut BTreeMap<String, i32>,
        depth: usize,
    ) -> Option<Vec<Vec<i32>>> {
        if depth > 12 {
            return None;
        }
        match &expr.kind {
            ExprKind::Bool(b) => {
                let eff = if negate { !*b } else { *b };
                if eff {
                    Some(Vec::new()) // tautology -> 0 clauses
                } else {
                    Some(vec![Vec::new()]) // contradiction -> empty clause
                }
            }
            ExprKind::Unary { op: UnOp::Not, expr: inner } => {
                Self::expr_to_cnf_clauses(inner, !negate, self_var, atom_map, depth + 1)
            }
            ExprKind::Binary { op: BinOp::And, left, right } => {
                if !negate {
                    let mut c1 = Self::expr_to_cnf_clauses(left, false, self_var, atom_map, depth + 1)?;
                    let c2 = Self::expr_to_cnf_clauses(right, false, self_var, atom_map, depth + 1)?;
                    if c1.len() + c2.len() > 32 {
                        return None;
                    }
                    c1.extend(c2);
                    Some(c1)
                } else {
                    // !(A && B) == (!A || !B)
                    let c1 = Self::expr_to_cnf_clauses(left, true, self_var, atom_map, depth + 1)?;
                    let c2 = Self::expr_to_cnf_clauses(right, true, self_var, atom_map, depth + 1)?;
                    Self::cnf_disjoin(c1, c2)
                }
            }
            ExprKind::Binary { op: BinOp::Or, left, right } => {
                if !negate {
                    let c1 = Self::expr_to_cnf_clauses(left, false, self_var, atom_map, depth + 1)?;
                    let c2 = Self::expr_to_cnf_clauses(right, false, self_var, atom_map, depth + 1)?;
                    Self::cnf_disjoin(c1, c2)
                } else {
                    // !(A || B) == (!A && !B)
                    let mut c1 = Self::expr_to_cnf_clauses(left, true, self_var, atom_map, depth + 1)?;
                    let c2 = Self::expr_to_cnf_clauses(right, true, self_var, atom_map, depth + 1)?;
                    if c1.len() + c2.len() > 32 {
                        return None;
                    }
                    c1.extend(c2);
                    Some(c1)
                }
            }
            ExprKind::Binary { op: BinOp::Implies, left, right } => {
                if !negate {
                    // A => B == (!A || B)
                    let c1 = Self::expr_to_cnf_clauses(left, true, self_var, atom_map, depth + 1)?;
                    let c2 = Self::expr_to_cnf_clauses(right, false, self_var, atom_map, depth + 1)?;
                    Self::cnf_disjoin(c1, c2)
                } else {
                    // !(A => B) == (A && !B)
                    let mut c1 = Self::expr_to_cnf_clauses(left, false, self_var, atom_map, depth + 1)?;
                    let c2 = Self::expr_to_cnf_clauses(right, true, self_var, atom_map, depth + 1)?;
                    if c1.len() + c2.len() > 32 {
                        return None;
                    }
                    c1.extend(c2);
                    Some(c1)
                }
            }
            _ => {
                let key = Self::prop_atom_key(expr, self_var)?;
                let next_id = (atom_map.len() + 1) as i32;
                let vid = *atom_map.entry(key).or_insert(next_id);
                let lit = if negate { -vid } else { vid };
                Some(vec![vec![lit]])
            }
        }
    }

    fn cnf_disjoin(c1: Vec<Vec<i32>>, c2: Vec<Vec<i32>>) -> Option<Vec<Vec<i32>>> {
        if c1.is_empty() || c2.is_empty() {
            return Some(Vec::new()); // true || X == true
        }
        if c1.len().saturating_mul(c2.len()) > 32 {
            return None;
        }
        let mut out = Vec::new();
        for a in &c1 {
            for b in &c2 {
                let mut merged = a.clone();
                let mut taut = false;
                for &lit in b {
                    if merged.contains(&-lit) {
                        taut = true;
                        break;
                    }
                    if !merged.contains(&lit) {
                        merged.push(lit);
                    }
                }
                if !taut {
                    out.push(merged);
                }
            }
        }
        Some(out)
    }

    /// Audits a propositional/boolean obligation directly with the solver-free
    /// `ResolutionUnsat` (DRAT/LRAT-style RUP) kernel.
    pub(super) fn try_audit_resolution_rup_kernel(
        &self,
        pred: &Expr,
        self_var: Option<&str>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) -> Option<taut_prove::proof_kernel::KernelRule> {
        use taut_prove::proof_kernel::{KernelRule, verify_kernel_rule};

        if !self.expr_is_propositional_candidate(pred) {
            return None;
        }
        let mut atom_map: BTreeMap<String, i32> = BTreeMap::new();
        let mut clauses: Vec<Vec<i32>> = Vec::new();
        // Negated goal `!pred`
        let neg_goal = Self::expr_to_cnf_clauses(pred, true, self_var, &mut atom_map, 0)?;
        clauses.extend(neg_goal);
        // Propositional premises
        for (p, s) in smt_premises {
            if clauses.len() >= 48 {
                break;
            }
            let sv = s.get("self").map(|x| x.as_str());
            if let Some(pc) = Self::expr_to_cnf_clauses(p, false, sv, &mut atom_map, 0) {
                if clauses.len() + pc.len() <= 64 {
                    clauses.extend(pc);
                }
            }
        }
        if clauses.is_empty() {
            return None;
        }
        // 1. Direct unit-propagation RUP refutation (`rup_lemmas = [[]]`)
        let direct = KernelRule::ResolutionUnsat {
            clauses: clauses.clone(),
            rup_lemmas: vec![Vec::new()],
        };
        if verify_kernel_rule(&direct, None).is_ok() {
            return Some(direct);
        }
        // 2. Single-literal RUP lemma discovery (`[[v], []]` or `[[-v], []]`) for small case splits
        let max_var = (atom_map.len() as i32).min(12);
        for v in 1..=max_var {
            for lit in [v, -v] {
                let candidate = KernelRule::ResolutionUnsat {
                    clauses: clauses.clone(),
                    rup_lemmas: vec![vec![lit], Vec::new()],
                };
                if verify_kernel_rule(&candidate, None).is_ok() {
                    return Some(candidate);
                }
            }
        }
        None
    }

    /// Normalizes Layer-3 Peano syntax (`succ(e)` / `Nat.succ(e)` -> `e + 1`, `Nat.zero` -> `0`)
    /// so Layer-3 `proof fn` theorems bridge seamlessly into Layer-0/1 integer arithmetic.
    pub(super) fn normalize_peano_expr_for_l1(expr: &Expr) -> Expr {
        let sp = expr.span;
        match &expr.kind {
            ExprKind::Field { target, field }
                if field == "zero" && matches!(&target.kind, ExprKind::Ident(t) if t == "Nat") =>
            {
                Expr {
                    kind: ExprKind::Int(0),
                    span: sp,
                    id: Default::default(),
                }
            }
            ExprKind::Call { callee, args } if args.len() == 1 => {
                let is_succ = match &callee.kind {
                    ExprKind::Ident(n) => n == "succ",
                    ExprKind::Field { target, field } => {
                        field == "succ" && matches!(&target.kind, ExprKind::Ident(t) if t == "Nat")
                    }
                    _ => false,
                };
                if is_succ {
                    let inner = Self::normalize_peano_expr_for_l1(&args[0].value);
                    return Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Add,
                            left: Box::new(inner),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(1),
                                span: sp,
                                id: Default::default(),
                            }),
                        },
                        span: sp,
                        id: Default::default(),
                    };
                }
                Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Self::normalize_peano_expr_for_l1(callee)),
                        args: args
                            .iter()
                            .map(|a| CallArg {
                                name: a.name.clone(),
                                value: Self::normalize_peano_expr_for_l1(&a.value),
                            })
                            .collect(),
                    },
                    span: sp,
                    id: expr.id,
                }
            }
            ExprKind::Call { callee, args } => Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Self::normalize_peano_expr_for_l1(callee)),
                    args: args
                        .iter()
                        .map(|a| CallArg {
                            name: a.name.clone(),
                            value: Self::normalize_peano_expr_for_l1(&a.value),
                        })
                        .collect(),
                },
                span: sp,
                id: expr.id,
            },
            ExprKind::Binary { op, left, right } => Expr {
                kind: ExprKind::Binary {
                    op: *op,
                    left: Box::new(Self::normalize_peano_expr_for_l1(left)),
                    right: Box::new(Self::normalize_peano_expr_for_l1(right)),
                },
                span: sp,
                id: expr.id,
            },
            ExprKind::Unary { op, expr: inner } => Expr {
                kind: ExprKind::Unary {
                    op: *op,
                    expr: Box::new(Self::normalize_peano_expr_for_l1(inner)),
                },
                span: sp,
                id: expr.id,
            },
            _ => expr.clone(),
        }
    }

    pub(super) fn try_prove_list_index_in_bounds(
        &self,
        list_expr: &Expr,
        index: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) -> Option<ProofTier> {
        let len_expr = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("len".into()),
                    span: index.span,
                 id: Default::default() }),
                args: vec![CallArg {
                    name: None,
                    value: list_expr.clone(),
                }],
            },
            span: index.span,
         id: Default::default() };
        let goal = Expr {
            kind: ExprKind::Binary {
                op: BinOp::And,
                left: Box::new(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Ge,
                        left: Box::new(index.clone()),
                        right: Box::new(Expr {
                            kind: ExprKind::Int(0),
                            span: index.span,
                         id: Default::default() }),
                    },
                    span: index.span,
                 id: Default::default() }),
                right: Box::new(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Lt,
                        left: Box::new(index.clone()),
                        right: Box::new(len_expr),
                    },
                    span: index.span,
                 id: Default::default() }),
            },
            span: index.span,
         id: Default::default() };
        if env.check_predicate(&goal, None) == L0Result::Proved {
            return Some(ProofTier::L0Fast);
        }
        // Sound BitAnd mask reduction: for any 64-bit integer `x` and non-negative mask `m`,
        // `0 <= (x & m) <= m`. Proving `0 <= m < len(list)` proves `0 <= (x & m) < len(list)`
        // algebraically without Z3's nonlinear `int2bv`/`bv2nat` bridge!
        if let ExprKind::Binary {
            op: BinOp::BitAnd,
            left,
            right,
        } = &index.kind
        {
            if let Some(t) = self.try_prove_list_index_in_bounds(
                list_expr,
                right,
                env,
                smt_int_vars,
                smt_premises,
            ) {
                return Some(t);
            }
            if let Some(t) = self.try_prove_list_index_in_bounds(
                list_expr,
                left,
                env,
                smt_int_vars,
                smt_premises,
            ) {
                return Some(t);
            }
        }
        if !self.expr_smt_encodable(index) {
            return None;
        }
        let mut q = self.new_smt_query();
        q.speculative = true;
        q.rlimit = 60_000;
        for v in smt_int_vars {
            if v != "_"
                && !self.cur_float_sorts.contains_key(v)
                && !self.cur_bool_vars.contains(v)
            {
                q.declare_int(v.clone());
            }
        }
        for bv in &self.cur_bool_vars {
            if bv != "_" {
                q.declare_bool(bv.clone());
            }
        }
        let len_sym = expr_simple_path(list_expr)
            .map(|lpath| crate::smt::smt_ident(&format!("__len__{}", lpath.replace('.', "__"))));
        if let Some(ls) = &len_sym {
            q.declare_int(ls.clone());
        }
        // Stage 1: prove index bounds using quantifier-free length/coordinate/loop premises first.
        // Adding unrelated `forall` array-element value constraints (e.g. `List[PosInt]`) forces
        // Z3 4.13.3 out of QF_NIA into the quantified array engine, returning `unknown` on 2D
        // nonlinear indices like `grid[y * w + x]`. Dropping premises is strictly sound.
        let mut quantified_premises: Vec<&(Expr, BTreeMap<String, String>)> = Vec::new();
        for pair in smt_premises {
            if expr_contains_quantifier(&pair.0) {
                quantified_premises.push(pair);
            } else {
                let _ = q.add_premise_expr(&pair.0, &pair.1);
            }
        }
        // Sound fast-reject: if the list's length symbol `__len__<list>` does not appear in any
        // quantifier-free premise, no upper bound on the list length is known (so `idx < len(list)`
        // cannot be proved from length facts). Skip invoking Z3 on speculative bounds-elision.
        if let Some(ls) = &len_sym {
            let has_len_fact = q.premises.iter().any(|p| p.contains(ls.as_str()));
            if !has_len_fact {
                return None;
            }
        }
        if q.set_goal_expr(&goal, &BTreeMap::new()).is_err() {
            return None;
        }
        if q.solve() == SmtOutcome::Proved {
            return Some(ProofTier::L1Smt);
        }
        // Stage 2: fallback with quantified element premises ONLY when the query actually
        // reads an array element (`__arr__`), since otherwise element-value `forall` axioms
        // cannot constrain any symbol in the bounds obligation.
        let query_reads_arr = q.goal.contains("__arr__")
            || q.premises.iter().any(|p| p.contains("__arr__"));
        if query_reads_arr && !quantified_premises.is_empty() {
            for (p, s) in quantified_premises {
                let _ = q.add_premise_expr(p, s);
            }
            if q.solve() == SmtOutcome::Proved {
                return Some(ProofTier::L1Smt);
            }
        }
        None
    }

}
