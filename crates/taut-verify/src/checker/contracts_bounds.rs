use super::*;

impl CheckerCtx {
    /// Checks whether a predicate contains propositional structure (`!`, `&&`, `||`, `=>`, `Bool` var/lit)
    /// making it a candidate for solver-free `ResolutionUnsat` (SAT/RUP) auditing.
    fn expr_is_propositional_candidate(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Bool(_) => true,
            ExprKind::Ident(n) => self.fn_state.cur_bool_vars.contains(n),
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
            ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                lo,
                hi,
                triggers,
                body,
            } => {
                // Preserve Peano `Nat` (`>= 0`) domain when bridging a quantified Layer-3
                // theorem into L1 SMT (whose `Int` sort includes negative numbers!):
                // `forall v : Nat { P }` -> `forall v : Int { (v >= 0) => P }`
                // `exists v : Nat { P }` -> `exists v : Int { (v >= 0) && P }`
                let norm_body = Self::normalize_peano_expr_for_l1(body);
                let is_peano_nat = matches!(
                    var_ty.as_deref(),
                    Some(TypeExpr::Named { name, args, .. })
                        if args.is_empty() && matches!(name.as_str(), "Nat" | "UInt64")
                );
                let guarded_body = if is_peano_nat {
                    let ge0 = Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(Expr {
                                kind: ExprKind::Ident(var.clone()),
                                span: sp,
                                id: Default::default(),
                            }),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(0),
                                span: sp,
                                id: Default::default(),
                            }),
                        },
                        span: sp,
                        id: Default::default(),
                    };
                    Expr {
                        kind: ExprKind::Binary {
                            op: if *is_forall { BinOp::Implies } else { BinOp::And },
                            left: Box::new(ge0),
                            right: Box::new(norm_body),
                        },
                        span: sp,
                        id: Default::default(),
                    }
                } else {
                    norm_body
                };
                let norm_ty = match var_ty.as_deref() {
                    Some(TypeExpr::Named {
                        name,
                        args,
                        version,
                        span: tsp,
                    }) if args.is_empty() && matches!(name.as_str(), "Nat" | "UInt64") => {
                        Some(Box::new(TypeExpr::Named {
                            name: "Int".into(),
                            args: vec![],
                            version: version.clone(),
                            span: *tsp,
                        }))
                    }
                    other => other.cloned().map(Box::new),
                };
                Expr {
                    kind: ExprKind::Quantifier {
                        is_forall: *is_forall,
                        var: var.clone(),
                        var_ty: norm_ty,
                        lo: Box::new(Self::normalize_peano_expr_for_l1(lo)),
                        hi: Box::new(Self::normalize_peano_expr_for_l1(hi)),
                        triggers: triggers
                            .iter()
                            .map(Self::normalize_peano_expr_for_l1)
                            .collect(),
                        body: Box::new(guarded_body),
                    },
                    span: sp,
                    id: expr.id,
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => Expr {
                kind: ExprKind::If {
                    cond: Box::new(Self::normalize_peano_expr_for_l1(cond)),
                    then_block: Block {
                        stmts: then_block.stmts.clone(),
                        tail: then_block
                            .tail
                            .as_deref()
                            .map(|t| Box::new(Self::normalize_peano_expr_for_l1(t))),
                        span: then_block.span,
                    },
                    else_branch: else_branch
                        .as_deref()
                        .map(|e| Box::new(Self::normalize_peano_expr_for_l1(e))),
                },
                span: sp,
                id: expr.id,
            },
            ExprKind::Block(b) => Expr {
                kind: ExprKind::Block(Block {
                    stmts: b.stmts.clone(),
                    tail: b
                        .tail
                        .as_deref()
                        .map(|t| Box::new(Self::normalize_peano_expr_for_l1(t))),
                    span: b.span,
                }),
                span: sp,
                id: expr.id,
            },
            _ => expr.clone(),
        }
    }

    /// Returns `true` if `expr` contains any bounded `lo..hi` or signed-integer quantifier whose
    /// Peano `Nat` domain in Layer-3 does not match unrestricted L1 `Int`.
    pub(super) fn has_unsafe_peano_quantifier(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Quantifier { var_ty, body, .. } => {
                let bad = match var_ty.as_deref() {
                    None => true,
                    Some(TypeExpr::Named { name, args, .. })
                        if args.is_empty()
                            && matches!(
                                name.as_str(),
                                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                            ) =>
                    {
                        true
                    }
                    _ => false,
                };
                bad || Self::has_unsafe_peano_quantifier(body)
            }
            ExprKind::Binary { left, right, .. } => {
                Self::has_unsafe_peano_quantifier(left) || Self::has_unsafe_peano_quantifier(right)
            }
            ExprKind::Unary { expr, .. }
            | ExprKind::Old(expr)
            | ExprKind::Cast { expr, .. } => Self::has_unsafe_peano_quantifier(expr),
            ExprKind::Call { callee, args } => {
                Self::has_unsafe_peano_quantifier(callee)
                    || args
                        .iter()
                        .any(|a| Self::has_unsafe_peano_quantifier(&a.value))
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                Self::has_unsafe_peano_quantifier(cond)
                    || then_block
                        .tail
                        .as_deref()
                        .is_some_and(Self::has_unsafe_peano_quantifier)
                    || else_branch
                        .as_deref()
                        .is_some_and(Self::has_unsafe_peano_quantifier)
            }
            ExprKind::Block(b) => b
                .tail
                .as_deref()
                .is_some_and(Self::has_unsafe_peano_quantifier),
            _ => false,
        }
    }

    pub(super) fn try_prove_list_index_l0_or_build_l1(
        &self,
        list_expr: &Expr,
        index: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        opt_only_prescreen: bool,
    ) -> Result<Option<ProofTier>, (SmtQuery, String, Vec<(Expr, BTreeMap<String, String>)>)> {
        let len_expr = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("len".into()),
                    span: index.span,
                    id: Default::default(),
                }),
                args: vec![CallArg {
                    name: None,
                    value: list_expr.clone(),
                }],
            },
            span: index.span,
            id: Default::default(),
        };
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
                            id: Default::default(),
                        }),
                    },
                    span: index.span,
                    id: Default::default(),
                }),
                right: Box::new(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Lt,
                        left: Box::new(index.clone()),
                        right: Box::new(len_expr),
                    },
                    span: index.span,
                    id: Default::default(),
                }),
            },
            span: index.span,
            id: Default::default(),
        };
        if env.check_predicate(&goal, None) == L0Result::Proved {
            return Ok(Some(ProofTier::L0Fast));
        }
        // Sound BitAnd mask reduction: handle eagerly so `x & m` tries `right`, `left`, and `index`.
        if matches!(index.kind, ExprKind::Binary { op: BinOp::BitAnd, .. }) {
            return Ok(self.try_prove_list_index_in_bounds(
                list_expr,
                index,
                env,
                smt_int_vars,
                smt_premises,
                opt_only_prescreen,
            ));
        }
        if !self.expr_smt_encodable(index) {
            return Ok(None);
        }
        let mut q = self.new_smt_query();
        q.speculative = true;
        q.opt_only_prescreen = opt_only_prescreen;
        q.need_model = false;
        q.rlimit = 60_000;
        for v in smt_int_vars {
            if v != "_"
                && !self.fn_state.cur_float_sorts.contains_key(v)
                && !self.fn_state.cur_bool_vars.contains(v)
            {
                q.declare_int(v.clone());
            }
        }
        for bv in &self.fn_state.cur_bool_vars {
            if bv != "_" {
                q.declare_bool(bv.clone());
            }
        }
        let len_sym = expr_simple_path(list_expr)
            .map(|lpath| crate::smt::smt_ident(&format!("__len__{}", lpath.replace('.', "__"))));
        if let Some(ls) = &len_sym {
            q.declare_int(ls.clone());
        }
        let mut quantified_premises: Vec<(Expr, BTreeMap<String, String>)> = Vec::new();
        for pair in smt_premises {
            if expr_contains_quantifier(&pair.0) {
                quantified_premises.push(pair.clone());
            } else {
                let _ = q.add_premise_expr(&pair.0, &pair.1);
            }
        }
        if let Some(ls) = &len_sym {
            let has_len_fact = q.premises.iter().any(|p| p.contains(ls.as_str()));
            if !has_len_fact {
                return Ok(None);
            }
        }
        if q.set_goal_expr(&goal, &BTreeMap::new()).is_err() {
            return Ok(None);
        }
        let goal_smt = q.goal.clone();
        q.clear_raw_goal();
        Err((q, goal_smt, quantified_premises))
    }

    pub(super) fn try_prove_list_index_in_bounds(
        &self,
        list_expr: &Expr,
        index: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        opt_only_prescreen: bool,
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
                opt_only_prescreen,
            ) {
                return Some(t);
            }
            if let Some(t) = self.try_prove_list_index_in_bounds(
                list_expr,
                left,
                env,
                smt_int_vars,
                smt_premises,
                opt_only_prescreen,
            ) {
                return Some(t);
            }
        }
        if !self.expr_smt_encodable(index) {
            return None;
        }
        let mut q = self.new_smt_query();
        q.speculative = true;
        q.opt_only_prescreen = opt_only_prescreen;
        q.need_model = false;
        q.rlimit = 60_000;
        for v in smt_int_vars {
            if v != "_"
                && !self.fn_state.cur_float_sorts.contains_key(v)
                && !self.fn_state.cur_bool_vars.contains(v)
            {
                q.declare_int(v.clone());
            }
        }
        for bv in &self.fn_state.cur_bool_vars {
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

    /// Detects statically guaranteed out-of-bounds `List`/`Bytes` indexing (`idx < 0` or
    /// `idx >= len(xs)`) in L0 (e.g. `xs[-1]`, `xs[len(xs)]`), skipping dead/contradictory
    /// branches and keeping unknown dynamic indices runtime-checked unless `@verify.checkfree` is active.
    pub(super) fn check_list_index_oob_diag(
        &self,
        list_expr: &Expr,
        lpath: &str,
        index: &Expr,
        cur_fn: &FnDecl,
        env: &L0Env,
    ) -> Option<Diagnostic> {
        if cur_fn.is_ghost || self.fn_state.in_ghost {
            return None;
        }
        let lk = format!("__len__{}", lpath.replace('.', "__"));
        let len_iv = env.get_int(&lk).interval;
        let idx_iv = self.eval_checked_expr_abs_int(index, env).interval;
        if len_iv.min > len_iv.max
            || idx_iv.min > idx_iv.max
            || env.ints.values().any(|a| a.interval.min > a.interval.max)
        {
            return None;
        }
        let len_expr = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("len".into()),
                    span: index.span,
                    id: Default::default(),
                }),
                args: vec![CallArg {
                    name: None,
                    value: list_expr.clone(),
                }],
            },
            span: index.span,
            id: Default::default(),
        };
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
                            id: Default::default(),
                        }),
                    },
                    span: index.span,
                    id: Default::default(),
                }),
                right: Box::new(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Lt,
                        left: Box::new(index.clone()),
                        right: Box::new(len_expr),
                    },
                    span: index.span,
                    id: Default::default(),
                }),
            },
            span: index.span,
            id: Default::default(),
        };
        if let L0Result::Disproved(reason) = env.check_predicate(&goal, None) {
            return Some(Diagnostic {
                code: "E0410".into(),
                message: format!(
                    "list/bytes index out of bounds on `{}` (provably violates `0 <= idx < len({})`)",
                    lpath, lpath
                ),
                span: index.span,
                notes: vec![reason],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        None
    }

    pub(super) fn check_list_index_guaranteed_oob(
        &mut self,
        list_expr: &Expr,
        lpath: &str,
        index: &Expr,
        cur_fn: &FnDecl,
        env: &L0Env,
    ) {
        if let Some(diag) = self.check_list_index_oob_diag(list_expr, lpath, index, cur_fn, env) {
            self.acc.diagnostics.push(diag);
        }
    }

}
