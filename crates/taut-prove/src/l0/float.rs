use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum FloatPrec {
    Literal,
    F64,
    F32,
    SubF32,
}

fn f32_next_up(x: f32) -> f32 {
    if x.is_nan() || x == f32::INFINITY {
        return x;
    }
    if x == 0.0 {
        return f32::from_bits(1);
    }
    let bits = x.to_bits();
    if x > 0.0 {
        f32::from_bits(bits + 1)
    } else {
        f32::from_bits(bits - 1)
    }
}

fn f32_next_down(x: f32) -> f32 {
    -f32_next_up(-x)
}

fn f64_to_f32_down(x: f64) -> f32 {
    let r = x as f32;
    if r.is_nan() || r == f32::NEG_INFINITY {
        return r;
    }
    if (r as f64) > x {
        f32_next_down(r)
    } else {
        r
    }
}

fn f64_to_f32_up(x: f64) -> f32 {
    let r = x as f32;
    if r.is_nan() || r == f32::INFINITY {
        return r;
    }
    if (r as f64) < x {
        f32_next_up(r)
    } else {
        r
    }
}

struct SideEffectFreeCheck<'a> {
    env: &'a L0Env,
    ok: bool,
}

impl<'ast> AstVisitor<'ast> for SideEffectFreeCheck<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if !self.ok {
            return;
        }
        match stmt {
            Stmt::Let { value, .. } => self.visit_expr(value),
            _ => self.ok = false,
        }
    }
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if !self.ok {
            return;
        }
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                let callee_pure = match &callee.kind {
                    ExprKind::Ident(fname) => {
                        self.env.pure_fns.contains_key(fname)
                            || self.env.pure_fn_overloads.contains_key(fname)
                            || matches!(fname.as_str(), "len" | "is_finite" | "int_to_float" | "byte_at")
                    }
                    ExprKind::Field { target, field }
                        if (matches!(field.as_str(), "len" | "byte_len" | "size" | "raw") && args.is_empty())
                            || (field == "byte_at" && args.len() == 1) =>
                    {
                        self.visit_expr(target);
                        self.ok
                    }
                    ExprKind::Field { target, field }
                        if self.env.distinct_ctor_arg(expr).is_some()
                            || self.env.resolve_assoc_pure_fn(target, field).is_some() =>
                    {
                        true
                    }
                    ExprKind::GenericInst { expr: inner, .. } => {
                        matches!(&inner.kind, ExprKind::Ident(n) if n == "refine_cast")
                    }
                    _ => false,
                };
                if !callee_pure {
                    self.ok = false;
                    return;
                }
                for a in args {
                    self.visit_expr(&a.value);
                }
            }
            ExprKind::CStr(_)
            | ExprKind::Try(_)
            | ExprKind::Await(_)
            | ExprKind::GenericInst { .. }
            | ExprKind::Lambda { .. }
            | ExprKind::RecordUpdate { .. }
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_)
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::Match { .. }
            | ExprKind::MatchPred { .. }
            | ExprKind::Quantifier { .. } => self.ok = false,
            _ => walk_expr(self, expr),
        }
    }
}

impl L0Env {
    /// Resolves a `TypeExpr` through `self.type_aliases` chains to its underlying `ScalarKind`.
    pub fn resolve_base_scalar(&self, ty: &TypeExpr) -> Option<ScalarKind> {
        let mut cur = ty.clone();
        for _ in 0..16 {
            match cur {
                TypeExpr::Named { ref name, ref args, .. } => {
                    if let Some(alias) = self.type_aliases.get(name) {
                        cur = taut_syntax::instantiate_alias_base(alias, args);
                        continue;
                    }
                    if let Some(sk) = ScalarKind::from_name(name) {
                        return Some(sk);
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    pub(super) fn scalar_to_float_prec(sk: ScalarKind) -> Option<FloatPrec> {
        match sk {
            ScalarKind::F64 => Some(FloatPrec::F64),
            ScalarKind::F32 => Some(FloatPrec::F32),
            ScalarKind::F16 | ScalarKind::BF16 => Some(FloatPrec::SubF32),
            _ => None,
        }
    }

    pub(super) fn combine_float_prec(lp: Option<FloatPrec>, rp: Option<FloatPrec>) -> Option<FloatPrec> {
        match (lp, rp) {
            (Some(FloatPrec::SubF32), _) | (_, Some(FloatPrec::SubF32)) => Some(FloatPrec::SubF32),
            (Some(FloatPrec::F32), Some(FloatPrec::F32 | FloatPrec::Literal) | None)
            | (Some(FloatPrec::Literal) | None, Some(FloatPrec::F32)) => Some(FloatPrec::F32),
            (Some(FloatPrec::F64), _) | (_, Some(FloatPrec::F64)) => Some(FloatPrec::F64),
            (Some(FloatPrec::Literal), _) | (_, Some(FloatPrec::Literal)) => {
                Some(FloatPrec::Literal)
            }
            (None, None) => None,
        }
    }

    pub(super) fn expr_float_prec(&self, expr: &Expr, self_var: Option<&str>) -> Option<FloatPrec> {
        match &expr.kind {
            ExprKind::Float(_) => Some(FloatPrec::Literal),
            ExprKind::Ident(_) | ExprKind::Field { .. } | ExprKind::Old(_) => {
                let k = expr_var_name(expr, self_var)?;
                if let Some(&sk) = self.float_precisions.get(&k) {
                    return Self::scalar_to_float_prec(sk);
                }
                if let ExprKind::Old(inner) = &expr.kind {
                    if let Some(p) = self.expr_float_prec(inner, self_var) {
                        return Some(p);
                    }
                }
                if self.floats.contains_key(&k)
                    || self.finite_floats.contains(&k)
                    || self.nonzero_floats.contains(&k)
                {
                    return Some(FloatPrec::F64);
                }
                None
            }
            ExprKind::Cast { ty, .. } => self
                .resolve_base_scalar(ty)
                .and_then(Self::scalar_to_float_prec),
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                self.expr_float_prec(inner, self_var)
            }
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) =>
            {
                let lp = self.expr_float_prec(left, self_var);
                let rp = self.expr_float_prec(right, self_var);
                Self::combine_float_prec(lp, rp)
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if fname == "int_to_float" {
                        return Some(FloatPrec::F64);
                    }
                    if let Some(rt) = self.resolve_pure_fn(fname, args, self_var).and_then(|f| f.ret_ty.as_ref()) {
                        return self
                            .resolve_base_scalar(rt)
                            .and_then(Self::scalar_to_float_prec);
                    }
                    if let Some(rt) = self.fn_var_ret_tys.get(fname) {
                        return self
                            .resolve_base_scalar(rt)
                            .and_then(Self::scalar_to_float_prec);
                    }
                }
                None
            }
            ExprKind::Block(b) => {
                let benv = self.eval_block_env(b, self_var)?;
                b.tail
                    .as_deref()
                    .and_then(|e| benv.expr_float_prec(e, self_var))
            }
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => {
                let tp = self.eval_block_env(then_block, self_var).and_then(|benv| {
                    then_block
                        .tail
                        .as_deref()
                        .and_then(|e| benv.expr_float_prec(e, self_var))
                });
                let ep = else_branch
                    .as_deref()
                    .and_then(|e| self.expr_float_prec(e, self_var));
                Self::combine_float_prec(tp, ep)
            }
            _ => None,
        }
    }

    pub fn expr_is_float(&self, expr: &Expr, self_var: Option<&str>) -> bool {
        self.expr_float_prec(expr, self_var).is_some()
    }

    pub fn expr_float_scalar(&self, expr: &Expr, self_var: Option<&str>) -> Option<ScalarKind> {
        match self.expr_float_prec(expr, self_var) {
            Some(FloatPrec::F32) => Some(ScalarKind::F32),
            Some(FloatPrec::F64 | FloatPrec::Literal) => Some(ScalarKind::F64),
            Some(FloatPrec::SubF32) => Some(ScalarKind::F16),
            None => None,
        }
    }

    pub(super) fn expr_is_side_effect_free(&self, expr: &Expr) -> bool {
        let mut v = SideEffectFreeCheck { env: self, ok: true };
        v.visit_expr(expr);
        v.ok
    }

    /// Simulates block statements (`let` shadowing) in a cloned `L0Env`, clearing any outer
    /// variable facts AND dotted record-field facts (`p.*`) shadowed by inner `let` bindings
    /// so inner `{ let x = y; x }` or `{ let p = other; p.v }` can NEVER inherit outer facts!
    /// Returns `None` if the block contains assignments, control flow, or other side effects.
    pub(super) fn eval_block_env(&self, blk: &Block, self_var: Option<&str>) -> Option<L0Env> {
        if blk.stmts.is_empty() {
            return Some(self.clone());
        }
        let mut benv = self.clone();
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    if !benv.expr_is_side_effect_free(value) {
                        return None;
                    }
                    let target_sk = ty
                        .as_ref()
                        .and_then(|t| benv.resolve_base_scalar(t))
                        .filter(|sk| sk.is_float());
                    let f_fin = benv.eval_is_finite_with_prec(value, self_var, target_sk);
                    let f_iv = benv.eval_abs_float_with_prec(value, self_var, target_sk);
                    let f_prec = target_sk.or_else(|| match benv.expr_float_prec(value, self_var) {
                        Some(FloatPrec::F32) => Some(ScalarKind::F32),
                        Some(FloatPrec::F64 | FloatPrec::Literal) => Some(ScalarKind::F64),
                        Some(FloatPrec::SubF32) => Some(ScalarKind::F16),
                        None => None,
                    });
                    let int_sk = ty
                        .as_ref()
                        .and_then(|t| benv.resolve_base_scalar(t))
                        .filter(|sk| sk.is_int())
                        .or_else(|| benv.expr_int_scalar_kind(value, self_var));
                    let i_abs = benv.eval_abs_int(value, self_var);
                    // Snapshot record-field facts if copying `let p = other` BEFORE clearing `p.*`.
                    let copied_fields = if let ExprKind::Ident(src) = &value.kind {
                        let pfx = format!("{}.", src);
                        let ints: Vec<(String, AbsInt)> = benv
                            .ints
                            .iter()
                            .filter_map(|(k, v)| k.strip_prefix(&pfx).map(|f| (f.to_string(), *v)))
                            .collect();
                        let int_kinds: Vec<(String, ScalarKind)> = benv
                            .int_kinds
                            .iter()
                            .filter_map(|(k, v)| k.strip_prefix(&pfx).map(|f| (f.to_string(), *v)))
                            .collect();
                        let bools: Vec<(String, bool)> = benv
                            .bools
                            .iter()
                            .filter_map(|(k, v)| k.strip_prefix(&pfx).map(|f| (f.to_string(), *v)))
                            .collect();
                        let floats: Vec<(String, (f64, f64))> = benv
                            .floats
                            .iter()
                            .filter_map(|(k, v)| k.strip_prefix(&pfx).map(|f| (f.to_string(), *v)))
                            .collect();
                        let finites: Vec<String> = benv
                            .finite_floats
                            .iter()
                            .filter_map(|k| k.strip_prefix(&pfx).map(ToString::to_string))
                            .collect();
                        let nonzeros: Vec<String> = benv
                            .nonzero_floats
                            .iter()
                            .filter_map(|k| k.strip_prefix(&pfx).map(ToString::to_string))
                            .collect();
                        let precs: Vec<(String, ScalarKind)> = benv
                            .float_precisions
                            .iter()
                            .filter_map(|(k, v)| k.strip_prefix(&pfx).map(|f| (f.to_string(), *v)))
                            .collect();
                        Some((ints, int_kinds, bools, floats, finites, nonzeros, precs))
                    } else {
                        None
                    };
                    benv.remove_var_and_fields(name);
                    if let Some(sk) = f_prec {
                        benv.float_precisions.insert(name.clone(), sk);
                    }
                    if f_fin {
                        benv.finite_floats.insert(name.clone());
                    }
                    if let Some((lo, hi)) = f_iv {
                        benv.floats.insert(name.clone(), (lo, hi));
                    }
                    benv.ints.insert(name.clone(), i_abs);
                    if let Some(sk) = int_sk {
                        benv.int_kinds.insert(name.clone(), sk);
                    }
                    if let Some((ints, int_kinds, bools, floats, finites, nonzeros, precs)) =
                        copied_fields
                    {
                        for (f, v) in ints {
                            benv.ints.insert(format!("{}.{}", name, f), v);
                        }
                        for (f, v) in int_kinds {
                            benv.int_kinds.insert(format!("{}.{}", name, f), v);
                        }
                        for (f, v) in bools {
                            benv.bools.insert(format!("{}.{}", name, f), v);
                        }
                        for (f, v) in floats {
                            benv.floats.insert(format!("{}.{}", name, f), v);
                        }
                        for f in finites {
                            benv.finite_floats.insert(format!("{}.{}", name, f));
                        }
                        for f in nonzeros {
                            benv.nonzero_floats.insert(format!("{}.{}", name, f));
                        }
                        for (f, v) in precs {
                            benv.float_precisions.insert(format!("{}.{}", name, f), v);
                        }
                    }
                }
                Stmt::Assert { cond, .. } => {
                    if !benv.expr_is_side_effect_free(cond) {
                        return None;
                    }
                    benv.assume_expr(cond, self_var);
                }
                Stmt::Expr { expr, .. } => match &expr.kind {
                    ExprKind::If {
                        cond,
                        then_block,
                        else_branch: None,
                    } if Self::l0_block_always_diverges(then_block)
                        && benv.expr_is_side_effect_free(cond) =>
                    {
                        // Reaching the next statement guarantees `then_block` did NOT run,
                        // so zero mutations occurred inside `then_block` and `!cond` holds!
                        let neg = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: cond.clone(),
                            },
                            span: cond.span,
                            id: Default::default(),
                        };
                        benv.assume_expr(&neg, self_var);
                    }
                    ExprKind::If {
                        cond,
                        then_block,
                        else_branch: Some(eb),
                    } if benv.expr_is_side_effect_free(cond) => {
                        let then_div = Self::l0_block_always_diverges(then_block);
                        let else_div = Self::l0_expr_always_diverges(eb);
                        if then_div && !else_div {
                            let neg = Expr {
                                kind: ExprKind::Unary {
                                    op: UnOp::Not,
                                    expr: cond.clone(),
                                },
                                span: cond.span,
                                id: Default::default(),
                            };
                            benv.assume_expr(&neg, self_var);
                            if let ExprKind::Block(eblk) = &eb.kind {
                                benv = benv.eval_block_env(eblk, self_var)?;
                            } else if !benv.expr_is_side_effect_free(eb) {
                                return None;
                            }
                        } else if else_div && !then_div {
                            benv.assume_expr(cond, self_var);
                            benv = benv.eval_block_env(then_block, self_var)?;
                        } else {
                            return None;
                        }
                    }
                    _ if benv.expr_is_side_effect_free(expr) => {}
                    _ => return None,
                },
                _ => return None,
            }
        }
        Some(benv)
    }

    /// Records `is_finite(...)` / `x.is_finite()` (when `!negated`) or `!float_is_nan(...)` /
    /// `!x.is_nan()` (when `negated`) into `finite_floats` and `non_nan_floats` (`D-80`).
    pub(super) fn assume_d80_float_call(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        self_var: Option<&str>,
        negated: bool,
    ) {
        if !negated {
            if matches!(&callee.kind, ExprKind::Ident(f) if f == "is_finite") && args.len() == 1 {
                if let Some(v) = expr_var_name(&args[0].value, self_var) {
                    self.finite_floats.insert(v.clone());
                    self.non_nan_floats.insert(v);
                }
            } else if args.is_empty()
                && let ExprKind::Field { target, field } = &callee.kind
                && field == "is_finite"
                && let Some(v) = expr_var_name(target, self_var)
            {
                self.finite_floats.insert(v.clone());
                self.non_nan_floats.insert(v);
            }
        } else if matches!(&callee.kind, ExprKind::Ident(f) if f == "float_is_nan" || f == "is_nan")
            && args.len() == 1
        {
            if let Some(v) = expr_var_name(&args[0].value, self_var) {
                self.non_nan_floats.insert(v);
            }
        } else if args.is_empty()
            && let ExprKind::Field { target, field } = &callee.kind
            && field == "is_nan"
            && let Some(v) = expr_var_name(target, self_var)
        {
            self.non_nan_floats.insert(v);
        }
    }

    /// Static NaN/Inf-freedom evaluator for `is_finite(expr)` (Flexbox layout & GPU uniforms).
    /// Strictly sound for IEEE-754 across `Float64` and `Float32`: NEVER assumes finite op finite
    /// is finite without proving overflow-freedom in the expression's ACTUAL precision!
    pub fn eval_is_finite(&self, expr: &Expr, self_var: Option<&str>) -> bool {
        self.eval_is_finite_with_prec(expr, self_var, None)
    }

    pub fn eval_is_finite_with_prec(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        default_prec: Option<ScalarKind>,
    ) -> bool {
        self.eval_is_finite_with_prec_depth(expr, self_var, default_prec, 0)
    }

    pub fn expr_is_known_int(&self, expr: &Expr, self_var: Option<&str>) -> bool {
        match &expr.kind {
            ExprKind::Int(_) => true,
            ExprKind::Ident(_) | ExprKind::Field { .. } | ExprKind::Old(_) => {
                expr_var_name(expr, self_var).is_some_and(|k| {
                    self.ints.contains_key(&k)
                        && !self.floats.contains_key(&k)
                        && !self.float_precisions.contains_key(&k)
                })
            }
            ExprKind::Cast { ty, .. } => self
                .resolve_base_scalar(ty)
                .is_some_and(|s| !matches!(s, ScalarKind::F16 | ScalarKind::BF16 | ScalarKind::F32 | ScalarKind::F64)),
            ExprKind::Unary { op: UnOp::Neg | UnOp::BitNot, expr: inner } => {
                self.expr_is_known_int(inner, self_var)
            }
            ExprKind::Binary { op, left, right }
                if matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Mod
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::Shl
                        | BinOp::Shr
                ) =>
            {
                self.expr_is_known_int(left, self_var) && self.expr_is_known_int(right, self_var)
            }
            ExprKind::Call { callee, args } => {
                matches!(
                    &callee.kind,
                    ExprKind::Ident(n) if matches!(n.as_str(), "len" | "byte_at" | "bytes_len" | "float_to_int")
                ) || (args.is_empty()
                    && matches!(
                        &callee.kind,
                        ExprKind::Field { field, .. } if matches!(field.as_str(), "len" | "byte_len")
                    ))
            }
            ExprKind::If { then_block, else_branch: Some(eb), .. } => {
                then_block
                    .tail
                    .as_deref()
                    .is_some_and(|t| self.expr_is_known_int(t, self_var))
                    && self.expr_is_known_int(eb, self_var)
            }
            ExprKind::Block(b) => b
                .tail
                .as_deref()
                .is_some_and(|t| self.expr_is_known_int(t, self_var)),
            _ => false,
        }
    }

    pub(super) fn eval_is_finite_with_prec_depth(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        default_prec: Option<ScalarKind>,
        depth: usize,
    ) -> bool {
        match &expr.kind {
            ExprKind::Float(x) => match default_prec {
                Some(ScalarKind::F32) => (*x as f32).is_finite(),
                Some(ScalarKind::F16 | ScalarKind::BF16) => false,
                _ => x.is_finite(),
            },
            ExprKind::Int(_) => true,
            ExprKind::Ident(_) | ExprKind::Field { .. } | ExprKind::Old(_) => {
                if let Some(k) = expr_var_name(expr, self_var) {
                    if self.finite_floats.contains(&k) {
                        return true;
                    }
                    if let Some((lo, hi)) = self.floats.get(&k) {
                        return lo.is_finite() && hi.is_finite();
                    }
                }
                false
            }
            ExprKind::Cast { expr: inner, ty, .. } => match self.resolve_base_scalar(ty) {
                Some(ScalarKind::F64) => {
                    self.expr_is_known_int(inner, self_var) || self.eval_is_finite(inner, self_var)
                }
                Some(ScalarKind::F32) => {
                    if self.expr_is_known_int(inner, self_var) {
                        return true;
                    }
                    if self.expr_float_prec(inner, self_var) == Some(FloatPrec::F32)
                        && self.eval_is_finite(inner, self_var)
                    {
                        return true;
                    }
                    self.eval_abs_float(expr, self_var)
                        .is_some_and(|(lo, hi)| lo.is_finite() && hi.is_finite())
                }
                _ => false,
            },
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                self.eval_is_finite_with_prec(inner, self_var, default_prec)
            }
            ExprKind::Binary { op, left, right } => {
                let eff_prec = self
                    .expr_float_prec(expr, self_var)
                    .and_then(|p| match p {
                        FloatPrec::Literal => default_prec.and_then(Self::scalar_to_float_prec).or(Some(FloatPrec::F64)),
                        other => Some(other),
                    })
                    .or_else(|| default_prec.and_then(Self::scalar_to_float_prec));
                if eff_prec == Some(FloatPrec::SubF32) {
                    return false;
                }
                let op_sk = match eff_prec {
                    Some(FloatPrec::F32) => Some(ScalarKind::F32),
                    _ => default_prec,
                };
                // 1. Bounded finite interval proof in the expression's ACTUAL precision (`f32` or `f64`).
                if let Some((lo, hi)) = self.eval_abs_float_with_prec(expr, self_var, op_sk) {
                    if lo.is_finite() && hi.is_finite() {
                        return true;
                    }
                }
                // 2. Overflow-impossible IEEE-754 algebraic identities when both operands are finite:
                //    - Same-sign subtraction: `a >= 0, b >= 0` or `a <= 0, b <= 0` => `|a - b| <= max(|a|, |b|) <= MAX`
                //    - Opposite-sign addition: `a >= 0, b <= 0` or `a <= 0, b >= 0` => `|a + b| <= max(|a|, |b|) <= MAX`
                //    - Contracting multiply: `|a| <= 1.0` or `|b| <= 1.0` => `|a * b| <= max(|a|, |b|) <= MAX`
                //    - Contracting divide: `|b| >= 1.0` => `|a / b| <= |a| <= MAX` (and `b != 0`)
                if !self.eval_is_finite_with_prec(left, self_var, op_sk)
                    || !self.eval_is_finite_with_prec(right, self_var, op_sk)
                {
                    return false;
                }
                let lv = self.eval_abs_float_with_prec(left, self_var, op_sk);
                let rv = self.eval_abs_float_with_prec(right, self_var, op_sk);
                match op {
                    BinOp::Sub => match (lv, rv) {
                        (Some((l0, l1)), Some((r0, r1))) => {
                            (l0 >= 0.0 && r0 >= 0.0) || (l1 <= 0.0 && r1 <= 0.0)
                        }
                        _ => false,
                    },
                    BinOp::Add => match (lv, rv) {
                        (Some((l0, l1)), Some((r0, r1))) => {
                            (l0 >= 0.0 && r1 <= 0.0) || (l1 <= 0.0 && r0 >= 0.0)
                        }
                        _ => false,
                    },
                    BinOp::Mul => {
                        lv.is_some_and(|(l0, l1)| l0 >= -1.0 && l1 <= 1.0)
                            || rv.is_some_and(|(r0, r1)| r0 >= -1.0 && r1 <= 1.0)
                    }
                    BinOp::Div => rv.is_some_and(|(r0, r1)| r0 >= 1.0 || r1 <= -1.0),
                    _ => false,
                }
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if fname == "int_to_float" && args.len() == 1 {
                        return true;
                    }
                    if let Some(fdecl) = self.resolve_pure_fn(fname, args, self_var) {
                        if let Some((is_fin, _)) =
                            self.eval_pure_fn_float_summary(&fdecl, args, self_var, depth)
                        {
                            if is_fin {
                                return true;
                            }
                        }
                    }
                }
                false
            }
            ExprKind::If { cond, then_block, else_branch } => {
                let mut te = self.clone();
                te.assume_expr(cond, self_var);
                te.assume_float_expr(cond, self_var);
                let Some(tb_env) = te.eval_block_env(then_block, self_var) else {
                    return false;
                };
                let ok_t = then_block
                    .tail
                    .as_deref()
                    .is_some_and(|e| tb_env.eval_is_finite_with_prec(e, self_var, default_prec));
                if !ok_t {
                    return false;
                }
                if let Some(eb) = else_branch {
                    let mut ee = self.clone();
                    let neg = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: cond.clone(),
                        },
                        span: cond.span,
                     id: Default::default() };
                    ee.assume_expr(&neg, self_var);
                    ee.assume_float_expr(&neg, self_var);
                    ee.eval_is_finite_with_prec(eb, self_var, default_prec)
                } else {
                    false
                }
            }
            ExprKind::Block(b) => {
                let Some(benv) = self.eval_block_env(b, self_var) else {
                    return false;
                };
                b.tail
                    .as_deref()
                    .is_some_and(|e| benv.eval_is_finite_with_prec(e, self_var, default_prec))
            }
            _ => false,
        }
    }

    /// Evaluates a `pure fn` call's sound L0 float summary `(is_finite, Option<(lo, hi)>)` from:
    ///   1. Refined return type alias predicate (if any),
    ///   2. Explicit `ensures` contracts (with caller-proven argument intervals & finiteness bound),
    ///   3. Bounded non-recursive L0 body unfolding (depth <= 2) for pure `Float64`/`Float32` bodies.
    /// Strictly Fail-Closed: refuses `Float16`/`BFloat16`, never invents bounds on unproved `NaN` args.
    pub(super) fn eval_pure_fn_float_summary(
        &self,
        fdecl: &FnDecl,
        args: &[CallArg],
        self_var: Option<&str>,
        depth: usize,
    ) -> Option<(bool, Option<(f64, f64)>)> {
        let ret_sk = fdecl
            .ret_ty
            .as_ref()
            .and_then(|rt| self.resolve_base_scalar(rt))
            .filter(|sk| sk.is_float());
        if matches!(ret_sk, Some(ScalarKind::F16 | ScalarKind::BF16)) {
            return None;
        }

        let mut senv = L0Env {
            pure_fns: self.pure_fns.clone(),
            pure_fn_overloads: self.pure_fn_overloads.clone(),
            type_aliases: self.type_aliases.clone(),
            overridden_distinct_ctors: self.overridden_distinct_ctors.clone(),
            revealed_fns: self.revealed_fns.clone(),
            ..Default::default()
        };
        if let Some(sk) = ret_sk {
            senv.float_precisions.insert("result".into(), sk);
        }

        // Bind caller-proven argument facts into `senv` under parameter names.
        for (i, param) in fdecl.params.iter().enumerate() {
            let Some(arg) = args.get(i) else {
                break;
            };
            let p_sk = self
                .resolve_base_scalar(&param.ty)
                .filter(|sk| sk.is_float());
            if matches!(p_sk, Some(ScalarKind::F16 | ScalarKind::BF16)) {
                return None;
            }
            if let Some(sk) = p_sk {
                senv.float_precisions.insert(param.name.clone(), sk);
                if self.eval_is_finite_with_prec(&arg.value, self_var, Some(sk)) {
                    senv.finite_floats.insert(param.name.clone());
                }
                if let Some((lo_raw, hi_raw)) =
                    self.eval_abs_float_with_prec(&arg.value, self_var, Some(sk))
                {
                    if !lo_raw.is_nan() && !hi_raw.is_nan() {
                        let (lo, hi) = if sk == ScalarKind::F32 {
                            (f64_to_f32_down(lo_raw) as f64, f64_to_f32_up(hi_raw) as f64)
                        } else {
                            (lo_raw, hi_raw)
                        };
                        if lo <= hi {
                            senv.floats.insert(param.name.clone(), (lo, hi));
                            if lo > 0.0 || hi < 0.0 {
                                senv.nonzero_floats.insert(param.name.clone());
                            }
                        }
                    }
                }
            } else {
                let abs_i = self.eval_abs_int(&arg.value, self_var);
                senv.ints.insert(param.name.clone(), abs_i);
            }
        }

        if self.rec_cycle_fns.contains(&fdecl.name) {
            return None;
        }
        // 1. Return type alias refinement predicate
        if let Some(TypeExpr::Named { name: rty, args: rargs, .. }) = &fdecl.ret_ty {
            if let Some(alias) = self.type_aliases.get(rty) {
                if let Some(pred) = instantiate_alias_predicate(alias, rargs) {
                    senv.assume_expr(&pred, Some("result"));
                    senv.assume_float_expr(&pred, Some("result"));
                }
            }
        }
        // 2. Explicit `ensures` contracts
        for ens in &fdecl.ensures {
            senv.assume_expr(ens, Some("result"));
            senv.assume_float_expr(ens, Some("result"));
        }

        let mut iv = senv.floats.get("result").copied();
        let mut is_fin = senv.finite_floats.contains("result")
            || iv.is_some_and(|(lo, hi)| lo.is_finite() && hi.is_finite());

        // 3. Bounded non-recursive L0 body unfolding for pure Float64/Float32 bodies
        if !self.is_fn_body_opaque(fdecl)
            && depth < 2
            && args.len() == fdecl.params.len()
            && ret_sk.is_some()
            && (!is_fin || iv.is_none())
            && !fdecl.body.stmts.iter().any(|s| !matches!(s, Stmt::Let { .. }))
        {
            if let Some(benv) = senv.eval_block_env(&fdecl.body, None) {
                if let Some(tail) = fdecl.body.tail.as_deref() {
                    if let Some((blo, bhi)) =
                        benv.eval_abs_float_with_prec_depth(tail, None, ret_sk, depth + 1)
                    {
                        if !blo.is_nan() && !bhi.is_nan() && blo <= bhi {
                            iv = Some(match iv {
                                Some((lo, hi)) => (lo.max(blo), hi.min(bhi)),
                                None => (blo, bhi),
                            });
                            if blo.is_finite() && bhi.is_finite() {
                                is_fin = true;
                            }
                        }
                    }
                    if !is_fin
                        && benv.eval_is_finite_with_prec_depth(tail, None, ret_sk, depth + 1)
                    {
                        is_fin = true;
                    }
                }
            }
        }

        if is_fin || iv.is_some() {
            Some((is_fin, iv))
        } else {
            None
        }
    }

    pub fn eval_abs_float(&self, expr: &Expr, self_var: Option<&str>) -> Option<(f64, f64)> {
        self.eval_abs_float_with_prec(expr, self_var, None)
    }

    pub fn eval_abs_float_with_prec(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        default_prec: Option<ScalarKind>,
    ) -> Option<(f64, f64)> {
        let iv = self.eval_abs_float_with_prec_depth(expr, self_var, default_prec, 0)?;
        if let Some(af) = self.eval_affine_float_with_prec(expr, self_var, default_prec) {
            if let Some((alo, ahi)) = af.to_interval() {
                if alo.is_finite() && ahi.is_finite() && iv.0.is_finite() && iv.1.is_finite() {
                    let lo = iv.0.max(alo);
                    let hi = iv.1.min(ahi);
                    if lo <= hi {
                        return Some((lo, hi));
                    }
                }
            }
        }
        Some(iv)
    }

    /// Evaluates an expression in the Affine-Arithmetic floating-point domain (`c0 + Σ c_i ε_i ± err`),
    /// tracking linear correlations between shared variables and conservative IEEE-754 rounding error.
    pub fn eval_affine_float_with_prec(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        default_prec: Option<ScalarKind>,
    ) -> Option<AffineFloat> {
        let is_f32 = matches!(default_prec, Some(ScalarKind::F32));
        if matches!(default_prec, Some(ScalarKind::F16 | ScalarKind::BF16)) {
            return None;
        }
        let mut sym_ids: BTreeMap<String, usize> = BTreeMap::new();
        self.eval_affine_float_rec(expr, self_var, is_f32, &mut sym_ids, 0)
    }

    pub(super) fn eval_affine_float_rec(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        is_f32: bool,
        sym_ids: &mut BTreeMap<String, usize>,
        depth: usize,
    ) -> Option<AffineFloat> {
        if depth > 24 {
            return None;
        }
        match &expr.kind {
            ExprKind::Float(x) if x.is_finite() => {
                let v = if is_f32 { (*x as f32) as f64 } else { *x };
                Some(AffineFloat::constant(v))
            }
            ExprKind::Int(n) => {
                let v = if is_f32 { (*n as f32) as f64 } else { *n as f64 };
                Some(AffineFloat::constant(v))
            }
            ExprKind::Ident(_) | ExprKind::Field { .. } => {
                let k = expr_var_name(expr, self_var)?;
                let (lo, hi) = *self.floats.get(&k)?;
                if !lo.is_finite() || !hi.is_finite() || lo > hi {
                    return None;
                }
                let next_id = sym_ids.len() + 1;
                let id = *sym_ids.entry(k).or_insert(next_id);
                AffineFloat::from_interval(lo, hi, id)
            }
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                let a = self.eval_affine_float_rec(inner, self_var, is_f32, sym_ids, depth + 1)?;
                Some(a.neg())
            }
            ExprKind::Binary { op, left, right } => {
                let a = self.eval_affine_float_rec(left, self_var, is_f32, sym_ids, depth + 1)?;
                let b = self.eval_affine_float_rec(right, self_var, is_f32, sym_ids, depth + 1)?;
                match op {
                    BinOp::Add => a.add(&b, is_f32),
                    BinOp::Sub => a.sub(&b, is_f32),
                    BinOp::Mul => a.mul(&b, is_f32),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn eval_abs_float_with_prec_depth(
        &self,
        expr: &Expr,
        self_var: Option<&str>,
        default_prec: Option<ScalarKind>,
        depth: usize,
    ) -> Option<(f64, f64)> {
        match &expr.kind {
            ExprKind::Float(x) if x.is_finite() => match default_prec {
                Some(ScalarKind::F32) => {
                    let v = (*x as f32) as f64;
                    Some((v, v))
                }
                Some(ScalarKind::F16 | ScalarKind::BF16) => None,
                _ => Some((*x, *x)),
            },
            ExprKind::Int(n) => match default_prec {
                Some(ScalarKind::F32) => {
                    let f = (*n as f32) as f64;
                    Some((f, f))
                }
                Some(ScalarKind::F16 | ScalarKind::BF16) => None,
                _ => {
                    let f = *n as f64;
                    Some((f, f))
                }
            },
            ExprKind::Ident(s) => {
                let k = resolve_self(s, self_var);
                self.floats.get(&k).copied()
            }
            ExprKind::Field { .. } => {
                let k = expr_var_name(expr, self_var)?;
                self.floats.get(&k).copied()
            }
            ExprKind::Old(inner) => {
                let k = expr_var_name(expr, self_var)?;
                self.floats
                    .get(&k)
                    .copied()
                    .or_else(|| self.eval_abs_float_with_prec_depth(inner, self_var, default_prec, depth))
            }
            ExprKind::Cast { expr: inner, ty, .. } => match self.resolve_base_scalar(ty) {
                Some(ScalarKind::F64) => {
                    if self.expr_is_known_int(inner, self_var) {
                        let a = self.eval_abs_int(inner, self_var);
                        let lo = if a.interval.min <= i64::MIN as i128 { f64::NEG_INFINITY } else { a.interval.min as f64 };
                        let hi = if a.interval.max >= i64::MAX as i128 { f64::INFINITY } else { a.interval.max as f64 };
                        return Some((lo, hi));
                    }
                    self.eval_abs_float_with_prec_depth(inner, self_var, None, depth)
                }
                Some(ScalarKind::F32) => {
                    // Narrowing `f64 -> f32` or widening `int -> f32` rounds via monotonic IEEE-754 RNE!
                    let (lo, hi) = if self.expr_is_known_int(inner, self_var) {
                        let a = self.eval_abs_int(inner, self_var);
                        let lo = if a.interval.min <= i64::MIN as i128 { f64::NEG_INFINITY } else { a.interval.min as f64 };
                        let hi = if a.interval.max >= i64::MAX as i128 { f64::INFINITY } else { a.interval.max as f64 };
                        (lo, hi)
                    } else {
                        self.eval_abs_float_with_prec_depth(inner, self_var, None, depth)?
                    };
                    if lo.is_nan() || hi.is_nan() {
                        return None;
                    }
                    let lo32 = (lo as f32) as f64;
                    let hi32 = (hi as f32) as f64;
                    if lo32.is_nan() || hi32.is_nan() {
                        None
                    } else {
                        Some((lo32, hi32))
                    }
                }
                // `Float16`, `BFloat16`, integer casts: do NOT fabricate a `Float64` interval!
                _ => None,
            },
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                let (lo, hi) = self.eval_abs_float_with_prec_depth(inner, self_var, default_prec, depth)?;
                Some((-hi, -lo))
            }
            ExprKind::Binary { op, left, right } => {
                let eff_prec = match self.expr_float_prec(expr, self_var) {
                    Some(FloatPrec::SubF32) => FloatPrec::SubF32,
                    Some(FloatPrec::F32) => FloatPrec::F32,
                    Some(FloatPrec::F64) => FloatPrec::F64,
                    Some(FloatPrec::Literal) | None => default_prec
                        .and_then(Self::scalar_to_float_prec)
                        .unwrap_or(FloatPrec::F64),
                };
                if eff_prec == FloatPrec::SubF32 {
                    return None;
                }
                if eff_prec == FloatPrec::F32 {
                    let (l0_raw, l1_raw) =
                        self.eval_abs_float_with_prec_depth(left, self_var, Some(ScalarKind::F32), depth)?;
                    let (r0_raw, r1_raw) =
                        self.eval_abs_float_with_prec_depth(right, self_var, Some(ScalarKind::F32), depth)?;
                    if l0_raw.is_nan() || l1_raw.is_nan() || r0_raw.is_nan() || r1_raw.is_nan() {
                        return None;
                    }
                    let (l0, l1) = if let ExprKind::Float(x) = left.kind {
                        let v = x as f32;
                        (v, v)
                    } else {
                        (f64_to_f32_down(l0_raw), f64_to_f32_up(l1_raw))
                    };
                    let (r0, r1) = if let ExprKind::Float(x) = right.kind {
                        let v = x as f32;
                        (v, v)
                    } else {
                        (f64_to_f32_down(r0_raw), f64_to_f32_up(r1_raw))
                    };
                    let res32 = match op {
                        BinOp::Add => {
                            let lo = l0 + r0;
                            let hi = l1 + r1;
                            if lo.is_nan() || hi.is_nan() { None } else { Some((lo, hi)) }
                        }
                        BinOp::Sub => {
                            let lo = l0 - r1;
                            let hi = l1 - r0;
                            if lo.is_nan() || hi.is_nan() { None } else { Some((lo, hi)) }
                        }
                        BinOp::Mul => {
                            if l0.is_finite() && l1.is_finite() && r0.is_finite() && r1.is_finite() {
                                let ps = [l0 * r0, l0 * r1, l1 * r0, l1 * r1];
                                if ps.iter().any(|v| v.is_nan()) {
                                    None
                                } else {
                                    let mn = ps.iter().copied().fold(f32::INFINITY, f32::min);
                                    let mx = ps.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                                    Some((mn, mx))
                                }
                            } else if l0 > 0.0 && r0 > 0.0 {
                                let lo = l0 * r0;
                                let hi = l1 * r1;
                                if lo.is_nan() || hi.is_nan() { None } else { Some((lo, hi)) }
                            } else {
                                None
                            }
                        }
                        BinOp::Div if r0 > 0.0 || r1 < 0.0 => {
                            if l0.is_finite() && l1.is_finite() && r0.is_finite() && r1.is_finite() {
                                let qs = [l0 / r0, l0 / r1, l1 / r0, l1 / r1];
                                if qs.iter().any(|v| v.is_nan()) {
                                    None
                                } else {
                                    let mn = qs.iter().copied().fold(f32::INFINITY, f32::min);
                                    let mx = qs.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                                    Some((mn, mx))
                                }
                            } else if l0 >= 0.0 && r0 > 0.0 && r1.is_finite() {
                                let hi = if l1.is_finite() { l1 / r0 } else { f32::INFINITY };
                                if hi.is_nan() { None } else { Some((0.0_f32, hi)) }
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }?;
                    return Some((res32.0 as f64, res32.1 as f64));
                }
                let (l0, l1) = self.eval_abs_float_with_prec_depth(left, self_var, default_prec, depth)?;
                let (r0, r1) = self.eval_abs_float_with_prec_depth(right, self_var, default_prec, depth)?;
                if l0.is_nan() || l1.is_nan() || r0.is_nan() || r1.is_nan() {
                    return None;
                }
                match op {
                    BinOp::Add => {
                        let lo = l0 + r0;
                        let hi = l1 + r1;
                        if lo.is_nan() || hi.is_nan() {
                            None
                        } else {
                            Some((lo, hi))
                        }
                    }
                    BinOp::Sub => {
                        let lo = l0 - r1;
                        let hi = l1 - r0;
                        if lo.is_nan() || hi.is_nan() {
                            None
                        } else {
                            Some((lo, hi))
                        }
                    }
                    BinOp::Mul => {
                        if l0.is_finite() && l1.is_finite() && r0.is_finite() && r1.is_finite() {
                            let ps = [l0 * r0, l0 * r1, l1 * r0, l1 * r1];
                            if ps.iter().any(|v| v.is_nan()) {
                                return None;
                            }
                            let mn = ps.iter().copied().fold(f64::INFINITY, f64::min);
                            let mx = ps.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                            Some((mn, mx))
                        } else if l0 > 0.0 && r0 > 0.0 {
                            let lo = l0 * r0;
                            let hi = l1 * r1;
                            if lo.is_nan() || hi.is_nan() {
                                None
                            } else {
                                Some((lo, hi))
                            }
                        } else {
                            // `0.0 * Inf` produces `NaN`; refuse to fabricate a finite interval!
                            None
                        }
                    }
                    BinOp::Div if r0 > 0.0 || r1 < 0.0 => {
                        if l0.is_finite() && l1.is_finite() && r0.is_finite() && r1.is_finite() {
                            let qs = [l0 / r0, l0 / r1, l1 / r0, l1 / r1];
                            if qs.iter().any(|v| v.is_nan()) {
                                return None;
                            }
                            let mn = qs.iter().copied().fold(f64::INFINITY, f64::min);
                            let mx = qs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                            Some((mn, mx))
                        } else if l0 >= 0.0 && r0 > 0.0 && r1.is_finite() {
                            let hi = if l1.is_finite() { l1 / r0 } else { f64::INFINITY };
                            if hi.is_nan() { None } else { Some((0.0, hi)) }
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if fname == "int_to_float" && args.len() == 1 {
                        let a = self.eval_abs_int(&args[0].value, self_var);
                        let lo = if a.interval.min <= i64::MIN as i128 { f64::NEG_INFINITY } else { a.interval.min as f64 };
                        let hi = if a.interval.max >= i64::MAX as i128 { f64::INFINITY } else { a.interval.max as f64 };
                        return Some((lo, hi));
                    }
                    if let Some(fdecl) = self.resolve_pure_fn(fname, args, self_var) {
                        if let Some((_, iv)) =
                            self.eval_pure_fn_float_summary(&fdecl, args, self_var, depth)
                        {
                            return iv;
                        }
                    }
                }
                None
            }
            ExprKind::If { cond, then_block, else_branch } => {
                let mut te = self.clone();
                te.assume_expr(cond, self_var);
                te.assume_float_expr(cond, self_var);
                let tb_env = te.eval_block_env(then_block, self_var)?;
                let (t0, t1) = then_block
                    .tail
                    .as_deref()
                    .and_then(|e| tb_env.eval_abs_float_with_prec_depth(e, self_var, default_prec, depth))?;
                let eb = else_branch.as_deref()?;
                let mut ee = self.clone();
                let neg = Expr {
                    kind: ExprKind::Unary { op: UnOp::Not, expr: cond.clone() },
                    span: cond.span,
                 id: Default::default() };
                ee.assume_expr(&neg, self_var);
                ee.assume_float_expr(&neg, self_var);
                let (e0, e1) = ee.eval_abs_float_with_prec_depth(eb, self_var, default_prec, depth)?;
                if t0.is_nan() || t1.is_nan() || e0.is_nan() || e1.is_nan() {
                    return None;
                }
                Some((t0.min(e0), t1.max(e1)))
            }
            ExprKind::Block(b) => {
                let benv = self.eval_block_env(b, self_var)?;
                b.tail
                    .as_deref()
                    .and_then(|e| benv.eval_abs_float_with_prec_depth(e, self_var, default_prec, depth))
            }
            _ => None,
        }
    }

    pub fn assume_float_expr(&mut self, expr: &Expr, self_var: Option<&str>) {
        match &expr.kind {
            ExprKind::Unary { op: UnOp::Not, expr: inner } => {
                if let ExprKind::Binary { op, left, right } = &inner.kind {
                    // IEEE-754 soundness: `!(a < b)` implies `a >= b` ONLY when NEITHER `a` nor
                    // `b` can be `NaN`! When either operand may be `NaN`, `NaN < 0.0` is false
                    // (entering the else branch) yet `NaN >= 0.0` is ALSO false.
                    if self.eval_is_finite(left, self_var) && self.eval_is_finite(right, self_var) {
                        let flipped = match op {
                            BinOp::Lt => Some(BinOp::Ge),
                            BinOp::Le => Some(BinOp::Gt),
                            BinOp::Gt => Some(BinOp::Le),
                            BinOp::Ge => Some(BinOp::Lt),
                            _ => None,
                        };
                        if let Some(fop) = flipped {
                            let rewritten = Expr {
                                kind: ExprKind::Binary {
                                    op: fop,
                                    left: left.clone(),
                                    right: right.clone(),
                                },
                                span: inner.span,
                             id: Default::default() };
                            self.assume_float_expr(&rewritten, self_var);
                        }
                    }
                }
            }
            ExprKind::Binary { op: BinOp::And, left, right } => {
                self.assume_float_expr(left, self_var);
                self.assume_float_expr(right, self_var);
            }
            ExprKind::Binary { op, left, right } => {
                if let Some(v) = expr_var_name(left, self_var) {
                    let v_is_float = self.float_precisions.contains_key(&v)
                        || self.floats.contains_key(&v)
                        || (!self.ints.contains_key(&v) && self.expr_is_float(right, self_var));
                    let v_sk = self.float_precisions.get(&v).copied();
                    if v_is_float && !matches!(v_sk, Some(ScalarKind::F16 | ScalarKind::BF16)) {
                        if let Some((r0_raw, r1_raw)) = self.eval_abs_float_with_prec(right, self_var, v_sk) {
                            // In `Float32` comparisons (`x <= 16777219.0`), runtime rounds the RHS
                            // literal to `f32` (`16777220.0_f32`) BEFORE comparing; ensure outward
                            // rounding in `f32` so `x <= 16777219.0` records upper bound `16777220.0`!
                            let (r0, r1) = if v_sk == Some(ScalarKind::F32) {
                                (f64_to_f32_down(r0_raw) as f64, f64_to_f32_up(r1_raw) as f64)
                            } else {
                                (r0_raw, r1_raw)
                            };
                            let (cur_lo, cur_hi) = self.floats.get(&v).copied().unwrap_or((f64::NEG_INFINITY, f64::INFINITY));
                            let (nlo, nhi) = match op {
                                BinOp::Ge | BinOp::Gt => {
                                    if (*op == BinOp::Gt && r0 >= 0.0) || (*op == BinOp::Ge && r0 > 0.0) {
                                        self.nonzero_floats.insert(v.clone());
                                    }
                                    (cur_lo.max(r0), cur_hi)
                                }
                                BinOp::Le | BinOp::Lt => {
                                    if (*op == BinOp::Lt && r1 <= 0.0) || (*op == BinOp::Le && r1 < 0.0) {
                                        self.nonzero_floats.insert(v.clone());
                                    }
                                    (cur_lo, cur_hi.min(r1))
                                }
                                BinOp::Eq => (cur_lo.max(r0), cur_hi.min(r1)),
                                _ => (cur_lo, cur_hi),
                            };
                            if nlo <= nhi {
                                self.floats.insert(v, (nlo, nhi));
                            }
                            return;
                        }
                    }
                }
                if let Some(v) = expr_var_name(right, self_var) {
                    let v_is_float = self.float_precisions.contains_key(&v)
                        || self.floats.contains_key(&v)
                        || (!self.ints.contains_key(&v) && self.expr_is_float(left, self_var));
                    let v_sk = self.float_precisions.get(&v).copied();
                    if v_is_float && !matches!(v_sk, Some(ScalarKind::F16 | ScalarKind::BF16)) {
                        if let Some((l0_raw, l1_raw)) = self.eval_abs_float_with_prec(left, self_var, v_sk) {
                            let (l0, l1) = if v_sk == Some(ScalarKind::F32) {
                                (f64_to_f32_down(l0_raw) as f64, f64_to_f32_up(l1_raw) as f64)
                            } else {
                                (l0_raw, l1_raw)
                            };
                            let (cur_lo, cur_hi) = self.floats.get(&v).copied().unwrap_or((f64::NEG_INFINITY, f64::INFINITY));
                            let (nlo, nhi) = match op {
                                BinOp::Le | BinOp::Lt => {
                                    if (*op == BinOp::Lt && l0 >= 0.0) || (*op == BinOp::Le && l0 > 0.0) {
                                        self.nonzero_floats.insert(v.clone());
                                    }
                                    (cur_lo.max(l0), cur_hi)
                                }
                                BinOp::Ge | BinOp::Gt => {
                                    if (*op == BinOp::Gt && l1 <= 0.0) || (*op == BinOp::Ge && l1 < 0.0) {
                                        self.nonzero_floats.insert(v.clone());
                                    }
                                    (cur_lo, cur_hi.min(l1))
                                }
                                BinOp::Eq => (cur_lo.max(l0), cur_hi.min(l1)),
                                _ => (cur_lo, cur_hi),
                            };
                            if nlo <= nhi {
                                self.floats.insert(v, (nlo, nhi));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

}

/// First-order Affine-Arithmetic form `center + Σ (coeff_i * ε_i) ± err` (`ε_i ∈ [-1, 1]`, `err >= 0`)
/// with sound outward IEEE-754 rounding-error envelopes (`F64` or `F32`).
///
/// Eliminates the classical interval dependency problem (`x - x == [0, 0]`,
/// `0.5 * x + 0.5 * (1 - x) == [0.5, 0.5]`) while tracking conservative FP rounding error.
#[derive(Debug, Clone, PartialEq)]
pub struct AffineFloat {
    pub center: f64,
    pub terms: BTreeMap<usize, f64>,
    pub err: f64,
}

impl AffineFloat {
    pub fn constant(v: f64) -> Self {
        Self {
            center: v,
            terms: BTreeMap::new(),
            err: 0.0,
        }
    }

    pub fn from_interval(lo: f64, hi: f64, noise_id: usize) -> Option<Self> {
        if !lo.is_finite() || !hi.is_finite() || lo > hi {
            return None;
        }
        if lo == hi {
            return Some(Self::constant(lo));
        }
        let center = lo + 0.5 * (hi - lo);
        let rad = (hi - center).max(center - lo);
        if !center.is_finite() || !rad.is_finite() {
            return None;
        }
        let mut terms = BTreeMap::new();
        terms.insert(noise_id, rad);
        Some(Self {
            center,
            terms,
            err: 0.0,
        })
    }

    pub fn radius(&self) -> f64 {
        let mut r = self.err;
        for &c in self.terms.values() {
            r += c.abs();
        }
        r
    }

    pub fn max_rounding_error(&self) -> f64 {
        self.err
    }

    pub fn to_interval(&self) -> Option<(f64, f64)> {
        let r = self.radius();
        if !self.center.is_finite() || !r.is_finite() {
            return None;
        }
        let lo = self.center - r;
        let hi = self.center + r;
        if lo.is_finite() && hi.is_finite() {
            Some((lo, hi))
        } else {
            None
        }
    }

    pub fn neg(&self) -> Self {
        let mut terms = BTreeMap::new();
        for (&k, &v) in &self.terms {
            terms.insert(k, -v);
        }
        Self {
            center: -self.center,
            terms,
            err: self.err,
        }
    }

    pub(super) fn unit_roundoff(is_f32: bool) -> (f64, f64) {
        if is_f32 {
            ((f32::EPSILON as f64) * 0.5, 1.0e-35)
        } else {
            (f64::EPSILON * 0.5, 1.0e-300)
        }
    }

    pub fn add(&self, other: &Self, is_f32: bool) -> Option<Self> {
        let center = self.center + other.center;
        if !center.is_finite() {
            return None;
        }
        let mut terms = self.terms.clone();
        for (&k, &v) in &other.terms {
            let entry = terms.entry(k).or_insert(0.0);
            *entry += v;
            if *entry == 0.0 {
                terms.remove(&k);
            }
        }
        // Exact cancellation (`x + (-x)`) with zero prior error produces exact IEEE-754 `0.0`.
        let exact_zero = center == 0.0 && terms.is_empty() && self.err == 0.0 && other.err == 0.0;
        let mut err = self.err + other.err;
        if !exact_zero {
            let (u, eta) = Self::unit_roundoff(is_f32);
            let mag = center.abs() + terms.values().map(|v| v.abs()).sum::<f64>() + err;
            err += 2.0 * u * mag + eta;
        }
        if !err.is_finite() {
            return None;
        }
        Some(Self { center, terms, err })
    }

    pub fn sub(&self, other: &Self, is_f32: bool) -> Option<Self> {
        self.add(&other.neg(), is_f32)
    }

    pub fn mul(&self, other: &Self, is_f32: bool) -> Option<Self> {
        let center = self.center * other.center;
        if !center.is_finite() {
            return None;
        }
        let mut terms = BTreeMap::new();
        for (&k, &v) in &self.terms {
            let scaled = v * other.center;
            if scaled != 0.0 {
                *terms.entry(k).or_insert(0.0) += scaled;
            }
        }
        for (&k, &v) in &other.terms {
            let scaled = v * self.center;
            if scaled != 0.0 {
                let e = terms.entry(k).or_insert(0.0);
                *e += scaled;
                if *e == 0.0 {
                    terms.remove(&k);
                }
            }
        }
        let ra = self.radius();
        let rb = other.radius();
        let nonlin = ra * rb;
        let cross_err = self.center.abs() * other.err + other.center.abs() * self.err;
        let mut err = nonlin + cross_err;
        let exact_zero = center == 0.0 && terms.is_empty() && err == 0.0;
        if !exact_zero {
            let (u, eta) = Self::unit_roundoff(is_f32);
            let mag = center.abs() + terms.values().map(|v| v.abs()).sum::<f64>() + err;
            err += 2.0 * u * mag + eta;
        }
        if !err.is_finite() {
            return None;
        }
        Some(Self { center, terms, err })
    }
}

#[cfg(test)]
mod affine_fp_tests {
    use super::*;

    #[test]
    pub(super) fn affine_arithmetic_eliminates_dependency_and_bounds_fp_error() {
        let mut env = L0Env::default();
        env.set_float("x", 0.0, 100.0);

        let prog = taut_syntax::parse(
            "pure fn f(x Float) Float { x - x }\npure fn g(x Float) Float { 0.5 * x + 0.5 * (1.0 - x) }",
        )
        .expect("parse");
        let Item::Fn(f_decl) = &prog.items[0] else { panic!() };
        let Item::Fn(g_decl) = &prog.items[1] else { panic!() };
        let x_minus_x = f_decl.body.tail.as_deref().unwrap();
        let convex = g_decl.body.tail.as_deref().unwrap();

        // Classical interval arithmetic would give `[-100, 100]` for `x - x`; affine gives `[0, 0]`!
        let (lo, hi) = env.eval_abs_float(x_minus_x, None).expect("eval x - x");
        assert_eq!(lo, 0.0);
        assert_eq!(hi, 0.0);

        // Convex combination `0.5*x + 0.5*(1 - x)` collapses to `0.5 ± tiny IEEE-754 rounding error`!
        let (clo, chi) = env.eval_abs_float(convex, None).expect("eval convex");
        assert!(clo > 0.499999 && chi < 0.500001, "got [{}, {}]", clo, chi);
        let af = env
            .eval_affine_float_with_prec(convex, None, Some(ScalarKind::F64))
            .expect("affine");
        assert!(af.max_rounding_error() > 0.0 && af.max_rounding_error() < 1e-12);
    }
}
