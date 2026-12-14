use super::*;

impl L0Env {
    /// Bounded CTFE evaluator for pure Taut functions (handles `is_leap_year`, `days_in_month`, etc.).
    pub fn ctfe_call(&self, name: &str, args: &[CtfeVal], budget: usize) -> Option<CtfeVal> {
        if budget == 0 {
            return None;
        }
        let f = self.resolve_pure_fn_ctfe(name, args)?;
        if !f.is_pure || f.params.len() != args.len() {
            return None;
        }
        let mut locals = BTreeMap::new();
        for (p, v) in f.params.iter().zip(args.iter()) {
            locals.insert(p.name.clone(), v.clone());
        }
        match self.ctfe_block(&f.body, &mut locals, budget - 1)? {
            CtfeFlow::Value(v) | CtfeFlow::Return(v) => Some(v),
        }
    }

    fn ctfe_block(
        &self,
        block: &Block,
        locals: &mut BTreeMap<String, CtfeVal>,
        budget: usize,
    ) -> Option<CtfeFlow> {
        if budget == 0 {
            return None;
        }
        let mut block_locals = locals.clone();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    match self.ctfe_expr(value, &mut block_locals, budget - 1)? {
                        CtfeFlow::Return(rv) => return Some(CtfeFlow::Return(rv)),
                        CtfeFlow::Value(v) => {
                            if name != "_" {
                                block_locals.insert(name.clone(), v);
                            }
                        }
                    }
                }
                Stmt::Return { value, .. } => {
                    return match value {
                        Some(e) => match self.ctfe_expr(e, &mut block_locals, budget - 1)? {
                            CtfeFlow::Value(rv) | CtfeFlow::Return(rv) => {
                                Some(CtfeFlow::Return(rv))
                            }
                        },
                        None => Some(CtfeFlow::Return(CtfeVal::Unit)),
                    };
                }
                _ => return None,
            }
        }
        match &block.tail {
            Some(e) => self.ctfe_expr(e, &mut block_locals, budget - 1),
            None => Some(CtfeFlow::Value(CtfeVal::Unit)),
        }
    }

    fn ctfe_expr(
        &self,
        expr: &Expr,
        locals: &mut BTreeMap<String, CtfeVal>,
        budget: usize,
    ) -> Option<CtfeFlow> {
        if budget == 0 {
            return None;
        }
        match &expr.kind {
            ExprKind::Int(n) => Some(CtfeFlow::Value(CtfeVal::Int(*n as i128))),
            ExprKind::Bool(b) => Some(CtfeFlow::Value(CtfeVal::Bool(*b))),
            ExprKind::Ident(s) => locals.get(s).cloned().map(CtfeFlow::Value),
            ExprKind::Unary { op, expr } => {
                let inner = match self.ctfe_expr(expr, locals, budget - 1)? {
                    CtfeFlow::Return(rv) => return Some(CtfeFlow::Return(rv)),
                    CtfeFlow::Value(v) => v,
                };
                let res = match (op, inner) {
                    (UnOp::Neg, CtfeVal::Int(n)) => CtfeVal::Int(n.checked_neg()?),
                    (UnOp::Not, CtfeVal::Bool(b)) => CtfeVal::Bool(!b),
                    (UnOp::BitNot, CtfeVal::Int(n)) => CtfeVal::Int(!n),
                    _ => return None,
                };
                Some(CtfeFlow::Value(res))
            }
            ExprKind::Binary { op, left, right } => {
                let l = match self.ctfe_expr(left, locals, budget - 1)? {
                    CtfeFlow::Return(rv) => return Some(CtfeFlow::Return(rv)),
                    CtfeFlow::Value(v) => v,
                };
                // Short-circuit logical operators before evaluating RHS (RHS may `return` early!)
                match (op, &l) {
                    (BinOp::And, CtfeVal::Bool(false)) => {
                        return Some(CtfeFlow::Value(CtfeVal::Bool(false)));
                    }
                    (BinOp::Or, CtfeVal::Bool(true)) => {
                        return Some(CtfeFlow::Value(CtfeVal::Bool(true)));
                    }
                    (BinOp::Implies, CtfeVal::Bool(false)) => {
                        return Some(CtfeFlow::Value(CtfeVal::Bool(true)));
                    }
                    _ => {}
                }
                let r = match self.ctfe_expr(right, locals, budget - 1)? {
                    CtfeFlow::Return(rv) => return Some(CtfeFlow::Return(rv)),
                    CtfeFlow::Value(v) => v,
                };
                let res = match (op, l, r) {
                    (BinOp::Add, CtfeVal::Int(a), CtfeVal::Int(b)) => {
                        CtfeVal::Int(a.checked_add(b)?)
                    }
                    (BinOp::Sub, CtfeVal::Int(a), CtfeVal::Int(b)) => {
                        CtfeVal::Int(a.checked_sub(b)?)
                    }
                    (BinOp::Mul, CtfeVal::Int(a), CtfeVal::Int(b)) => {
                        CtfeVal::Int(a.checked_mul(b)?)
                    }
                    (BinOp::Div, CtfeVal::Int(a), CtfeVal::Int(b)) if b != 0 => {
                        CtfeVal::Int(a.checked_div(b)?)
                    }
                    (BinOp::Mod, CtfeVal::Int(a), CtfeVal::Int(b)) if b != 0 => {
                        CtfeVal::Int(a.checked_rem(b)?)
                    }
                    (BinOp::Eq, CtfeVal::Int(a), CtfeVal::Int(b)) => CtfeVal::Bool(a == b),
                    (BinOp::Ne, CtfeVal::Int(a), CtfeVal::Int(b)) => CtfeVal::Bool(a != b),
                    (BinOp::Lt, CtfeVal::Int(a), CtfeVal::Int(b)) => CtfeVal::Bool(a < b),
                    (BinOp::Le, CtfeVal::Int(a), CtfeVal::Int(b)) => CtfeVal::Bool(a <= b),
                    (BinOp::Gt, CtfeVal::Int(a), CtfeVal::Int(b)) => CtfeVal::Bool(a > b),
                    (BinOp::Ge, CtfeVal::Int(a), CtfeVal::Int(b)) => CtfeVal::Bool(a >= b),
                    (BinOp::And, CtfeVal::Bool(a), CtfeVal::Bool(b)) => CtfeVal::Bool(a && b),
                    (BinOp::Or, CtfeVal::Bool(a), CtfeVal::Bool(b)) => CtfeVal::Bool(a || b),
                    (BinOp::Implies, CtfeVal::Bool(a), CtfeVal::Bool(b)) => {
                        CtfeVal::Bool(!a || b)
                    }
                    _ => return None,
                };
                Some(CtfeFlow::Value(res))
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let cv = match self.ctfe_expr(cond, locals, budget - 1)? {
                    CtfeFlow::Return(rv) => return Some(CtfeFlow::Return(rv)),
                    CtfeFlow::Value(v) => v,
                };
                match cv {
                    CtfeVal::Bool(true) => self.ctfe_block(then_block, locals, budget - 1),
                    CtfeVal::Bool(false) => match else_branch {
                        Some(e) => self.ctfe_expr(e, locals, budget - 1),
                        None => Some(CtfeFlow::Value(CtfeVal::Unit)),
                    },
                    _ => None,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let sv = match self.ctfe_expr(scrutinee, locals, budget - 1)? {
                    CtfeFlow::Return(rv) => return Some(CtfeFlow::Return(rv)),
                    CtfeFlow::Value(v) => v,
                };
                for arm in arms {
                    enum PatOutcome {
                        Yes(Option<(String, CtfeVal)>),
                        No,
                        Unknown,
                    }
                    let mut arm_outcome = PatOutcome::No;
                    for p in &arm.patterns {
                        let res = match (p, &sv) {
                            (Pattern::Wildcard(_), _) => PatOutcome::Yes(None),
                            (Pattern::Int(n, _), CtfeVal::Int(v)) => {
                                if (*n as i128) == *v {
                                    PatOutcome::Yes(None)
                                } else {
                                    PatOutcome::No
                                }
                            }
                            (Pattern::Bool(b, _), CtfeVal::Bool(v)) => {
                                if b == v {
                                    PatOutcome::Yes(None)
                                } else {
                                    PatOutcome::No
                                }
                            }
                            (Pattern::Ident(s, _), v) if s == "_" => {
                                let _ = v;
                                PatOutcome::Yes(None)
                            }
                            (Pattern::Ident(s, _), v)
                                if s != "None" && matches!(v, CtfeVal::Int(_) | CtfeVal::Bool(_)) =>
                            {
                                PatOutcome::Yes(Some((s.clone(), v.clone())))
                            }
                            _ => PatOutcome::Unknown,
                        };
                        match res {
                            PatOutcome::Yes(bind) => {
                                arm_outcome = PatOutcome::Yes(bind);
                                break;
                            }
                            PatOutcome::Unknown => {
                                arm_outcome = PatOutcome::Unknown;
                            }
                            PatOutcome::No => {}
                        }
                    }
                    match arm_outcome {
                        PatOutcome::Yes(bind) => {
                            let mut arm_locals = locals.clone();
                            if let Some((bname, bval)) = bind {
                                arm_locals.insert(bname, bval);
                            }
                            if let Some(guard) = &arm.guard {
                                match self.ctfe_expr(guard, &mut arm_locals, budget - 1) {
                                    Some(CtfeFlow::Return(rv)) => {
                                        return Some(CtfeFlow::Return(rv));
                                    }
                                    Some(CtfeFlow::Value(CtfeVal::Bool(true))) => {}
                                    Some(CtfeFlow::Value(CtfeVal::Bool(false))) => continue,
                                    _ => return None,
                                }
                            }
                            return self.ctfe_expr(&arm.body, &mut arm_locals, budget - 1);
                        }
                        // Fail-Closed: NEVER fall through past an arm whose pattern match is unknown!
                        PatOutcome::Unknown => return None,
                        PatOutcome::No => {}
                    }
                }
                None
            }
            ExprKind::Block(blk) => self.ctfe_block(blk, locals, budget - 1),
            ExprKind::Call { callee, args } => {
                if let Some(arg0) = self.distinct_ctor_arg(expr) {
                    return self.ctfe_expr(arg0, locals, budget - 1);
                }
                if let ExprKind::Field { target, field } = &callee.kind {
                    if field == "raw" && args.is_empty() {
                        return self.ctfe_expr(target, locals, budget - 1);
                    }
                    if let Some((assoc_key, fdecl)) = self.resolve_assoc_pure_fn(target, field) {
                        let resolved_args: Vec<CallArg> =
                            match resolve_call_args(&fdecl.params, args, expr.span) {
                                Ok(res) => res.into_iter().map(|r| r.arg).collect(),
                                Err(_) => return None,
                            };
                        let mut vals = Vec::new();
                        for a in &resolved_args {
                            match self.ctfe_expr(&a.value, locals, budget - 1)? {
                                CtfeFlow::Return(rv) => return Some(CtfeFlow::Return(rv)),
                                CtfeFlow::Value(v) => vals.push(v),
                            }
                        }
                        return self
                            .ctfe_call(&assoc_key, &vals, budget - 1)
                            .map(CtfeFlow::Value);
                    }
                }
                if let ExprKind::GenericInst { expr: inner, .. } = &callee.kind {
                    if matches!(&inner.kind, ExprKind::Ident(n) if n == "refine_cast")
                        && args.len() == 1
                    {
                        return self.ctfe_expr(&args[0].value, locals, budget - 1);
                    }
                }
                if let ExprKind::Ident(fname) = &callee.kind {
                    let resolved_args: Vec<CallArg> =
                        if let Some(fdecl) = self.resolve_pure_fn(fname, args, None) {
                            match resolve_call_args(&fdecl.params, args, expr.span) {
                                Ok(res) => res.into_iter().map(|r| r.arg).collect(),
                                Err(_) => return None,
                            }
                        } else {
                            args.clone()
                        };
                    let mut vals = Vec::new();
                    for a in &resolved_args {
                        match self.ctfe_expr(&a.value, locals, budget - 1)? {
                            CtfeFlow::Return(rv) => return Some(CtfeFlow::Return(rv)),
                            CtfeFlow::Value(v) => vals.push(v),
                        }
                    }
                    return self
                        .ctfe_call(fname, &vals, budget - 1)
                        .map(CtfeFlow::Value);
                }
                None
            }
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CtfeFlow {
    Value(CtfeVal),
    Return(CtfeVal),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CtfeVal {
    Int(i128),
    Bool(bool),
    Unit,
}

