use super::*;

impl CheckerCtx {
    pub(super) fn fresh_internal_name(&mut self, stem: &str) -> String {
        loop {
            let cand = format!("{}_{}", stem, self.fn_state.ssa_counter);
            self.fn_state.ssa_counter += 1;
            if self.fn_state.cur_used_idents.insert(cand.clone()) {
                return cand;
            }
        }
    }

    pub(super) fn alloc_val_symbol(&mut self) -> String {
        if self.fn_state.cur_used_idents.contains("__val") {
            self.fresh_internal_name("__val")
        } else {
            "__val".to_string()
        }
    }

    pub(super) fn alpha_rename_body_with_init(
        &mut self,
        body: &Block,
        initial_scope: &BTreeSet<String>,
        init_map: &BTreeMap<String, String>,
        old_map: &BTreeMap<String, String>,
    ) -> Block {
        let mut used_names = initial_scope.clone();
        self.alpha_rename_block(body, init_map, old_map, &mut used_names)
    }

    pub(super) fn alpha_rename_expr_with_init(
        &mut self,
        expr: &Expr,
        initial_scope: &BTreeSet<String>,
        init_map: &BTreeMap<String, String>,
        old_map: &BTreeMap<String, String>,
    ) -> Expr {
        let mut used_names = initial_scope.clone();
        self.alpha_rename_expr(expr, init_map, old_map, &mut used_names)
    }

    pub(super) fn alpha_bind_name(
        &mut self,
        orig: &str,
        local_map: &mut BTreeMap<String, String>,
        used_names: &mut BTreeSet<String>,
    ) -> String {
        if orig == "_" {
            return "_".to_string();
        }
        if used_names.contains(orig) || is_reserved_verifier_local(orig) {
            let safe_stem = orig.replace("__", "_");
            let fresh = self.fresh_internal_name(&format!("__sh_{}", safe_stem));
            used_names.insert(fresh.clone());
            local_map.insert(orig.to_string(), fresh.clone());
            fresh
        } else {
            used_names.insert(orig.to_string());
            self.fn_state.cur_used_idents.insert(orig.to_string());
            local_map.remove(orig);
            orig.to_string()
        }
    }

    pub(super) fn alpha_rename_pattern(
        &mut self,
        pat: &Pattern,
        arm_map: &mut BTreeMap<String, String>,
        arm_bound: &mut BTreeMap<String, String>,
        used_names: &mut BTreeSet<String>,
    ) -> Pattern {
        match pat {
            Pattern::Wildcard(sp) => Pattern::Wildcard(*sp),
            Pattern::Int(n, sp) => Pattern::Int(*n, *sp),
            Pattern::Bool(b, sp) => Pattern::Bool(*b, *sp),
            Pattern::Str(s, sp) => Pattern::Str(s.clone(), *sp),
            Pattern::Ident(s, sp) => {
                if s == "_" || s == "None" || self.defs.enum_variants.contains_key(s) {
                    Pattern::Ident(s.clone(), *sp)
                } else {
                    let mapped = if let Some(existing) = arm_bound.get(s) {
                        existing.clone()
                    } else {
                        let m = self.alpha_bind_name(s, arm_map, used_names);
                        arm_bound.insert(s.clone(), m.clone());
                        m
                    };
                    Pattern::Ident(mapped, *sp)
                }
            }
            Pattern::Variant { name, binding, span } => {
                let new_binding = binding.as_ref().map(|b| {
                    if b == "_" {
                        "_".to_string()
                    } else if let Some(existing) = arm_bound.get(b) {
                        existing.clone()
                    } else {
                        let m = self.alpha_bind_name(b, arm_map, used_names);
                        arm_bound.insert(b.clone(), m.clone());
                        m
                    }
                });
                Pattern::Variant {
                    name: name.clone(),
                    binding: new_binding,
                    span: *span,
                }
            }
            Pattern::VariantMulti { name, patterns, span } => Pattern::VariantMulti {
                name: name.clone(),
                patterns: patterns
                    .iter()
                    .map(|p| self.alpha_rename_pattern(p, arm_map, arm_bound, used_names))
                    .collect(),
                span: *span,
            },
            Pattern::Tuple(patterns, span) => Pattern::Tuple(
                patterns
                    .iter()
                    .map(|p| self.alpha_rename_pattern(p, arm_map, arm_bound, used_names))
                    .collect(),
                *span,
            ),
            Pattern::Record { name, fields, has_rest, span } => Pattern::Record {
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|(fname, p)| (fname.clone(), self.alpha_rename_pattern(p, arm_map, arm_bound, used_names)))
                    .collect(),
                has_rest: *has_rest,
                span: *span,
            },
            Pattern::Range { start, end, inclusive, span } => Pattern::Range {
                start: *start,
                end: *end,
                inclusive: *inclusive,
                span: *span,
            },
            Pattern::Bind { name, pat, span } => {
                let new_name = if name == "_" {
                    "_".to_string()
                } else if let Some(existing) = arm_bound.get(name) {
                    existing.clone()
                } else {
                    let m = self.alpha_bind_name(name, arm_map, used_names);
                    arm_bound.insert(name.clone(), m.clone());
                    m
                };
                Pattern::Bind {
                    name: new_name,
                    pat: Box::new(self.alpha_rename_pattern(pat, arm_map, arm_bound, used_names)),
                    span: *span,
                }
            }
            Pattern::ConstRange { .. } => pat.clone(),
        }
    }

    pub(super) fn alpha_rename_block(
        &mut self,
        blk: &Block,
        env_map: &BTreeMap<String, String>,
        old_map: &BTreeMap<String, String>,
        used_names: &mut BTreeSet<String>,
    ) -> Block {
        let mut local_map = env_map.clone();
        let mut new_stmts = Vec::with_capacity(blk.stmts.len());
        for stmt in &blk.stmts {
            let ns = match stmt {
                Stmt::Let {
                    name,
                    ty,
                    value,
                    is_mut,
                    span,
                } => {
                    // Rewrite RHS in OUTER lexical scope BEFORE binding `name`!
                    let new_val = self.alpha_rename_expr(value, &local_map, old_map, used_names);
                    let new_name = self.alpha_bind_name(name, &mut local_map, used_names);
                    Stmt::Let {
                        name: new_name,
                        ty: ty.clone(),
                        value: new_val,
                        is_mut: *is_mut,
                        span: *span,
                    }
                }
                Stmt::LetTuple {
                    names,
                    ty,
                    value,
                    is_mut,
                    span,
                } => {
                    let new_val = self.alpha_rename_expr(value, &local_map, old_map, used_names);
                    let new_names = names
                        .iter()
                        .map(|n| self.alpha_bind_name(n, &mut local_map, used_names))
                        .collect();
                    Stmt::LetTuple {
                        names: new_names,
                        ty: ty.clone(),
                        value: new_val,
                        is_mut: *is_mut,
                        span: *span,
                    }
                }
                Stmt::LetRecord {
                    ty,
                    fields,
                    has_rest,
                    value,
                    is_mut,
                    span,
                } => {
                    let new_val = self.alpha_rename_expr(value, &local_map, old_map, used_names);
                    let new_fields = fields
                        .iter()
                        .map(|(f, b, fsp)| {
                            (
                                f.clone(),
                                self.alpha_bind_name(b, &mut local_map, used_names),
                                *fsp,
                            )
                        })
                        .collect();
                    Stmt::LetRecord {
                        ty: ty.clone(),
                        fields: new_fields,
                        has_rest: *has_rest,
                        value: new_val,
                        is_mut: *is_mut,
                        span: *span,
                    }
                }
                Stmt::Assign {
                    id,
                    target,
                    op,
                    value,
                    span,
                } => Stmt::Assign {
                    id: *id,
                    target: self.alpha_rename_expr(target, &local_map, old_map, used_names),
                    op: *op,
                    value: self.alpha_rename_expr(value, &local_map, old_map, used_names),
                    span: *span,
                },
                Stmt::Return { value, span } => Stmt::Return {
                    value: value
                        .as_ref()
                        .map(|e| self.alpha_rename_expr(e, &local_map, old_map, used_names)),
                    span: *span,
                },
                Stmt::Assert { cond, proof, span } => Stmt::Assert {
                    cond: self.alpha_rename_expr(cond, &local_map, old_map, used_names),
                    proof: proof
                        .as_ref()
                        .map(|b| self.alpha_rename_block(b, &local_map, old_map, used_names)),
                    span: *span,
                },
                Stmt::Phase { target, body, span } => {
                    let new_target = local_map
                        .get(target)
                        .cloned()
                        .unwrap_or_else(|| target.clone());
                    Stmt::Phase {
                        target: new_target,
                        body: self.alpha_rename_block(body, &local_map, old_map, used_names),
                        span: *span,
                    }
                }
                Stmt::While {
                    label,
                    cond,
                    invariants,
                    decreases,
                    body,
                    span,
                } => Stmt::While {
                    label: label.clone(),
                    cond: self.alpha_rename_expr(cond, &local_map, old_map, used_names),
                    invariants: invariants
                        .iter()
                        .map(|e| self.alpha_rename_expr(e, &local_map, old_map, used_names))
                        .collect(),
                    decreases: decreases
                        .as_deref()
                        .map(|e| Box::new(self.alpha_rename_expr(e, &local_map, old_map, used_names))),
                    body: self.alpha_rename_block(body, &local_map, old_map, used_names),
                    span: *span,
                },
                Stmt::For {
                    label,
                    binding,
                    iter,
                    step,
                    invariants,
                    decreases,
                    body,
                    span,
                } => {
                    let new_iter = self.alpha_rename_expr(iter, &local_map, old_map, used_names);
                    let new_step = step.as_deref().map(|e| {
                        Box::new(self.alpha_rename_expr(e, &local_map, old_map, used_names))
                    });
                    let mut body_map = local_map.clone();
                    let new_binding = match binding {
                        ForBinding::Ident(v) => {
                            ForBinding::Ident(self.alpha_bind_name(v, &mut body_map, used_names))
                        }
                        ForBinding::Tuple(vs) => ForBinding::Tuple(
                            vs.iter()
                                .map(|v| self.alpha_bind_name(v, &mut body_map, used_names))
                                .collect(),
                        ),
                    };
                    let new_invariants = invariants
                        .iter()
                        .map(|e| self.alpha_rename_expr(e, &body_map, old_map, used_names))
                        .collect();
                    let new_decreases = decreases
                        .as_deref()
                        .map(|e| Box::new(self.alpha_rename_expr(e, &body_map, old_map, used_names)));
                    Stmt::For {
                        label: label.clone(),
                        binding: new_binding,
                        iter: new_iter,
                        step: new_step,
                        invariants: new_invariants,
                        decreases: new_decreases,
                        body: self.alpha_rename_block(body, &body_map, old_map, used_names),
                        span: *span,
                    }
                }
                Stmt::Break { label, value, span } => Stmt::Break {
                    label: label.clone(),
                    value: value.as_deref().map(|e| Box::new(self.alpha_rename_expr(e, &local_map, old_map, used_names))),
                    span: *span,
                },
                Stmt::Continue { label, span } => Stmt::Continue {
                    label: label.clone(),
                    span: *span,
                },
                Stmt::Defer { body, span } => Stmt::Defer {
                    body: self.alpha_rename_block(body, &local_map, old_map, used_names),
                    span: *span,
                },
                Stmt::Ghost { body, proof_steps, span } => Stmt::Ghost {
                    body: self.alpha_rename_block(body, &local_map, old_map, used_names),
                    proof_steps: proof_steps.clone(),
                    span: *span,
                },
                Stmt::Expr { expr, is_discard, span } => Stmt::Expr {
                    expr: self.alpha_rename_expr(expr, &local_map, old_map, used_names),
                    is_discard: *is_discard,
                    span: *span,
                },
            };
            new_stmts.push(ns);
        }
        let new_tail = blk
            .tail
            .as_deref()
            .map(|e| Box::new(self.alpha_rename_expr(e, &local_map, old_map, used_names)));
        Block {
            stmts: new_stmts,
            tail: new_tail,
            span: blk.span,
        }
    }

    pub(super) fn alpha_rename_expr(
        &mut self,
        expr: &Expr,
        env_map: &BTreeMap<String, String>,
        old_map: &BTreeMap<String, String>,
        used_names: &mut BTreeSet<String>,
    ) -> Expr {
        let kind = match &expr.kind {
            ExprKind::Int(n) => ExprKind::Int(*n),
            ExprKind::Float(x) => ExprKind::Float(*x),
            ExprKind::Bool(b) => ExprKind::Bool(*b),
            ExprKind::Str(s) => ExprKind::Str(s.clone()),
            ExprKind::CStr(b) => ExprKind::CStr(b.clone()),
            ExprKind::ByteStr(b) => ExprKind::ByteStr(b.clone()),
            ExprKind::UnitValue { value, unit } => ExprKind::UnitValue {
                value: *value,
                unit: unit.clone(),
            },
            ExprKind::Ident(s) => {
                if let Some(mapped) = env_map.get(s) {
                    ExprKind::Ident(mapped.clone())
                } else {
                    ExprKind::Ident(s.clone())
                }
            }
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(self.alpha_rename_expr(left, env_map, old_map, used_names)),
                right: Box::new(self.alpha_rename_expr(right, env_map, old_map, used_names)),
            },
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(self.alpha_rename_expr(inner, env_map, old_map, used_names)),
            },
            ExprKind::Call { callee, args } => ExprKind::Call {
                callee: Box::new(self.alpha_rename_expr(callee, env_map, old_map, used_names)),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: self.alpha_rename_expr(&a.value, env_map, old_map, used_names),
                    })
                    .collect(),
            },
            ExprKind::GenericInst { expr: inner, type_args } => ExprKind::GenericInst {
                expr: Box::new(self.alpha_rename_expr(inner, env_map, old_map, used_names)),
                type_args: type_args.clone(),
            },
            ExprKind::Field { target, field } => ExprKind::Field {
                target: Box::new(self.alpha_rename_expr(target, env_map, old_map, used_names)),
                field: field.clone(),
            },
            ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
                target: Box::new(self.alpha_rename_expr(target, env_map, old_map, used_names)),
                index: *index,
            },
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(self.alpha_rename_expr(target, env_map, old_map, used_names)),
                index: Box::new(self.alpha_rename_expr(index, env_map, old_map, used_names)),
            },
            ExprKind::Try(inner) => {
                ExprKind::Try(Box::new(self.alpha_rename_expr(inner, env_map, old_map, used_names)))
            }
            ExprKind::Range { start, end } => ExprKind::Range {
                start: Box::new(self.alpha_rename_expr(start, env_map, old_map, used_names)),
                end: Box::new(self.alpha_rename_expr(end, env_map, old_map, used_names)),
            },
            ExprKind::Lambda {
                params,
                ret_ty,
                body,
            } => {
                let mut lam_map = env_map.clone();
                let new_params = params
                    .iter()
                    .map(|p| LambdaParam {
                        is_inout: p.is_inout,
                        name: self.alpha_bind_name(&p.name, &mut lam_map, used_names),
                        ty: p.ty.clone(),
                        span: p.span,
                    })
                    .collect();
                ExprKind::Lambda {
                    params: new_params,
                    ret_ty: ret_ty.clone(),
                    body: Box::new(self.alpha_rename_expr(body, &lam_map, old_map, used_names)),
                }
            }
            ExprKind::RecordLit {
                name,
                version,
                fields,
            } => ExprKind::RecordLit {
                name: name.clone(),
                version: version.clone(),
                fields: fields
                    .iter()
                    .map(|(fnm, fexpr)| {
                        (
                            fnm.clone(),
                            self.alpha_rename_expr(fexpr, env_map, old_map, used_names),
                        )
                    })
                    .collect(),
            },
            ExprKind::RecordUpdate {
                name,
                version,
                base,
                fields,
            } => ExprKind::RecordUpdate {
                name: name.clone(),
                version: version.clone(),
                base: Box::new(self.alpha_rename_expr(base, env_map, old_map, used_names)),
                fields: fields
                    .iter()
                    .map(|(fnm, fexpr)| {
                        (
                            fnm.clone(),
                            self.alpha_rename_expr(fexpr, env_map, old_map, used_names),
                        )
                    })
                    .collect(),
            },
            ExprKind::Tuple(elems) => ExprKind::Tuple(
                elems
                    .iter()
                    .map(|e| self.alpha_rename_expr(e, env_map, old_map, used_names))
                    .collect(),
            ),
            ExprKind::List(elems) => ExprKind::List(
                elems
                    .iter()
                    .map(|e| self.alpha_rename_expr(e, env_map, old_map, used_names))
                    .collect(),
            ),
            ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
                value: Box::new(self.alpha_rename_expr(value, env_map, old_map, used_names)),
                len: *len,
            },
            ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
                expr: Box::new(self.alpha_rename_expr(inner, env_map, old_map, used_names)),
                ty: ty.clone(),
                mode: *mode,
            },
            ExprKind::TryCast { expr: inner, ty, returns_option } => ExprKind::TryCast {
                expr: Box::new(self.alpha_rename_expr(inner, env_map, old_map, used_names)),
                ty: ty.clone(),
                returns_option: *returns_option,
            },
            ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
                scrutinee: Box::new(self.alpha_rename_expr(scrutinee, env_map, old_map, used_names)),
                patterns: patterns.clone(),
            },
            ExprKind::Unsafe(b) => {
                ExprKind::Unsafe(self.alpha_rename_block(b, env_map, old_map, used_names))
            }
            ExprKind::Wrapping(b) => {
                ExprKind::Wrapping(self.alpha_rename_block(b, env_map, old_map, used_names))
            }
            ExprKind::Comptime(b) => {
                ExprKind::Comptime(self.alpha_rename_block(b, env_map, old_map, used_names))
            }
            ExprKind::ComptimeIf {
                cond,
                then_block,
                else_branch,
            } => ExprKind::ComptimeIf {
                cond: Box::new(self.alpha_rename_expr(cond, env_map, old_map, used_names)),
                then_block: self.alpha_rename_block(then_block, env_map, old_map, used_names),
                else_branch: else_branch
                    .as_deref()
                    .map(|e| Box::new(self.alpha_rename_expr(e, env_map, old_map, used_names))),
            },
            ExprKind::ComptimeFor {
                binding,
                iter,
                body,
            } => {
                let new_iter = Box::new(self.alpha_rename_expr(iter, env_map, old_map, used_names));
                let mut body_map = env_map.clone();
                let new_binding = self.alpha_bind_name(binding, &mut body_map, used_names);
                ExprKind::ComptimeFor {
                    binding: new_binding,
                    iter: new_iter,
                    body: self.alpha_rename_block(body, &body_map, old_map, used_names),
                }
            }
            ExprKind::MacroCall { name, args } => ExprKind::MacroCall {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|e| self.alpha_rename_expr(e, env_map, old_map, used_names))
                    .collect(),
            },
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => ExprKind::If {
                cond: Box::new(self.alpha_rename_expr(cond, env_map, old_map, used_names)),
                then_block: self.alpha_rename_block(then_block, env_map, old_map, used_names),
                else_branch: else_branch
                    .as_deref()
                    .map(|e| Box::new(self.alpha_rename_expr(e, env_map, old_map, used_names))),
            },
            ExprKind::Match { scrutinee, arms } => ExprKind::Match {
                scrutinee: Box::new(self.alpha_rename_expr(scrutinee, env_map, old_map, used_names)),
                arms: arms
                    .iter()
                    .map(|arm| {
                        let mut arm_map = env_map.clone();
                        let mut arm_bound = BTreeMap::new();
                        let new_pats = arm
                            .patterns
                            .iter()
                            .map(|p| {
                                self.alpha_rename_pattern(
                                    p,
                                    &mut arm_map,
                                    &mut arm_bound,
                                    used_names,
                                )
                            })
                            .collect();
                        MatchArm {
                            patterns: new_pats,
                            guard: arm
                                .guard
                                .as_ref()
                                .map(|g| self.alpha_rename_expr(g, &arm_map, old_map, used_names)),
                            body: self.alpha_rename_expr(&arm.body, &arm_map, old_map, used_names),
                            span: arm.span,
                        }
                    })
                    .collect(),
            },
            ExprKind::Block(b) => {
                ExprKind::Block(self.alpha_rename_block(b, env_map, old_map, used_names))
            }
            ExprKind::Await(inner) => {
                ExprKind::Await(Box::new(self.alpha_rename_expr(inner, env_map, old_map, used_names)))
            }
            // `old(...)` always refers to function entry parameters (using entry `old_map`,
            // NEVER inner shadowed local bindings in `env_map`)!
            ExprKind::Old(inner) => {
                if old_map.is_empty() {
                    ExprKind::Old(inner.clone())
                } else {
                    ExprKind::Old(Box::new(
                        self.alpha_rename_expr(inner, old_map, old_map, used_names),
                    ))
                }
            }
            ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                triggers,
                lo,
                hi,
                body,
            } => {
                let new_lo = Box::new(self.alpha_rename_expr(lo, env_map, old_map, used_names));
                let new_hi = Box::new(self.alpha_rename_expr(hi, env_map, old_map, used_names));
                let mut q_map = env_map.clone();
                let new_var = self.alpha_bind_name(var, &mut q_map, used_names);
                let new_triggers = triggers
                    .iter()
                    .map(|t| self.alpha_rename_expr(t, &q_map, old_map, used_names))
                    .collect();
                ExprKind::Quantifier {
                    is_forall: *is_forall,
                    var: new_var,
                    var_ty: var_ty.clone(),
                    triggers: new_triggers,
                    lo: new_lo,
                    hi: new_hi,
                    body: Box::new(self.alpha_rename_expr(body, &q_map, old_map, used_names)),
                }
            }
            ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {
                expr.kind.clone()
            }
        };
        Expr {
            kind,
            span: expr.span,
            id: expr.id,
        }
    }

}
