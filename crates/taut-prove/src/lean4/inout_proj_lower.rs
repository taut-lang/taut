//! Sequential Single-`inout` State-Transition Body Lowering (`D-78` Phase 3A.3).
//!
//! Lowers eligible sequential single-`inout` function/method bodies into pure Lean 4
//! functional state-transition expressions of type `S × R` using `{ self with f := v }`
//! structure updates and `++ [v]` list appends.

use super::deps::CallDepCtx;
use super::inout_proj::{
    InoutRejectReason, InoutStateKind, block_always_returns, block_has_return, collect_pat_idents,
    expr_always_returns, expr_has_return, extract_inout_list_push, pat_binds_name,
    validate_pure_value_expr,
};
use super::{
    LeanRenderCtx, render_lean_expr_with_ctx, render_lean_pattern_with_ctx, sanitize_lean_ident,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

pub(super) struct InoutLowerCtx<'a> {
    pub(super) state_raw_name: &'a str,
    pub(super) state_lean: String,
    pub(super) state_kind: &'a InoutStateKind<'a>,
    pub(super) render_ctx: &'a LeanRenderCtx<'a>,
    pub(super) dctx: &'a CallDepCtx<'a>,
    pub(super) fn_index: &'a BTreeMap<String, usize>,
    pub(super) can_emit_def: &'a [bool],
    pub(super) fn_key: &'a str,
    pub(super) fn_raw_name: &'a str,
    pub(super) is_unit_ret: bool,
    pub(super) whole_state_assigned: bool,
    pub(super) mutated_fields: BTreeSet<String>,
    pub(super) used_pure_callees: BTreeSet<String>,
    pub(super) branch_budget: usize,
    pub(super) tmp_counter: usize,
}

impl<'a> InoutLowerCtx<'a> {
    fn check_val(
        &mut self,
        expr: &Expr,
        locals: &BTreeSet<String>,
    ) -> Result<(), InoutRejectReason> {
        validate_pure_value_expr(
            expr,
            self.dctx,
            locals,
            self.fn_index,
            self.can_emit_def,
            self.fn_key,
            self.fn_raw_name,
            &mut self.used_pure_callees,
        )
    }

    fn lower_assign_update(
        &mut self,
        target: &Expr,
        op: AssignOp,
        value: &Expr,
        locals: &BTreeSet<String>,
    ) -> Result<String, InoutRejectReason> {
        self.check_val(value, locals)?;
        let val_s = render_lean_expr_with_ctx(value, false, self.render_ctx);
        let apply_op = |lhs: &str| -> Result<String, InoutRejectReason> {
            match op {
                AssignOp::Set => Ok(val_s.clone()),
                AssignOp::AddSet => Ok(format!("({} + {})", lhs, val_s)),
                AssignOp::SubSet => Ok(format!("({} - {})", lhs, val_s)),
                AssignOp::MulSet => Ok(format!("({} * {})", lhs, val_s)),
                other => Err(InoutRejectReason::UnsupportedStmt(format!(
                    "compound assign {:?}",
                    other
                ))),
            }
        };
        match &target.kind {
            ExprKind::Ident(v) if v == self.state_raw_name => {
                self.whole_state_assigned = true;
                let rhs = apply_op(&self.state_lean)?;
                Ok(format!("let {} := {};", self.state_lean, rhs))
            }
            ExprKind::Field { target: obj, field }
                if matches!(&obj.kind, ExprKind::Ident(v) if v == self.state_raw_name) =>
            {
                let InoutStateKind::Record { field_names, .. } = self.state_kind else {
                    return Err(InoutRejectReason::UnsupportedStmt(format!(
                        "field assign `.{}` on non-record state",
                        field
                    )));
                };
                if !field_names.contains(field) {
                    return Err(InoutRejectReason::UnsupportedStmt(format!(
                        "unknown record field `.{}`",
                        field
                    )));
                }
                self.mutated_fields.insert(field.clone());
                let fl = sanitize_lean_ident(field);
                let cur_lhs = format!("{}.{}", self.state_lean, fl);
                let rhs = apply_op(&cur_lhs)?;
                Ok(format!(
                    "let {} := {{ {} with {} := {} }};",
                    self.state_lean, self.state_lean, fl, rhs
                ))
            }
            ExprKind::Index { target: obj, index }
                if matches!(&obj.kind, ExprKind::Ident(v) if v == self.state_raw_name) =>
            {
                let InoutStateKind::List { .. } = self.state_kind else {
                    return Err(InoutRejectReason::UnsupportedStmt(
                        "index assign on non-list `inout` state".into(),
                    ));
                };
                self.check_val(index, locals)?;
                let idx_s = render_lean_expr_with_ctx(index, false, self.render_ctx);
                let cur_elem = format!("(tautIdx {} {})", self.state_lean, idx_s);
                let rhs = apply_op(&cur_elem)?;
                Ok(format!(
                    "let {} := (tautSet {} {} {});",
                    self.state_lean, self.state_lean, idx_s, rhs
                ))
            }
            _ => Err(InoutRejectReason::UnsupportedStmt(
                "assignment outside single `inout` parameter or its direct fields".into(),
            )),
        }
    }

    /// Lowers a return-free mutation block into a pure Lean 4 expression of type `S`
    /// returning the updated state variable `self.state_lean`.
    fn lower_state_only_block(
        &mut self,
        blk: &Block,
        locals: &BTreeSet<String>,
    ) -> Result<String, InoutRejectReason> {
        let mut cur_locals = locals.clone();
        let mut lets = self.lower_state_only_stmts_vec(&blk.stmts, &mut cur_locals)?;
        if let Some(tail) = blk.tail.as_deref() {
            if let Some((list_fld, push_val)) =
                extract_inout_list_push(tail, self.state_raw_name, self.state_kind)
            {
                self.check_val(push_val, &cur_locals)?;
                let pv = render_lean_expr_with_ctx(push_val, false, self.render_ctx);
                if let Some(fld) = list_fld {
                    self.mutated_fields.insert(fld.to_string());
                    let fl = sanitize_lean_ident(fld);
                    lets.push(format!(
                        "let {} := {{ {} with {} := ({}.{} ++ [{}]) }};",
                        self.state_lean, self.state_lean, fl, self.state_lean, fl, pv
                    ));
                } else {
                    lets.push(format!(
                        "let {} := ({} ++ [{}]);",
                        self.state_lean, self.state_lean, pv
                    ));
                }
            } else if matches!(&tail.kind, ExprKind::Tuple(es) if es.is_empty()) {
                // Unit `()` tail is a pure no-op.
            } else if matches!(
                &tail.kind,
                ExprKind::Block(_) | ExprKind::If { .. } | ExprKind::Match { .. }
            ) {
                let sub = self.lower_state_only_expr(tail, &cur_locals)?;
                lets.push(format!("let {} := {};", self.state_lean, sub));
            } else {
                return Err(InoutRejectReason::UnsupportedStmt(
                    "non-unit tail expression in statement-position branch".into(),
                ));
            }
        }
        if lets.is_empty() {
            Ok(self.state_lean.clone())
        } else {
            Ok(format!("({} {})", lets.join(" "), self.state_lean))
        }
    }

    fn lower_state_only_expr(
        &mut self,
        expr: &Expr,
        locals: &BTreeSet<String>,
    ) -> Result<String, InoutRejectReason> {
        if let Some((list_fld, push_val)) =
            extract_inout_list_push(expr, self.state_raw_name, self.state_kind)
        {
            self.check_val(push_val, locals)?;
            let pv = render_lean_expr_with_ctx(push_val, false, self.render_ctx);
            if let Some(fld) = list_fld {
                self.mutated_fields.insert(fld.to_string());
                let fl = sanitize_lean_ident(fld);
                return Ok(format!(
                    "{{ {} with {} := ({}.{} ++ [{}]) }}",
                    self.state_lean, fl, self.state_lean, fl, pv
                ));
            } else {
                return Ok(format!("({} ++ [{}])", self.state_lean, pv));
            }
        }
        match &expr.kind {
            ExprKind::Tuple(es) if es.is_empty() => Ok(self.state_lean.clone()),
            ExprKind::Block(b) => self.lower_state_only_block(b, locals),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.check_val(cond, locals)?;
                let c_s = render_lean_expr_with_ctx(cond, true, self.render_ctx);
                let t_s = self.lower_state_only_block(then_block, locals)?;
                let e_s = match else_branch.as_deref() {
                    Some(eb) => self.lower_state_only_expr(eb, locals)?,
                    None => self.state_lean.clone(),
                };
                Ok(format!("(if {} then {} else {})", c_s, t_s, e_s))
            }
            ExprKind::Match { scrutinee, arms } => {
                self.check_val(scrutinee, locals)?;
                if arms.is_empty() {
                    return Err(InoutRejectReason::UnsupportedExpr("empty match".into()));
                }
                let sc_s = render_lean_expr_with_ctx(scrutinee, false, self.render_ctx);
                let mut rendered = Vec::with_capacity(arms.len());
                for arm in arms {
                    if arm.guard.is_some() || arm.patterns.len() != 1 {
                        return Err(InoutRejectReason::UnsupportedExpr(
                            "match arm guard or multi-pattern".into(),
                        ));
                    }
                    let pat = &arm.patterns[0];
                    if pat_binds_name(pat, self.state_raw_name) {
                        return Err(InoutRejectReason::UnsupportedStmt(
                            "pattern shadows `inout` state parameter".into(),
                        ));
                    }
                    let mut arm_locals = locals.clone();
                    let mut bound = Vec::new();
                    collect_pat_idents(pat, &mut bound);
                    arm_locals.extend(bound);
                    let pat_s = render_lean_pattern_with_ctx(pat, scrutinee, arms, self.render_ctx);
                    let body_s = self.lower_state_only_expr(&arm.body, &arm_locals)?;
                    rendered.push(format!("| {} => {}", pat_s, body_s));
                }
                Ok(format!("(match {} with {})", sc_s, rendered.join(" ")))
            }
            _ => Err(InoutRejectReason::UnsupportedStmt(
                "unsupported branch expression in state-only block".into(),
            )),
        }
    }

    fn lower_state_only_stmts_vec(
        &mut self,
        stmts: &[Stmt],
        cur_locals: &mut BTreeSet<String>,
    ) -> Result<Vec<String>, InoutRejectReason> {
        let mut lets: Vec<String> = Vec::new();
        for st in stmts {
            match st {
                Stmt::Ghost { .. } | Stmt::Assert { .. } => {}
                Stmt::Let {
                    name,
                    value,
                    is_mut: false,
                    ..
                } => {
                    if name == self.state_raw_name {
                        return Err(InoutRejectReason::UnsupportedStmt(
                            "local binding shadows `inout` state parameter".into(),
                        ));
                    }
                    self.check_val(value, cur_locals)?;
                    lets.push(format!(
                        "let {} := {};",
                        sanitize_lean_ident(name),
                        render_lean_expr_with_ctx(value, false, self.render_ctx)
                    ));
                    if name != "_" {
                        cur_locals.insert(name.clone());
                    }
                }
                Stmt::Assign {
                    target, op, value, ..
                } => {
                    lets.push(self.lower_assign_update(target, *op, value, cur_locals)?);
                }
                Stmt::Expr { expr, .. } => {
                    if let Some((list_fld, push_val)) =
                        extract_inout_list_push(expr, self.state_raw_name, self.state_kind)
                    {
                        self.check_val(push_val, cur_locals)?;
                        let pv = render_lean_expr_with_ctx(push_val, false, self.render_ctx);
                        if let Some(fld) = list_fld {
                            self.mutated_fields.insert(fld.to_string());
                            let fl = sanitize_lean_ident(fld);
                            lets.push(format!(
                                "let {} := {{ {} with {} := ({}.{} ++ [{}]) }};",
                                self.state_lean, self.state_lean, fl, self.state_lean, fl, pv
                            ));
                        } else {
                            lets.push(format!(
                                "let {} := ({} ++ [{}]);",
                                self.state_lean, self.state_lean, pv
                            ));
                        }
                    } else {
                        let sub = self.lower_state_only_expr(expr, cur_locals)?;
                        lets.push(format!("let {} := {};", self.state_lean, sub));
                    }
                }
                _ => {
                    return Err(InoutRejectReason::UnsupportedStmt(
                        "unsupported statement in branch".into(),
                    ));
                }
            }
        }
        Ok(lets)
    }

    /// Lowers a statement slice + optional tail + optional fallthrough continuation into a Lean 4
    /// expression of type `S × R`.
    pub(super) fn lower_slice(
        &mut self,
        stmts: &[Stmt],
        tail: Option<&Expr>,
        cont: Option<(&[Stmt], Option<&Expr>)>,
        locals: &BTreeSet<String>,
    ) -> Result<String, InoutRejectReason> {
        let Some((first, rest)) = stmts.split_first() else {
            if let Some(t) = tail {
                if cont.is_some() {
                    return Err(InoutRejectReason::UnsupportedStmt(
                        "value tail inside non-terminal branch".into(),
                    ));
                }
                return self.lower_tail_expr(t, locals);
            }
            if let Some((c_stmts, c_tail)) = cont {
                return self.lower_slice(c_stmts, c_tail, None, locals);
            }
            if !self.is_unit_ret {
                return Err(InoutRejectReason::UnsupportedStmt(
                    "missing return value on non-Unit fallthrough".into(),
                ));
            }
            return Ok(format!("({}, ())", self.state_lean));
        };

        match first {
            Stmt::Ghost { .. } | Stmt::Assert { .. } => {
                self.lower_slice(rest, tail, cont, locals)
            }
            Stmt::Let {
                name,
                value,
                is_mut: false,
                ..
            } => {
                if name == self.state_raw_name {
                    return Err(InoutRejectReason::UnsupportedStmt(
                        "local binding shadows `inout` state parameter".into(),
                    ));
                }
                self.check_val(value, locals)?;
                let mut next_locals = locals.clone();
                if name != "_" {
                    next_locals.insert(name.clone());
                }
                let v_s = render_lean_expr_with_ctx(value, false, self.render_ctx);
                let rest_s = self.lower_slice(rest, tail, cont, &next_locals)?;
                Ok(format!(
                    "(let {} := {}; {})",
                    sanitize_lean_ident(name),
                    v_s,
                    rest_s
                ))
            }
            Stmt::LetTuple {
                names,
                value,
                is_mut: false,
                ..
            } => {
                self.check_val(value, locals)?;
                let mut next_locals = locals.clone();
                let tid = self.tmp_counter;
                self.tmp_counter += 1;
                let tmp = format!("__taut_tup_{}", tid);
                let mut binds = vec![format!(
                    "let {} := {};",
                    tmp,
                    render_lean_expr_with_ctx(value, false, self.render_ctx)
                )];
                for (idx, nm) in names.iter().enumerate() {
                    if nm == self.state_raw_name {
                        return Err(InoutRejectReason::UnsupportedStmt(
                            "tuple binding shadows `inout` state parameter".into(),
                        ));
                    }
                    if nm != "_" {
                        next_locals.insert(nm.clone());
                        binds.push(format!(
                            "let {} := ({}.{});",
                            sanitize_lean_ident(nm),
                            tmp,
                            idx + 1
                        ));
                    }
                }
                let rest_s = self.lower_slice(rest, tail, cont, &next_locals)?;
                Ok(format!("({} {})", binds.join(" "), rest_s))
            }
            Stmt::LetRecord {
                fields,
                value,
                is_mut: false,
                ..
            } => {
                self.check_val(value, locals)?;
                let mut next_locals = locals.clone();
                let tid = self.tmp_counter;
                self.tmp_counter += 1;
                let tmp = format!("__taut_rec_{}", tid);
                let mut binds = vec![format!(
                    "let {} := {};",
                    tmp,
                    render_lean_expr_with_ctx(value, false, self.render_ctx)
                )];
                for (fname, bname, _) in fields {
                    if bname == self.state_raw_name {
                        return Err(InoutRejectReason::UnsupportedStmt(
                            "record binding shadows `inout` state parameter".into(),
                        ));
                    }
                    if bname != "_" {
                        next_locals.insert(bname.clone());
                        binds.push(format!(
                            "let {} := ({}.{});",
                            sanitize_lean_ident(bname),
                            tmp,
                            sanitize_lean_ident(fname)
                        ));
                    }
                }
                let rest_s = self.lower_slice(rest, tail, cont, &next_locals)?;
                Ok(format!("({} {})", binds.join(" "), rest_s))
            }
            Stmt::Return { value, .. } => match value {
                Some(v) => {
                    self.check_val(v, locals)?;
                    let v_s = render_lean_expr_with_ctx(v, false, self.render_ctx);
                    Ok(format!("({}, {})", self.state_lean, v_s))
                }
                None => Ok(format!("({}, ())", self.state_lean)),
            },
            Stmt::Assign {
                target, op, value, ..
            } => {
                let upd = self.lower_assign_update(target, *op, value, locals)?;
                let rest_s = self.lower_slice(rest, tail, cont, locals)?;
                Ok(format!("({} {})", upd, rest_s))
            }
            Stmt::Expr { expr, .. } => {
                if let Some((list_fld, push_val)) =
                    extract_inout_list_push(expr, self.state_raw_name, self.state_kind)
                {
                    self.check_val(push_val, locals)?;
                    let pv = render_lean_expr_with_ctx(push_val, false, self.render_ctx);
                    let rest_s = self.lower_slice(rest, tail, cont, locals)?;
                    if let Some(fld) = list_fld {
                        self.mutated_fields.insert(fld.to_string());
                        let fl = sanitize_lean_ident(fld);
                        return Ok(format!(
                            "(let {} := {{ {} with {} := ({}.{} ++ [{}]) }}; {})",
                            self.state_lean, self.state_lean, fl, self.state_lean, fl, pv, rest_s
                        ));
                    } else {
                        return Ok(format!(
                            "(let {} := ({} ++ [{}]); {})",
                            self.state_lean, self.state_lean, pv, rest_s
                        ));
                    }
                }
                match &expr.kind {
                    ExprKind::Block(inner_b) => {
                        if !block_has_return(inner_b) && (!rest.is_empty() || tail.is_some() || cont.is_some()) {
                            let st_upd = self.lower_state_only_block(inner_b, locals)?;
                            let rest_s = self.lower_slice(rest, tail, cont, locals)?;
                            return Ok(format!("(let {} := {}; {})", self.state_lean, st_upd, rest_s));
                        }
                        if !rest.is_empty() || tail.is_some() {
                            if cont.is_some() {
                                return Err(InoutRejectReason::BranchBudgetExceeded);
                            }
                            return self.lower_slice(
                                &inner_b.stmts,
                                inner_b.tail.as_deref(),
                                Some((rest, tail)),
                                locals,
                            );
                        }
                        self.lower_slice(&inner_b.stmts, inner_b.tail.as_deref(), cont, locals)
                    }
                    ExprKind::If {
                        cond,
                        then_block,
                        else_branch,
                    } => {
                        self.check_val(cond, locals)?;
                        let c_s = render_lean_expr_with_ctx(cond, true, self.render_ctx);
                        let has_after = !rest.is_empty() || tail.is_some() || cont.is_some();
                        let then_has_ret = block_has_return(then_block);
                        let else_has_ret = else_branch.as_deref().is_some_and(expr_has_return);
                        // Fast path: return-free state-update branch followed by more code ->
                        // single `let self := if c then ... else ...; rest` with ZERO duplication!
                        if !then_has_ret && !else_has_ret && has_after {
                            let t_st = self.lower_state_only_block(then_block, locals)?;
                            let e_st = match else_branch.as_deref() {
                                Some(eb) => self.lower_state_only_expr(eb, locals)?,
                                None => self.state_lean.clone(),
                            };
                            let rest_s = self.lower_slice(rest, tail, cont, locals)?;
                            return Ok(format!(
                                "(let {} := (if {} then {} else {}); {})",
                                self.state_lean, c_s, t_st, e_st, rest_s
                            ));
                        }
                        // Early-return / terminal branching path:
                        let next_cont = if !rest.is_empty() || tail.is_some() {
                            if cont.is_some() {
                                return Err(InoutRejectReason::BranchBudgetExceeded);
                            }
                            Some((rest, tail))
                        } else {
                            cont
                        };
                        let then_needs_cont = !block_always_returns(then_block);
                        let else_needs_cont = else_branch
                            .as_deref()
                            .is_none_or(|eb| !expr_always_returns(eb));
                        if next_cont.is_some() && then_needs_cont && else_needs_cont {
                            if self.branch_budget == 0 {
                                return Err(InoutRejectReason::BranchBudgetExceeded);
                            }
                            self.branch_budget -= 1;
                        }
                        let t_s = self.lower_slice(
                            &then_block.stmts,
                            then_block.tail.as_deref(),
                            if then_needs_cont { next_cont } else { None },
                            locals,
                        )?;
                        let e_s = match else_branch.as_deref() {
                            Some(eb) => self.lower_branch_expr(
                                eb,
                                if else_needs_cont { next_cont } else { None },
                                locals,
                            )?,
                            None => self.lower_slice(rest, tail, cont, locals)?,
                        };
                        Ok(format!("(if {} then {} else {})", c_s, t_s, e_s))
                    }
                    ExprKind::Match { scrutinee, arms } => {
                        self.check_val(scrutinee, locals)?;
                        if arms.is_empty() {
                            return Err(InoutRejectReason::UnsupportedExpr("empty match".into()));
                        }
                        let has_after = !rest.is_empty() || tail.is_some() || cont.is_some();
                        let any_ret = arms.iter().any(|a| expr_has_return(&a.body));
                        if !any_ret && has_after {
                            let st_upd = self.lower_state_only_expr(expr, locals)?;
                            let rest_s = self.lower_slice(rest, tail, cont, locals)?;
                            return Ok(format!(
                                "(let {} := {}; {})",
                                self.state_lean, st_upd, rest_s
                            ));
                        }
                        let next_cont = if !rest.is_empty() || tail.is_some() {
                            if cont.is_some() {
                                return Err(InoutRejectReason::BranchBudgetExceeded);
                            }
                            Some((rest, tail))
                        } else {
                            cont
                        };
                        let cont_users = arms
                            .iter()
                            .filter(|a| !expr_always_returns(&a.body))
                            .count();
                        if next_cont.is_some() && cont_users > 1 {
                            let extra = cont_users - 1;
                            if self.branch_budget < extra {
                                return Err(InoutRejectReason::BranchBudgetExceeded);
                            }
                            self.branch_budget -= extra;
                        }
                        let sc_s = render_lean_expr_with_ctx(scrutinee, false, self.render_ctx);
                        let mut rendered_arms = Vec::with_capacity(arms.len());
                        for arm in arms {
                            if arm.guard.is_some() || arm.patterns.len() != 1 {
                                return Err(InoutRejectReason::UnsupportedExpr(
                                    "match arm guard or multi-pattern".into(),
                                ));
                            }
                            let pat = &arm.patterns[0];
                            if pat_binds_name(pat, self.state_raw_name) {
                                return Err(InoutRejectReason::UnsupportedStmt(
                                    "pattern shadows `inout` state parameter".into(),
                                ));
                            }
                            let mut arm_locals = locals.clone();
                            let mut bound = Vec::new();
                            collect_pat_idents(pat, &mut bound);
                            arm_locals.extend(bound);
                            let pat_s =
                                render_lean_pattern_with_ctx(pat, scrutinee, arms, self.render_ctx);
                            let arm_cont = if expr_always_returns(&arm.body) {
                                None
                            } else {
                                next_cont
                            };
                            let body_s = self.lower_branch_expr(&arm.body, arm_cont, &arm_locals)?;
                            rendered_arms.push(format!("| {} => {}", pat_s, body_s));
                        }
                        Ok(format!("(match {} with {})", sc_s, rendered_arms.join(" ")))
                    }
                    ExprKind::Call { callee, .. } => {
                        let cname = match &callee.kind {
                            ExprKind::Ident(s) => s.clone(),
                            ExprKind::Field { field, .. } => format!(".{}", field),
                            _ => "call".to_string(),
                        };
                        Err(InoutRejectReason::UnexportedOrImpureCallee(cname))
                    }
                    _ => Err(InoutRejectReason::UnsupportedStmt(
                        "non-control-flow expression statement in single-inout body".into(),
                    )),
                }
            }
            Stmt::While { .. } | Stmt::For { .. } => {
                Err(InoutRejectReason::UnsupportedStmt("loop".into()))
            }
            Stmt::Let { is_mut: true, .. }
            | Stmt::LetTuple { is_mut: true, .. }
            | Stmt::LetRecord { is_mut: true, .. } => {
                Err(InoutRejectReason::UnsupportedStmt("local `var`".into()))
            }
            other => Err(InoutRejectReason::UnsupportedStmt(format!(
                "{:?}",
                std::mem::discriminant(other)
            ))),
        }
    }

    fn lower_branch_expr(
        &mut self,
        expr: &Expr,
        cont: Option<(&[Stmt], Option<&Expr>)>,
        locals: &BTreeSet<String>,
    ) -> Result<String, InoutRejectReason> {
        match &expr.kind {
            ExprKind::Block(b) => {
                self.lower_slice(&b.stmts, b.tail.as_deref(), cont, locals)
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.check_val(cond, locals)?;
                let c_s = render_lean_expr_with_ctx(cond, true, self.render_ctx);
                let then_needs = !block_always_returns(then_block);
                let else_needs = else_branch
                    .as_deref()
                    .is_none_or(|eb| !expr_always_returns(eb));
                if cont.is_some() && then_needs && else_needs {
                    if self.branch_budget == 0 {
                        return Err(InoutRejectReason::BranchBudgetExceeded);
                    }
                    self.branch_budget -= 1;
                }
                let t_s = self.lower_slice(
                    &then_block.stmts,
                    then_block.tail.as_deref(),
                    if then_needs { cont } else { None },
                    locals,
                )?;
                let e_s = match else_branch.as_deref() {
                    Some(eb) => self.lower_branch_expr(
                        eb,
                        if else_needs { cont } else { None },
                        locals,
                    )?,
                    None => self.lower_slice(&[], None, cont, locals)?,
                };
                Ok(format!("(if {} then {} else {})", c_s, t_s, e_s))
            }
            ExprKind::Match { scrutinee, arms } => {
                self.check_val(scrutinee, locals)?;
                if arms.is_empty() {
                    return Err(InoutRejectReason::UnsupportedExpr("empty match".into()));
                }
                let sc_s = render_lean_expr_with_ctx(scrutinee, false, self.render_ctx);
                let mut rendered_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    if arm.guard.is_some() || arm.patterns.len() != 1 {
                        return Err(InoutRejectReason::UnsupportedExpr(
                            "match arm guard or multi-pattern".into(),
                        ));
                    }
                    let pat = &arm.patterns[0];
                    if pat_binds_name(pat, self.state_raw_name) {
                        return Err(InoutRejectReason::UnsupportedStmt(
                            "pattern shadows `inout` state parameter".into(),
                        ));
                    }
                    let mut arm_locals = locals.clone();
                    let mut bound = Vec::new();
                    collect_pat_idents(pat, &mut bound);
                    arm_locals.extend(bound);
                    let pat_s = render_lean_pattern_with_ctx(pat, scrutinee, arms, self.render_ctx);
                    let arm_cont = if expr_always_returns(&arm.body) {
                        None
                    } else {
                        cont
                    };
                    let body_s = self.lower_branch_expr(&arm.body, arm_cont, &arm_locals)?;
                    rendered_arms.push(format!("| {} => {}", pat_s, body_s));
                }
                Ok(format!("(match {} with {})", sc_s, rendered_arms.join(" ")))
            }
            _ => {
                if cont.is_some() {
                    return Err(InoutRejectReason::UnsupportedStmt(
                        "value expression inside non-terminal branch".into(),
                    ));
                }
                self.lower_tail_expr(expr, locals)
            }
        }
    }

    fn lower_tail_expr(
        &mut self,
        tail: &Expr,
        locals: &BTreeSet<String>,
    ) -> Result<String, InoutRejectReason> {
        if self.is_unit_ret
            && let Some((list_fld, push_val)) =
                extract_inout_list_push(tail, self.state_raw_name, self.state_kind)
        {
            self.check_val(push_val, locals)?;
            let pv = render_lean_expr_with_ctx(push_val, false, self.render_ctx);
            if let Some(fld) = list_fld {
                self.mutated_fields.insert(fld.to_string());
                let fl = sanitize_lean_ident(fld);
                return Ok(format!(
                    "({{ {} with {} := ({}.{} ++ [{}]) }}, ())",
                    self.state_lean, fl, self.state_lean, fl, pv
                ));
            } else {
                return Ok(format!("(({} ++ [{}]), ())", self.state_lean, pv));
            }
        }
        match &tail.kind {
            ExprKind::Block(b) => self.lower_slice(&b.stmts, b.tail.as_deref(), None, locals),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.check_val(cond, locals)?;
                let c_s = render_lean_expr_with_ctx(cond, true, self.render_ctx);
                let t_s =
                    self.lower_slice(&then_block.stmts, then_block.tail.as_deref(), None, locals)?;
                let e_s = match else_branch.as_deref() {
                    Some(eb) => self.lower_tail_expr(eb, locals)?,
                    None if self.is_unit_ret => format!("({}, ())", self.state_lean),
                    None => {
                        return Err(InoutRejectReason::UnsupportedStmt(
                            "missing else branch in non-Unit tail if".into(),
                        ));
                    }
                };
                Ok(format!("(if {} then {} else {})", c_s, t_s, e_s))
            }
            ExprKind::Match { scrutinee, arms } => {
                self.check_val(scrutinee, locals)?;
                if arms.is_empty() {
                    return Err(InoutRejectReason::UnsupportedExpr("empty match".into()));
                }
                let sc_s = render_lean_expr_with_ctx(scrutinee, false, self.render_ctx);
                let mut rendered_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    if arm.guard.is_some() || arm.patterns.len() != 1 {
                        return Err(InoutRejectReason::UnsupportedExpr(
                            "match arm guard or multi-pattern".into(),
                        ));
                    }
                    let pat = &arm.patterns[0];
                    if pat_binds_name(pat, self.state_raw_name) {
                        return Err(InoutRejectReason::UnsupportedStmt(
                            "pattern shadows `inout` state parameter".into(),
                        ));
                    }
                    let mut arm_locals = locals.clone();
                    let mut bound = Vec::new();
                    collect_pat_idents(pat, &mut bound);
                    arm_locals.extend(bound);
                    let pat_s = render_lean_pattern_with_ctx(pat, scrutinee, arms, self.render_ctx);
                    let body_s = self.lower_tail_expr(&arm.body, &arm_locals)?;
                    rendered_arms.push(format!("| {} => {}", pat_s, body_s));
                }
                Ok(format!("(match {} with {})", sc_s, rendered_arms.join(" ")))
            }
            _ => {
                self.check_val(tail, locals)?;
                let v_s = render_lean_expr_with_ctx(tail, false, self.render_ctx);
                Ok(format!("({}, {})", self.state_lean, v_s))
            }
        }
    }
}
