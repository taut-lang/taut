//! Exact fixed-width `QF_BV` (`(_ BitVec 64)`) bitvector SMT encoder & solver.
//!
//! Used for bitwise / bit-packing / shift / mask queries (`pack_bits[UInt32]`, register/flag
//! extraction equalities, pure boolean bitfield predicates) where Z3's mixed `Int` +
//! `int2bv`/`bv2nat` theory combination returns `unknown`.
//!
//! ## Soundness Contract
//! - Encodes signed 64-bit `Int` (`i64`) and sub-64-bit unsigned types (`UInt8`/`UInt16`/`UInt32`
//!   which lie strictly in `[0, 2^32 - 1] ⊂ [0, 2^63 - 1]`) as exact `(_ BitVec 64)` values and
//!   `Bool` as `Bool`.
//! - Restricts to strictly overflow-free exact two's-complement operations (`&`, `|`, `^`, `~`,
//!   constant shifts `<<`/`>>` in `0..=63`, fixed-width casts up to 32-bit unsigned / 64-bit
//!   signed, comparisons `bvslt`/`bvsle`/`bvsgt`/`bvsge`, equality, boolean connectives, `ite`,
//!   pure `let` blocks, and non-recursive non-opaque pure helper functions).
//! - Rejects (`None`) on `UInt64`/`USize`, general arithmetic (`+`/`-`/`*`/`/`/`%`), floats,
//!   arrays, ADTs, quantifiers, or opaque/recursive callees so the caller transparently falls back
//!   to `(set-logic ALL)`.
//! - On `sat`, only emits `SmtOutcome::Counterexample` when every premise in `SmtQuery` was
//!   encoded faithfully (zero dropped or untracked string premises).

use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BvSort {
    Bv64,
    Bool,
}

impl BvSort {
    fn as_str(self) -> &'static str {
        match self {
            BvSort::Bv64 => "(_ BitVec 64)",
            BvSort::Bool => "Bool",
        }
    }
}

struct BvEncoder<'a> {
    q: &'a SmtQuery,
    referenced_vars: BTreeMap<String, BvSort>,
    referenced_fns: BTreeSet<String>,
}

impl<'a> BvEncoder<'a> {
    fn new(q: &'a SmtQuery) -> Self {
        Self {
            q,
            referenced_vars: BTreeMap::new(),
            referenced_fns: BTreeSet::new(),
        }
    }

    fn resolve_scalar_name(&self, ty: &TypeExpr) -> Option<String> {
        let mut cur = ty.clone();
        for _ in 0..8 {
            match cur {
                TypeExpr::Named { name, args, .. } => {
                    if let Some(alias) = self.q.type_aliases.get(&name) {
                        cur = alias.base.clone();
                        continue;
                    }
                    if args.is_empty() {
                        return Some(name);
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    fn ty_to_bv_sort(&self, ty: &TypeExpr) -> Result<BvSort, String> {
        let Some(name) = self.resolve_scalar_name(ty) else {
            return Err("non-scalar type in QF_BV".into());
        };
        match name.as_str() {
            "Bool" => Ok(BvSort::Bool),
            "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize" | "UInt32" | "UInt16"
            | "UInt8" | "Byte" => Ok(BvSort::Bv64),
            _ => Err(format!("type `{}` unsupported in exact signed QF_BV", name)),
        }
    }

    fn fmt_bv64(val: i64) -> String {
        format!("#x{:016x}", val as u64)
    }

    fn encode_const_shift(expr: &Expr) -> Result<u32, String> {
        match &expr.kind {
            ExprKind::Int(k) if (0..=63).contains(k) => Ok(*k as u32),
            ExprKind::Cast { expr: inner, .. } => Self::encode_const_shift(inner),
            _ => Err("non-constant or out-of-range shift in QF_BV".into()),
        }
    }

    fn encode_block(
        &mut self,
        blk: &Block,
        subst: &BTreeMap<String, String>,
        locals: &BTreeMap<String, BvSort>,
    ) -> Result<(String, BvSort), String> {
        let tail = blk
            .tail
            .as_deref()
            .ok_or_else(|| "block without tail in QF_BV".to_string())?;
        if blk.stmts.is_empty() {
            return self.encode_expr(tail, subst, locals);
        }
        let mut inner_locals = locals.clone();
        let mut bindings: Vec<(String, String)> = Vec::with_capacity(blk.stmts.len());
        for stmt in &blk.stmts {
            let Stmt::Let { name, value, .. } = stmt else {
                return Err("non-let statement in QF_BV block".into());
            };
            let (vs, v_sort) = self.encode_expr(value, subst, &inner_locals)?;
            inner_locals.insert(name.clone(), v_sort);
            bindings.push((smt_ident(name), vs));
        }
        let (mut body_s, ret_sort) = self.encode_expr(tail, subst, &inner_locals)?;
        for (bname, bval) in bindings.into_iter().rev() {
            body_s = format!("(let (({} {})) {})", bname, bval, body_s);
        }
        Ok((body_s, ret_sort))
    }

    fn encode_expr(
        &mut self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        locals: &BTreeMap<String, BvSort>,
    ) -> Result<(String, BvSort), String> {
        match &expr.kind {
            ExprKind::Int(n) => Ok((Self::fmt_bv64(*n), BvSort::Bv64)),
            ExprKind::UnitValue { value, unit } => {
                Ok((Self::fmt_bv64(taut_syntax::unit_value_scaled(*value, unit)), BvSort::Bv64))
            }
            ExprKind::Bool(b) => Ok((if *b { "true" } else { "false" }.into(), BvSort::Bool)),
            ExprKind::Ident(raw) => {
                let mapped = subst.get(raw).map(String::as_str).unwrap_or(raw.as_str());
                if let Some(&ls) = locals.get(mapped) {
                    return Ok((smt_ident(mapped), ls));
                }
                let sort = match self.q.vars.get(mapped).copied() {
                    Some(SmtSort::Int) => BvSort::Bv64,
                    Some(SmtSort::Bool) => BvSort::Bool,
                    Some(other) => {
                        return Err(format!("non-BV sort {:?} for `{}`", other, mapped));
                    }
                    None => {
                        return Err(format!("undeclared var `{}` in QF_BV", mapped));
                    }
                };
                self.referenced_vars.insert(mapped.to_string(), sort);
                Ok((smt_ident(mapped), sort))
            }
            ExprKind::Block(blk) => self.encode_block(blk, subst, locals),
            ExprKind::If {
                cond,
                then_block,
                else_branch: Some(eb),
            } => {
                let (cs, c_sort) = self.encode_expr(cond, subst, locals)?;
                if c_sort != BvSort::Bool {
                    return Err("non-Bool condition in QF_BV if".into());
                }
                let (ts, t_sort) = self.encode_block(then_block, subst, locals)?;
                let (es, e_sort) = self.encode_expr(eb, subst, locals)?;
                if t_sort != e_sort {
                    return Err("mismatched if branch sorts in QF_BV".into());
                }
                Ok((format!("(ite {} {} {})", cs, ts, es), t_sort))
            }
            ExprKind::Unary { op, expr: inner } => match op {
                UnOp::Not => {
                    let (s, sort) = self.encode_expr(inner, subst, locals)?;
                    if sort != BvSort::Bool {
                        return Err("logical not on non-Bool in QF_BV".into());
                    }
                    Ok((format!("(not {})", s), BvSort::Bool))
                }
                UnOp::BitNot => {
                    let (s, sort) = self.encode_expr(inner, subst, locals)?;
                    if sort != BvSort::Bv64 {
                        return Err("bitnot on non-BV in QF_BV".into());
                    }
                    Ok((format!("(bvnot {})", s), BvSort::Bv64))
                }
                UnOp::Neg => {
                    if let ExprKind::Int(n) = inner.kind
                        && n != i64::MIN
                    {
                        return Ok((Self::fmt_bv64(-n), BvSort::Bv64));
                    }
                    Err("non-literal unary negation unsupported in QF_BV".into())
                }
            },
            ExprKind::Cast { expr: inner, ty } => {
                let Some(tname) = self.resolve_scalar_name(ty) else {
                    return Err("non-scalar cast in QF_BV".into());
                };
                let (is, i_sort) = self.encode_expr(inner, subst, locals)?;
                if tname == "Bool" {
                    return match i_sort {
                        BvSort::Bool => Ok((is, BvSort::Bool)),
                        BvSort::Bv64 => Ok((format!("(not (= {} {}))", is, Self::fmt_bv64(0)), BvSort::Bool)),
                    };
                }
                let as_bv = match i_sort {
                    BvSort::Bv64 => is,
                    BvSort::Bool => format!(
                        "(ite {} {} {})",
                        is,
                        Self::fmt_bv64(1),
                        Self::fmt_bv64(0)
                    ),
                };
                match tname.as_str() {
                    "Int" | "Int64" | "ISize" => Ok((as_bv, BvSort::Bv64)),
                    "UInt32" => Ok((format!("(bvand {} #x00000000ffffffff)", as_bv), BvSort::Bv64)),
                    "UInt16" => Ok((format!("(bvand {} #x000000000000ffff)", as_bv), BvSort::Bv64)),
                    "UInt8" | "Byte" => {
                        Ok((format!("(bvand {} #x00000000000000ff)", as_bv), BvSort::Bv64))
                    }
                    "Int32" => Ok((
                        format!("((_ sign_extend 32) ((_ extract 31 0) {}))", as_bv),
                        BvSort::Bv64,
                    )),
                    "Int16" => Ok((
                        format!("((_ sign_extend 48) ((_ extract 15 0) {}))", as_bv),
                        BvSort::Bv64,
                    )),
                    "Int8" => Ok((
                        format!("((_ sign_extend 56) ((_ extract 7 0) {}))", as_bv),
                        BvSort::Bv64,
                    )),
                    other => Err(format!("cast to `{}` unsupported in signed QF_BV", other)),
                }
            }
            ExprKind::Binary { op, left, right } => {
                match op {
                    BinOp::Shl => {
                        let (ls, l_sort) = self.encode_expr(left, subst, locals)?;
                        if l_sort != BvSort::Bv64 {
                            return Err("shl on non-BV".into());
                        }
                        let k = Self::encode_const_shift(right)?;
                        if k == 0 {
                            return Ok((ls, BvSort::Bv64));
                        }
                        return Ok((format!("(bvshl {} {})", ls, Self::fmt_bv64(k as i64)), BvSort::Bv64));
                    }
                    BinOp::Shr => {
                        let (ls, l_sort) = self.encode_expr(left, subst, locals)?;
                        if l_sort != BvSort::Bv64 {
                            return Err("shr on non-BV".into());
                        }
                        let k = Self::encode_const_shift(right)?;
                        if k == 0 {
                            return Ok((ls, BvSort::Bv64));
                        }
                        return Ok((format!("(bvashr {} {})", ls, Self::fmt_bv64(k as i64)), BvSort::Bv64));
                    }
                    _ => {}
                }
                let (ls, l_sort) = self.encode_expr(left, subst, locals)?;
                let (rs, r_sort) = self.encode_expr(right, subst, locals)?;
                match op {
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                        if l_sort != BvSort::Bv64 || r_sort != BvSort::Bv64 {
                            return Err("bitwise op on non-BV".into());
                        }
                        let sym = match op {
                            BinOp::BitAnd => "bvand",
                            BinOp::BitOr => "bvor",
                            BinOp::BitXor => "bvxor",
                            _ => unreachable!(),
                        };
                        Ok((format!("({} {} {})", sym, ls, rs), BvSort::Bv64))
                    }
                    BinOp::And | BinOp::Or | BinOp::Implies => {
                        if l_sort != BvSort::Bool || r_sort != BvSort::Bool {
                            return Err("boolean connective on non-Bool in QF_BV".into());
                        }
                        let sym = match op {
                            BinOp::And => "and",
                            BinOp::Or => "or",
                            BinOp::Implies => "=>",
                            _ => unreachable!(),
                        };
                        Ok((format!("({} {} {})", sym, ls, rs), BvSort::Bool))
                    }
                    BinOp::Eq | BinOp::Ne => {
                        if l_sort != r_sort {
                            return Err("mismatched equality sorts in QF_BV".into());
                        }
                        if matches!(op, BinOp::Eq) {
                            Ok((format!("(= {} {})", ls, rs), BvSort::Bool))
                        } else {
                            Ok((format!("(not (= {} {}))", ls, rs), BvSort::Bool))
                        }
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        if l_sort != BvSort::Bv64 || r_sort != BvSort::Bv64 {
                            return Err("ordered comparison on non-BV in QF_BV".into());
                        }
                        let sym = match op {
                            BinOp::Lt => "bvslt",
                            BinOp::Le => "bvsle",
                            BinOp::Gt => "bvsgt",
                            BinOp::Ge => "bvsge",
                            _ => unreachable!(),
                        };
                        Ok((format!("({} {} {})", sym, ls, rs), BvSort::Bool))
                    }
                    _ => Err(format!("operator {:?} unsupported in exact QF_BV", op)),
                }
            }
            ExprKind::Call { callee, args } => {
                let ExprKind::Ident(fname) = &callee.kind else {
                    return Err("non-identifier call in QF_BV".into());
                };
                if fname == "__smt_bind_eq" && args.len() == 2 {
                    let (ls, l_sort) = self.encode_expr(&args[0].value, subst, locals)?;
                    let (rs, r_sort) = self.encode_expr(&args[1].value, subst, locals)?;
                    if l_sort != r_sort {
                        return Err("mismatched __smt_bind_eq sorts in QF_BV".into());
                    }
                    return Ok((format!("(= {} {})", ls, rs), BvSort::Bool));
                }
                let f = self
                    .q
                    .pure_fns
                    .get(fname)
                    .ok_or_else(|| format!("unknown callee `{}` in QF_BV", fname))?;
                if (is_fn_opaque(f) && !self.q.revealed_fns.contains(fname))
                    || self.q.uninterpreted_rec_fns.contains(fname)
                {
                    return Err(format!("opaque/recursive callee `{}` in QF_BV", fname));
                }
                let slots = resolve_call_args(&f.params, args, expr.span)
                    .map_err(|_| format!("arity mismatch calling `{}` in QF_BV", fname))?;
                let ret_sort = f
                    .ret_ty
                    .as_ref()
                    .ok_or_else(|| format!("missing return type on `{}` in QF_BV", fname))
                    .and_then(|rt| self.ty_to_bv_sort(rt))?;
                let mut enc_args = Vec::with_capacity(slots.len());
                for (p, s) in f.params.iter().zip(slots.iter()) {
                    let p_sort = self.ty_to_bv_sort(&p.ty)?;
                    let (a_s, a_sort) = self.encode_expr(&s.arg.value, subst, locals)?;
                    if a_sort != p_sort {
                        return Err(format!("arg sort mismatch calling `{}` in QF_BV", fname));
                    }
                    enc_args.push(a_s);
                }
                self.referenced_fns.insert(fname.clone());
                let call_str = if enc_args.is_empty() {
                    smt_ident(fname)
                } else {
                    format!("({} {})", smt_ident(fname), enc_args.join(" "))
                };
                Ok((call_str, ret_sort))
            }
            _ => Err("unsupported expression in QF_BV".into()),
        }
    }
}

fn expr_contains_bitwise_op(expr: &Expr, pure_fns: &BTreeMap<String, FnDecl>) -> bool {
    match &expr.kind {
        ExprKind::Binary { op, left, right } => {
            matches!(
                op,
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
            ) || expr_contains_bitwise_op(left, pure_fns)
                || expr_contains_bitwise_op(right, pure_fns)
        }
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnOp::BitNot) || expr_contains_bitwise_op(inner, pure_fns)
        }
        ExprKind::Cast { expr: inner, .. } => expr_contains_bitwise_op(inner, pure_fns),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_contains_bitwise_op(cond, pure_fns)
                || then_block
                    .tail
                    .as_deref()
                    .is_some_and(|t| expr_contains_bitwise_op(t, pure_fns))
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_contains_bitwise_op(e, pure_fns))
        }
        ExprKind::Block(b) => {
            b.stmts.iter().any(|s| match s {
                Stmt::Let { value, .. } => expr_contains_bitwise_op(value, pure_fns),
                _ => false,
            }) || b
                .tail
                .as_deref()
                .is_some_and(|t| expr_contains_bitwise_op(t, pure_fns))
        }
        ExprKind::Call { callee, args } => {
            args.iter()
                .any(|a| expr_contains_bitwise_op(&a.value, pure_fns))
                || matches!(&callee.kind, ExprKind::Ident(fname) if pure_fns.get(fname).is_some_and(|f| {
                    f.body.tail.as_deref().is_some_and(|t| expr_contains_bitwise_op(t, &BTreeMap::new()))
                }))
        }
        _ => false,
    }
}

/// Attempts to solve a bitwise / bit-packing `SmtQuery` in exact fixed-width `QF_BV`
/// (`(_ BitVec 64)` + `Bool`). Returns `None` if the query is outside the strictly exact
/// `QF_BV` fragment (so the caller falls back cleanly to `(set-logic ALL)`).
pub(super) fn try_solve_exact_qfbv(q: &SmtQuery) -> Option<SmtOutcome> {
    if q.uses_ieee_fp() || !q.adt_vars.is_empty() {
        return None;
    }
    let (goal_expr, goal_subst) = q.raw_goal.as_ref()?;
    let has_bitwise = expr_contains_bitwise_op(goal_expr, &q.pure_fns)
        || q.raw_bindings
            .iter()
            .any(|(_, e, _)| expr_contains_bitwise_op(e, &q.pure_fns))
        || q.raw_premises
            .iter()
            .any(|(e, _)| expr_contains_bitwise_op(e, &q.pure_fns));
    if !has_bitwise {
        return None;
    }

    let mut enc = BvEncoder::new(q);
    let empty_locals = BTreeMap::new();
    let mut bv_assertions: Vec<String> = Vec::new();
    let mut all_premises_encoded =
        q.premises.len() == q.raw_premises.len() + q.raw_bindings.len();

    for (p, s) in &q.raw_premises {
        match enc.encode_expr(p, s, &empty_locals) {
            Ok((ps, BvSort::Bool)) => bv_assertions.push(ps),
            _ => {
                all_premises_encoded = false;
            }
        }
    }
    for (lhs, rhs, s) in &q.raw_bindings {
        let lhs_sort = match q.vars.get(lhs).copied() {
            Some(SmtSort::Int) => BvSort::Bv64,
            Some(SmtSort::Bool) => BvSort::Bool,
            _ => {
                all_premises_encoded = false;
                continue;
            }
        };
        match enc.encode_expr(rhs, s, &empty_locals) {
            Ok((rs, r_sort)) if r_sort == lhs_sort => {
                enc.referenced_vars.insert(lhs.clone(), lhs_sort);
                bv_assertions.push(format!("(= {} {})", smt_ident(lhs), rs));
            }
            _ => {
                all_premises_encoded = false;
            }
        }
    }
    let (goal_s, goal_sort) = enc.encode_expr(goal_expr, goal_subst, &empty_locals).ok()?;
    if goal_sort != BvSort::Bool {
        return None;
    }

    // Transitively collect & topologically encode referenced non-recursive pure helper functions.
    let mut fn_worklist: Vec<String> = enc.referenced_fns.iter().cloned().collect();
    let mut all_fn_names: BTreeSet<String> = enc.referenced_fns.clone();
    while let Some(fname) = fn_worklist.pop() {
        let f = q.pure_fns.get(&fname)?;
        let mut deps = Vec::new();
        collect_calls_in_block(&f.body, &mut deps);
        if deps.iter().any(|d| d == &fname) {
            return None; // recursive pure fn outside pure QF_BV
        }
        for d in deps {
            if q.pure_fns.contains_key(&d) && all_fn_names.insert(d.clone()) {
                fn_worklist.push(d);
            }
        }
    }

    let subset: BTreeMap<String, FnDecl> = all_fn_names
        .iter()
        .filter_map(|n| q.pure_fns.get(n).map(|f| (n.clone(), f.clone())))
        .collect();
    let ordered = order_pure_fns(&subset);
    let mut fn_defs = String::new();
    for f in ordered {
        if (is_fn_opaque(&f) && !q.revealed_fns.contains(&f.name))
            || q.uninterpreted_rec_fns.contains(&f.name)
        {
            return None;
        }
        let ret_sort = f.ret_ty.as_ref().and_then(|rt| enc.ty_to_bv_sort(rt).ok())?;
        let mut param_locals = BTreeMap::new();
        let mut param_sig = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let ps = enc.ty_to_bv_sort(&p.ty).ok()?;
            param_locals.insert(p.name.clone(), ps);
            param_sig.push(format!("({} {})", smt_ident(&p.name), ps.as_str()));
        }
        let (body_s, body_sort) = enc.encode_block(&f.body, &BTreeMap::new(), &param_locals).ok()?;
        if body_sort != ret_sort {
            return None;
        }
        fn_defs.push_str(&format!(
            "(define-fun {} ({}) {} {})\n",
            smt_ident(&f.name),
            param_sig.join(" "),
            ret_sort.as_str(),
            body_s
        ));
    }

    let mut script = String::new();
    script.push_str("(set-logic QF_BV)\n");
    script.push_str(&format!("(set-option :rlimit {})\n", q.rlimit));
    script.push_str(&format!(
        "(set-option :smt.random_seed {})\n",
        super::effective_smt_random_seed()
    ));
    script.push_str(&fn_defs);
    let mut model_vars: BTreeMap<String, SmtSort> = BTreeMap::new();
    for (vname, bsort) in &enc.referenced_vars {
        script.push_str(&format!(
            "(declare-const {} {})\n",
            smt_ident(vname),
            bsort.as_str()
        ));
        model_vars.insert(
            vname.clone(),
            match bsort {
                BvSort::Bv64 => SmtSort::Int,
                BvSort::Bool => SmtSort::Bool,
            },
        );
    }
    for a in &bv_assertions {
        script.push_str(&format!("(assert {})\n", a));
    }
    script.push_str(&format!("(assert (not {}))\n", goal_s));
    script.push_str("(check-sat)\n");

    match solve_raw_smtlib(&script, &model_vars) {
        SmtOutcome::Proved => Some(SmtOutcome::Proved),
        SmtOutcome::Counterexample(ce) => {
            if all_premises_encoded {
                Some(SmtOutcome::Counterexample(ce))
            } else {
                None
            }
        }
        SmtOutcome::Unknown(_) => None,
    }
}
