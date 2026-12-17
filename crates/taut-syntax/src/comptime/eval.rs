use super::*;
use crate::lexer::TokenKind;

/// Validates that a string produced by `unquote_ident(...)` or `__unquote_*` is a single,
/// non-keyword Taut identifier according to the canonical lexer (fail-closed against AST injection).
pub(super) fn validate_unquote_ident(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("`unquote_ident(...)` cannot produce an empty identifier".into());
    }
    let toks = crate::lexer::lex_with_file_id(name, 0).map_err(|e| {
        format!(
            "invalid identifier `{}` produced by `unquote_ident(...)`: {}",
            name, e.message
        )
    })?;
    if toks.len() == 2
        && matches!(&toks[0].kind, TokenKind::Ident(id) if id == name)
        && toks[1].kind == TokenKind::Eof
    {
        Ok(())
    } else {
        Err(format!(
            "invalid identifier `{}` produced by `unquote_ident(...)` (must be a single non-keyword Taut identifier)",
            name
        ))
    }
}

// =========================================================================
// Pure Taut Compile-Time Evaluator
// =========================================================================

pub(super) struct Evaluator<'a> {
    pub(super) ctx: &'a ComptimeContext,
    pub(super) var_types: Option<&'a BTreeMap<String, TypeExpr>>,
    pub(super) steps: usize,
    pub(super) depth: usize,
    pub(super) diagnostics: Vec<ComptimeDiagnostic>,
    pub(super) artifacts: BTreeMap<String, String>,
    pub(super) bufs: Vec<Vec<u8>>,
    /// Set to `true` whenever a whole-program reflection / diagnostic / artifact builtin runs,
    /// signaling Stage-1 package-local expansion to defer the block to full Stage-2 expansion.
    pub(super) used_whole_program_reflection: bool,
    /// Active top-level constant names currently being evaluated (cycle guard preventing
    /// self-recursive / mutually-recursive constant re-exports from overflowing the stack).
    pub(super) evaluating_consts: BTreeSet<String>,
}

impl<'a> Evaluator<'a> {
    pub(super) fn new(ctx: &'a ComptimeContext) -> Self {
        Self {
            ctx,
            var_types: None,
            steps: 0,
            depth: 0,
            diagnostics: Vec::new(),
            artifacts: BTreeMap::new(),
            bufs: Vec::new(),
            used_whole_program_reflection: false,
            evaluating_consts: BTreeSet::new(),
        }
    }

    pub(super) fn with_var_types(
        ctx: &'a ComptimeContext,
        var_types: &'a BTreeMap<String, TypeExpr>,
    ) -> Self {
        let mut e = Self::new(ctx);
        e.var_types = Some(var_types);
        e
    }

    pub(super) fn canonical_comptime_type_name(&self, ty: &TypeExpr) -> String {
        let resolved = self.ctx.layout.resolve_alias(ty);
        match resolved {
            TypeExpr::Named { name, args, .. } if args.is_empty() => match name.as_str() {
                "Int64" | "ISize" => "Int".into(),
                "Float64" => "Float".into(),
                "Byte" => "UInt8".into(),
                "CChar" => "Int8".into(),
                "CInt" => "Int32".into(),
                "CUInt" => "UInt32".into(),
                "CSize" => "UInt64".into(),
                _ => name,
            },
            TypeExpr::Named { name, version, args, span } => TypeExpr::Named {
                name,
                version,
                args: args
                    .iter()
                    .map(|a| TypeExpr::Named {
                        name: self.canonical_comptime_type_name(a),
                        version: None,
                        args: Vec::new(),
                        span,
                    })
                    .collect(),
                span,
            }
            .display_name(),
            other => other.display_name(),
        }
    }

    #[inline(never)]
    fn try_eval_type_eq(&self, op: BinOp, l: &CtVal, r: &CtVal, span: Span) -> Option<CtVal> {
        let type_info_name = |v: &CtVal| -> Option<String> {
            match v {
                CtVal::Record { name, fields } if name == "TypeInfo" => match fields.get("name") {
                    Some(CtVal::Text(tname)) => {
                        let ty = parse_type_str(tname, span.file_id).unwrap_or_else(|_| {
                            TypeExpr::Named {
                                name: tname.clone(),
                                version: None,
                                args: Vec::new(),
                                span,
                            }
                        });
                        Some(self.canonical_comptime_type_name(&ty))
                    }
                    _ => None,
                },
                CtVal::Type(t) => Some(self.canonical_comptime_type_name(t)),
                _ => None,
            }
        };
        let l_is_ti = matches!(l, CtVal::Record { name, .. } if name == "TypeInfo")
            || matches!(l, CtVal::Type(_));
        let r_is_ti = matches!(r, CtVal::Record { name, .. } if name == "TypeInfo")
            || matches!(r, CtVal::Type(_));
        if l_is_ti && r_is_ti
            && let (Some(ln), Some(rn)) = (type_info_name(l), type_info_name(r))
        {
            let eq = ln == rn;
            return Some(CtVal::Bool(if op == BinOp::Eq { eq } else { !eq }));
        }
        None
    }

    #[inline(never)]
    fn eval_field_type_info(
        &mut self,
        target: &Expr,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<CtVal, Flow> {
        let ty = self.resolve_target_type_expr(target, env)?;
        Ok(self.ctx.type_info_val(&ty))
    }

    #[inline(never)]
    fn eval_index_type_app(
        &mut self,
        tv: CtVal,
        index: &Expr,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<CtVal, Flow> {
        let CtVal::Type(TypeExpr::Named { name, version, mut args, span }) = tv else {
            unreachable!()
        };
        let arg_ty = self.resolve_target_type_expr(index, env)?;
        args.push(arg_ty);
        Ok(CtVal::Type(TypeExpr::Named { name, version, args, span }))
    }

    #[inline(never)]
    fn eval_match_pred_expr(
        &mut self,
        scrutinee: &Expr,
        patterns: &[Pattern],
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<CtVal, Flow> {
        let sv = self.eval_expr_env(scrutinee, env)?;
        let mut bindings = BTreeMap::new();
        let matched = patterns.iter().any(|p| match_ct_pattern(p, &sv, &mut bindings));
        Ok(CtVal::Bool(matched))
    }

    pub(super) fn resolve_target_type_expr(
        &mut self,
        target: &Expr,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<TypeExpr, Flow> {
        let sp = target.span;
        let mk_named = |name: String, args: Vec<TypeExpr>| TypeExpr::Named {
            name,
            version: None,
            args,
            span: sp,
        };
        match &target.kind {
            ExprKind::Ident(name) => {
                if let Some(CtVal::Type(ty)) = env.get(name) {
                    return Ok(ty.clone());
                }
                if let Some(vt) = self.var_types
                    && let Some(ty) = vt.get(name)
                {
                    return Ok(ty.clone());
                }
                if let Some(v) = env.get(name) {
                    return Ok(match v {
                        CtVal::Int(_) => mk_named("Int".into(), Vec::new()),
                        CtVal::Float(_) => mk_named("Float".into(), Vec::new()),
                        CtVal::Bool(_) => mk_named("Bool".into(), Vec::new()),
                        CtVal::Text(_) => mk_named("Text".into(), Vec::new()),
                        CtVal::Bytes(_) => mk_named("Bytes".into(), Vec::new()),
                        CtVal::Record { name, .. } | CtVal::Enum { name, .. } => {
                            mk_named(name.clone(), Vec::new())
                        }
                        CtVal::Type(t) => t.clone(),
                        _ => mk_named("Any".into(), Vec::new()),
                    });
                }
                Ok(mk_named(name.clone(), Vec::new()))
            }
            ExprKind::GenericInst { expr: inner, type_args } => {
                let head = flatten_attr_id_expr(inner).unwrap_or_else(|| "Any".into());
                Ok(mk_named(head, type_args.clone()))
            }
            ExprKind::Index { target: base, index } => {
                if let ExprKind::Ident(h) = &base.kind
                    && h.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                {
                    let arg_ty = self.resolve_target_type_expr(index, env)?;
                    return Ok(mk_named(h.clone(), vec![arg_ty]));
                }
                let base_ty = self.resolve_target_type_expr(base, env)?;
                let resolved = self.ctx.layout.resolve_alias(&base_ty);
                match resolved {
                    TypeExpr::Named { name, args, .. }
                        if matches!(name.as_str(), "List" | "Span" | "MutSpan" | "Slice")
                            && !args.is_empty() =>
                    {
                        Ok(args[0].clone())
                    }
                    TypeExpr::Named { name, .. } if name == "Bytes" || name == "BytesSlice" => {
                        Ok(mk_named("UInt8".into(), Vec::new()))
                    }
                    TypeExpr::Array { elem, .. } => Ok(*elem),
                    _ => Ok(mk_named("Any".into(), Vec::new())),
                }
            }
            ExprKind::Field { target: base, field } => {
                if let Some(vt) = self.var_types
                    && let ExprKind::Ident(vname) = &base.kind
                    && vt.contains_key(vname)
                {
                    let base_ty = self.resolve_target_type_expr(base, env)?;
                    let bname = base_ty.display_name();
                    if let Some(rec) = self.ctx.lookup_record(&bname)
                        && let Some(fd) = rec.fields.iter().find(|f| f.name == *field)
                    {
                        return Ok(fd.ty.clone());
                    }
                }
                if let Some(dotted) = flatten_attr_id_expr(target)
                    && field.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                {
                    return Ok(mk_named(dotted, Vec::new()));
                }
                let base_ty = self.resolve_target_type_expr(base, env)?;
                let bname = base_ty.display_name();
                if let Some(rec) = self.ctx.lookup_record(&bname)
                    && let Some(fd) = rec.fields.iter().find(|f| f.name == *field)
                {
                    return Ok(fd.ty.clone());
                }
                Err(Flow::Err(format!(
                    "cannot resolve comptime `.type` for `{}` at {}",
                    format_expr_src(target),
                    sp
                )))
            }
            ExprKind::ArrayRepeat { value, len } => {
                let elem = self.resolve_target_type_expr(value, env)?;
                Ok(TypeExpr::Array {
                    elem: Box::new(elem),
                    len: *len,
                    span: sp,
                })
            }
            ExprKind::Tuple(es) => {
                let mut ts = Vec::with_capacity(es.len());
                for e in es {
                    ts.push(self.resolve_target_type_expr(e, env)?);
                }
                Ok(TypeExpr::Tuple(ts, sp))
            }
            ExprKind::Int(_) => Ok(mk_named("Int".into(), Vec::new())),
            ExprKind::Float(_) => Ok(mk_named("Float".into(), Vec::new())),
            ExprKind::Bool(_) => Ok(mk_named("Bool".into(), Vec::new())),
            ExprKind::Str(_) => Ok(mk_named("Text".into(), Vec::new())),
            ExprKind::CStr(_) => Ok(mk_named("Ptr".into(), vec![mk_named("UInt8".into(), Vec::new())])),
            ExprKind::ByteStr(_) => Ok(mk_named("Span".into(), vec![mk_named("UInt8".into(), Vec::new())])),
            ExprKind::Cast { ty, .. } => Ok(ty.clone()),
            ExprKind::RecordLit { name, .. } => Ok(mk_named(name.clone(), Vec::new())),
            _ => Err(Flow::Err(format!(
                "cannot resolve comptime `.type` for expression at {}",
                sp
            ))),
        }
    }

    pub(super) fn tick(&mut self) -> Result<(), Flow> {
        self.steps += 1;
        if self.steps > MAX_STEPS {
            return Err(Flow::Err(format!(
                "comptime evaluation exceeded step limit ({})",
                MAX_STEPS
            )));
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn eval_block(&mut self, blk: &Block) -> Result<CtVal, String> {
        let mut env = BTreeMap::new();
        match self.eval_block_env(blk, &mut env) {
            Ok(v) | Err(Flow::Return(v)) => Ok(v),
            Err(Flow::Err(e)) => Err(e),
            Err(Flow::Break(..)) => Err("`break` outside loop in comptime".into()),
            Err(Flow::Continue(..)) => Err("`continue` outside loop in comptime".into()),
        }
    }

    pub(super) fn eval_expr(&mut self, expr: &Expr) -> Result<CtVal, String> {
        let mut env = BTreeMap::new();
        match self.eval_expr_env(expr, &mut env) {
            Ok(v) | Err(Flow::Return(v)) => Ok(v),
            Err(Flow::Err(e)) => Err(e),
            Err(Flow::Break(..) | Flow::Continue(..)) => Err("unexpected loop control in comptime expr".into()),
        }
    }

    pub(super) fn call_fn(&mut self, f: &FnDecl, args: Vec<CtVal>) -> Result<CtVal, String> {
        if self.depth >= MAX_CALL_DEPTH {
            return Err(format!("comptime recursion depth limit ({}) exceeded", MAX_CALL_DEPTH));
        }
        if f.params.len() != args.len() {
            return Err(format!(
                "comptime call to `{}` expects {} arg(s), got {}",
                f.name,
                f.params.len(),
                args.len()
            ));
        }
        self.depth += 1;
        let mut env = BTreeMap::new();
        for (p, v) in f.params.iter().zip(args.into_iter()) {
            env.insert(p.name.clone(), v);
        }
        let res = match self.eval_block_env(&f.body, &mut env) {
            Ok(v) | Err(Flow::Return(v)) => Ok(v),
            Err(Flow::Err(e)) => Err(e),
            Err(Flow::Break(..) | Flow::Continue(..)) => Err("unexpected loop control in comptime fn".into()),
        };
        self.depth -= 1;
        res
    }

    pub(super) fn eval_block_env(
        &mut self,
        blk: &Block,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<CtVal, Flow> {
        let saved_keys: BTreeSet<String> = env.keys().cloned().collect();
        let mut last = CtVal::Unit;
        for stmt in &blk.stmts {
            self.tick()?;
            match stmt {
                Stmt::Let { name, value, .. } => {
                    let v = self.eval_expr_env(value, env)?;
                    env.insert(name.clone(), v);
                }
                Stmt::LetTuple { names, value, .. } => {
                    let v = self.eval_expr_env(value, env)?;
                    let CtVal::Tuple(elems) = v else {
                        return Err(Flow::Err("expected tuple in comptime destructuring".into()));
                    };
                    for (n, e) in names.iter().zip(elems.into_iter()) {
                        if n != "_" {
                            env.insert(n.clone(), e);
                        }
                    }
                }
                Stmt::LetRecord { fields, value, .. } => {
                    let v = self.eval_expr_env(value, env)?;
                    let CtVal::Record { fields: fmap, .. } = v else {
                        return Err(Flow::Err("expected record in comptime destructuring".into()));
                    };
                    for (fname, bname, _) in fields {
                        if bname != "_" {
                            let fv = fmap.get(fname).cloned().ok_or_else(|| {
                                Flow::Err(format!("missing field `{}` in comptime record destructuring", fname))
                            })?;
                            env.insert(bname.clone(), fv);
                        }
                    }
                }
                Stmt::Assign { target, op, value, .. } => {
                    let rhs = self.eval_expr_env(value, env)?;
                    match &target.kind {
                        ExprKind::Ident(name) => {
                            let new_v = if *op == AssignOp::Set {
                                rhs
                            } else {
                                let cur = env
                                    .get(name)
                                    .cloned()
                                    .ok_or_else(|| Flow::Err(format!("undefined var `{}` in comptime", name)))?;
                                apply_assign_op(cur, *op, rhs)?
                            };
                            env.insert(name.clone(), new_v);
                        }
                        ExprKind::Index { target: arr, index } => {
                            if let ExprKind::Ident(aname) = &arr.kind {
                                let idx = expect_int(&self.eval_expr_env(index, env)?)? as usize;
                                match env.get_mut(aname) {
                                    Some(CtVal::List(xs)) => {
                                        if idx < xs.len() {
                                            xs[idx] = rhs;
                                        }
                                    }
                                    Some(CtVal::Bytes(bs)) => {
                                        if idx < bs.len() {
                                            let nv = (expect_int(&rhs)? & 0xFF) as u8;
                                            bs[idx] = nv;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        ExprKind::Field { target: obj, field } => {
                            if let ExprKind::Ident(oname) = &obj.kind {
                                if let Some(CtVal::Record { fields, .. }) = env.get_mut(oname) {
                                    fields.insert(field.clone(), rhs);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                Stmt::Return { value, .. } => {
                    let v = match value {
                        Some(e) => self.eval_expr_env(e, env)?,
                        None => CtVal::Unit,
                    };
                    return Err(Flow::Return(v));
                }
                Stmt::Break { label, value, .. } => {
                    let v = match value {
                        Some(e) => Some(self.eval_expr_env(e, env)?),
                        None => None,
                    };
                    return Err(Flow::Break(Box::new((label.clone(), v))));
                }
                Stmt::Continue { label, .. } => return Err(Flow::Continue(label.clone())),
                Stmt::Assert { cond, span, .. } => {
                    let v = self.eval_expr_env(cond, env)?;
                    if !matches!(v, CtVal::Bool(true)) {
                        return Err(Flow::Err(format!("comptime assertion failed at {}", span)));
                    }
                }
                Stmt::While { label, cond, body, .. } => loop {
                    self.tick()?;
                    let c = self.eval_expr_env(cond, env)?;
                    if !matches!(c, CtVal::Bool(true)) {
                        break;
                    }
                    match self.eval_block_env(body, env) {
                        Ok(_) => {}
                        Err(Flow::Continue(None)) => {}
                        Err(Flow::Continue(Some(ref l))) if label.as_deref() == Some(l.as_str()) => {}
                        Err(Flow::Break(b)) if b.0.is_none() || b.0.as_deref() == label.as_deref() => break,
                        Err(other) => return Err(other),
                    }
                },
                Stmt::For { label, binding, iter, step, body, .. } => {
                    let items: Vec<CtVal> = match &iter.kind {
                        ExprKind::Range { start, end } => {
                            let s = expect_int(&self.eval_expr_env(start, env)?)?;
                            let e = expect_int(&self.eval_expr_env(end, env)?)?;
                            let st = if let Some(se) = step {
                                expect_int(&self.eval_expr_env(se, env)?)?
                            } else {
                                1
                            };
                            let mut out = Vec::new();
                            if st > 0 {
                                let mut cur = s;
                                while cur < e {
                                    out.push(CtVal::Int(cur));
                                    cur = cur.saturating_add(st);
                                }
                            } else if st < 0 {
                                let mut cur = s;
                                while cur > e {
                                    out.push(CtVal::Int(cur));
                                    cur = cur.saturating_add(st);
                                }
                            }
                            out
                        }
                        _ => match self.eval_expr_env(iter, env)? {
                            CtVal::List(xs) => xs,
                            other => {
                                return Err(Flow::Err(format!(
                                    "cannot iterate over {:?} in comptime `for`",
                                    other
                                )));
                            }
                        },
                    };
                    for item in items {
                        self.tick()?;
                        match binding {
                            ForBinding::Ident(n) if n != "_" => {
                                env.insert(n.clone(), item);
                            }
                            ForBinding::Tuple(ns) => {
                                if let CtVal::Tuple(es) = item {
                                    for (n, e) in ns.iter().zip(es.into_iter()) {
                                        if n != "_" {
                                            env.insert(n.clone(), e);
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                        match self.eval_block_env(body, env) {
                            Ok(_) => {}
                            Err(Flow::Continue(None)) => {}
                            Err(Flow::Continue(Some(ref l))) if label.as_deref() == Some(l.as_str()) => {}
                            Err(Flow::Break(b)) if b.0.is_none() || b.0.as_deref() == label.as_deref() => break,
                            Err(other) => return Err(other),
                        }
                    }
                }
                Stmt::Expr { expr, .. } => {
                    last = self.eval_expr_env(expr, env)?;
                }
                Stmt::Phase { body, .. } => {
                    last = self.eval_block_env(body, env)?;
                }
                Stmt::Defer { .. } | Stmt::Ghost { .. } => {}
            }
        }
        if let Some(tail) = &blk.tail {
            last = self.eval_expr_env(tail, env)?;
        }
        // Remove block-local newly introduced bindings while keeping updates to outer vars!
        let to_remove: Vec<String> = env
            .keys()
            .filter(|k| !saved_keys.contains(*k))
            .cloned()
            .collect();
        for k in to_remove {
            env.remove(&k);
        }
        Ok(last)
    }

    pub(super) fn eval_expr_env(
        &mut self,
        expr: &Expr,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<CtVal, Flow> {
        self.tick()?;
        match &expr.kind {
            ExprKind::Int(n) => Ok(CtVal::Int(*n)),
            ExprKind::Float(x) => Ok(CtVal::Float(*x)),
            ExprKind::Bool(b) => Ok(CtVal::Bool(*b)),
            ExprKind::Str(s) => Ok(CtVal::Text(s.clone())),
            ExprKind::Ident(name) => {
                if let Some(v) = env.get(name) {
                    return Ok(v.clone());
                }
                if let Some(c) = self.ctx.consts.get(name) {
                    if !self.evaluating_consts.insert(name.clone()) {
                        return Err(Flow::Err(format!(
                            "cyclic constant definition `{}` in comptime at {}",
                            name, expr.span
                        )));
                    }
                    let res = self.eval_expr_env(c, env);
                    self.evaluating_consts.remove(name);
                    return res;
                }
                if name == "None" {
                    return Ok(CtVal::Enum {
                        name: "Option".into(),
                        variant: "None".into(),
                        payload: Vec::new(),
                    });
                }
                // Check if `name` is a type name (used in `T == Int`)
                if name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    return Ok(CtVal::Type(TypeExpr::Named {
                        name: name.clone(),
                        version: None,
                        args: Vec::new(),
                        span: expr.span,
                    }));
                }
                Err(Flow::Err(format!(
                    "undefined identifier `{}` in comptime at {}",
                    name, expr.span
                )))
            }
            ExprKind::Unary { op, expr: inner } => {
                let v = self.eval_expr_env(inner, env)?;
                match (op, v) {
                    (UnOp::Neg, CtVal::Int(n)) => Ok(CtVal::Int(-n)),
                    (UnOp::Neg, CtVal::Float(x)) => Ok(CtVal::Float(-x)),
                    (UnOp::Not, CtVal::Bool(b)) => Ok(CtVal::Bool(!b)),
                    (UnOp::BitNot, CtVal::Int(n)) => Ok(CtVal::Int(!n)),
                    other => Err(Flow::Err(format!("invalid comptime unary op: {:?}", other))),
                }
            }
            ExprKind::Binary { op: BinOp::And, left, right } => {
                let l = self.eval_expr_env(left, env)?;
                if !matches!(l, CtVal::Bool(true)) {
                    return Ok(CtVal::Bool(false));
                }
                let r = self.eval_expr_env(right, env)?;
                Ok(CtVal::Bool(matches!(r, CtVal::Bool(true))))
            }
            ExprKind::Binary { op: BinOp::Or, left, right } => {
                let l = self.eval_expr_env(left, env)?;
                if matches!(l, CtVal::Bool(true)) {
                    return Ok(CtVal::Bool(true));
                }
                let r = self.eval_expr_env(right, env)?;
                Ok(CtVal::Bool(matches!(r, CtVal::Bool(true))))
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.eval_expr_env(left, env)?;
                let r = self.eval_expr_env(right, env)?;
                if matches!(op, BinOp::Eq | BinOp::Ne)
                    && let Some(eq_val) = self.try_eval_type_eq(*op, &l, &r, expr.span)
                {
                    return Ok(eq_val);
                }
                eval_binop(*op, l, r)
            }
            ExprKind::List(es) => {
                let mut xs = Vec::with_capacity(es.len());
                for e in es {
                    xs.push(self.eval_expr_env(e, env)?);
                }
                Ok(CtVal::List(xs))
            }
            ExprKind::ArrayRepeat { value, len } => {
                let v = self.eval_expr_env(value, env)?;
                if *len > 1_000_000 {
                    return Err(format!(
                        "comptime array repeat length {} exceeds 1_000_000 limit",
                        len
                    )
                    .into());
                }
                Ok(CtVal::List(vec![v; *len]))
            }
            ExprKind::Tuple(es) => {
                let mut xs = Vec::with_capacity(es.len());
                for e in es {
                    xs.push(self.eval_expr_env(e, env)?);
                }
                Ok(CtVal::Tuple(xs))
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let mut m = BTreeMap::new();
                if let Some(rd) = self.ctx.lookup_record(name) {
                    for fd in &rd.fields {
                        if let Some(def_e) = &fd.default {
                            if !fields.iter().any(|(k, _)| k == &fd.name) {
                                m.insert(fd.name.clone(), self.eval_expr_env(def_e, env)?);
                            }
                        }
                    }
                }
                for (k, v) in fields {
                    m.insert(k.clone(), self.eval_expr_env(v, env)?);
                }
                Ok(CtVal::Record {
                    name: name.clone(),
                    fields: m,
                })
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                let bval = self.eval_expr_env(base, env)?;
                let mut m = match bval {
                    CtVal::Record { fields: bf, .. } => bf,
                    other => {
                        return Err(Flow::Err(format!(
                            "record update base for `{}` must evaluate to a record, got {:?}",
                            name, other
                        )));
                    }
                };
                for (k, v) in fields {
                    m.insert(k.clone(), self.eval_expr_env(v, env)?);
                }
                Ok(CtVal::Record {
                    name: name.clone(),
                    fields: m,
                })
            }
            ExprKind::Field { target, field } => {
                if field == "type" {
                    return self.eval_field_type_info(target, env);
                }
                let enum_target_name = match &target.kind {
                    ExprKind::Ident(ename) => Some(ename.as_str()),
                    ExprKind::Field { field: ename, .. } => Some(ename.as_str()),
                    _ => None,
                };
                if let Some(ename) = enum_target_name {
                    if let Some(ed) = self.ctx.lookup_enum(ename) {
                        if ed.variants.iter().any(|v| v.name == *field) {
                            return Ok(CtVal::Enum {
                                name: ed.name.clone(),
                                variant: field.clone(),
                                payload: Vec::new(),
                            });
                        }
                        if field == "COUNT" {
                            return Ok(CtVal::Int(ed.variants.len() as i64));
                        }
                    }
                }
                let v = self.eval_expr_env(target, env)?;
                match v {
                    CtVal::Record { fields, .. } => fields
                        .get(field)
                        .cloned()
                        .ok_or_else(|| Flow::Err(format!("missing field `{}` in comptime record", field))),
                    other => Err(Flow::Err(format!(
                        "cannot access field `{}` on {:?} in comptime",
                        field, other
                    ))),
                }
            }
            ExprKind::TupleIndex { target, index } => {
                let v = self.eval_expr_env(target, env)?;
                match v {
                    CtVal::Tuple(es) => es
                        .get(*index)
                        .cloned()
                        .ok_or_else(|| Flow::Err(format!("tuple index {} out of bounds", index))),
                    other => Err(Flow::Err(format!("expected tuple, got {:?}", other))),
                }
            }
            ExprKind::Index { target, index } => {
                let tv = self.eval_expr_env(target, env)?;
                if matches!(&tv, CtVal::Type(TypeExpr::Named { .. })) {
                    return self.eval_index_type_app(tv, index, env);
                }
                if let ExprKind::Range { start, end } = &index.kind {
                    let s = expect_int(&self.eval_expr_env(start, env)?)?;
                    let e = expect_int(&self.eval_expr_env(end, env)?)?;
                    return match tv {
                        CtVal::Text(t) => {
                            let b = t.as_bytes();
                            let len = b.len() as i64;
                            let st = s.clamp(0, len) as usize;
                            let en = e.clamp(0, len) as usize;
                            let out = if st < en { String::from_utf8_lossy(&b[st..en]).into_owned() } else { String::new() };
                            Ok(CtVal::Text(out))
                        }
                        CtVal::Bytes(bs) => {
                            let len = bs.len() as i64;
                            let st = s.clamp(0, len) as usize;
                            let en = e.clamp(0, len) as usize;
                            let out = if st < en { bs[st..en].to_vec() } else { Vec::new() };
                            Ok(CtVal::Bytes(Box::new(out)))
                        }
                        CtVal::List(xs) => {
                            let len = xs.len() as i64;
                            let st = s.clamp(0, len) as usize;
                            let en = e.clamp(0, len) as usize;
                            let out = if st < en { xs[st..en].to_vec() } else { Vec::new() };
                            Ok(CtVal::List(out))
                        }
                        other => Err(Flow::Err(format!("cannot slice {:?} in comptime", other))),
                    };
                }
                let iv = expect_int(&self.eval_expr_env(index, env)?)? as usize;
                match tv {
                    CtVal::List(xs) => xs
                        .get(iv)
                        .cloned()
                        .ok_or_else(|| Flow::Err(format!("comptime index {} out of bounds (len={})", iv, xs.len()))),
                    CtVal::Bytes(bs) => Ok(CtVal::Int(bs.get(iv).copied().unwrap_or(0) as i64)),
                    other => Err(Flow::Err(format!("cannot index {:?} in comptime", other))),
                }
            }
            ExprKind::Cast { expr: inner, ty, .. } => {
                let v = self.eval_expr_env(inner, env)?;
                match (&v, ty.display_name().as_str()) {
                    (CtVal::Int(n), "Float" | "Float64" | "Float32") => Ok(CtVal::Float(*n as f64)),
                    (
                        CtVal::Float(x),
                        "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                        | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize",
                    ) => Ok(CtVal::Int(*x as i64)),
                    (
                        CtVal::Enum {
                            name,
                            variant,
                            payload,
                        },
                        "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                        | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize",
                    ) if payload.is_empty() => {
                        if let Some(ed) = self.ctx.lookup_enum(name)
                            && let Some(d) = self.ctx.enum_variant_discriminant(ed, variant)
                        {
                            Ok(CtVal::Int(d))
                        } else {
                            Ok(v)
                        }
                    }
                    _ => Ok(v),
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            }
            | ExprKind::ComptimeIf {
                cond,
                then_block,
                else_branch,
            } => {
                let c = self.eval_expr_env(cond, env)?;
                if matches!(c, CtVal::Bool(true)) {
                    self.eval_block_env(then_block, env)
                } else if let Some(eb) = else_branch {
                    self.eval_expr_env(eb, env)
                } else {
                    Ok(CtVal::Unit)
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                self.eval_block_env(b, env)
            }
            ExprKind::Match { scrutinee, arms } => {
                let sv = self.eval_expr_env(scrutinee, env)?;
                for arm in arms {
                    let mut bindings = BTreeMap::new();
                    let matched = arm
                        .patterns
                        .iter()
                        .any(|p| match_ct_pattern(p, &sv, &mut bindings));
                    if matched {
                        let mut arm_env = env.clone();
                        for (k, v) in bindings {
                            arm_env.insert(k, v);
                        }
                        if let Some(g) = &arm.guard {
                            if !matches!(self.eval_expr_env(g, &mut arm_env)?, CtVal::Bool(true)) {
                                continue;
                            }
                        }
                        return self.eval_expr_env(&arm.body, &mut arm_env);
                    }
                }
                Err(Flow::Err("non-exhaustive match in comptime".into()))
            }
            ExprKind::MatchPred { scrutinee, patterns } => {
                self.eval_match_pred_expr(scrutinee, patterns, env)
            }
            ExprKind::Call { callee, args } => self.eval_call(callee, args, env),
            ExprKind::QuoteExpr(blk) => {
                let spliced = self.splice_quoted_block(blk, env)?;
                Ok(CtVal::QuoteExpr(spliced))
            }
            ExprKind::QuoteItems(items) => {
                let spliced = self.splice_quoted_items(items, env)?;
                Ok(CtVal::QuoteItems(spliced))
            }
            ExprKind::QuoteMatchArms(arms) => {
                let spliced = self.splice_quoted_match_arms(arms, env)?;
                Ok(CtVal::QuoteMatchArms(spliced))
            }
            other => Err(Flow::Err(format!(
                "unsupported expression in comptime at {}: {:?}",
                expr.span, other
            ))),
        }
    }

    pub(super) fn splice_quoted_items(
        &mut self,
        items: &[Item],
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<Vec<Item>, Flow> {
        let mut out = Vec::with_capacity(items.len());
        for it in items {
            match it {
                Item::ComptimeBlock(blk) => {
                    let val = self.eval_block_env(blk, env)?;
                    let spliced = splice_items_from_ctval(&val, blk.span.file_id).map_err(Flow::Err)?;
                    out.extend(spliced);
                }
                _ => {
                    let mut cloned = it.clone();
                    self.splice_quoted_item(&mut cloned, env)?;
                    out.push(cloned);
                }
            }
        }
        Ok(out)
    }

    pub(super) fn splice_quoted_item(
        &mut self,
        item: &mut Item,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<(), Flow> {
        match item {
            Item::Fn(f) => self.splice_quoted_fn(f, env),
            Item::Impl(imp) => {
                self.splice_quoted_type(&mut imp.target_ty, env)?;
                if let Some(iface) = &mut imp.interface {
                    self.splice_quoted_type(iface, env)?;
                }
                for m in &mut imp.methods {
                    self.splice_quoted_fn(m, env)?;
                }
                Ok(())
            }
            Item::Record(r) => {
                self.splice_quoted_name(&mut r.name, env, r.span)?;
                for f in &mut r.fields {
                    self.splice_quoted_type(&mut f.ty, env)?;
                    if let Some(p) = &mut f.predicate {
                        self.splice_quoted_expr(p, env)?;
                    }
                    if let Some(d) = &mut f.default {
                        self.splice_quoted_expr(d, env)?;
                    }
                }
                for w in &mut r.where_clauses {
                    self.splice_quoted_expr(w, env)?;
                }
                Ok(())
            }
            Item::Enum(e) => {
                self.splice_quoted_name(&mut e.name, env, e.span)?;
                for v in &mut e.variants {
                    for f in &mut v.fields {
                        self.splice_quoted_type(&mut f.ty, env)?;
                    }
                }
                Ok(())
            }
            Item::Const(c) => {
                self.splice_quoted_name(&mut c.name, env, c.span)?;
                self.splice_quoted_type(&mut c.ty, env)?;
                self.splice_quoted_expr(&mut c.value, env)
            }
            Item::TypeAlias(ta) => {
                self.splice_quoted_name(&mut ta.name, env, ta.span)?;
                self.splice_quoted_type(&mut ta.base, env)?;
                if let Some(p) = &mut ta.predicate {
                    self.splice_quoted_expr(p, env)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub(super) fn splice_quoted_name(
        &mut self,
        name: &mut String,
        env: &mut BTreeMap<String, CtVal>,
        span: Span,
    ) -> Result<(), Flow> {
        if let Some(rest) = name.strip_prefix(crate::UNQUOTE_IDENT_NAME_PREFIX) {
            let expr_src = rest
                .strip_suffix(crate::UNQUOTE_IDENT_END_SENTINEL)
                .unwrap_or(rest);
            let expr = parse_expr_str(expr_src, span.file_id).map_err(|e| {
                Flow::Err(format!(
                    "invalid expression `{}` inside `unquote_ident(...)`: {}",
                    expr_src, e.message
                ))
            })?;
            let val = self.eval_expr_env(&expr, env)?;
            let resolved = expect_text(&val)?;
            validate_unquote_ident(&resolved).map_err(Flow::Err)?;
            *name = resolved;
            return Ok(());
        }
        if name.starts_with("__unquote_")
            && let Some(CtVal::Text(n)) = env.get(name.as_str())
        {
            validate_unquote_ident(n).map_err(Flow::Err)?;
            *name = n.clone();
        }
        Ok(())
    }

    pub(super) fn splice_quoted_dotted_name(
        &mut self,
        name: &mut String,
        env: &mut BTreeMap<String, CtVal>,
        span: Span,
    ) -> Result<(), Flow> {
        if !name.contains(crate::UNQUOTE_IDENT_NAME_PREFIX) && !name.starts_with("__unquote_") {
            return Ok(());
        }
        let mut parts: Vec<String> = Vec::new();
        for seg in crate::split_dotted_pattern_segments(name) {
            let mut s = seg.to_string();
            self.splice_quoted_name(&mut s, env, span)?;
            parts.push(s);
        }
        *name = parts.join(".");
        Ok(())
    }

    pub(super) fn splice_quoted_pattern(
        &mut self,
        pat: &mut Pattern,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<(), Flow> {
        match pat {
            Pattern::Ident(s, sp) => {
                let span = *sp;
                if let Some(expr_src) = s.strip_prefix(crate::UNQUOTE_PAT_PREFIX) {
                    let expr = parse_expr_str(expr_src, span.file_id).map_err(|e| {
                        Flow::Err(format!(
                            "invalid expression `{}` inside `unquote(...)` pattern: {}",
                            expr_src, e.message
                        ))
                    })?;
                    let val = self.eval_expr_env(&expr, env)?;
                    *pat = ctval_to_ast_pattern(&val, span).map_err(Flow::Err)?;
                    return Ok(());
                }
                if s.contains(crate::UNQUOTE_IDENT_NAME_PREFIX) || s.starts_with("__unquote_") {
                    let mut resolved = s.clone();
                    self.splice_quoted_dotted_name(&mut resolved, env, span)?;
                    if resolved.contains('.')
                        || resolved
                            .chars()
                            .next()
                            .is_some_and(|c| c.is_ascii_uppercase())
                    {
                        *pat = Pattern::Variant {
                            name: resolved,
                            binding: None,
                            span,
                        };
                    } else {
                        *s = resolved;
                    }
                }
                Ok(())
            }
            Pattern::Variant { name, binding, span } => {
                let sp = *span;
                self.splice_quoted_dotted_name(name, env, sp)?;
                if let Some(b) = binding {
                    self.splice_quoted_name(b, env, sp)?;
                }
                Ok(())
            }
            Pattern::VariantMulti { name, patterns, span } => {
                let sp = *span;
                self.splice_quoted_dotted_name(name, env, sp)?;
                for p in patterns {
                    self.splice_quoted_pattern(p, env)?;
                }
                Ok(())
            }
            Pattern::Record { name, fields, span, .. } => {
                let sp = *span;
                self.splice_quoted_dotted_name(name, env, sp)?;
                for (_, p) in fields {
                    self.splice_quoted_pattern(p, env)?;
                }
                Ok(())
            }
            Pattern::Tuple(ps, _) => {
                for p in ps {
                    self.splice_quoted_pattern(p, env)?;
                }
                Ok(())
            }
            Pattern::Bind { name, pat: inner, span } => {
                let sp = *span;
                self.splice_quoted_name(name, env, sp)?;
                self.splice_quoted_pattern(inner, env)
            }
            Pattern::ConstRange {
                start_const,
                end_const,
                span,
                ..
            } => {
                let sp = *span;
                if let Some(sc) = start_const {
                    self.splice_quoted_dotted_name(sc, env, sp)?;
                }
                if let Some(ec) = end_const {
                    self.splice_quoted_dotted_name(ec, env, sp)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub(super) fn splice_quoted_match_arms(
        &mut self,
        arms: &[MatchArm],
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<Vec<MatchArm>, Flow> {
        let mut out = Vec::with_capacity(arms.len());
        for arm in arms {
            if arm.patterns.is_empty() {
                // Nested `comptime` / `comptime for` / `comptime if` splice inside `quote match_arms`
                match &arm.body.kind {
                    ExprKind::Comptime(blk) => {
                        let val = self.eval_block_env(blk, env)?;
                        let nested = splice_match_arms_from_ctval(&val, arm.span.file_id)
                            .map_err(Flow::Err)?;
                        out.extend(nested);
                    }
                    ExprKind::ComptimeFor { binding, iter, body } => {
                        let iv = self.eval_expr_env(iter, env)?;
                        let CtVal::List(elems) = iv else {
                            return Err(Flow::Err(format!(
                                "`comptime for` iterable must evaluate to `List`, got {:?}",
                                iv
                            )));
                        };
                        for elem in elems {
                            let mut child = env.clone();
                            bind_comptime_for_pattern(&mut child, binding, elem)?;
                            let val = self.eval_block_env(body, &mut child)?;
                            let nested = splice_match_arms_from_ctval(&val, arm.span.file_id)
                                .map_err(Flow::Err)?;
                            out.extend(nested);
                        }
                    }
                    ExprKind::ComptimeIf {
                        cond,
                        then_block,
                        else_branch,
                    } => {
                        let cv = self.eval_expr_env(cond, env)?;
                        if matches!(cv, CtVal::Bool(true)) {
                            let val = self.eval_block_env(then_block, env)?;
                            let nested = splice_match_arms_from_ctval(&val, arm.span.file_id)
                                .map_err(Flow::Err)?;
                            out.extend(nested);
                        } else if let Some(eb) = else_branch {
                            let val = self.eval_expr_env(eb, env)?;
                            let nested = splice_match_arms_from_ctval(&val, arm.span.file_id)
                                .map_err(Flow::Err)?;
                            out.extend(nested);
                        }
                    }
                    _ => {
                        let mut a = arm.clone();
                        self.splice_quoted_expr(&mut a.body, env)?;
                        out.push(a);
                    }
                }
                continue;
            }
            let mut a = arm.clone();
            for p in &mut a.patterns {
                self.splice_quoted_pattern(p, env)?;
            }
            if let Some(g) = &mut a.guard {
                self.splice_quoted_expr(g, env)?;
            }
            self.splice_quoted_expr(&mut a.body, env)?;
            out.push(a);
        }
        Ok(out)
    }

    pub(super) fn splice_quoted_fn(
        &mut self,
        f: &mut FnDecl,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<(), Flow> {
        self.splice_quoted_name(&mut f.name, env, f.span)?;
        for p in &mut f.params {
            self.splice_quoted_type(&mut p.ty, env)?;
            if let Some(pred) = &mut p.predicate {
                self.splice_quoted_expr(pred, env)?;
            }
        }
        if let Some(ret) = &mut f.ret_ty {
            self.splice_quoted_type(ret, env)?;
        }
        for req in &mut f.requires {
            self.splice_quoted_expr(req, env)?;
        }
        for ens in &mut f.ensures {
            self.splice_quoted_expr(ens, env)?;
        }
        f.body = self.splice_quoted_block(&f.body, env)?;
        Ok(())
    }

    pub(super) fn splice_quoted_type(
        &mut self,
        ty: &mut TypeExpr,
        env: &BTreeMap<String, CtVal>,
    ) -> Result<(), Flow> {
        match ty {
            TypeExpr::Named { name, args, .. } => {
                if args.is_empty() {
                    if let Some(CtVal::Type(rep)) = env.get(name) {
                        *ty = rep.clone();
                        return Ok(());
                    }
                }
                for a in args {
                    self.splice_quoted_type(a, env)?;
                }
                Ok(())
            }
            TypeExpr::Dyn { args, .. } => {
                for a in args {
                    self.splice_quoted_type(a, env)?;
                }
                Ok(())
            }
            TypeExpr::Tuple(es, _) => {
                for e in es {
                    self.splice_quoted_type(e, env)?;
                }
                Ok(())
            }
            TypeExpr::Fn { params, ret, .. } => {
                for p in params {
                    self.splice_quoted_type(p, env)?;
                }
                if let Some(r) = ret {
                    self.splice_quoted_type(r, env)?;
                }
                Ok(())
            }
            TypeExpr::Array { elem, .. } => self.splice_quoted_type(elem, env),
        }
    }

    pub(super) fn splice_quoted_block(
        &mut self,
        blk: &Block,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<Block, Flow> {
        let mut stmts = Vec::with_capacity(blk.stmts.len());
        for s in &blk.stmts {
            match s {
                Stmt::Expr {
                    expr:
                        Expr {
                            kind:
                                ExprKind::ComptimeFor {
                                    binding,
                                    iter,
                                    body,
                                },
                            ..
                        },
                    ..
                } => {
                    let iv = self.eval_expr_env(iter, env)?;
                    let CtVal::List(xs) = iv else {
                        return Err(Flow::Err(
                            "comptime for inside quote expects List".into(),
                        ));
                    };
                    for x in xs {
                        let mut child = env.clone();
                        bind_comptime_for_pattern(&mut child, binding, x)?;
                        let sub = self.splice_quoted_block(body, &mut child)?;
                        stmts.extend(sub.stmts);
                        if let Some(t) = sub.tail {
                            let sp = t.span;
                            stmts.push(Stmt::Expr { expr: *t, is_discard: false, span: sp });
                        }
                    }
                }
                Stmt::Expr {
                    expr:
                        Expr {
                            kind:
                                ExprKind::ComptimeIf {
                                    cond,
                                    then_block,
                                    else_branch,
                                },
                            ..
                        },
                    ..
                } => {
                    let cv = self.eval_expr_env(cond, env)?;
                    if matches!(cv, CtVal::Bool(true)) {
                        let sub = self.splice_quoted_block(then_block, env)?;
                        stmts.extend(sub.stmts);
                        if let Some(t) = sub.tail {
                            let sp = t.span;
                            stmts.push(Stmt::Expr { expr: *t, is_discard: false, span: sp });
                        }
                    } else if let Some(eb) = else_branch {
                        let mut eb_cloned = (**eb).clone();
                        self.splice_quoted_expr(&mut eb_cloned, env)?;
                        if let ExprKind::Block(b) = eb_cloned.kind {
                            stmts.extend(b.stmts);
                            if let Some(t) = b.tail {
                                let sp = t.span;
                                stmts.push(Stmt::Expr { expr: *t, is_discard: false, span: sp });
                            }
                        } else {
                            let sp = eb_cloned.span;
                            stmts.push(Stmt::Expr {
                                expr: eb_cloned,
                                is_discard: false,
                                span: sp,
                            });
                        }
                    }
                }
                other => {
                    let mut sc = other.clone();
                    self.splice_quoted_stmt(&mut sc, env)?;
                    stmts.push(sc);
                }
            }
        }
        let tail = match &blk.tail {
            Some(t) => {
                let mut tc = (**t).clone();
                self.splice_quoted_expr(&mut tc, env)?;
                Some(Box::new(tc))
            }
            None => None,
        };
        Ok(Block {
            stmts,
            tail,
            span: blk.span,
        })
    }

    pub(super) fn splice_quoted_stmt(
        &mut self,
        stmt: &mut Stmt,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<(), Flow> {
        match stmt {
            Stmt::Let {
                ty,
                value,
                ..
            } => {
                if let Some(t) = ty {
                    self.splice_quoted_type(t, env)?;
                }
                self.splice_quoted_expr(value, env)
            }
            Stmt::LetTuple { value, .. } => self.splice_quoted_expr(value, env),
            Stmt::LetRecord { ty, value, .. } => {
                self.splice_quoted_type(ty, env)?;
                self.splice_quoted_expr(value, env)
            }
            Stmt::Assign { target, value, .. } => {
                self.splice_quoted_expr(target, env)?;
                self.splice_quoted_expr(value, env)
            }
            Stmt::Expr { expr, .. } => self.splice_quoted_expr(expr, env),
            Stmt::Assert { cond, .. } => self.splice_quoted_expr(cond, env),
            Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                *body = self.splice_quoted_block(body, env)?;
                Ok(())
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.splice_quoted_expr(v, env)?;
                }
                Ok(())
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                self.splice_quoted_expr(cond, env)?;
                for inv in invariants {
                    self.splice_quoted_expr(inv, env)?;
                }
                if let Some(d) = decreases {
                    self.splice_quoted_expr(d, env)?;
                }
                *body = self.splice_quoted_block(body, env)?;
                Ok(())
            }
            Stmt::For { iter, body, .. } => {
                self.splice_quoted_expr(iter, env)?;
                *body = self.splice_quoted_block(body, env)?;
                Ok(())
            }
            Stmt::Phase { body, .. } => {
                *body = self.splice_quoted_block(body, env)?;
                Ok(())
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => Ok(()),
        }
    }

    pub(super) fn splice_quoted_expr(
        &mut self,
        expr: &mut Expr,
        env: &mut BTreeMap<String, CtVal>,
    ) -> Result<(), Flow> {
        let sp = expr.span;
        if let ExprKind::Call { callee, args } = &expr.kind {
            if let ExprKind::Ident(fname) = &callee.kind {
                if fname == "unquote" && args.len() == 1 {
                    let val = self.eval_expr_env(&args[0].value, env)?;
                    *expr = ctval_to_ast_expr(&val, sp).map_err(Flow::Err)?;
                    return Ok(());
                }
                if fname == "unquote_ident" && args.len() == 1 {
                    let name = expect_text(&self.eval_expr_env(&args[0].value, env)?)?;
                    validate_unquote_ident(&name).map_err(Flow::Err)?;
                    *expr = Expr {
                        kind: ExprKind::Ident(name),
                        span: sp,
                     id: Default::default() };
                    return Ok(());
                }
                if fname == "unquote_field" && args.len() == 2 {
                    let mut tgt = args[0].value.clone();
                    self.splice_quoted_expr(&mut tgt, env)?;
                    let field = expect_text(&self.eval_expr_env(&args[1].value, env)?)?;
                    *expr = Expr {
                        kind: ExprKind::Field {
                            target: Box::new(tgt),
                            field,
                        },
                        span: sp,
                     id: Default::default() };
                    return Ok(());
                }
            }
        }
        match &mut expr.kind {
            ExprKind::ComptimeIf {
                cond,
                then_block,
                else_branch,
            } => {
                let cv = self.eval_expr_env(cond, env)?;
                if matches!(cv, CtVal::Bool(true)) {
                    let b = self.splice_quoted_block(then_block, env)?;
                    *expr = block_to_clean_expr(b, sp);
                } else if let Some(eb) = else_branch {
                    let mut ebc = (**eb).clone();
                    self.splice_quoted_expr(&mut ebc, env)?;
                    *expr = ebc;
                } else {
                    *expr = Expr {
                        kind: ExprKind::Int(0),
                        span: sp,
                     id: Default::default() };
                }
                Ok(())
            }
            ExprKind::Binary { left, right, .. } => {
                self.splice_quoted_expr(left, env)?;
                self.splice_quoted_expr(right, env)
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner)
            | ExprKind::Try(inner)
            | ExprKind::ArrayRepeat { value: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. } => self.splice_quoted_expr(inner, env),
            ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
                self.splice_quoted_expr(inner, env)?;
                self.splice_quoted_type(ty, env)
            }
            ExprKind::MatchPred { scrutinee, patterns } => {
                self.splice_quoted_expr(scrutinee, env)?;
                for p in patterns {
                    self.splice_quoted_pattern(p, env)?;
                }
                Ok(())
            }
            ExprKind::GenericInst {
                expr: inner,
                type_args,
            } => {
                self.splice_quoted_expr(inner, env)?;
                for t in type_args {
                    self.splice_quoted_type(t, env)?;
                }
                Ok(())
            }
            ExprKind::Call { callee, args } => {
                self.splice_quoted_expr(callee, env)?;
                for a in args {
                    self.splice_quoted_expr(&mut a.value, env)?;
                }
                Ok(())
            }
            ExprKind::MacroCall { args, .. } => {
                for a in args {
                    self.splice_quoted_expr(a, env)?;
                }
                Ok(())
            }
            ExprKind::Range { start, end } => {
                self.splice_quoted_expr(start, env)?;
                self.splice_quoted_expr(end, env)
            }
            ExprKind::Index { target, index } => {
                self.splice_quoted_expr(target, env)?;
                self.splice_quoted_expr(index, env)
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.splice_quoted_expr(e, env)?;
                }
                Ok(())
            }
            ExprKind::RecordLit { name, fields, .. } => {
                if let Some(CtVal::Type(TypeExpr::Named { name: rn, .. })) = env.get(name) {
                    *name = rn.clone();
                }
                for (_, v) in fields {
                    self.splice_quoted_expr(v, env)?;
                }
                Ok(())
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                if let Some(CtVal::Type(TypeExpr::Named { name: rn, .. })) = env.get(name) {
                    *name = rn.clone();
                }
                self.splice_quoted_expr(base, env)?;
                for (_, v) in fields {
                    self.splice_quoted_expr(v, env)?;
                }
                Ok(())
            }
            ExprKind::Lambda { params, ret_ty, body } => {
                for p in params {
                    if let Some(t) = &mut p.ty {
                        self.splice_quoted_type(t, env)?;
                    }
                }
                if let Some(r) = ret_ty {
                    self.splice_quoted_type(r, env)?;
                }
                self.splice_quoted_expr(body, env)
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.splice_quoted_expr(cond, env)?;
                *then_block = self.splice_quoted_block(then_block, env)?;
                if let Some(eb) = else_branch {
                    self.splice_quoted_expr(eb, env)?;
                }
                Ok(())
            }
            ExprKind::Match { scrutinee, arms } => {
                self.splice_quoted_expr(scrutinee, env)?;
                *arms = self.splice_quoted_match_arms(arms, env)?;
                Ok(())
            }
            ExprKind::QuoteMatchArms(arms) => {
                *arms = self.splice_quoted_match_arms(arms, env)?;
                Ok(())
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                *b = self.splice_quoted_block(b, env)?;
                Ok(())
            }
            _ => Ok(()),
        }
    }

}

pub(super) fn expect_int(v: &CtVal) -> Result<i64, Flow> {
    match v {
        CtVal::Int(n) => Ok(*n),
        other => Err(Flow::Err(format!("expected Int in comptime, got {:?}", other))),
    }
}

pub(super) fn expect_float(v: &CtVal) -> Result<f64, Flow> {
    match v {
        CtVal::Float(x) => Ok(*x),
        CtVal::Int(n) => Ok(*n as f64),
        other => Err(Flow::Err(format!("expected Float in comptime, got {:?}", other))),
    }
}

pub(super) fn expect_text(v: &CtVal) -> Result<String, Flow> {
    match v {
        CtVal::Text(s) => Ok(s.clone()),
        other => Err(Flow::Err(format!("expected Text in comptime, got {:?}", other))),
    }
}

pub(super) fn extract_attr_entry_field(val: &CtVal, attr_name: &str, field: &str) -> Option<CtVal> {
    let CtVal::Record { fields, .. } = val else {
        return None;
    };
    let Some(CtVal::List(entries)) = fields.get("attr_entries") else {
        return None;
    };
    for entry in entries {
        if let CtVal::Record { fields: ef, .. } = entry {
            if matches!(ef.get("name"), Some(CtVal::Text(n)) if n == attr_name) {
                return ef.get(field).cloned();
            }
        }
    }
    None
}

pub(super) fn extract_attr_named_arg(val: &CtVal, attr_name: &str, key: &str) -> Option<String> {
    let CtVal::Record { fields, .. } = val else {
        return None;
    };
    let Some(CtVal::List(entries)) = fields.get("attr_entries") else {
        return None;
    };
    for entry in entries {
        if let CtVal::Record { fields: ef, .. } = entry {
            if matches!(ef.get("name"), Some(CtVal::Text(n)) if n == attr_name) {
                if let (Some(CtVal::List(ks)), Some(CtVal::List(vs))) =
                    (ef.get("named_keys"), ef.get("named_vals"))
                {
                    for (k, v) in ks.iter().zip(vs.iter()) {
                        if matches!(k, CtVal::Text(kn) if kn == key) {
                            if let CtVal::Text(vv) = v {
                                return Some(vv.clone());
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

pub(super) fn apply_assign_op(cur: CtVal, op: AssignOp, rhs: CtVal) -> Result<CtVal, Flow> {
    match op {
        AssignOp::Set => Ok(rhs),
        AssignOp::AddSet => eval_binop(BinOp::Add, cur, rhs),
        AssignOp::SubSet => eval_binop(BinOp::Sub, cur, rhs),
        AssignOp::MulSet => eval_binop(BinOp::Mul, cur, rhs),
        AssignOp::DivSet => eval_binop(BinOp::Div, cur, rhs),
        AssignOp::BitAndSet => eval_binop(BinOp::BitAnd, cur, rhs),
        AssignOp::BitOrSet => eval_binop(BinOp::BitOr, cur, rhs),
        AssignOp::BitXorSet => eval_binop(BinOp::BitXor, cur, rhs),
        AssignOp::ShlSet => eval_binop(BinOp::Shl, cur, rhs),
        AssignOp::ShrSet => eval_binop(BinOp::Shr, cur, rhs),
    }
}

pub(super) fn eval_binop(op: BinOp, l: CtVal, r: CtVal) -> Result<CtVal, Flow> {
    match (op, l, r) {
        (BinOp::Concat, CtVal::Text(a), CtVal::Text(b)) => Ok(CtVal::Text(format!("{}{}", a, b))),
        (BinOp::Concat, CtVal::QuoteItems(mut a), CtVal::QuoteItems(b)) => {
            a.extend(b);
            Ok(CtVal::QuoteItems(a))
        }
        (BinOp::Concat, CtVal::QuoteMatchArms(mut a), CtVal::QuoteMatchArms(b)) => {
            a.extend(b);
            Ok(CtVal::QuoteMatchArms(a))
        }
        (BinOp::Concat, CtVal::List(mut a), CtVal::List(b)) => {
            a.extend(b);
            Ok(CtVal::List(a))
        }
        (BinOp::Add, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Int(a.wrapping_add(b))),
        (BinOp::Sub, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Int(a.wrapping_sub(b))),
        (BinOp::Mul, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Int(a.wrapping_mul(b))),
        (BinOp::Div, CtVal::Int(a), CtVal::Int(b)) if b != 0 => Ok(CtVal::Int(a / b)),
        (BinOp::Mod, CtVal::Int(a), CtVal::Int(b)) if b != 0 => Ok(CtVal::Int(a % b)),
        (BinOp::BitAnd, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Int(a & b)),
        (BinOp::BitOr, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Int(a | b)),
        (BinOp::BitXor, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Int(a ^ b)),
        (BinOp::Shl, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Int(a.wrapping_shl(b as u32))),
        (BinOp::Shr, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Int(a.wrapping_shr(b as u32))),
        (BinOp::Add, CtVal::Float(a), CtVal::Float(b)) => Ok(CtVal::Float(a + b)),
        (BinOp::Sub, CtVal::Float(a), CtVal::Float(b)) => Ok(CtVal::Float(a - b)),
        (BinOp::Mul, CtVal::Float(a), CtVal::Float(b)) => Ok(CtVal::Float(a * b)),
        (BinOp::Div, CtVal::Float(a), CtVal::Float(b)) => Ok(CtVal::Float(a / b)),
        (BinOp::Lt, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Bool(a < b)),
        (BinOp::Le, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Bool(a <= b)),
        (BinOp::Gt, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Bool(a > b)),
        (BinOp::Ge, CtVal::Int(a), CtVal::Int(b)) => Ok(CtVal::Bool(a >= b)),
        (BinOp::Lt, CtVal::Float(a), CtVal::Float(b)) => Ok(CtVal::Bool(a < b)),
        (BinOp::Le, CtVal::Float(a), CtVal::Float(b)) => Ok(CtVal::Bool(a <= b)),
        (BinOp::Gt, CtVal::Float(a), CtVal::Float(b)) => Ok(CtVal::Bool(a > b)),
        (BinOp::Ge, CtVal::Float(a), CtVal::Float(b)) => Ok(CtVal::Bool(a >= b)),
        (BinOp::Eq, a, b) => Ok(CtVal::Bool(ctval_eq(&a, &b))),
        (BinOp::Ne, a, b) => Ok(CtVal::Bool(!ctval_eq(&a, &b))),
        (op, a, b) => Err(Flow::Err(format!(
            "unsupported comptime binary op {:?} on ({:?}, {:?})",
            op, a, b
        ))),
    }
}

pub(super) fn ctval_eq(a: &CtVal, b: &CtVal) -> bool {
    match (a, b) {
        (CtVal::Int(x), CtVal::Int(y)) => x == y,
        (CtVal::Float(x), CtVal::Float(y)) => x == y,
        (CtVal::Bool(x), CtVal::Bool(y)) => x == y,
        (CtVal::Text(x), CtVal::Text(y)) => x == y,
        (CtVal::Unit, CtVal::Unit) => true,
        (CtVal::Type(x), CtVal::Type(y)) => x.display_name() == y.display_name(),
        (CtVal::List(x), CtVal::List(y)) | (CtVal::Tuple(x), CtVal::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(u, v)| ctval_eq(u, v))
        }
        (
            CtVal::Record {
                name: n1,
                fields: f1,
            },
            CtVal::Record {
                name: n2,
                fields: f2,
            },
        ) => {
            let l1 = n1.rsplit('.').next().unwrap_or(n1);
            let l2 = n2.rsplit('.').next().unwrap_or(n2);
            l1 == l2
                && f1.len() == f2.len()
                && f1
                    .iter()
                    .all(|(k, v1)| f2.get(k).is_some_and(|v2| ctval_eq(v1, v2)))
        }
        (
            CtVal::Enum {
                name: n1,
                variant: v1,
                payload: p1,
            },
            CtVal::Enum {
                name: n2,
                variant: v2,
                payload: p2,
            },
        ) => {
            let l1 = n1.rsplit('.').next().unwrap_or(n1);
            let l2 = n2.rsplit('.').next().unwrap_or(n2);
            (l1.is_empty() || l2.is_empty() || l1 == l2)
                && v1 == v2
                && p1.len() == p2.len()
                && p1.iter().zip(p2.iter()).all(|(u, v)| ctval_eq(u, v))
        }
        _ => false,
    }
}

pub(super) fn match_ct_pattern(pat: &Pattern, val: &CtVal, bindings: &mut BTreeMap<String, CtVal>) -> bool {
    match (pat, val) {
        (Pattern::Wildcard(_), _) => true,
        (Pattern::Int(n, _), CtVal::Int(v)) => n == v,
        (Pattern::Bool(b, _), CtVal::Bool(v)) => b == v,
        (Pattern::Str(s, _), CtVal::Text(v)) => s == v,
        (Pattern::Ident(name, _), v) => {
            bindings.insert(name.clone(), v.clone());
            true
        }
        (Pattern::Tuple(ps, _), CtVal::Tuple(vs)) if ps.len() == vs.len() => ps
            .iter()
            .zip(vs.iter())
            .all(|(p, v)| match_ct_pattern(p, v, bindings)),
        (
            Pattern::Variant { name, binding, .. },
            CtVal::Enum {
                variant, payload, ..
            },
        ) => {
            let leaf = name.rsplit('.').next().unwrap_or(name);
            if leaf != variant {
                return false;
            }
            if let Some(b) = binding {
                if b != "_" {
                    if let Some(v0) = payload.first() {
                        bindings.insert(b.clone(), v0.clone());
                    }
                }
            }
            true
        }
        (
            Pattern::VariantMulti { name, patterns, .. },
            CtVal::Enum {
                variant, payload, ..
            },
        ) => {
            let leaf = name.rsplit('.').next().unwrap_or(name);
            leaf == variant
                && patterns.len() == payload.len()
                && patterns
                    .iter()
                    .zip(payload.iter())
                    .all(|(p, v)| match_ct_pattern(p, v, bindings))
        }
        (
            Pattern::Record { name, fields: pfields, .. },
            CtVal::Record { name: rname, fields: rfields },
        ) => {
            let leaf = name.rsplit('.').next().unwrap_or(name);
            let rleaf = rname.rsplit('.').next().unwrap_or(rname);
            if leaf != rleaf {
                return false;
            }
            pfields.iter().all(|(fname, subpat)| {
                rfields
                    .get(fname)
                    .is_some_and(|fv| match_ct_pattern(subpat, fv, bindings))
            })
        }
        (Pattern::Range { start, end, inclusive, .. }, CtVal::Int(v)) => {
            if *inclusive {
                *v >= *start && *v <= *end
            } else {
                *v >= *start && *v < *end
            }
        }
        (Pattern::Bind { name, pat: inner, .. }, v) => {
            if match_ct_pattern(inner, v, bindings) {
                if name != "_" {
                    bindings.insert(name.clone(), v.clone());
                }
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

pub(super) fn ctval_to_ast_expr(val: &CtVal, span: Span) -> Result<Expr, String> {
    let kind = match val {
        CtVal::Int(n) => ExprKind::Int(*n),
        CtVal::Float(x) => ExprKind::Float(*x),
        CtVal::Bool(b) => ExprKind::Bool(*b),
        CtVal::Text(s) => ExprKind::Str(s.clone()),
        CtVal::Unit => ExprKind::Int(0),
        CtVal::List(xs) => {
            let mut es = Vec::with_capacity(xs.len());
            for x in xs {
                es.push(ctval_to_ast_expr(x, span)?);
            }
            ExprKind::List(es)
        }
        CtVal::Tuple(xs) => {
            let mut es = Vec::with_capacity(xs.len());
            for x in xs {
                es.push(ctval_to_ast_expr(x, span)?);
            }
            ExprKind::Tuple(es)
        }
        CtVal::Record { name, fields } => {
            let mut fs = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                fs.push((k.clone(), ctval_to_ast_expr(v, span)?));
            }
            ExprKind::RecordLit {
                name: name.clone(),
                version: None,
                fields: fs,
            }
        }
        CtVal::Enum {
            name,
            variant,
            payload,
        } => {
            let use_bare = name.is_empty() || name == "Option" || name == "Result";
            let ctor_expr = if use_bare {
                Expr {
                    kind: ExprKind::Ident(variant.clone()),
                    span,
                    id: Default::default(),
                }
            } else {
                Expr {
                    kind: ExprKind::Field {
                        target: Box::new(Expr {
                            kind: ExprKind::Ident(name.clone()),
                            span,
                            id: Default::default(),
                        }),
                        field: variant.clone(),
                    },
                    span,
                    id: Default::default(),
                }
            };
            if payload.is_empty() {
                ctor_expr.kind
            } else {
                let mut args = Vec::with_capacity(payload.len());
                for p in payload {
                    args.push(CallArg {
                        name: None,
                        value: ctval_to_ast_expr(p, span)?,
                    });
                }
                ExprKind::Call {
                    callee: Box::new(ctor_expr),
                    args,
                }
            }
        }
        CtVal::Type(t) => ExprKind::Str(t.display_name()),
        CtVal::QuoteExpr(blk) => {
            return Ok(block_to_clean_expr(blk.clone(), span));
        }
        CtVal::QuoteItems(_) => {
            return Err("cannot splice `quote items` directly into expression position".into());
        }
        CtVal::QuoteMatchArms(_) => {
            return Err("cannot splice `quote match_arms` directly into expression position (use inside `match { comptime { ... } }`)".into());
        }
        CtVal::Bytes(_) | CtVal::BytesSlice(_) => {
            return Err("cannot splice raw Bytes directly into AST expression position".into());
        }
    };
    Ok(Expr { kind, span , id: Default::default() })
}

pub(super) fn block_to_clean_expr(blk: Block, span: Span) -> Expr {
    if blk.stmts.is_empty() {
        if let Some(t) = blk.tail {
            return *t;
        }
    }
    Expr {
        kind: ExprKind::Block(blk),
        span,
     id: Default::default() }
}

pub(super) fn extract_const_int_bounds(pred: &Expr) -> (Option<i64>, Option<i64>) {
    match &pred.kind {
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            let (lmin, lmax) = extract_const_int_bounds(left);
            let (rmin, rmax) = extract_const_int_bounds(right);
            (
                match (lmin, rmin) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    (a, b) => a.or(b),
                },
                match (lmax, rmax) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                },
            )
        }
        ExprKind::Binary { op, left, right } => {
            if matches!(&left.kind, ExprKind::Ident(s) if s == "self") {
                if let ExprKind::Int(n) = &right.kind {
                    return match op {
                        BinOp::Ge => (Some(*n), None),
                        BinOp::Gt => (Some(*n + 1), None),
                        BinOp::Le => (None, Some(*n)),
                        BinOp::Lt => (None, Some(*n - 1)),
                        _ => (None, None),
                    };
                }
            }
            if matches!(&right.kind, ExprKind::Ident(s) if s == "self") {
                if let ExprKind::Int(n) = &left.kind {
                    return match op {
                        BinOp::Le => (Some(*n), None),
                        BinOp::Lt => (Some(*n + 1), None),
                        BinOp::Ge => (None, Some(*n)),
                        BinOp::Gt => (None, Some(*n - 1)),
                        _ => (None, None),
                    };
                }
            }
            (None, None)
        }
        _ => (None, None),
    }
}

pub(super) fn subst_ident_in_expr(expr: &Expr, repl: &BTreeMap<String, String>) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Ident(s) => ExprKind::Ident(repl.get(s).cloned().unwrap_or_else(|| s.clone())),
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(subst_ident_in_expr(left, repl)),
            right: Box::new(subst_ident_in_expr(right, repl)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(subst_ident_in_expr(inner, repl)),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(subst_ident_in_expr(callee, repl)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_ident_in_expr(&a.value, repl),
                })
                .collect(),
        },
        ExprKind::Field { target, field } => {
            if matches!(&target.kind, ExprKind::Ident(s) if s == "self") {
                if let Some(mapped) = repl.get(field) {
                    return Expr {
                        kind: ExprKind::Ident(mapped.clone()),
                        span: expr.span,
                     id: Default::default() };
                }
            }
            ExprKind::Field {
                target: Box::new(subst_ident_in_expr(target, repl)),
                field: field.clone(),
            }
        }
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(subst_ident_in_expr(target, repl)),
            index: Box::new(subst_ident_in_expr(index, repl)),
        },
        ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
            expr: Box::new(subst_ident_in_expr(inner, repl)),
            ty: ty.clone(),
            mode: *mode,
        },
        ExprKind::TryCast { expr: inner, ty } => ExprKind::TryCast {
            expr: Box::new(subst_ident_in_expr(inner, repl)),
            ty: ty.clone(),
        },
        ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
            scrutinee: Box::new(subst_ident_in_expr(scrutinee, repl)),
            patterns: patterns.clone(),
        },
        other => other.clone(),
    };
    Expr {
        kind,
        span: expr.span,
     id: Default::default() }
}

pub(super) fn bind_comptime_for_pattern(
    env: &mut BTreeMap<String, CtVal>,
    binding: &str,
    val: CtVal,
) -> Result<(), Flow> {
    if let Some(inner) = binding.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        let names: Vec<&str> = inner.split(',').map(|s| s.trim()).collect();
        match val {
            CtVal::Tuple(elems) if elems.len() == names.len() => {
                for (n, v) in names.into_iter().zip(elems.into_iter()) {
                    if !n.is_empty() && n != "_" {
                        env.insert(n.to_string(), v);
                    }
                }
                Ok(())
            }
            other => Err(Flow::Err(format!(
                "`comptime for ({})` expected {}-tuple element, got {:?}",
                inner,
                names.len(),
                other
            ))),
        }
    } else {
        if binding != "_" {
            env.insert(binding.to_string(), val);
        }
        Ok(())
    }
}

pub(super) fn ctval_to_ast_pattern(val: &CtVal, span: Span) -> Result<Pattern, String> {
    match val {
        CtVal::Int(n) => Ok(Pattern::Int(*n, span)),
        CtVal::Bool(b) => Ok(Pattern::Bool(*b, span)),
        CtVal::Text(s) => Ok(Pattern::Str(s.clone(), span)),
        CtVal::Enum {
            name,
            variant,
            payload,
        } => {
            let full = if name.is_empty() || name == "Option" || name == "Result" {
                variant.clone()
            } else {
                format!("{}.{}", name, variant)
            };
            if payload.is_empty() {
                Ok(Pattern::Variant {
                    name: full,
                    binding: None,
                    span,
                })
            } else {
                let mut pats = Vec::with_capacity(payload.len());
                for p in payload {
                    pats.push(ctval_to_ast_pattern(p, span)?);
                }
                Ok(Pattern::VariantMulti {
                    name: full,
                    patterns: pats,
                    span,
                })
            }
        }
        CtVal::Record { name, fields } => {
            let mut pfields = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                pfields.push((k.clone(), ctval_to_ast_pattern(v, span)?));
            }
            Ok(Pattern::Record {
                name: name.clone(),
                fields: pfields,
                has_rest: false,
                span,
            })
        }
        CtVal::Tuple(elems) => {
            let mut pats = Vec::with_capacity(elems.len());
            for e in elems {
                pats.push(ctval_to_ast_pattern(e, span)?);
            }
            Ok(Pattern::Tuple(pats, span))
        }
        other => Err(format!(
            "cannot splice `{:?}` into a `match` pattern (expected Int, Bool, Text, unit Enum, or Tuple)",
            other
        )),
    }
}

