//! Mathematical-ℤ (`D-08`) AST evaluator for `ghost pure fn` invariants and witnesses
//! in `@verify.model_check(...)`.
//!
//! Why this exists:
//! - Production `init`, `events`, and `step` run in `taut-mir` with exact 64-bit checked
//!   arithmetic (`MirValue::Int(i64)`).
//! - `ghost pure fn` functions are erased to 0 bytes / 0 symbols in `taut-lower` and are
//!   deliberately NOT lowered into runtime MIR.
//! - Per `D-08`, `ghost pure fn` specification predicates (`invariants`, `witnesses`, and
//!   any pure helpers they invoke) evaluate in mathematical integers (`i128`, never falsely
//!   trapping at 64-bit `i64::MAX`/`i64::MIN` boundaries) while failing closed on division
//!   by zero, non-termination, or unsupported side-effecting operations.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::MirValue;
use taut_syntax::*;

const MAX_CALL_DEPTH: usize = 256;
const MAX_LOOP_ITERS: usize = 100_000;

#[derive(Debug, Clone)]
enum GhostVal {
    Int(i128),
    Bool(bool),
    Float(f64),
    Text(String),
    Record {
        name: String,
        fields: BTreeMap<String, GhostVal>,
    },
    Enum {
        enum_name: String,
        variant: String,
        fields: Vec<GhostVal>,
    },
    Tuple(Vec<GhostVal>),
    List(Vec<GhostVal>),
    Map(BTreeMap<GhostVal, GhostVal>),
    Set(BTreeSet<GhostVal>),
    Bytes(Vec<u8>),
    Unit,
}

impl GhostVal {
    fn tag_rank(&self) -> u8 {
        match self {
            GhostVal::Unit => 0,
            GhostVal::Bool(_) => 1,
            GhostVal::Int(_) => 2,
            GhostVal::Float(_) => 3,
            GhostVal::Text(_) => 4,
            GhostVal::Tuple(_) => 5,
            GhostVal::List(_) => 6,
            GhostVal::Set(_) => 7,
            GhostVal::Map(_) => 8,
            GhostVal::Enum { .. } => 9,
            GhostVal::Record { .. } => 10,
            GhostVal::Bytes(_) => 11,
        }
    }

    fn as_int(&self) -> Result<i128, String> {
        match self {
            GhostVal::Int(n) => Ok(*n),
            GhostVal::Bool(b) => Ok(if *b { 1 } else { 0 }),
            other => Err(format!("expected Int in ghost predicate, got {:?}", other)),
        }
    }

    fn as_bool(&self) -> Result<bool, String> {
        match self {
            GhostVal::Bool(b) => Ok(*b),
            other => Err(format!("expected Bool in ghost predicate, got {:?}", other)),
        }
    }

    fn to_mir_value(&self) -> Result<MirValue, String> {
        Ok(match self {
            GhostVal::Bool(b) => MirValue::Bool(*b),
            GhostVal::Int(n) => {
                let i = i64::try_from(*n).map_err(|_| {
                    format!(
                        "ghost predicate integer `{}` exceeds i64 range when converted to MirValue",
                        n
                    )
                })?;
                MirValue::Int(i)
            }
            GhostVal::Float(x) => MirValue::Float(*x),
            GhostVal::Text(s) => MirValue::Text(s.clone()),
            GhostVal::Unit => MirValue::Unit,
            GhostVal::Bytes(b) => MirValue::Bytes(b.clone()),
            GhostVal::Tuple(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.to_mir_value()?);
                }
                MirValue::Tuple(out)
            }
            GhostVal::List(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.to_mir_value()?);
                }
                MirValue::List(out)
            }
            GhostVal::Record { name, fields } => {
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(k.clone(), v.to_mir_value()?);
                }
                MirValue::Record {
                    name: name.clone(),
                    fields: out,
                }
            }
            GhostVal::Enum {
                enum_name,
                variant,
                fields,
            } => {
                let mut out = Vec::with_capacity(fields.len());
                for f in fields {
                    out.push(f.to_mir_value()?);
                }
                MirValue::Enum {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    fields: out,
                }
            }
            GhostVal::Map(m) => {
                let mut out = BTreeMap::new();
                for (k, v) in m {
                    out.insert(k.to_mir_value()?, v.to_mir_value()?);
                }
                MirValue::Map(out)
            }
            GhostVal::Set(s) => {
                let mut out = BTreeSet::new();
                for v in s {
                    out.insert(v.to_mir_value()?);
                }
                MirValue::Set(out)
            }
        })
    }
}

impl PartialEq for GhostVal {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for GhostVal {}
impl PartialOrd for GhostVal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for GhostVal {
    fn cmp(&self, other: &Self) -> Ordering {
        let ord = self.tag_rank().cmp(&other.tag_rank());
        if ord != Ordering::Equal {
            return ord;
        }
        match (self, other) {
            (GhostVal::Unit, GhostVal::Unit) => Ordering::Equal,
            (GhostVal::Bool(a), GhostVal::Bool(b)) => a.cmp(b),
            (GhostVal::Int(a), GhostVal::Int(b)) => a.cmp(b),
            (GhostVal::Float(a), GhostVal::Float(b)) => a.to_bits().cmp(&b.to_bits()),
            (GhostVal::Text(a), GhostVal::Text(b)) => a.cmp(b),
            (GhostVal::Bytes(a), GhostVal::Bytes(b)) => a.cmp(b),
            (GhostVal::Tuple(a), GhostVal::Tuple(b)) | (GhostVal::List(a), GhostVal::List(b)) => {
                a.cmp(b)
            }
            (GhostVal::Set(a), GhostVal::Set(b)) => a.cmp(b),
            (GhostVal::Map(a), GhostVal::Map(b)) => a.cmp(b),
            (
                GhostVal::Enum {
                    enum_name: ea,
                    variant: va,
                    fields: fa,
                },
                GhostVal::Enum {
                    enum_name: eb,
                    variant: vb,
                    fields: fb,
                },
            ) => {
                // Compare by variant + payload (also tolerant if one side has empty enum_name)
                let ev_ord = if ea.is_empty() || eb.is_empty() {
                    Ordering::Equal
                } else {
                    ea.cmp(eb)
                };
                ev_ord.then_with(|| va.cmp(vb)).then_with(|| fa.cmp(fb))
            }
            (
                GhostVal::Record {
                    name: na,
                    fields: fa,
                },
                GhostVal::Record {
                    name: nb,
                    fields: fb,
                },
            ) => na.cmp(nb).then_with(|| fa.cmp(fb)),
            _ => Ordering::Equal,
        }
    }
}

enum ControlFlow {
    Val(GhostVal),
    Return(GhostVal),
    Break,
    Continue,
}

/// Program-level environment for evaluating `ghost pure fn` model-check predicates
/// (invariants and witnesses) in mathematical ℤ (`i128`).
pub(super) struct GhostPredEnv {
    fns: BTreeMap<String, FnDecl>,
    /// `(TypeName, method_name) -> qualified key in `fns``
    methods: BTreeMap<(String, String), String>,
    /// `EnumName -> (variant_name -> discriminant)`
    enum_discriminants: BTreeMap<String, BTreeMap<String, i128>>,
    /// Unqualified variant name -> unique `(enum_name, arity)` when unambiguous
    variant_lookup: BTreeMap<String, Vec<(String, usize)>>,
    /// `@distinct` type names (so `T.from(x)` / `T.new(x)` / `.raw()` are transparent)
    distinct_types: BTreeSet<String>,
    /// Record fields whose type resolves to `UInt64` (so `MirValue::Int(i64)` converts via `u64`)
    u64_record_fields: BTreeSet<(String, String)>,
    /// Top-level `const` declarations
    consts: BTreeMap<String, Expr>,
}

impl GhostPredEnv {
    pub(super) fn from_program(program: &Program) -> Self {
        let mut aliases: BTreeMap<String, TypeExpr> = BTreeMap::new();
        let mut distinct_types: BTreeSet<String> = BTreeSet::new();
        for item in &program.items {
            if let Item::TypeAlias(ta) = item {
                if ta.type_params.is_empty() {
                    aliases.insert(ta.name.clone(), ta.base.clone());
                }
                if ta.is_distinct || ta.attrs.iter().any(|a| a.name == "distinct") {
                    distinct_types.insert(ta.name.clone());
                }
            }
        }
        let is_u64_ty = |ty: &TypeExpr| -> bool {
            let mut cur = ty;
            for _ in 0..8 {
                if let TypeExpr::Named { name, args, .. } = cur {
                    if name == "UInt64" && args.is_empty() {
                        return true;
                    }
                    if args.is_empty() {
                        if let Some(next) = aliases.get(name) {
                            cur = next;
                            continue;
                        }
                    }
                }
                break;
            }
            false
        };

        let mut fns = BTreeMap::new();
        let mut methods = BTreeMap::new();
        let mut enum_discriminants: BTreeMap<String, BTreeMap<String, i128>> = BTreeMap::new();
        let mut variant_lookup: BTreeMap<String, Vec<(String, usize)>> = BTreeMap::new();
        let mut u64_record_fields = BTreeSet::new();
        let mut consts = BTreeMap::new();

        for item in &program.items {
            match item {
                Item::Fn(f) => {
                    fns.insert(f.name.clone(), f.clone());
                }
                Item::Impl(imp) => {
                    let tname = imp.target_ty.display_name();
                    for m in &imp.methods {
                        let qname = format!("{}.{}", tname, m.name);
                        methods.insert((tname.clone(), m.name.clone()), qname.clone());
                        fns.insert(qname, m.clone());
                    }
                }
                Item::Record(r) => {
                    for f in &r.fields {
                        if is_u64_ty(&f.ty) {
                            u64_record_fields.insert((r.name.clone(), f.name.clone()));
                        }
                    }
                }
                Item::Enum(en) => {
                    let mut disc_map = BTreeMap::new();
                    let mut next_disc: i128 = 0;
                    for v in &en.variants {
                        let d = v.discriminant.map(|x| x as i128).unwrap_or(next_disc);
                        disc_map.insert(v.name.clone(), d);
                        next_disc = d.saturating_add(1);
                        variant_lookup
                            .entry(v.name.clone())
                            .or_default()
                            .push((en.name.clone(), v.fields.len()));
                    }
                    enum_discriminants.insert(en.name.clone(), disc_map);
                }
                Item::Const(c) => {
                    consts.insert(c.name.clone(), c.value.clone());
                }
                _ => {}
            }
        }

        Self {
            fns,
            methods,
            enum_discriminants,
            variant_lookup,
            distinct_types,
            u64_record_fields,
            consts,
        }
    }

    pub(super) fn is_ghost_fn(&self, fn_name: &str) -> bool {
        self.fns.get(fn_name).is_some_and(|f| f.is_ghost)
    }

    /// Validates an invariant or witness predicate that may be either a lowered MIR `pure fn`
    /// OR a 0-byte erased `ghost pure fn` (evaluated in mathematical ℤ).
    pub(super) fn check_pred_ready(
        &self,
        mir: &taut_mir::MirProgram,
        fn_meta: &BTreeMap<String, (bool, usize, Span)>,
        fn_name: &str,
        allowed_arities: &[usize],
        fallback_span: Span,
        role: &str,
    ) -> Result<(usize, Span), (Span, String)> {
        let (is_pure, arity, span) = fn_meta.get(fn_name).copied().ok_or_else(|| {
            (
                fallback_span,
                format!("`@verify.model_check` {} function `{}` not found", role, fn_name),
            )
        })?;
        if !is_pure {
            return Err((
                span,
                format!(
                    "`@verify.model_check` {} function `{}` must be declared `pure fn`",
                    role, fn_name
                ),
            ));
        }
        if !allowed_arities.contains(&arity) {
            return Err((
                span,
                format!(
                    "`@verify.model_check` {} function `{}` has {} param(s), expected one of {:?}",
                    role, fn_name, arity, allowed_arities
                ),
            ));
        }
        if let Some(f) = self.fns.get(fn_name)
            && f.is_ghost
        {
            if !f.type_params.is_empty() {
                return Err((
                    span,
                    format!(
                        "`@verify.model_check` ghost {} function `{}` cannot be generic",
                        role, fn_name
                    ),
                ));
            }
            return Ok((arity, span));
        }
        let mf = mir
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .ok_or_else(|| {
                (
                    span,
                    format!(
                        "`@verify.model_check` {} function `{}` was not lowered to MIR (generic function unsupported)",
                        role, fn_name
                    ),
                )
            })?;
        if let Err(errs) = taut_mir::verify_mir_fn(mf) {
            let joined = errs
                .into_iter()
                .map(|e| e.message)
                .collect::<Vec<_>>()
                .join("; ");
            return Err((
                span,
                format!("MIR IR verification failed for `{}`: {}", fn_name, joined),
            ));
        }
        Ok((arity, span))
    }

    /// Evaluates a model-check invariant or witness predicate:
    /// - If `fn_name` is a `ghost pure fn`, runs in exact mathematical ℤ (`i128`).
    /// - Otherwise delegates directly to `taut_mir::eval_mir_fn`.
    pub(super) fn eval_pred(
        &self,
        mir: &taut_mir::MirProgram,
        fn_name: &str,
        args: &[MirValue],
    ) -> Result<MirValue, String> {
        if self.is_ghost_fn(fn_name) {
            let g_args: Vec<GhostVal> = args.iter().map(|v| self.from_mir_val(v, false)).collect();
            let res = self.eval_fn_call(fn_name, &g_args, 0)?;
            res.to_mir_value()
        } else {
            taut_mir::eval_mir_fn(mir, fn_name, args)
        }
    }

    fn from_mir_val(&self, v: &MirValue, as_u64: bool) -> GhostVal {
        match v {
            MirValue::Int(n) => {
                if as_u64 {
                    GhostVal::Int((*n as u64) as i128)
                } else {
                    GhostVal::Int(*n as i128)
                }
            }
            MirValue::Bool(b) => GhostVal::Bool(*b),
            MirValue::Float(x) => GhostVal::Float(*x),
            MirValue::Text(s) => GhostVal::Text(s.clone()),
            MirValue::Unit => GhostVal::Unit,
            MirValue::Bytes(b) => GhostVal::Bytes(b.clone()),
            MirValue::BytesSlice { data, start, len } => {
                let end = start.saturating_add(*len).min(data.len());
                let slice = if *start <= end {
                    data[*start..end].to_vec()
                } else {
                    Vec::new()
                };
                GhostVal::Bytes(slice)
            }
            MirValue::Tuple(xs) => {
                GhostVal::Tuple(xs.iter().map(|x| self.from_mir_val(x, false)).collect())
            }
            MirValue::List(xs) => {
                GhostVal::List(xs.iter().map(|x| self.from_mir_val(x, false)).collect())
            }
            MirValue::Record { name, fields } => {
                let mut gfields = BTreeMap::new();
                for (k, fv) in fields {
                    let u64_f = self.u64_record_fields.contains(&(name.clone(), k.clone()));
                    gfields.insert(k.clone(), self.from_mir_val(fv, u64_f));
                }
                GhostVal::Record {
                    name: name.clone(),
                    fields: gfields,
                }
            }
            MirValue::Enum {
                enum_name,
                variant,
                fields,
            } => GhostVal::Enum {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                fields: fields.iter().map(|x| self.from_mir_val(x, false)).collect(),
            },
            MirValue::Map(m) => GhostVal::Map(
                m.iter()
                    .map(|(k, val)| (self.from_mir_val(k, false), self.from_mir_val(val, false)))
                    .collect(),
            ),
            MirValue::Set(s) => {
                GhostVal::Set(s.iter().map(|x| self.from_mir_val(x, false)).collect())
            }
        }
    }

    fn eval_fn_call(
        &self,
        fn_name: &str,
        args: &[GhostVal],
        depth: usize,
    ) -> Result<GhostVal, String> {
        if depth >= MAX_CALL_DEPTH {
            return Err(format!(
                "ghost predicate call depth exceeded {} while calling `{}`",
                MAX_CALL_DEPTH, fn_name
            ));
        }
        let f = self
            .fns
            .get(fn_name)
            .ok_or_else(|| format!("unknown function `{}` in ghost predicate", fn_name))?;
        if f.params.len() != args.len() {
            return Err(format!(
                "function `{}` expects {} arg(s), got {}",
                fn_name,
                f.params.len(),
                args.len()
            ));
        }
        let mut env: BTreeMap<String, GhostVal> = BTreeMap::new();
        for (p, a) in f.params.iter().zip(args.iter()) {
            env.insert(p.name.clone(), a.clone());
        }
        match self.eval_block(&f.body, &mut env, depth + 1)? {
            ControlFlow::Val(v) | ControlFlow::Return(v) => Ok(v),
            ControlFlow::Break | ControlFlow::Continue => {
                Err(format!("unexpected loop control flow escaping `{}`", fn_name))
            }
        }
    }

    fn eval_block(
        &self,
        block: &Block,
        env: &mut BTreeMap<String, GhostVal>,
        depth: usize,
    ) -> Result<ControlFlow, String> {
        for stmt in &block.stmts {
            match self.eval_stmt(stmt, env, depth)? {
                ControlFlow::Val(_) => {}
                cf @ (ControlFlow::Return(_) | ControlFlow::Break | ControlFlow::Continue) => {
                    return Ok(cf);
                }
            }
        }
        if let Some(tail) = &block.tail {
            let v = self.eval_expr(tail, env, depth)?;
            Ok(ControlFlow::Val(v))
        } else {
            Ok(ControlFlow::Val(GhostVal::Unit))
        }
    }

    fn eval_stmt(
        &self,
        stmt: &Stmt,
        env: &mut BTreeMap<String, GhostVal>,
        depth: usize,
    ) -> Result<ControlFlow, String> {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let v = self.eval_expr(value, env, depth)?;
                if name != "_" {
                    env.insert(name.clone(), v);
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::LetTuple { names, value, .. } => {
                let v = self.eval_expr(value, env, depth)?;
                let GhostVal::Tuple(xs) = v else {
                    return Err("tuple destructuring on non-tuple in ghost predicate".into());
                };
                if xs.len() != names.len() {
                    return Err("tuple destructuring arity mismatch in ghost predicate".into());
                }
                for (n, elem) in names.iter().zip(xs) {
                    if n != "_" {
                        env.insert(n.clone(), elem);
                    }
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::LetRecord { fields, value, .. } => {
                let v = self.eval_expr(value, env, depth)?;
                let GhostVal::Record {
                    fields: rfields, ..
                } = v
                else {
                    return Err("record destructuring on non-record in ghost predicate".into());
                };
                for (fname, bname, _) in fields {
                    let fv = rfields.get(fname).cloned().ok_or_else(|| {
                        format!("missing field `{}` in ghost record destructuring", fname)
                    })?;
                    if bname != "_" {
                        env.insert(bname.clone(), fv);
                    }
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::Assign {
                target, op, value, ..
            } => {
                let rhs = self.eval_expr(value, env, depth)?;
                let apply_op = |cur: GhostVal, rhs: GhostVal| -> Result<GhostVal, String> {
                    match op {
                        AssignOp::Set => Ok(rhs),
                        AssignOp::AddSet => self.eval_binop(BinOp::Add, cur, rhs),
                        AssignOp::SubSet => self.eval_binop(BinOp::Sub, cur, rhs),
                        AssignOp::MulSet => self.eval_binop(BinOp::Mul, cur, rhs),
                        AssignOp::DivSet => self.eval_binop(BinOp::Div, cur, rhs),
                        AssignOp::BitAndSet => self.eval_binop(BinOp::BitAnd, cur, rhs),
                        AssignOp::BitOrSet => self.eval_binop(BinOp::BitOr, cur, rhs),
                        AssignOp::BitXorSet => self.eval_binop(BinOp::BitXor, cur, rhs),
                        AssignOp::ShlSet => self.eval_binop(BinOp::Shl, cur, rhs),
                        AssignOp::ShrSet => self.eval_binop(BinOp::Shr, cur, rhs),
                    }
                };
                match &target.kind {
                    ExprKind::Ident(name) => {
                        let new_val = if *op == AssignOp::Set {
                            rhs
                        } else {
                            let cur = env.get(name).cloned().ok_or_else(|| {
                                format!("unbound variable `{}` in ghost assignment", name)
                            })?;
                            apply_op(cur, rhs)?
                        };
                        env.insert(name.clone(), new_val);
                        Ok(ControlFlow::Val(GhostVal::Unit))
                    }
                    ExprKind::Field {
                        target: obj,
                        field,
                    } => {
                        if let ExprKind::Ident(root) = &obj.kind {
                            let cur_opt = env.get(root).and_then(|v| match v {
                                GhostVal::Record { fields, .. } => fields.get(field).cloned(),
                                _ => None,
                            });
                            let new_val = if *op == AssignOp::Set {
                                rhs
                            } else {
                                let cur = cur_opt.ok_or_else(|| {
                                    format!("unknown field `{}` in ghost assignment", field)
                                })?;
                                apply_op(cur, rhs)?
                            };
                            if let Some(GhostVal::Record { fields, .. }) = env.get_mut(root) {
                                fields.insert(field.clone(), new_val);
                                return Ok(ControlFlow::Val(GhostVal::Unit));
                            }
                        }
                        Err(format!(
                            "unsupported field assignment `{}` in ghost predicate",
                            field
                        ))
                    }
                    ExprKind::Index {
                        target: obj,
                        index,
                    } => {
                        let idx_v = self.eval_expr(index, env, depth)?;
                        if let ExprKind::Ident(root) = &obj.kind {
                            match env.get_mut(root) {
                                Some(GhostVal::List(xs)) => {
                                    let i = idx_v.as_int()?;
                                    if i < 0 || (i as usize) >= xs.len() {
                                        return Err(format!(
                                            "index {} out of bounds in ghost predicate",
                                            i
                                        ));
                                    }
                                    let cur = xs[i as usize].clone();
                                    xs[i as usize] = apply_op(cur, rhs)?;
                                    return Ok(ControlFlow::Val(GhostVal::Unit));
                                }
                                Some(GhostVal::Map(m)) => {
                                    let new_val = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cur = m.get(&idx_v).cloned().ok_or_else(|| {
                                            "missing map key in compound ghost assignment"
                                                .to_string()
                                        })?;
                                        apply_op(cur, rhs)?
                                    };
                                    m.insert(idx_v, new_val);
                                    return Ok(ControlFlow::Val(GhostVal::Unit));
                                }
                                _ => {}
                            }
                        }
                        Err("unsupported index assignment in ghost predicate".into())
                    }
                    _ => Err("unsupported assignment target in ghost predicate".into()),
                }
            }
            Stmt::Return { value, .. } => {
                let v = match value {
                    Some(e) => self.eval_expr(e, env, depth)?,
                    None => GhostVal::Unit,
                };
                Ok(ControlFlow::Return(v))
            }
            Stmt::Break { .. } => Ok(ControlFlow::Break),
            Stmt::Continue { .. } => Ok(ControlFlow::Continue),
            Stmt::Expr { expr: e, .. } => {
                let v = self.eval_expr(e, env, depth)?;
                Ok(ControlFlow::Val(v))
            }
            Stmt::While { cond, body, .. } => {
                let mut steps = 0usize;
                loop {
                    steps += 1;
                    if steps > MAX_LOOP_ITERS {
                        return Err(format!(
                            "ghost predicate `while` loop exceeded {} iterations",
                            MAX_LOOP_ITERS
                        ));
                    }
                    if !self.eval_expr(cond, env, depth)?.as_bool()? {
                        break;
                    }
                    match self.eval_block(body, env, depth)? {
                        ControlFlow::Val(_) | ControlFlow::Continue => {}
                        ControlFlow::Break => break,
                        ret @ ControlFlow::Return(_) => return Ok(ret),
                    }
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::For {
                binding,
                iter,
                body,
                ..
            } => {
                let items: Vec<GhostVal> = match &iter.kind {
                    ExprKind::Range { start, end } => {
                        let lo = self.eval_expr(start, env, depth)?.as_int()?;
                        let hi = self.eval_expr(end, env, depth)?.as_int()?;
                        if hi > lo && (hi - lo) as u128 > MAX_LOOP_ITERS as u128 {
                            return Err(format!(
                                "ghost predicate `for` range {}..{} exceeds {} iterations",
                                lo, hi, MAX_LOOP_ITERS
                            ));
                        }
                        (lo..hi).map(GhostVal::Int).collect()
                    }
                    _ => match self.eval_expr(iter, env, depth)? {
                        GhostVal::List(xs) => xs,
                        GhostVal::Set(s) => s.into_iter().collect(),
                        other => {
                            return Err(format!(
                                "unsupported `for` iterable `{:?}` in ghost predicate",
                                other
                            ));
                        }
                    },
                };
                for item in items {
                    match binding {
                        ForBinding::Ident(var) => {
                            if var != "_" {
                                env.insert(var.clone(), item);
                            }
                        }
                        ForBinding::Tuple(names) => {
                            let GhostVal::Tuple(xs) = item else {
                                return Err(
                                    "tuple `for` binding on non-tuple element in ghost predicate"
                                        .into(),
                                );
                            };
                            if xs.len() != names.len() {
                                return Err(
                                    "tuple `for` binding arity mismatch in ghost predicate".into(),
                                );
                            }
                            for (n, v) in names.iter().zip(xs) {
                                if n != "_" {
                                    env.insert(n.clone(), v);
                                }
                            }
                        }
                    }
                    match self.eval_block(body, env, depth)? {
                        ControlFlow::Val(_) | ControlFlow::Continue => {}
                        ControlFlow::Break => break,
                        ret @ ControlFlow::Return(_) => return Ok(ret),
                    }
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::Assert { cond, .. } => {
                let ok = self.eval_expr(cond, env, depth)?.as_bool()?;
                if !ok {
                    return Err("assert failed inside ghost predicate".into());
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::Ghost { body, .. } | Stmt::Phase { body, .. } => {
                self.eval_block(body, env, depth)
            }
            Stmt::Defer { .. } => Ok(ControlFlow::Val(GhostVal::Unit)),
        }
    }

    fn eval_expr(
        &self,
        expr: &Expr,
        env: &mut BTreeMap<String, GhostVal>,
        depth: usize,
    ) -> Result<GhostVal, String> {
        match &expr.kind {
            ExprKind::Int(n) => Ok(GhostVal::Int(*n as i128)),
            ExprKind::Float(x) => Ok(GhostVal::Float(*x)),
            ExprKind::Bool(b) => Ok(GhostVal::Bool(*b)),
            ExprKind::Str(s) => Ok(GhostVal::Text(s.clone())),
            ExprKind::ByteStr(b) | ExprKind::CStr(b) => Ok(GhostVal::Bytes(b.clone())),
            ExprKind::UnitValue { value, unit } => {
                Ok(GhostVal::Int(unit_value_scaled(*value, unit) as i128))
            }
            ExprKind::Ident(name) => {
                if let Some(v) = env.get(name) {
                    return Ok(v.clone());
                }
                if name == "None" {
                    return Ok(GhostVal::Enum {
                        enum_name: "Option".into(),
                        variant: "None".into(),
                        fields: Vec::new(),
                    });
                }
                if let Some(cexpr) = self.consts.get(name) {
                    let mut cenv = BTreeMap::new();
                    return self.eval_expr(cexpr, &mut cenv, depth + 1);
                }
                if let Some(cands) = self.variant_lookup.get(name) {
                    if cands.len() == 1 && cands[0].1 == 0 {
                        return Ok(GhostVal::Enum {
                            enum_name: cands[0].0.clone(),
                            variant: name.clone(),
                            fields: Vec::new(),
                        });
                    }
                }
                Err(format!("unbound identifier `{}` in ghost predicate", name))
            }
            ExprKind::Unary { op, expr: inner } => {
                let v = self.eval_expr(inner, env, depth)?;
                match op {
                    UnOp::Neg => match v {
                        GhostVal::Int(n) => n
                            .checked_neg()
                            .map(GhostVal::Int)
                            .ok_or_else(|| "i128 negation overflow in ghost predicate".into()),
                        GhostVal::Float(x) => Ok(GhostVal::Float(-x)),
                        other => Err(format!("cannot negate `{:?}` in ghost predicate", other)),
                    },
                    UnOp::Not => Ok(GhostVal::Bool(!v.as_bool()?)),
                    UnOp::BitNot => Ok(GhostVal::Int(!v.as_int()?)),
                }
            }
            ExprKind::Binary { op, left, right } => {
                // Short-circuit logical ops
                match op {
                    BinOp::And => {
                        let l = self.eval_expr(left, env, depth)?.as_bool()?;
                        if !l {
                            return Ok(GhostVal::Bool(false));
                        }
                        return Ok(GhostVal::Bool(self.eval_expr(right, env, depth)?.as_bool()?));
                    }
                    BinOp::Or => {
                        let l = self.eval_expr(left, env, depth)?.as_bool()?;
                        if l {
                            return Ok(GhostVal::Bool(true));
                        }
                        return Ok(GhostVal::Bool(self.eval_expr(right, env, depth)?.as_bool()?));
                    }
                    BinOp::Implies => {
                        let l = self.eval_expr(left, env, depth)?.as_bool()?;
                        if !l {
                            return Ok(GhostVal::Bool(true));
                        }
                        return Ok(GhostVal::Bool(self.eval_expr(right, env, depth)?.as_bool()?));
                    }
                    _ => {}
                }
                let lv = self.eval_expr(left, env, depth)?;
                let rv = self.eval_expr(right, env, depth)?;
                self.eval_binop(*op, lv, rv)
            }
            ExprKind::Field { target, field } => {
                // Check `Enum.Variant` unit constructor first
                if let ExprKind::Ident(en_name) = &target.kind {
                    if let Some(dmap) = self.enum_discriminants.get(en_name) {
                        if dmap.contains_key(field) && !env.contains_key(en_name) {
                            return Ok(GhostVal::Enum {
                                enum_name: en_name.clone(),
                                variant: field.clone(),
                                fields: Vec::new(),
                            });
                        }
                    }
                }
                let tv = self.eval_expr(target, env, depth)?;
                match tv {
                    GhostVal::Record { fields, name } => fields.get(field).cloned().ok_or_else(|| {
                        format!(
                            "unknown field `{}` on record `{}` in ghost predicate",
                            field, name
                        )
                    }),
                    GhostVal::Tuple(xs) => {
                        let idx = field.parse::<usize>().map_err(|_| {
                            format!("invalid tuple field `{}` in ghost predicate", field)
                        })?;
                        xs.get(idx).cloned().ok_or_else(|| {
                            format!("tuple index {} out of bounds in ghost predicate", idx)
                        })
                    }
                    GhostVal::Bytes(b) if field == "len" => Ok(GhostVal::Int(b.len() as i128)),
                    other => Err(format!(
                        "cannot access field `{}` on `{:?}` in ghost predicate",
                        field, other
                    )),
                }
            }
            ExprKind::TupleIndex { target, index } => {
                let tv = self.eval_expr(target, env, depth)?;
                match tv {
                    GhostVal::Tuple(xs) => xs.get(*index).cloned().ok_or_else(|| {
                        format!("tuple index {} out of bounds in ghost predicate", index)
                    }),
                    other => Err(format!(
                        "tuple index .{} on non-tuple `{:?}` in ghost predicate",
                        index, other
                    )),
                }
            }
            ExprKind::Index { target, index } => {
                let tv = self.eval_expr(target, env, depth)?;
                let iv = self.eval_expr(index, env, depth)?;
                match tv {
                    GhostVal::List(xs) => {
                        let i = iv.as_int()?;
                        if i < 0 || (i as usize) >= xs.len() {
                            return Err(format!(
                                "list index {} out of bounds (len={}) in ghost predicate",
                                i,
                                xs.len()
                            ));
                        }
                        Ok(xs[i as usize].clone())
                    }
                    GhostVal::Bytes(b) => {
                        let i = iv.as_int()?;
                        if i < 0 || (i as usize) >= b.len() {
                            return Err(format!("bytes index {} out of bounds in ghost predicate", i));
                        }
                        Ok(GhostVal::Int(b[i as usize] as i128))
                    }
                    GhostVal::Map(m) => m
                        .get(&iv)
                        .cloned()
                        .ok_or_else(|| format!("map key `{:?}` not found in ghost predicate", iv)),
                    other => Err(format!(
                        "cannot index `{:?}` in ghost predicate",
                        other
                    )),
                }
            }
            ExprKind::Tuple(es) => {
                let mut out = Vec::with_capacity(es.len());
                for e in es {
                    out.push(self.eval_expr(e, env, depth)?);
                }
                Ok(GhostVal::Tuple(out))
            }
            ExprKind::List(es) => {
                let mut out = Vec::with_capacity(es.len());
                for e in es {
                    out.push(self.eval_expr(e, env, depth)?);
                }
                Ok(GhostVal::List(out))
            }
            ExprKind::ArrayRepeat { value, len } => {
                let v = self.eval_expr(value, env, depth)?;
                Ok(GhostVal::List(vec![v; *len]))
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let mut map = BTreeMap::new();
                for (k, e) in fields {
                    map.insert(k.clone(), self.eval_expr(e, env, depth)?);
                }
                Ok(GhostVal::Record {
                    name: name.clone(),
                    fields: map,
                })
            }
            ExprKind::RecordUpdate {
                name, base, fields, ..
            } => {
                let GhostVal::Record {
                    fields: mut map,
                    name: bname,
                } = self.eval_expr(base, env, depth)?
                else {
                    return Err("record update base is not a record in ghost predicate".into());
                };
                for (k, e) in fields {
                    map.insert(k.clone(), self.eval_expr(e, env, depth)?);
                }
                Ok(GhostVal::Record {
                    name: if name.is_empty() { bname } else { name.clone() },
                    fields: map,
                })
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                if self.eval_expr(cond, env, depth)?.as_bool()? {
                    let mut inner = env.clone();
                    match self.eval_block(then_block, &mut inner, depth)? {
                        ControlFlow::Val(v) => Ok(v),
                        _ => Err("unsupported control flow in `if` expr inside ghost predicate".into()),
                    }
                } else if let Some(eb) = else_branch {
                    self.eval_expr(eb, env, depth)
                } else {
                    Ok(GhostVal::Unit)
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                let mut inner = env.clone();
                match self.eval_block(b, &mut inner, depth)? {
                    ControlFlow::Val(v) | ControlFlow::Return(v) => Ok(v),
                    _ => Err("unsupported loop control flow in block expr inside ghost predicate".into()),
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let sv = self.eval_expr(scrutinee, env, depth)?;
                for arm in arms {
                    for pat in &arm.patterns {
                        let mut bindings = BTreeMap::new();
                        if self.match_pattern(pat, &sv, &mut bindings, depth)? {
                            let mut arm_env = env.clone();
                            arm_env.extend(bindings);
                            if let Some(g) = &arm.guard {
                                if !self.eval_expr(g, &mut arm_env, depth)?.as_bool()? {
                                    continue;
                                }
                            }
                            return self.eval_expr(&arm.body, &mut arm_env, depth);
                        }
                    }
                }
                Err("non-exhaustive match in ghost predicate".into())
            }
            ExprKind::Cast { expr: inner, ty } => {
                let v = self.eval_expr(inner, env, depth)?;
                match ty.display_name().as_str() {
                    "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "UInt64" | "UInt32"
                    | "UInt16" | "UInt8" | "Byte" => match v {
                        GhostVal::Int(n) => Ok(GhostVal::Int(n)),
                        GhostVal::Bool(b) => Ok(GhostVal::Int(if b { 1 } else { 0 })),
                        GhostVal::Float(x) => Ok(GhostVal::Int(x as i128)),
                        other => Err(format!("cannot cast `{:?}` to integer in ghost predicate", other)),
                    },
                    "Float" | "Float64" | "Float32" => match v {
                        GhostVal::Int(n) => Ok(GhostVal::Float(n as f64)),
                        GhostVal::Float(x) => Ok(GhostVal::Float(x)),
                        other => Err(format!("cannot cast `{:?}` to float in ghost predicate", other)),
                    },
                    "Bool" => match v {
                        GhostVal::Bool(b) => Ok(GhostVal::Bool(b)),
                        GhostVal::Int(n) => Ok(GhostVal::Bool(n != 0)),
                        other => Err(format!("cannot cast `{:?}` to Bool in ghost predicate", other)),
                    },
                    _ => Ok(v),
                }
            }
            ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                lo,
                hi,
                body,
                ..
            } => {
                if var_ty.is_some() {
                    return Err(
                        "unbounded quantifier inside `@verify.model_check` ghost predicate cannot be executed finitely (use bounded `forall i in lo..hi => ...`)"
                            .into(),
                    );
                }
                let lo_i = self.eval_expr(lo, env, depth)?.as_int()?;
                let hi_i = self.eval_expr(hi, env, depth)?.as_int()?;
                if hi_i > lo_i && (hi_i - lo_i) as u128 > MAX_LOOP_ITERS as u128 {
                    return Err(format!(
                        "quantifier range {}..{} exceeds {} iterations in ghost predicate",
                        lo_i, hi_i, MAX_LOOP_ITERS
                    ));
                }
                for i in lo_i..hi_i {
                    let mut qenv = env.clone();
                    qenv.insert(var.clone(), GhostVal::Int(i));
                    let ok = self.eval_expr(body, &mut qenv, depth)?.as_bool()?;
                    if *is_forall && !ok {
                        return Ok(GhostVal::Bool(false));
                    }
                    if !*is_forall && ok {
                        return Ok(GhostVal::Bool(true));
                    }
                }
                Ok(GhostVal::Bool(*is_forall))
            }
            ExprKind::Call { callee, args } => self.eval_call(callee, args, env, depth),
            ExprKind::GenericInst { expr: inner, .. } => self.eval_expr(inner, env, depth),
            ExprKind::Try(inner) => match self.eval_expr(inner, env, depth)? {
                GhostVal::Enum {
                    variant,
                    mut fields,
                    ..
                } if (variant == "Some" || variant == "Ok") && fields.len() == 1 => {
                    Ok(fields.remove(0))
                }
                other => Err(format!(
                    "`?` encountered `{:?}` in ghost predicate",
                    other
                )),
            },
            other => Err(format!(
                "unsupported expression `{:?}` in `@verify.model_check` ghost predicate",
                other
            )),
        }
    }

    fn eval_binop(&self, op: BinOp, lv: GhostVal, rv: GhostVal) -> Result<GhostVal, String> {
        match op {
            BinOp::Eq => Ok(GhostVal::Bool(lv == rv)),
            BinOp::Ne => Ok(GhostVal::Bool(lv != rv)),
            BinOp::Lt => Ok(GhostVal::Bool(lv < rv)),
            BinOp::Le => Ok(GhostVal::Bool(lv <= rv)),
            BinOp::Gt => Ok(GhostVal::Bool(lv > rv)),
            BinOp::Ge => Ok(GhostVal::Bool(lv >= rv)),
            BinOp::Concat => match (lv, rv) {
                (GhostVal::Text(mut a), GhostVal::Text(b)) => {
                    a.push_str(&b);
                    Ok(GhostVal::Text(a))
                }
                (GhostVal::List(mut a), GhostVal::List(b)) => {
                    a.extend(b);
                    Ok(GhostVal::List(a))
                }
                _ => Err("invalid `++` operands in ghost predicate".into()),
            },
            BinOp::Add => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => a
                    .checked_add(b)
                    .map(GhostVal::Int)
                    .ok_or_else(|| "i128 addition overflow in ghost predicate".into()),
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Float(a + b)),
                _ => Err("invalid `+` operands in ghost predicate".into()),
            },
            BinOp::Sub => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => a
                    .checked_sub(b)
                    .map(GhostVal::Int)
                    .ok_or_else(|| "i128 subtraction overflow in ghost predicate".into()),
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Float(a - b)),
                _ => Err("invalid `-` operands in ghost predicate".into()),
            },
            BinOp::Mul => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => a
                    .checked_mul(b)
                    .map(GhostVal::Int)
                    .ok_or_else(|| "i128 multiplication overflow in ghost predicate".into()),
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Float(a * b)),
                _ => Err("invalid `*` operands in ghost predicate".into()),
            },
            BinOp::Div => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => {
                    if b == 0 {
                        return Err("division by zero in ghost predicate".into());
                    }
                    a.checked_div(b)
                        .map(GhostVal::Int)
                        .ok_or_else(|| "i128 division overflow in ghost predicate".into())
                }
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Float(a / b)),
                _ => Err("invalid `/` operands in ghost predicate".into()),
            },
            BinOp::Mod => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => {
                    if b == 0 {
                        return Err("modulo by zero in ghost predicate".into());
                    }
                    a.checked_rem(b)
                        .map(GhostVal::Int)
                        .ok_or_else(|| "i128 modulo overflow in ghost predicate".into())
                }
                _ => Err("invalid `%` operands in ghost predicate".into()),
            },
            BinOp::BitAnd => Ok(GhostVal::Int(lv.as_int()? & rv.as_int()?)),
            BinOp::BitOr => Ok(GhostVal::Int(lv.as_int()? | rv.as_int()?)),
            BinOp::BitXor => Ok(GhostVal::Int(lv.as_int()? ^ rv.as_int()?)),
            BinOp::Shl => {
                let s = rv.as_int()?;
                if !(0..128).contains(&s) {
                    return Err(format!("invalid shift count {} in ghost predicate", s));
                }
                Ok(GhostVal::Int(lv.as_int()? << (s as u32)))
            }
            BinOp::Shr => {
                let s = rv.as_int()?;
                if !(0..128).contains(&s) {
                    return Err(format!("invalid shift count {} in ghost predicate", s));
                }
                Ok(GhostVal::Int(lv.as_int()? >> (s as u32)))
            }
            _ => Err(format!("unsupported binary op `{:?}` in ghost predicate", op)),
        }
    }

    fn eval_call(
        &self,
        callee: &Expr,
        args: &[CallArg],
        env: &mut BTreeMap<String, GhostVal>,
        depth: usize,
    ) -> Result<GhostVal, String> {
        let mut evaled: Vec<GhostVal> = Vec::with_capacity(args.len());
        for a in args {
            evaled.push(self.eval_expr(&a.value, env, depth)?);
        }

        // Unwrap GenericInst callee
        let callee_inner = match &callee.kind {
            ExprKind::GenericInst { expr, .. } => expr.as_ref(),
            _ => callee,
        };

        match &callee_inner.kind {
            ExprKind::Ident(name) => {
                match name.as_str() {
                    "len" if evaled.len() == 1 => return self.eval_len(&evaled[0]),
                    "abs" if evaled.len() == 1 => {
                        let n = evaled[0].as_int()?;
                        return n
                            .checked_abs()
                            .map(GhostVal::Int)
                            .ok_or_else(|| "abs overflow in ghost predicate".into());
                    }
                    "min" if evaled.len() == 2 => {
                        return Ok(if evaled[0] <= evaled[1] {
                            evaled[0].clone()
                        } else {
                            evaled[1].clone()
                        });
                    }
                    "max" if evaled.len() == 2 => {
                        return Ok(if evaled[0] >= evaled[1] {
                            evaled[0].clone()
                        } else {
                            evaled[1].clone()
                        });
                    }
                    "Some" if evaled.len() == 1 => {
                        return Ok(GhostVal::Enum {
                            enum_name: "Option".into(),
                            variant: "Some".into(),
                            fields: evaled,
                        });
                    }
                    "Ok" if evaled.len() == 1 => {
                        return Ok(GhostVal::Enum {
                            enum_name: "Result".into(),
                            variant: "Ok".into(),
                            fields: evaled,
                        });
                    }
                    "Err" if evaled.len() == 1 => {
                        return Ok(GhostVal::Enum {
                            enum_name: "Result".into(),
                            variant: "Err".into(),
                            fields: evaled,
                        });
                    }
                    _ => {}
                }
                if self.fns.contains_key(name) {
                    return self.eval_fn_call(name, &evaled, depth + 1);
                }
                if let Some(cands) = self.variant_lookup.get(name) {
                    if let Some((en_name, _)) = cands.iter().find(|(_, ar)| *ar == evaled.len()) {
                        return Ok(GhostVal::Enum {
                            enum_name: en_name.clone(),
                            variant: name.clone(),
                            fields: evaled,
                        });
                    }
                }
                Err(format!("unknown callee `{}` in ghost predicate", name))
            }
            ExprKind::Field { target, field } => {
                // Static calls: `Type.method(...)`, `Enum.Variant(...)`, `Distinct.from(x)`
                if let ExprKind::Ident(type_or_var) = &target.kind {
                    if !env.contains_key(type_or_var) {
                        // `@distinct` constructors `T.from(x)` / `T.new(x)`
                        if self.distinct_types.contains(type_or_var)
                            && (field == "from" || field == "new")
                            && evaled.len() == 1
                        {
                            return Ok(evaled.remove(0));
                        }
                        // Enum variant constructor `Enum.Variant(...)`
                        if let Some(dmap) = self.enum_discriminants.get(type_or_var) {
                            if dmap.contains_key(field) {
                                return Ok(GhostVal::Enum {
                                    enum_name: type_or_var.clone(),
                                    variant: field.clone(),
                                    fields: evaled,
                                });
                            }
                        }
                        // Static impl method `Type.method(...)`
                        let qname = format!("{}.{}", type_or_var, field);
                        if self.fns.contains_key(&qname) {
                            return self.eval_fn_call(&qname, &evaled, depth + 1);
                        }
                        if (type_or_var == "Option" && field == "Some" && evaled.len() == 1)
                            || (type_or_var == "Result"
                                && (field == "Ok" || field == "Err")
                                && evaled.len() == 1)
                        {
                            return Ok(GhostVal::Enum {
                                enum_name: type_or_var.clone(),
                                variant: field.clone(),
                                fields: evaled,
                            });
                        }
                    }
                }

                // Instance method call: `recv.method(args...)`
                let recv = self.eval_expr(target, env, depth)?;
                match field.as_str() {
                    "raw" if evaled.is_empty() => return Ok(recv),
                    "tag" if evaled.is_empty() => {
                        if let GhostVal::Enum {
                            enum_name, variant, ..
                        } = &recv
                        {
                            if let Some(d) = self
                                .enum_discriminants
                                .get(enum_name)
                                .and_then(|m| m.get(variant))
                            {
                                return Ok(GhostVal::Int(*d));
                            }
                            // Fallback search by variant name if `enum_name` was empty
                            for m in self.enum_discriminants.values() {
                                if let Some(d) = m.get(variant) {
                                    return Ok(GhostVal::Int(*d));
                                }
                            }
                        }
                        return Err(format!(
                            "cannot evaluate `.tag()` on `{:?}` in ghost predicate",
                            recv
                        ));
                    }
                    "len" if evaled.is_empty() => return self.eval_len(&recv),
                    "is_empty" if evaled.is_empty() => {
                        let GhostVal::Int(n) = self.eval_len(&recv)? else {
                            unreachable!()
                        };
                        return Ok(GhostVal::Bool(n == 0));
                    }
                    "contains" if evaled.len() == 1 => match &recv {
                        GhostVal::List(xs) => return Ok(GhostVal::Bool(xs.contains(&evaled[0]))),
                        GhostVal::Set(s) => return Ok(GhostVal::Bool(s.contains(&evaled[0]))),
                        GhostVal::Map(m) => return Ok(GhostVal::Bool(m.contains_key(&evaled[0]))),
                        _ => {}
                    },
                    "contains_key" if evaled.len() == 1 => {
                        if let GhostVal::Map(m) = &recv {
                            return Ok(GhostVal::Bool(m.contains_key(&evaled[0])));
                        }
                    }
                    "get" if evaled.len() == 1 => match &recv {
                        GhostVal::Map(m) => {
                            return Ok(match m.get(&evaled[0]) {
                                Some(v) => GhostVal::Enum {
                                    enum_name: "Option".into(),
                                    variant: "Some".into(),
                                    fields: vec![v.clone()],
                                },
                                None => GhostVal::Enum {
                                    enum_name: "Option".into(),
                                    variant: "None".into(),
                                    fields: Vec::new(),
                                },
                            });
                        }
                        GhostVal::List(xs) => {
                            let i = evaled[0].as_int()?;
                            return Ok(if i >= 0 && (i as usize) < xs.len() {
                                GhostVal::Enum {
                                    enum_name: "Option".into(),
                                    variant: "Some".into(),
                                    fields: vec![xs[i as usize].clone()],
                                }
                            } else {
                                GhostVal::Enum {
                                    enum_name: "Option".into(),
                                    variant: "None".into(),
                                    fields: Vec::new(),
                                }
                            });
                        }
                        _ => {}
                    },
                    "is_some" if evaled.is_empty() => {
                        if let GhostVal::Enum { variant, .. } = &recv {
                            return Ok(GhostVal::Bool(variant == "Some"));
                        }
                    }
                    "is_none" if evaled.is_empty() => {
                        if let GhostVal::Enum { variant, .. } = &recv {
                            return Ok(GhostVal::Bool(variant == "None"));
                        }
                    }
                    "is_ok" if evaled.is_empty() => {
                        if let GhostVal::Enum { variant, .. } = &recv {
                            return Ok(GhostVal::Bool(variant == "Ok"));
                        }
                    }
                    "is_err" if evaled.is_empty() => {
                        if let GhostVal::Enum { variant, .. } = &recv {
                            return Ok(GhostVal::Bool(variant == "Err"));
                        }
                    }
                    "unwrap" if evaled.is_empty() => {
                        if let GhostVal::Enum {
                            variant,
                            mut fields,
                            ..
                        } = recv
                        {
                            if (variant == "Some" || variant == "Ok") && fields.len() == 1 {
                                return Ok(fields.remove(0));
                            }
                            return Err(format!("unwrap called on `{}` in ghost predicate", variant));
                        }
                    }
                    _ => {}
                }

                // Dispatch `impl Type` method (including `@distinct` methods by scanning `methods`)
                let recv_ty = match &recv {
                    GhostVal::Record { name, .. } => Some(name.clone()),
                    GhostVal::Enum { enum_name, .. } if !enum_name.is_empty() => {
                        Some(enum_name.clone())
                    }
                    _ => None,
                };
                if let Some(tname) = recv_ty {
                    if let Some(qname) = self.methods.get(&(tname.clone(), field.clone())) {
                        let mut full_args = Vec::with_capacity(evaled.len() + 1);
                        full_args.push(recv);
                        full_args.extend(evaled);
                        return self.eval_fn_call(qname, &full_args, depth + 1);
                    }
                }
                // Unique method fallback (e.g., methods on `@distinct` scalar aliases)
                let matching: Vec<&String> = self
                    .methods
                    .iter()
                    .filter(|((_, m), q)| {
                        m == field
                            && self
                                .fns
                                .get(*q)
                                .is_some_and(|f| f.params.len() == evaled.len() + 1)
                    })
                    .map(|(_, q)| q)
                    .collect();
                if matching.len() == 1 {
                    let mut full_args = Vec::with_capacity(evaled.len() + 1);
                    full_args.push(recv);
                    full_args.extend(evaled);
                    return self.eval_fn_call(matching[0], &full_args, depth + 1);
                }

                Err(format!(
                    "unknown method `{}` on `{:?}` in ghost predicate",
                    field, recv
                ))
            }
            _ => Err("indirect call unsupported in ghost predicate".into()),
        }
    }

    fn eval_len(&self, v: &GhostVal) -> Result<GhostVal, String> {
        let n = match v {
            GhostVal::List(xs) => xs.len(),
            GhostVal::Set(s) => s.len(),
            GhostVal::Map(m) => m.len(),
            GhostVal::Text(s) => s.len(),
            GhostVal::Bytes(b) => b.len(),
            other => {
                return Err(format!(
                    "cannot take `.len()` of `{:?}` in ghost predicate",
                    other
                ));
            }
        };
        Ok(GhostVal::Int(n as i128))
    }

    fn match_pattern(
        &self,
        pat: &Pattern,
        val: &GhostVal,
        bindings: &mut BTreeMap<String, GhostVal>,
        depth: usize,
    ) -> Result<bool, String> {
        match pat {
            Pattern::Wildcard(_) => Ok(true),
            Pattern::Int(n, _) => Ok(matches!(val, GhostVal::Int(v) if *v == *n as i128)),
            Pattern::Bool(b, _) => Ok(matches!(val, GhostVal::Bool(v) if *v == *b)),
            Pattern::Str(s, _) => Ok(matches!(val, GhostVal::Text(v) if v == s)),
            Pattern::Ident(name, _) => {
                if name == "None" {
                    return Ok(matches!(val, GhostVal::Enum { variant, .. } if variant == "None"));
                }
                if let Some(cexpr) = self.consts.get(name) {
                    let mut cenv = BTreeMap::new();
                    let cv = self.eval_expr(cexpr, &mut cenv, depth + 1)?;
                    return Ok(*val == cv);
                }
                if self.variant_lookup.contains_key(name) {
                    if let GhostVal::Enum {
                        variant, fields, ..
                    } = val
                    {
                        if variant == name && fields.is_empty() {
                            return Ok(true);
                        }
                    }
                }
                if name != "_" {
                    bindings.insert(name.clone(), val.clone());
                }
                Ok(true)
            }
            Pattern::Variant { name, binding, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name);
                if let GhostVal::Enum {
                    variant, fields, ..
                } = val
                {
                    if variant != short {
                        return Ok(false);
                    }
                    if let Some(b) = binding {
                        if fields.len() != 1 {
                            return Ok(false);
                        }
                        if b != "_" {
                            bindings.insert(b.clone(), fields[0].clone());
                        }
                        return Ok(true);
                    }
                    return Ok(fields.is_empty());
                }
                Ok(false)
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name);
                if let GhostVal::Enum {
                    variant, fields, ..
                } = val
                {
                    if variant != short || fields.len() != patterns.len() {
                        return Ok(false);
                    }
                    for (p, fv) in patterns.iter().zip(fields.iter()) {
                        if !self.match_pattern(p, fv, bindings, depth)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                Ok(false)
            }
            Pattern::Tuple(pats, _) => {
                let GhostVal::Tuple(xs) = val else {
                    return Ok(false);
                };
                if xs.len() != pats.len() {
                    return Ok(false);
                }
                for (p, x) in pats.iter().zip(xs.iter()) {
                    if !self.match_pattern(p, x, bindings, depth)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Pattern::Record { fields, .. } => {
                let GhostVal::Record {
                    fields: rfields, ..
                } = val
                else {
                    return Ok(false);
                };
                for (fname, fpat) in fields {
                    let Some(fv) = rfields.get(fname) else {
                        return Ok(false);
                    };
                    if !self.match_pattern(fpat, fv, bindings, depth)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Pattern::Range {
                start,
                end,
                inclusive,
                ..
            } => {
                if let GhostVal::Int(n) = val {
                    let lo = *start as i128;
                    let hi = *end as i128;
                    Ok(if *inclusive {
                        *n >= lo && *n <= hi
                    } else {
                        *n >= lo && *n < hi
                    })
                } else {
                    Ok(false)
                }
            }
            Pattern::Bind { name, pat: inner, .. } => {
                if self.match_pattern(inner, val, bindings, depth)? {
                    if name != "_" {
                        bindings.insert(name.clone(), val.clone());
                    }
                    Ok(true)
                } else {
                    Ok(false)
                }
            }
            Pattern::ConstRange { .. } => {
                Err("unexpanded ConstRange pattern in ghost predicate".into())
            }
        }
    }
}
