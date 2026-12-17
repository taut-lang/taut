use super::*;
use crate::ast_subst::type_expr_contains_any_name;
use crate::ast_visit::{
    AstMutVisitor, AstVisitor, walk_block_mut, walk_expr, walk_expr_mut, walk_pattern,
    walk_pattern_mut, walk_stmt, walk_stmt_mut,
};

// =========================================================================
// Substitution & Type-Param Helpers
// =========================================================================

pub(super) fn type_mentions_type_params(ty: &TypeExpr, tps: &BTreeSet<String>) -> bool {
    type_expr_contains_any_name(ty, tps)
}

struct TypeParamsMentionVisitor<'a> {
    tps: &'a BTreeSet<String>,
    var_types: Option<&'a BTreeMap<String, TypeExpr>>,
    found: bool,
}

impl<'ast> AstVisitor<'ast> for TypeParamsMentionVisitor<'_> {
    fn visit_type_expr(&mut self, ty: &'ast TypeExpr) {
        if !self.found && type_expr_contains_any_name(ty, self.tps) {
            self.found = true;
        }
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if self.found {
            return;
        }
        match stmt {
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                self.visit_block(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.found {
            return;
        }
        match &expr.kind {
            ExprKind::Ident(s) => {
                if self.tps.contains(s)
                    || self
                        .var_types
                        .and_then(|vt| vt.get(s))
                        .is_some_and(|ty| type_expr_contains_any_name(ty, self.tps))
                {
                    self.found = true;
                }
            }
            ExprKind::GenericInst { expr: inner, type_args } => {
                if matches!(
                    &inner.kind,
                    ExprKind::Ident(n) if n == "offset_of" || n == "offset_of_c"
                ) && type_args.len() == 2
                {
                    self.visit_type_expr(&type_args[0]);
                    return;
                }
                walk_expr(self, expr);
            }
            _ => walk_expr(self, expr),
        }
    }
}

pub(super) fn program_has_const_range(program: &Program) -> bool {
    struct ConstRangeFinder(bool);
    impl<'ast> AstVisitor<'ast> for ConstRangeFinder {
        fn visit_pattern(&mut self, pat: &'ast Pattern) {
            if self.0 {
                return;
            }
            if matches!(pat, Pattern::ConstRange { .. }) {
                self.0 = true;
                return;
            }
            walk_pattern(self, pat);
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if !self.0 {
                walk_expr(self, expr);
            }
        }
    }
    let mut v = ConstRangeFinder(false);
    for it in &program.items {
        match it {
            Item::Fn(f) => v.visit_fn_decl(f),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    v.visit_fn_decl(m);
                }
            }
            _ => {}
        }
        if v.0 {
            return true;
        }
    }
    false
}

pub(super) fn expr_mentions_type_params_with_vars(
    expr: &Expr,
    tps: &BTreeSet<String>,
    var_types: &BTreeMap<String, TypeExpr>,
) -> bool {
    if tps.is_empty() {
        return false;
    }
    let mut v = TypeParamsMentionVisitor { tps, var_types: Some(var_types), found: false };
    v.visit_expr(expr);
    v.found
}

pub(super) fn block_mentions_type_params_with_vars(
    blk: &Block,
    tps: &BTreeSet<String>,
    var_types: &BTreeMap<String, TypeExpr>,
) -> bool {
    if tps.is_empty() {
        return false;
    }
    let mut v = TypeParamsMentionVisitor { tps, var_types: Some(var_types), found: false };
    v.visit_block(blk);
    v.found
}

pub(super) fn expr_mentions_type_params(expr: &Expr, tps: &BTreeSet<String>) -> bool {
    if tps.is_empty() {
        return false;
    }
    let mut v = TypeParamsMentionVisitor { tps, var_types: None, found: false };
    v.visit_expr(expr);
    v.found
}

struct Hygienizer<'a> {
    param_set: &'a BTreeSet<String>,
    renames: &'a mut BTreeMap<String, String>,
    hyg_id: usize,
}

impl Hygienizer<'_> {
    fn rename_binder(&mut self, name: &mut String) {
        if name != "_" && !self.param_set.contains(name.as_str()) {
            let fresh = format!("__hyg_{}_{}", self.hyg_id, name);
            self.renames.insert(name.clone(), fresh.clone());
            *name = fresh;
        }
    }
}

impl AstMutVisitor for Hygienizer<'_> {
    fn visit_type_expr_mut(&mut self, _ty: &mut TypeExpr) {}

    fn visit_pattern_mut(&mut self, pat: &mut Pattern) {
        match pat {
            Pattern::Ident(name, _) => self.rename_binder(name),
            Pattern::Variant { binding: Some(bn), .. } => self.rename_binder(bn),
            Pattern::Bind { name, pat, .. } => {
                self.rename_binder(name);
                self.visit_pattern_mut(pat);
            }
            _ => walk_pattern_mut(self, pat),
        }
    }

    fn visit_block_mut(&mut self, block: &mut Block) {
        let saved = self.renames.clone();
        walk_block_mut(self, block);
        *self.renames = saved;
    }

    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.visit_expr_mut(value);
                self.rename_binder(name);
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr_mut(value);
                for nm in names {
                    self.rename_binder(nm);
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr_mut(value);
                for (_, nm, _) in fields {
                    self.rename_binder(nm);
                }
            }
            Stmt::For { binding, iter, step, body, .. } => {
                self.visit_expr_mut(iter);
                if let Some(se) = step {
                    self.visit_expr_mut(se);
                }
                let saved = self.renames.clone();
                match binding {
                    ForBinding::Ident(nm) => self.rename_binder(nm),
                    ForBinding::Tuple(nms) => {
                        for nm in nms {
                            self.rename_binder(nm);
                        }
                    }
                }
                self.visit_block_mut(body);
                *self.renames = saved;
            }
            Stmt::While { cond, body, .. } => {
                self.visit_expr_mut(cond);
                self.visit_block_mut(body);
            }
            Stmt::Phase { target, body, .. } => {
                if let Some(fresh) = self.renames.get(target) {
                    *target = fresh.clone();
                }
                self.visit_block_mut(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr_mut(cond),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt_mut(self, stmt),
        }
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        // Never hygienize inside `unquote(...)` — its operand refers to a macro parameter / spliced AST.
        if let ExprKind::Call { callee, .. } = &expr.kind
            && matches!(&callee.kind, ExprKind::Ident(s) if s == "unquote")
        {
            return;
        }
        match &mut expr.kind {
            ExprKind::Ident(s) => {
                if let Some(fresh) = self.renames.get(s) {
                    *s = fresh.clone();
                }
            }
            ExprKind::Lambda { params, body, .. } => {
                let saved = self.renames.clone();
                for p in params {
                    self.rename_binder(&mut p.name);
                }
                self.visit_expr_mut(body);
                *self.renames = saved;
            }
            ExprKind::ComptimeFor { binding, iter, body } => {
                self.visit_expr_mut(iter);
                let saved = self.renames.clone();
                self.rename_binder(binding);
                self.visit_block_mut(body);
                *self.renames = saved;
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr_mut(scrutinee);
                for a in arms {
                    let saved = self.renames.clone();
                    for p in &mut a.patterns {
                        self.visit_pattern_mut(p);
                    }
                    if let Some(g) = &mut a.guard {
                        self.visit_expr_mut(g);
                    }
                    self.visit_expr_mut(&mut a.body);
                    *self.renames = saved;
                }
            }
            ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) | ExprKind::Quantifier { .. } => {}
            _ => walk_expr_mut(self, expr),
        }
    }
}

pub(super) fn hygienize_block(
    blk: &mut Block,
    param_set: &BTreeSet<String>,
    renames: &mut BTreeMap<String, String>,
    hyg_id: usize,
) {
    Hygienizer { param_set, renames, hyg_id }.visit_block_mut(blk);
}

pub(super) fn hygienize_expr(
    expr: &mut Expr,
    param_set: &BTreeSet<String>,
    renames: &mut BTreeMap<String, String>,
    hyg_id: usize,
) {
    Hygienizer { param_set, renames, hyg_id }.visit_expr_mut(expr);
}

struct ParamSubstituter<'a>(&'a BTreeMap<String, Expr>);

impl AstMutVisitor for ParamSubstituter<'_> {
    fn visit_type_expr_mut(&mut self, _ty: &mut TypeExpr) {}
    fn visit_pattern_mut(&mut self, _pat: &mut Pattern) {}

    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::While { cond, body, .. } => {
                self.visit_expr_mut(cond);
                self.visit_block_mut(body);
            }
            Stmt::For { iter, step, body, .. } => {
                self.visit_expr_mut(iter);
                if let Some(se) = step {
                    self.visit_expr_mut(se);
                }
                self.visit_block_mut(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr_mut(cond),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt_mut(self, stmt),
        }
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        // Splice `unquote(param)` directly to the caller's AST fragment (preserving caller bindings!).
        if let ExprKind::Call { callee, args } = &expr.kind
            && matches!(&callee.kind, ExprKind::Ident(s) if s == "unquote")
            && args.len() == 1
        {
            let mut spliced = args[0].value.clone();
            self.visit_expr_mut(&mut spliced);
            *expr = spliced;
            return;
        }
        if let ExprKind::Ident(s) = &expr.kind
            && let Some(rep) = self.0.get(s)
        {
            *expr = rep.clone();
            return;
        }
        if matches!(
            expr.kind,
            ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) | ExprKind::Quantifier { .. }
        ) {
            return;
        }
        walk_expr_mut(self, expr);
    }
}

pub(super) fn subst_expr_params(expr: &mut Expr, subst: &BTreeMap<String, Expr>) {
    ParamSubstituter(subst).visit_expr_mut(expr);
}

pub(super) fn subst_block_params(blk: &mut Block, subst: &BTreeMap<String, Expr>) {
    ParamSubstituter(subst).visit_block_mut(blk);
}

fn resolve_ctval_field_chain<'a>(
    expr: &Expr,
    binding: &str,
    val: &'a CtVal,
) -> Option<&'a CtVal> {
    match &expr.kind {
        ExprKind::Ident(b) if b == binding => Some(val),
        ExprKind::Field { target, field } => {
            let parent = resolve_ctval_field_chain(target, binding, val)?;
            match parent {
                CtVal::Record { fields, .. } => fields.get(field),
                _ => None,
            }
        }
        _ => None,
    }
}

struct CtValSubstituter<'a> {
    binding: &'a str,
    val: &'a CtVal,
}

impl AstMutVisitor for CtValSubstituter<'_> {
    fn visit_type_expr_mut(&mut self, _ty: &mut TypeExpr) {}
    fn visit_pattern_mut(&mut self, _pat: &mut Pattern) {}

    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::While { cond, body, .. } => {
                self.visit_expr_mut(cond);
                self.visit_block_mut(body);
            }
            Stmt::For { iter, step, body, .. } => {
                self.visit_expr_mut(iter);
                if let Some(se) = step {
                    self.visit_expr_mut(se);
                }
                self.visit_block_mut(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr_mut(cond),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt_mut(self, stmt),
        }
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        // Support `get_field(obj, f)` -> `obj.<f.name>` inside `comptime for f in fields_of[T]()`!
        if let ExprKind::Call { callee, args } = &expr.kind
            && let ExprKind::Ident(fname) = &callee.kind
            && fname == "get_field"
            && args.len() == 2
            && let ExprKind::Ident(b) = &args[1].value.kind
            && b == self.binding
            && let CtVal::Record { fields, .. } = self.val
            && let Some(CtVal::Text(field_name)) = fields.get("name")
        {
            let mut obj = args[0].value.clone();
            self.visit_expr_mut(&mut obj);
            expr.kind = ExprKind::Field {
                target: Box::new(obj),
                field: field_name.clone(),
            };
            return;
        }
        // Support arbitrary nested field access `row.field` / `row.sub.field` -> direct constant literal!
        if matches!(&expr.kind, ExprKind::Field { .. })
            && let Some(fv) = resolve_ctval_field_chain(expr, self.binding, self.val)
            && let Ok(lit) = ctval_to_ast_expr(fv, expr.span)
        {
            *expr = lit;
            return;
        }
        if let ExprKind::Ident(b) = &expr.kind
            && b == self.binding
            && let Ok(lit) = ctval_to_ast_expr(self.val, expr.span)
        {
            *expr = lit;
            return;
        }
        walk_expr_mut(self, expr);
    }
}

pub(super) fn subst_ctval_in_block(blk: &mut Block, binding: &str, val: &CtVal) {
    CtValSubstituter { binding, val }.visit_block_mut(blk);
}

pub(super) fn quick_infer_expr_ty(
    ctx: &ComptimeContext,
    expr: &Expr,
    var_types: &BTreeMap<String, TypeExpr>,
) -> TypeExpr {
    let mk = |n: &str| TypeExpr::Named {
        name: n.into(),
        version: None,
        args: Vec::new(),
        span: expr.span,
    };
    match &expr.kind {
        ExprKind::Int(_) => mk("Int"),
        ExprKind::Float(_) => mk("Float"),
        ExprKind::Bool(_) => mk("Bool"),
        ExprKind::Str(_) => mk("Text"),
        ExprKind::Ident(s) => {
            if let Some(t) = var_types.get(s) {
                return t.clone();
            }
            if ctx.records.contains_key(s)
                || ctx.enums.contains_key(s)
                || ctx.aliases.contains_key(s)
            {
                return mk(s);
            }
            mk("Int")
        }
        ExprKind::RecordLit { name, .. } => mk(name),
        ExprKind::Cast { ty, .. } => ty.clone(),
        ExprKind::TryCast { ty, .. } => TypeExpr::Named {
            name: "Option".into(),
            version: None,
            args: vec![ty.clone()],
            span: expr.span,
        },
        ExprKind::MatchPred { .. } => mk("Bool"),
        ExprKind::List(es) => {
            let et = es
                .first()
                .map(|e| quick_infer_expr_ty(ctx, e, var_types))
                .unwrap_or_else(|| mk("Any"));
            TypeExpr::Named {
                name: "List".into(),
                version: None,
                args: vec![et],
                span: expr.span,
            }
        }
        ExprKind::Tuple(es) => TypeExpr::Tuple(
            es.iter()
                .map(|e| quick_infer_expr_ty(ctx, e, var_types))
                .collect(),
            expr.span,
        ),
        ExprKind::Call { callee, .. } => {
            if let ExprKind::Ident(fname) = &callee.kind {
                if let Some(f) = ctx.fns.get(fname) {
                    if let Some(rt) = &f.ret_ty {
                        return rt.clone();
                    }
                }
            }
            mk("Any")
        }
        _ => mk("Any"),
    }
}

pub(super) fn extract_simple_int_bounds(pred: &Expr) -> Option<(i128, i128)> {
    let mut lo = i128::MIN / 2;
    let mut hi = i128::MAX / 2;
    pub(super) fn visit(e: &Expr, lo: &mut i128, hi: &mut i128) -> bool {
        match &e.kind {
            ExprKind::Binary { op: BinOp::And, left, right } => {
                visit(left, lo, hi) && visit(right, lo, hi)
            }
            ExprKind::Binary { op, left, right } => {
                let const_val = |x: &Expr| -> Option<i128> {
                    match &x.kind {
                        ExprKind::Int(n) => Some(*n as i128),
                        ExprKind::Unary { op: UnOp::Neg, expr } => match &expr.kind {
                            ExprKind::Int(n) => Some(-(*n as i128)),
                            _ => None,
                        },
                        _ => None,
                    }
                };
                let is_self = |x: &Expr| matches!(&x.kind, ExprKind::Ident(s) if s == "self");
                if is_self(left) {
                    if let Some(c) = const_val(right) {
                        match op {
                            BinOp::Ge => *lo = (*lo).max(c),
                            BinOp::Gt => *lo = (*lo).max(c + 1),
                            BinOp::Le => *hi = (*hi).min(c),
                            BinOp::Lt => *hi = (*hi).min(c - 1),
                            BinOp::Eq => {
                                *lo = (*lo).max(c);
                                *hi = (*hi).min(c);
                            }
                            _ => return false,
                        }
                        return true;
                    }
                } else if is_self(right) {
                    if let Some(c) = const_val(left) {
                        match op {
                            BinOp::Le => *lo = (*lo).max(c),
                            BinOp::Lt => *lo = (*lo).max(c + 1),
                            BinOp::Ge => *hi = (*hi).min(c),
                            BinOp::Gt => *hi = (*hi).min(c - 1),
                            BinOp::Eq => {
                                *lo = (*lo).max(c);
                                *hi = (*hi).min(c);
                            }
                            _ => return false,
                        }
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }
    if visit(pred, &mut lo, &mut hi) && lo <= hi {
        Some((lo, hi))
    } else {
        None
    }
}

pub(crate) fn format_expr_src(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Int(n) => n.to_string(),
        ExprKind::UnitValue { value, unit } => format!("{} {}", value, unit),
        ExprKind::Float(x) => {
            let s = format!("{}", x);
            if s.contains('.') { s } else { format!("{}.0", s) }
        }
        ExprKind::Bool(b) => if *b { "true".into() } else { "false".into() },
        ExprKind::Str(s) => format!("{:?}", s),
        ExprKind::Ident(s) => s.clone(),
        ExprKind::Field { target, field } => format!("{}.{}", format_expr_src(target), field),
        ExprKind::TupleIndex { target, index } => format!("{}.{}", format_expr_src(target), index),
        ExprKind::Index { target, index } => {
            format!("{}[{}]", format_expr_src(target), format_expr_src(index))
        }
        ExprKind::Unary { op, expr: inner } => {
            let sym = match op {
                UnOp::Neg => "-",
                UnOp::Not => "!",
                UnOp::BitNot => "~",
            };
            format!("({}{})", sym, format_expr_src(inner))
        }
        ExprKind::Binary { op, left, right } => {
            format!(
                "({} {} {})",
                format_expr_src(left),
                op.symbol(),
                format_expr_src(right)
            )
        }
        ExprKind::Call { callee, args } => {
            let a: Vec<String> = args
                .iter()
                .map(|ca| match &ca.name {
                    Some(k) => format!("{} = {}", k, format_expr_src(&ca.value)),
                    None => format_expr_src(&ca.value),
                })
                .collect();
            format!("{}({})", format_expr_src(callee), a.join(", "))
        }
        ExprKind::List(es) => {
            let parts: Vec<String> = es.iter().map(format_expr_src).collect();
            format!("[{}]", parts.join(", "))
        }
        ExprKind::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(format_expr_src).collect();
            format!("({})", parts.join(", "))
        }
        ExprKind::Cast { expr: inner, ty, mode } => match mode {
            CastMode::Proved => format!("{}.as({})", format_expr_src(inner), ty.display_name()),
            CastMode::CheckedTrap => format!("{}.as!({})", format_expr_src(inner), ty.display_name()),
            CastMode::Wrapping => format!("{}.wrapping_as({})", format_expr_src(inner), ty.display_name()),
        },
        ExprKind::TryCast { expr: inner, ty } => {
            format!("{}.as?({})", format_expr_src(inner), ty.display_name())
        }
        ExprKind::RecordLit { name, fields, .. } => {
            let fs: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{} = {}", k, format_expr_src(v)))
                .collect();
            format!("{} {{ {} }}", name, fs.join(", "))
        }
        _ => "0".into(),
    }
}

pub(super) fn flatten_attr_id_expr(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let mut base = flatten_attr_id_expr(target)?;
            base.push('.');
            base.push_str(field);
            Some(base)
        }
        _ => None,
    }
}

pub(super) fn ctval_to_span(val: &CtVal) -> Span {
    if let CtVal::Record { fields, .. } = val {
        let get_u = |k: &str| -> usize {
            match fields.get(k) {
                Some(CtVal::Int(n)) if *n >= 0 => *n as usize,
                _ => 0,
            }
        };
        return Span {
            start: get_u("start"),
            end: get_u("end"),
            line: get_u("line").max(1),
            col: get_u("col").max(1),
            file_id: get_u("file_id") as u32,
        };
    }
    Span::default()
}

pub(super) fn json_escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub(super) fn merge_comptime_artifact(map: &mut BTreeMap<String, String>, key: String, payload: String) {
    if let Some(existing) = map.get(&key) {
        let et = existing.trim();
        let pt = payload.trim();
        if et.starts_with('[') && et.ends_with(']') && pt.starts_with('[') && pt.ends_with(']') {
            let ei = et[1..et.len() - 1].trim();
            let pi = pt[1..pt.len() - 1].trim();
            let merged = match (ei.is_empty(), pi.is_empty()) {
                (true, _) => pt.to_string(),
                (_, true) => et.to_string(),
                (false, false) => format!("[{},{}]", ei, pi),
            };
            map.insert(key, merged);
            return;
        }
    }
    map.insert(key, payload);
}

pub(super) fn collect_direct_callees(blk: &Block) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    collect_callees_block(blk, &mut out, &mut seen);
    out
}

pub(super) fn push_callee(name: String, out: &mut Vec<String>, seen: &mut BTreeSet<String>) {
    if !name.is_empty() && seen.insert(name.clone()) {
        out.push(name);
    }
}

struct CalleeCollector<'a> {
    out: &'a mut Vec<String>,
    seen: &'a mut BTreeSet<String>,
}

impl<'ast> AstVisitor<'ast> for CalleeCollector<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(se) = step {
                    self.visit_expr(se);
                }
                self.visit_block(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let ExprKind::Call { callee, args } = &expr.kind {
            if let Some(name) = flatten_attr_id_expr(callee) {
                push_callee(name.clone(), self.out, self.seen);
                if let Some((_, tail)) = name.rsplit_once('.') {
                    push_callee(tail.to_string(), self.out, self.seen);
                }
            } else if let ExprKind::Field { target, field } = &callee.kind {
                self.visit_expr(target);
                push_callee(field.clone(), self.out, self.seen);
            } else {
                self.visit_expr(callee);
            }
            for a in args {
                self.visit_expr(&a.value);
            }
            return;
        }
        walk_expr(self, expr);
    }
}

pub(super) fn collect_callees_block(
    blk: &Block,
    out: &mut Vec<String>,
    seen: &mut BTreeSet<String>,
) {
    CalleeCollector { out, seen }.visit_block(blk);
}

/// Returns `true` if `attrs` carries `@allow(legacy_type_info)` (or `W0455`/`all`/`warnings`).
pub fn has_allow_legacy_type_info(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg| {
                let name = match &arg.value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                };
                matches!(
                    name,
                    Some("legacy_type_info" | "W0455" | "w0455" | "all" | "warnings")
                )
            })
    })
}

/// Builds a canonical `W0455` deprecation warning message for procedural layout/type-name calls.
pub fn legacy_type_info_warning_msg(fname: &str) -> Option<(&'static str, &'static str)> {
    match fname {
        "size_of" | "size_of_c" => Some((
            "procedural `size_of[T]()` is deprecated; prefer `T.type.size`",
            "migrate to `T.type.size` (D-76) or suppress with `@allow(legacy_type_info)`",
        )),
        "align_of" | "align_of_c" => Some((
            "procedural `align_of[T]()` is deprecated; prefer `T.type.align`",
            "migrate to `T.type.align` (D-76) or suppress with `@allow(legacy_type_info)`",
        )),
        "offset_of" | "offset_of_c" => Some((
            "procedural `offset_of` is deprecated; prefer `T.type.offset_of(field)`",
            "migrate to `T.type.offset_of(field)` (D-76) or suppress with `@allow(legacy_type_info)`",
        )),
        "type_name" => Some((
            "procedural `type_name[T]()` is deprecated; prefer `T.type.name`",
            "migrate to `T.type.name` (D-76) or suppress with `@allow(legacy_type_info)`",
        )),
        _ => None,
    }
}

/// Scans `program` before comptime folding and records non-fatal `W0455` warnings for deprecated
/// procedural `size_of`, `align_of`, `offset_of`, and `type_name` calls unless suppressed via
/// `@allow(legacy_type_info)` on the enclosing declaration.
pub(super) fn collect_legacy_type_info_warnings(program: &mut Program) {
    let mut user_fns: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            user_fns.insert(f.name.clone());
        }
    }
    let mut seen: BTreeSet<(u32, usize, usize)> = program
        .comptime_diagnostics
        .iter()
        .filter(|d| d.code == "W0455")
        .map(|d| (d.span.file_id, d.span.start, d.span.end))
        .collect();
    let mut out: Vec<ComptimeDiagnostic> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if !has_allow_legacy_type_info(&f.attrs) {
                    for r in &f.requires {
                        scan_legacy_type_info_expr(r, &user_fns, &mut seen, &mut out);
                    }
                    for e in &f.ensures {
                        scan_legacy_type_info_expr(e, &user_fns, &mut seen, &mut out);
                    }
                    scan_legacy_type_info_block(&f.body, &user_fns, &mut seen, &mut out);
                }
            }
            Item::Const(c) => {
                if !has_allow_legacy_type_info(&c.attrs) {
                    scan_legacy_type_info_expr(&c.value, &user_fns, &mut seen, &mut out);
                }
            }
            Item::Impl(imp) => {
                let imp_allow = has_allow_legacy_type_info(&imp.attrs);
                if !imp_allow {
                    for m in &imp.methods {
                        if !has_allow_legacy_type_info(&m.attrs) {
                            for r in &m.requires {
                                scan_legacy_type_info_expr(r, &user_fns, &mut seen, &mut out);
                            }
                            for e in &m.ensures {
                                scan_legacy_type_info_expr(e, &user_fns, &mut seen, &mut out);
                            }
                            scan_legacy_type_info_block(&m.body, &user_fns, &mut seen, &mut out);
                        }
                    }
                }
            }
            Item::ComptimeBlock(blk) => {
                scan_legacy_type_info_block(blk, &user_fns, &mut seen, &mut out);
            }
            Item::Record(r) => {
                if !has_allow_legacy_type_info(&r.attrs) {
                    for p in &r.where_clauses {
                        scan_legacy_type_info_expr(p, &user_fns, &mut seen, &mut out);
                    }
                    for f in &r.fields {
                        if let Some(d) = &f.default {
                            scan_legacy_type_info_expr(d, &user_fns, &mut seen, &mut out);
                        }
                    }
                }
            }
            Item::TypeAlias(ta) => {
                if !has_allow_legacy_type_info(&ta.attrs)
                    && let Some(p) = &ta.predicate
                {
                    scan_legacy_type_info_expr(p, &user_fns, &mut seen, &mut out);
                }
            }
            _ => {}
        }
    }
    program.comptime_diagnostics.extend(out);
}

struct LegacyTypeInfoScanner<'a> {
    user_fns: &'a BTreeSet<String>,
    seen: &'a mut BTreeSet<(u32, usize, usize)>,
    out: &'a mut Vec<ComptimeDiagnostic>,
}

impl<'ast> AstVisitor<'ast> for LegacyTypeInfoScanner<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let ExprKind::Call { callee, .. } = &expr.kind {
            let called_name = match &callee.kind {
                ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                    ExprKind::Ident(n) => Some(n.as_str()),
                    _ => None,
                },
                ExprKind::Ident(n) => Some(n.as_str()),
                _ => None,
            };
            if let Some(fname) = called_name
                && !self.user_fns.contains(fname)
                && let Some((msg, note)) = legacy_type_info_warning_msg(fname)
            {
                let key = (expr.span.file_id, expr.span.start, expr.span.end);
                if self.seen.insert(key) {
                    self.out.push(ComptimeDiagnostic {
                        code: "W0455".into(),
                        message: msg.into(),
                        span: expr.span,
                        notes: vec![note.into()],
                        is_warning: true,
                    });
                }
            }
        }
        walk_expr(self, expr);
    }
}

fn scan_legacy_type_info_block(
    blk: &Block,
    user_fns: &BTreeSet<String>,
    seen: &mut BTreeSet<(u32, usize, usize)>,
    out: &mut Vec<ComptimeDiagnostic>,
) {
    LegacyTypeInfoScanner { user_fns, seen, out }.visit_block(blk);
}

fn scan_legacy_type_info_expr(
    expr: &Expr,
    user_fns: &BTreeSet<String>,
    seen: &mut BTreeSet<(u32, usize, usize)>,
    out: &mut Vec<ComptimeDiagnostic>,
) {
    LegacyTypeInfoScanner { user_fns, seen, out }.visit_expr(expr);
}
