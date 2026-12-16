//! Residual Runtime-Trap Report (`taut check --report-traps` & LSP Hints/Hover).
//!
//! Audits every runtime trap-check site across checked functions — including concrete generic
//! instantiations — covering array/list/bytes/span bounds checks (reads & `IndexAssignKind`
//! writes), checked integer arithmetic/shifts/negation, integer division/modulo by zero, and
//! narrowing/fallible casts against `CheckReport`'s verified `ProofSet`s with strict per-
//! instantiation proof isolation and `VerifiedHir` type resolution.

use crate::checker::CheckReport;
use crate::db::canonical_std_rel_path;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_syntax::{
    AssignOp, BinOp, Block, EnumDecl, Expr, ExprKind, FnDecl, ForBinding, IndexAssignKind,
    IndexTargetKind, Item, NodeId, Pattern, Program, ProofSet, RecordDecl, ScalarKind, Span, Stmt,
    TypeAliasDecl, TypeExpr, UnOp, UnionDecl, mangle_mono_fn_name,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TrapKind {
    BoundsCheck,
    IntOverflow,
    DivByZero,
    NarrowingCast,
}

impl TrapKind {
    pub fn as_str(self) -> &'static str {
        match self {
            TrapKind::BoundsCheck => "bounds_check",
            TrapKind::IntOverflow => "int_overflow",
            TrapKind::DivByZero => "div_by_zero",
            TrapKind::NarrowingCast => "narrowing_cast",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            TrapKind::BoundsCheck => "bounds-check",
            TrapKind::IntOverflow => "int-overflow",
            TrapKind::DivByZero => "div-by-zero",
            TrapKind::NarrowingCast => "narrowing-cast",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResidualTrapSite {
    pub file: String,
    pub file_id: u32,
    pub line: usize,
    pub col: usize,
    pub span_start: usize,
    pub span_end: usize,
    pub function: String,
    pub kind: TrapKind,
    pub op: String,
    pub reason: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrapReportSummary {
    pub total_sites: usize,
    pub eliminated_sites: usize,
    pub residual_sites: usize,
    pub bounds_eliminated: usize,
    pub bounds_residual: usize,
    pub overflow_eliminated: usize,
    pub overflow_residual: usize,
    pub div_zero_eliminated: usize,
    pub div_zero_residual: usize,
    pub cast_eliminated: usize,
    pub cast_residual: usize,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResidualTrapReport {
    pub summary: TrapReportSummary,
    pub residual_traps: Vec<ResidualTrapSite>,
}

impl ResidualTrapReport {
    pub fn render_text(&self) -> String {
        let s = &self.summary;
        let mut out = String::new();
        out.push_str(&format!(
            "Residual Runtime-Trap Report: {}/{} statically eliminated ({} residual)\n",
            s.eliminated_sites, s.total_sites, s.residual_sites
        ));
        out.push_str(&format!(
            "  bounds: {}/{} eliminated ({} residual) | overflow: {}/{} ({} residual) | div-by-zero: {}/{} ({} residual) | narrowing-cast: {}/{} ({} residual)\n",
            s.bounds_eliminated,
            s.bounds_eliminated + s.bounds_residual,
            s.bounds_residual,
            s.overflow_eliminated,
            s.overflow_eliminated + s.overflow_residual,
            s.overflow_residual,
            s.div_zero_eliminated,
            s.div_zero_eliminated + s.div_zero_residual,
            s.div_zero_residual,
            s.cast_eliminated,
            s.cast_eliminated + s.cast_residual,
            s.cast_residual,
        ));
        if self.residual_traps.is_empty() {
            out.push_str("  [OK] 0 residual runtime trap checks\n");
        } else {
            for t in &self.residual_traps {
                out.push_str(&format!(
                    "  {}:{}:{} [{}] in `{}`: `{}` — {}\n",
                    t.file, t.line, t.col, t.kind.label(), t.function, t.op, t.reason
                ));
            }
        }
        out
    }
}

fn subst_type_expr(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    if subst.is_empty() {
        return ty.clone();
    }
    match ty {
        TypeExpr::Named {
            name,
            version,
            args,
            span,
        } => {
            if args.is_empty()
                && let Some(rep) = subst.get(name)
            {
                return rep.clone();
            }
            TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: args.iter().map(|a| subst_type_expr(a, subst)).collect(),
                span: *span,
            }
        }
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(subst_type_expr(elem, subst)),
            len: *len,
            span: *span,
        },
        TypeExpr::Tuple(elems, span) => TypeExpr::Tuple(
            elems.iter().map(|e| subst_type_expr(e, subst)).collect(),
            *span,
        ),
        TypeExpr::Fn {
            params,
            ret,
            effects,
            contract,
            span,
        } => TypeExpr::Fn {
            params: params.iter().map(|p| subst_type_expr(p, subst)).collect(),
            ret: ret.as_ref().map(|r| Box::new(subst_type_expr(r, subst))),
            effects: effects.clone(),
            contract: contract.clone(),
            span: *span,
        },
        TypeExpr::Dyn {
            interface,
            args,
            span,
        } => TypeExpr::Dyn {
            interface: interface.clone(),
            args: args.iter().map(|a| subst_type_expr(a, subst)).collect(),
            span: *span,
        },
    }
}

fn type_contains_param(ty: &TypeExpr, tparams: &BTreeSet<String>) -> bool {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            tparams.contains(name) || args.iter().any(|a| type_contains_param(a, tparams))
        }
        TypeExpr::Array { elem, .. } => type_contains_param(elem, tparams),
        TypeExpr::Tuple(es, _) => es.iter().any(|e| type_contains_param(e, tparams)),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(|p| type_contains_param(p, tparams))
                || ret.as_deref().is_some_and(|r| type_contains_param(r, tparams))
        }
        TypeExpr::Dyn { args, .. } => args.iter().any(|a| type_contains_param(a, tparams)),
    }
}

fn is_unknown_any(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named { name, args, .. } if name == "Any" && args.is_empty())
}

fn merge_inferred_ty(a: Option<TypeExpr>, b: Option<TypeExpr>) -> Option<TypeExpr> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(ta), Some(tb)) => {
            if is_unknown_any(&ta) {
                return Some(tb);
            }
            if is_unknown_any(&tb) {
                return Some(ta);
            }
            match (ta, tb) {
                (TypeExpr::Tuple(ea, spa), TypeExpr::Tuple(eb, _)) if ea.len() == eb.len() => {
                    let merged = ea
                        .into_iter()
                        .zip(eb)
                        .map(|(x, y)| {
                            merge_inferred_ty(Some(x), Some(y)).unwrap_or_else(|| named_ty("Any"))
                        })
                        .collect();
                    Some(TypeExpr::Tuple(merged, spa))
                }
                (
                    TypeExpr::Named {
                        name: na,
                        version: va,
                        args: aa,
                        span: spa,
                    },
                    TypeExpr::Named {
                        name: nb, args: ab, ..
                    },
                ) if na == nb && aa.len() == ab.len() => {
                    let merged = aa
                        .into_iter()
                        .zip(ab)
                        .map(|(x, y)| {
                            merge_inferred_ty(Some(x), Some(y)).unwrap_or_else(|| named_ty("Any"))
                        })
                        .collect();
                    Some(TypeExpr::Named {
                        name: na,
                        version: va,
                        args: merged,
                        span: spa,
                    })
                }
                (
                    TypeExpr::Array {
                        elem: ea,
                        len: la,
                        span: spa,
                    },
                    TypeExpr::Array {
                        elem: eb, len: lb, ..
                    },
                ) if la == lb => {
                    let merged =
                        merge_inferred_ty(Some(*ea), Some(*eb)).unwrap_or_else(|| named_ty("Any"));
                    Some(TypeExpr::Array {
                        elem: Box::new(merged),
                        len: la,
                        span: spa,
                    })
                }
                (ta, _) => Some(ta),
            }
        }
    }
}

fn named_ty(name: &str) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args: Vec::new(),
        span: Span::default(),
    }
}

fn set_local_or_shadow(
    locals: &mut BTreeMap<String, TypeExpr>,
    name: &str,
    ty: Option<TypeExpr>,
) {
    if name == "_" {
        return;
    }
    // Insert `Any` when the binding's type is unknown so inner shadowing hides both outer locals
    // and module-level `const` bindings of the same name.
    let val = match ty {
        Some(t) if !is_unknown_any(&t) => t,
        _ => named_ty("Any"),
    };
    locals.insert(name.to_string(), val);
}

struct TrapScanCtx<'a> {
    program: &'a Program,
    report: &'a CheckReport,
    type_aliases: BTreeMap<String, &'a TypeAliasDecl>,
    records: BTreeMap<String, &'a RecordDecl>,
    enums: BTreeMap<String, &'a EnumDecl>,
    unions: BTreeMap<String, &'a UnionDecl>,
    consts: BTreeMap<String, &'a TypeExpr>,
    fn_ret_tys: BTreeMap<String, &'a TypeExpr>,
    impl_method_ret_tys: BTreeMap<(String, String), &'a TypeExpr>,
    discovered_generic_calls: VecDeque<(String, Vec<TypeExpr>)>,
    discovered_method_calls: VecDeque<(TypeExpr, String, Vec<TypeExpr>)>,
    summary: TrapReportSummary,
    residual: Vec<ResidualTrapSite>,
}

impl<'a> TrapScanCtx<'a> {
    fn new(program: &'a Program, report: &'a CheckReport) -> Self {
        let mut type_aliases = BTreeMap::new();
        let mut records = BTreeMap::new();
        let mut enums = BTreeMap::new();
        let mut unions = BTreeMap::new();
        let mut consts = BTreeMap::new();
        let mut fn_ret_tys = BTreeMap::new();
        let mut impl_method_ret_tys = BTreeMap::new();
        for item in &program.items {
            match item {
                Item::TypeAlias(ta) => {
                    type_aliases.insert(ta.name.clone(), ta);
                }
                Item::Record(r) => {
                    records.insert(r.name.clone(), r);
                }
                Item::Enum(e) => {
                    enums.insert(e.name.clone(), e);
                }
                Item::Union(u) => {
                    unions.insert(u.name.clone(), u);
                }
                Item::Const(c) => {
                    consts.insert(c.name.clone(), &c.ty);
                }
                Item::Fn(f) => {
                    if let Some(rt) = &f.ret_ty {
                        fn_ret_tys.insert(f.name.clone(), rt);
                    }
                }
                Item::Impl(imp) => {
                    let tname = imp.target_ty.display_name();
                    let head = tname.split('[').next().unwrap_or(&tname).to_string();
                    for m in &imp.methods {
                        if let Some(rt) = &m.ret_ty {
                            impl_method_ret_tys.insert((head.clone(), m.name.clone()), rt);
                        }
                    }
                }
                _ => {}
            }
        }
        Self {
            program,
            report,
            type_aliases,
            records,
            enums,
            unions,
            consts,
            fn_ret_tys,
            impl_method_ret_tys,
            discovered_generic_calls: VecDeque::new(),
            discovered_method_calls: VecDeque::new(),
            summary: TrapReportSummary::default(),
            residual: Vec::new(),
        }
    }

    fn bind_pattern_types(
        &self,
        pat: &Pattern,
        scrut_ty: Option<&TypeExpr>,
        locals: &mut BTreeMap<String, TypeExpr>,
    ) {
        let base = scrut_ty.map(|t| self.resolve_base_ty(t));
        match pat {
            Pattern::Ident(name, _) => {
                set_local_or_shadow(locals, name, scrut_ty.cloned());
            }
            Pattern::Bind {
                name, pat: inner, ..
            } => {
                set_local_or_shadow(locals, name, scrut_ty.cloned());
                self.bind_pattern_types(inner, scrut_ty, locals);
            }
            Pattern::Tuple(ps, _) => {
                let elem_tys = match &base {
                    Some(TypeExpr::Tuple(ts, _)) => ts.as_slice(),
                    _ => &[],
                };
                for (idx, p) in ps.iter().enumerate() {
                    self.bind_pattern_types(p, elem_tys.get(idx), locals);
                }
            }
            Pattern::Record { fields, .. } => {
                for (fname, fpat) in fields {
                    let fty = base.as_ref().and_then(|b| self.lookup_field_ty(b, fname));
                    self.bind_pattern_types(fpat, fty.as_ref(), locals);
                }
            }
            Pattern::Variant { name, binding, .. } => {
                if let Some(bname) = binding {
                    let pt = base.as_ref().and_then(|b| {
                        self.resolve_variant_payload_tys(b, name).into_iter().next()
                    });
                    set_local_or_shadow(locals, bname, pt);
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let payload_tys = base
                    .as_ref()
                    .map(|b| self.resolve_variant_payload_tys(b, name))
                    .unwrap_or_default();
                for (idx, p) in patterns.iter().enumerate() {
                    self.bind_pattern_types(p, payload_tys.get(idx), locals);
                }
            }
            Pattern::Wildcard(_)
            | Pattern::Int(_, _)
            | Pattern::Bool(_, _)
            | Pattern::Str(_, _)
            | Pattern::Range { .. }
            | Pattern::ConstRange { .. } => {}
        }
    }

    fn update_locals_for_binding_stmt(
        &self,
        s: &Stmt,
        locals: &mut BTreeMap<String, TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
    ) {
        match s {
            Stmt::Let {
                name, ty, value, ..
            } => {
                let lty = ty
                    .as_ref()
                    .map(|t| subst_type_expr(t, subst))
                    .or_else(|| self.infer_expr_ty(value, locals, subst));
                set_local_or_shadow(locals, name, lty);
            }
            Stmt::LetTuple {
                names, ty, value, ..
            } => {
                let vty = ty
                    .as_ref()
                    .map(|t| subst_type_expr(t, subst))
                    .or_else(|| self.infer_expr_ty(value, locals, subst));
                let elems = vty.and_then(|t| match self.resolve_base_ty(&t) {
                    TypeExpr::Tuple(es, _) => Some(es),
                    _ => None,
                });
                for (idx, n) in names.iter().enumerate() {
                    let ety = elems.as_ref().and_then(|es| es.get(idx).cloned());
                    set_local_or_shadow(locals, n, ety);
                }
            }
            Stmt::LetRecord { fields, .. } => {
                for (_, bname, _) in fields {
                    if bname != "_" {
                        set_local_or_shadow(locals, bname, None);
                    }
                }
            }
            _ => {}
        }
    }

    fn infer_block_ty(
        &self,
        b: &Block,
        locals: &BTreeMap<String, TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        let mut inner = locals.clone();
        for s in &b.stmts {
            self.update_locals_for_binding_stmt(s, &mut inner, subst);
        }
        b.tail
            .as_deref()
            .and_then(|t| self.infer_expr_ty(t, &inner, subst))
    }

    fn resolve_variant_payload_tys(&self, scrut_base: &TypeExpr, pat_name: &str) -> Vec<TypeExpr> {
        let short_var = pat_name.rsplit('.').next().unwrap_or(pat_name);
        if let TypeExpr::Named { name, args, .. } = scrut_base {
            match (name.as_str(), short_var) {
                ("Option", "Some") if args.len() == 1 => return vec![args[0].clone()],
                ("Result", "Ok") if args.len() >= 1 => return vec![args[0].clone()],
                ("Result", "Err") if args.len() >= 2 => return vec![args[1].clone()],
                _ => {}
            }
            if let Some(ed) = self.enums.get(name) {
                let mut subst = BTreeMap::new();
                for (tp, ta) in ed.type_params.iter().zip(args.iter()) {
                    subst.insert(tp.clone(), ta.clone());
                }
                if let Some(v) = ed.variants.iter().find(|v| v.name == short_var) {
                    return v
                        .fields
                        .iter()
                        .map(|f| subst_type_expr(&f.ty, &subst))
                        .collect();
                }
            }
        }
        Vec::new()
    }

    fn resolve_base_ty(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty.clone();
        for _ in 0..16 {
            if let TypeExpr::Named { name, args, .. } = &cur
                && let Some(ta) = self.type_aliases.get(name)
            {
                let mut subst = BTreeMap::new();
                for (tp, ta_arg) in ta.type_params.iter().zip(args.iter()) {
                    subst.insert(tp.clone(), ta_arg.clone());
                }
                cur = subst_type_expr(&ta.base, &subst);
                continue;
            }
            break;
        }
        cur
    }

    fn resolve_scalar_kind(&self, ty: &TypeExpr) -> Option<ScalarKind> {
        let base = self.resolve_base_ty(ty);
        if let TypeExpr::Named { name, args, .. } = base
            && args.is_empty()
        {
            return ScalarKind::from_name(&name);
        }
        None
    }

    fn lookup_field_ty(&self, recv_ty: &TypeExpr, field: &str) -> Option<TypeExpr> {
        let base = self.resolve_base_ty(recv_ty);
        let TypeExpr::Named { name, args, .. } = base else {
            return None;
        };
        if matches!(name.as_str(), "Span" | "MutSpan") && field == "len" {
            return Some(named_ty("Int"));
        }
        if let Some(rec) = self.records.get(&name) {
            let mut subst = BTreeMap::new();
            for (tp, ta) in rec.type_params.iter().zip(args.iter()) {
                subst.insert(tp.clone(), ta.clone());
            }
            if let Some(f) = rec.fields.iter().find(|f| f.name == field) {
                return Some(subst_type_expr(&f.ty, &subst));
            }
        }
        if let Some(un) = self.unions.get(&name) {
            if let Some(f) = un.fields.iter().find(|f| f.name == field) {
                return Some(f.ty.clone());
            }
        }
        None
    }

    fn infer_expr_ty(
        &self,
        expr: &Expr,
        locals: &BTreeMap<String, TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        // 1. Authoritative VerifiedHir resolution tables first (single source of semantic truth).
        let hir = &self.report.semantic.hir;
        if let Some(io) = hir.index_ops.get(&expr.id) {
            return Some(subst_type_expr(&io.output_ty, subst));
        }
        if let Some(mc) = hir.method_calls.get(&expr.id) {
            return Some(subst_type_expr(&mc.ret_ty, subst));
        }
        if let Some(gc) = hir.generic_calls.get(&expr.id) {
            return Some(subst_type_expr(&gc.ret_ty, subst));
        }
        if let Some(oc) = hir.op_calls.get(&expr.id) {
            return Some(subst_type_expr(&oc.ret_ty, subst));
        }

        // 2. Structural type resolution over locals, records, aliases, and expressions.
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::UnitValue { .. } => Some(named_ty("Int")),
            ExprKind::Float(_) => Some(named_ty("Float")),
            ExprKind::Bool(_) => Some(named_ty("Bool")),
            ExprKind::Str(_) => Some(named_ty("Text")),
            ExprKind::CStr(_) => Some(named_ty("CStr")),
            ExprKind::ByteStr(_) => Some(TypeExpr::Named {
                name: "Span".into(),
                version: None,
                args: vec![named_ty("UInt8")],
                span: expr.span,
            }),
            ExprKind::Ident(n) => match locals.get(n) {
                Some(ty) if is_unknown_any(ty) => None,
                Some(ty) => Some(ty.clone()),
                None => self.consts.get(n).map(|t| subst_type_expr(t, subst)),
            },
            ExprKind::Cast { ty, .. } | ExprKind::TryCast { ty, .. } => {
                Some(subst_type_expr(ty, subst))
            }
            ExprKind::Field { target, field } => {
                let recv_ty = self.infer_expr_ty(target, locals, subst)?;
                self.lookup_field_ty(&recv_ty, field)
            }
            ExprKind::TupleIndex { target, index } => {
                let t = self.resolve_base_ty(&self.infer_expr_ty(target, locals, subst)?);
                if let TypeExpr::Tuple(elems, _) = t {
                    elems.get(*index).cloned()
                } else {
                    None
                }
            }
            ExprKind::Index { target, index } => {
                if matches!(index.kind, ExprKind::Range { .. }) {
                    return self.infer_expr_ty(target, locals, subst);
                }
                let t = self.resolve_base_ty(&self.infer_expr_ty(target, locals, subst)?);
                match t {
                    TypeExpr::Array { elem, .. } => Some(*elem),
                    TypeExpr::Named { name, args, .. } => match name.as_str() {
                        "List" | "Span" | "MutSpan" => args.first().cloned(),
                        "Bytes" | "BytesSlice" => Some(named_ty("UInt8")),
                        _ => None,
                    },
                    _ => None,
                }
            }
            ExprKind::Unary { op, expr: inner } => match op {
                UnOp::Not => Some(named_ty("Bool")),
                UnOp::Neg | UnOp::BitNot => self.infer_expr_ty(inner, locals, subst),
            },
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies => Some(named_ty("Bool")),
                BinOp::Concat => Some(named_ty("Text")),
                _ => {
                    let lt = self.infer_expr_ty(left, locals, subst);
                    let rt = self.infer_expr_ty(right, locals, subst);
                    if lt.as_ref().and_then(|t| self.resolve_scalar_kind(t)).is_some_and(|k| k.is_float()) {
                        lt
                    } else if rt.as_ref().and_then(|t| self.resolve_scalar_kind(t)).is_some_and(|k| k.is_float()) {
                        rt
                    } else {
                        lt.or(rt)
                    }
                }
            },
            ExprKind::Call { callee, args } => match &callee.kind {
                ExprKind::Ident(fname) => {
                    if let Some(lty) = locals.get(fname) {
                        if let TypeExpr::Fn { ret, .. } = self.resolve_base_ty(lty) {
                            return ret.map(|r| *r);
                        }
                        return None;
                    }
                    if let Some(rt) = self.fn_ret_tys.get(fname) {
                        return Some(subst_type_expr(rt, subst));
                    }
                    if matches!(fname.as_str(), "int_to_float" | "sqrt" | "sin" | "cos" | "exp" | "ln") {
                        return Some(named_ty("Float"));
                    }
                    if fname == "Some" && args.len() == 1 {
                        let inner = self
                            .infer_expr_ty(&args[0].value, locals, subst)
                            .unwrap_or_else(|| named_ty("Any"));
                        return Some(TypeExpr::Named {
                            name: "Option".into(),
                            version: None,
                            args: vec![inner],
                            span: expr.span,
                        });
                    }
                    if fname == "Ok" && args.len() == 1 {
                        let inner = self
                            .infer_expr_ty(&args[0].value, locals, subst)
                            .unwrap_or_else(|| named_ty("Any"));
                        return Some(TypeExpr::Named {
                            name: "Result".into(),
                            version: None,
                            args: vec![inner, named_ty("Any")],
                            span: expr.span,
                        });
                    }
                    if fname == "Err" && args.len() == 1 {
                        let inner = self
                            .infer_expr_ty(&args[0].value, locals, subst)
                            .unwrap_or_else(|| named_ty("Any"));
                        return Some(TypeExpr::Named {
                            name: "Result".into(),
                            version: None,
                            args: vec![named_ty("Any"), inner],
                            span: expr.span,
                        });
                    }
                    if matches!(fname.as_str(), "len" | "bytes_len") {
                        return Some(named_ty("Int"));
                    }
                    None
                }
                ExprKind::Field { target, field } => {
                    if args.is_empty() && field == "len" {
                        return Some(named_ty("Int"));
                    }
                    if args.is_empty() && field == "is_empty" {
                        return Some(named_ty("Bool"));
                    }
                    if args.is_empty() && field == "raw" {
                        let rt = self.infer_expr_ty(target, locals, subst)?;
                        return Some(self.resolve_base_ty(&rt));
                    }
                    let recv_ty = self.infer_expr_ty(target, locals, subst)?;
                    let base = self.resolve_base_ty(&recv_ty);
                    if let TypeExpr::Named { name, args: rargs, .. } = base {
                        if let Some(rt) = self.impl_method_ret_tys.get(&(name.clone(), field.clone())) {
                            let mut msubst = subst.clone();
                            if let Some(rec) = self.records.get(&name) {
                                for (tp, ta) in rec.type_params.iter().zip(rargs.iter()) {
                                    msubst.insert(tp.clone(), ta.clone());
                                }
                            }
                            return Some(subst_type_expr(rt, &msubst));
                        }
                    }
                    None
                }
                _ => None,
            },
            ExprKind::RecordLit { name, .. } => Some(named_ty(name)),
            ExprKind::RecordUpdate { base, .. } => self.infer_expr_ty(base, locals, subst),
            ExprKind::Tuple(elems) => {
                let tys: Vec<TypeExpr> = elems
                    .iter()
                    .map(|e| {
                        self.infer_expr_ty(e, locals, subst)
                            .unwrap_or_else(|| named_ty("Any"))
                    })
                    .collect();
                Some(TypeExpr::Tuple(tys, expr.span))
            }
            ExprKind::Try(inner) => {
                let it = self.infer_expr_ty(inner, locals, subst)?;
                if let TypeExpr::Named { name, args, .. } = self.resolve_base_ty(&it)
                    && matches!(name.as_str(), "Result" | "Option")
                    && !args.is_empty()
                {
                    return Some(args[0].clone());
                }
                None
            }
            ExprKind::Block(b) | ExprKind::Wrapping(b) | ExprKind::Unsafe(b) => {
                self.infer_block_ty(b, locals, subst)
            }
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => {
                let then_ty = self.infer_block_ty(then_block, locals, subst);
                let else_ty = else_branch
                    .as_deref()
                    .and_then(|e| self.infer_expr_ty(e, locals, subst));
                merge_inferred_ty(then_ty, else_ty)
            }
            ExprKind::Match { scrutinee, arms } => {
                let scrut_ty = self.infer_expr_ty(scrutinee, locals, subst);
                let mut acc: Option<TypeExpr> = None;
                for a in arms {
                    let mut arm_locals = locals.clone();
                    for pat in &a.patterns {
                        self.bind_pattern_types(pat, scrut_ty.as_ref(), &mut arm_locals);
                    }
                    let arm_ty = self.infer_expr_ty(&a.body, &arm_locals, subst);
                    acc = merge_inferred_ty(acc, arm_ty);
                }
                acc
            }
            _ => None,
        }
    }

    fn infer_scalar_kind(
        &self,
        expr: &Expr,
        locals: &BTreeMap<String, TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> Option<ScalarKind> {
        let ty = self.infer_expr_ty(expr, locals, subst)?;
        self.resolve_scalar_kind(&ty)
    }

    fn is_integer_arith_operands(
        &self,
        node_id: NodeId,
        left: &Expr,
        right: &Expr,
        locals: &BTreeMap<String, TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        if self.report.semantic.hir.op_calls.contains_key(&node_id) {
            return false;
        }
        let lt = self.infer_expr_ty(left, locals, subst);
        let rt = self.infer_expr_ty(right, locals, subst);
        let lk = lt.as_ref().and_then(|t| self.resolve_scalar_kind(t));
        let rk = rt.as_ref().and_then(|t| self.resolve_scalar_kind(t));
        if lk.is_some_and(|k| k.is_float()) || rk.is_some_and(|k| k.is_float()) {
            return false;
        }
        if lk.is_some_and(|k| k.is_int()) || rk.is_some_and(|k| k.is_int()) {
            return true;
        }
        // If either operand resolved to a known non-integer type (Real, Text, Record, etc.),
        // do not emit a spurious integer-overflow trap.
        if lt.is_some() || rt.is_some() {
            return false;
        }
        false
    }

    fn is_narrowing_int_cast(
        &self,
        inner: &Expr,
        dst_ty: &TypeExpr,
        locals: &BTreeMap<String, TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        let eff_dst = subst_type_expr(dst_ty, subst);
        let Some(dst_sk) = self.resolve_scalar_kind(&eff_dst) else {
            return false;
        };
        if !dst_sk.is_int() {
            return false;
        }
        let Some(src_sk) = self.infer_scalar_kind(inner, locals, subst) else {
            return false;
        };
        if !src_sk.is_int() {
            return false;
        }
        match (
            src_sk.min_i128(),
            src_sk.max_i128(),
            dst_sk.min_i128(),
            dst_sk.max_i128(),
        ) {
            (Some(smin), Some(smax), Some(dmin), Some(dmax)) => smin < dmin || smax > dmax,
            _ => false,
        }
    }

    /// Strict per-instantiation proof lookup (`inst = None` for non-generic functions,
    /// `inst = Some(canonical_mono_name)` for concrete generic specializations). Never
    /// crosses instantiation boundaries via `contains_any_inst`.
    fn proved_in(set: &ProofSet, id: NodeId, inst: Option<&str>) -> bool {
        id.is_valid() && set.contains_for(id, inst)
    }

    fn file_display(&self, fid: u32) -> String {
        self.program
            .source_files
            .get(fid as usize)
            .cloned()
            .unwrap_or_else(|| "<input>".into())
    }

    fn record_site(
        &mut self,
        fn_disp: &str,
        kind: TrapKind,
        proved: bool,
        span: Span,
        op: impl Into<String>,
        reason: impl Into<String>,
    ) {
        self.summary.total_sites += 1;
        if proved {
            self.summary.eliminated_sites += 1;
            match kind {
                TrapKind::BoundsCheck => self.summary.bounds_eliminated += 1,
                TrapKind::IntOverflow => self.summary.overflow_eliminated += 1,
                TrapKind::DivByZero => self.summary.div_zero_eliminated += 1,
                TrapKind::NarrowingCast => self.summary.cast_eliminated += 1,
            }
        } else {
            self.summary.residual_sites += 1;
            match kind {
                TrapKind::BoundsCheck => self.summary.bounds_residual += 1,
                TrapKind::IntOverflow => self.summary.overflow_residual += 1,
                TrapKind::DivByZero => self.summary.div_zero_residual += 1,
                TrapKind::NarrowingCast => self.summary.cast_residual += 1,
            }
            self.residual.push(ResidualTrapSite {
                file: self.file_display(span.file_id),
                file_id: span.file_id,
                line: span.line,
                col: span.col,
                span_start: span.start,
                span_end: span.end,
                function: fn_disp.to_string(),
                kind,
                op: op.into(),
                reason: reason.into(),
            });
        }
    }

    fn scan_fn_with_subst(
        &mut self,
        f: &FnDecl,
        inst: Option<&str>,
        fn_disp: &str,
        self_ty: Option<&TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
    ) {
        if f.is_ghost {
            return;
        }
        let mut locals = BTreeMap::new();
        for p in &f.params {
            let pty = if p.name == "self" && p.ty.display_name() == "Self" {
                self_ty
                    .map(|st| subst_type_expr(st, subst))
                    .unwrap_or_else(|| subst_type_expr(&p.ty, subst))
            } else {
                subst_type_expr(&p.ty, subst)
            };
            locals.insert(p.name.clone(), pty);
        }
        self.scan_block(&f.body, inst, fn_disp, &mut locals, subst, false);
    }

    fn scan_block(
        &mut self,
        blk: &Block,
        inst: Option<&str>,
        fn_disp: &str,
        locals: &mut BTreeMap<String, TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
        in_wrapping: bool,
    ) {
        for s in &blk.stmts {
            match s {
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. } => {
                    self.scan_expr(value, inst, fn_disp, locals, subst, in_wrapping);
                    self.update_locals_for_binding_stmt(s, locals, subst);
                }
                Stmt::Assign {
                    id,
                    target,
                    op,
                    value,
                    span,
                } => {
                    // Use `hir.index_assigns` (`IndexAssignKind`) for indexed writes instead of
                    // misclassifying custom `IndexMut` targets via `hir.index_ops`.
                    if let ExprKind::Index {
                        target: rec_target,
                        index,
                    } = &target.kind
                    {
                        self.scan_expr(rec_target, inst, fn_disp, locals, subst, in_wrapping);
                        self.scan_expr(index, inst, fn_disp, locals, subst, in_wrapping);
                        let is_user_impl = self
                            .report
                            .semantic
                            .hir
                            .index_assigns
                            .get(id)
                            .is_some_and(|aop| matches!(aop.kind, IndexAssignKind::UserImpl { .. }));
                        if !is_user_impl && !matches!(index.kind, ExprKind::Range { .. }) {
                            let proved = Self::proved_in(
                                &self.report.mir.proved_safe_indices,
                                target.id,
                                inst,
                            ) || Self::proved_in(
                                &self.report.mir.proved_safe_indices,
                                *id,
                                inst,
                            );
                            self.record_site(
                                fn_disp,
                                TrapKind::BoundsCheck,
                                proved,
                                target.span,
                                "index[]=",
                                "indexed write not statically proved within `0 <= idx < len(target)`",
                            );
                        }
                    } else {
                        self.scan_expr(target, inst, fn_disp, locals, subst, in_wrapping);
                    }
                    self.scan_expr(value, inst, fn_disp, locals, subst, in_wrapping);
                    let eff_wrap =
                        in_wrapping || self.report.semantic.hir.wrapping_arith_nodes.contains(id);
                    let is_int_op =
                        self.is_integer_arith_operands(*id, target, value, locals, subst);
                    if is_int_op
                        && !eff_wrap
                        && matches!(op, AssignOp::AddSet | AssignOp::SubSet | AssignOp::MulSet)
                    {
                        let proved =
                            Self::proved_in(&self.report.mir.proved_no_overflow, *id, inst);
                        let sym = match op {
                            AssignOp::AddSet => "+=",
                            AssignOp::SubSet => "-=",
                            AssignOp::MulSet => "*=",
                            _ => "op=",
                        };
                        self.record_site(
                            fn_disp,
                            TrapKind::IntOverflow,
                            proved,
                            *span,
                            sym,
                            "compound integer assignment not statically proved overflow-free",
                        );
                    }
                    if is_int_op && matches!(op, AssignOp::DivSet) {
                        let proved =
                            Self::proved_in(&self.report.mir.proved_nonzero_divs, *id, inst);
                        self.record_site(
                            fn_disp,
                            TrapKind::DivByZero,
                            proved,
                            *span,
                            "/=",
                            "compound assignment divisor not statically proved != 0",
                        );
                    }
                    if is_int_op && matches!(op, AssignOp::ShlSet | AssignOp::ShrSet) {
                        let proved =
                            Self::proved_in(&self.report.mir.proved_no_overflow, *id, inst);
                        let sym = if matches!(op, AssignOp::ShlSet) { "<<=" } else { ">>=" };
                        self.record_site(
                            fn_disp,
                            TrapKind::IntOverflow,
                            proved,
                            *span,
                            sym,
                            "compound shift count not statically proved within `0 <= shift < bit_width`",
                        );
                    }
                }
                Stmt::Return { value: Some(e), .. }
                | Stmt::Expr { expr: e, .. }
                | Stmt::Assert {
                    cond: e,
                    proof: None,
                    ..
                } => {
                    self.scan_expr(e, inst, fn_disp, locals, subst, in_wrapping);
                }
                Stmt::While { cond, body, .. } => {
                    self.scan_expr(cond, inst, fn_disp, locals, subst, in_wrapping);
                    let mut inner = locals.clone();
                    self.scan_block(body, inst, fn_disp, &mut inner, subst, in_wrapping);
                }
                Stmt::For {
                    binding,
                    iter,
                    body,
                    ..
                } => {
                    self.scan_expr(iter, inst, fn_disp, locals, subst, in_wrapping);
                    let mut inner = locals.clone();
                    let elem_ty = match &iter.kind {
                        ExprKind::Range { .. } => Some(named_ty("Int")),
                        _ => self.infer_expr_ty(iter, locals, subst).and_then(|ity| {
                            match self.resolve_base_ty(&ity) {
                                TypeExpr::Array { elem, .. } => Some(*elem),
                                TypeExpr::Named { name, args, .. }
                                    if matches!(name.as_str(), "List" | "Span" | "MutSpan") =>
                                {
                                    args.first().cloned()
                                }
                                TypeExpr::Named { name, .. }
                                    if matches!(name.as_str(), "Bytes" | "BytesSlice") =>
                                {
                                    Some(named_ty("UInt8"))
                                }
                                _ => None,
                            }
                        }),
                    };
                    match binding {
                        ForBinding::Ident(v) => {
                            set_local_or_shadow(&mut inner, v, elem_ty);
                        }
                        ForBinding::Tuple(vs) => {
                            let elems = elem_ty.and_then(|et| match self.resolve_base_ty(&et) {
                                TypeExpr::Tuple(es, _) => Some(es),
                                _ => None,
                            });
                            for (idx, v) in vs.iter().enumerate() {
                                let ty = elems.as_ref().and_then(|es| es.get(idx).cloned());
                                set_local_or_shadow(&mut inner, v, ty);
                            }
                        }
                    }
                    self.scan_block(body, inst, fn_disp, &mut inner, subst, in_wrapping);
                }
                Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                    let mut inner = locals.clone();
                    self.scan_block(body, inst, fn_disp, &mut inner, subst, in_wrapping);
                }
                Stmt::Assert { proof: Some(_), .. }
                | Stmt::Ghost { .. }
                | Stmt::Return { value: None, .. }
                | Stmt::Break { .. }
                | Stmt::Continue { .. } => {}
            }
        }
        if let Some(tail) = &blk.tail {
            self.scan_expr(tail, inst, fn_disp, locals, subst, in_wrapping);
        }
    }

    fn scan_expr(
        &mut self,
        expr: &Expr,
        inst: Option<&str>,
        fn_disp: &str,
        locals: &BTreeMap<String, TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
        in_wrapping: bool,
    ) {
        if let Some(gc) = self.report.semantic.hir.generic_calls.get(&expr.id) {
            let sub_args: Vec<TypeExpr> = gc
                .type_args
                .iter()
                .map(|ta| subst_type_expr(ta, subst))
                .collect();
            self.discovered_generic_calls
                .push_back((gc.callee_name.clone(), sub_args));
        }
        if let Some(mc) = self.report.semantic.hir.method_calls.get(&expr.id) {
            let sub_recv = subst_type_expr(&mc.receiver_ty, subst);
            let sub_args: Vec<TypeExpr> = mc
                .type_args
                .iter()
                .map(|ta| subst_type_expr(ta, subst))
                .collect();
            self.discovered_method_calls
                .push_back((sub_recv, mc.method_name.clone(), sub_args));
        }
        let eff_wrap =
            in_wrapping || self.report.semantic.hir.wrapping_arith_nodes.contains(&expr.id);
        match &expr.kind {
            ExprKind::Index { target, index } => {
                let is_user_impl = self
                    .report
                    .semantic
                    .hir
                    .index_ops
                    .get(&expr.id)
                    .is_some_and(|op| matches!(op.kind, IndexTargetKind::UserImpl { .. }));
                if !is_user_impl && !matches!(index.kind, ExprKind::Range { .. }) {
                    let proved =
                        Self::proved_in(&self.report.mir.proved_safe_indices, expr.id, inst);
                    self.record_site(
                        fn_disp,
                        TrapKind::BoundsCheck,
                        proved,
                        expr.span,
                        "index[]",
                        "index not statically proved within `0 <= idx < len(target)`",
                    );
                }
                self.scan_expr(target, inst, fn_disp, locals, subst, in_wrapping);
                self.scan_expr(index, inst, fn_disp, locals, subst, in_wrapping);
            }
            ExprKind::Binary { op, left, right } => {
                let is_int_op =
                    self.is_integer_arith_operands(expr.id, left, right, locals, subst);
                if is_int_op {
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul if !eff_wrap => {
                            let proved = Self::proved_in(
                                &self.report.mir.proved_no_overflow,
                                expr.id,
                                inst,
                            );
                            let sym = match op {
                                BinOp::Add => "+",
                                BinOp::Sub => "-",
                                BinOp::Mul => "*",
                                _ => "op",
                            };
                            self.record_site(
                                fn_disp,
                                TrapKind::IntOverflow,
                                proved,
                                expr.span,
                                sym,
                                "integer arithmetic not statically proved within target width bounds",
                            );
                        }
                        BinOp::Shl | BinOp::Shr => {
                            let proved = Self::proved_in(
                                &self.report.mir.proved_no_overflow,
                                expr.id,
                                inst,
                            );
                            let sym = if matches!(op, BinOp::Shl) { "<<" } else { ">>" };
                            self.record_site(
                                fn_disp,
                                TrapKind::IntOverflow,
                                proved,
                                expr.span,
                                sym,
                                "shift count not statically proved within `0 <= shift < bit_width`",
                            );
                        }
                        BinOp::Div | BinOp::Mod => {
                            let nz_proved = Self::proved_in(
                                &self.report.mir.proved_nonzero_divs,
                                expr.id,
                                inst,
                            );
                            let sym = if matches!(op, BinOp::Div) { "/" } else { "%" };
                            self.record_site(
                                fn_disp,
                                TrapKind::DivByZero,
                                nz_proved,
                                expr.span,
                                sym,
                                "divisor not statically proved != 0",
                            );
                        }
                        _ => {}
                    }
                }
                self.scan_expr(left, inst, fn_disp, locals, subst, in_wrapping);
                self.scan_expr(right, inst, fn_disp, locals, subst, in_wrapping);
            }
            ExprKind::Unary { op, expr: inner } => {
                let inner_is_int = !self.report.semantic.hir.op_calls.contains_key(&expr.id)
                    && self
                        .infer_scalar_kind(inner, locals, subst)
                        .is_some_and(|k| k.is_int());
                if matches!(op, UnOp::Neg)
                    && !eff_wrap
                    && inner_is_int
                    && !matches!(inner.kind, ExprKind::Int(_))
                {
                    let proved =
                        Self::proved_in(&self.report.mir.proved_no_overflow, expr.id, inst);
                    self.record_site(
                        fn_disp,
                        TrapKind::IntOverflow,
                        proved,
                        expr.span,
                        "unary -",
                        "signed negation not statically proved != MIN",
                    );
                }
                self.scan_expr(inner, inst, fn_disp, locals, subst, in_wrapping);
            }
            ExprKind::TryCast { expr: inner, ty, returns_option } => {
                if !*returns_option {
                    let eff_ty = subst_type_expr(ty, subst);
                    let proved = Self::proved_in(&self.report.mir.infallible_casts, expr.id, inst);
                    self.record_site(
                        fn_disp,
                        TrapKind::NarrowingCast,
                        proved,
                        expr.span,
                        format!("as? {}", eff_ty.display_name()),
                        "fallible refinement/narrowing cast not statically proved infallible",
                    );
                }
                self.scan_expr(inner, inst, fn_disp, locals, subst, in_wrapping);
            }
            ExprKind::Cast { expr: inner, ty, mode } => {
                if !eff_wrap
                    && !matches!(mode, taut_syntax::CastMode::Wrapping)
                    && self.is_narrowing_int_cast(inner, ty, locals, subst)
                {
                    let eff_ty = subst_type_expr(ty, subst);
                    let proved =
                        Self::proved_in(&self.report.mir.infallible_casts, expr.id, inst);
                    self.record_site(
                        fn_disp,
                        TrapKind::NarrowingCast,
                        proved,
                        expr.span,
                        format!("as {}", eff_ty.display_name()),
                        "narrowing integer cast not statically proved truncation-free",
                    );
                }
                self.scan_expr(inner, inst, fn_disp, locals, subst, in_wrapping);
            }
            ExprKind::Field { target: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::Try(e)
            | ExprKind::Await(e)
            | ExprKind::Old(e)
            | ExprKind::ArrayRepeat { value: e, .. }
            | ExprKind::GenericInst { expr: e, .. }
            | ExprKind::MatchPred { scrutinee: e, .. } => {
                self.scan_expr(e, inst, fn_disp, locals, subst, in_wrapping);
            }
            ExprKind::Call { callee, args } => {
                self.scan_expr(callee, inst, fn_disp, locals, subst, in_wrapping);
                for a in args {
                    self.scan_expr(&a.value, inst, fn_disp, locals, subst, in_wrapping);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    self.scan_expr(v, inst, fn_disp, locals, subst, in_wrapping);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.scan_expr(base, inst, fn_disp, locals, subst, in_wrapping);
                for (_, v) in fields {
                    self.scan_expr(v, inst, fn_disp, locals, subst, in_wrapping);
                }
            }
            ExprKind::List(es) | ExprKind::Tuple(es) => {
                for e in es {
                    self.scan_expr(e, inst, fn_disp, locals, subst, in_wrapping);
                }
            }
            ExprKind::Range { start, end } => {
                self.scan_expr(start, inst, fn_disp, locals, subst, in_wrapping);
                self.scan_expr(end, inst, fn_disp, locals, subst, in_wrapping);
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.scan_expr(cond, inst, fn_disp, locals, subst, in_wrapping);
                let mut inner = locals.clone();
                self.scan_block(then_block, inst, fn_disp, &mut inner, subst, in_wrapping);
                if let Some(eb) = else_branch {
                    self.scan_expr(eb, inst, fn_disp, locals, subst, in_wrapping);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.scan_expr(scrutinee, inst, fn_disp, locals, subst, in_wrapping);
                let scrut_ty = self.infer_expr_ty(scrutinee, locals, subst);
                for a in arms {
                    let mut arm_locals = locals.clone();
                    for pat in &a.patterns {
                        self.bind_pattern_types(pat, scrut_ty.as_ref(), &mut arm_locals);
                    }
                    if let Some(g) = &a.guard {
                        self.scan_expr(g, inst, fn_disp, &arm_locals, subst, in_wrapping);
                    }
                    self.scan_expr(&a.body, inst, fn_disp, &arm_locals, subst, in_wrapping);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) => {
                let mut inner = locals.clone();
                self.scan_block(b, inst, fn_disp, &mut inner, subst, in_wrapping);
            }
            ExprKind::Wrapping(b) => {
                let mut inner = locals.clone();
                self.scan_block(b, inst, fn_disp, &mut inner, subst, true);
            }
            ExprKind::Lambda { params, body, .. } => {
                let mut inner = locals.clone();
                for p in params {
                    set_local_or_shadow(
                        &mut inner,
                        &p.name,
                        p.ty.as_ref().map(|pty| subst_type_expr(pty, subst)),
                    );
                }
                self.scan_expr(body, inst, fn_disp, &inner, subst, in_wrapping);
            }
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Ident(_)
            | ExprKind::UnitValue { .. }
            | ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
        }
    }
}

/// Collects a complete residual runtime-trap report across `program` (including concrete generic
/// instantiations) using the verified `ProofSet`s and `VerifiedHir` in `report`.
/// Set `include_std = false` to focus on user code (matching `taut check`).
pub fn collect_residual_traps(
    program: &Program,
    report: &CheckReport,
    include_std: bool,
) -> ResidualTrapReport {
    let mut ctx = TrapScanCtx::new(program, report);
    let is_std_fid = |fid: u32| -> bool {
        program
            .source_files
            .get(fid as usize)
            .is_some_and(|p| canonical_std_rel_path(p).is_some())
    };
    let empty_subst = BTreeMap::new();

    // Index generic function & impl templates so we can transitively specialize every concrete
    // instantiation (`outer[Int] -> inner[T] -> inner[Int]`) with exact canonical `ProofKey`
    // isolation and ZERO global type-parameter name collisions!
    let mut generic_fns: BTreeMap<String, &FnDecl> = BTreeMap::new();
    let mut generic_impls: BTreeMap<(String, String), (&taut_syntax::ImplDecl, &FnDecl)> =
        BTreeMap::new();

    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if !include_std && is_std_fid(f.span.file_id) {
                    continue;
                }
                if f.type_params.is_empty() {
                    ctx.scan_fn_with_subst(f, None, &f.name, None, &empty_subst);
                } else {
                    generic_fns.insert(f.name.clone(), f);
                }
            }
            Item::Impl(imp) => {
                if !include_std && is_std_fid(imp.span.file_id) {
                    continue;
                }
                let tname = imp.target_ty.display_name();
                let head = tname.split('[').next().unwrap_or(&tname).to_string();
                for m in &imp.methods {
                    if imp.type_params.is_empty() && m.type_params.is_empty() {
                        let disp = format!("{}.{}", head, m.name);
                        ctx.scan_fn_with_subst(m, None, &disp, Some(&imp.target_ty), &empty_subst);
                    } else {
                        generic_impls.insert((head.clone(), m.name.clone()), (imp, m));
                    }
                }
            }
            _ => {}
        }
    }

    // Build a worklist closure over ALL concrete generic function & method instantiations
    // discovered from concrete roots (including transitive calls inside generic bodies after
    // substituting the enclosing template's type parameters!).
    let mut seen_mono_fns: BTreeSet<String> = BTreeSet::new();
    let mut seen_mono_methods: BTreeSet<String> = BTreeSet::new();

    // Track each generic item's OWN type parameters by exact span so concrete HIR calls
    // originating outside scanned user items can seed the worklist without EVER rejecting a
    // concrete nominal type that happens to share a name with an unrelated generic parameter.
    let mut generic_item_scopes: Vec<(u32, usize, usize, BTreeSet<String>)> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) if !f.type_params.is_empty() => {
                generic_item_scopes.push((
                    f.span.file_id,
                    f.span.start,
                    f.body.span.end.max(f.span.end),
                    f.type_params.iter().cloned().collect(),
                ));
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if !imp.type_params.is_empty() || !m.type_params.is_empty() {
                        let mut tps: BTreeSet<String> = imp.type_params.iter().cloned().collect();
                        tps.extend(m.type_params.iter().cloned());
                        generic_item_scopes.push((
                            m.span.file_id,
                            m.span.start,
                            m.body.span.end.max(m.span.end),
                            tps,
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    let scope_tps_for_span = |sp: Span| -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for (fid, s, e, tps) in &generic_item_scopes {
            if *fid == sp.file_id && sp.start >= *s && sp.start <= *e {
                out.extend(tps.iter().cloned());
            }
        }
        out
    };
    for gc in report.semantic.hir.generic_calls.values() {
        if gc.type_args.is_empty() {
            continue;
        }
        let stps = scope_tps_for_span(gc.span);
        if gc.type_args.iter().any(|ta| type_contains_param(ta, &stps)) {
            continue;
        }
        ctx.discovered_generic_calls
            .push_back((gc.callee_name.clone(), gc.type_args.clone()));
    }
    for mc in report.semantic.hir.method_calls.values() {
        let stps = scope_tps_for_span(mc.span);
        if type_contains_param(&mc.receiver_ty, &stps)
            || mc.type_args.iter().any(|ta| type_contains_param(ta, &stps))
        {
            continue;
        }
        ctx.discovered_method_calls.push_back((
            mc.receiver_ty.clone(),
            mc.method_name.clone(),
            mc.type_args.clone(),
        ));
    }

    while !ctx.discovered_generic_calls.is_empty() || !ctx.discovered_method_calls.is_empty() {
        while let Some((callee_name, type_args)) = ctx.discovered_generic_calls.pop_front() {
            if type_args.is_empty() {
                continue;
            }
            let Some(&f) = generic_fns.get(&callee_name) else {
                continue;
            };
            if f.type_params.len() != type_args.len() {
                continue;
            }
            let mut subst = BTreeMap::new();
            for (tp, ta) in f.type_params.iter().zip(type_args.iter()) {
                subst.insert(tp.clone(), ta.clone());
            }
            let mono_key = mangle_mono_fn_name(&f.name, &f.type_params, &subst);
            if !seen_mono_fns.insert(mono_key.clone()) {
                continue;
            }
            let ta_disp: Vec<String> = type_args.iter().map(|t| t.display_name()).collect();
            let disp = format!("{}[{}]", f.name, ta_disp.join(", "));
            ctx.scan_fn_with_subst(f, Some(&mono_key), &disp, None, &subst);
        }

        while let Some((receiver_ty, method_name, type_args)) =
            ctx.discovered_method_calls.pop_front()
        {
            let TypeExpr::Named {
                name: rname,
                args: rargs,
                ..
            } = &receiver_ty
            else {
                continue;
            };
            let Some(&(imp, m)) = generic_impls.get(&(rname.clone(), method_name.clone())) else {
                continue;
            };
            let mut combined_tps = Vec::new();
            for tp in &imp.type_params {
                if !combined_tps.contains(tp) {
                    combined_tps.push(tp.clone());
                }
            }
            for tp in &m.type_params {
                if !combined_tps.contains(tp) {
                    combined_tps.push(tp.clone());
                }
            }
            let mut combined_args = rargs.clone();
            combined_args.extend(type_args.iter().cloned());
            if combined_tps.len() != combined_args.len() {
                continue;
            }
            let mut subst = BTreeMap::new();
            for (tp, ta) in combined_tps.iter().zip(combined_args.iter()) {
                subst.insert(tp.clone(), ta.clone());
            }
            let base_sym = format!("__m__{}__{}", rname, m.name);
            let mono_key = mangle_mono_fn_name(&base_sym, &combined_tps, &subst);
            if !seen_mono_methods.insert(mono_key.clone()) {
                continue;
            }
            let disp = format!("{}.{}", receiver_ty.display_name(), m.name);
            ctx.scan_fn_with_subst(m, Some(&mono_key), &disp, Some(&receiver_ty), &subst);
        }
    }

    ctx.residual.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.col.cmp(&b.col))
            .then_with(|| a.function.cmp(&b.function))
            .then_with(|| a.kind.cmp(&b.kind))
            .then_with(|| a.op.cmp(&b.op))
    });
    ResidualTrapReport {
        summary: ctx.summary,
        residual_traps: ctx.residual,
    }
}
