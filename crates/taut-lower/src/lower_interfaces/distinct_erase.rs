//! Pass 4.4: Nominal (`@distinct`) type alias erasure (`D-54`) while preserving direct
//! `Option[NicheT]` wrappers so `taut-mir` lowers them to 0-tag-byte scalar representations.

use std::collections::BTreeMap;
use taut_syntax::*;

use super::instantiate_alias_base;

fn resolve_transparent_alias_decl(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeAliasDecl>,
) -> TypeExpr {
    let mut cur = ty.clone();
    for _ in 0..8 {
        if let TypeExpr::Named { name, args, .. } = &cur
            && let Some(ta) = aliases.get(name)
            && !ta.is_distinct
        {
            cur = instantiate_alias_base(ta, args);
            continue;
        }
        break;
    }
    cur
}

fn erase_distinct_ty(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeAliasDecl>,
    niches: &BTreeMap<String, taut_syntax::layout::NicheSpec>,
    depth: usize,
) -> TypeExpr {
    if depth > 12 {
        return ty.clone();
    }
    match ty {
        TypeExpr::Named {
            name,
            version,
            args,
            span,
        } => {
            if !niches.is_empty() && name == "Option" && args.len() == 1 {
                let unwrapped = resolve_transparent_alias_decl(&args[0], aliases);
                if let TypeExpr::Named {
                    name: inner_name, ..
                } = &unwrapped
                    && niches.contains_key(inner_name)
                {
                    return TypeExpr::Named {
                        name: name.clone(),
                        version: version.clone(),
                        args: vec![unwrapped],
                        span: *span,
                    };
                }
            }
            let erased_args: Vec<TypeExpr> = args
                .iter()
                .map(|a| erase_distinct_ty(a, aliases, niches, depth + 1))
                .collect();
            if let Some(ta) = aliases.get(name)
                && ta.is_distinct
            {
                let inst = instantiate_alias_base(ta, &erased_args);
                return erase_distinct_ty(&inst, aliases, niches, depth + 1);
            }
            TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: erased_args,
                span: *span,
            }
        }
        TypeExpr::Tuple(elems, span) => TypeExpr::Tuple(
            elems
                .iter()
                .map(|e| erase_distinct_ty(e, aliases, niches, depth + 1))
                .collect(),
            *span,
        ),
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(erase_distinct_ty(elem, aliases, niches, depth + 1)),
            len: *len,
            span: *span,
        },
        TypeExpr::Fn {
            params,
            ret,
            effects,
            contract,
            span,
        } => TypeExpr::Fn {
            params: params
                .iter()
                .map(|p| erase_distinct_ty(p, aliases, niches, depth + 1))
                .collect(),
            ret: ret
                .as_ref()
                .map(|r| Box::new(erase_distinct_ty(r, aliases, niches, depth + 1))),
            effects: effects.clone(),
            contract: contract.clone(),
            span: *span,
        },
        TypeExpr::Dyn { .. } => ty.clone(),
    }
}

fn erase_distinct_in_expr(
    expr: &mut Expr,
    aliases: &BTreeMap<String, TypeAliasDecl>,
    niches: &BTreeMap<String, taut_syntax::layout::NicheSpec>,
) {
    match &mut expr.kind {
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
            erase_distinct_in_expr(inner, aliases, niches);
            *ty = erase_distinct_ty(ty, aliases, niches, 0);
        }
        ExprKind::MatchPred { scrutinee: inner, .. } => {
            erase_distinct_in_expr(inner, aliases, niches)
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range { start: left, end: right }
        | ExprKind::Index { target: left, index: right } => {
            erase_distinct_in_expr(left, aliases, niches);
            erase_distinct_in_expr(right, aliases, niches);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::ArrayRepeat { value: inner, .. } => {
            erase_distinct_in_expr(inner, aliases, niches)
        }
        ExprKind::GenericInst { expr: inner, type_args } => {
            erase_distinct_in_expr(inner, aliases, niches);
            for ta in type_args {
                *ta = erase_distinct_ty(ta, aliases, niches, 0);
            }
        }
        ExprKind::Call { callee, args } => {
            erase_distinct_in_expr(callee, aliases, niches);
            for a in args {
                erase_distinct_in_expr(&mut a.value, aliases, niches);
            }
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                if let Some(t) = &mut p.ty {
                    *t = erase_distinct_ty(t, aliases, niches, 0);
                }
            }
            if let Some(rt) = ret_ty {
                *rt = erase_distinct_ty(rt, aliases, niches, 0);
            }
            erase_distinct_in_expr(body, aliases, niches);
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                erase_distinct_in_expr(v, aliases, niches);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            erase_distinct_in_expr(base, aliases, niches);
            for (_, v) in fields {
                erase_distinct_in_expr(v, aliases, niches);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                erase_distinct_in_expr(e, aliases, niches);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            erase_distinct_in_expr(cond, aliases, niches);
            erase_distinct_in_block(then_block, aliases, niches);
            if let Some(eb) = else_branch {
                erase_distinct_in_expr(eb, aliases, niches);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            erase_distinct_in_expr(iter, aliases, niches);
            erase_distinct_in_block(body, aliases, niches);
        }
        ExprKind::MacroCall { args, .. } => {
            for a in args {
                erase_distinct_in_expr(a, aliases, niches);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            erase_distinct_in_expr(scrutinee, aliases, niches);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    erase_distinct_in_expr(g, aliases, niches);
                }
                erase_distinct_in_expr(&mut arm.body, aliases, niches);
            }
        }
        ExprKind::QuoteMatchArms(arms) => {
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    erase_distinct_in_expr(g, aliases, niches);
                }
                erase_distinct_in_expr(&mut arm.body, aliases, niches);
            }
        }
        ExprKind::QuoteItems(items) => {
            erase_distinct_type_aliases(items, aliases, niches);
        }
        ExprKind::Quantifier {
            var_ty,
            triggers,
            lo,
            hi,
            body,
            ..
        } => {
            if let Some(vt) = var_ty {
                **vt = erase_distinct_ty(vt, aliases, niches, 0);
            }
            for tr in triggers {
                erase_distinct_in_expr(tr, aliases, niches);
            }
            erase_distinct_in_expr(lo, aliases, niches);
            erase_distinct_in_expr(hi, aliases, niches);
            erase_distinct_in_expr(body, aliases, niches);
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b) => {
            erase_distinct_in_block(b, aliases, niches);
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. } => {}
    }
}

fn erase_distinct_in_block(
    blk: &mut Block,
    aliases: &BTreeMap<String, TypeAliasDecl>,
    niches: &BTreeMap<String, taut_syntax::layout::NicheSpec>,
) {
    for stmt in &mut blk.stmts {
        match stmt {
            Stmt::Let { ty, value, .. } => {
                if let Some(t) = ty {
                    *t = erase_distinct_ty(t, aliases, niches, 0);
                }
                erase_distinct_in_expr(value, aliases, niches);
            }
            Stmt::LetTuple { ty, value, .. } => {
                if let Some(t) = ty {
                    *t = erase_distinct_ty(t, aliases, niches, 0);
                }
                erase_distinct_in_expr(value, aliases, niches);
            }
            Stmt::LetRecord { ty, value, .. } => {
                *ty = erase_distinct_ty(ty, aliases, niches, 0);
                erase_distinct_in_expr(value, aliases, niches);
            }
            Stmt::Expr { expr: value, .. } => {
                erase_distinct_in_expr(value, aliases, niches);
            }
            Stmt::Assert { cond, proof, .. } => {
                erase_distinct_in_expr(cond, aliases, niches);
                if let Some(pb) = proof {
                    erase_distinct_in_block(pb, aliases, niches);
                }
            }
            Stmt::Assign { target, value, .. } => {
                erase_distinct_in_expr(target, aliases, niches);
                erase_distinct_in_expr(value, aliases, niches);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    erase_distinct_in_expr(v, aliases, niches);
                }
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    erase_distinct_in_expr(v, aliases, niches);
                }
            }
            Stmt::Continue { .. } => {}
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                erase_distinct_in_expr(cond, aliases, niches);
                for inv in invariants {
                    erase_distinct_in_expr(inv, aliases, niches);
                }
                if let Some(dec) = decreases {
                    erase_distinct_in_expr(dec, aliases, niches);
                }
                erase_distinct_in_block(body, aliases, niches);
            }
            Stmt::For {
                iter,
                step,
                invariants,
                decreases,
                body,
                ..
            } => {
                erase_distinct_in_expr(iter, aliases, niches);
                if let Some(s) = step {
                    erase_distinct_in_expr(s, aliases, niches);
                }
                for inv in invariants {
                    erase_distinct_in_expr(inv, aliases, niches);
                }
                if let Some(dec) = decreases {
                    erase_distinct_in_expr(dec, aliases, niches);
                }
                erase_distinct_in_block(body, aliases, niches);
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => erase_distinct_in_block(body, aliases, niches),
        }
    }
    if let Some(t) = &mut blk.tail {
        erase_distinct_in_expr(t, aliases, niches);
    }
}

pub(super) fn erase_distinct_type_aliases(
    items: &mut [Item],
    aliases: &BTreeMap<String, TypeAliasDecl>,
    niches: &BTreeMap<String, taut_syntax::layout::NicheSpec>,
) {
    if !aliases.values().any(|ta| ta.is_distinct) {
        return;
    }
    for item in items.iter_mut() {
        match item {
            Item::Fn(f) => {
                for p in &mut f.params {
                    p.ty = erase_distinct_ty(&p.ty, aliases, niches, 0);
                }
                if let Some(rt) = &mut f.ret_ty {
                    *rt = erase_distinct_ty(rt, aliases, niches, 0);
                }
                erase_distinct_in_block(&mut f.body, aliases, niches);
            }
            Item::Record(r) => {
                for f in &mut r.fields {
                    f.ty = erase_distinct_ty(&f.ty, aliases, niches, 0);
                }
            }
            Item::Enum(e) => {
                for v in &mut e.variants {
                    for f in &mut v.fields {
                        f.ty = erase_distinct_ty(&f.ty, aliases, niches, 0);
                    }
                }
            }
            Item::Union(u) => {
                for f in &mut u.fields {
                    f.ty = erase_distinct_ty(&f.ty, aliases, niches, 0);
                }
            }
            Item::ExternFn(ef) => {
                for p in &mut ef.params {
                    p.ty = erase_distinct_ty(&p.ty, aliases, niches, 0);
                }
                if let Some(rt) = &mut ef.ret_ty {
                    *rt = erase_distinct_ty(rt, aliases, niches, 0);
                }
            }
            Item::Const(c) => {
                c.ty = erase_distinct_ty(&c.ty, aliases, niches, 0);
                erase_distinct_in_expr(&mut c.value, aliases, niches);
            }
            _ => {}
        }
    }
}
