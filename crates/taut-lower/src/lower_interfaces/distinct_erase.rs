//! Pass 4.4: Nominal (`@distinct`) type alias erasure (`D-54`) while preserving direct
//! `Option[NicheT]` wrappers so `taut-mir` lowers them to 0-tag-byte scalar representations.

use std::collections::BTreeMap;
use taut_syntax::ast_visit::AstMutVisitor;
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

struct DistinctTypeEraser<'a> {
    aliases: &'a BTreeMap<String, TypeAliasDecl>,
    niches: &'a BTreeMap<String, taut_syntax::layout::NicheSpec>,
}

impl AstMutVisitor for DistinctTypeEraser<'_> {
    fn visit_type_expr_mut(&mut self, ty: &mut TypeExpr) {
        *ty = erase_distinct_ty(ty, self.aliases, self.niches, 0);
    }

    fn visit_item_mut(&mut self, item: &mut Item) {
        match item {
            Item::Fn(f) => {
                for p in &mut f.params {
                    self.visit_type_expr_mut(&mut p.ty);
                }
                if let Some(rt) = &mut f.ret_ty {
                    self.visit_type_expr_mut(rt);
                }
                self.visit_block_mut(&mut f.body);
            }
            Item::Record(r) => {
                for f in &mut r.fields {
                    self.visit_type_expr_mut(&mut f.ty);
                }
            }
            Item::Enum(e) => {
                for v in &mut e.variants {
                    for f in &mut v.fields {
                        self.visit_type_expr_mut(&mut f.ty);
                    }
                }
            }
            Item::Union(u) => {
                for f in &mut u.fields {
                    self.visit_type_expr_mut(&mut f.ty);
                }
            }
            Item::ExternFn(ef) => {
                for p in &mut ef.params {
                    self.visit_type_expr_mut(&mut p.ty);
                }
                if let Some(rt) = &mut ef.ret_ty {
                    self.visit_type_expr_mut(rt);
                }
            }
            Item::Const(c) => {
                self.visit_type_expr_mut(&mut c.ty);
                self.visit_expr_mut(&mut c.value);
            }
            _ => {}
        }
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
    let mut eraser = DistinctTypeEraser { aliases, niches };
    for item in items.iter_mut() {
        eraser.visit_item_mut(item);
    }
}
