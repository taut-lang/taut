//! `@layout.niche(val)` sentinel specification, constant evaluation, and `LayoutEngine`
//! niche-option query/erasure helpers.

use std::collections::BTreeMap;

use crate::ast::{Attr, Expr, ExprKind, TypeExpr, UnOp};
use crate::layout::{LayoutEngine, ScalarKind};
use crate::span::Span;

/// Returns `true` for target-dependent / pointer-width integer types whose size or range
/// varies across 32-bit, Win64 LLP64, and LP64 targets and are therefore rejected in
/// `@layout.niche(...)` (`E0806`).
#[inline]
pub fn is_target_dependent_niche_int(name: &str) -> bool {
    matches!(name, "USize" | "ISize" | "CSize" | "CLong" | "CULong")
}

/// Declared or statically verified `@layout.niche(val)` sentinel specification on a nominal
/// scalar `type` or `@ffi.repr(<IntTy>)` unit `enum`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct NicheSpec {
    /// Backing machine integer scalar kind (`I8..I64`, `U8..U64`).
    pub scalar: ScalarKind,
    /// Exact mathematical integer value of the niche sentinel (fits in `scalar.min_i128()..=scalar.max_i128()`).
    pub value_i128: i128,
}

impl NicheSpec {
    /// Raw 64-bit two's-complement bit pattern representing `self.value_i128` for `self.scalar`.
    pub fn raw_i64(self) -> i64 {
        if self.scalar == ScalarKind::U64 {
            (self.value_i128 as u64) as i64
        } else {
            self.value_i128 as i64
        }
    }
}

/// Extracts a single `@layout.niche(<expr>)` attribute argument from `attrs`.
/// Returns `None` if no `@layout.niche` attribute is present, `Some(Ok((expr, span)))` if a single
/// positional argument is present, or `Some(Err((message, span)))` on malformed/duplicate usage.
pub fn extract_niche_attr_raw(attrs: &[Attr]) -> Option<Result<(&Expr, Span), (String, Span)>> {
    let mut found: Option<&Attr> = None;
    for a in attrs {
        if a.name == "layout.niche" {
            if found.is_some() {
                return Some(Err((
                    "duplicate `@layout.niche(...)` attribute on declaration".to_string(),
                    a.span,
                )));
            }
            found = Some(a);
        }
    }
    let a = found?;
    if a.args.len() != 1 || a.args[0].key.is_some() {
        return Some(Err((
            "`@layout.niche(...)` requires exactly 1 positional constant integer argument (e.g. `@layout.niche(-1i32)` or `@layout.niche(0u64)`)".to_string(),
            a.span,
        )));
    }
    Some(Ok((&a.args[0].value, a.span)))
}

/// Evaluates a constant integer expression inside `@layout.niche(...)`, returning
/// `(exact_i128_value, optional_explicit_scalar_suffix)`.
pub fn eval_const_niche_int_expr(expr: &Expr) -> Result<(i128, Option<ScalarKind>), String> {
    match &expr.kind {
        ExprKind::Int(n) => Ok((i128::from(*n), None)),
        ExprKind::Cast { expr: inner, ty, .. } => {
            let TypeExpr::Named { name, args, .. } = ty else {
                return Err(format!(
                    "`@layout.niche(...)` cast target `{}` must be a fixed-width integer scalar",
                    ty.display_name()
                ));
            };
            if !args.is_empty() || is_target_dependent_niche_int(name) {
                return Err(format!(
                    "`@layout.niche(...)` cast target `{}` must be an explicit fixed-width integer scalar (`Int8`..`Int64`, `UInt8`..`UInt64`)",
                    ty.display_name()
                ));
            }
            let Some(sk) = ScalarKind::from_name(name).filter(|k| k.is_int()) else {
                return Err(format!(
                    "`@layout.niche(...)` cast target `{}` must be a fixed-width integer scalar",
                    name
                ));
            };
            match &inner.kind {
                ExprKind::Int(n) => {
                    let val = if sk == ScalarKind::U64 {
                        i128::from(*n as u64)
                    } else {
                        i128::from(*n)
                    };
                    Ok((val, Some(sk)))
                }
                ExprKind::Unary {
                    op: UnOp::Neg,
                    expr: neg_inner,
                } => {
                    let (v, _) = eval_const_niche_int_expr(neg_inner)?;
                    Ok((-v, Some(sk)))
                }
                _ => {
                    let (v, _) = eval_const_niche_int_expr(inner)?;
                    Ok((v, Some(sk)))
                }
            }
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => {
            let (v, sk) = eval_const_niche_int_expr(inner)?;
            Ok((-v, sk))
        }
        _ => Err(
            "`@layout.niche(...)` argument must be a compile-time constant integer literal (e.g. `-1i32`, `0u64`, `255u8`)"
                .to_string(),
        ),
    }
}

/// Validates `@layout.niche(val)` against `backing_sk`, checking syntax, optional suffix match,
/// and exact machine integer range fit.
pub fn parse_niche_spec_for_scalar(
    attrs: &[Attr],
    backing_sk: ScalarKind,
) -> Option<Result<(NicheSpec, Span), (String, Span)>> {
    let raw = extract_niche_attr_raw(attrs)?;
    let (expr, attr_span) = match raw {
        Ok(v) => v,
        Err(e) => return Some(Err(e)),
    };
    if !backing_sk.is_int() {
        return Some(Err((
            format!(
                "`@layout.niche(...)` requires a fixed-width integer backing type, found `{}`",
                backing_sk.canonical_name()
            ),
            attr_span,
        )));
    }
    let (val, explicit_sk) = match eval_const_niche_int_expr(expr) {
        Ok(v) => v,
        Err(msg) => return Some(Err((msg, expr.span))),
    };
    if let Some(esk) = explicit_sk
        && esk != backing_sk
    {
        return Some(Err((
            format!(
                "`@layout.niche(...)` literal type `{}` does not match backing type `{}`",
                esk.canonical_name(),
                backing_sk.canonical_name()
            ),
            expr.span,
        )));
    }
    let (lo, hi) = (backing_sk.min_i128().unwrap(), backing_sk.max_i128().unwrap());
    if val < lo || val > hi {
        return Some(Err((
            format!(
                "`@layout.niche({})` is out of range for `{}` ({}..={})",
                val,
                backing_sk.canonical_name(),
                lo,
                hi
            ),
            expr.span,
        )));
    }
    Some(Ok((
        NicheSpec {
            scalar: backing_sk,
            value_i128: val,
        },
        attr_span,
    )))
}

impl LayoutEngine {
    /// Returns `true` if `ty` (or any alias in its base chain) names a target-dependent integer
    /// type (`USize`, `ISize`, `CSize`, `CLong`, `CULong`) forbidden in `@layout.niche(...)`.
    pub fn has_target_dependent_niche_int(&self, ty: &TypeExpr) -> bool {
        self.alias_chain_matches(ty, is_target_dependent_niche_int)
    }

    /// Resolves ONLY transparent (non-distinct) type aliases, preserving nominal `type`s and
    /// `@ffi.repr` unit enums so `@layout.niche` metadata remains visible before erasure.
    pub fn resolve_transparent_alias(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = &cur {
                if self.distinct_aliases.contains(name) || self.niches.contains_key(name) {
                    break;
                }
                if args.is_empty() {
                    if let Some(base) = self.aliases.get(name) {
                        cur = base.clone();
                        continue;
                    }
                } else if let Some((tps, base)) = self.generic_aliases.get(name)
                    && tps.len() == args.len()
                {
                    let mut subst = BTreeMap::new();
                    for (tp, arg) in tps.iter().zip(args.iter()) {
                        subst.insert(tp.clone(), arg.clone());
                    }
                    cur = crate::ast_visit::subst_type_expr(base, &subst);
                    continue;
                }
            }
            break;
        }
        cur
    }

    /// Returns `Some(NicheSpec)` iff `ty` (after unwrapping transparent aliases) names a nominal
    /// `type` or `@ffi.repr(<IntTy>)` unit `enum` declaring `@layout.niche(...)`.
    pub fn niche_spec_for_type(&self, ty: &TypeExpr) -> Option<NicheSpec> {
        let cur = self.resolve_transparent_alias(ty);
        if let TypeExpr::Named { name, .. } = &cur {
            return self.niches.get(name).copied();
        }
        None
    }

    /// Returns `Some(NicheSpec)` iff `ty` is `Option[T]` (directly or through a transparent alias)
    /// where `T` itself directly carries `@layout.niche(...)` (never matching nested `Option[Option[T]]`).
    pub fn niche_option_spec(&self, ty: &TypeExpr) -> Option<NicheSpec> {
        let cur = self.resolve_transparent_alias(ty);
        if let TypeExpr::Named { name, args, .. } = &cur
            && name == "Option"
            && args.len() == 1
        {
            return self.niche_spec_for_type(&args[0]);
        }
        None
    }

    /// Rewrites every direct `Option[NicheT]` in `ty` to `NicheT`'s scalar machine type while
    /// recursively preserving nested wrappers (`Option[Option[ValidFd]] -> Option[Int32]`,
    /// `List[Option[ValidFd]] -> List[Int32]`).
    pub fn erase_niche_option_ty(&self, ty: &TypeExpr) -> TypeExpr {
        if self.niches.is_empty() {
            return ty.clone();
        }
        self.erase_niche_option_ty_depth(ty, 0)
    }

    fn erase_niche_option_ty_depth(&self, ty: &TypeExpr, depth: usize) -> TypeExpr {
        if depth > 12 {
            return ty.clone();
        }
        if let Some(spec) = self.niche_option_spec(ty) {
            return TypeExpr::Named {
                name: spec.scalar.canonical_name().to_string(),
                version: None,
                args: Vec::new(),
                span: ty.span(),
            };
        }
        match ty {
            TypeExpr::Named {
                name,
                version,
                args,
                span,
            } => {
                if args.is_empty()
                    && !self.distinct_aliases.contains(name)
                    && !self.niches.contains_key(name)
                    && let Some(base) = self.aliases.get(name)
                {
                    let erased_base = self.erase_niche_option_ty_depth(base, depth + 1);
                    if erased_base.display_name() != base.display_name() {
                        return erased_base;
                    }
                }
                TypeExpr::Named {
                    name: name.clone(),
                    version: version.clone(),
                    args: args
                        .iter()
                        .map(|a| self.erase_niche_option_ty_depth(a, depth + 1))
                        .collect(),
                    span: *span,
                }
            }
            TypeExpr::Tuple(elems, span) => TypeExpr::Tuple(
                elems
                    .iter()
                    .map(|e| self.erase_niche_option_ty_depth(e, depth + 1))
                    .collect(),
                *span,
            ),
            TypeExpr::Array { elem, len, span } => TypeExpr::Array {
                elem: Box::new(self.erase_niche_option_ty_depth(elem, depth + 1)),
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
                    .map(|p| self.erase_niche_option_ty_depth(p, depth + 1))
                    .collect(),
                ret: ret
                    .as_ref()
                    .map(|r| Box::new(self.erase_niche_option_ty_depth(r, depth + 1))),
                effects: effects.clone(),
                contract: contract.clone(),
                span: *span,
            },
            TypeExpr::Dyn { .. } => ty.clone(),
        }
    }
}
