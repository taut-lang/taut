//! Single canonical type-domain & compile-time layout resolver shared across
//! `taut-prove` (Lean 4 export, loop VCs, bit-width synthesis, MIR model checker)
//! and `taut-verify` (L0 abstract interpretation & L1 Z3 SMT premise seeding).
//!
//! Eliminates semantic brain-splits where fixed-width integer bounds, target-width
//! `USize`/`ISize` bounds, nominal `type` / transparent `alias` chains, `@ffi.repr`
//! unit enums, container element refinements, or `T.type.{size, align, offset_of}`
//! properties were resolved inconsistently across independent sites.

mod comptime_props;
#[cfg(test)]
mod tests;

pub use comptime_props::{collect_comptime_type_props, collect_comptime_type_props_with_layout};

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast::*;
use taut_syntax::layout::{
    ScalarKind, enum_variant_discriminants, explicit_int_repr_attr,
};
use taut_syntax::{NodeId, Span};

/// Exact mathematical inclusive integer range `[min, max]` for a machine scalar integer type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct IntRangeDomain {
    pub min: i128,
    pub max: i128,
    pub bits: u8,
    pub signed: bool,
}

impl IntRangeDomain {
    /// Canonical Taut IR / SMT / MIR / Lean value width for `USize`/`ISize` per `D-08`
    /// (`Int64`/`Int`/`ISize` and `UInt64`/`USize` share 64-bit value arithmetic across
    /// `taut-verify`, `taut-prove::smt::bv`, `taut-mir`, and `taut-llvm`, while C-ABI and
    /// `LayoutEngine` honor `program.target_cfg.pointer_width` for storage size / `USize.type.size`).
    /// Callers querying explicit target-width C-ABI domains pass `32` or `64` directly to
    /// [`IntRangeDomain::from_scalar_name`] or [`TypeDomainResolver::from_program_with_ptr_width`].
    pub const VALUE_PTR_WIDTH_BITS: u8 = 64;

    /// Resolves a Taut scalar integer type name into its exact machine range, honoring
    /// `ptr_width_bits` (`32` or `64`) for pointer-width types (`USize`, `ISize`, `CSize`).
    pub fn from_scalar_name(name: &str, ptr_width_bits: u8) -> Option<Self> {
        let short = name.rsplit('.').next().unwrap_or(name);
        let ptr_is_32 = ptr_width_bits == 32;
        match short {
            "Int8" | "CChar" => Some(Self {
                min: i8::MIN as i128,
                max: i8::MAX as i128,
                bits: 8,
                signed: true,
            }),
            "Int16" => Some(Self {
                min: i16::MIN as i128,
                max: i16::MAX as i128,
                bits: 16,
                signed: true,
            }),
            "Int32" | "CInt" => Some(Self {
                min: i32::MIN as i128,
                max: i32::MAX as i128,
                bits: 32,
                signed: true,
            }),
            "Int" | "Int64" => Some(Self {
                min: i64::MIN as i128,
                max: i64::MAX as i128,
                bits: 64,
                signed: true,
            }),
            "UInt8" | "Byte" => Some(Self {
                min: 0,
                max: u8::MAX as i128,
                bits: 8,
                signed: false,
            }),
            "UInt16" => Some(Self {
                min: 0,
                max: u16::MAX as i128,
                bits: 16,
                signed: false,
            }),
            "UInt32" | "CUInt" => Some(Self {
                min: 0,
                max: u32::MAX as i128,
                bits: 32,
                signed: false,
            }),
            "UInt64" => Some(Self {
                min: 0,
                max: u64::MAX as i128,
                bits: 64,
                signed: false,
            }),
            "USize" | "CSize" => {
                if ptr_is_32 {
                    Some(Self {
                        min: 0,
                        max: u32::MAX as i128,
                        bits: 32,
                        signed: false,
                    })
                } else {
                    Some(Self {
                        min: 0,
                        max: u64::MAX as i128,
                        bits: 64,
                        signed: false,
                    })
                }
            }
            "ISize" => {
                if ptr_is_32 {
                    Some(Self {
                        min: i32::MIN as i128,
                        max: i32::MAX as i128,
                        bits: 32,
                        signed: true,
                    })
                } else {
                    Some(Self {
                        min: i64::MIN as i128,
                        max: i64::MAX as i128,
                        bits: 64,
                        signed: true,
                    })
                }
            }
            _ => None,
        }
    }

    /// Resolves a `ScalarKind` into its exact integer range (`None` for floating-point scalars).
    pub fn from_scalar_kind(sk: ScalarKind) -> Option<Self> {
        match sk {
            ScalarKind::I8 => Some(Self {
                min: i8::MIN as i128,
                max: i8::MAX as i128,
                bits: 8,
                signed: true,
            }),
            ScalarKind::I16 => Some(Self {
                min: i16::MIN as i128,
                max: i16::MAX as i128,
                bits: 16,
                signed: true,
            }),
            ScalarKind::I32 => Some(Self {
                min: i32::MIN as i128,
                max: i32::MAX as i128,
                bits: 32,
                signed: true,
            }),
            ScalarKind::I64 => Some(Self {
                min: i64::MIN as i128,
                max: i64::MAX as i128,
                bits: 64,
                signed: true,
            }),
            ScalarKind::U8 => Some(Self {
                min: 0,
                max: u8::MAX as i128,
                bits: 8,
                signed: false,
            }),
            ScalarKind::U16 => Some(Self {
                min: 0,
                max: u16::MAX as i128,
                bits: 16,
                signed: false,
            }),
            ScalarKind::U32 => Some(Self {
                min: 0,
                max: u32::MAX as i128,
                bits: 32,
                signed: false,
            }),
            ScalarKind::U64 => Some(Self {
                min: 0,
                max: u64::MAX as i128,
                bits: 64,
                signed: false,
            }),
            ScalarKind::F16 | ScalarKind::BF16 | ScalarKind::F32 | ScalarKind::F64 => None,
        }
    }

    /// Canonical 64-bit signed fallback domain (`Int` / `Int64`).
    pub const I64: Self = Self {
        min: i64::MIN as i128,
        max: i64::MAX as i128,
        bits: 64,
        signed: true,
    };

    /// Returns the matching `ScalarKind` for this integer range domain.
    pub fn to_scalar_kind(self) -> ScalarKind {
        match (self.bits, self.signed) {
            (8, true) => ScalarKind::I8,
            (16, true) => ScalarKind::I16,
            (32, true) => ScalarKind::I32,
            (_, true) => ScalarKind::I64,
            (8, false) => ScalarKind::U8,
            (16, false) => ScalarKind::U16,
            (32, false) => ScalarKind::U32,
            (_, false) => ScalarKind::U64,
        }
    }

    /// True iff this machine domain is unsigned or narrower than 64-bit signed `Int`.
    pub fn is_narrow_or_unsigned(self) -> bool {
        !self.signed || self.bits < 64
    }

    /// Formats `min <= var && var <= max` as a canonical Lean 4 `Prop` over `Int`.
    pub fn render_lean_bounds(self, var_lean: &str) -> String {
        let min_s = if self.min < 0 {
            format!("({})", self.min)
        } else {
            self.min.to_string()
        };
        format!("(({} ≤ {}) ∧ ({} ≤ {}))", min_s, var_lean, var_lean, self.max)
    }

    /// Builds exact AST expressions `var >= min` and `var <= max` suitable for L0/SMT premises
    /// (representing `u64::MAX` cleanly as `i64::MAX + (i64::MAX + 1)` without overflow).
    pub fn to_bounds_exprs(self, var_name: &str, span: Span) -> (Expr, Expr) {
        let mk_int = |v: i128| -> Expr {
            if let Ok(v64) = i64::try_from(v) {
                Expr {
                    kind: ExprKind::Int(v64),
                    span,
                    id: NodeId::DUMMY,
                }
            } else {
                // Exact representation of `u64::MAX = 2 * i64::MAX + 1 = 18446744073709551615`.
                Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Add,
                        left: Box::new(Expr {
                            kind: ExprKind::Int(i64::MAX),
                            span,
                            id: NodeId::DUMMY,
                        }),
                        right: Box::new(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Add,
                                left: Box::new(Expr {
                                    kind: ExprKind::Int(i64::MAX),
                                    span,
                                    id: NodeId::DUMMY,
                                }),
                                right: Box::new(Expr {
                                    kind: ExprKind::Int(1),
                                    span,
                                    id: NodeId::DUMMY,
                                }),
                            },
                            span,
                            id: NodeId::DUMMY,
                        }),
                    },
                    span,
                    id: NodeId::DUMMY,
                }
            }
        };
        let lhs = || {
            Box::new(Expr {
                kind: ExprKind::Ident(var_name.to_string()),
                span,
                id: NodeId::DUMMY,
            })
        };
        let ge = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Ge,
                left: lhs(),
                right: Box::new(mk_int(self.min)),
            },
            span,
            id: NodeId::DUMMY,
        };
        let le = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Le,
                left: lhs(),
                right: Box::new(mk_int(self.max)),
            },
            span,
            id: NodeId::DUMMY,
        };
        (ge, le)
    }
}

/// Complete, recursively unwrapped domain semantics of a `TypeExpr`.
#[derive(Debug, Clone)]
pub struct ResolvedTypeDomain {
    /// Final unwrapped base type after following all nominal `type` / `alias` chains.
    pub base_ty: TypeExpr,
    /// Underlying machine-integer range domain if `base_ty` is a machine integer or `@ffi.repr(IntTy)` unit enum.
    pub underlying_int: Option<IntRangeDomain>,
    /// All transitive `where` predicates along the nominal/alias chain, ordered **outer-to-inner**.
    pub refinements: Vec<Expr>,
    /// For container types (`List[T]`, `[T; N]`, `Span[T]`, `MutSpan[T]`), resolved element domain.
    pub elem_domain: Option<Box<ResolvedTypeDomain>>,
    /// True iff the resolved type carries an unsigned/narrow machine integer bound or `where` refinements.
    pub is_unsigned_or_bounded: bool,
    /// True iff resolution traversed at least one nominal `type` or transparent `alias` declaration.
    pub unwrapped_alias: bool,
    /// True iff `base_ty` is a `@ffi.repr(IntTy)` unit enum (inductive in Lean 4, integer repr at ABI/L0).
    pub is_repr_unit_enum: bool,
    /// Exact `[min_disc, max_disc]` discriminant span for `@ffi.repr(IntTy)` unit enums when available.
    pub enum_discriminant_bounds: Option<(i128, i128)>,
}

impl ResolvedTypeDomain {
    /// Returns Lean 4 underlying machine-integer bounds `((min ≤ v) ∧ (v ≤ max))` when the type
    /// lowers to `Int` in Lean 4 and has unsigned or sub-64-bit bounds.
    pub fn lean_machine_bounds(&self, var_lean: &str) -> Option<String> {
        if self.is_repr_unit_enum {
            return None;
        }
        let ir = self.underlying_int?;
        if ir.is_narrow_or_unsigned() {
            Some(ir.render_lean_bounds(var_lean))
        } else {
            None
        }
    }

    /// True iff this parameter type carries a `where` refinement along its alias/nominal chain.
    pub fn has_alias_refinements(&self) -> bool {
        !self.refinements.is_empty()
    }

    /// True iff this container's element domain should emit a universal element hypothesis in Lean 4.
    pub fn has_lean_elem_constraints(&self) -> bool {
        self.elem_domain.as_deref().is_some_and(|ed| {
            !ed.is_repr_unit_enum
                && (!ed.refinements.is_empty()
                    || ed
                        .underlying_int
                        .is_some_and(IntRangeDomain::is_narrow_or_unsigned))
        })
    }
}

/// Shared resolver for nominal `type`s, transparent `alias` chains, `@ffi.repr` unit enums,
/// target-width `USize`/`ISize`, and container element domains.
#[derive(Debug, Clone)]
pub struct TypeDomainResolver {
    aliases: BTreeMap<String, (Vec<String>, TypeExpr, Option<Expr>)>,
    repr_unit_enums: BTreeMap<String, (TypeExpr, Option<(i128, i128)>)>,
    ptr_width_bits: u8,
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
        TypeExpr::Tuple(elems, span) => TypeExpr::Tuple(
            elems.iter().map(|e| subst_type_expr(e, subst)).collect(),
            *span,
        ),
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(subst_type_expr(elem, subst)),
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

fn normalize_ptr_width(ptr_width_bits: u8) -> u8 {
    if ptr_width_bits == 32 { 32 } else { 64 }
}

impl TypeDomainResolver {
    /// Builds a resolver from `program` using Taut's canonical `D-08` value-domain width
    /// ([`IntRangeDomain::VALUE_PTR_WIDTH_BITS`]) so L0, L1 Z3/BV, Lean 4 export, and MIR/LLVM
    /// agree 100% on integer value ranges. Use [`Self::from_program_with_ptr_width`] when
    /// explicitly resolving target-width (`32` vs `64`) C-ABI pointer domains.
    pub fn from_program(program: &Program) -> Self {
        Self::from_program_with_ptr_width(program, IntRangeDomain::VALUE_PTR_WIDTH_BITS)
    }

    /// Builds a resolver from `program` with an explicit target pointer width (`32` or `64`).
    pub fn from_program_with_ptr_width(program: &Program, ptr_width_bits: u8) -> Self {
        let mut aliases: BTreeMap<String, (Vec<String>, TypeExpr, Option<Expr>)> = BTreeMap::new();
        let mut repr_unit_enums: BTreeMap<String, (TypeExpr, Option<(i128, i128)>)> =
            BTreeMap::new();

        for item in &program.items {
            match item {
                Item::TypeAlias(ta) => {
                    let entry = (
                        ta.type_params.clone(),
                        ta.base.clone(),
                        ta.predicate.clone(),
                    );
                    aliases.entry(ta.name.clone()).or_insert_with(|| entry.clone());
                    let short = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
                    if short != ta.name {
                        aliases.entry(short.to_string()).or_insert(entry);
                    }
                }
                Item::Enum(ed) if ed.type_params.is_empty() && !ed.variants.is_empty() => {
                    if ed.variants.iter().all(|v| v.fields.is_empty())
                        && let Some(repr_ty) = explicit_int_repr_attr(&ed.attrs)
                    {
                        let disc_bounds = enum_variant_discriminants(ed).ok().and_then(|ds| {
                            if ds.is_empty() {
                                None
                            } else {
                                let lo = ds.iter().map(|(_, d)| *d as i128).min()?;
                                let hi = ds.iter().map(|(_, d)| *d as i128).max()?;
                                Some((lo, hi))
                            }
                        });
                        let entry = (repr_ty, disc_bounds);
                        repr_unit_enums
                            .entry(ed.name.clone())
                            .or_insert_with(|| entry.clone());
                        let short = ed.name.rsplit('.').next().unwrap_or(ed.name.as_str());
                        if short != ed.name {
                            repr_unit_enums.entry(short.to_string()).or_insert(entry);
                        }
                    }
                }
                _ => {}
            }
        }

        Self {
            aliases,
            repr_unit_enums,
            ptr_width_bits: normalize_ptr_width(ptr_width_bits),
        }
    }

    /// Builds a resolver directly from `taut-verify` definition tables and pointer width.
    pub fn from_defs(
        type_aliases: &BTreeMap<String, TypeAliasDecl>,
        enums: &BTreeMap<String, EnumDecl>,
        ptr_width_bits: u8,
    ) -> Self {
        let mut aliases: BTreeMap<String, (Vec<String>, TypeExpr, Option<Expr>)> = BTreeMap::new();
        for (k, ta) in type_aliases {
            let entry = (
                ta.type_params.clone(),
                ta.base.clone(),
                ta.predicate.clone(),
            );
            aliases.entry(k.clone()).or_insert_with(|| entry.clone());
            aliases.entry(ta.name.clone()).or_insert_with(|| entry.clone());
            let short = ta.name.rsplit('.').next().unwrap_or(ta.name.as_str());
            if short != ta.name {
                aliases.entry(short.to_string()).or_insert(entry);
            }
        }
        let mut repr_unit_enums: BTreeMap<String, (TypeExpr, Option<(i128, i128)>)> =
            BTreeMap::new();
        for (k, ed) in enums {
            if ed.type_params.is_empty()
                && !ed.variants.is_empty()
                && ed.variants.iter().all(|v| v.fields.is_empty())
                && let Some(repr_ty) = explicit_int_repr_attr(&ed.attrs)
            {
                let disc_bounds = enum_variant_discriminants(ed).ok().and_then(|ds| {
                    if ds.is_empty() {
                        None
                    } else {
                        let lo = ds.iter().map(|(_, d)| *d as i128).min()?;
                        let hi = ds.iter().map(|(_, d)| *d as i128).max()?;
                        Some((lo, hi))
                    }
                });
                let entry = (repr_ty, disc_bounds);
                repr_unit_enums
                    .entry(k.clone())
                    .or_insert_with(|| entry.clone());
                let short = ed.name.rsplit('.').next().unwrap_or(ed.name.as_str());
                if short != ed.name {
                    repr_unit_enums.entry(short.to_string()).or_insert(entry);
                }
            }
        }
        Self {
            aliases,
            repr_unit_enums,
            ptr_width_bits: normalize_ptr_width(ptr_width_bits),
        }
    }

    pub fn ptr_width_bits(&self) -> u8 {
        self.ptr_width_bits
    }

    /// Resolves any `TypeExpr` (recursively unwrapping nominal `type` & `alias` chains,
    /// target-width `USize`/`ISize`, `@ffi.repr(IntTy)` unit enums, and container elements).
    pub fn resolve(&self, ty: &TypeExpr) -> ResolvedTypeDomain {
        self.resolve_inner(ty, 0)
    }

    fn resolve_inner(&self, ty: &TypeExpr, depth: usize) -> ResolvedTypeDomain {
        let mut cur = ty.clone();
        let mut refinements: Vec<Expr> = Vec::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let mut unwrapped_alias = false;

        if depth < 16 {
            for _ in 0..16 {
                let TypeExpr::Named { name, args, .. } = &cur else {
                    break;
                };
                let short = name.rsplit('.').next().unwrap_or(name.as_str());
                let lookup_key = if self.aliases.contains_key(name) {
                    Some(name.as_str())
                } else if self.aliases.contains_key(short) {
                    Some(short)
                } else {
                    None
                };
                let Some(key) = lookup_key else {
                    break;
                };
                if !visited.insert(key.to_string()) {
                    break;
                }
                let (tparams, base, pred) = &self.aliases[key];
                // Only unwrap when arity matches or for phantom-generic nominal types (`Id[T] = Int32`).
                let can_unwrap = args.is_empty()
                    || tparams.len() == args.len()
                    || matches!(
                        base,
                        TypeExpr::Named { name: bn, args: bargs, .. }
                            if bargs.is_empty() && IntRangeDomain::from_scalar_name(bn, self.ptr_width_bits).is_some()
                    );
                if !can_unwrap {
                    break;
                }
                unwrapped_alias = true;
                if let Some(p) = pred {
                    // Outer-to-inner ordering: push outer alias predicate before unwrapping base.
                    refinements.push(p.clone());
                }
                let mut subst = BTreeMap::new();
                if tparams.len() == args.len() {
                    for (tp, arg) in tparams.iter().zip(args.iter()) {
                        subst.insert(tp.clone(), arg.clone());
                    }
                }
                cur = subst_type_expr(base, &subst);
            }
        }

        let mut underlying_int: Option<IntRangeDomain> = None;
        let mut is_repr_unit_enum = false;
        let mut enum_discriminant_bounds: Option<(i128, i128)> = None;
        let mut elem_domain: Option<Box<ResolvedTypeDomain>> = None;

        match &cur {
            TypeExpr::Named { name, args, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name.as_str());
                if args.is_empty() {
                    if let Some(ir) = IntRangeDomain::from_scalar_name(short, self.ptr_width_bits) {
                        underlying_int = Some(ir);
                    } else if let Some((repr_ty, disc_bounds)) = self
                        .repr_unit_enums
                        .get(name)
                        .or_else(|| self.repr_unit_enums.get(short))
                    {
                        is_repr_unit_enum = true;
                        enum_discriminant_bounds = *disc_bounds;
                        if let TypeExpr::Named { name: rn, .. } = repr_ty {
                            underlying_int =
                                IntRangeDomain::from_scalar_name(rn, self.ptr_width_bits);
                        }
                    }
                } else if matches!(short, "List" | "Span" | "MutSpan") && args.len() == 1 && depth < 8
                {
                    elem_domain = Some(Box::new(self.resolve_inner(&args[0], depth + 1)));
                }
            }
            TypeExpr::Array { elem, .. } if depth < 8 => {
                elem_domain = Some(Box::new(self.resolve_inner(elem, depth + 1)));
            }
            _ => {}
        }

        let is_unsigned_or_bounded = !refinements.is_empty()
            || underlying_int.is_some_and(IntRangeDomain::is_narrow_or_unsigned);

        ResolvedTypeDomain {
            base_ty: cur,
            underlying_int,
            refinements,
            elem_domain,
            is_unsigned_or_bounded,
            unwrapped_alias,
            is_repr_unit_enum,
            enum_discriminant_bounds,
        }
    }

    /// Convenience helper returning the underlying `IntRangeDomain` for any `TypeExpr`.
    pub fn resolve_int_range(&self, ty: &TypeExpr) -> Option<IntRangeDomain> {
        self.resolve(ty).underlying_int
    }

    /// Convenience helper returning the underlying `IntRangeDomain` for a type name.
    pub fn resolve_name_int_range(&self, name: &str) -> Option<IntRangeDomain> {
        if let Some(ir) = IntRangeDomain::from_scalar_name(name, self.ptr_width_bits) {
            return Some(ir);
        }
        let ty = TypeExpr::Named {
            name: name.to_string(),
            version: None,
            args: Vec::new(),
            span: Span::default(),
        };
        self.resolve(&ty).underlying_int
    }
}
