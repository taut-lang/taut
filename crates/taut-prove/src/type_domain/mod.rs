//! Single canonical type-domain & compile-time layout resolver shared across
//! `taut-prove` (Lean 4 export, loop VCs, bit-width synthesis, MIR model checker)
//! and `taut-verify` (L0 abstract interpretation & L1 Z3 SMT premise seeding).
//!
//! Eliminates semantic brain-splits where fixed-width integer bounds, target-width
//! `USize`/`ISize` bounds, nominal `type` / transparent `alias` chains, `@ffi.repr`
//! unit enums, container element refinements, or `T.type.{size, align, offset_of}`
//! properties were resolved inconsistently across independent sites.

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast::*;
use taut_syntax::comptime::expr_as_type_expr;
use taut_syntax::layout::{
    LayoutEngine, ScalarKind, enum_variant_discriminants, explicit_int_repr_attr,
};
use taut_syntax::{
    AstVisitor, ComptimeTypePropVal, NodeId, Span, subst_type_expr, type_expr_contains_any_name,
    walk_expr, walk_fn_decl, walk_item,
};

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

    /// Resolves `(bits, signed)` for standard 8/16/32/64-bit machine integers into `IntRangeDomain`.
    pub fn from_bits_signed(bits: u8, signed: bool) -> Option<Self> {
        let sk = match (bits, signed) {
            (8, true) => ScalarKind::I8,
            (16, true) => ScalarKind::I16,
            (32, true) => ScalarKind::I32,
            (64, true) => ScalarKind::I64,
            (8, false) => ScalarKind::U8,
            (16, false) => ScalarKind::U16,
            (32, false) => ScalarKind::U32,
            (64, false) => ScalarKind::U64,
            _ => return None,
        };
        Self::from_scalar_kind(sk)
    }

    /// Canonical SMT-LIB2 `(min_literal, max_literal)` bounds for this machine integer domain.
    pub fn smt_bounds(self) -> (&'static str, &'static str) {
        match (self.bits, self.signed) {
            (8, true) => ("(- 128)", "127"),
            (16, true) => ("(- 32768)", "32767"),
            (32, true) => ("(- 2147483648)", "2147483647"),
            (_, true) => ("(- 9223372036854775808)", "9223372036854775807"),
            (8, false) => ("0", "255"),
            (16, false) => ("0", "65535"),
            (32, false) => ("0", "4294967295"),
            (_, false) => ("0", "18446744073709551615"),
        }
    }

    /// Convenience helper returning SMT-LIB2 `(min, max)` literals for a `(bits, signed)` machine integer.
    pub fn smt_bounds_for(bits: u8, signed: bool) -> Option<(&'static str, &'static str)> {
        Self::from_bits_signed(bits, signed).map(Self::smt_bounds)
    }

    /// Returns `true` iff `v` falls within `[self.min, self.max]`.
    pub fn contains(self, v: i128) -> bool {
        v >= self.min && v <= self.max
    }

    /// Wraps `v` to this exact two's-complement bit-width and signedness.
    pub fn truncate(self, v: i128) -> i128 {
        match (self.bits, self.signed) {
            (8, true) => (v as i8) as i128,
            (16, true) => (v as i16) as i128,
            (32, true) => (v as i32) as i128,
            (_, true) => (v as i64) as i128,
            (8, false) => (v as u8) as i128,
            (16, false) => (v as u16) as i128,
            (32, false) => (v as u32) as i128,
            (_, false) => (v as u64) as i128,
        }
    }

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
    alias_shorts: BTreeMap<String, String>,
    ambiguous_alias_shorts: BTreeSet<String>,
    repr_unit_enums: BTreeMap<String, (TypeExpr, Option<(i128, i128)>)>,
    enum_shorts: BTreeMap<String, String>,
    ambiguous_enum_shorts: BTreeSet<String>,
    non_alias_types: BTreeSet<String>,
    non_alias_shorts: BTreeSet<String>,
    ptr_width_bits: u8,
}

fn normalize_ptr_width(ptr_width_bits: u8) -> u8 {
    if ptr_width_bits == 32 { 32 } else { 64 }
}

impl TypeDomainResolver {
    fn empty(ptr_width_bits: u8) -> Self {
        Self {
            aliases: BTreeMap::new(),
            alias_shorts: BTreeMap::new(),
            ambiguous_alias_shorts: BTreeSet::new(),
            repr_unit_enums: BTreeMap::new(),
            enum_shorts: BTreeMap::new(),
            ambiguous_enum_shorts: BTreeSet::new(),
            non_alias_types: BTreeSet::new(),
            non_alias_shorts: BTreeSet::new(),
            ptr_width_bits: normalize_ptr_width(ptr_width_bits),
        }
    }

    fn register_alias(&mut self, name: String, entry: (Vec<String>, TypeExpr, Option<Expr>)) {
        let short = name.rsplit('.').next().unwrap_or(name.as_str()).to_string();
        self.aliases.entry(name.clone()).or_insert(entry);
        if short != name {
            if let Some(existing) = self.alias_shorts.get(&short) {
                if existing != &name {
                    self.alias_shorts.remove(&short);
                    self.ambiguous_alias_shorts.insert(short);
                }
            } else if !self.ambiguous_alias_shorts.contains(&short) {
                self.alias_shorts.insert(short, name);
            }
        }
    }

    fn register_repr_enum(&mut self, name: String, entry: (TypeExpr, Option<(i128, i128)>)) {
        let short = name.rsplit('.').next().unwrap_or(name.as_str()).to_string();
        self.repr_unit_enums.entry(name.clone()).or_insert(entry);
        if short != name {
            if let Some(existing) = self.enum_shorts.get(&short) {
                if existing != &name {
                    self.enum_shorts.remove(&short);
                    self.ambiguous_enum_shorts.insert(short);
                }
            } else if !self.ambiguous_enum_shorts.contains(&short) {
                self.enum_shorts.insert(short, name);
            }
        }
    }

    fn register_non_alias(&mut self, name: &str) {
        self.non_alias_types.insert(name.to_string());
        let short = name.rsplit('.').next().unwrap_or(name);
        self.non_alias_shorts.insert(short.to_string());
    }

    fn has_non_alias_suffix(&self, suffix: &str) -> bool {
        self.non_alias_types.iter().any(|k| k.ends_with(suffix))
    }

    fn lookup_alias_key<'a>(&'a self, name: &'a str) -> Option<&'a str> {
        if self.non_alias_types.contains(name) {
            return None;
        }
        if self.aliases.contains_key(name) {
            return Some(name);
        }
        if name.contains('.') {
            // Qualified name: allow only a unique `.{name}` suffix match; NEVER fall back
            // to bare `short` across modules.
            let suffix = format!(".{}", name);
            if self.has_non_alias_suffix(&suffix) {
                return None;
            }
            let mut found: Option<&str> = None;
            for k in self.aliases.keys() {
                if k.ends_with(&suffix) {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(k.as_str());
                }
            }
            return found;
        }
        if self.ambiguous_alias_shorts.contains(name) || self.non_alias_shorts.contains(name) {
            return None;
        }
        self.alias_shorts.get(name).map(|s| s.as_str())
    }

    fn lookup_repr_enum(&self, name: &str) -> Option<&(TypeExpr, Option<(i128, i128)>)> {
        if self.non_alias_types.contains(name) {
            return None;
        }
        if let Some(v) = self.repr_unit_enums.get(name) {
            return Some(v);
        }
        if name.contains('.') {
            let suffix = format!(".{}", name);
            if self.has_non_alias_suffix(&suffix) {
                return None;
            }
            let mut found: Option<&(TypeExpr, Option<(i128, i128)>)> = None;
            for (k, v) in &self.repr_unit_enums {
                if k.ends_with(&suffix) {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(v);
                }
            }
            return found;
        }
        if self.ambiguous_enum_shorts.contains(name) || self.non_alias_shorts.contains(name) {
            return None;
        }
        let canon = self.enum_shorts.get(name)?;
        self.repr_unit_enums.get(canon)
    }

    /// Builds a resolver from `program` honoring `program.target_cfg.pointer_width` (`32` or `64`)
    /// so L0, L1 Z3/BV, Lean 4 export, and MIR/LLVM/Kova agree 100% on `ISize`/`USize` domains.
    pub fn from_program(program: &Program) -> Self {
        let pw = if program.target_cfg.pointer_width == 32 {
            32
        } else {
            IntRangeDomain::VALUE_PTR_WIDTH_BITS
        };
        Self::from_program_with_ptr_width(program, pw)
    }

    /// Builds a resolver from `program` with an explicit target pointer width (`32` or `64`).
    pub fn from_program_with_ptr_width(program: &Program, ptr_width_bits: u8) -> Self {
        let mut this = Self::empty(ptr_width_bits);
        if !taut_syntax::prelude::program_has_no_prelude(program) {
            for item in taut_syntax::prelude::prelude_items() {
                if let Item::TypeAlias(ta) = item {
                    this.register_alias(
                        ta.name.clone(),
                        (ta.type_params.clone(), ta.base.clone(), ta.predicate.clone()),
                    );
                }
            }
        }

        for item in &program.items {
            match item {
                Item::TypeAlias(ta) => {
                    this.register_alias(
                        ta.name.clone(),
                        (ta.type_params.clone(), ta.base.clone(), ta.predicate.clone()),
                    );
                }
                Item::Record(r) => this.register_non_alias(&r.name),
                Item::Union(u) => this.register_non_alias(&u.name),
                Item::Bitfield(bf) => this.register_non_alias(&bf.name),
                Item::Interface(iface) => this.register_non_alias(&iface.name),
                Item::Enum(ed) => {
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
                        this.register_repr_enum(ed.name.clone(), (repr_ty, disc_bounds));
                    } else {
                        this.register_non_alias(&ed.name);
                    }
                }
                _ => {}
            }
        }

        this
    }

    /// Builds a resolver directly from `taut-verify` definition tables and pointer width.
    pub fn from_defs(
        type_aliases: &BTreeMap<String, TypeAliasDecl>,
        enums: &BTreeMap<String, EnumDecl>,
        ptr_width_bits: u8,
    ) -> Self {
        let mut this = Self::empty(ptr_width_bits);
        for (k, ta) in type_aliases {
            let entry = (
                ta.type_params.clone(),
                ta.base.clone(),
                ta.predicate.clone(),
            );
            this.register_alias(k.clone(), entry.clone());
            if ta.name != *k {
                this.register_alias(ta.name.clone(), entry);
            }
        }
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
                this.register_repr_enum(k.clone(), entry.clone());
                if ed.name != *k {
                    this.register_repr_enum(ed.name.clone(), entry);
                }
            } else {
                this.register_non_alias(k);
                if ed.name != *k {
                    this.register_non_alias(&ed.name);
                }
            }
        }
        this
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
                let Some(key) = self.lookup_alias_key(name) else {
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
                    if !self.non_alias_types.contains(name)
                        && (!name.contains('.') || name.starts_with("std."))
                        && let Some(ir) = IntRangeDomain::from_scalar_name(short, self.ptr_width_bits)
                    {
                        underlying_int = Some(ir);
                    } else if let Some((repr_ty, disc_bounds)) = self.lookup_repr_enum(name) {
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
        let ty = TypeExpr::Named {
            name: name.to_string(),
            version: None,
            args: Vec::new(),
            span: Span::default(),
        };
        self.resolve(&ty).underlying_int
    }
}

/// Lightweight `AstVisitor`-based evaluator for concrete `Type.type.{size, align, name, offset_of}`
/// used ONLY as a standalone fallback when `taut-prove` runs without `taut-verify`'s
/// `VerifiedHir.comptime_type_props` (value-operand `x.type.*` properties are owned exclusively
/// by `taut-verify`).
pub fn collect_comptime_type_props(program: &Program) -> BTreeMap<NodeId, ComptimeTypePropVal> {
    let layout = LayoutEngine::from_program(program);
    collect_comptime_type_props_with_layout(program, &layout)
}

/// Same as [`collect_comptime_type_props`] with an explicit [`LayoutEngine`].
pub fn collect_comptime_type_props_with_layout(
    program: &Program,
    layout: &LayoutEngine,
) -> BTreeMap<NodeId, ComptimeTypePropVal> {
    struct ConcreteTypePropVisitor<'a> {
        layout: &'a LayoutEngine,
        type_params: BTreeSet<String>,
        out: BTreeMap<NodeId, ComptimeTypePropVal>,
    }

    impl ConcreteTypePropVisitor<'_> {
        fn concrete_dot_type(&self, target: &Expr) -> Option<TypeExpr> {
            let ExprKind::Field { target: op, field } = &target.kind else {
                return None;
            };
            if field != "type" {
                return None;
            }
            let ty = expr_as_type_expr(op)?;
            if !self.type_params.is_empty()
                && (type_expr_contains_any_name(&ty, &self.type_params)
                    || type_expr_contains_any_name(&self.layout.resolve_alias(&ty), &self.type_params))
            {
                return None;
            }
            Some(ty)
        }
    }

    impl<'ast> AstVisitor<'ast> for ConcreteTypePropVisitor<'_> {
        fn visit_item(&mut self, item: &'ast Item) {
            let added: &[String] = match item {
                Item::Record(r) => &r.type_params,
                Item::Enum(e) => &e.type_params,
                Item::Impl(imp) => &imp.type_params,
                Item::Interface(iface) => &iface.type_params,
                Item::TypeAlias(ta) => &ta.type_params,
                Item::Fn(f) => &f.type_params,
                _ => &[],
            };
            if added.is_empty() {
                walk_item(self, item);
            } else {
                let prev = self.type_params.clone();
                self.type_params.extend(added.iter().cloned());
                walk_item(self, item);
                self.type_params = prev;
            }
        }

        fn visit_fn_decl(&mut self, f: &'ast FnDecl) {
            if f.type_params.is_empty() {
                walk_fn_decl(self, f);
            } else {
                let prev = self.type_params.clone();
                self.type_params.extend(f.type_params.iter().cloned());
                walk_fn_decl(self, f);
                self.type_params = prev;
            }
        }

        fn visit_expr(&mut self, expr: &'ast Expr) {
            if expr.id.is_valid() {
                match &expr.kind {
                    ExprKind::Field { target, field } => {
                        if let Some(ty) = self.concrete_dot_type(target) {
                            let val = match field.as_str() {
                                "size" | "size_bytes" => {
                                    Some(ComptimeTypePropVal::Int(self.layout.size_and_align(&ty).0 as i64))
                                }
                                "align" | "align_bytes" => {
                                    Some(ComptimeTypePropVal::Int(self.layout.size_and_align(&ty).1 as i64))
                                }
                                "name" => Some(ComptimeTypePropVal::Text(ty.display_name())),
                                _ => None,
                            };
                            if let Some(v) = val {
                                self.out.insert(expr.id, v);
                                return;
                            }
                        }
                    }
                    ExprKind::Call { callee, args } if args.len() == 1 => {
                        if let ExprKind::Field { target, field } = &callee.kind
                            && field == "offset_of"
                            && let Some(ty) = self.concrete_dot_type(target)
                            && let ExprKind::Ident(fname) | ExprKind::Str(fname) = &args[0].value.kind
                            && let TypeExpr::Named { name, .. } = self.layout.resolve_alias(&ty)
                        {
                            let short = name.rsplit('.').next().unwrap_or(name.as_str());
                            if let Some(off) = self
                                .layout
                                .offset_of(&name, fname)
                                .or_else(|| self.layout.offset_of(short, fname))
                            {
                                self.out.insert(expr.id, ComptimeTypePropVal::Int(off as i64));
                                return;
                            }
                        }
                    }
                    _ => {}
                }
            }
            walk_expr(self, expr);
        }
    }

    let mut v = ConcreteTypePropVisitor {
        layout,
        type_params: BTreeSet::new(),
        out: BTreeMap::new(),
    };
    for item in &program.items {
        v.visit_item(item);
    }
    v.out
}
