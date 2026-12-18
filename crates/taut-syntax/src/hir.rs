//! Typed HIR semantic resolution tables shared downward across `taut-prove`, `taut-verify`,
//! `taut-lower`, `taut-mir`, `taut-llvm`, `taut-codegen` (Cranelift JIT), and LSP.
//!
//! Architecture boundary:
//!   - `taut-verify` owns type/name/impl resolution and populates `VerifiedHir` keyed by `NodeId`.
//!   - Downstream backends (`taut-lower`, `taut-mir`, `taut-llvm`, Cranelift JIT) consume
//!     `VerifiedHir` ONLY from verified (`ok == true`) programs without re-inferring resolved impls.
//!   - LSP may inspect partial-program semantic tables (`SemanticIndex`) even when `ok == false`.

use crate::ast::{AssignOp, Expr, ExprKind, ParamDecl, TypeAliasDecl, TypeExpr};
use crate::ast_visit::{AstVisitor, strip_type_expr_spans, walk_expr};
use crate::node_id::NodeId;
use crate::span::Span;
use crate::{mangled_overload_name, overload_sig_key};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Authoritative resolution of an indexing / slicing expression `target[index]`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum IndexTargetKind {
    /// Fixed-size array `[T; N]` element read.
    Array { elem_ty: TypeExpr, len: usize },
    /// Built-in `List[T]` element read.
    List { elem_ty: TypeExpr },
    /// Built-in `Bytes` element read (`bytes_get`).
    Bytes,
    /// Built-in `BytesSlice` element read (`slice_get`).
    BytesSlice,
    /// Borrowed `Span[T]` / `MutSpan[T]` element read (`ptr_read(ptr_add(target.ptr, index))`, D-55).
    Span {
        elem_ty: TypeExpr,
        #[serde(default)]
        proved_safe: bool,
    },
    /// Range slice on `Text` (`str_slice`).
    TextSlice,
    /// Range slice on `Bytes` (`__bytes_slice_copy`).
    BytesRangeSlice,
    /// Range slice on `List[T]` (`list_slice`).
    ListRangeSlice { elem_ty: TypeExpr },
    /// User-defined `Index` trait or inherent `index` method dispatch.
    UserImpl {
        /// Receiver type as seen by the typechecker (may contain type parameters inside generic fns).
        receiver_ty: TypeExpr,
        /// Canonical owner type name where `index` is defined (e.g. `"Grid"`, `"Box"`),
        /// or `None` when dispatching through a generic type parameter (`T: Index`).
        impl_owner: Option<String>,
        /// Resolved method name (`"index"`).
        method_name: String,
        /// Resolved receiver type arguments (e.g. `[Int]` for `Box[Int]`).
        type_args: Vec<TypeExpr>,
        /// Resolved key type (`Self.Key`).
        key_ty: TypeExpr,
        /// Resolved output element type (`Self.Output`).
        output_ty: TypeExpr,
        /// Definition span of the resolved `fn index(...)` for LSP go-to-definition.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        method_def_span: Option<Span>,
    },
}

/// Authoritative HIR record for an `ExprKind::Index` read expression.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResolvedIndexOp {
    pub node_id: NodeId,
    pub span: Span,
    pub receiver_ty: TypeExpr,
    pub key_ty: TypeExpr,
    pub output_ty: TypeExpr,
    pub kind: IndexTargetKind,
}

/// Authoritative resolution of an indexed assignment `target[index] = v` or `target[index] op= v`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum IndexAssignKind {
    /// Fixed-size array element write.
    Array { elem_ty: TypeExpr, len: usize },
    /// Built-in `List[T]` element write.
    List { elem_ty: TypeExpr },
    /// Built-in `Bytes` element write (`bytes_set`).
    Bytes,
    /// User-defined `IndexMut` (`index_set`) dispatch (plus `Index::index` for compound `op=`).
    UserImpl {
        receiver_ty: TypeExpr,
        impl_owner: Option<String>,
        set_method_name: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        get_method_name: Option<String>,
        type_args: Vec<TypeExpr>,
        key_ty: TypeExpr,
        value_ty: TypeExpr,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        set_method_def_span: Option<Span>,
    },
}

/// Evaluation order and writeback strategy for indexed place mutations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum IndexWritebackStrategy {
    /// Direct local/field place: evaluate index strictly once, mutate receiver in place.
    DirectPlace,
    /// Nested or boxed-cell place (`a[i][j] += v`, `grid[k].x = v`):
    /// evaluate each index strictly once left-to-right, read inner value, apply mutation,
    /// and write back outwards.
    ReadModifyWriteBack,
}

/// Authoritative HIR record for `Stmt::Assign` targeting an `ExprKind::Index`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResolvedIndexAssignOp {
    /// `NodeId` of the enclosing `Stmt::Assign`.
    pub stmt_id: NodeId,
    /// `NodeId` of the LHS `ExprKind::Index` target expression.
    pub target_node_id: NodeId,
    pub span: Span,
    pub op: AssignOp,
    pub receiver_ty: TypeExpr,
    pub key_ty: TypeExpr,
    pub value_ty: TypeExpr,
    pub kind: IndexAssignKind,
    pub writeback: IndexWritebackStrategy,
}

/// Authoritative HIR record for a resolved method, associated method, constructor (`T(...)`),
/// or callable-object (`f(...)` via `call`) call expression.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResolvedMethodCall {
    pub node_id: NodeId,
    pub span: Span,
    /// Receiver or owner type (e.g. `Box[Int]`, `Grid`, `T`).
    pub receiver_ty: TypeExpr,
    /// Resolved method name (e.g. `"push"`, `"new"`, `"call"`).
    pub method_name: String,
    /// True for instance method calls (`x.foo(...)`), false for associated calls (`T.new(...)`).
    pub has_self: bool,
    /// Resolved return type (after substituting call-site type arguments; may still contain
    /// enclosing generic function type parameters until monomorphized).
    pub ret_ty: TypeExpr,
    /// Explicit or inferred type arguments at this call site.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_args: Vec<TypeExpr>,
    /// Definition span of the resolved method declaration (for LSP go-to-definition).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub method_def_span: Option<Span>,
    /// Canonical lowered target symbol (e.g. `__m__Type__method`, `__m__Type__method__ov__...`,
    /// or `__i__Type__Trait__method`) when resolved to a concrete non-generic-param receiver.
    /// File-ID independent and cache-safe across `.tautmeta` / disk cache hits.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resolved_sym: Option<String>,
}

/// Authoritative HIR record for a single-hop `From[S]` / `TryFrom[S]` / nominal `type` conversion
/// resolved on `ExprKind::Try`, `ExprKind::Cast`, or `ExprKind::TryCast`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResolvedConversion {
    pub node_id: NodeId,
    pub span: Span,
    pub src_ty: TypeExpr,
    pub dst_ty: TypeExpr,
    /// `"From"`, `"TryFrom"`, or `"Distinct"` (nominal `type` `try_from` / zero-cost cast).
    pub trait_name: String,
    /// `"from"`, `"try_from"`, or `""` (zero-cost nominal wrap/unwrap).
    pub method_name: String,
    /// Canonical lowered target symbol (`__i__Dst__From__Src__from`, `__i__Dst__TryFrom__Src__try_from`,
    /// `__m__Port__try_from`), or empty string for zero-cost nominal wrap/unwrap erasure.
    pub resolved_sym: String,
    /// Definition span of the resolved method declaration (for LSP go-to-definition).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub method_def_span: Option<Span>,
}

/// Authoritative HIR record for a resolved direct or generic function call (`foo(...)`, `id[Int](x)`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResolvedGenericCall {
    pub node_id: NodeId,
    pub span: Span,
    /// Canonical resolved function name (including overloaded / package-mangled name).
    pub callee_name: String,
    /// Explicit or inferred type arguments at this call site.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_args: Vec<TypeExpr>,
    /// Resolved return type at this call site.
    pub ret_ty: TypeExpr,
    /// Definition span of the resolved function declaration (for LSP go-to-definition).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub callee_def_span: Option<Span>,
    /// Canonical lowered function symbol (including `__ov__...` overload mangling when overloaded).
    /// File-ID independent and cache-safe across `.tautmeta` / disk cache hits.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resolved_sym: Option<String>,
}

/// Single-source canonical symbol mangler for `impl Iface[Args...] for Target { fn method }`
/// shared by `taut-verify` (`VerifiedHir.resolved_sym`) and `taut-lower`.
pub fn mangle_interface_method_sym(
    target_head: &str,
    iface_ty: &TypeExpr,
    method_name: &str,
) -> String {
    let iname = match iface_ty {
        TypeExpr::Named { name, .. } => name.as_str(),
        TypeExpr::Dyn { interface, .. } => interface.as_str(),
        TypeExpr::Tuple(_, _) => "Tuple",
        TypeExpr::Fn { .. } => "Fn",
        TypeExpr::Array { .. } => "Array",
    };
    let iface_suffix = match iface_ty {
        TypeExpr::Named { args, .. } if !args.is_empty() => {
            let parts: Vec<String> = args.iter().map(mangle_type_for_mono).collect();
            format!("__{}", parts.join("__"))
        }
        _ => String::new(),
    };
    format!("__i__{target_head}__{iname}{iface_suffix}__{method_name}")
}

/// Single-source canonical symbol mangler for inherent `impl Target { fn method }`
/// shared by `taut-verify` (`VerifiedHir.resolved_sym`) and `taut-lower`.
pub fn mangle_inherent_method_sym(
    target_head: &str,
    method_name: &str,
    is_overloaded: bool,
    params: &[ParamDecl],
    combined_type_params: &[String],
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> String {
    let base = format!("__m__{target_head}__{method_name}");
    if is_overloaded {
        let sig_key = overload_sig_key(params, combined_type_params, type_aliases);
        mangled_overload_name(&base, &sig_key)
    } else {
        base
    }
}

/// Single-source canonical symbol mangler for top-level `fn name`
/// shared by `taut-verify` (`VerifiedHir.resolved_sym`) and `taut-lower`.
pub fn mangle_top_fn_sym(
    fn_name: &str,
    is_overloaded: bool,
    params: &[ParamDecl],
    type_params: &[String],
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> String {
    if is_overloaded {
        let sig_key = overload_sig_key(params, type_params, type_aliases);
        mangled_overload_name(fn_name, &sig_key)
    } else {
        fn_name.to_string()
    }
}

mod serde_trait_impl_targets {
    use super::ResolvedTraitImplMethod;
    use serde::{Deserialize, Deserializer, Serializer};
    use std::collections::BTreeMap;

    pub fn serialize<S: Serializer>(
        map: &BTreeMap<(String, String, String), ResolvedTraitImplMethod>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(map.iter())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<BTreeMap<(String, String, String), ResolvedTraitImplMethod>, D::Error> {
        let entries: Vec<((String, String, String), ResolvedTraitImplMethod)> =
            Vec::deserialize(deserializer)?;
        Ok(entries.into_iter().collect())
    }
}

/// Authoritative HIR record mapping a trait method in `impl Trait for Type` to its resolved
/// inherent `Type.m` symbol and definition span (`D-76` cross-file inherent aggregation).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedTraitImplMethod {
    /// Canonical lowered symbol of the resolved inherent method (e.g. `__m__Type__m`).
    pub lowered_sym: String,
    /// Definition span of the resolved inherent method (for LSP & `file_id` remapping).
    pub def_span: Span,
    /// True when fulfilled by an inherent `impl Type` method in the same package.
    pub is_inherent: bool,
}

/// Authoritative `impl ops.Drop` resolution published once by `taut-verify` in `VerifiedHir`,
/// instantiated for monomorphized concrete types in `taut-lower`, propagated into `MirProgram`,
/// and consumed identically by LLVM AOT, Cranelift JIT, and Kova KIR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedDropImpl {
    /// Canonical target type head (e.g. `"File"`, `"Handle"`, `"Guard"` before mono,
    /// or `"Guard__mono__Int"` after monomorphization).
    pub target_type: String,
    /// Generic type parameters for `impl[T, ...] Drop for Target[T, ...]` (empty when concrete).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_params: Vec<String>,
    /// Canonical lowered drop function symbol (`__i__Target__Drop__drop`, or `__m__Target__drop`
    /// when fulfilled via `D-76` cross-file inherent aggregation).
    pub fn_name: String,
    /// True if `drop` takes `inout self` (passed by slot pointer), false if by-value `self`.
    pub is_inout_self: bool,
    /// True if the target type is an `enum`, false if a `record`/other type.
    #[serde(default)]
    pub is_enum: bool,
    /// Definition span of the resolved `drop` method (remapped on cache re-anchoring).
    #[serde(default)]
    pub def_span: Span,
}

/// Canonical predicate matching `Drop` / `ops.Drop` / `std.core.Drop` trait names.
#[inline]
pub fn is_drop_trait_name(name: &str) -> bool {
    let base = name.split('[').next().unwrap_or(name).trim();
    base == "Drop" || base.ends_with(".Drop")
}

/// Canonical helper checking whether `type_name` (exact, generic-stripped, short, or `__mono__`
/// base) matches any entry in a custom-`Drop` type set.
pub fn type_name_matches_drop_set(type_name: &str, drop_types: &BTreeSet<String>) -> bool {
    if drop_types.is_empty() {
        return false;
    }
    let trimmed = type_name.trim();
    if drop_types.contains(trimmed) {
        return true;
    }
    let no_gen = trimmed.split('[').next().unwrap_or(trimmed).trim();
    if drop_types.contains(no_gen) {
        return true;
    }
    let short = no_gen.rsplit('.').next().unwrap_or(no_gen);
    if drop_types.contains(short) {
        return true;
    }
    let mono_base = short.split("__mono__").next().unwrap_or(short);
    drop_types.contains(mono_base)
}

/// Compile-time constant value resolved from `T.type.{size, align, name, offset_of(field)}` or
/// `x.type.{size, align, name, offset_of(field)}` (`D-76`, 0 runtime bytes, 0 RTTI).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ComptimeTypePropVal {
    Int(i64),
    Text(String),
}

/// Verified runtime erasure plan for `ghost` record fields and specification-only functions.
/// Populated by `taut-verify` (via `taut-prove::ghost`) and consumed by `taut-lower` without
/// coupling lowering to verification.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct GhostErasurePlan {
    /// Record name -> set of `ghost` field names to erase from runtime layout and writes.
    #[serde(default)]
    pub ghost_fields: BTreeMap<String, BTreeSet<String>>,
    /// Whole `ghost record` / `ghost linear record` type names erased completely from runtime layout & codegen.
    #[serde(default)]
    pub ghost_records: BTreeSet<String>,
    /// Top-level `ghost fn`s and specification-only `pure fn`s that observe ghost fields
    /// (erased completely from runtime codegen).
    #[serde(default)]
    pub erased_spec_fns: BTreeSet<String>,
}

impl GhostErasurePlan {
    pub fn is_empty(&self) -> bool {
        self.ghost_fields.is_empty()
            && self.ghost_records.is_empty()
            && self.erased_spec_fns.is_empty()
    }

    pub fn is_ghost_field(&self, record_name: &str, field_name: &str) -> bool {
        self.ghost_fields
            .get(record_name)
            .is_some_and(|fs| fs.contains(field_name))
    }
}

/// Checks whether an expression references any ghost field (used to strip ghost-only `where` clauses
/// from runtime record checks in lowering/codegen).
pub fn expr_references_ghost_field(
    expr: &Expr,
    ghost_fields: &BTreeMap<String, BTreeSet<String>>,
    self_record: Option<&str>,
) -> bool {
    struct GhostFieldFinder<'a> {
        ghost_fields: &'a BTreeMap<String, BTreeSet<String>>,
        self_record: Option<&'a str>,
        found: bool,
    }
    impl<'ast> AstVisitor<'ast> for GhostFieldFinder<'_> {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            if let ExprKind::Field { target, field } = &expr.kind {
                let rec_hint = match &target.kind {
                    ExprKind::Ident(s) if s == "self" => self.self_record,
                    _ => None,
                };
                let is_ghost = rec_hint
                    .and_then(|rn| self.ghost_fields.get(rn))
                    .map(|fs| fs.contains(field))
                    .unwrap_or_else(|| self.ghost_fields.values().any(|fs| fs.contains(field)));
                if is_ghost {
                    self.found = true;
                    return;
                }
            }
            walk_expr(self, expr);
        }
    }
    let mut finder = GhostFieldFinder {
        ghost_fields,
        self_record,
        found: false,
    };
    finder.visit_expr(expr);
    finder.found
}

/// Authoritative HIR record for a target-typed enum variant shorthand (`.Variant`,
/// `.Variant(args)`, or `.Variant { ... }`) resolved by `taut-verify` from expected type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedDotVariant {
    pub node_id: NodeId,
    pub span: Span,
    pub enum_name: String,
    pub variant_name: String,
}

/// Lazy `canonical_key -> type_pool index` deduplication map; excluded from serialization
/// and structural equality so deserialized and freshly built `VerifiedHir` values compare equal.
#[derive(Debug, Clone, Default)]
struct TypePoolIndex(BTreeMap<String, u32>);

impl PartialEq for TypePoolIndex {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

fn push_canonical_type_key(ty: &TypeExpr, out: &mut String) {
    match ty {
        TypeExpr::Named { name, version, args, .. } => {
            out.push_str("N:");
            out.push_str(name);
            if let Some(v) = version {
                out.push('@');
                out.push_str(v);
            }
            if !args.is_empty() {
                out.push('[');
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    push_canonical_type_key(a, out);
                }
                out.push(']');
            }
        }
        TypeExpr::Dyn { interface, args, .. } => {
            out.push_str("D:");
            out.push_str(interface);
            if !args.is_empty() {
                out.push('[');
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    push_canonical_type_key(a, out);
                }
                out.push(']');
            }
        }
        TypeExpr::Tuple(elems, _) => {
            out.push_str("T(");
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_canonical_type_key(e, out);
            }
            out.push(')');
        }
        TypeExpr::Fn { params, ret, effects, contract, .. } => {
            out.push_str("F(");
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_canonical_type_key(p, out);
            }
            out.push_str(")->");
            if let Some(r) = ret {
                push_canonical_type_key(r, out);
            }
            if !effects.is_empty() {
                out.push('/');
                out.push_str(&effects.join(","));
            }
            if let Some(c) = contract {
                out.push('#');
                out.push_str(&format!("{:?}", c));
            }
        }
        TypeExpr::Array { elem, len, .. } => {
            out.push_str("A[");
            push_canonical_type_key(elem, out);
            out.push(';');
            out.push_str(&len.to_string());
            out.push(']');
        }
    }
}

fn canonical_type_pool_key(ty: &TypeExpr) -> String {
    let mut s = String::with_capacity(24);
    push_canonical_type_key(ty, &mut s);
    s
}

fn is_unresolved_hir_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if name == "Any" && args.is_empty() {
                return true;
            }
            if name == "Option" && args.len() == 1 && is_unresolved_hir_type(&args[0]) {
                return true;
            }
            if name == "Result"
                && args.len() == 2
                && is_unresolved_hir_type(&args[0])
                && is_unresolved_hir_type(&args[1])
            {
                return true;
            }
            if name == "List" && args.len() == 1 && is_unresolved_hir_type(&args[0]) {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn type_contains_any(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            (name == "Any" && args.is_empty()) || args.iter().any(type_contains_any)
        }
        TypeExpr::Dyn { args, .. } => args.iter().any(type_contains_any),
        TypeExpr::Tuple(es, _) => es.iter().any(type_contains_any),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(type_contains_any)
                || ret.as_deref().is_some_and(type_contains_any)
        }
        TypeExpr::Array { elem, .. } => type_contains_any(elem),
    }
}

/// Typed HIR resolution side-table populated by `taut-verify` and consumed identically by
/// `taut-lower`, `taut-mir`, `taut-llvm`, Cranelift JIT, and LSP.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct VerifiedHir {
    /// `ExprKind::Index` `NodeId` -> resolved read/slice operation.
    #[serde(default)]
    pub index_ops: BTreeMap<NodeId, ResolvedIndexOp>,
    /// `Stmt::Assign` `NodeId` -> resolved indexed assignment / writeback operation.
    #[serde(default)]
    pub index_assigns: BTreeMap<NodeId, ResolvedIndexAssignOp>,
    /// `ExprKind::Call` `NodeId` -> resolved method / associated / callable-object call.
    #[serde(default)]
    pub method_calls: BTreeMap<NodeId, ResolvedMethodCall>,
    /// `ExprKind::Call` `NodeId` -> resolved direct / generic function call.
    #[serde(default)]
    pub generic_calls: BTreeMap<NodeId, ResolvedGenericCall>,
    /// `ExprKind::Binary` / `ExprKind::Unary` `NodeId` -> resolved user-defined operator method
    /// (`add`/`sub`/`mul`/`div`/`rem`/`matmul`/`neg`/`eq`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub op_calls: BTreeMap<NodeId, ResolvedMethodCall>,
    /// `ExprKind::Binary` (`<`, `<=`, `>`, `>=`) `NodeId`s statically resolved by `taut-verify`
    /// as lexicographical UTF-8 `Text` comparisons (`DEF-03` single-source operator contract).
    #[serde(default)]
    pub text_cmp_nodes: BTreeSet<NodeId>,
    /// Integer arithmetic / cast `Expr` / `Stmt::Assign` `NodeId`s inside block-scoped
    /// `wrapping { ... }` blocks, lowered as two's-complement wrapping without checked-overflow traps.
    #[serde(default)]
    pub wrapping_arith_nodes: BTreeSet<NodeId>,
    /// `ExprKind::If` `NodeId`s whose pure branch condition was statically proved always-true or
    /// always-false from `@distinct` / `type ... where` type invariants (`W0451`), allowing
    /// backends to fold the dead branch with zero runtime cost.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub const_if_conds: BTreeMap<NodeId, bool>,
    /// `ExprKind::Call` `NodeId`s statically resolved by `taut-verify` as zero-cost `.raw()`
    /// extractions on `@distinct` nominal type aliases (`DEF-58` single-source erasure contract).
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub distinct_raw_nodes: BTreeSet<NodeId>,
    /// `ExprKind::Try` (`expr?`) `NodeId` -> resolved single-hop `impl From[E1] for E2` error conversion.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub try_error_conversions: BTreeMap<NodeId, ResolvedConversion>,
    /// `ExprKind::Cast` / `ExprKind::TryCast` `NodeId` -> resolved single-hop `From[S]` / `TryFrom[S]`
    /// or nominal `type` conversion.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub cast_conversions: BTreeMap<NodeId, ResolvedConversion>,
    /// Target-typed enum variant shorthands (`.Variant`, `.Variant(args)`, `.Variant { ... }`)
    /// resolved from expected type to `(enum_name, variant_name)`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub dot_variants: BTreeMap<NodeId, ResolvedDotVariant>,
    /// Optional-chaining `__opt_chain_wrap(inner)` `Call` `NodeId` -> `true` if `inner` must be
    /// wrapped in `Some(inner)`, `false` if `inner` is already `Option[U]` (auto-flattened).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub opt_chain_wraps: BTreeMap<NodeId, bool>,
    /// Resolved trait-impl method targets `(target_head, iface_display, method_name) -> target`
    /// for cross-file `impl XTrait for Type {}` inherent method aggregation (`D-76`).
    #[serde(
        default,
        skip_serializing_if = "BTreeMap::is_empty",
        with = "serde_trait_impl_targets"
    )]
    pub trait_impl_method_targets: BTreeMap<(String, String, String), ResolvedTraitImplMethod>,
    /// Authoritative `impl ops.Drop` resolutions (`target_type_head -> ResolvedDropImpl`)
    /// populated once by `taut-verify` and consumed identically by `taut-lower`, `taut-mir`,
    /// LLVM AOT, Cranelift JIT, and Kova KIR.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub drop_impls: BTreeMap<String, ResolvedDropImpl>,
    /// `NodeId` -> compile-time evaluated `T.type.{size, align, name, offset_of(field)}` or
    /// `x.type.{...}` constant value (`D-76`, 0 runtime bytes, 0 RTTI).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub comptime_type_props: BTreeMap<NodeId, ComptimeTypePropVal>,
    /// Verified `@layout.niche(val)` sentinel specs (`type_or_enum_name -> NicheSpec`) for
    /// 0-tag-byte `Option[T]` representation optimization.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub niche_types: BTreeMap<String, crate::layout::NicheSpec>,
    /// Compact interned pool of span-stripped `TypeExpr`s referenced by `expr_type_ids`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_pool: Vec<TypeExpr>,
    /// Authoritative checker-resolved expression type (`Expr.id -> index into type_pool`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub expr_type_ids: BTreeMap<NodeId, u32>,
    #[serde(skip)]
    type_pool_index: TypePoolIndex,
    /// Verified ghost field & spec-fn erasure plan (`Some` iff ghost non-interference passed).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ghost_plan: Option<GhostErasurePlan>,
}

impl VerifiedHir {
    fn ensure_type_pool_index(&mut self) {
        if self.type_pool_index.0.len() < self.type_pool.len() {
            for (i, ty) in self.type_pool.iter().enumerate() {
                self.type_pool_index
                    .0
                    .entry(canonical_type_pool_key(ty))
                    .or_insert(i as u32);
            }
        }
    }

    fn intern_type_stripped(&mut self, ty: &TypeExpr) -> u32 {
        self.ensure_type_pool_index();
        let key = canonical_type_pool_key(ty);
        if let Some(&idx) = self.type_pool_index.0.get(&key) {
            return idx;
        }
        let stripped = strip_type_expr_spans(ty);
        let idx = self.type_pool.len() as u32;
        self.type_pool.push(stripped);
        self.type_pool_index.0.insert(key, idx);
        idx
    }

    /// Records the authoritative resolved `TypeExpr` for `id` in compact interned storage.
    /// Skips `NodeId::DUMMY` and unresolved `"Any"`/`"Option[Any]"`/`"Result[Any, Any]"`/`"List[Any]"`.
    /// Never overwrites an already-concrete type with a less-specific type containing `"Any"`.
    pub fn record_expr_type(&mut self, id: NodeId, ty: &TypeExpr) {
        if !id.is_valid() || is_unresolved_hir_type(ty) {
            return;
        }
        if let Some(existing) = self.expr_type(id)
            && !type_contains_any(existing)
            && type_contains_any(ty)
        {
            return;
        }
        let idx = self.intern_type_stripped(ty);
        self.expr_type_ids.insert(id, idx);
    }

    /// Looks up the authoritative resolved `TypeExpr` recorded for `id` (`None` on `NodeId::DUMMY`).
    #[inline]
    pub fn expr_type(&self, id: NodeId) -> Option<&TypeExpr> {
        if !id.is_valid() {
            return None;
        }
        let idx = *self.expr_type_ids.get(&id)? as usize;
        self.type_pool.get(idx)
    }

    pub fn is_empty(&self) -> bool {
        self.index_ops.is_empty()
            && self.index_assigns.is_empty()
            && self.method_calls.is_empty()
            && self.generic_calls.is_empty()
            && self.op_calls.is_empty()
            && self.text_cmp_nodes.is_empty()
            && self.wrapping_arith_nodes.is_empty()
            && self.const_if_conds.is_empty()
            && self.distinct_raw_nodes.is_empty()
            && self.try_error_conversions.is_empty()
            && self.cast_conversions.is_empty()
            && self.dot_variants.is_empty()
            && self.opt_chain_wraps.is_empty()
            && self.trait_impl_method_targets.is_empty()
            && self.drop_impls.is_empty()
            && self.comptime_type_props.is_empty()
            && self.niche_types.is_empty()
            && self.expr_type_ids.is_empty()
            && self.ghost_plan.as_ref().is_none_or(GhostErasurePlan::is_empty)
    }

    pub fn extend_from(&mut self, other: VerifiedHir) {
        self.index_ops.extend(other.index_ops);
        self.index_assigns.extend(other.index_assigns);
        self.method_calls.extend(other.method_calls);
        self.generic_calls.extend(other.generic_calls);
        self.op_calls.extend(other.op_calls);
        self.text_cmp_nodes.extend(other.text_cmp_nodes);
        self.wrapping_arith_nodes.extend(other.wrapping_arith_nodes);
        self.const_if_conds.extend(other.const_if_conds);
        self.distinct_raw_nodes.extend(other.distinct_raw_nodes);
        self.try_error_conversions.extend(other.try_error_conversions);
        self.cast_conversions.extend(other.cast_conversions);
        self.dot_variants.extend(other.dot_variants);
        self.opt_chain_wraps.extend(other.opt_chain_wraps);
        self.trait_impl_method_targets.extend(other.trait_impl_method_targets);
        self.drop_impls.extend(other.drop_impls);
        self.comptime_type_props.extend(other.comptime_type_props);
        self.niche_types.extend(other.niche_types);
        if !other.expr_type_ids.is_empty() {
            let mut remap: Vec<Option<u32>> = vec![None; other.type_pool.len()];
            for (nid, old_idx) in other.expr_type_ids {
                if !nid.is_valid() {
                    continue;
                }
                let Some(other_ty) = other.type_pool.get(old_idx as usize) else {
                    continue;
                };
                if let Some(existing) = self.expr_type(nid)
                    && !type_contains_any(existing)
                    && type_contains_any(other_ty)
                {
                    continue;
                }
                let new_idx = match remap[old_idx as usize] {
                    Some(idx) => idx,
                    None => {
                        let idx = self.intern_type_stripped(other_ty);
                        remap[old_idx as usize] = Some(idx);
                        idx
                    }
                };
                self.expr_type_ids.insert(nid, new_idx);
            }
        }
        if other.ghost_plan.is_some() {
            self.ghost_plan = other.ghost_plan;
        }
    }

    /// Compacts `type_pool` to only types referenced by `expr_type_ids`, sorts it deterministically
    /// by canonical type key, and remaps `expr_type_ids` + `type_pool_index` so serial and parallel
    /// verification runs always produce bit-for-bit identical `VerifiedHir` tables.
    pub fn canonicalize_type_pool(&mut self) {
        if self.expr_type_ids.is_empty() {
            self.type_pool.clear();
            self.type_pool_index.0.clear();
            return;
        }
        let mut used_keys: BTreeMap<String, TypeExpr> = BTreeMap::new();
        for &idx in self.expr_type_ids.values() {
            if let Some(ty) = self.type_pool.get(idx as usize) {
                let key = canonical_type_pool_key(ty);
                used_keys.entry(key).or_insert_with(|| strip_type_expr_spans(ty));
            }
        }
        let mut new_pool = Vec::with_capacity(used_keys.len());
        let mut new_index = BTreeMap::new();
        for (i, (key, ty)) in used_keys.into_iter().enumerate() {
            new_pool.push(ty);
            new_index.insert(key, i as u32);
        }
        let old_to_new: Vec<Option<u32>> = self
            .type_pool
            .iter()
            .map(|ty| new_index.get(&canonical_type_pool_key(ty)).copied())
            .collect();
        self.expr_type_ids.retain(|nid, idx| {
            if !nid.is_valid() {
                return false;
            }
            if let Some(Some(new_idx)) = old_to_new.get(*idx as usize) {
                *idx = *new_idx;
                true
            } else {
                false
            }
        });
        self.type_pool = new_pool;
        self.type_pool_index.0 = new_index;
    }

    pub fn remap_ids(&self, map: &BTreeMap<NodeId, NodeId>) -> VerifiedHir {
        let mut out = VerifiedHir {
            trait_impl_method_targets: self.trait_impl_method_targets.clone(),
            drop_impls: self.drop_impls.clone(),
            niche_types: self.niche_types.clone(),
            ghost_plan: self.ghost_plan.clone(),
            ..VerifiedHir::default()
        };
        for (k, v) in &self.index_ops {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    let mut nv = v.clone();
                    nv.node_id = nk;
                    out.index_ops.insert(nk, nv);
                }
            }
        }
        for (k, v) in &self.index_assigns {
            if let (Some(&nk), Some(&nt)) = (map.get(k), map.get(&v.target_node_id)) {
                if nk.is_valid() && nt.is_valid() {
                    let mut nv = v.clone();
                    nv.stmt_id = nk;
                    nv.target_node_id = nt;
                    out.index_assigns.insert(nk, nv);
                }
            }
        }
        for (k, v) in &self.method_calls {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    let mut nv = v.clone();
                    nv.node_id = nk;
                    out.method_calls.insert(nk, nv);
                }
            }
        }
        for (k, v) in &self.generic_calls {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    let mut nv = v.clone();
                    nv.node_id = nk;
                    out.generic_calls.insert(nk, nv);
                }
            }
        }
        for (k, v) in &self.op_calls {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    let mut nv = v.clone();
                    nv.node_id = nk;
                    out.op_calls.insert(nk, nv);
                }
            }
        }
        for k in &self.text_cmp_nodes {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    out.text_cmp_nodes.insert(nk);
                }
            }
        }
        for k in &self.wrapping_arith_nodes {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    out.wrapping_arith_nodes.insert(nk);
                }
            }
        }
        for (k, &v) in &self.const_if_conds {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    out.const_if_conds.insert(nk, v);
                }
            }
        }
        for k in &self.distinct_raw_nodes {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    out.distinct_raw_nodes.insert(nk);
                }
            }
        }
        for (k, v) in &self.try_error_conversions {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    let mut nv = v.clone();
                    nv.node_id = nk;
                    out.try_error_conversions.insert(nk, nv);
                }
            }
        }
        for (k, v) in &self.cast_conversions {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    let mut nv = v.clone();
                    nv.node_id = nk;
                    out.cast_conversions.insert(nk, nv);
                }
            }
        }
        for (k, v) in &self.dot_variants {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    let mut nv = v.clone();
                    nv.node_id = nk;
                    out.dot_variants.insert(nk, nv);
                }
            }
        }
        for (k, &v) in &self.opt_chain_wraps {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    out.opt_chain_wraps.insert(nk, v);
                }
            }
        }
        for (k, v) in &self.comptime_type_props {
            if let Some(&nk) = map.get(k) {
                if nk.is_valid() {
                    out.comptime_type_props.insert(nk, v.clone());
                }
            }
        }
        for (k, &ty_idx) in &self.expr_type_ids {
            if let Some(&nk) = map.get(k)
                && nk.is_valid()
                && let Some(ty) = self.type_pool.get(ty_idx as usize)
            {
                let new_idx = out.intern_type_stripped(ty);
                out.expr_type_ids.insert(nk, new_idx);
            }
        }
        out
    }

    /// Collects every `file_id` referenced by any span or cross-file definition span in this HIR.
    pub fn collect_referenced_file_ids(&self, out: &mut std::collections::BTreeSet<u32>) {
        for tm in self.trait_impl_method_targets.values() {
            out.insert(tm.def_span.file_id);
        }
        for di in self.drop_impls.values() {
            out.insert(di.def_span.file_id);
        }
        for op in self.index_ops.values() {
            out.insert(op.span.file_id);
            if let IndexTargetKind::UserImpl { method_def_span: Some(ds), .. } = &op.kind {
                out.insert(ds.file_id);
            }
        }
        for op in self.index_assigns.values() {
            out.insert(op.span.file_id);
            if let IndexAssignKind::UserImpl { set_method_def_span: Some(ds), .. } = &op.kind {
                out.insert(ds.file_id);
            }
        }
        for mc in self.method_calls.values() {
            out.insert(mc.span.file_id);
            if let Some(ds) = mc.method_def_span {
                out.insert(ds.file_id);
            }
        }
        for gc in self.generic_calls.values() {
            out.insert(gc.span.file_id);
            if let Some(ds) = gc.callee_def_span {
                out.insert(ds.file_id);
            }
        }
        for oc in self.op_calls.values() {
            out.insert(oc.span.file_id);
            if let Some(ds) = oc.method_def_span {
                out.insert(ds.file_id);
            }
        }
        for tc in self.try_error_conversions.values() {
            out.insert(tc.span.file_id);
            if let Some(ds) = tc.method_def_span {
                out.insert(ds.file_id);
            }
        }
        for cc in self.cast_conversions.values() {
            out.insert(cc.span.file_id);
            if let Some(ds) = cc.method_def_span {
                out.insert(ds.file_id);
            }
        }
        for dv in self.dot_variants.values() {
            out.insert(dv.span.file_id);
        }
    }

    /// Remaps every span and cross-file definition span's `file_id` through `map`, failing closed
    /// (`None`) if any referenced `file_id` cannot be mapped to the live `Program`.
    pub fn remap_file_ids(&mut self, mut map: impl FnMut(u32) -> Option<u32>) -> Option<()> {
        for op in self.index_ops.values_mut() {
            op.span.file_id = map(op.span.file_id)?;
            if let IndexTargetKind::UserImpl { method_def_span: Some(ref mut ds), .. } = op.kind {
                ds.file_id = map(ds.file_id)?;
            }
        }
        for op in self.index_assigns.values_mut() {
            op.span.file_id = map(op.span.file_id)?;
            if let IndexAssignKind::UserImpl { set_method_def_span: Some(ref mut ds), .. } = op.kind {
                ds.file_id = map(ds.file_id)?;
            }
        }
        for mc in self.method_calls.values_mut() {
            mc.span.file_id = map(mc.span.file_id)?;
            if let Some(ref mut ds) = mc.method_def_span {
                ds.file_id = map(ds.file_id)?;
            }
        }
        for gc in self.generic_calls.values_mut() {
            gc.span.file_id = map(gc.span.file_id)?;
            if let Some(ref mut ds) = gc.callee_def_span {
                ds.file_id = map(ds.file_id)?;
            }
        }
        for oc in self.op_calls.values_mut() {
            oc.span.file_id = map(oc.span.file_id)?;
            if let Some(ref mut ds) = oc.method_def_span {
                ds.file_id = map(ds.file_id)?;
            }
        }
        for tc in self.try_error_conversions.values_mut() {
            tc.span.file_id = map(tc.span.file_id)?;
            if let Some(ref mut ds) = tc.method_def_span {
                ds.file_id = map(ds.file_id)?;
            }
        }
        for cc in self.cast_conversions.values_mut() {
            cc.span.file_id = map(cc.span.file_id)?;
            if let Some(ref mut ds) = cc.method_def_span {
                ds.file_id = map(ds.file_id)?;
            }
        }
        for dv in self.dot_variants.values_mut() {
            dv.span.file_id = map(dv.span.file_id)?;
        }
        for tm in self.trait_impl_method_targets.values_mut() {
            tm.def_span.file_id = map(tm.def_span.file_id)?;
        }
        for di in self.drop_impls.values_mut() {
            di.def_span.file_id = map(di.def_span.file_id)?;
        }
        Some(())
    }

    /// Remaps `old_fid -> new_fid` on all spans inside this item-local HIR delta so cached `std/`
    /// items can be safely re-anchored into programs with different `file_id` assignments.
    pub fn remap_file_id(&mut self, old_fid: u32, new_fid: u32) {
        if old_fid == new_fid {
            return;
        }
        let _ = self.remap_file_ids(|fid| Some(if fid == old_fid { new_fid } else { fid }));
    }

    /// Shifts all item-local spans belonging to `file_id` within `[old_start, old_end]` by
    /// `(byte_delta, line_delta)` using checked arithmetic (failing closed with `None` on
    /// underflow/overflow). Used when re-anchoring span-relative cached item deltas after edits
    /// elsewhere in the same file.
    pub fn shift_item_local_spans(
        &mut self,
        file_id: u32,
        old_start: usize,
        old_end: usize,
        byte_delta: isize,
        line_delta: isize,
    ) -> Option<()> {
        if byte_delta == 0 && line_delta == 0 {
            return Some(());
        }
        let shift_one = |sp: &mut Span| -> Option<()> {
            if sp.file_id == file_id && sp.start >= old_start && sp.end <= old_end {
                sp.start = usize::try_from(sp.start as isize + byte_delta).ok()?;
                sp.end = usize::try_from(sp.end as isize + byte_delta).ok()?;
                sp.line = usize::try_from(sp.line as isize + line_delta).ok()?;
            }
            Some(())
        };
        for op in self.index_ops.values_mut() {
            shift_one(&mut op.span)?;
            if let IndexTargetKind::UserImpl { method_def_span: Some(ref mut ds), .. } = op.kind {
                shift_one(ds)?;
            }
        }
        for op in self.index_assigns.values_mut() {
            shift_one(&mut op.span)?;
            if let IndexAssignKind::UserImpl { set_method_def_span: Some(ref mut ds), .. } = op.kind {
                shift_one(ds)?;
            }
        }
        for mc in self.method_calls.values_mut() {
            shift_one(&mut mc.span)?;
            if let Some(ref mut ds) = mc.method_def_span {
                shift_one(ds)?;
            }
        }
        for gc in self.generic_calls.values_mut() {
            shift_one(&mut gc.span)?;
            if let Some(ref mut ds) = gc.callee_def_span {
                shift_one(ds)?;
            }
        }
        for oc in self.op_calls.values_mut() {
            shift_one(&mut oc.span)?;
            if let Some(ref mut ds) = oc.method_def_span {
                shift_one(ds)?;
            }
        }
        for tc in self.try_error_conversions.values_mut() {
            shift_one(&mut tc.span)?;
            if let Some(ref mut ds) = tc.method_def_span {
                shift_one(ds)?;
            }
        }
        for cc in self.cast_conversions.values_mut() {
            shift_one(&mut cc.span)?;
            if let Some(ref mut ds) = cc.method_def_span {
                shift_one(ds)?;
            }
        }
        for dv in self.dot_variants.values_mut() {
            shift_one(&mut dv.span)?;
        }
        for tm in self.trait_impl_method_targets.values_mut() {
            shift_one(&mut tm.def_span)?;
        }
        for di in self.drop_impls.values_mut() {
            shift_one(&mut di.def_span)?;
        }
        Some(())
    }

    pub fn reanchor_from_ordinals(&self, live_ids: &[NodeId]) -> Option<VerifiedHir> {
        let mut out = VerifiedHir {
            trait_impl_method_targets: self.trait_impl_method_targets.clone(),
            drop_impls: self.drop_impls.clone(),
            niche_types: self.niche_types.clone(),
            ghost_plan: self.ghost_plan.clone(),
            ..VerifiedHir::default()
        };
        for (k, v) in &self.index_ops {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            let mut nv = v.clone();
            nv.node_id = nk;
            out.index_ops.insert(nk, nv);
        }
        for (k, v) in &self.index_assigns {
            let s_idx = k.0.checked_sub(1)? as usize;
            let t_idx = v.target_node_id.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(s_idx)?;
            let nt = *live_ids.get(t_idx)?;
            if !nk.is_valid() || !nt.is_valid() {
                return None;
            }
            let mut nv = v.clone();
            nv.stmt_id = nk;
            nv.target_node_id = nt;
            out.index_assigns.insert(nk, nv);
        }
        for (k, v) in &self.method_calls {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            let mut nv = v.clone();
            nv.node_id = nk;
            out.method_calls.insert(nk, nv);
        }
        for (k, v) in &self.generic_calls {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            let mut nv = v.clone();
            nv.node_id = nk;
            out.generic_calls.insert(nk, nv);
        }
        for (k, v) in &self.op_calls {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            let mut nv = v.clone();
            nv.node_id = nk;
            out.op_calls.insert(nk, nv);
        }
        for k in &self.text_cmp_nodes {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            out.text_cmp_nodes.insert(nk);
        }
        for k in &self.wrapping_arith_nodes {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            out.wrapping_arith_nodes.insert(nk);
        }
        for (k, &v) in &self.const_if_conds {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            out.const_if_conds.insert(nk, v);
        }
        for k in &self.distinct_raw_nodes {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            out.distinct_raw_nodes.insert(nk);
        }
        for (k, v) in &self.try_error_conversions {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            let mut nv = v.clone();
            nv.node_id = nk;
            out.try_error_conversions.insert(nk, nv);
        }
        for (k, v) in &self.cast_conversions {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            let mut nv = v.clone();
            nv.node_id = nk;
            out.cast_conversions.insert(nk, nv);
        }
        for (k, v) in &self.dot_variants {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            let mut nv = v.clone();
            nv.node_id = nk;
            out.dot_variants.insert(nk, nv);
        }
        for (k, &v) in &self.opt_chain_wraps {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            out.opt_chain_wraps.insert(nk, v);
        }
        for (k, v) in &self.comptime_type_props {
            let idx = k.0.checked_sub(1)? as usize;
            let nk = *live_ids.get(idx)?;
            if !nk.is_valid() {
                return None;
            }
            out.comptime_type_props.insert(nk, v.clone());
        }
        if !self.expr_type_ids.is_empty() {
            out.type_pool = self.type_pool.clone();
            for (k, &ty_idx) in &self.expr_type_ids {
                let idx = k.0.checked_sub(1)? as usize;
                let nk = *live_ids.get(idx)?;
                if !nk.is_valid() || (ty_idx as usize) >= out.type_pool.len() {
                    return None;
                }
                out.expr_type_ids.insert(nk, ty_idx);
            }
        }
        Some(out)
    }

    /// Look up the tightest `ResolvedIndexOp` covering `(file_id, byte_offset)` (for LSP).
    pub fn lookup_index_op_at(&self, file_id: u32, byte_offset: usize) -> Option<&ResolvedIndexOp> {
        self.index_ops
            .values()
            .filter(|op| {
                op.span.file_id == file_id
                    && op.span.start <= byte_offset
                    && byte_offset <= op.span.end
            })
            .min_by_key(|op| op.span.end.saturating_sub(op.span.start))
    }

    /// Look up the tightest `ResolvedIndexAssignOp` covering `(file_id, byte_offset)` (for LSP).
    pub fn lookup_index_assign_at(
        &self,
        file_id: u32,
        byte_offset: usize,
    ) -> Option<&ResolvedIndexAssignOp> {
        self.index_assigns
            .values()
            .filter(|op| {
                op.span.file_id == file_id
                    && op.span.start <= byte_offset
                    && byte_offset <= op.span.end
            })
            .min_by_key(|op| op.span.end.saturating_sub(op.span.start))
    }

    /// Look up the tightest `ResolvedMethodCall` covering `(file_id, byte_offset)` (for LSP).
    pub fn lookup_method_call_at(
        &self,
        file_id: u32,
        byte_offset: usize,
    ) -> Option<&ResolvedMethodCall> {
        self.method_calls
            .values()
            .filter(|mc| {
                mc.span.file_id == file_id
                    && mc.span.start <= byte_offset
                    && byte_offset <= mc.span.end
            })
            .min_by_key(|mc| mc.span.end.saturating_sub(mc.span.start))
    }

    /// Look up the tightest `ResolvedGenericCall` covering `(file_id, byte_offset)` (for LSP).
    pub fn lookup_generic_call_at(
        &self,
        file_id: u32,
        byte_offset: usize,
    ) -> Option<&ResolvedGenericCall> {
        self.generic_calls
            .values()
            .filter(|gc| {
                gc.span.file_id == file_id
                    && gc.span.start <= byte_offset
                    && byte_offset <= gc.span.end
            })
            .min_by_key(|gc| gc.span.end.saturating_sub(gc.span.start))
    }

    /// Look up the tightest `ResolvedDotVariant` covering `(file_id, byte_offset)` (for LSP).
    pub fn lookup_dot_variant_at(
        &self,
        file_id: u32,
        byte_offset: usize,
    ) -> Option<&ResolvedDotVariant> {
        self.dot_variants
            .values()
            .filter(|dv| {
                dv.span.file_id == file_id
                    && dv.span.start <= byte_offset
                    && byte_offset <= dv.span.end
            })
            .min_by_key(|dv| dv.span.end.saturating_sub(dv.span.start))
    }
}

/// Canonical type mangling shared between `taut-verify` (instantiation-specific `ProofKey`)
/// and `taut-lower` (generic function monomorphization).
pub fn mangle_type_for_mono(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                name.clone()
            } else {
                let parts: Vec<String> = args.iter().map(mangle_type_for_mono).collect();
                format!("{}__{}", name, parts.join("_"))
            }
        }
        TypeExpr::Dyn { interface, .. } => format!("dyn_{}", interface),
        TypeExpr::Tuple(es, _) => {
            let parts: Vec<String> = es.iter().map(mangle_type_for_mono).collect();
            format!("tup_{}", parts.join("_"))
        }
        TypeExpr::Fn { params, ret, .. } => {
            let parts: Vec<String> = params.iter().map(mangle_type_for_mono).collect();
            let r = ret
                .as_ref()
                .map(|t| mangle_type_for_mono(t))
                .unwrap_or_else(|| "Unit".into());
            format!("fn_{}__to_{}", parts.join("_"), r)
        }
        TypeExpr::Array { elem, len, .. } => {
            format!("arr_{}_{}", mangle_type_for_mono(elem), len)
        }
    }
}

/// Canonical monomorphized function name shared across `taut-verify`, `taut-lower`, `taut-llvm`, and `taut-mir`.
pub fn mangle_mono_fn_name(
    tmpl_name: &str,
    type_params: &[String],
    subst: &BTreeMap<String, TypeExpr>,
) -> String {
    let suffix_parts: Vec<String> = type_params
        .iter()
        .map(|tp| {
            subst
                .get(tp)
                .map(mangle_type_for_mono)
                .unwrap_or_else(|| "Int".into())
        })
        .collect();
    format!("{}__mono__{}", tmpl_name, suffix_parts.join("__"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_named(name: &str, args: Vec<TypeExpr>, line: usize) -> TypeExpr {
        TypeExpr::Named {
            name: name.into(),
            version: None,
            args,
            span: Span::new(line, line + 3, line, 1),
        }
    }

    #[test]
    fn expr_type_interning_dedups_strips_spans_and_filters_unresolved() {
        let mut h = VerifiedHir::default();
        assert!(h.is_empty());

        // DUMMY & unresolved types must be skipped.
        h.record_expr_type(NodeId::DUMMY, &mk_named("Int", vec![], 1));
        h.record_expr_type(NodeId(1), &mk_named("Any", vec![], 1));
        h.record_expr_type(NodeId(2), &mk_named("Option", vec![mk_named("Any", vec![], 1)], 1));
        h.record_expr_type(
            NodeId(3),
            &mk_named("Result", vec![mk_named("Any", vec![], 1), mk_named("Any", vec![], 2)], 1),
        );
        assert!(h.is_empty());

        // Same type with different spans deduplicates into 1 pool entry with Span::default().
        h.record_expr_type(NodeId(10), &mk_named("UInt8", vec![], 5));
        h.record_expr_type(NodeId(11), &mk_named("UInt8", vec![], 99));
        h.record_expr_type(NodeId(12), &mk_named("Option", vec![mk_named("UInt8", vec![], 7)], 7));
        assert_eq!(h.type_pool.len(), 2);
        assert_eq!(h.expr_type(NodeId(10)), Some(&mk_named("UInt8", vec![], 0).with_default_span()));
        assert_eq!(h.expr_type(NodeId(10)), h.expr_type(NodeId(11)));
        assert_eq!(h.expr_type(NodeId(12)).unwrap().display_name(), "Option[UInt8]");
        assert_eq!(h.expr_type(NodeId(12)).unwrap().span(), Span::default());

        // Never downgrade concrete Result[Int, Text] to Result[Int, Any].
        h.record_expr_type(
            NodeId(13),
            &mk_named("Result", vec![mk_named("Int", vec![], 1), mk_named("Text", vec![], 1)], 1),
        );
        h.record_expr_type(
            NodeId(13),
            &mk_named("Result", vec![mk_named("Int", vec![], 2), mk_named("Any", vec![], 2)], 2),
        );
        assert_eq!(h.expr_type(NodeId(13)).unwrap().display_name(), "Result[Int, Text]");
    }

    trait WithDefaultSpan {
        fn with_default_span(&self) -> TypeExpr;
    }
    impl WithDefaultSpan for TypeExpr {
        fn with_default_span(&self) -> TypeExpr {
            strip_type_expr_spans(self)
        }
    }

    #[test]
    fn expr_types_extend_remap_reanchor_and_serde_roundtrip() {
        let mut a = VerifiedHir::default();
        a.record_expr_type(NodeId(1), &mk_named("Int", vec![], 1));
        a.record_expr_type(NodeId(2), &mk_named("Bool", vec![], 2));
        a.record_expr_type(
            NodeId(5),
            &mk_named("Result", vec![mk_named("Int", vec![], 3), mk_named("Text", vec![], 4)], 5),
        );

        let mut b = VerifiedHir::default();
        b.record_expr_type(NodeId(3), &mk_named("Bool", vec![], 10));
        b.record_expr_type(NodeId(4), &mk_named("Text", vec![], 11));
        // Less-specific `Result[Int, Any]` MUST NOT overwrite concrete `Result[Int, Text]` in `extend_from`.
        b.record_expr_type(
            NodeId(5),
            &mk_named("Result", vec![mk_named("Int", vec![], 12), mk_named("Any", vec![], 13)], 14),
        );

        // Simulate serde deserialization dropping `#[serde(skip)] type_pool_index`:
        // `extend_from` must rebuild lazily & re-intern cleanly!
        let mut a_rt = a.clone();
        a_rt.type_pool_index = TypePoolIndex::default();
        assert_eq!(a_rt, a);
        a_rt.extend_from(b);
        assert_eq!(a_rt.type_pool.len(), 4); // Int, Bool (deduped!), Result[Int, Text], Text (no Result[Int, Any]!)
        assert_eq!(a_rt.expr_type(NodeId(1)).unwrap().display_name(), "Int");
        assert_eq!(a_rt.expr_type(NodeId(2)).unwrap().display_name(), "Bool");
        assert_eq!(a_rt.expr_type(NodeId(3)).unwrap().display_name(), "Bool");
        assert_eq!(a_rt.expr_type(NodeId(4)).unwrap().display_name(), "Text");
        assert_eq!(
            a_rt.expr_type(NodeId(5)).unwrap().display_name(),
            "Result[Int, Text]"
        );

        // `remap_ids` compacts pool to only referenced types.
        let mut map = BTreeMap::new();
        map.insert(NodeId(3), NodeId(1));
        map.insert(NodeId(4), NodeId(2));
        let remapped = a_rt.remap_ids(&map);
        assert_eq!(remapped.type_pool.len(), 2);
        assert_eq!(remapped.expr_type(NodeId(1)).unwrap().display_name(), "Bool");
        assert_eq!(remapped.expr_type(NodeId(2)).unwrap().display_name(), "Text");

        // `reanchor_from_ordinals` restores live NodeIds.
        let reanchored = remapped.reanchor_from_ordinals(&[NodeId(50), NodeId(60)]).unwrap();
        assert_eq!(reanchored.expr_type(NodeId(50)).unwrap().display_name(), "Bool");
        assert_eq!(reanchored.expr_type(NodeId(60)).unwrap().display_name(), "Text");
    }
}
