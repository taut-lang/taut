//! Shared pre-codegen lowering pass for Interfaces, Methods, Static Monomorphization, and `dyn` Vtables.
//!
//! Runs identically before BOTH Cranelift JIT and LLVM 22 AOT so both backends share
//! 100% identical semantics for:
//! - Inherent methods (`impl Type { ... }` -> direct static functions `__m__Type__method`)
//! - Interface implementations (`impl Iface for Type { ... }` + default methods -> `__i__Type__Iface__method`)
//! - Static generic dispatch (`fn f[T Tool](t T)`, `decode[Order](raw)`, `opt.unwrap_or(...)` -> true monomorphization)
//! - Dynamic dispatch (`dyn Iface` -> Perceus 2-field fat object `(data, vtable_ptr)` with `__box_dyn` coercion)

use std::collections::{BTreeMap, BTreeSet, VecDeque};
mod distinct_erase;
mod ghost_erasure;
use distinct_erase::erase_distinct_type_aliases;
use ghost_erasure::{erase_ghost_records_in_block, inline_trivial_simd_wrappers};
use taut_syntax::*;

#[derive(Debug, Clone)]
pub struct VtableSpec {
    pub sym_name: String,
    pub interface: String,
    pub target_type: String,
    pub fn_names: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct DynMethodLayout {
    pub name: String,
    pub slot_idx: usize,
    pub is_inout_self: bool,
    pub params_inout: Vec<bool>,  // excludes `self`
    pub param_tys: Vec<TypeExpr>, // excludes `self`
    pub ret_ty: Option<TypeExpr>,
    pub returns_rc: bool,
}

#[derive(Debug, Clone)]
pub struct DynInterfaceLayout {
    pub name: String,
    pub methods: Vec<DynMethodLayout>,
}

/// Single-source canonical resolved `ops.Drop` metadata (populated by `taut-verify` into
/// `VerifiedHir::drop_impls`, instantiated for monomorphized generics here, and propagated into
/// `MirProgram::drop_impls` for all backends).
pub use taut_syntax::ResolvedDropImpl as DropSpec;

#[derive(Debug, Clone)]
pub struct PreparedProgram {
    pub program: Program,
    pub vtables: Vec<VtableSpec>,
    pub dyn_interfaces: BTreeMap<String, DynInterfaceLayout>,
    pub drop_impls: Vec<DropSpec>,
    pub c_callbacks: BTreeSet<String>,
}

fn named_ty(name: &str) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args: Vec::new(),
        span: Span::default(),
    }
}

fn generic_ty(name: &str, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args,
        span: Span::default(),
    }
}

fn type_head_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, .. } => name.clone(),
        TypeExpr::Dyn { interface, .. } => format!("dyn {}", interface),
        TypeExpr::Tuple(_, _) => "Tuple".into(),
        TypeExpr::Fn { .. } => "Fn".into(),
        TypeExpr::Array { .. } => "Array".into(),
    }
}

fn mangle_ty(ty: &TypeExpr) -> String {
    taut_syntax::mangle_type_for_mono(ty)
}

fn subst_type(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    taut_syntax::subst_type_expr(ty, subst)
}

fn type_expr_to_syntax_expr(ty: &TypeExpr, sp: Span) -> Expr {
    let kind = match ty {
        TypeExpr::Named { name, args, .. } if args.is_empty() => ExprKind::Ident(name.clone()),
        TypeExpr::Named { name, args, .. } => ExprKind::GenericInst {
            expr: Box::new(Expr::new(ExprKind::Ident(name.clone()), sp)),
            type_args: args.clone(),
        },
        TypeExpr::Array { elem, len, .. } => ExprKind::ArrayRepeat {
            value: Box::new(type_expr_to_syntax_expr(elem, sp)),
            len: *len,
        },
        TypeExpr::Tuple(ts, _) => {
            ExprKind::Tuple(ts.iter().map(|t| type_expr_to_syntax_expr(t, sp)).collect())
        }
        other => ExprKind::Ident(type_head_name(other)),
    };
    Expr::new(kind, sp)
}

struct TypeSubstVisitor<'a> {
    subst: &'a BTreeMap<String, TypeExpr>,
}

impl AstMutVisitor for TypeSubstVisitor<'_> {
    fn visit_type_expr_mut(&mut self, ty: &mut TypeExpr) {
        *ty = subst_type(ty, self.subst);
    }

    fn visit_pattern_mut(&mut self, pat: &mut Pattern) {
        if let Pattern::Record { name, .. } = pat
            && let Some(rep) = self.subst.get(name)
        {
            *name = type_head_name(rep);
        }
        walk_pattern_mut(self, pat);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Field { target, .. } => {
                // Rewrite static generic calls `T.deserialize(d)` -> `Concrete.deserialize(d)`
                // and comptime type projections `T.type` -> `Concrete.type`.
                if let ExprKind::Ident(s) = &target.kind
                    && let Some(rep) = self.subst.get(s)
                {
                    **target = type_expr_to_syntax_expr(rep, target.span);
                    return;
                }
            }
            ExprKind::RecordLit { name, .. } | ExprKind::RecordUpdate { name, .. } => {
                if let Some(rep) = self.subst.get(name) {
                    *name = type_head_name(rep);
                }
            }
            ExprKind::Ident(s) => {
                if let Some(rep) = self.subst.get(s) {
                    *s = type_head_name(rep);
                }
                return;
            }
            _ => {}
        }
        walk_expr_mut(self, expr);
    }
}

fn subst_expr_types(expr: &Expr, subst: &BTreeMap<String, TypeExpr>) -> Expr {
    let mut out = expr.clone();
    if !subst.is_empty() {
        TypeSubstVisitor { subst }.visit_expr_mut(&mut out);
    }
    out
}

fn subst_fn_types(f: &FnDecl, subst: &BTreeMap<String, TypeExpr>) -> FnDecl {
    let mut out = f.clone();
    if subst.is_empty() {
        return out;
    }
    let mut vis = TypeSubstVisitor { subst };
    for p in &mut out.params {
        vis.visit_type_expr_mut(&mut p.ty);
        if let Some(def) = &mut p.default {
            vis.visit_expr_mut(def);
        }
    }
    if let Some(rt) = &mut out.ret_ty {
        vis.visit_type_expr_mut(rt);
    }
    vis.visit_block_mut(&mut out.body);
    out
}

struct LowerCtx {
    alias_bases: BTreeMap<String, TypeExpr>,
    type_aliases: BTreeMap<String, TypeAliasDecl>,
    ghost_fns: BTreeSet<String>,
    ghost_fields: BTreeMap<String, BTreeSet<String>>,
    ghost_records: BTreeSet<String>,
    ghost_only_field_names: BTreeSet<String>,
    erased_ghost_locals: BTreeSet<String>,
    infallible_casts: ProofSet,
    hir: VerifiedHir,
    cur_fn_name: Option<String>,
    active_type_subst: BTreeMap<String, TypeExpr>,
    mono_type_substs: BTreeMap<String, BTreeMap<String, TypeExpr>>,
    records: BTreeMap<String, RecordDecl>,
    generic_records: BTreeMap<String, RecordDecl>,
    mono_records: Vec<RecordDecl>,
    enums: BTreeMap<String, EnumDecl>,
    generic_enums: BTreeMap<String, EnumDecl>,
    mono_enums: Vec<EnumDecl>,
    /// Tracks `(base_type_name, resolved_type_args, mono_type_name)` for monomorphized generic records/enums.
    mono_type_origins: Vec<(String, Vec<TypeExpr>, String)>,
    enum_names: BTreeSet<String>,
    enum_variants: BTreeMap<String, (String, Vec<TypeExpr>)>,
    unions: BTreeMap<String, UnionDecl>,
    bitfields: BTreeMap<String, BitfieldLayout>,
    bitfield_decls: BTreeMap<String, BitfieldDecl>,
    mixed_bitfields: BTreeMap<String, MixedBitfieldPlan>,
    extern_fns: BTreeMap<String, ExternFnDecl>,
    consts: BTreeMap<String, (TypeExpr, Expr)>,
    static_var_types: BTreeMap<String, TypeExpr>,
    rodata_const_arrays: BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec>,
    layout: LayoutEngine,
    defer_stack: Vec<Vec<Block>>,
    interfaces: BTreeMap<String, InterfaceDecl>,
    /// Inherent methods: `(TypeName, method_name) -> Vec<mangled_fn_name>` (1 entry if not overloaded)
    inherent_methods: BTreeMap<(String, String), Vec<String>>,
    /// Interface impl methods: `(TypeName, method_name) -> Vec<(IfaceName, mangled_fn_name)>`
    impl_methods: BTreeMap<(String, String), Vec<(String, String)>>,
    /// Associated type bindings: `(TypeName, assoc_name) -> (impl_type_params, raw_assoc_ty)`
    impl_assoc_types: BTreeMap<(String, String), (Vec<String>, TypeExpr)>,
    /// `From[Src] for Dst` implementations: `(dst_ty_key, src_ty_key) -> mangled_from_fn_name`
    from_impl_fns: BTreeMap<(String, String), String>,
    /// `TryFrom[Src] for Dst` implementations: `(dst_ty_key, src_ty_key) -> mangled_try_from_fn_name`
    try_from_impl_fns: BTreeMap<(String, String), String>,
    /// Exact `(IfaceName, TypeName) -> vtable_sym_name`
    vtable_syms: BTreeMap<(String, String), String>,
    /// Top-level function overload groups: `orig_name -> Vec<lowered_name>` (unmangled if len == 1)
    fn_overloads: BTreeMap<String, Vec<String>>,
    /// Generic function templates (not emitted directly; monomorphized on demand)
    generic_templates: BTreeMap<String, FnDecl>,
    /// Concrete function signatures (including flattened methods & monomorphized copies)
    fn_sigs: BTreeMap<String, FnDecl>,
    /// Monomorphized queue & deduplication set
    mono_emitted: BTreeSet<String>,
    mono_queue: VecDeque<FnDecl>,
    /// Lifted top-level closure functions synthesized during lowering
    lifted_closures: Vec<FnDecl>,
    /// Top-level function names converted to C ABI function pointers via `c_fn_ptr(f)`.
    c_callbacks: BTreeSet<String>,
    /// Mangled `__i__<Enum>__Eq__eq` symbols whose bodies are canonical bijective unit-enum tag
    /// equality (eligible for direct scalar tag `BinOp::Eq`/`BinOp::Ne` lowering with zero calls).
    derived_eq_unit_enum_eq_syms: BTreeSet<String>,
    /// Counter for unique synthetic temporary / closure names
    next_tmp_id: usize,
    next_closure_id: usize,
    /// Interface dynamic layouts
    dyn_interfaces: BTreeMap<String, DynInterfaceLayout>,
    /// Comptime & reflection context for evaluating generic `comptime if` / `comptime for` on monomorphization
    comptime_ctx: ComptimeContext,
    /// Active mutable variables boxed into shared Perceus `Cell[T]` for mutable closure capture
    boxed_cells: BTreeMap<String, TypeExpr>,
    /// Strict per-file visibility metadata (mirrors `taut-verify` for qualified vs unqualified overload resolution)
    file_packages: Vec<u32>,
    file_visibility: Vec<FileVisibility>,
    cur_file_id: u32,
    in_wrapping: bool,
    in_async_fn: bool,
    in_gpu_kernel: bool,
    /// Fail-closed lowering diagnostics (e.g. DEF-227 unresolved generic type parameters).
    lowering_errors: Vec<String>,
}


mod ergonomics;
mod exprs;
mod exprs_try_cast;
mod exprs_call;
mod exprs_builtins;
mod exprs_builtins_ops;
mod exprs_generics;
mod exprs_structural;
mod stmts;
mod stmts_assign;
mod types;
mod types_resolve;

use exprs_structural::*;


pub fn prepare_program_for_codegen(program: &Program) -> Result<PreparedProgram, String> {
    prepare_program_for_codegen_with_hir(program, None, None, |_| Ok(()))
}

pub fn prepare_program_for_codegen_with<F>(
    program: &Program,
    pre_lower: F,
) -> Result<PreparedProgram, String>
where
    F: FnOnce(&mut Program) -> Result<(), String>,
{
    prepare_program_for_codegen_with_hir(program, None, None, pre_lower)
}

/// Prepares a program for codegen using precomputed `ProofSet` & `VerifiedHir` directly from
/// `taut-syntax`, keeping `taut-lower` and `taut-codegen` completely decoupled from `taut-verify`.
pub fn prepare_program_for_codegen_with_hir<F>(
    program: &Program,
    precomputed_infallible_casts: Option<&ProofSet>,
    precomputed_hir: Option<&VerifiedHir>,
    pre_lower: F,
) -> Result<PreparedProgram, String>
where
    F: FnOnce(&mut Program) -> Result<(), String>,
{
    let mut expanded = program.clone();
    // Idempotent check: expand `@derive` if the caller used `parse(...)` directly instead of `load_program_with_imports`
    let existing_impl_keys: BTreeSet<(String, String)> = expanded
        .items
        .iter()
        .filter_map(|it| match it {
            Item::Impl(imp) => Some((
                imp.interface.as_ref().map(type_head_name).unwrap_or_default(),
                type_head_name(&imp.target_ty),
            )),
            _ => None,
        })
        .collect();
    let has_unexpanded_derive = expanded.items.iter().any(|it| match it {
        Item::Record(r) => r.attrs.iter().any(|a| a.name == "derive")
            && !existing_impl_keys.contains(&("ToJson".into(), r.name.clone()))
            && !existing_impl_keys.contains(&("FromJson".into(), r.name.clone()))
            && !existing_impl_keys.contains(&("JsonSchema".into(), r.name.clone()))
            && !existing_impl_keys.contains(&("Eq".into(), r.name.clone()))
            && !existing_impl_keys.contains(&("Hash".into(), r.name.clone())),
        Item::Enum(e) => e.attrs.iter().any(|a| a.name == "derive")
            && !existing_impl_keys.contains(&("ToJson".into(), e.name.clone()))
            && !existing_impl_keys.contains(&("FromJson".into(), e.name.clone())),
        _ => false,
    });
    if has_unexpanded_derive {
        expand_derives(&mut expanded);
    }
    crate::linear_graph::lower(&mut expanded);
    pre_lower(&mut expanded)?;
    taut_syntax::closure_mono::monomorphize_non_escaping_closures(&mut expanded);
    let has_ghost_fields = expanded.items.iter().any(|it| {
        matches!(
            it,
            Item::Record(r) if r.is_ghost || r.fields.iter().any(|f| f.is_ghost)
        )
    });
    let ghost_plan = if let Some(plan) = precomputed_hir.and_then(|h| h.ghost_plan.clone()) {
        plan
    } else if has_ghost_fields {
        return Err(
            "FAIL-CLOSED: program declares `ghost` fields/records and requires a verified `VerifiedHir` ghost erasure plan from `taut_verify::check_program` before codegen".into(),
        );
    } else {
        GhostErasurePlan::default()
    };
    let mut ghost_records = ghost_plan.ghost_records;
    for builtin_gv in ["GhostSeq", "GhostMap", "GhostSet", "GhostMultiset"] {
        ghost_records.insert(builtin_gv.to_string());
    }
    for item in &expanded.items {
        if let Item::Record(r) = item {
            if r.is_ghost {
                ghost_records.insert(r.name.clone());
            }
        }
    }
    let mut non_ghost_field_names: BTreeSet<String> = BTreeSet::new();
    let mut all_ghost_field_names: BTreeSet<String> = BTreeSet::new();
    for item in &expanded.items {
        if let Item::Record(r) = item {
            for f in &r.fields {
                let f_is_ghost = r.is_ghost
                    || f.is_ghost
                    || matches!(&f.ty, TypeExpr::Named { name, .. } if ghost_records.contains(name));
                if f_is_ghost {
                    all_ghost_field_names.insert(f.name.clone());
                } else {
                    non_ghost_field_names.insert(f.name.clone());
                }
            }
        }
    }
    let ghost_only_field_names: BTreeSet<String> = all_ghost_field_names
        .difference(&non_ghost_field_names)
        .cloned()
        .collect();

    let layout = LayoutEngine::from_program(&expanded);
    let comptime_ctx = ComptimeContext::from_program(&expanded);
    let infallible_casts = precomputed_infallible_casts.cloned().unwrap_or_default();
    let hir = precomputed_hir.cloned().unwrap_or_default();
    let mut ctx = LowerCtx {
        alias_bases: BTreeMap::new(),
        type_aliases: BTreeMap::new(),
        ghost_fns: ghost_plan.erased_spec_fns,
        ghost_fields: ghost_plan.ghost_fields,
        ghost_records,
        ghost_only_field_names,
        erased_ghost_locals: BTreeSet::new(),
        infallible_casts,
        hir,
        cur_fn_name: None,
        active_type_subst: BTreeMap::new(),
        mono_type_substs: BTreeMap::new(),
        records: BTreeMap::new(),
        generic_records: BTreeMap::new(),
        mono_records: Vec::new(),
        enums: BTreeMap::new(),
        generic_enums: BTreeMap::new(),
        mono_enums: Vec::new(),
        mono_type_origins: Vec::new(),
        enum_names: BTreeSet::new(),
        enum_variants: BTreeMap::new(),
        unions: BTreeMap::new(),
        bitfields: BTreeMap::new(),
        bitfield_decls: BTreeMap::new(),
        mixed_bitfields: BTreeMap::new(),
        extern_fns: BTreeMap::new(),
        consts: BTreeMap::new(),
        static_var_types: BTreeMap::new(),
        rodata_const_arrays: BTreeMap::new(),
        layout,
        interfaces: BTreeMap::new(),
        inherent_methods: BTreeMap::new(),
        impl_methods: BTreeMap::new(),
        impl_assoc_types: BTreeMap::new(),
        from_impl_fns: BTreeMap::new(),
        try_from_impl_fns: BTreeMap::new(),
        vtable_syms: BTreeMap::new(),
        fn_overloads: BTreeMap::new(),
        generic_templates: BTreeMap::new(),
        fn_sigs: BTreeMap::new(),
        mono_emitted: BTreeSet::new(),
        mono_queue: VecDeque::new(),
        lifted_closures: Vec::new(),
        c_callbacks: BTreeSet::new(),
        derived_eq_unit_enum_eq_syms: BTreeSet::new(),
        next_tmp_id: 0,
        next_closure_id: 0,
        dyn_interfaces: BTreeMap::new(),
        defer_stack: Vec::new(),
        comptime_ctx,
        boxed_cells: BTreeMap::new(),
        file_packages: expanded.file_packages.clone(),
        file_visibility: expanded.file_visibility.clone(),
        cur_file_id: 0,
        in_wrapping: false,
        in_async_fn: false,
        in_gpu_kernel: false,
        lowering_errors: Vec::new(),
    };

    // Pre-pass: collect type aliases & non-ghost top-level fn counts so overload sig keys see all aliases
    let mut top_fn_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &expanded.items {
        match item {
            Item::TypeAlias(ta) => {
                ctx.alias_bases.insert(ta.name.clone(), ta.base.clone());
                ctx.type_aliases.insert(ta.name.clone(), ta.clone());
            }
            Item::Fn(f) => {
                if f.is_ghost || f.is_evolution_lens_fn() || ctx.ghost_fns.contains(&f.name) {
                    ctx.ghost_fns.insert(f.name.clone());
                } else {
                    *top_fn_counts.entry(f.name.clone()).or_insert(0) += 1;
                }
            }
            _ => {}
        }
    }

    // Pass 1: collect types, interfaces, unions, bitfields, externs, consts, and top-level fns
    let mut concrete_top_fns: Vec<FnDecl> = Vec::new();
    for item in &expanded.items {
        match item {
            Item::TypeAlias(_) => {} // collected in pre-pass
            Item::Record(r) => {
                if r.type_params.is_empty() {
                    ctx.records.insert(r.name.clone(), r.clone());
                    if let Some(plan) = ctx.layout.mixed_bitfield_plan(&r.name) {
                        ctx.mixed_bitfields.insert(r.name.clone(), plan);
                    }
                } else {
                    ctx.generic_records.insert(r.name.clone(), r.clone());
                }
            }
            Item::Enum(e) => {
                if e.type_params.is_empty() {
                    ctx.enums.insert(e.name.clone(), e.clone());
                } else {
                    ctx.generic_enums.insert(e.name.clone(), e.clone());
                }
                ctx.enum_names.insert(e.name.clone());
                for v in &e.variants {
                    let ptys: Vec<TypeExpr> = v.fields.iter().map(|f| f.ty.clone()).collect();
                    if !matches!(v.name.as_str(), "None" | "Some" | "Ok" | "Err") {
                        ctx.enum_variants
                            .entry(v.name.clone())
                            .or_insert_with(|| (e.name.clone(), ptys.clone()));
                    }
                    ctx.enum_variants
                        .insert(format!("{}.{}", e.name, v.name), (e.name.clone(), ptys));
                }
            }
            Item::Union(u) => {
                ctx.unions.insert(u.name.clone(), u.clone());
            }
            Item::Bitfield(bf) => {
                if let Some(bl) = ctx.layout.bitfield_layout(&bf.name) {
                    ctx.bitfields.insert(bf.name.clone(), bl);
                }
                ctx.bitfield_decls.insert(bf.name.clone(), bf.clone());
            }
            Item::ExternFn(ef) => {
                ctx.extern_fns.insert(ef.name.clone(), ef.clone());
            }
            Item::Const(c) => {
                if !c.is_mutable_static() {
                    ctx.consts.insert(c.name.clone(), (c.ty.clone(), c.value.clone()));
                    if let Some(spec) = taut_syntax::ast_helpers::extract_rodata_array_spec(c) {
                        ctx.rodata_const_arrays.insert(c.name.clone(), spec);
                    }
                } else {
                    ctx.static_var_types.insert(c.name.clone(), c.ty.clone());
                }
            }
            Item::Interface(iface) => {
                ctx.interfaces.insert(iface.name.clone(), iface.clone());
            }
            Item::Fn(f) => {
                if f.is_ghost || f.is_evolution_lens_fn() || ctx.ghost_fns.contains(&f.name) {
                    ctx.ghost_fns.insert(f.name.clone());
                } else {
                    let is_overloaded = top_fn_counts.get(&f.name).copied().unwrap_or(0) > 1;
                    let lowered_name = taut_syntax::mangle_top_fn_sym(
                        &f.name,
                        is_overloaded,
                        &f.params,
                        &f.type_params,
                        &ctx.type_aliases,
                    );
                    let mut stored = f.clone();
                    stored.name = lowered_name.clone();
                    ctx.fn_overloads
                        .entry(f.name.clone())
                        .or_default()
                        .push(lowered_name.clone());
                    if stored.type_params.is_empty() {
                        ctx.fn_sigs.insert(lowered_name, stored.clone());
                        concrete_top_fns.push(stored);
                    } else {
                        ctx.generic_templates.insert(lowered_name, stored);
                    }
                }
            }
            _ => {}
        }
    }
    // Seed canonical `std/prelude/prelude.taut` declarations (`Interface`, `Span[T]`, `NonNegative`)
    // when not explicitly imported or shadowed, respecting `@no_prelude`.
    if !taut_syntax::prelude::program_has_no_prelude(&expanded) {
        let has_bytestr = expanded.items.iter().any(item_contains_bytestr);
        for item in taut_syntax::prelude::prelude_items() {
            match item {
                Item::Interface(iface) if iface.is_pub => {
                    ctx.interfaces
                        .entry(iface.name.clone())
                        .or_insert_with(|| iface.clone());
                }
                Item::Record(r)
                    if r.is_pub
                        && (r.name != "Span" || has_bytestr)
                        && !ctx.records.contains_key(&r.name)
                        && !ctx.generic_records.contains_key(&r.name) =>
                {
                    if r.type_params.is_empty() {
                        ctx.records.insert(r.name.clone(), r.clone());
                    } else {
                        ctx.generic_records.insert(r.name.clone(), r.clone());
                    }
                }
                Item::TypeAlias(ta) if ta.is_pub => {
                    ctx.type_aliases
                        .entry(ta.name.clone())
                        .or_insert_with(|| ta.clone());
                }
                _ => {}
            }
        }
        // Lazily materialize ONLY referenced primitive trait `impl`s from `std/core/ops.taut`
        // for standalone programs that omit `import std.core` (zero unused function bloat).
        let mut ref_fields: BTreeSet<String> = BTreeSet::new();
        struct FieldScan<'a>(&'a mut BTreeSet<String>);
        impl<'ast> AstVisitor<'ast> for FieldScan<'_> {
            fn visit_expr(&mut self, e: &'ast Expr) {
                if let ExprKind::Field { field, .. } = &e.kind {
                    self.0.insert(field.clone());
                }
                walk_expr(self, e);
            }
        }
        let mut fscan = FieldScan(&mut ref_fields);
        for it in &expanded.items {
            walk_item(&mut fscan, it);
        }
        if !ref_fields.is_empty() {
            let existing_impls: BTreeSet<(String, String)> = expanded
                .items
                .iter()
                .filter_map(|it| match it {
                    Item::Impl(imp) => imp
                        .interface
                        .as_ref()
                        .map(|iface| (type_head_name(iface), type_head_name(&imp.target_ty))),
                    _ => None,
                })
                .collect();
            let pw = if expanded.target_cfg.pointer_width == 32 { 32 } else { 64 };
            for pimp in taut_syntax::prelude::prelude_primitive_impl_decls_for_ptr_width(pw) {
                let Some(iface) = &pimp.interface else { continue };
                let key = (type_head_name(iface), type_head_name(&pimp.target_ty));
                if existing_impls.contains(&key) {
                    continue;
                }
                let needed = pimp
                    .methods
                    .iter()
                    .any(|m| ref_fields.contains(&m.name))
                    || (key.0 == "PartialEq" && ref_fields.contains("ne"));
                if needed {
                    expanded.items.push(Item::Impl(pimp.clone()));
                }
            }
        }
    }

    // Build canonical DynInterfaceLayout for every object-safe interface
    for (iname, idecl) in &ctx.interfaces {
        let runtime_methods: Vec<&InterfaceMethodDecl> = idecl
            .methods
            .iter()
            .filter(|m| !m.is_verify_law())
            .collect();
        let object_safe = runtime_methods
            .iter()
            .all(|m| m.params.first().is_some_and(|p| p.name == "self") && m.type_params.is_empty());
        if object_safe {
            let mut dmethods = Vec::new();
            for (slot_idx, m) in runtime_methods.iter().enumerate() {
                let is_inout_self = m.params.first().is_some_and(|p| p.is_inout);
                let params_inout: Vec<bool> = m.params.iter().skip(1).map(|p| p.is_inout).collect();
                let param_tys: Vec<TypeExpr> = m.params.iter().skip(1).map(|p| p.ty.clone()).collect();
                let returns_rc = m.ret_ty.as_ref().is_some_and(|t| ctx.type_is_rc(t));
                dmethods.push(DynMethodLayout {
                    name: m.name.clone(),
                    slot_idx,
                    is_inout_self,
                    params_inout,
                    param_tys,
                    ret_ty: m.ret_ty.clone(),
                    returns_rc,
                });
            }
            ctx.dyn_interfaces.insert(
                iname.clone(),
                DynInterfaceLayout {
                    name: iname.clone(),
                    methods: dmethods,
                },
            );
        }
    }

    // Pass 2: flatten `impl` blocks (inherent + interface impls + default methods) & build vtables!
    let mut inherent_method_counts: BTreeMap<(String, String), usize> = BTreeMap::new();
    for item in &expanded.items {
        if let Item::Impl(imp) = item {
            if imp.interface.is_none() {
                let tname = type_head_name(&imp.target_ty);
                for m in &imp.methods {
                    *inherent_method_counts
                        .entry((tname.clone(), m.name.clone()))
                        .or_insert(0) += 1;
                }
            }
        }
    }
    let has_verified_hir = precomputed_hir.is_some();
    let mut flattened_fns: Vec<FnDecl> = Vec::new();
    let mut vtables: Vec<VtableSpec> = Vec::new();
    let mut drop_impls: Vec<DropSpec> = Vec::new();
    let mut generic_drop_impls: Vec<(String, Vec<String>, String, bool, bool)> = Vec::new();
    if has_verified_hir {
        for ds in ctx.hir.drop_impls.values() {
            if ds.type_params.is_empty() {
                drop_impls.push(ds.clone());
            } else {
                generic_drop_impls.push((
                    ds.target_type.clone(),
                    ds.type_params.clone(),
                    ds.fn_name.clone(),
                    ds.is_inout_self,
                    ds.is_enum,
                ));
            }
        }
    }

    // Pre-collect associated type bindings across all `impl` blocks so supertrait impls
    // (e.g. `impl IndexMut` inheriting `Self.Key`/`Self.Output` from `Index`) resolve in any order.
    for item in &expanded.items {
        if let Item::Impl(imp) = item {
            let tname = type_head_name(&imp.target_ty);
            for (aname, aty) in &imp.assoc_bindings {
                ctx.impl_assoc_types.insert(
                    (tname.clone(), aname.clone()),
                    (imp.type_params.clone(), aty.clone()),
                );
            }
        }
    }

    // Pass 2a: Lower all inherent `impl Target { ... }` blocks FIRST so cross-file `impl Trait for Target {}`
    // aggregation in Pass 2b can link directly to inherent lowered symbols with ZERO duplicate emissions (`D-76`).
    for item in &expanded.items {
        if let Item::Impl(imp) = item
            && imp.interface.is_none()
        {
            let tname = type_head_name(&imp.target_ty);
            let mut self_subst = BTreeMap::new();
            self_subst.insert("Self".into(), imp.target_ty.clone());
            for ((tn, aname), (_, aty)) in &ctx.impl_assoc_types {
                if tn == &tname {
                    self_subst.insert(format!("Self.{aname}"), aty.clone());
                    self_subst.insert(format!("{tname}.{aname}"), aty.clone());
                }
            }
            for (aname, aty) in &imp.assoc_bindings {
                self_subst.insert(format!("Self.{aname}"), aty.clone());
                self_subst.insert(format!("{tname}.{aname}"), aty.clone());
            }
            for m in &imp.methods {
                let mut f = subst_fn_types(m, &self_subst);
                let mut combined_tps = Vec::new();
                for tp in &imp.type_params {
                    if !combined_tps.contains(tp) {
                        combined_tps.push(tp.clone());
                    }
                }
                for tp in &f.type_params {
                    if !combined_tps.contains(tp) {
                        combined_tps.push(tp.clone());
                    }
                }
                let is_overloaded = inherent_method_counts
                    .get(&(tname.clone(), m.name.clone()))
                    .copied()
                    .unwrap_or(0)
                    > 1;
                let mangled = taut_syntax::mangle_inherent_method_sym(
                    &tname,
                    &m.name,
                    is_overloaded,
                    &f.params,
                    &combined_tps,
                    &ctx.type_aliases,
                );
                f.name = mangled.clone();
                if !self_subst.is_empty() {
                    ctx.mono_type_substs.insert(mangled.clone(), self_subst.clone());
                }
                if f.type_params.is_empty() && imp.type_params.is_empty() {
                    ctx.fn_sigs.insert(mangled.clone(), f.clone());
                    flattened_fns.push(f);
                } else {
                    f.type_params = combined_tps;
                    ctx.generic_templates.insert(mangled.clone(), f);
                }
                ctx.inherent_methods
                    .entry((tname.clone(), m.name.clone()))
                    .or_default()
                    .push(mangled);
            }
        }
    }

    // Pass 2b: Lower all `impl Trait for Target { ... }` blocks, resolving omitted methods via
    // `VerifiedHir.trait_impl_method_targets` (inherent aggregation, zero duplicate symbols) or default methods.
    let drop_target_types: BTreeSet<String> = if has_verified_hir {
        ctx.hir.drop_impls.keys().cloned().collect()
    } else {
        expanded
            .items
            .iter()
            .filter_map(|it| match it {
                Item::Impl(imp) => imp.interface.as_ref().and_then(|iface_ty| {
                    let iname = type_head_name(iface_ty);
                    taut_syntax::is_drop_trait_name(&iname).then(|| type_head_name(&imp.target_ty))
                }),
                _ => None,
            })
            .collect()
    };
    for item in &expanded.items {
        if let Item::Impl(imp) = item
            && let Some(iface_ty) = &imp.interface
        {
            let tname = type_head_name(&imp.target_ty);
            let mut self_subst = BTreeMap::new();
            self_subst.insert("Self".into(), imp.target_ty.clone());
            for ((tn, aname), (_, aty)) in &ctx.impl_assoc_types {
                if tn == &tname {
                    self_subst.insert(format!("Self.{aname}"), aty.clone());
                    self_subst.insert(format!("{tname}.{aname}"), aty.clone());
                }
            }
            for (aname, aty) in &imp.assoc_bindings {
                self_subst.insert(format!("Self.{aname}"), aty.clone());
                self_subst.insert(format!("{tname}.{aname}"), aty.clone());
            }
            let iname = type_head_name(iface_ty);
            if let (Some(idecl), TypeExpr::Named { args: iargs, .. }) =
                (ctx.interfaces.get(&iname).cloned(), iface_ty)
            {
                for (tp, ta) in idecl.type_params.iter().zip(iargs.iter()) {
                    self_subst.insert(tp.clone(), ta.clone());
                }
            }
            let is_from_iface = iname == "From" || iname.ends_with(".From");
            let is_try_from_iface = iname == "TryFrom" || iname.ends_with(".TryFrom");
            let mut method_fn_map: BTreeMap<String, String> = BTreeMap::new();
            for m in &imp.methods {
                if m.is_verify_law() {
                    continue;
                }
                let mangled = taut_syntax::mangle_interface_method_sym(&tname, iface_ty, &m.name);
                let mut f = subst_fn_types(m, &self_subst);
                f.name = mangled.clone();
                if !self_subst.is_empty() {
                    ctx.mono_type_substs.insert(mangled.clone(), self_subst.clone());
                }
                let is_inout_self = f.params.first().is_some_and(|p| p.is_inout);
                if is_from_iface && m.name == "from" {
                    if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                        if let Some(src_ty) = iargs.first() {
                            ctx.from_impl_fns.insert(
                                (imp.target_ty.display_name(), src_ty.display_name()),
                                mangled.clone(),
                            );
                            ctx.from_impl_fns
                                .entry((tname.clone(), type_head_name(src_ty)))
                                .or_insert_with(|| mangled.clone());
                        }
                    }
                } else if is_try_from_iface && m.name == "try_from" {
                    if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                        if let Some(src_ty) = iargs.first() {
                            ctx.try_from_impl_fns.insert(
                                (imp.target_ty.display_name(), src_ty.display_name()),
                                mangled.clone(),
                            );
                            ctx.try_from_impl_fns
                                .entry((tname.clone(), type_head_name(src_ty)))
                                .or_insert_with(|| mangled.clone());
                        }
                    }
                }
                if f.type_params.is_empty() && imp.type_params.is_empty() {
                    if (iname == "Eq"
                        || iname.ends_with(".Eq")
                        || iname == "PartialEq"
                        || iname.ends_with(".PartialEq"))
                        && m.name == "eq"
                        && !drop_target_types.contains(&tname)
                        && let Some(edecl) = ctx.enums.get(&tname)
                        && is_canonical_unit_enum_eq(&f, edecl)
                    {
                        let sp = f.body.span;
                        let p0 = f.params[0].name.clone();
                        let p1 = f.params[1].name.clone();
                        f.body = Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr {
                                        kind: ExprKind::Ident(p0),
                                        span: sp,
                                        id: Default::default(),
                                    }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Ident(p1),
                                        span: sp,
                                        id: Default::default(),
                                    }),
                                },
                                span: sp,
                                id: Default::default(),
                            })),
                            span: sp,
                        };
                        ctx.derived_eq_unit_enum_eq_syms.insert(mangled.clone());
                    }
                    ctx.fn_sigs.insert(mangled.clone(), f.clone());
                    flattened_fns.push(f);
                    if !has_verified_hir
                        && taut_syntax::is_drop_trait_name(&iname)
                        && m.name == "drop"
                    {
                        drop_impls.push(DropSpec {
                            target_type: tname.clone(),
                            type_params: Vec::new(),
                            fn_name: mangled.clone(),
                            is_inout_self,
                            is_enum: ctx.enum_names.contains(&tname),
                            def_span: m.span,
                        });
                    }
                } else {
                    let mut combined_tps = Vec::new();
                    for tp in &imp.type_params {
                        if !combined_tps.contains(tp) {
                            combined_tps.push(tp.clone());
                        }
                    }
                    for tp in &f.type_params {
                        if !combined_tps.contains(tp) {
                            combined_tps.push(tp.clone());
                        }
                    }
                    f.type_params = combined_tps;
                    ctx.generic_templates.insert(mangled.clone(), f);
                    if !has_verified_hir
                        && taut_syntax::is_drop_trait_name(&iname)
                        && m.name == "drop"
                    {
                        generic_drop_impls.push((
                            tname.clone(),
                            imp.type_params.clone(),
                            mangled.clone(),
                            is_inout_self,
                            ctx.enum_names.contains(&tname),
                        ));
                    }
                }
                method_fn_map.insert(m.name.clone(), mangled.clone());
                ctx.impl_methods
                    .entry((tname.clone(), m.name.clone()))
                    .or_default()
                    .push((iname.clone(), mangled));
            }
            if let Some(idecl) = ctx.interfaces.get(&iname).cloned() {
                for im in &idecl.methods {
                    if im.is_verify_law() {
                        continue;
                    }
                    if method_fn_map.contains_key(&im.name) {
                        continue;
                    }
                    // Resolution order: 1) HIR-resolved inherent target (or same-name inherent fallback),
                    // 2) trait default method.
                    let aggregated_sym = ctx
                        .hir
                        .trait_impl_method_targets
                        .get(&(tname.clone(), iface_ty.display_name(), im.name.clone()))
                        .map(|r| r.lowered_sym.clone())
                        .or_else(|| {
                            ctx.inherent_methods
                                .get(&(tname.clone(), im.name.clone()))
                                .and_then(|v| v.first())
                                .cloned()
                        });
                    if let Some(inh_sym) = aggregated_sym {
                        if is_from_iface && im.name == "from" {
                            if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                                if let Some(src_ty) = iargs.first() {
                                    ctx.from_impl_fns.insert(
                                        (imp.target_ty.display_name(), src_ty.display_name()),
                                        inh_sym.clone(),
                                    );
                                    ctx.from_impl_fns
                                        .entry((tname.clone(), type_head_name(src_ty)))
                                        .or_insert_with(|| inh_sym.clone());
                                }
                            }
                        } else if is_try_from_iface && im.name == "try_from" {
                            if let TypeExpr::Named { args: iargs, .. } = iface_ty {
                                if let Some(src_ty) = iargs.first() {
                                    ctx.try_from_impl_fns.insert(
                                        (imp.target_ty.display_name(), src_ty.display_name()),
                                        inh_sym.clone(),
                                    );
                                    ctx.try_from_impl_fns
                                        .entry((tname.clone(), type_head_name(src_ty)))
                                        .or_insert_with(|| inh_sym.clone());
                                }
                            }
                        }
                        if !has_verified_hir
                            && taut_syntax::is_drop_trait_name(&iname)
                            && im.name == "drop"
                        {
                            let is_inout_self = ctx
                                .fn_sigs
                                .get(&inh_sym)
                                .or_else(|| ctx.generic_templates.get(&inh_sym))
                                .is_some_and(|f| f.params.first().is_some_and(|p| p.is_inout));
                            let is_enum = ctx.enum_names.contains(&tname);
                            if imp.type_params.is_empty() && ctx.fn_sigs.contains_key(&inh_sym) {
                                drop_impls.push(DropSpec {
                                    target_type: tname.clone(),
                                    type_params: Vec::new(),
                                    fn_name: inh_sym.clone(),
                                    is_inout_self,
                                    is_enum,
                                    def_span: imp.span,
                                });
                            } else if !imp.type_params.is_empty() {
                                generic_drop_impls.push((
                                    tname.clone(),
                                    imp.type_params.clone(),
                                    inh_sym.clone(),
                                    is_inout_self,
                                    is_enum,
                                ));
                            }
                        }
                        method_fn_map.insert(im.name.clone(), inh_sym.clone());
                        ctx.impl_methods
                            .entry((tname.clone(), im.name.clone()))
                            .or_default()
                            .push((iname.clone(), inh_sym));
                    } else if let Some(body) = &im.default_body {
                        let mangled =
                            taut_syntax::mangle_interface_method_sym(&tname, iface_ty, &im.name);
                        let raw = FnDecl {
                            attrs: im.attrs.clone(),
                            is_pub: true,
                            is_pub_pkg: false,
                            is_pure: im.is_pure,
                            is_async: im.is_async,
                            is_unsafe: false,
                            is_comptime: false,
                            is_ghost: false,
                            is_test: false,
                            name: mangled.clone(),
                            type_params: imp.type_params.clone(),
                            type_param_bounds: imp.type_param_bounds.clone(),
                            type_param_where: imp.type_param_where.clone(),
                            params: im.params.clone(),
                            ret_ty: im.ret_ty.clone(),
                            effects: Vec::new(),
                            requires: im.requires.clone(),
                            ensures: im.ensures.clone(),
                            decreases: Vec::new(),
                            body: body.clone(),
                            span: im.span,
                        };
                        let f = subst_fn_types(&raw, &self_subst);
                        if !self_subst.is_empty() {
                            ctx.mono_type_substs.insert(mangled.clone(), self_subst.clone());
                        }
                        ctx.fn_sigs.insert(mangled.clone(), f.clone());
                        flattened_fns.push(f);
                        method_fn_map.insert(im.name.clone(), mangled.clone());
                        ctx.impl_methods
                            .entry((tname.clone(), im.name.clone()))
                            .or_default()
                            .push((iname.clone(), mangled));
                    }
                }
                // Build vtable if interface is object-safe and impl is non-generic
                if imp.type_params.is_empty() && ctx.dyn_interfaces.contains_key(&iname) {
                    let mut fn_names = Vec::new();
                    let mut complete = true;
                    for im in &idecl.methods {
                        if im.is_verify_law() {
                            continue;
                        }
                        if let Some(fn_name) = method_fn_map.get(&im.name) {
                            fn_names.push(fn_name.clone());
                        } else {
                            complete = false;
                        }
                    }
                    if complete {
                        let sym = format!("__vtable__{}__{}", tname, iname);
                        ctx.vtable_syms
                            .insert((iname.clone(), tname.clone()), sym.clone());
                        vtables.push(VtableSpec {
                            sym_name: sym,
                            interface: iname,
                            target_type: tname,
                            fn_names,
                        });
                    }
                }
            }
        }
    }

    // Pass 3: lower all concrete functions, drain monomorphization worklist & collect lifted closures!
    let mut final_items: Vec<Item> = Vec::new();
    for item in &expanded.items {
        match item {
            Item::Fn(_) | Item::Impl(_) | Item::Bitfield(_) => {} // lowered/inlined
            Item::Const(c)
                if !c.is_mutable_static() && !ctx.rodata_const_arrays.contains_key(&c.name) => {} // immutable non-rodata const inlined
            Item::Const(c) if c.is_mutable_static() => {
                let mut lc = c.clone();
                let empty_vars = BTreeMap::new();
                lc.value = ctx.lower_expr(&c.value, &empty_vars, None, Some(&c.ty));
                final_items.push(Item::Const(lc));
            }
            other => final_items.push(other.clone()),
        }
    }
    for f in concrete_top_fns {
        final_items.push(Item::Fn(ctx.lower_fn(&f)));
    }
    for f in flattened_fns {
        final_items.push(Item::Fn(ctx.lower_fn(&f)));
    }
    while let Some(mono_f) = ctx.mono_queue.pop_front() {
        final_items.push(Item::Fn(ctx.lower_fn(&mono_f)));
    }
    for cf in ctx.lifted_closures.drain(..) {
        final_items.push(Item::Fn(cf));
    }

    // Pass 4: Monomorphize all concrete generic record & generic enum types, and lower bitfield types
    // (e.g. `Map[Text, Text]` -> `Map__Text_Text`, `Tree[Int]` -> `Tree__Int`, `Flags` -> `UInt8`)
    if !ctx.generic_records.is_empty()
        || !ctx.generic_enums.is_empty()
        || !ctx.bitfields.is_empty()
        || !ctx.mixed_bitfields.is_empty()
        || ctx.type_aliases.values().any(|t| !t.type_params.is_empty())
    {
        let mut rewritten_items: Vec<Item> = Vec::with_capacity(final_items.len());
        for mut item in final_items {
            match &mut item {
                Item::Record(r) => {
                    if !r.type_params.is_empty() {
                        continue;
                    }
                    if let Some(plan) = ctx.mixed_bitfields.get(&r.name).cloned() {
                        let mut emitted_words = BTreeSet::new();
                        let mut phys_fields = Vec::new();
                        for f in &r.fields {
                            if f.is_ghost {
                                continue;
                            }
                            if f.bit_width.is_some() {
                                if let Some(slot) =
                                    plan.slots.iter().find(|s| s.field_name == f.name)
                                {
                                    if emitted_words.insert(slot.storage_field.clone()) {
                                        phys_fields.push(FieldDecl {
                                            attrs: Vec::new(),
                                            is_pub: false,
                                            is_ghost: false,
                                            name: slot.storage_field.clone(),
                                            ty: named_ty(slot.storage_ty.canonical_name()),
                                            bit_width: None,
                                            predicate: None,
                                            default: None,
                                            span: f.span,
                                        });
                                    }
                                }
                            } else {
                                let mut nf = f.clone();
                                nf.ty = ctx.rewrite_generic_record_ty(&nf.ty);
                                phys_fields.push(nf);
                            }
                        }
                        r.fields = phys_fields;
                    } else {
                        for f in &mut r.fields {
                            f.ty = ctx.rewrite_generic_record_ty(&f.ty);
                        }
                    }
                }
                Item::Union(u) => {
                    for f in &mut u.fields {
                        f.ty = ctx.rewrite_generic_record_ty(&f.ty);
                    }
                }
                Item::ExternFn(ef) => {
                    for p in &mut ef.params {
                        p.ty = ctx.rewrite_generic_record_ty(&p.ty);
                    }
                    if let Some(rt) = &mut ef.ret_ty {
                        *rt = ctx.rewrite_generic_record_ty(rt);
                    }
                }
                Item::Enum(e) => {
                    if !e.type_params.is_empty() {
                        continue;
                    }
                    for v in &mut e.variants {
                        for f in &mut v.fields {
                            f.ty = ctx.rewrite_generic_record_ty(&f.ty);
                        }
                    }
                }
                Item::TypeAlias(ta) => {
                    if ta.type_params.is_empty() {
                        ta.base = ctx.rewrite_generic_record_ty(&ta.base);
                    }
                }
                Item::Fn(f) => {
                    ctx.rewrite_fn_generic_records(f);
                }
                _ => {}
            }
            rewritten_items.push(item);
        }
        let mut out_items: Vec<Item> = Vec::with_capacity(
            rewritten_items.len() + ctx.mono_records.len() + ctx.mono_enums.len(),
        );
        // Instantiate any generic `impl[T] Drop for Base[T]` for every concrete monomorphized record/enum!
        if !generic_drop_impls.is_empty() {
            let mut origin_idx = 0;
            while origin_idx < ctx.mono_type_origins.len() {
                let (base_name, type_args, mono_ty_name) =
                    ctx.mono_type_origins[origin_idx].clone();
                origin_idx += 1;
                for (drop_base, drop_tps, tmpl_name, is_inout_self, is_enum) in &generic_drop_impls
                {
                    if *drop_base == base_name && drop_tps.len() == type_args.len() {
                        let mut subst = BTreeMap::new();
                        for (tp, ta) in drop_tps.iter().zip(type_args.iter()) {
                            subst.insert(tp.clone(), ta.clone());
                        }
                        if let Some(mono_fn_name) = ctx.ensure_monomorphized(tmpl_name, &subst) {
                            drop_impls.push(DropSpec {
                                target_type: mono_ty_name.clone(),
                                type_params: Vec::new(),
                                fn_name: mono_fn_name,
                                is_inout_self: *is_inout_self,
                                is_enum: *is_enum || ctx.enum_names.contains(&base_name),
                                def_span: Span::default(),
                            });
                            while let Some(mono_f) = ctx.mono_queue.pop_front() {
                                let mut lowered = ctx.lower_fn(&mono_f);
                                ctx.rewrite_fn_generic_records(&mut lowered);
                                rewritten_items.push(Item::Fn(lowered));
                            }
                            let lifted: Vec<_> = ctx.lifted_closures.drain(..).collect();
                            for mut cf in lifted {
                                ctx.rewrite_fn_generic_records(&mut cf);
                                rewritten_items.push(Item::Fn(cf));
                            }
                        }
                    }
                }
            }
        }
        for mr in ctx.mono_records.drain(..) {
            out_items.push(Item::Record(mr));
        }
        for me in ctx.mono_enums.drain(..) {
            out_items.push(Item::Enum(me));
        }
        out_items.extend(rewritten_items);
        final_items = out_items;
    }

    // Pass 4.4: Erase all `@distinct` nominal type aliases (`D-54`, including phantom generics like
    // `Id[Expr] -> Int32` and nested container element types like `List[BlockId] -> List[Int32]`)
    // AFTER method dispatch and generic monomorphization have finalized, guaranteeing 0-cost
    // runtime representation, 4-byte Kova flat scalar lists, C-ABI `@ffi.export`, and `static var`.
    // Preserves direct `Option[NicheT]` wrappers so `taut-mir` lowers them to 0-tag-byte scalars.
    let active_niches = if !ctx.hir.niche_types.is_empty() {
        &ctx.hir.niche_types
    } else {
        &ctx.layout.niches
    };
    erase_distinct_type_aliases(&mut final_items, &ctx.type_aliases, active_niches);
    if cfg!(debug_assertions) && ctx.type_aliases.values().any(|ta| ta.is_distinct) {
        let has_dyn_raw = ctx
            .dyn_interfaces
            .values()
            .any(|l| l.methods.iter().any(|m| m.name == "raw"));
        let check_unverified = ctx.hir.distinct_raw_nodes.is_empty() && !has_dyn_raw;
        let lingering = find_lingering_distinct_raw_calls_in_items(
            &final_items,
            &ctx.hir.distinct_raw_nodes,
            check_unverified,
        );
        debug_assert!(
            lingering.is_empty(),
            "DEF-58 post-pass invariant violated: lingering `.raw()` call(s) survived Pass 4.4: {:?}",
            lingering
        );
    }

    // Pass 4.5: Inline 1-line `std.simd.simd` method wrappers (`__m__Float64x4__dot(a, b)` ->
    // `simd_f64x4_dot(a, b)`) so LLVM AOT's `lower_simd_vec_reg` loads flat SIMD list elements
    // directly into `<4 x double>`/`<4 x float>`/`<8 x float>`/`<16 x i8>` registers with ZERO
    // `taut_cstruct_alloc` heap boxing (and dead-fn pruning eliminates unused wrapper stubs).
    inline_trivial_simd_wrappers(&mut final_items);

    // Pass 5: Erase all `ghost` fields, whole `ghost record` / `ghost linear record` types,
    // ghost-typed parameters/returns/call arguments, and ghost-referencing `where` clauses from
    // runtime layouts & functions so Cranelift JIT, LLVM AOT, and Wasm emit zero bytes and zero
    // allocations for ghost proof state.
    let is_ghost_ty_in_pass5 = |ty: &TypeExpr| -> bool {
        let resolved = ctx.resolve_alias(ty);
        matches!(&resolved, TypeExpr::Named { name, .. } if ctx.ghost_records.contains(name))
    };
    let mut fn_ghost_param_idxs: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut fn_ghost_ret_names: BTreeSet<String> = BTreeSet::new();
    let mut fn_is_pure_no_inout: BTreeSet<String> = BTreeSet::new();
    let mut erased_ghost_fns: BTreeSet<String> = BTreeSet::new();
    for item in &final_items {
        if let Item::Fn(f) = item {
            let mut gidxs = BTreeSet::new();
            for (idx, p) in f.params.iter().enumerate() {
                if is_ghost_ty_in_pass5(&p.ty) {
                    gidxs.insert(idx);
                }
            }
            if !gidxs.is_empty() {
                fn_ghost_param_idxs.insert(f.name.clone(), gidxs);
            }
            if f.ret_ty.as_ref().is_some_and(&is_ghost_ty_in_pass5) {
                fn_ghost_ret_names.insert(f.name.clone());
            }
            if f.is_pure && !f.params.iter().any(|p| p.is_inout) {
                fn_is_pure_no_inout.insert(f.name.clone());
            }
            let is_ghost_rec_method = ctx.ghost_records.iter().any(|gr| {
                f.name.starts_with(&format!("__m__{}__", gr))
                    || f.name.starts_with(&format!("__i__{}__", gr))
                    || f.name.starts_with(&format!("{}__", gr))
            })
                && f.params
                    .iter()
                    .all(|p| !p.is_inout || is_ghost_ty_in_pass5(&p.ty))
                && f.ret_ty.as_ref().is_none_or(|rt| {
                    matches!(rt, TypeExpr::Named { name, .. } if name == "Unit")
                        || is_ghost_ty_in_pass5(rt)
                });
            if f.is_ghost || is_ghost_rec_method {
                erased_ghost_fns.insert(f.name.clone());
            }
        }
    }
    if !fn_ghost_param_idxs.is_empty()
        || !fn_ghost_ret_names.is_empty()
        || !ctx.ghost_records.is_empty()
        || !erased_ghost_fns.is_empty()
    {
        for item in &mut final_items {
            if let Item::Fn(f) = item {
                if erased_ghost_fns.contains(&f.name) {
                    continue;
                }
                let mut erased_locals: BTreeSet<String> = BTreeSet::new();
                for p in &f.params {
                    if is_ghost_ty_in_pass5(&p.ty) {
                        erased_locals.insert(p.name.clone());
                    }
                }
                f.params.retain(|p| !is_ghost_ty_in_pass5(&p.ty));
                let returns_ghost = fn_ghost_ret_names.contains(&f.name);
                if returns_ghost {
                    f.ret_ty = None;
                }
                erase_ghost_records_in_block(
                    &mut f.body,
                    &ctx.ghost_records,
                    &fn_ghost_param_idxs,
                    &fn_ghost_ret_names,
                    &fn_is_pure_no_inout,
                    &erased_ghost_fns,
                    &mut erased_locals,
                    returns_ghost,
                    &is_ghost_ty_in_pass5,
                );
            }
        }
    }
    final_items.retain(|item| match item {
        Item::Record(r) => !r.is_ghost && !ctx.ghost_records.contains(&r.name),
        Item::Fn(f) => !f.is_ghost && !erased_ghost_fns.contains(&f.name),
        _ => true,
    });
    if !ctx.ghost_fields.is_empty() || !ctx.ghost_records.is_empty() {
        for item in &mut final_items {
            if let Item::Record(r) = item {
                if r.fields
                    .iter()
                    .any(|f| f.is_ghost || is_ghost_ty_in_pass5(&f.ty))
                {
                    r.fields
                        .retain(|f| !f.is_ghost && !is_ghost_ty_in_pass5(&f.ty));
                    r.where_clauses.retain(|w| {
                        !taut_syntax::expr_references_ghost_field(
                            w,
                            &ctx.ghost_fields,
                            Some(&r.name),
                        )
                    });
                }
            }
        }
    }

    // Normalize variadic parameters (`...xs T` -> `xs List[T]`) on all lowered functions so
    // Cranelift JIT, LLVM AOT, and Wasm treat variadics as standard Perceus `List[T]` params.
    for item in &mut final_items {
        if let Item::Fn(f) = item {
            for p in &mut f.params {
                if p.is_variadic {
                    p.ty = p.effective_type();
                    p.is_variadic = false;
                }
            }
        }
    }

    // Lower verified `@ffi.repr(<IntTy>)` unit-only enums to their exact integer discriminants
    // so JIT, LLVM AOT, and Wasm get zero-alloc scalar ops, compact 1B/2B/4B/8B flat POD lists,
    // and direct `switch i64` jump tables.
    taut_syntax::layout::lower_repr_int_enum_items(&mut final_items);

    if !ctx.lowering_errors.is_empty() {
        return Err(ctx.lowering_errors.join("\n"));
    }

    Ok(PreparedProgram {
        program: Program {
            items: final_items,
            source_files: expanded.source_files,
            file_packages: expanded.file_packages,
            file_pkg_roots: expanded.file_pkg_roots,
            test_file_ids: expanded.test_file_ids,
            file_visibility: expanded.file_visibility,
            build_config: expanded.build_config,
            comptime_items: expanded.comptime_items,
            comptime_diagnostics: expanded.comptime_diagnostics,
            comptime_artifacts: expanded.comptime_artifacts,
            node_provenance: Default::default(),
            target_cfg: expanded.target_cfg,
            target_filtered_files: expanded.target_filtered_files,
            embedded_assets: expanded.embedded_assets,
            embedded_dir_consts: expanded.embedded_dir_consts,
        },
        vtables,
        dyn_interfaces: ctx.dyn_interfaces,
        drop_impls,
        c_callbacks: ctx.c_callbacks,
    })
}

/// Scans a lowered `Program` after Pass 4.4 for any surviving zero-arg `.raw()` field-method call
/// (`DEF-58` post-pass invariant check). Every valid `@distinct` `.raw()` is erased to its receiver,
/// every bitfield `.raw()` is lowered to a backing cast, and every user `impl T { fn raw(self) }`
/// is mangled to a direct function call; therefore any surviving `Field { field: "raw" }` call is
/// a lowering bug.
pub fn find_lingering_distinct_raw_calls(
    program: &Program,
    distinct_raw_nodes: &BTreeSet<NodeId>,
) -> Vec<(String, Span)> {
    find_lingering_distinct_raw_calls_in_items(
        &program.items,
        distinct_raw_nodes,
        distinct_raw_nodes.is_empty(),
    )
}

fn find_lingering_distinct_raw_calls_in_items(
    items: &[Item],
    distinct_raw_nodes: &BTreeSet<NodeId>,
    check_unverified: bool,
) -> Vec<(String, Span)> {
    struct DistinctRawFinder<'a> {
        owner: &'a str,
        distinct_raw_nodes: &'a BTreeSet<NodeId>,
        check_unverified: bool,
        out: Vec<(String, Span)>,
    }
    impl<'ast> AstVisitor<'ast> for DistinctRawFinder<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if let ExprKind::Call { callee, args } = &expr.kind
                && args.is_empty()
                && matches!(&callee.kind, ExprKind::Field { field, .. } if field == "raw")
                && (self.distinct_raw_nodes.contains(&expr.id)
                    || (self.check_unverified
                        && (!expr.id.is_valid() || self.distinct_raw_nodes.is_empty())))
            {
                self.out.push((self.owner.to_string(), expr.span));
            }
            walk_expr(self, expr);
        }
    }
    let mut finder = DistinctRawFinder {
        owner: "",
        distinct_raw_nodes,
        check_unverified,
        out: Vec::new(),
    };
    for item in items {
        match item {
            Item::Fn(f) => {
                finder.owner = &f.name;
                finder.visit_block(&f.body);
            }
            Item::Const(c) => {
                finder.owner = &c.name;
                finder.visit_expr(&c.value);
            }
            _ => {}
        }
    }
    finder.out
}

fn item_contains_bytestr(item: &Item) -> bool {
    struct ByteStrFinder(bool);
    impl<'ast> AstVisitor<'ast> for ByteStrFinder {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            if matches!(expr.kind, ExprKind::ByteStr(_)) {
                self.0 = true;
                return;
            }
            walk_expr(self, expr);
        }
    }
    let mut finder = ByteStrFinder(false);
    match item {
        Item::Fn(f) => finder.visit_block(&f.body),
        Item::Impl(imp) => {
            for m in &imp.methods {
                finder.visit_block(&m.body);
                if finder.0 {
                    break;
                }
            }
        }
        Item::Const(c) => finder.visit_expr(&c.value),
        _ => {}
    }
    finder.0
}

/// Returns `true` iff `f` (`impl Eq for E { fn eq(self, other E) Bool }`) is canonical bijective
/// unit-enum equality (either synthesized by `@derive(Eq)` or an equivalent two-`match` bijection
/// over all unit variants of `edecl`). Custom non-injective `impl Eq` implementations return `false`.
fn is_canonical_unit_enum_eq(f: &FnDecl, edecl: &EnumDecl) -> bool {
    if !edecl.type_params.is_empty()
        || edecl.variants.is_empty()
        || !edecl.variants.iter().all(|v| v.fields.is_empty())
    {
        return false;
    }
    if f.params.len() != 2 || f.params[0].is_inout || f.params[1].is_inout {
        return false;
    }
    let p0 = f.params[0].name.as_str();
    let p1 = f.params[1].name.as_str();
    let valid_variants: BTreeSet<&str> = edecl.variants.iter().map(|v| v.name.as_str()).collect();
    let eval_int = |e: &Expr| -> Option<i64> {
        match &e.kind {
            ExprKind::Int(k) => Some(*k),
            ExprKind::Unary {
                op: UnOp::Neg,
                expr,
            } => match &expr.kind {
                ExprKind::Int(k) => k.checked_neg(),
                _ => None,
            },
            _ => None,
        }
    };
    let extract_bijection = |arms: &[MatchArm]| -> Option<BTreeMap<String, i64>> {
        let mut map: BTreeMap<String, i64> = BTreeMap::new();
        let mut vals: BTreeSet<i64> = BTreeSet::new();
        for arm in arms {
            if arm.guard.is_some() || arm.patterns.len() != 1 {
                return None;
            }
            let Pattern::Variant {
                name,
                binding: None,
                ..
            } = &arm.patterns[0]
            else {
                return None;
            };
            let vleaf = name.rsplit('.').next().unwrap_or(name.as_str());
            if !valid_variants.contains(vleaf) {
                return None;
            }
            let c = eval_int(&arm.body)?;
            if map.insert(vleaf.to_string(), c).is_some() || !vals.insert(c) {
                return None;
            }
        }
        if map.len() == valid_variants.len() {
            Some(map)
        } else {
            None
        }
    };
    if f.body.stmts.len() == 2
        && let Stmt::Let {
            name: a_name,
            value: a_val,
            ..
        } = &f.body.stmts[0]
        && let Stmt::Let {
            name: b_name,
            value: b_val,
            ..
        } = &f.body.stmts[1]
        && let ExprKind::Match {
            scrutinee: sa,
            arms: arms_a,
        } = &a_val.kind
        && let ExprKind::Match {
            scrutinee: sb,
            arms: arms_b,
        } = &b_val.kind
        && let ExprKind::Ident(san) = &sa.kind
        && let ExprKind::Ident(sbn) = &sb.kind
        && ((san == p0 && sbn == p1) || (san == p1 && sbn == p0))
        && let Some(tail) = f.body.tail.as_deref()
        && let ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } = &tail.kind
        && let ExprKind::Ident(ln) = &left.kind
        && let ExprKind::Ident(rn) = &right.kind
        && ((ln == a_name && rn == b_name) || (ln == b_name && rn == a_name))
        && let Some(map_a) = extract_bijection(arms_a)
        && let Some(map_b) = extract_bijection(arms_b)
    {
        return map_a == map_b;
    }
    false
}
