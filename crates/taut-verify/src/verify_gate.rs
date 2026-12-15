//! `D-72` Anti-Capability-Theatre Enforcement (`E0823` & `E0763`):
//!
//! 1. **Anti-Mint-and-Consume `@linear` Theatre (`E0823`, `verify_gate_linear.rs`)**:
//!    - Prevents non-`@verify.gate`, non-`@test` functions from bypassing cross-phase typestate
//!      enforcement by directly constructing a `@linear record` literal (`Tok { ... }`) and consuming
//!      it inside the same function without crossing a return/parameter boundary.
//!    - Enforces gate-governed `@linear` exclusivity (`DEF-131`): once any `@verify.gate` function
//!      mints `@linear record T`, bare `T { ... }` literals are forbidden in non-`@verify.gate`
//!      functions/methods unless they consume a prerequisite `@linear` parameter.
//!    - Enforces N-hop interprocedural detection (`DEF-131`) of unauthenticated non-`@verify.gate`
//!      minting helpers called and consumed within the same non-gate function.
//!
//! 2. **`@verify.gate` & `@verify.requires_gate(...)` CFG Dominance (`E0763`)**:
//!    Statically verifies via a sound forward must-dominate dataflow pass that every reachable
//!    non-test production path reaching a call to a `@verify.requires_gate(G)` sink is dominated
//!    by a verified **positive-outcome** call to `@verify.gate` function `G`:
//!    - `Bool` (`true` default, or explicit `@verify.gate(ok = false)`),
//!    - `Result[T, E]` (`Ok` / `?` / `.is_ok()` / `!.is_err()`),
//!    - `Option[T]` (`Some` / `?` / `.is_some()` / `!.is_none()` / `!= None`),
//!    - `@linear` capability record return (cannot be silently discarded under `E0821`),
//!    - Custom `enum` / `@ffi.repr` enum with explicit `@verify.gate(ok = VariantName)` (or `Enum.Variant`),
//!    - Integer scalar with explicit `@verify.gate(ok = N | ok_eq = N | ok_ne = N | ok_ge = N | ok_gt = N)`.
//!    Any other `@verify.gate` return type without explicit polarity fails closed with `E0763` (`DEF-130`).

use crate::checker::{Diagnostic, ProofRecord, ProofTier};
use crate::verify_gate_linear::{
    LinearTheatreChecker, collect_gate_minted_linear_types, collect_unauth_mint_helpers,
    fn_has_linear_param, block_mints_any_linear,
};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Result of running the `D-72` anti-theatre and gate dominance audit over a program.
#[derive(Debug, Default)]
pub struct D72AuditReport {
    pub diagnostics: Vec<Diagnostic>,
    pub proofs: Vec<ProofRecord>,
}

/// Strip package mangling prefix (`__p12__foo` -> `foo`).
pub(crate) fn strip_pkg_prefix(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("__p")
        && let Some(idx) = rest.find("__")
        && rest[..idx].chars().all(|c| c.is_ascii_digit())
    {
        return &rest[idx + 2..];
    }
    name
}

/// Strip module qualifier AND package mangling prefix (`std.core.__p2__Option` -> `Option`).
pub(crate) fn short_type_stem(name: &str) -> &str {
    let last = name.rsplit('.').next().unwrap_or(name);
    strip_pkg_prefix(last)
}

/// Strip method mangling prefix (`__m__Type__method` -> `Type.method`) for diagnostics.
pub(crate) fn pretty_fn_name(canon: &str) -> String {
    let s = strip_pkg_prefix(canon);
    if let Some(rest) = s.strip_prefix("__m__")
        && let Some((ty, meth)) = rest.split_once("__")
    {
        return format!("{}.{}", strip_pkg_prefix(ty), meth);
    }
    s.to_string()
}

fn is_std_file(program: &Program, fid: u32) -> bool {
    program
        .source_files
        .get(fid as usize)
        .map(|p| {
            p.starts_with("std/")
                || p.starts_with("std\\")
                || p.contains("/std/")
                || p.contains("\\std\\")
                || p.starts_with("<virtual:std.")
        })
        .unwrap_or(false)
}

pub(crate) fn impl_target_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, .. } => name.clone(),
        _ => ty.display_name(),
    }
}

fn has_attr(attrs: &[Attr], canon: &str) -> bool {
    attrs.iter().any(|a| a.name == canon)
}

fn is_test_or_bench_fn(f: &FnDecl) -> bool {
    f.is_test || has_attr(&f.attrs, "test") || has_attr(&f.attrs, "bench")
}

fn is_entrypoint_fn(f: &FnDecl) -> bool {
    strip_pkg_prefix(&f.name) == "main"
        || has_attr(&f.attrs, "ffi.export")
        || has_attr(&f.attrs, "codegen.used")
        || has_attr(&f.attrs, "gpu.kernel")
}

fn is_int_scalar_name(name: &str) -> bool {
    matches!(
        short_type_stem(name),
        "Int"
            | "Int8"
            | "Int16"
            | "Int32"
            | "Int64"
            | "ISize"
            | "UInt8"
            | "UInt16"
            | "UInt32"
            | "UInt64"
            | "USize"
            | "Byte"
            | "CInt"
            | "CUInt"
            | "CSize"
            | "CChar"
    )
}

pub(crate) fn flatten_dotted_expr(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Str(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let pfx = flatten_dotted_expr(target)?;
            Some(format!("{}.{}", pfx, field))
        }
        _ => None,
    }
}

fn parse_int_lit_expr(expr: &Expr) -> Option<i64> {
    match &expr.kind {
        ExprKind::Int(v) => Some(*v),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => {
            if let ExprKind::Int(v) = inner.kind {
                v.checked_neg()
            } else {
                None
            }
        }
        ExprKind::Cast { expr: inner, .. } => parse_int_lit_expr(inner),
        _ => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum GateReturnKind {
    Bool(bool),
    Result,
    Option,
    LinearMint,
    EnumVariant {
        enum_name: String,
        variant_short: String,
    },
    IntEq(i64),
    IntNe(i64),
    IntGe(i64),
    /// Return type has no checkable pass/fail outcome (fails closed `E0763` if used as a gate).
    Unchecked(String),
}

#[derive(Debug, Clone)]
enum BaseRetShape {
    Unit,
    Bool,
    Result,
    Option,
    LinearRecord,
    CustomEnum(String),
    IntScalar(String),
    Other(String),
}

#[derive(Debug, Clone)]
pub(crate) struct FnMeta {
    pub(crate) pkg_id: u32,
    pub(crate) is_pub: bool,
    pub(crate) is_gate: bool,
    pub(crate) is_borrow_fn: bool,
    pub(crate) is_entrypoint: bool,
    pub(crate) is_test: bool,
    pub(crate) is_std: bool,
    pub(crate) has_self: bool,
    pub(crate) self_is_inout: bool,
    pub(crate) has_linear_param: bool,
    pub(crate) mints_linear_in_body: bool,
    pub(crate) gate_attr_span: Option<Span>,
    pub(crate) gate_attr_had_error: bool,
    pub(crate) param_is_inout: Vec<bool>,
    pub(crate) ret_kind: GateReturnKind,
}

pub(crate) struct ProgramRegistry {
    pub(crate) fns: BTreeMap<String, FnMeta>,
    by_pkg_short: BTreeMap<(u32, String), String>,
    by_short: BTreeMap<String, Vec<String>>,
    pub(crate) by_type_method: BTreeMap<(String, String), String>,
    pub(crate) linear_records: BTreeSet<String>,
    pub(crate) type_aliases: BTreeMap<String, TypeExpr>,
    /// Canonical & short enum name -> ordered variant short names.
    pub(crate) enums: BTreeMap<String, Vec<String>>,
    enum_variants: BTreeSet<String>,
    /// Canonical fn name -> required canonical gate fn names + attribute span.
    pub(crate) required_gates: BTreeMap<String, Vec<(String, Span)>>,
    /// Trait (`Item::Interface`) supertrait names (canonical & short stem).
    pub(crate) trait_supertraits: BTreeMap<String, Vec<String>>,
    /// `(trait_name, method_name)` -> required canonical gate fn names + attribute span.
    pub(crate) trait_method_gates: BTreeMap<(String, String), Vec<(String, Span)>>,
    /// Concrete type name -> implemented trait names (`impl Trait for Type`).
    pub(crate) type_impl_traits: BTreeMap<String, Vec<String>>,
    /// `(pkg_id, short_linear_record_name)` -> `@verify.gate` function names that construct `T { ... }`.
    pub(crate) gate_minted_linear_types: BTreeMap<(u32, String), BTreeSet<String>>,
    /// Unauthenticated non-`@verify.gate` minting helper canon fn -> `(linear_ty, mint_span)`.
    pub(crate) unauth_mint_helpers: BTreeMap<String, (String, Span)>,
}

impl ProgramRegistry {
    fn build(program: &Program, hir: &VerifiedHir, diags: &mut Vec<Diagnostic>) -> Self {
        let mut reg = Self {
            fns: BTreeMap::new(),
            by_pkg_short: BTreeMap::new(),
            by_short: BTreeMap::new(),
            by_type_method: BTreeMap::new(),
            linear_records: BTreeSet::new(),
            type_aliases: BTreeMap::new(),
            enums: BTreeMap::new(),
            enum_variants: BTreeSet::new(),
            required_gates: BTreeMap::new(),
            trait_supertraits: BTreeMap::new(),
            trait_method_gates: BTreeMap::new(),
            type_impl_traits: BTreeMap::new(),
            gate_minted_linear_types: BTreeMap::new(),
            unauth_mint_helpers: BTreeMap::new(),
        };

        // Builtin enum variant constructors.
        for v in [
            "Some",
            "None",
            "Ok",
            "Err",
            "Option.Some",
            "Option.None",
            "Result.Ok",
            "Result.Err",
        ] {
            reg.enum_variants.insert(v.to_string());
        }

        for item in &program.items {
            match item {
                Item::Record(r) if r.is_linear => {
                    reg.linear_records.insert(r.name.clone());
                    reg.linear_records
                        .insert(short_type_stem(&r.name).to_string());
                }
                Item::TypeAlias(ta) => {
                    reg.type_aliases.insert(ta.name.clone(), ta.base.clone());
                    let short = short_type_stem(&ta.name).to_string();
                    reg.type_aliases.entry(short).or_insert_with(|| ta.base.clone());
                }
                Item::Enum(e) => {
                    let eshort = short_type_stem(&e.name).to_string();
                    let vnames: Vec<String> = e.variants.iter().map(|v| v.name.clone()).collect();
                    reg.enums.insert(e.name.clone(), vnames.clone());
                    reg.enums.entry(eshort.clone()).or_insert(vnames);
                    for v in &e.variants {
                        reg.enum_variants.insert(v.name.clone());
                        reg.enum_variants.insert(format!("{}.{}", e.name, v.name));
                        reg.enum_variants.insert(format!("{}.{}", eshort, v.name));
                    }
                }
                _ => {}
            }
        }

        // First pass: register all functions and methods (validating `@verify.gate(...)` polarity).
        for item in &program.items {
            match item {
                Item::Fn(f) => {
                    let pkg_id = program
                        .file_packages
                        .get(f.span.file_id as usize)
                        .copied()
                        .unwrap_or(0);
                    reg.register_fn(program, f, &f.name, None, pkg_id, diags);
                }
                Item::Impl(imp) => {
                    let pkg_id = program
                        .file_packages
                        .get(imp.span.file_id as usize)
                        .copied()
                        .unwrap_or(0);
                    let target_name = impl_target_name(&imp.target_ty);
                    let target_short = short_type_stem(&target_name).to_string();
                    for m in &imp.methods {
                        let canon = format!("__m__{}__{}", target_name, m.name);
                        reg.register_fn(program, m, &canon, Some(&target_name), pkg_id, diags);
                        reg.by_type_method
                            .insert((target_name.clone(), m.name.clone()), canon.clone());
                        reg.by_type_method
                            .entry((target_short.clone(), m.name.clone()))
                            .or_insert(canon);
                    }
                }
                _ => {}
            }
        }

        // Second pass: resolve and validate `@verify.requires_gate(...)` declarations
        // on functions, `impl` methods, and `trait` (`Item::Interface`) methods.
        let mut referenced_gates: BTreeSet<String> = BTreeSet::new();
        crate::verify_gate_trait::validate_gate_only_raw_decls(program, diags);
        crate::verify_gate_trait::register_trait_method_gates(
            program,
            &mut reg,
            &mut referenced_gates,
            diags,
        );
        for item in &program.items {
            match item {
                Item::Fn(f) => {
                    let pkg_id = program
                        .file_packages
                        .get(f.span.file_id as usize)
                        .copied()
                        .unwrap_or(0);
                    reg.collect_requires_gate(f, &f.name, pkg_id, &mut referenced_gates, diags);
                }
                Item::Impl(imp) => {
                    let pkg_id = program
                        .file_packages
                        .get(imp.span.file_id as usize)
                        .copied()
                        .unwrap_or(0);
                    let target_name = impl_target_name(&imp.target_ty);
                    for m in &imp.methods {
                        let canon = format!("__m__{}__{}", target_name, m.name);
                        reg.collect_requires_gate(m, &canon, pkg_id, &mut referenced_gates, diags);
                    }
                }
                _ => {}
            }
        }
        crate::verify_gate_trait::check_trait_impl_gate_liskov(program, &mut reg, diags);

        // Fail closed on standalone `@verify.gate` declarations that return an unchecked type
        // (e.g. `Int`, custom `enum`, `Unit`, non-`@linear` record) without explicit polarity
        // AND do not act as an audited `@linear` minting boundary.
        for (canon, meta) in &reg.fns {
            if !meta.is_gate || meta.is_test || meta.is_std || meta.gate_attr_had_error {
                continue;
            }
            if let GateReturnKind::Unchecked(ret_desc) = &meta.ret_kind
                && !meta.mints_linear_in_body
                && !referenced_gates.contains(canon)
            {
                let span = meta.gate_attr_span.unwrap_or_default();
                diags.push(reg.make_unchecked_gate_diag(canon, ret_desc, span, None));
            }
        }

        // Third pass (`DEF-131`): collect gate-governed `@linear` types & unauthenticated
        // non-gate minting helpers for interprocedural `E0823` enforcement.
        collect_gate_minted_linear_types(program, &mut reg);
        collect_unauth_mint_helpers(program, hir, &mut reg);

        reg
    }

    pub(crate) fn resolve_alias_chain_pub(&self, ty: &TypeExpr) -> TypeExpr {
        self.resolve_alias_chain(ty)
    }

    fn resolve_alias_chain(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = &cur
                && args.is_empty()
            {
                let stem = short_type_stem(name);
                if matches!(stem, "Bool" | "Result" | "Option") || is_int_scalar_name(stem) {
                    break;
                }
                if self.is_linear_record(name) || self.enums.contains_key(name) || self.enums.contains_key(stem) {
                    break;
                }
                if let Some(next) = self.type_aliases.get(name).or_else(|| self.type_aliases.get(stem)) {
                    cur = next.clone();
                    continue;
                }
            }
            break;
        }
        cur
    }

    fn classify_base_ret(&self, ret_ty: &Option<TypeExpr>) -> BaseRetShape {
        let Some(rt) = ret_ty else {
            return BaseRetShape::Unit;
        };
        let resolved = self.resolve_alias_chain(rt);
        match &resolved {
            TypeExpr::Named { name, .. } => {
                let stem = short_type_stem(name);
                match stem {
                    "Unit" => BaseRetShape::Unit,
                    "Bool" => BaseRetShape::Bool,
                    "Result" => BaseRetShape::Result,
                    "Option" => BaseRetShape::Option,
                    _ if self.is_linear_record(name) => BaseRetShape::LinearRecord,
                    _ if self.enums.contains_key(name) => BaseRetShape::CustomEnum(name.clone()),
                    _ if self.enums.contains_key(stem) => BaseRetShape::CustomEnum(stem.to_string()),
                    _ if is_int_scalar_name(stem) => BaseRetShape::IntScalar(stem.to_string()),
                    _ => BaseRetShape::Other(resolved.display_name()),
                }
            }
            _ => BaseRetShape::Other(resolved.display_name()),
        }
    }

    fn make_unchecked_gate_diag(
        &self,
        gate_canon: &str,
        ret_desc: &str,
        span: Span,
        sink_ctx: Option<&str>,
    ) -> Diagnostic {
        let gpretty = pretty_fn_name(gate_canon);
        let msg = if let Some(sink) = sink_ctx {
            format!(
                "`@verify.requires_gate({})` on `{}` references gate `{}` returning `{}` without a statically checkable pass/fail outcome",
                gpretty,
                pretty_fn_name(sink),
                gpretty,
                ret_desc
            )
        } else {
            format!(
                "`@verify.gate` function `{}` returns `{}` without a statically checkable positive-outcome polarity",
                gpretty, ret_desc
            )
        };
        let hint = if let Some(vars) = self.enums.get(ret_desc).or_else(|| self.enums.get(short_type_stem(ret_desc))) {
            format!(
                "specify `@verify.gate(ok = <Variant>)` (valid variants of `{}`: {}), or return `Bool` / `Result[T, E]` / `Option[T]`",
                short_type_stem(ret_desc),
                vars.join(", ")
            )
        } else if is_int_scalar_name(ret_desc) {
            "specify an explicit integer polarity such as `@verify.gate(ok = 0)`, `@verify.gate(ok_eq = 0)`, `@verify.gate(ok_ne = 0)`, `@verify.gate(ok_ge = 1)`, or return `Bool` / `Result[T, E]` / `Option[T]`".into()
        } else {
            "return `Bool`, `Result[T, E]`, `Option[T]`, a `@linear` capability record, or an integer/enum with `@verify.gate(ok = ...)`".into()
        };
        Diagnostic {
            code: "E0763".into(),
            message: msg,
            span,
            notes: vec![hint],
            counterexample: BTreeMap::new(),
        }
    }

    fn parse_gate_attr(
        &self,
        attr: &Attr,
        canon: &str,
        base: &BaseRetShape,
        diags: &mut Vec<Diagnostic>,
    ) -> (GateReturnKind, bool) {
        if attr.args.is_empty() {
            let kind = match base {
                BaseRetShape::Bool => GateReturnKind::Bool(true),
                BaseRetShape::Result => GateReturnKind::Result,
                BaseRetShape::Option => GateReturnKind::Option,
                BaseRetShape::LinearRecord => GateReturnKind::LinearMint,
                BaseRetShape::CustomEnum(en) => GateReturnKind::Unchecked(en.clone()),
                BaseRetShape::IntScalar(ty) => GateReturnKind::Unchecked(ty.clone()),
                BaseRetShape::Unit => GateReturnKind::Unchecked("Unit".into()),
                BaseRetShape::Other(ty) => GateReturnKind::Unchecked(ty.clone()),
            };
            return (kind, false);
        }
        if attr.args.len() > 1 {
            diags.push(Diagnostic {
                code: "E0763".into(),
                message: format!(
                    "`@verify.gate` on `{}` accepts at most one positive-outcome polarity argument",
                    pretty_fn_name(canon)
                ),
                span: attr.span,
                notes: vec![
                    "use `@verify.gate(ok = VariantName)` for enums or `@verify.gate(ok = N)` / `ok_eq = N` / `ok_ne = N` / `ok_ge = N` / `ok_gt = N` for integers".into(),
                ],
                counterexample: BTreeMap::new(),
            });
            return (GateReturnKind::Unchecked("invalid".into()), true);
        }
        let arg = &attr.args[0];
        let Some(key) = arg.key.as_deref() else {
            diags.push(Diagnostic {
                code: "E0763".into(),
                message: format!(
                    "`@verify.gate` on `{}` requires a named polarity argument (`ok = ...`, `ok_eq = ...`, `ok_ne = ...`, `ok_ge = ...`, or `ok_gt = ...`)",
                    pretty_fn_name(canon)
                ),
                span: arg.value.span,
                notes: vec!["example: `@verify.gate(ok = Allowed)` or `@verify.gate(ok_eq = 0)`".into()],
                counterexample: BTreeMap::new(),
            });
            return (GateReturnKind::Unchecked("invalid".into()), true);
        };
        match (key, base) {
            ("ok", BaseRetShape::Bool) => {
                if let ExprKind::Bool(b) = arg.value.kind {
                    (GateReturnKind::Bool(b), false)
                } else {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "`@verify.gate(ok = ...)` on `Bool` gate `{}` requires a boolean literal (`true` or `false`)",
                            pretty_fn_name(canon)
                        ),
                        span: arg.value.span,
                        notes: vec!["write `@verify.gate` (defaults to `true`) or `@verify.gate(ok = false)`".into()],
                        counterexample: BTreeMap::new(),
                    });
                    (GateReturnKind::Unchecked("Bool".into()), true)
                }
            }
            ("ok", BaseRetShape::CustomEnum(ename)) => {
                let Some(raw) = flatten_dotted_expr(&arg.value) else {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "`@verify.gate(ok = ...)` on enum gate `{}` must name a variant of `{}`",
                            pretty_fn_name(canon),
                            short_type_stem(ename)
                        ),
                        span: arg.value.span,
                        notes: vec!["example: `@verify.gate(ok = Allowed)` or `@verify.gate(ok = AuthDecision.Allowed)`".into()],
                        counterexample: BTreeMap::new(),
                    });
                    return (GateReturnKind::Unchecked(ename.clone()), true);
                };
                let (qual_enum, var_short) = match raw.rsplit_once('.') {
                    Some((q, v)) => (Some(q), v.to_string()),
                    None => (None, raw.clone()),
                };
                if let Some(qe) = qual_enum
                    && short_type_stem(qe) != short_type_stem(ename)
                {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "`@verify.gate(ok = {})` on `{}` references enum `{}`, but gate returns `{}`",
                            raw,
                            pretty_fn_name(canon),
                            qe,
                            short_type_stem(ename)
                        ),
                        span: arg.value.span,
                        notes: vec![format!(
                            "use a variant of `{}`",
                            short_type_stem(ename)
                        )],
                        counterexample: BTreeMap::new(),
                    });
                    return (GateReturnKind::Unchecked(ename.clone()), true);
                }
                let valid_variants = self
                    .enums
                    .get(ename)
                    .or_else(|| self.enums.get(short_type_stem(ename)))
                    .cloned()
                    .unwrap_or_default();
                if !valid_variants.iter().any(|v| v == &var_short) {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "`@verify.gate(ok = {})` on `{}` references unknown variant `{}` of enum `{}`",
                            raw,
                            pretty_fn_name(canon),
                            var_short,
                            short_type_stem(ename)
                        ),
                        span: arg.value.span,
                        notes: vec![format!(
                            "valid variants of `{}`: {}",
                            short_type_stem(ename),
                            valid_variants.join(", ")
                        )],
                        counterexample: BTreeMap::new(),
                    });
                    return (GateReturnKind::Unchecked(ename.clone()), true);
                }
                (
                    GateReturnKind::EnumVariant {
                        enum_name: ename.clone(),
                        variant_short: var_short,
                    },
                    false,
                )
            }
            ("ok" | "ok_eq" | "ok_ne" | "ok_ge" | "ok_gt", BaseRetShape::IntScalar(ty)) => {
                let Some(n) = parse_int_lit_expr(&arg.value) else {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "`@verify.gate({} = ...)` on integer gate `{}` requires an integer literal",
                            key,
                            pretty_fn_name(canon)
                        ),
                        span: arg.value.span,
                        notes: vec!["example: `@verify.gate(ok_eq = 0)` or `@verify.gate(ok_ge = 1)`".into()],
                        counterexample: BTreeMap::new(),
                    });
                    return (GateReturnKind::Unchecked(ty.clone()), true);
                };
                let kind = match key {
                    "ok" | "ok_eq" => GateReturnKind::IntEq(n),
                    "ok_ne" => GateReturnKind::IntNe(n),
                    "ok_ge" => GateReturnKind::IntGe(n),
                    "ok_gt" => {
                        if let Some(ge) = n.checked_add(1) {
                            GateReturnKind::IntGe(ge)
                        } else {
                            diags.push(Diagnostic {
                                code: "E0763".into(),
                                message: format!(
                                    "`@verify.gate(ok_gt = {})` overflows `i64` on `{}`",
                                    n,
                                    pretty_fn_name(canon)
                                ),
                                span: arg.value.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                            return (GateReturnKind::Unchecked(ty.clone()), true);
                        }
                    }
                    _ => unreachable!(),
                };
                (kind, false)
            }
            _ => {
                diags.push(Diagnostic {
                    code: "E0763".into(),
                    message: format!(
                        "unsupported `@verify.gate({} = ...)` polarity for `{}`",
                        key,
                        pretty_fn_name(canon)
                    ),
                    span: attr.span,
                    notes: vec![
                        "valid forms: bare `@verify.gate` for `Bool`/`Result`/`Option`/`@linear`, `@verify.gate(ok = VariantName)` for custom enums, or `@verify.gate(ok|ok_eq|ok_ne|ok_ge|ok_gt = <Int>)` for integers".into(),
                    ],
                    counterexample: BTreeMap::new(),
                });
                (GateReturnKind::Unchecked("invalid".into()), true)
            }
        }
    }

    fn register_fn(
        &mut self,
        program: &Program,
        f: &FnDecl,
        canon: &str,
        owner_ty: Option<&str>,
        pkg_id: u32,
        diags: &mut Vec<Diagnostic>,
    ) {
        let base_ret = self.classify_base_ret(&f.ret_ty);
        let mut is_gate = false;
        let mut gate_attr_span = None;
        let mut gate_attr_had_error = false;
        let mut ret_kind = match &base_ret {
            BaseRetShape::Bool => GateReturnKind::Bool(true),
            BaseRetShape::Result => GateReturnKind::Result,
            BaseRetShape::Option => GateReturnKind::Option,
            BaseRetShape::LinearRecord => GateReturnKind::LinearMint,
            BaseRetShape::CustomEnum(en) => GateReturnKind::Unchecked(en.clone()),
            BaseRetShape::IntScalar(ty) => GateReturnKind::Unchecked(ty.clone()),
            BaseRetShape::Unit => GateReturnKind::Unchecked("Unit".into()),
            BaseRetShape::Other(ty) => GateReturnKind::Unchecked(ty.clone()),
        };
        for a in &f.attrs {
            if a.name == "verify.gate" {
                is_gate = true;
                gate_attr_span = Some(a.span);
                let (k, had_err) = self.parse_gate_attr(a, canon, &base_ret, diags);
                ret_kind = k;
                gate_attr_had_error |= had_err;
            }
        }

        let has_self = f.params.first().is_some_and(|p| p.name == "self");
        let self_is_inout = has_self && f.params[0].is_inout;
        let param_is_inout: Vec<bool> = f.params.iter().map(|p| p.is_inout).collect();
        let has_linear_param = fn_has_linear_param(f, owner_ty, self);
        let mints_linear_in_body = block_mints_any_linear(&f.body, self);
        let meta = FnMeta {
            pkg_id,
            is_pub: f.is_pub,
            is_gate,
            is_borrow_fn: has_attr(&f.attrs, "mem.borrow"),
            is_entrypoint: owner_ty.is_none() && is_entrypoint_fn(f),
            is_test: is_test_or_bench_fn(f),
            is_std: is_std_file(program, f.span.file_id),
            has_self,
            self_is_inout,
            has_linear_param,
            mints_linear_in_body,
            gate_attr_span,
            gate_attr_had_error,
            param_is_inout,
            ret_kind,
        };
        self.fns.insert(canon.to_string(), meta);
        if owner_ty.is_none() {
            let short = strip_pkg_prefix(canon).to_string();
            self.by_pkg_short
                .insert((pkg_id, short.clone()), canon.to_string());
            self.by_short
                .entry(short)
                .or_default()
                .push(canon.to_string());
        }
    }

    fn resolve_fn_ref(&self, raw: &str, caller_pkg: u32) -> Option<String> {
        if self.fns.contains_key(raw) {
            return Some(raw.to_string());
        }
        if let Some(canon) = self.by_pkg_short.get(&(caller_pkg, raw.to_string())) {
            return Some(canon.clone());
        }
        if let Some((lhs, rhs)) = raw.rsplit_once('.') {
            let lhs_short = short_type_stem(lhs);
            if let Some(canon) = self
                .by_type_method
                .get(&(lhs.to_string(), rhs.to_string()))
                .or_else(|| {
                    self.by_type_method
                        .get(&(lhs_short.to_string(), rhs.to_string()))
                })
            {
                return Some(canon.clone());
            }
            if let Some(cands) = self.by_short.get(rhs) {
                if let Some(g) = cands
                    .iter()
                    .find(|c| self.fns.get(*c).is_some_and(|m| m.is_gate))
                {
                    return Some(g.clone());
                }
                if cands.len() == 1 {
                    return Some(cands[0].clone());
                }
            }
        }
        let short = strip_pkg_prefix(raw);
        if let Some(cands) = self.by_short.get(short) {
            if let Some(same_pkg) = cands
                .iter()
                .find(|c| self.fns.get(*c).is_some_and(|m| m.pkg_id == caller_pkg))
            {
                return Some(same_pkg.clone());
            }
            if cands.len() == 1 {
                return Some(cands[0].clone());
            }
            if let Some(g) = cands
                .iter()
                .find(|c| self.fns.get(*c).is_some_and(|m| m.is_gate))
            {
                return Some(g.clone());
            }
        }
        None
    }

    pub(crate) fn collect_requires_gate_attrs(
        &self,
        attrs: &[Attr],
        owner_display: &str,
        pkg_id: u32,
        referenced_gates: &mut BTreeSet<String>,
        diags: &mut Vec<Diagnostic>,
    ) -> Vec<(String, Span)> {
        let mut reqs: Vec<(String, Span)> = Vec::new();
        for a in attrs {
            if a.name != "verify.requires_gate" {
                continue;
            }
            if a.args.is_empty() {
                diags.push(Diagnostic {
                    code: "E0763".into(),
                    message: format!(
                        "`@verify.requires_gate` on `{}` requires at least one `@verify.gate` function name",
                        owner_display
                    ),
                    span: a.span,
                    notes: vec!["example: `@verify.requires_gate(check_auth)`".into()],
                    counterexample: BTreeMap::new(),
                });
                continue;
            }
            for arg in &a.args {
                if let Some(k) = &arg.key
                    && k != "gate"
                {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "unknown `@verify.requires_gate` argument `{}` on `{}`",
                            k, owner_display
                        ),
                        span: a.span,
                        notes: vec![
                            "use positional `@verify.requires_gate(gate_fn)` or named `gate = gate_fn`".into(),
                        ],
                        counterexample: BTreeMap::new(),
                    });
                    continue;
                }
                let Some(raw_gate) = flatten_dotted_expr(&arg.value) else {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "`@verify.requires_gate` argument on `{}` must be a function name",
                            owner_display
                        ),
                        span: arg.value.span,
                        notes: vec!["example: `@verify.requires_gate(halt_allowed)`".into()],
                        counterexample: BTreeMap::new(),
                    });
                    continue;
                };
                match self.resolve_fn_ref(&raw_gate, pkg_id) {
                    None => {
                        diags.push(Diagnostic {
                            code: "E0763".into(),
                            message: format!(
                                "`@verify.requires_gate({})` on `{}` references unknown function `{}`",
                                raw_gate, owner_display, raw_gate
                            ),
                            span: arg.value.span,
                            notes: vec![format!(
                                "define `{}` and annotate it with `@verify.gate`",
                                raw_gate
                            )],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    Some(resolved) => {
                        let gmeta = self.fns.get(&resolved).cloned();
                        if !gmeta.as_ref().is_some_and(|m| m.is_gate) {
                            diags.push(Diagnostic {
                                code: "E0763".into(),
                                message: format!(
                                    "`@verify.requires_gate({})` on `{}` references `{}`, which is not annotated with `@verify.gate`",
                                    raw_gate,
                                    owner_display,
                                    pretty_fn_name(&resolved)
                                ),
                                span: arg.value.span,
                                notes: vec![format!(
                                    "add `@verify.gate` to `{}` so it is audited as an authoritative security gate",
                                    pretty_fn_name(&resolved)
                                )],
                                counterexample: BTreeMap::new(),
                            });
                        } else {
                            referenced_gates.insert(resolved.clone());
                            if let Some(m) = &gmeta
                                && let GateReturnKind::Unchecked(ret_desc) = &m.ret_kind
                                && !m.gate_attr_had_error
                            {
                                diags.push(self.make_unchecked_gate_diag(
                                    &resolved,
                                    ret_desc,
                                    arg.value.span,
                                    Some(owner_display),
                                ));
                            }
                            if !reqs.iter().any(|(g, _)| g == &resolved) {
                                reqs.push((resolved, a.span));
                            }
                        }
                    }
                }
            }
        }
        reqs
    }

    fn collect_requires_gate(
        &mut self,
        f: &FnDecl,
        canon: &str,
        pkg_id: u32,
        referenced_gates: &mut BTreeSet<String>,
        diags: &mut Vec<Diagnostic>,
    ) {
        let owner_disp = pretty_fn_name(canon);
        let reqs = self.collect_requires_gate_attrs(
            &f.attrs,
            &owner_disp,
            pkg_id,
            referenced_gates,
            diags,
        );
        if !reqs.is_empty() {
            if self.fns.get(canon).is_some_and(|m| m.is_entrypoint) {
                for (g, gspan) in &reqs {
                    diags.push(Diagnostic {
                        code: "E0763".into(),
                        message: format!(
                            "entrypoint `{}` cannot defer `@verify.requires_gate({})` to external callers",
                            owner_disp,
                            pretty_fn_name(g)
                        ),
                        span: *gspan,
                        notes: vec![format!(
                            "call `@verify.gate` function `{}` directly inside `{}` before invoking any gated sink",
                            pretty_fn_name(g),
                            owner_disp
                        )],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            self.required_gates.insert(canon.to_string(), reqs);
        }
    }

    pub(crate) fn resolve_call_target(
        &self,
        call_expr: &Expr,
        callee: &Expr,
        hir: &VerifiedHir,
        caller_pkg: u32,
    ) -> Option<String> {
        if let Some(mc) = hir.method_calls.get(&call_expr.id) {
            if let Some(sym) = &mc.resolved_sym {
                if self.fns.contains_key(sym) {
                    return Some(sym.clone());
                }
                let base_sym = sym.split("__ov__").next().unwrap_or(sym);
                if self.fns.contains_key(base_sym) {
                    return Some(base_sym.to_string());
                }
            }
            if let TypeExpr::Named { name: rty, .. } = &mc.receiver_ty {
                let rshort = short_type_stem(rty);
                if let Some(canon) = self
                    .by_type_method
                    .get(&(rty.clone(), mc.method_name.clone()))
                    .or_else(|| {
                        self.by_type_method
                            .get(&(rshort.to_string(), mc.method_name.clone()))
                    })
                {
                    return Some(canon.clone());
                }
            }
        }
        if let Some(gc) = hir.generic_calls.get(&call_expr.id)
            && self.fns.contains_key(&gc.callee_name)
        {
            return Some(gc.callee_name.clone());
        }
        let target = match &callee.kind {
            ExprKind::GenericInst { expr, .. } => expr.as_ref(),
            _ => callee,
        };
        if let Some(dotted) = flatten_dotted_expr(target)
            && let Some(canon) = self.resolve_fn_ref(&dotted, caller_pkg)
        {
            return Some(canon);
        }
        None
    }

    pub(crate) fn is_linear_record(&self, name: &str) -> bool {
        self.linear_records.contains(name) || self.linear_records.contains(short_type_stem(name))
    }

    pub(crate) fn gate_minters_for(&self, rec_name: &str, caller_pkg: u32) -> Option<&BTreeSet<String>> {
        let stem = short_type_stem(rec_name).to_string();
        self.gate_minted_linear_types.get(&(caller_pkg, stem))
    }

    pub(crate) fn is_enum_variant_callee(&self, callee: &Expr) -> bool {
        let target = match &callee.kind {
            ExprKind::GenericInst { expr, .. } => expr.as_ref(),
            _ => callee,
        };
        if let Some(dotted) = flatten_dotted_expr(target) {
            let short = dotted.rsplit('.').next().unwrap_or(&dotted);
            return self.enum_variants.contains(&dotted) || self.enum_variants.contains(short);
        }
        false
    }
}

// =============================================================================
// Part 2: `@verify.gate` / `@verify.requires_gate(...)` CFG Dominance (`E0763`)
// =============================================================================

#[derive(Debug, Clone)]
struct GateFlowState {
    reachable: bool,
    /// Canonical `@verify.gate` functions proven to have succeeded along EVERY path to here.
    dominated: BTreeSet<String>,
    /// Local Bool var -> gates guaranteed when var == true.
    bool_true_gates: BTreeMap<String, BTreeSet<String>>,
    /// Local Bool var -> gates guaranteed when var == false.
    bool_false_gates: BTreeMap<String, BTreeSet<String>>,
    /// Local var -> canonical gate functions whose unmodified return value it holds
    /// (`Result`, `Option`, `EnumVariant`, `IntEq`, `IntNe`, `IntGe`).
    var_gate_results: BTreeMap<String, BTreeSet<String>>,
}

impl GateFlowState {
    fn entry(initial_gates: BTreeSet<String>) -> Self {
        Self {
            reachable: true,
            dominated: initial_gates,
            bool_true_gates: BTreeMap::new(),
            bool_false_gates: BTreeMap::new(),
            var_gate_results: BTreeMap::new(),
        }
    }

    fn unreachable() -> Self {
        Self {
            reachable: false,
            dominated: BTreeSet::new(),
            bool_true_gates: BTreeMap::new(),
            bool_false_gates: BTreeMap::new(),
            var_gate_results: BTreeMap::new(),
        }
    }

    fn invalidate_var(&mut self, name: &str) {
        self.bool_true_gates.remove(name);
        self.bool_false_gates.remove(name);
        self.var_gate_results.remove(name);
    }

    fn intersect_sets(a: &BTreeSet<String>, b: &BTreeSet<String>) -> BTreeSet<String> {
        a.intersection(b).cloned().collect()
    }

    fn intersect_maps(
        a: &BTreeMap<String, BTreeSet<String>>,
        b: &BTreeMap<String, BTreeSet<String>>,
    ) -> BTreeMap<String, BTreeSet<String>> {
        let mut out = BTreeMap::new();
        for (k, av) in a {
            if let Some(bv) = b.get(k) {
                let inter = Self::intersect_sets(av, bv);
                if !inter.is_empty() {
                    out.insert(k.clone(), inter);
                }
            }
        }
        out
    }

    /// Sound forward must-dominate join: only gates proven on ALL reachable incoming paths survive.
    fn join(a: &Self, b: &Self) -> Self {
        match (a.reachable, b.reachable) {
            (false, false) => Self::unreachable(),
            (true, false) => a.clone(),
            (false, true) => b.clone(),
            (true, true) => Self {
                reachable: true,
                dominated: Self::intersect_sets(&a.dominated, &b.dominated),
                bool_true_gates: Self::intersect_maps(&a.bool_true_gates, &b.bool_true_gates),
                bool_false_gates: Self::intersect_maps(&a.bool_false_gates, &b.bool_false_gates),
                var_gate_results: Self::intersect_maps(&a.var_gate_results, &b.var_gate_results),
            },
        }
    }
}

struct GateDominanceChecker<'a> {
    reg: &'a ProgramRegistry,
    hir: &'a VerifiedHir,
    caller_pkg: u32,
    fn_display: String,
    type_param_bounds: BTreeMap<String, Vec<String>>,
    param_tys: BTreeMap<String, TypeExpr>,
    break_stack: Vec<Vec<GateFlowState>>,
    diags: &'a mut Vec<Diagnostic>,
    proofs: &'a mut Vec<ProofRecord>,
}

impl<'a> GateDominanceChecker<'a> {
    fn check_fn(
        reg: &'a ProgramRegistry,
        hir: &'a VerifiedHir,
        f: &FnDecl,
        canon: &str,
        extra_bounds: Option<&BTreeMap<String, Vec<String>>>,
        diags: &'a mut Vec<Diagnostic>,
        proofs: &'a mut Vec<ProofRecord>,
    ) {
        if reg.required_gates.is_empty() && !crate::verify_gate_trait::has_any_trait_gates(reg) {
            return;
        }
        let Some(meta) = reg.fns.get(canon) else {
            return;
        };
        if meta.is_test || meta.is_std {
            return;
        }
        let mut init_gates = BTreeSet::new();
        if !meta.is_entrypoint
            && let Some(reqs) = reg.required_gates.get(canon)
        {
            for (g, _) in reqs {
                init_gates.insert(g.clone());
            }
        }
        let mut type_param_bounds = extra_bounds.cloned().unwrap_or_default();
        for (k, v) in &f.type_param_bounds {
            type_param_bounds.entry(k.clone()).or_default().extend(v.iter().cloned());
        }
        let mut param_tys = BTreeMap::new();
        for p in &f.params {
            param_tys.insert(p.name.clone(), p.ty.clone());
        }
        let mut checker = Self {
            reg,
            hir,
            caller_pkg: meta.pkg_id,
            fn_display: pretty_fn_name(canon),
            type_param_bounds,
            param_tys,
            break_stack: Vec::new(),
            diags,
            proofs,
        };
        let mut state = GateFlowState::entry(init_gates);
        checker.analyze_block(&f.body, &mut state);
    }

    fn check_trait_default_body(
        reg: &'a ProgramRegistry,
        hir: &'a VerifiedHir,
        iface: &InterfaceDecl,
        m: &InterfaceMethodDecl,
        body: &Block,
        pkg_id: u32,
        diags: &'a mut Vec<Diagnostic>,
        proofs: &'a mut Vec<ProofRecord>,
    ) {
        if reg.required_gates.is_empty() && !crate::verify_gate_trait::has_any_trait_gates(reg) {
            return;
        }
        let mut init_gates = BTreeSet::new();
        if let Some((_, reqs)) =
            crate::verify_gate_trait::lookup_trait_method_gates(reg, &[iface.name.clone()], &m.name)
        {
            for (g, _) in reqs {
                init_gates.insert(g);
            }
        }
        let mut type_param_bounds = iface.type_param_bounds.clone();
        for (k, v) in &m.type_param_bounds {
            type_param_bounds.entry(k.clone()).or_default().extend(v.iter().cloned());
        }
        let mut param_tys = BTreeMap::new();
        for p in &m.params {
            param_tys.insert(p.name.clone(), p.ty.clone());
        }
        let mut checker = Self {
            reg,
            hir,
            caller_pkg: pkg_id,
            fn_display: format!("{}.{}", short_type_stem(&iface.name), m.name),
            type_param_bounds,
            param_tys,
            break_stack: Vec::new(),
            diags,
            proofs,
        };
        let mut state = GateFlowState::entry(init_gates);
        checker.analyze_block(body, &mut state);
    }

    fn collect_mutated_vars_in_block(blk: &Block, out: &mut BTreeSet<String>) {
        for s in &blk.stmts {
            match s {
                Stmt::Assign { target, value, .. } => {
                    if let ExprKind::Ident(v) = &target.kind {
                        out.insert(v.clone());
                    }
                    Self::collect_mutated_vars_in_expr(value, out);
                }
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. } => {
                    Self::collect_mutated_vars_in_expr(value, out);
                }
                Stmt::While { cond, body, .. } => {
                    Self::collect_mutated_vars_in_expr(cond, out);
                    Self::collect_mutated_vars_in_block(body, out);
                }
                Stmt::For { iter, body, .. } => {
                    Self::collect_mutated_vars_in_expr(iter, out);
                    Self::collect_mutated_vars_in_block(body, out);
                }
                Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                    Self::collect_mutated_vars_in_block(body, out);
                }
                Stmt::Expr { expr, .. } => Self::collect_mutated_vars_in_expr(expr, out),
                _ => {}
            }
        }
        if let Some(t) = &blk.tail {
            Self::collect_mutated_vars_in_expr(t, out);
        }
    }

    fn collect_mutated_vars_in_expr(expr: &Expr, out: &mut BTreeSet<String>) {
        match &expr.kind {
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                Self::collect_mutated_vars_in_expr(cond, out);
                Self::collect_mutated_vars_in_block(then_block, out);
                if let Some(eb) = else_branch {
                    Self::collect_mutated_vars_in_expr(eb, out);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                Self::collect_mutated_vars_in_expr(scrutinee, out);
                for a in arms {
                    Self::collect_mutated_vars_in_expr(&a.body, out);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                Self::collect_mutated_vars_in_block(b, out);
            }
            _ => {}
        }
    }

    /// Returns canonical `@verify.gate` functions whose unmodified non-Bool checkable result
    /// (`Result`, `Option`, `EnumVariant`, `IntEq`, `IntNe`, `IntGe`) is produced by `expr`.
    fn expr_gate_results(&self, expr: &Expr, state: &GateFlowState) -> BTreeSet<String> {
        match &expr.kind {
            ExprKind::Ident(v) => state.var_gate_results.get(v).cloned().unwrap_or_default(),
            ExprKind::Call { callee, .. } => {
                if let Some(canon) = self
                    .reg
                    .resolve_call_target(expr, callee, self.hir, self.caller_pkg)
                    && let Some(meta) = self.reg.fns.get(&canon)
                    && meta.is_gate
                    && matches!(
                        meta.ret_kind,
                        GateReturnKind::Result
                            | GateReturnKind::Option
                            | GateReturnKind::EnumVariant { .. }
                            | GateReturnKind::IntEq(_)
                            | GateReturnKind::IntNe(_)
                            | GateReturnKind::IntGe(_)
                    )
                {
                    let mut out = BTreeSet::new();
                    out.insert(canon);
                    return out;
                }
                BTreeSet::new()
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b)
                if b.stmts.is_empty() =>
            {
                b.tail
                    .as_deref()
                    .map(|t| self.expr_gate_results(t, state))
                    .unwrap_or_default()
            }
            _ => BTreeSet::new(),
        }
    }

    fn flip_cmp(op: BinOp) -> BinOp {
        match op {
            BinOp::Eq => BinOp::Eq,
            BinOp::Ne => BinOp::Ne,
            BinOp::Lt => BinOp::Gt,
            BinOp::Le => BinOp::Ge,
            BinOp::Gt => BinOp::Lt,
            BinOp::Ge => BinOp::Le,
            other => other,
        }
    }

    /// Evaluates `(gates_if_true, gates_if_false)` for `gate_val <op> rhs_expr`.
    fn eval_gate_cmp(
        &self,
        gates: &BTreeSet<String>,
        op: BinOp,
        rhs: &Expr,
        t_out: &mut BTreeSet<String>,
        f_out: &mut BTreeSet<String>,
    ) {
        let rhs_dotted = flatten_dotted_expr(rhs);
        let rhs_int = parse_int_lit_expr(rhs);
        for g in gates {
            let Some(meta) = self.reg.fns.get(g) else {
                continue;
            };
            match &meta.ret_kind {
                GateReturnKind::Option => {
                    let is_none = rhs_dotted
                        .as_deref()
                        .is_some_and(|d| d == "None" || d.ends_with(".None"));
                    if is_none {
                        if op == BinOp::Eq {
                            f_out.insert(g.clone());
                        } else if op == BinOp::Ne {
                            t_out.insert(g.clone());
                        }
                    }
                }
                GateReturnKind::EnumVariant {
                    enum_name,
                    variant_short,
                } => {
                    let Some(raw) = rhs_dotted.as_deref() else {
                        continue;
                    };
                    let (qual, cmp_var) = match raw.rsplit_once('.') {
                        Some((q, v)) => (Some(q), v),
                        None => (None, raw),
                    };
                    if let Some(q) = qual
                        && short_type_stem(q) != short_type_stem(enum_name)
                    {
                        continue;
                    }
                    if cmp_var == variant_short {
                        if op == BinOp::Eq {
                            t_out.insert(g.clone());
                        } else if op == BinOp::Ne {
                            f_out.insert(g.clone());
                        }
                    } else if let Some(variants) = self
                        .reg
                        .enums
                        .get(enum_name)
                        .or_else(|| self.reg.enums.get(short_type_stem(enum_name)))
                        && variants.len() == 2
                        && variants.iter().any(|v| v == cmp_var)
                    {
                        // Unique negative variant in a 2-variant enum: `d != Denied` iff `d == Allowed`.
                        if op == BinOp::Eq {
                            f_out.insert(g.clone());
                        } else if op == BinOp::Ne {
                            t_out.insert(g.clone());
                        }
                    }
                }
                GateReturnKind::IntEq(c) => {
                    if let Some(k) = rhs_int
                        && k == *c
                    {
                        if op == BinOp::Eq {
                            t_out.insert(g.clone());
                        } else if op == BinOp::Ne {
                            f_out.insert(g.clone());
                        }
                    }
                }
                GateReturnKind::IntNe(c) => {
                    if let Some(k) = rhs_int {
                        match op {
                            BinOp::Ne if k == *c => {
                                t_out.insert(g.clone());
                            }
                            BinOp::Eq if k == *c => {
                                f_out.insert(g.clone());
                            }
                            BinOp::Gt if k >= *c => {
                                t_out.insert(g.clone());
                            }
                            BinOp::Ge if k > *c => {
                                t_out.insert(g.clone());
                            }
                            BinOp::Lt if k <= *c => {
                                t_out.insert(g.clone());
                            }
                            BinOp::Le if k < *c => {
                                t_out.insert(g.clone());
                            }
                            _ => {}
                        }
                    }
                }
                GateReturnKind::IntGe(c) => {
                    if let Some(k) = rhs_int {
                        match op {
                            // True branch `v >= k` implies `v >= c` iff `k >= c`.
                            BinOp::Ge if k >= *c => {
                                t_out.insert(g.clone());
                            }
                            // True branch `v > k` (`v >= k+1`) implies `v >= c` iff `k + 1 >= c`.
                            BinOp::Gt if (k as i128) + 1 >= (*c as i128) => {
                                t_out.insert(g.clone());
                            }
                            // True branch `v == k` implies `v >= c` iff `k >= c`.
                            BinOp::Eq if k >= *c => {
                                t_out.insert(g.clone());
                            }
                            // False branch of `v < k` is `v >= k`, which implies `v >= c` iff `k >= c`.
                            BinOp::Lt if k >= *c => {
                                f_out.insert(g.clone());
                            }
                            // False branch of `v <= k` is `v >= k+1`, which implies `v >= c` iff `k+1 >= c`.
                            BinOp::Le if (k as i128) + 1 >= (*c as i128) => {
                                f_out.insert(g.clone());
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Returns `(gates_if_true, gates_if_false)` guaranteed by boolean condition `expr`.
    fn cond_gates(&self, expr: &Expr, state: &GateFlowState) -> (BTreeSet<String>, BTreeSet<String>) {
        match &expr.kind {
            ExprKind::Ident(v) => (
                state.bool_true_gates.get(v).cloned().unwrap_or_default(),
                state.bool_false_gates.get(v).cloned().unwrap_or_default(),
            ),
            ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } => {
                let (t, f) = self.cond_gates(inner, state);
                (f, t)
            }
            ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => {
                let (lt, lf) = self.cond_gates(left, state);
                let (rt, rf) = self.cond_gates(right, state);
                let mut t = lt;
                t.extend(rt);
                let f = GateFlowState::intersect_sets(&lf, &rf);
                (t, f)
            }
            ExprKind::Binary {
                op: BinOp::Or,
                left,
                right,
            } => {
                let (lt, lf) = self.cond_gates(left, state);
                let (rt, rf) = self.cond_gates(right, state);
                let t = GateFlowState::intersect_sets(&lt, &rt);
                let mut f = lf;
                f.extend(rf);
                (t, f)
            }
            ExprKind::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
                left,
                right,
            } => {
                // Bool literal comparisons (`gate() == true`, `gate() != false`, etc.)
                if *op == BinOp::Eq {
                    match (&left.kind, &right.kind) {
                        (ExprKind::Bool(true), _) => return self.cond_gates(right, state),
                        (_, ExprKind::Bool(true)) => return self.cond_gates(left, state),
                        (ExprKind::Bool(false), _) => {
                            let (t, f) = self.cond_gates(right, state);
                            return (f, t);
                        }
                        (_, ExprKind::Bool(false)) => {
                            let (t, f) = self.cond_gates(left, state);
                            return (f, t);
                        }
                        _ => {}
                    }
                } else if *op == BinOp::Ne {
                    match (&left.kind, &right.kind) {
                        (ExprKind::Bool(false), _) => return self.cond_gates(right, state),
                        (_, ExprKind::Bool(false)) => return self.cond_gates(left, state),
                        (ExprKind::Bool(true), _) => {
                            let (t, f) = self.cond_gates(right, state);
                            return (f, t);
                        }
                        (_, ExprKind::Bool(true)) => {
                            let (t, f) = self.cond_gates(left, state);
                            return (f, t);
                        }
                        _ => {}
                    }
                }
                let mut t = BTreeSet::new();
                let mut f = BTreeSet::new();
                let lg = self.expr_gate_results(left, state);
                if !lg.is_empty() {
                    self.eval_gate_cmp(&lg, *op, right, &mut t, &mut f);
                }
                let rg = self.expr_gate_results(right, state);
                if !rg.is_empty() {
                    self.eval_gate_cmp(&rg, Self::flip_cmp(*op), left, &mut t, &mut f);
                }
                (t, f)
            }
            ExprKind::Call { callee, .. } => {
                if let Some(canon) = self
                    .reg
                    .resolve_call_target(expr, callee, self.hir, self.caller_pkg)
                    && let Some(meta) = self.reg.fns.get(&canon)
                    && meta.is_gate
                    && let GateReturnKind::Bool(expected) = meta.ret_kind
                {
                    let mut s = BTreeSet::new();
                    s.insert(canon);
                    return if expected {
                        (s, BTreeSet::new())
                    } else {
                        (BTreeSet::new(), s)
                    };
                }
                // `r.is_ok()` / `r.is_err()` on Result gates; `o.is_some()` / `o.is_none()` on Option gates.
                if let ExprKind::Field { target, field } = &callee.kind {
                    let gs = self.expr_gate_results(target, state);
                    if !gs.is_empty() {
                        let mut t = BTreeSet::new();
                        let mut f = BTreeSet::new();
                        for g in gs {
                            let Some(meta) = self.reg.fns.get(&g) else {
                                continue;
                            };
                            match (&meta.ret_kind, field.as_str()) {
                                (GateReturnKind::Result, "is_ok")
                                | (GateReturnKind::Option, "is_some") => {
                                    t.insert(g);
                                }
                                (GateReturnKind::Result, "is_err")
                                | (GateReturnKind::Option, "is_none") => {
                                    f.insert(g);
                                }
                                _ => {}
                            }
                        }
                        return (t, f);
                    }
                }
                (BTreeSet::new(), BTreeSet::new())
            }
            _ => (BTreeSet::new(), BTreeSet::new()),
        }
    }

    fn analyze_block(&mut self, blk: &Block, state: &mut GateFlowState) {
        for stmt in &blk.stmts {
            if !state.reachable {
                break;
            }
            self.analyze_stmt(stmt, state);
        }
        if state.reachable
            && let Some(tail) = &blk.tail
        {
            self.analyze_expr(tail, state, false);
        }
    }

    fn analyze_stmt(&mut self, stmt: &Stmt, state: &mut GateFlowState) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.analyze_expr(value, state, false);
                state.invalidate_var(name);
                if state.reachable {
                    let (bt, bf) = self.cond_gates(value, state);
                    if !bt.is_empty() {
                        state.bool_true_gates.insert(name.clone(), bt);
                    }
                    if !bf.is_empty() {
                        state.bool_false_gates.insert(name.clone(), bf);
                    }
                    let gr = self.expr_gate_results(value, state);
                    if !gr.is_empty() {
                        state.var_gate_results.insert(name.clone(), gr);
                    }
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.analyze_expr(value, state, false);
                for n in names {
                    state.invalidate_var(n);
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.analyze_expr(value, state, false);
                for (_, bname, _) in fields {
                    if bname != "_" {
                        state.invalidate_var(bname);
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                self.analyze_expr(value, state, false);
                if let ExprKind::Ident(v) = &target.kind {
                    state.invalidate_var(v);
                    if state.reachable {
                        let (bt, bf) = self.cond_gates(value, state);
                        if !bt.is_empty() {
                            state.bool_true_gates.insert(v.clone(), bt);
                        }
                        if !bf.is_empty() {
                            state.bool_false_gates.insert(v.clone(), bf);
                        }
                        let gr = self.expr_gate_results(value, state);
                        if !gr.is_empty() {
                            state.var_gate_results.insert(v.clone(), gr);
                        }
                    }
                } else {
                    self.analyze_expr(target, state, false);
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.analyze_expr(v, state, false);
                }
                state.reachable = false;
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    self.analyze_expr(v, state, false);
                }
                if state.reachable
                    && let Some(breaks) = self.break_stack.last_mut()
                {
                    breaks.push(state.clone());
                }
                state.reachable = false;
            }
            Stmt::Continue { .. } => {
                state.reachable = false;
            }
            Stmt::Assert { cond, .. } => {
                self.analyze_expr(cond, state, false);
                if state.reachable {
                    let (bt, _) = self.cond_gates(cond, state);
                    state.dominated.extend(bt);
                }
            }
            Stmt::While { cond, body, .. } => {
                let mut mutated = BTreeSet::new();
                Self::collect_mutated_vars_in_block(body, &mut mutated);
                for v in &mutated {
                    state.invalidate_var(v);
                }
                self.analyze_expr(cond, state, false);
                let (ct, cf) = self.cond_gates(cond, state);
                let mut body_state = state.clone();
                body_state.dominated.extend(ct);
                let mut exit_state = if matches!(&cond.kind, ExprKind::Bool(true)) {
                    GateFlowState::unreachable()
                } else {
                    let mut s = state.clone();
                    s.dominated.extend(cf);
                    s
                };
                self.break_stack.push(Vec::new());
                self.analyze_block(body, &mut body_state);
                let breaks = self.break_stack.pop().unwrap_or_default();
                for bs in breaks {
                    exit_state = GateFlowState::join(&exit_state, &bs);
                }
                for v in &mutated {
                    exit_state.invalidate_var(v);
                }
                *state = exit_state;
            }
            Stmt::For {
                iter, step, body, ..
            } => {
                let mut mutated = BTreeSet::new();
                Self::collect_mutated_vars_in_block(body, &mut mutated);
                self.analyze_expr(iter, state, false);
                if let Some(st) = step {
                    self.analyze_expr(st, state, false);
                }
                for v in &mutated {
                    state.invalidate_var(v);
                }
                let mut body_state = state.clone();
                let mut exit_state = state.clone();
                self.break_stack.push(Vec::new());
                self.analyze_block(body, &mut body_state);
                let breaks = self.break_stack.pop().unwrap_or_default();
                for bs in breaks {
                    exit_state = GateFlowState::join(&exit_state, &bs);
                }
                for v in &mutated {
                    exit_state.invalidate_var(v);
                }
                *state = exit_state;
            }
            Stmt::Defer { body, .. } => {
                let mut defer_state = state.clone();
                self.analyze_block(body, &mut defer_state);
            }
            Stmt::Phase { body, .. } => {
                self.analyze_block(body, state);
            }
            Stmt::Ghost { .. } => {
                // Ghost blocks are 0-byte erased at runtime and NEVER satisfy runtime gate dominance!
            }
            Stmt::Expr {
                expr, is_discard, ..
            } => {
                self.analyze_expr(expr, state, *is_discard);
            }
        }
    }

    fn pattern_matches_bool(pat: &Pattern) -> (bool, bool) {
        match pat {
            Pattern::Bool(true, _) => (true, false),
            Pattern::Bool(false, _) => (false, true),
            Pattern::Bind { pat: inner, .. } => Self::pattern_matches_bool(inner),
            _ => (false, false),
        }
    }

    fn pattern_matches_gate_ok(pat: &Pattern, kind: &GateReturnKind) -> bool {
        let mut cur = pat;
        while let Pattern::Bind { pat: inner, .. } = cur {
            cur = inner;
        }
        match kind {
            GateReturnKind::Result => match cur {
                Pattern::Variant { name, .. } | Pattern::VariantMulti { name, .. } => {
                    name.rsplit('.').next().unwrap_or(name) == "Ok"
                }
                _ => false,
            },
            GateReturnKind::Option => match cur {
                Pattern::Variant { name, .. } | Pattern::VariantMulti { name, .. } => {
                    name.rsplit('.').next().unwrap_or(name) == "Some"
                }
                _ => false,
            },
            GateReturnKind::EnumVariant { variant_short, .. } => match cur {
                Pattern::Variant { name, .. } | Pattern::VariantMulti { name, .. } => {
                    name.rsplit('.').next().unwrap_or(name) == variant_short
                }
                _ => false,
            },
            GateReturnKind::IntEq(c) => matches!(cur, Pattern::Int(k, _) if *k == *c),
            GateReturnKind::IntNe(c) => match cur {
                Pattern::Int(k, _) => *k != *c,
                Pattern::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    let hi = if *inclusive { *end } else { end.saturating_sub(1) };
                    *start <= hi && (*c < *start || *c > hi)
                }
                _ => false,
            },
            GateReturnKind::IntGe(c) => match cur {
                Pattern::Int(k, _) => *k >= *c,
                Pattern::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    let hi = if *inclusive { *end } else { end.saturating_sub(1) };
                    *start <= hi && *start >= *c
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn match_arms_cover_all(
        arms: &[MatchArm],
        scrut_gates: &BTreeSet<String>,
        reg: &ProgramRegistry,
    ) -> bool {
        let mut has_wild = false;
        let mut has_true = false;
        let mut has_false = false;
        let mut has_ok = false;
        let mut has_err = false;
        let mut has_some = false;
        let mut has_none = false;
        let mut covered_variants: BTreeSet<String> = BTreeSet::new();
        for arm in arms {
            if arm.guard.is_some() {
                continue;
            }
            for p in &arm.patterns {
                let mut cur = p;
                while let Pattern::Bind { pat, .. } = cur {
                    cur = pat;
                }
                match cur {
                    Pattern::Wildcard(_) | Pattern::Ident(_, _) => has_wild = true,
                    Pattern::Bool(true, _) => has_true = true,
                    Pattern::Bool(false, _) => has_false = true,
                    Pattern::Variant { name, .. } | Pattern::VariantMulti { name, .. } => {
                        let short = name.rsplit('.').next().unwrap_or(name);
                        covered_variants.insert(short.to_string());
                        match short {
                            "Ok" => has_ok = true,
                            "Err" => has_err = true,
                            "Some" => has_some = true,
                            "None" => has_none = true,
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
        }
        if has_wild || (has_true && has_false) || (has_ok && has_err) || (has_some && has_none) {
            return true;
        }
        for g in scrut_gates {
            if let Some(meta) = reg.fns.get(g)
                && let GateReturnKind::EnumVariant { enum_name, .. } = &meta.ret_kind
                && let Some(variants) = reg
                    .enums
                    .get(enum_name)
                    .or_else(|| reg.enums.get(short_type_stem(enum_name)))
                && !variants.is_empty()
                && variants.iter().all(|v| covered_variants.contains(v))
            {
                return true;
            }
        }
        false
    }

    fn analyze_expr(&mut self, expr: &Expr, state: &mut GateFlowState, is_discard: bool) {
        if !state.reachable {
            return;
        }
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                if let ExprKind::Field { target, .. } = &callee.kind {
                    self.analyze_expr(target, state, false);
                } else {
                    self.analyze_expr(callee, state, false);
                }
                for a in args {
                    self.analyze_expr(&a.value, state, false);
                }
                if !state.reachable {
                    return;
                }
                if let Some(canon) = self
                    .reg
                    .resolve_call_target(expr, callee, self.hir, self.caller_pkg)
                {
                    // Invalidate any `inout` arguments passed to the callee.
                    if let Some(meta) = self.reg.fns.get(&canon) {
                        let offset = if meta.has_self { 1 } else { 0 };
                        for (i, a) in args.iter().enumerate() {
                            if meta
                                .param_is_inout
                                .get(i + offset)
                                .copied()
                                .unwrap_or(false)
                                && let ExprKind::Ident(v) = &a.value.kind
                            {
                                state.invalidate_var(v);
                            }
                        }
                    }
                    // Check required gates on callee!
                    if let Some(reqs) = self.reg.required_gates.get(&canon) {
                        for (gate_canon, _) in reqs {
                            if state.dominated.contains(gate_canon) {
                                self.proofs.push(ProofRecord {
                                    obligation: format!(
                                        "gated sink `{}` dominated by `@verify.gate` `{}` in `{}`",
                                        pretty_fn_name(&canon),
                                        pretty_fn_name(gate_canon),
                                        self.fn_display
                                    ),
                                    tier: ProofTier::L0Fast,
                                    span: expr.span,
                                });
                            } else {
                                self.diags.push(Diagnostic {
                                    code: "E0763".into(),
                                    message: format!(
                                        "call to gated sink `{}` in `{}` is not dominated by `@verify.gate` function `{}` on all paths",
                                        pretty_fn_name(&canon),
                                        self.fn_display,
                                        pretty_fn_name(gate_canon)
                                    ),
                                    span: expr.span,
                                    notes: vec![format!(
                                        "guard every path reaching `{}` with a verified positive outcome of `{}` (or annotate `{}` with `@verify.requires_gate({})` if callers must enforce the gate)",
                                        pretty_fn_name(&canon),
                                        pretty_fn_name(gate_canon),
                                        self.fn_display,
                                        pretty_fn_name(gate_canon)
                                    )],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    // Only a non-discarded `@linear`-returning `@verify.gate` establishes dominance
                    // unconditionally (because `@linear` return values cannot be dropped via `E0821`).
                    // All `Bool`, `Result`, `Option`, `EnumVariant`, and `Int*` gates MUST be checked
                    // for their positive outcome; `Unchecked` gates NEVER establish dominance (`DEF-130`).
                    if !is_discard
                        && let Some(meta) = self.reg.fns.get(&canon)
                        && meta.is_gate
                        && meta.ret_kind == GateReturnKind::LinearMint
                    {
                        state.dominated.insert(canon);
                    }
                } else if let Some((sink_disp, trait_reqs)) =
                    crate::verify_gate_trait::resolve_trait_call_gates(
                        self.reg,
                        self.hir,
                        expr,
                        callee,
                        &self.type_param_bounds,
                        &self.param_tys,
                    )
                {
                    for (gate_canon, _) in &trait_reqs {
                        if state.dominated.contains(gate_canon) {
                            self.proofs.push(ProofRecord {
                                obligation: format!(
                                    "gated trait sink `{}` dominated by `@verify.gate` `{}` in `{}`",
                                    sink_disp,
                                    pretty_fn_name(gate_canon),
                                    self.fn_display
                                ),
                                tier: ProofTier::L0Fast,
                                span: expr.span,
                            });
                        } else {
                            self.diags.push(Diagnostic {
                                code: "E0763".into(),
                                message: format!(
                                    "call to gated trait sink `{}` in `{}` is not dominated by `@verify.gate` function `{}` on all paths",
                                    sink_disp,
                                    self.fn_display,
                                    pretty_fn_name(gate_canon)
                                ),
                                span: expr.span,
                                notes: vec![format!(
                                    "guard every path reaching `{}` with a verified positive outcome of `{}` (or annotate `{}` with `@verify.requires_gate({})` if callers must enforce the gate)",
                                    sink_disp,
                                    pretty_fn_name(gate_canon),
                                    self.fn_display,
                                    pretty_fn_name(gate_canon)
                                )],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::Try(inner) => {
                self.analyze_expr(inner, state, false);
                if state.reachable {
                    for g in self.expr_gate_results(inner, state) {
                        if self.reg.fns.get(&g).is_some_and(|m| {
                            matches!(m.ret_kind, GateReturnKind::Result | GateReturnKind::Option)
                        }) {
                            state.dominated.insert(g);
                        }
                    }
                }
            }
            ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => {
                self.analyze_expr(left, state, false);
                if !state.reachable {
                    return;
                }
                let (lt, _) = self.cond_gates(left, state);
                let mut rhs_state = state.clone();
                rhs_state.dominated.extend(lt);
                self.analyze_expr(right, &mut rhs_state, false);
                *state = GateFlowState::join(state, &rhs_state);
            }
            ExprKind::Binary {
                op: BinOp::Or,
                left,
                right,
            } => {
                self.analyze_expr(left, state, false);
                if !state.reachable {
                    return;
                }
                let (_, lf) = self.cond_gates(left, state);
                let mut rhs_state = state.clone();
                rhs_state.dominated.extend(lf);
                self.analyze_expr(right, &mut rhs_state, false);
                *state = GateFlowState::join(state, &rhs_state);
            }
            ExprKind::Binary { left, right, .. } => {
                self.analyze_expr(left, state, false);
                self.analyze_expr(right, state, false);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. } => {
                self.analyze_expr(inner, state, false);
            }
            ExprKind::Index { target, index } => {
                self.analyze_expr(target, state, false);
                self.analyze_expr(index, state, false);
            }
            ExprKind::Range { start, end } => {
                self.analyze_expr(start, state, false);
                self.analyze_expr(end, state, false);
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.analyze_expr(e, state, false);
                }
            }
            ExprKind::ArrayRepeat { value, .. } => {
                self.analyze_expr(value, state, false);
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, fe) in fields {
                    self.analyze_expr(fe, state, false);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.analyze_expr(base, state, false);
                for (_, fe) in fields {
                    self.analyze_expr(fe, state, false);
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.analyze_expr(cond, state, false);
                if !state.reachable {
                    return;
                }
                let (ct, cf) = self.cond_gates(cond, state);
                let mut then_state = state.clone();
                then_state.dominated.extend(ct);
                self.analyze_block(then_block, &mut then_state);

                let mut else_state = state.clone();
                else_state.dominated.extend(cf);
                if let Some(eb) = else_branch {
                    self.analyze_expr(eb, &mut else_state, false);
                }
                *state = GateFlowState::join(&then_state, &else_state);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.analyze_expr(scrutinee, state, false);
                if !state.reachable {
                    return;
                }
                let (scrut_bt, scrut_bf) = self.cond_gates(scrutinee, state);
                let scrut_gr = self.expr_gate_results(scrutinee, state);
                let mut merged = if Self::match_arms_cover_all(arms, &scrut_gr, self.reg) {
                    GateFlowState::unreachable()
                } else {
                    state.clone()
                };
                for arm in arms {
                    let mut arm_state = state.clone();
                    let all_true = !arm.patterns.is_empty()
                        && arm.patterns.iter().all(|p| Self::pattern_matches_bool(p).0);
                    let all_false = !arm.patterns.is_empty()
                        && arm.patterns.iter().all(|p| Self::pattern_matches_bool(p).1);
                    if all_true {
                        arm_state.dominated.extend(scrut_bt.iter().cloned());
                    }
                    if all_false {
                        arm_state.dominated.extend(scrut_bf.iter().cloned());
                    }
                    if !arm.patterns.is_empty() {
                        for g in &scrut_gr {
                            if let Some(meta) = self.reg.fns.get(g)
                                && arm
                                    .patterns
                                    .iter()
                                    .all(|p| Self::pattern_matches_gate_ok(p, &meta.ret_kind))
                            {
                                arm_state.dominated.insert(g.clone());
                            }
                        }
                    }
                    if let Some(g) = &arm.guard {
                        self.analyze_expr(g, &mut arm_state, false);
                        let (gt, _) = self.cond_gates(g, &arm_state);
                        arm_state.dominated.extend(gt);
                    }
                    self.analyze_expr(&arm.body, &mut arm_state, false);
                    merged = GateFlowState::join(&merged, &arm_state);
                }
                *state = merged;
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                self.analyze_block(b, state);
            }
            ExprKind::Lambda { body, .. } => {
                // Closures may execute asynchronously or outside the caller's control flow:
                // start fail-closed with empty dominated gates.
                let mut lam_state = GateFlowState::entry(BTreeSet::new());
                self.analyze_expr(body, &mut lam_state, false);
            }
            _ => {}
        }
    }
}

/// Runs both `D-72` checks (`E0823` anti-mint-and-consume `@linear` theatre + `E0763`
/// `@verify.gate`/`@verify.requires_gate` CFG dominance) across all non-test functions/methods.
pub fn check_d72_linear_and_gates(program: &Program, hir: &VerifiedHir) -> D72AuditReport {
    let mut report = D72AuditReport::default();
    let reg = ProgramRegistry::build(program, hir, &mut report.diagnostics);

    for item in &program.items {
        match item {
            Item::Fn(f) => {
                LinearTheatreChecker::check_fn(&reg, hir, f, &f.name, &mut report.diagnostics);
                GateDominanceChecker::check_fn(
                    &reg,
                    hir,
                    f,
                    &f.name,
                    None,
                    &mut report.diagnostics,
                    &mut report.proofs,
                );
            }
            Item::Impl(imp) => {
                let target_name = impl_target_name(&imp.target_ty);
                for m in &imp.methods {
                    let canon = format!("__m__{}__{}", target_name, m.name);
                    LinearTheatreChecker::check_fn(&reg, hir, m, &canon, &mut report.diagnostics);
                    GateDominanceChecker::check_fn(
                        &reg,
                        hir,
                        m,
                        &canon,
                        Some(&imp.type_param_bounds),
                        &mut report.diagnostics,
                        &mut report.proofs,
                    );
                }
            }
            Item::Interface(iface) if !is_std_file(program, iface.span.file_id) => {
                let pkg_id = program
                    .file_packages
                    .get(iface.span.file_id as usize)
                    .copied()
                    .unwrap_or(0);
                for m in &iface.methods {
                    if let Some(body) = &m.default_body {
                        GateDominanceChecker::check_trait_default_body(
                            &reg,
                            hir,
                            iface,
                            m,
                            body,
                            pkg_id,
                            &mut report.diagnostics,
                            &mut report.proofs,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    report
}
