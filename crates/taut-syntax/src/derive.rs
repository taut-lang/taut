//! Thin `@derive(...)` dispatcher backed by canonical `std/prelude/prelude.taut` (ADR-0005).
//!
//! All standard derive implementations (`Eq`, `Ord`, `Hash`, `Display`, `Default`, `FromRepr`,
//! `Name`, `EnumName`, `ToJson`, `FromJson`, `JsonSchema`, `SqlDdl`) live in pure-Taut stdlib
//! modules (`std/prelude/prelude.taut`, `std/encoding/json/`, `packages/taut-db/ddl/ddl.taut`)
//! as `@derive_impl(Trait)` compile-time metaprogramming generators.
//!
//! This module retains ZERO hardcoded Rust AST builders and ZERO hardcoded Taut fallback strings:
//! standalone programs that omit `import std.prelude` / `import std.core` delegate directly to
//! the process-cached AST of `std/prelude/prelude.taut` (unless opted out via `@no_prelude`).

use crate::ast::*;
use std::collections::{BTreeMap, BTreeSet};

fn extract_derives(attrs: &[Attr]) -> Vec<String> {
    let mut out = Vec::new();
    for a in attrs {
        if a.name == "derive" {
            for arg in &a.args {
                match &arg.value.kind {
                    ExprKind::Ident(name) | ExprKind::Str(name) => out.push(name.clone()),
                    _ => {}
                }
            }
        }
    }
    out
}

/// Expand any remaining unexpanded prelude `@derive(...)` (`Eq`, `Ord`, `Hash`, `Display`,
/// `Default`, `FromRepr`, `Name`, `EnumName`) on standalone programs that did not import
/// `std.prelude` / `std.core`, delegating directly to `std/prelude/prelude.taut` via the
/// pure-Taut `@derive_impl` evaluator (skipped when `@no_prelude` is present).
pub fn expand_derives(program: &mut Program) {
    if !crate::prelude::program_has_no_prelude(program) {
        let mut existing_impls: BTreeSet<(String, String)> = BTreeSet::new();
        let mut existing_inherent_methods: BTreeSet<(String, String)> = BTreeSet::new();
        for item in &program.items {
            if let Item::Impl(imp) = item {
                if let Some(iface) = &imp.interface {
                    let iname = iface.display_name();
                    existing_impls.insert((imp.target_ty.display_name(), iname.clone()));
                    if let TypeExpr::Named { name, .. } = &imp.target_ty {
                        existing_impls.insert((name.clone(), iname));
                    }
                } else {
                    for m in &imp.methods {
                        existing_inherent_methods
                            .insert((imp.target_ty.display_name(), m.name.clone()));
                        if let TypeExpr::Named { name, .. } = &imp.target_ty {
                            existing_inherent_methods.insert((name.clone(), m.name.clone()));
                        }
                    }
                }
            }
        }

        let prelude_derives = crate::prelude::prelude_derive_names();
        let mut needs_prelude_derive = false;
        'scan: for item in &program.items {
            let (name, attrs) = match item {
                Item::Record(r) => (&r.name, &r.attrs),
                Item::Enum(e) => (&e.name, &e.attrs),
                _ => continue,
            };
            for d in extract_derives(attrs) {
                if !prelude_derives.contains(&d) {
                    continue;
                }
                let missing = match d.as_str() {
                    "FromRepr" => !existing_inherent_methods.contains(&(name.clone(), "from_int".into())),
                    "Name" | "EnumName" => !existing_inherent_methods.contains(&(name.clone(), "name".into())),
                    _ => !existing_impls.contains(&(name.clone(), d)),
                };
                if missing {
                    needs_prelude_derive = true;
                    break 'scan;
                }
            }
        }

        if needs_prelude_derive {
            let mut existing_fn_names: BTreeSet<String> = BTreeSet::new();
            for item in &program.items {
                if let Item::Fn(f) = item {
                    existing_fn_names.insert(f.name.clone());
                }
            }
            let orig_comptime_len = program.comptime_items.len();
            let mut injected_any = false;
            for item in crate::prelude::prelude_comptime_items() {
                if let Item::Fn(ref f) = item
                    && !existing_fn_names.contains(&f.name)
                {
                    program.items.push(item);
                    injected_any = true;
                }
            }
            if injected_any {
                let _ = crate::comptime::expand_comptime_and_macros(program);
                // Strip internal prelude comptime helpers from comptime_items so LSP symbol lists stay clean.
                program.comptime_items.truncate(orig_comptime_len);
            }
        }
    }

    expand_repr_int_enum_methods(program);
}

/// Auto-synthesizes zero-cost ergonomic inherent methods on every valid non-generic
/// `@ffi.repr(<IntTy>)` unit enum (respecting any user-defined overrides):
/// - `.tag(self) <ReprIntTy> ensures result >= min && result <= max` (with L0 range fact)
/// - `Enum.from_tag(v <ReprIntTy>) Option[Enum]` (lowers directly to Kova `OP_SWITCH` / LLVM `switch`)
/// - `.name(self) Text` (static `.rodata` string table, zero heap allocation)
fn expand_repr_int_enum_methods(program: &mut Program) {
    let mut existing_inherent_methods: BTreeSet<(String, String)> = BTreeSet::new();
    for item in &program.items {
        if let Item::Impl(imp) = item
            && imp.interface.is_none()
        {
            for m in &imp.methods {
                existing_inherent_methods.insert((imp.target_ty.display_name(), m.name.clone()));
                if let TypeExpr::Named { name, .. } = &imp.target_ty {
                    existing_inherent_methods.insert((name.clone(), m.name.clone()));
                }
            }
        }
    }

    let mut generated_items: Vec<Item> = Vec::new();
    for item in &program.items {
        let Item::Enum(e) = item else { continue };
        if !e.type_params.is_empty() || e.variants.is_empty() {
            continue;
        }
        let Some(sk) = crate::layout::enum_repr_int_scalar(e) else {
            continue;
        };
        let Ok(discs) = crate::layout::enum_variant_discriminants(e) else {
            continue;
        };
        let repr_name = sk.canonical_name();
        let need_tag = !existing_inherent_methods.contains(&(e.name.clone(), "tag".into()));
        let need_from_tag = !existing_inherent_methods.contains(&(e.name.clone(), "from_tag".into()));
        let need_name = !existing_inherent_methods.contains(&(e.name.clone(), "name".into()));
        if !need_tag && !need_from_tag && !need_name {
            continue;
        }

        let min_disc = discs.iter().map(|(_, d)| *d).min().unwrap();
        let max_disc = discs.iter().map(|(_, d)| *d).max().unwrap();
        let mut src = format!("impl {} {{\n", e.name);
        if need_tag {
            let ensures_clause = if min_disc == max_disc && min_disc > i64::MIN {
                format!(" ensures result == {}", min_disc)
            } else if min_disc > i64::MIN {
                format!(" ensures result >= {} && result <= {}", min_disc, max_disc)
            } else {
                format!(" ensures result <= {}", max_disc)
            };
            src.push_str(&format!(
                "    pub pure fn tag(self) {}{} {{\n        match self {{\n",
                repr_name, ensures_clause
            ));
            for (vname, d) in &discs {
                let d_lit = if *d == i64::MIN {
                    "(0 - 9223372036854775807 - 1)".to_string()
                } else if *d < 0 {
                    format!("({})", d)
                } else {
                    d.to_string()
                };
                src.push_str(&format!(
                    "            {}.{} => {}.as({})\n",
                    e.name, vname, d_lit, repr_name
                ));
            }
            src.push_str("        }\n    }\n");
        }
        if need_from_tag {
            src.push_str(&format!(
                "    pub pure fn from_tag(v {}) Option[{}] {{\n        match v {{\n",
                repr_name, e.name
            ));
            for (vname, d) in &discs {
                src.push_str(&format!(
                    "            {} => Some({}.{})\n",
                    d, e.name, vname
                ));
            }
            src.push_str("            _ => None\n        }\n    }\n");
        }
        if need_name {
            src.push_str("    pub pure fn name(self) Text {\n        match self {\n");
            for (vname, _) in &discs {
                src.push_str(&format!(
                    "            {}.{} => \"{}\"\n",
                    e.name, vname, vname
                ));
            }
            src.push_str("        }\n    }\n");
        }
        src.push_str("}\n");

        let has_niche_attr = e.attrs.iter().any(|a| a.name == "layout.niche");
        if let Ok(parsed) = crate::parser::parse_with_file_id(&src, e.span.file_id) {
            for mut gen_it in parsed.items {
                if let Item::Impl(ref mut imp) = gen_it {
                    for m in &mut imp.methods {
                        if m.name == "tag" || (m.name == "from_tag" && has_niche_attr) {
                            // DEF-63 / Phase 3B.2: synthesized `.tag(self)` (and `.from_tag(v)` on
                            // `@layout.niche` unit enums where `Option[Self]` is a pure scalar) perform
                            // zero heap allocation; attach pre-resolved `@mem.no_heap`.
                            m.attrs.push(Attr {
                                name: "mem.no_heap".to_string(),
                                source_name: Some("mem.no_heap".to_string()),
                                args: Vec::new(),
                                span: e.span,
                            });
                        }
                        existing_inherent_methods.insert((e.name.clone(), m.name.clone()));
                    }
                }
                generated_items.push(gen_it);
            }
        }
    }
    program.items.extend(generated_items);
    resolve_enum_count_in_program(program);
}

/// Replaces `EnumName.COUNT` (and package-qualified `pkg.EnumName.COUNT`) with the compile-time
/// integer variant count `ExprKind::Int(variants.len() as i64)` across all non-shadowed runtime
/// expressions, contracts, and constant initializers.
pub(crate) fn resolve_enum_count_in_program(program: &mut Program) {
    let mut counts: std::collections::BTreeMap<String, i64> = std::collections::BTreeMap::new();
    for item in &program.items {
        if let Item::Enum(e) = item
            && !e.variants.iter().any(|v| v.name == "COUNT")
        {
            let n = e.variants.len() as i64;
            counts.insert(e.name.clone(), n);
            if let Some(short) = e.name.rsplit('.').next() {
                counts.entry(short.to_string()).or_insert(n);
            }
        }
    }
    if counts.is_empty() {
        return;
    }
    fn rw_expr(
        e: &mut Expr,
        counts: &std::collections::BTreeMap<String, i64>,
        shadowed: &BTreeSet<String>,
    ) {
        if let ExprKind::Field { target, field } = &e.kind
            && field == "COUNT"
        {
            let matched = match &target.kind {
                ExprKind::Ident(name) if !shadowed.contains(name) => counts.get(name).copied(),
                ExprKind::Field { target: pkg, field: ename } => {
                    let qual = match &pkg.kind {
                        ExprKind::Ident(p) if !shadowed.contains(p) => Some(format!("{}.{}", p, ename)),
                        _ => None,
                    };
                    qual.as_deref()
                        .and_then(|q| counts.get(q).copied())
                        .or_else(|| counts.get(ename).copied())
                }
                _ => None,
            };
            if let Some(n) = matched {
                e.kind = ExprKind::Int(n);
                return;
            }
        }
        match &mut e.kind {
            ExprKind::Binary { left, right, .. }
            | ExprKind::Range { start: left, end: right }
            | ExprKind::Index { target: left, index: right } => {
                rw_expr(left, counts, shadowed);
                rw_expr(right, counts, shadowed);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Await(inner)
            | ExprKind::Old(inner)
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::ArrayRepeat { value: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. } => rw_expr(inner, counts, shadowed),
            ExprKind::Call { callee, args } => {
                rw_expr(callee, counts, shadowed);
                for a in args {
                    rw_expr(&mut a.value, counts, shadowed);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    rw_expr(v, counts, shadowed);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                rw_expr(base, counts, shadowed);
                for (_, v) in fields {
                    rw_expr(v, counts, shadowed);
                }
            }
            ExprKind::List(es) | ExprKind::Tuple(es) => {
                for x in es {
                    rw_expr(x, counts, shadowed);
                }
            }
            ExprKind::If { cond, then_block, else_branch } => {
                rw_expr(cond, counts, shadowed);
                rw_block(then_block, counts, shadowed);
                if let Some(eb) = else_branch {
                    rw_expr(eb, counts, shadowed);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                rw_expr(scrutinee, counts, shadowed);
                for a in arms {
                    if let Some(g) = &mut a.guard {
                        rw_expr(g, counts, shadowed);
                    }
                    rw_expr(&mut a.body, counts, shadowed);
                }
            }
            ExprKind::Block(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Wrapping(b)
            | ExprKind::Comptime(b) => rw_block(b, counts, shadowed),
            ExprKind::Lambda { params, body, .. } => {
                let mut inner = shadowed.clone();
                for p in params {
                    inner.insert(p.name.clone());
                }
                rw_expr(body, counts, &inner);
            }
            ExprKind::Quantifier { var, lo, hi, body, triggers, .. } => {
                rw_expr(lo, counts, shadowed);
                rw_expr(hi, counts, shadowed);
                let mut inner = shadowed.clone();
                inner.insert(var.clone());
                for t in triggers {
                    rw_expr(t, counts, &inner);
                }
                rw_expr(body, counts, &inner);
            }
            _ => {}
        }
    }
    fn rw_block(
        b: &mut Block,
        counts: &std::collections::BTreeMap<String, i64>,
        outer: &BTreeSet<String>,
    ) {
        let mut sh = outer.clone();
        for s in &mut b.stmts {
            match s {
                Stmt::Let { name, value, .. } => {
                    rw_expr(value, counts, &sh);
                    sh.insert(name.clone());
                }
                Stmt::LetTuple { names, value, .. } => {
                    rw_expr(value, counts, &sh);
                    for n in names {
                        sh.insert(n.clone());
                    }
                }
                Stmt::LetRecord { fields, value, .. } => {
                    rw_expr(value, counts, &sh);
                    for (_, bname, _) in fields {
                        if bname != "_" {
                            sh.insert(bname.clone());
                        }
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    rw_expr(target, counts, &sh);
                    rw_expr(value, counts, &sh);
                }
                Stmt::Expr { expr, .. } => rw_expr(expr, counts, &sh),
                Stmt::Return { value: Some(v), .. } => rw_expr(v, counts, &sh),
                Stmt::Break { value: Some(v), .. } => rw_expr(v, counts, &sh),
                Stmt::Assert { cond, proof, .. } => {
                    rw_expr(cond, counts, &sh);
                    if let Some(p) = proof {
                        rw_block(p, counts, &sh);
                    }
                }
                Stmt::While { cond, invariants, decreases, body, .. } => {
                    rw_expr(cond, counts, &sh);
                    for inv in invariants {
                        rw_expr(inv, counts, &sh);
                    }
                    if let Some(d) = decreases {
                        rw_expr(d, counts, &sh);
                    }
                    rw_block(body, counts, &sh);
                }
                Stmt::For { binding, iter, step, invariants, decreases, body, .. } => {
                    rw_expr(iter, counts, &sh);
                    if let Some(st) = step {
                        rw_expr(st, counts, &sh);
                    }
                    let mut inner = sh.clone();
                    match binding {
                        ForBinding::Ident(n) => {
                            inner.insert(n.clone());
                        }
                        ForBinding::Tuple(ns) => {
                            for n in ns {
                                inner.insert(n.clone());
                            }
                        }
                    }
                    for inv in invariants {
                        rw_expr(inv, counts, &inner);
                    }
                    if let Some(d) = decreases {
                        rw_expr(d, counts, &inner);
                    }
                    rw_block(body, counts, &inner);
                }
                Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. }
                | Stmt::Ghost { body, .. } => rw_block(body, counts, &sh),
                _ => {}
            }
        }
        if let Some(t) = &mut b.tail {
            rw_expr(t, counts, &sh);
        }
    }
    fn rw_fn(f: &mut FnDecl, counts: &std::collections::BTreeMap<String, i64>) {
        let sh: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        for p in &mut f.params {
            if let Some(pred) = &mut p.predicate {
                rw_expr(pred, counts, &sh);
            }
            if let Some(def) = &mut p.default {
                rw_expr(def, counts, &BTreeSet::new());
            }
        }
        for r in &mut f.requires {
            rw_expr(r, counts, &sh);
        }
        for e in &mut f.ensures {
            rw_expr(e, counts, &sh);
        }
        for d in &mut f.decreases {
            rw_expr(d, counts, &sh);
        }
        rw_block(&mut f.body, counts, &sh);
    }
    let empty = BTreeSet::new();
    for item in &mut program.items {
        match item {
            Item::Fn(f) => rw_fn(f, &counts),
            Item::Impl(imp) => {
                for m in &mut imp.methods {
                    rw_fn(m, &counts);
                }
            }
            Item::Const(c) => rw_expr(&mut c.value, &counts, &empty),
            Item::Record(r) => {
                for w in &mut r.where_clauses {
                    rw_expr(w, &counts, &empty);
                }
            }
            _ => {}
        }
    }
}

/// Synthesizes zero-cost `ToJson` & `FromJson` impls for `@distinct @derive(Json)` types (`D-54`)
/// whenever `std.encoding.json` (`ToJson` / `FromJson`) is present in `program.items`.
pub(crate) fn expand_distinct_json_derives(
    program: &mut Program,
    prov_out: &mut BTreeMap<crate::NodeId, crate::NodeProvenance>,
    next_prov_id: &mut u32,
) {
    let mut has_to_json_iface = false;
    let mut has_from_json_iface = false;
    let mut existing_impls: BTreeSet<(String, String)> = BTreeSet::new();
    let mut aliases: BTreeMap<String, TypeAliasDecl> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Interface(i) => {
                let short = i.name.rsplit('.').next().unwrap_or(i.name.as_str());
                if short == "ToJson" {
                    has_to_json_iface = true;
                } else if short == "FromJson" {
                    has_from_json_iface = true;
                }
            }
            Item::Impl(imp) => {
                if let Some(iface) = &imp.interface {
                    let iname = iface.display_name();
                    let short = iname.rsplit('.').next().unwrap_or(iname.as_str()).to_string();
                    existing_impls.insert((imp.target_ty.display_name(), short));
                }
            }
            Item::TypeAlias(ta) => {
                aliases.insert(ta.name.clone(), ta.clone());
            }
            _ => {}
        }
    }
    if !has_to_json_iface && !has_from_json_iface {
        return;
    }
    let mut generated: Vec<Item> = Vec::new();
    for item in &program.items {
        let Item::TypeAlias(ta) = item else { continue };
        if !ta.is_distinct || !ta.type_params.is_empty() || !ta.has_distinct_derive("Json") {
            continue;
        }
        let mut base = ta.base.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = &base
                && args.is_empty()
                && let Some(next) = aliases.get(name)
                && !next.is_distinct
            {
                base = next.base.clone();
                continue;
            }
            break;
        }
        let base_name = base.display_name();
        let tname = &ta.name;
        let is_int = matches!(
            base_name.as_str(),
            "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "ISize" | "USize" | "Byte"
        );
        let is_float = matches!(base_name.as_str(), "Float" | "Float64" | "Float32");
        let mut src = String::new();
        if has_to_json_iface && !existing_impls.contains(&(tname.clone(), "ToJson".into())) {
            let body = if is_int {
                if base_name == "Int" || base_name == "Int64" {
                    "JInt(self.raw())".to_string()
                } else if base_name == "UInt64" || base_name == "USize" {
                    "JInt(self.raw().wrapping_as(Int))".to_string()
                } else {
                    "JInt(self.raw().as(Int))".to_string()
                }
            } else if is_float {
                if base_name == "Float" || base_name == "Float64" {
                    "JFloat(self.raw())".to_string()
                } else {
                    "JFloat(self.raw().as(Float))".to_string()
                }
            } else if base_name == "Bool" {
                "JBool(self.raw())".to_string()
            } else if base_name == "Text" {
                "JStr(self.raw())".to_string()
            } else {
                "self.raw().to_json()".to_string()
            };
            src.push_str(&format!(
                "impl ToJson for {tname} {{\n    pub pure fn to_json(self) JsonValue {{\n        {body}\n    }}\n}}\n"
            ));
        }
        if has_from_json_iface && !existing_impls.contains(&(tname.clone(), "FromJson".into())) {
            let wrap_val = |v_expr: &str| -> String {
                if let Some(pred) = &ta.predicate {
                    let psrc = crate::comptime::hygiene::format_expr_src(pred).replace("self", "__v");
                    format!(
                        "{{\n                let __v {base_name} = {v_expr}\n                if {psrc} {{ Ok({tname}.from(__v)) }} else {{ Err(JsonError {{ pos = 0, message = \"refinement check failed for `{tname}`\" }}) }}\n            }}"
                    )
                } else {
                    format!("Ok({tname}.from({v_expr}))")
                }
            };
            let body = if is_int {
                let cast = if base_name == "Int" {
                    "__n".to_string()
                } else {
                    format!("__n.as!({base_name})")
                };
                format!(
                    "match v.as_int() {{\n            Some(__n) => {}\n            None => Err(JsonError {{ pos = 0, message = \"expected integer for `{tname}`\" }})\n        }}",
                    wrap_val(&cast)
                )
            } else if is_float {
                let cast = if base_name == "Float" || base_name == "Float64" {
                    "__f".to_string()
                } else {
                    format!("__f.wrapping_as({base_name})")
                };
                format!(
                    "match v.as_float() {{\n            Some(__f) => {}\n            None => Err(JsonError {{ pos = 0, message = \"expected number for `{tname}`\" }})\n        }}",
                    wrap_val(&cast)
                )
            } else if base_name == "Bool" {
                format!(
                    "match v.as_bool() {{\n            Some(__b) => {}\n            None => Err(JsonError {{ pos = 0, message = \"expected boolean for `{tname}`\" }})\n        }}",
                    wrap_val("__b")
                )
            } else if base_name == "Text" {
                format!(
                    "match v.as_str() {{\n            Some(__s) => {}\n            None => Err(JsonError {{ pos = 0, message = \"expected string for `{tname}`\" }})\n        }}",
                    wrap_val("__s")
                )
            } else {
                format!(
                    "match {base_name}.from_json(v) {{\n            Ok(__inner) => {}\n            Err(__e) => Err(__e)\n        }}",
                    wrap_val("__inner")
                )
            };
            src.push_str(&format!(
                "impl FromJson for {tname} {{\n    pub pure fn from_json(v JsonValue) Result[{tname}, JsonError] {{\n        {body}\n    }}\n}}\n"
            ));
        }
        if !src.is_empty()
            && let Ok(parsed) = crate::parse_with_file_id(&src, 0)
        {
            let mut items = parsed.items;
            crate::mark_expanded_items_provenance(
                &mut items,
                ta.span,
                None,
                prov_out,
                next_prov_id,
            );
            generated.extend(items);
        }
    }
    program.items.extend(generated);
}

fn subst_self_ident_expr(expr: &Expr, replacement: &str) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Ident(s) if s == "self" => ExprKind::Ident(replacement.to_string()),
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(subst_self_ident_expr(left, replacement)),
            right: Box::new(subst_self_ident_expr(right, replacement)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(subst_self_ident_expr(inner, replacement)),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(subst_self_ident_expr(callee, replacement)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_self_ident_expr(&a.value, replacement),
                })
                .collect(),
        },
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(subst_self_ident_expr(target, replacement)),
            field: field.clone(),
        },
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(subst_self_ident_expr(target, replacement)),
            index: Box::new(subst_self_ident_expr(index, replacement)),
        },
        ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
            target: Box::new(subst_self_ident_expr(target, replacement)),
            index: *index,
        },
        ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
            expr: Box::new(subst_self_ident_expr(inner, replacement)),
            ty: ty.clone(),
            mode: *mode,
        },
        ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
            scrutinee: Box::new(subst_self_ident_expr(scrutinee, replacement)),
            patterns: patterns.clone(),
        },
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => ExprKind::If {
            cond: Box::new(subst_self_ident_expr(cond, replacement)),
            then_block: Block {
                stmts: then_block.stmts.clone(),
                tail: then_block
                    .tail
                    .as_ref()
                    .map(|t| Box::new(subst_self_ident_expr(t, replacement))),
                span: then_block.span,
            },
            else_branch: else_branch
                .as_ref()
                .map(|e| Box::new(subst_self_ident_expr(e, replacement))),
        },
        ExprKind::List(elems) => ExprKind::List(
            elems
                .iter()
                .map(|e| subst_self_ident_expr(e, replacement))
                .collect(),
        ),
        ExprKind::Tuple(elems) => ExprKind::Tuple(
            elems
                .iter()
                .map(|e| subst_self_ident_expr(e, replacement))
                .collect(),
        ),
        other => other.clone(),
    };
    Expr {
        kind,
        span: expr.span,
        id: Default::default(),
    }
}

/// Auto-synthesizes `pub pure fn try_from(v Base) Option[T]` on every `@distinct ... where` type
/// (`D-64a`) unless an explicit user `try_from` method is already declared in `impl T { ... }`.
fn expr_contains_any_call(expr: &Expr) -> bool {
    struct CallFinder(bool);
    impl<'ast> crate::ast_visit::AstVisitor<'ast> for CallFinder {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            if matches!(expr.kind, ExprKind::Call { .. }) {
                self.0 = true;
                return;
            }
            crate::ast_visit::walk_expr(self, expr);
        }
        fn visit_block(&mut self, block: &'ast Block) {
            if !block.stmts.is_empty() {
                self.0 = true;
                return;
            }
            crate::ast_visit::walk_block(self, block);
        }
    }
    let mut finder = CallFinder(false);
    crate::ast_visit::AstVisitor::visit_expr(&mut finder, expr);
    finder.0
}

pub(crate) fn expand_distinct_try_from(
    program: &mut Program,
    prov_out: &mut BTreeMap<crate::NodeId, crate::NodeProvenance>,
    next_prov_id: &mut u32,
) {
    let mut existing_try_from: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        if let Item::Impl(imp) = item
            && imp.interface.is_none()
            && imp.methods.iter().any(|m| m.name == "try_from")
        {
            if let TypeExpr::Named { name, .. } = &imp.target_ty {
                existing_try_from.insert(name.clone());
            }
        }
    }

    let mut generated: Vec<Item> = Vec::new();
    for item in &program.items {
        let Item::TypeAlias(ta) = item else { continue };
        if !ta.is_distinct {
            continue;
        }
        let Some(pred) = &ta.predicate else { continue };
        if existing_try_from.contains(&ta.name) {
            continue;
        }

        let sp = ta.span;
        let tp_args: Vec<TypeExpr> = ta
            .type_params
            .iter()
            .map(|tp| TypeExpr::Named {
                name: tp.clone(),
                version: None,
                args: Vec::new(),
                span: sp,
            })
            .collect();
        let target_ty = TypeExpr::Named {
            name: ta.name.clone(),
            version: None,
            args: tp_args.clone(),
            span: sp,
        };
        let ret_ty = TypeExpr::Named {
            name: "Option".into(),
            version: None,
            args: vec![target_ty.clone()],
            span: sp,
        };

        let param_name = "v".to_string();
        let cond_expr = subst_self_ident_expr(pred, &param_name);

        let type_ref = if tp_args.is_empty() {
            Expr {
                kind: ExprKind::Ident(ta.name.clone()),
                span: sp,
                id: Default::default(),
            }
        } else {
            Expr {
                kind: ExprKind::GenericInst {
                    expr: Box::new(Expr {
                        kind: ExprKind::Ident(ta.name.clone()),
                        span: sp,
                        id: Default::default(),
                    }),
                    type_args: tp_args,
                },
                span: sp,
                id: Default::default(),
            }
        };
        let from_call = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Field {
                        target: Box::new(type_ref),
                        field: "from".into(),
                    },
                    span: sp,
                    id: Default::default(),
                }),
                args: vec![CallArg {
                    name: None,
                    value: Expr {
                        kind: ExprKind::Ident(param_name.clone()),
                        span: sp,
                        id: Default::default(),
                    },
                }],
            },
            span: sp,
            id: Default::default(),
        };
        let some_call = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("Some".into()),
                    span: sp,
                    id: Default::default(),
                }),
                args: vec![CallArg {
                    name: None,
                    value: from_call,
                }],
            },
            span: sp,
            id: Default::default(),
        };
        let none_expr = Expr {
            kind: ExprKind::Ident("None".into()),
            span: sp,
            id: Default::default(),
        };
        let body_expr = Expr {
            kind: ExprKind::If {
                cond: Box::new(cond_expr),
                then_block: Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(some_call)),
                    span: sp,
                },
                else_branch: Some(Box::new(none_expr)),
            },
            span: sp,
            id: Default::default(),
        };

        let mut method_attrs = Vec::new();
        if ta.attrs.iter().any(|a| a.name == "layout.niche") && !expr_contains_any_call(pred) {
            method_attrs.push(Attr {
                name: "mem.no_heap".to_string(),
                source_name: Some("mem.no_heap".to_string()),
                args: Vec::new(),
                span: sp,
            });
        }
        let method = FnDecl {
            attrs: method_attrs,
            is_pub: ta.is_pub,
            is_pub_pkg: ta.is_pub_pkg,
            is_pure: true,
            is_async: false,
            is_test: false,
            is_unsafe: false,
            is_comptime: false,
            is_ghost: false,
            name: "try_from".into(),
            type_params: Vec::new(),
            type_param_bounds: BTreeMap::new(),
            type_param_where: BTreeMap::new(),
            params: vec![ParamDecl {
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                name: param_name,
                ty: ta.base.clone(),
                predicate: None,
                default: None,
                span: sp,
            }],
            ret_ty: Some(ret_ty),
            effects: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: Vec::new(),
            body: Block {
                stmts: Vec::new(),
                tail: Some(Box::new(body_expr)),
                span: sp,
            },
            span: sp,
        };

        let mut items = vec![Item::Impl(ImplDecl {
            attrs: Vec::new(),
            type_params: ta.type_params.clone(),
            type_param_bounds: ta.type_param_bounds.clone(),
            type_param_where: ta.type_param_where.clone(),
            interface: None,
            target_ty,
            assoc_bindings: Vec::new(),
            methods: vec![method],
            span: sp,
        })];
        crate::mark_expanded_items_provenance(&mut items, sp, None, prov_out, next_prov_id);
        generated.extend(items);
    }
    program.items.extend(generated);
}
