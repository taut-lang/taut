//! Thin `@derive(...)` compatibility shim (ADR-0005).
//!
//! All standard derive implementations (`Eq`, `Hash`, `Display`, `ToJson`, `FromJson`,
//! `JsonSchema`, `SqlDdl`) now live in pure-Taut stdlib modules (`std/core/ops.taut`,
//! `std/encoding/json.taut`, `std/db/ddl.taut`) as `@derive_impl(Trait)` compile-time
//! metaprogramming generators.
//!
//! This module retains zero hardcoded Rust AST builders: it only supplies a minimal
//! pure-Taut `@derive_impl(Eq, Hash)` fallback for standalone snippet tests that use
//! `@derive(Eq, Hash)` without importing `std/core/ops.taut`.

use crate::ast::*;
use std::collections::{BTreeMap, BTreeSet};

const CORE_EQ_HASH_FALLBACK_TN: &str = r#"
comptime fn __core_is_prim_eq(bt Text) Bool {
    bt == "Int" || bt == "Int8" || bt == "Int16" || bt == "Int32" || bt == "Int64" ||
        bt == "UInt8" || bt == "UInt16" || bt == "UInt32" || bt == "UInt64" ||
        bt == "ISize" || bt == "USize" || bt == "Byte" ||
        bt == "Float" || bt == "Float32" || bt == "Float64" ||
        bt == "Bool" || bt == "Text"
}

@derive_impl(Eq)
comptime fn __core_derive_eq(info TypeInfo) Text {
    if info.kind != "Record" || len(info.type_params) > 0 {
        return ""
    }
    var expr = ""
    var i = 0
    while i < len(info.fields) {
        let f = info.fields[i]
        if i > 0 {
            expr = expr ++ " && "
        }
        if __core_is_prim_eq(f.base_ty) {
            expr = expr ++ "self." ++ f.name ++ " == other." ++ f.name
        } else {
            expr = expr ++ "self." ++ f.name ++ ".eq(other." ++ f.name ++ ")"
        }
        i += 1
    }
    if len(expr) == 0 {
        expr = "true"
    }
    "impl Eq for " ++ info.name ++ " {\n" ++
        "    pub pure fn eq(self, other " ++ info.name ++ ") Bool {\n" ++
        "        " ++ expr ++ "\n" ++
        "    }\n" ++
        "}\n"
}

@derive_impl(Hash)
comptime fn __core_derive_hash(info TypeInfo) Text {
    if info.kind != "Record" || len(info.type_params) > 0 {
        return ""
    }
    var body = "        var __h = 2166136261\n"
    var i = 0
    while i < len(info.fields) {
        let f = info.fields[i]
        body = body ++ "        __h = (__h ^ self." ++ f.name ++ ".hash()).wrapping_mul(16777619)\n"
        i += 1
    }
    body = body ++ "        __h & 9223372036854775807\n"
    "impl Hash for " ++ info.name ++ " {\n" ++
        "    pub pure fn hash(self) Int {\n" ++
        body ++
        "    }\n" ++
        "}\n"
}

@derive_impl(Default)
comptime fn __core_derive_default(info TypeInfo) Text {
    if info.kind != "Record" || len(info.type_params) > 0 {
        return ""
    }
    var body = ""
    var i = 0
    while i < len(info.fields) {
        let f = info.fields[i]
        if i > 0 {
            body = body ++ ", "
        }
        let bt = f.base_ty
        let parts = type_generic_parts(bt)
        let h = parts.head
        let v = if f.has_default {
            f.default_src
        } else if h == "List" {
            "[]"
        } else if h == "Option" {
            "None"
        } else if h == "Int" || h == "Int64" || h == "ISize" {
            "0"
        } else if h == "Int8" || h == "Int16" || h == "Int32" || h == "UInt8" || h == "UInt16" || h == "UInt32" || h == "UInt64" || h == "USize" || h == "Byte" {
            "(0 as " ++ h ++ ")"
        } else if h == "Float" || h == "Float64" {
            "0.0"
        } else if h == "Float32" {
            "0.0f32"
        } else if h == "Bool" {
            "false"
        } else if h == "Text" {
            "\"\""
        } else if h == "Bytes" {
            "bytes_new(0)"
        } else {
            f.ty ++ ".default()"
        }
        body = body ++ f.name ++ " = " ++ v
        i += 1
    }
    "impl Default for " ++ info.name ++ " {\n" ++
        "    pub pure fn default() " ++ info.name ++ " {\n" ++
        "        " ++ info.name ++ " { " ++ body ++ " }\n" ++
        "    }\n" ++
        "}\n"
}

@derive_impl(Display)
comptime fn __core_derive_display(info TypeInfo) Text {
    if info.kind != "Record" || len(info.type_params) > 0 {
        return ""
    }
    var expr = "\"" ++ info.name ++ "(\""
    var i = 0
    while i < len(info.fields) {
        let f = info.fields[i]
        let sep = if i > 0 { ", " } else { "" }
        expr = expr ++ " ++ \"" ++ sep ++ f.name ++ "=\" ++ self." ++ f.name ++ ".display()"
        i += 1
    }
    expr = expr ++ " ++ \")\""
    "impl Display for " ++ info.name ++ " {\n" ++
        "    pub pure fn display(self) Text {\n" ++
        "        " ++ expr ++ "\n" ++
        "    }\n" ++
        "}\n"
}

@derive_impl(FromRepr)
comptime fn __core_derive_from_repr(info TypeInfo) Text {
    if info.kind != "Enum" || !info.is_unit_enum || len(info.type_params) > 0 {
        compile_error_at(info.span, "E0216", "`@derive(FromRepr)` requires a non-generic unit enum (found `" ++ info.name ++ "`)")
        return ""
    }
    let h = buf_new()
    discard buf_push_str(h, "impl " ++ info.name ++ " {\n    pub pure fn from_int(v Int) Option[" ++ info.name ++ "] {\n        match v {\n")
    for vi in 0..len(info.variant_infos) {
        let v = info.variant_infos[vi]
        discard buf_push_str(h, "            " ++ Text.from_int(v.discriminant) ++ " => Some(" ++ info.name ++ "." ++ v.name ++ ")\n")
    }
    discard buf_push_str(h, "            _ => None\n        }\n    }\n}\n")
    buf_finish(h)
}

@derive_impl(Name)
comptime fn __core_derive_name(info TypeInfo) Text {
    if info.kind != "Enum" {
        compile_error_at(info.span, "E0216", "`@derive(Name)` requires an enum (found `" ++ info.name ++ "`)")
        return ""
    }
    let h = buf_new()
    if len(info.type_params) == 0 {
        discard buf_push_str(h, "impl " ++ info.name ++ " {\n")
    } else {
        let tp = buf_new()
        for i in 0..len(info.type_params) {
            if i > 0 { discard buf_push_str(tp, ", ") }
            discard buf_push_str(tp, info.type_params[i])
        }
        let tps = buf_finish(tp)
        discard buf_push_str(h, "impl[" ++ tps ++ "] " ++ info.name ++ "[" ++ tps ++ "] {\n")
    }
    discard buf_push_str(h, "    pub pure fn name(self) Text {\n        match self {\n")
    for vi in 0..len(info.variant_infos) {
        let v = info.variant_infos[vi]
        if v.payload_count == 0 {
            discard buf_push_str(h, "            " ++ info.name ++ "." ++ v.name ++ " => \"" ++ v.name ++ "\"\n")
        } else {
            let pt = buf_new()
            for pi in 0..v.payload_count {
                if pi > 0 { discard buf_push_str(pt, ", ") }
                discard buf_push_str(pt, "_")
            }
            discard buf_push_str(h, "            " ++ info.name ++ "." ++ v.name ++ "(" ++ buf_finish(pt) ++ ") => \"" ++ v.name ++ "\"\n")
        }
    }
    discard buf_push_str(h, "        }\n    }\n}\n")
    buf_finish(h)
}
"#;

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

/// Expand any remaining unexpanded `@derive(Eq, Hash)` on standalone programs that did not
/// import `std/core/ops.taut`, delegating directly to the pure-Taut `@derive_impl` evaluator.
pub fn expand_derives(program: &mut Program) {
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

    let mut existing_ifaces: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        if let Item::Interface(iface) = item {
            existing_ifaces.insert(iface.name.clone());
        }
    }

    let mut needed_traits: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        let (name, attrs) = match item {
            Item::Record(r) => (&r.name, &r.attrs),
            Item::Enum(e) => (&e.name, &e.attrs),
            _ => continue,
        };
        for d in extract_derives(attrs) {
            let needs = match d.as_str() {
                "Eq" | "Hash" | "Default" | "Display" => {
                    !existing_impls.contains(&(name.clone(), d.clone()))
                }
                "FromRepr" => !existing_inherent_methods.contains(&(name.clone(), "from_int".into())),
                "Name" => !existing_inherent_methods.contains(&(name.clone(), "name".into())),
                _ => false,
            };
            if needs {
                needed_traits.insert(d);
            }
        }
    }

    if needed_traits.is_empty() {
        return;
    }

    let mut iface_stubs = String::new();
    if needed_traits.contains("Eq") && !existing_ifaces.contains("Eq") {
        iface_stubs.push_str("pub interface Eq { pure fn eq(self, other Self) Bool }\n");
    }
    if needed_traits.contains("Hash") && !existing_ifaces.contains("Hash") {
        iface_stubs.push_str("pub interface Hash { pure fn hash(self) Int }\n");
    }
    if needed_traits.contains("Default") && !existing_ifaces.contains("Default") {
        iface_stubs.push_str("pub interface Default { pure fn default() Self }\n");
    }
    if needed_traits.contains("Display") && !existing_ifaces.contains("Display") {
        iface_stubs.push_str("pub interface Display { pure fn display(self) Text }\n");
    }
    if !iface_stubs.is_empty() {
        if let Ok(stub_prog) = crate::parser::parse_with_file_id(&iface_stubs, 0) {
            program.items.extend(stub_prog.items);
        }
    }

    if let Ok(fallback) = crate::parser::parse_with_file_id(CORE_EQ_HASH_FALLBACK_TN, 0) {
        let orig_comptime_len = program.comptime_items.len();
        program.items.extend(fallback.items);
        let _ = crate::comptime::expand_comptime_and_macros(program);
        // Strip internal fallback helpers from comptime_items so LSP symbol lists stay clean.
        program.comptime_items.truncate(orig_comptime_len);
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
                if base_name == "Int" {
                    "JInt(self.raw())".to_string()
                } else {
                    "JInt(self.raw() as Int)".to_string()
                }
            } else if is_float {
                if base_name == "Float" || base_name == "Float64" {
                    "JFloat(self.raw())".to_string()
                } else {
                    "JFloat(self.raw() as Float)".to_string()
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
                let cast = if base_name == "Int" { "__n".to_string() } else { format!("__n as {base_name}") };
                format!(
                    "match v.as_int() {{\n            Some(__n) => {}\n            None => Err(JsonError {{ pos = 0, message = \"expected integer for `{tname}`\" }})\n        }}",
                    wrap_val(&cast)
                )
            } else if is_float {
                let cast = if base_name == "Float" || base_name == "Float64" { "__f".to_string() } else { format!("__f as {base_name}") };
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
