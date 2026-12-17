//! Pure-Taut Schema Evolution Bridge (`D-75` Stage 1) — Extracts canonical `ProgramSchema`
//! JSON from parsed Taut ASTs, proves `@evolve.migration` lenses and non-trivial `where`
//! implications via the real compiler verifier (`taut_verify::check_program`), and delegates
//! evolution analysis, lockfile chaining, and Expand-Contract SQL emission to
//! `packages/taut-evolve/main.taut`.

use super::pure_tools::{ensure_pure_tool_bin, make_unique_temp_dir};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;
use taut_syntax::ast_helpers::{
    IntRangeBounds, attr_int, attr_str_list, attr_str_or_ident, extract_int_bounds_for_var,
};
use taut_syntax::*;
use taut_verify::evolve_lens::{
    default_expr_to_sql, make_derive_eq_attr, rewrite_versioned_block, rewrite_versioned_expr,
    rewrite_versioned_ty, synthesize_lens_law_theorems,
};

fn is_user_file(prog: &Program, file_id: u32) -> bool {
    if file_id == 0 {
        return true;
    }
    if prog.file_packages.get(file_id as usize).copied() == Some(1) {
        return true;
    }
    prog.source_files
        .get(file_id as usize)
        .is_some_and(|p| !p.contains("/std/") && !p.starts_with("std/"))
}

fn strip_receiver_prefix(raw: &str, param_names: &[String]) -> String {
    let segs: Vec<&str> = raw.split('.').collect();
    if segs.len() >= 2 && param_names.iter().any(|p| p == segs[0]) {
        segs[1..].join(".")
    } else {
        raw.to_string()
    }
}

fn collect_aliases(prog: &Program) -> BTreeMap<String, TypeAliasDecl> {
    let mut map = BTreeMap::new();
    for item in &prog.items {
        if let Item::TypeAlias(ta) = item {
            if ta.type_params.is_empty() {
                map.insert(ta.name.clone(), ta.clone());
            }
        }
    }
    map
}

fn resolve_type_display(ty: &TypeExpr, aliases: &BTreeMap<String, TypeAliasDecl>) -> String {
    let mut cur = ty;
    for _ in 0..16 {
        if let TypeExpr::Named { name, args, .. } = cur {
            if args.is_empty() {
                if let Some(ta) = aliases.get(name) {
                    cur = &ta.base;
                    continue;
                }
            }
        }
        break;
    }
    match cur {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                name.clone()
            } else {
                let inner: Vec<String> = args.iter().map(|a| resolve_type_display(a, aliases)).collect();
                format!("{}[{}]", name, inner.join(", "))
            }
        }
        _ => cur.display_name(),
    }
}

fn entity_id_and_version(r: &RecordDecl) -> Option<(String, i64)> {
    if r.attrs.iter().any(|a| a.name == "evolve.archive") {
        return None;
    }
    let attr = r.attrs.iter().find(|a| a.name == "evolve.schema")?;
    let mut eid = r.name.clone();
    let mut ver: i64 = 1;
    for arg in &attr.args {
        match arg.key.as_deref() {
            None | Some("id") | Some("entity") => {
                if let Some(s) = attr_str_or_ident(&arg.value) {
                    eid = s;
                }
            }
            Some("version") => {
                if let Some(v) = attr_int(&arg.value) {
                    ver = v.max(1);
                }
            }
            _ => {}
        }
    }
    Some((eid, ver))
}

fn collect_schema_entities(prog: &Program) -> Vec<(String, i64, &RecordDecl)> {
    let mut out = Vec::new();
    for item in &prog.items {
        if let Item::Record(r) = item {
            if let Some((eid, ver)) = entity_id_and_version(r) {
                out.push((eid, ver, r));
            }
        }
    }
    out
}

fn strip_evolve_attrs_record(mut r: RecordDecl, new_name: &str) -> RecordDecl {
    r.name = new_name.to_string();
    r.is_pub = true;
    r.attrs.retain(|a| !a.name.starts_with("evolve."));
    if !r.attrs.iter().any(|a| a.name == "derive") {
        r.attrs.push(make_derive_eq_attr());
    }
    for f in &mut r.fields {
        f.is_pub = true;
        f.attrs.retain(|a| !a.name.starts_with("evolve."));
    }
    r
}

struct VerifiedLensInfo {
    entity_id: String,
    from_ver: String,
    to_ver: String,
    totality_proved: bool,
    roundtrip_proved: bool,
    reup_proved: Option<bool>,
    retained_fields: Vec<String>,
    allow_loss_fields: Vec<String>,
    details: Vec<String>,
}

/// Proves `@evolve.migration` lenses (`totality`, `roundtrip`, `reup`) using the real
/// compiler verifier `taut_verify::check_program`.
fn verify_migration_lenses(v1: &Program, v2: &Program) -> Vec<VerifiedLensInfo> {
    let v1_ents = collect_schema_entities(v1);
    let v2_ents = collect_schema_entities(v2);
    let all_v2_fns: BTreeMap<String, &FnDecl> = v2
        .items
        .iter()
        .filter_map(|it| match it {
            Item::Fn(f) => Some((f.name.clone(), f)),
            _ => None,
        })
        .collect();

    let mut out = Vec::new();
    for item in &v2.items {
        let Item::Fn(up_fn) = item else { continue };
        let Some(attr) = up_fn.attrs.iter().find(|a| a.name == "evolve.migration") else {
            continue;
        };

        let mut entity_key = String::new();
        let mut from_ver = "v1".to_string();
        let mut to_ver = "v2".to_string();
        let mut down_name: Option<String> = None;
        let mut reup_name: Option<String> = None;
        let mut retained = Vec::new();
        let mut allow_loss = Vec::new();

        for arg in &attr.args {
            match arg.key.as_deref() {
                Some("entity") | None if entity_key.is_empty() => {
                    if let Some(s) = attr_str_or_ident(&arg.value) {
                        entity_key = s;
                    }
                }
                Some("from") => {
                    if let Some(s) = attr_str_or_ident(&arg.value) {
                        from_ver = s;
                    }
                }
                Some("to") => {
                    if let Some(s) = attr_str_or_ident(&arg.value) {
                        to_ver = s;
                    }
                }
                Some("down") => down_name = attr_str_or_ident(&arg.value),
                Some("reup") => reup_name = attr_str_or_ident(&arg.value),
                Some("retain") | Some("retain_down") | Some("retain_up") | Some("retain_reup") => {
                    if let Some(fs) = attr_str_list(&arg.value) {
                        retained.extend(fs);
                    }
                }
                Some("allow_loss") | Some("allow_loss_down") | Some("allow_loss_up") | Some("allow_loss_reup") => {
                    if let Some(fs) = attr_str_list(&arg.value) {
                        allow_loss.extend(fs);
                    }
                }
                _ => {}
            }
        }

        let Some((eid, _, rec2)) = v2_ents
            .iter()
            .find(|(eid, _, r)| r.name == entity_key || eid == &entity_key)
        else {
            continue;
        };
        let Some((_, _, rec1)) = v1_ents.iter().find(|(e1, _, _)| e1 == eid) else {
            continue;
        };

        let down_fn = down_name.as_deref().and_then(|n| all_v2_fns.get(n).copied());
        let reup_fn = reup_name.as_deref().and_then(|n| all_v2_fns.get(n).copied());

        for f_opt in [Some(up_fn), down_fn, reup_fn] {
            if let Some(f) = f_opt {
                let pnames: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
                for a in &f.attrs {
                    if a.name == "evolve.retain" {
                        for arg in &a.args {
                            if let Some(xs) = attr_str_list(&arg.value) {
                                for x in xs {
                                    retained.push(strip_receiver_prefix(&x, &pnames));
                                }
                            }
                        }
                    } else if a.name == "evolve.allow_loss" {
                        for arg in &a.args {
                            if let Some(xs) = attr_str_list(&arg.value) {
                                for x in xs {
                                    allow_loss.push(strip_receiver_prefix(&x, &pnames));
                                }
                            }
                        }
                    }
                }
            }
        }
        retained.sort();
        retained.dedup();
        allow_loss.sort();
        allow_loss.dedup();

        let v1_name = format!("__EvV1_{}", rec1.name);
        let v2_name = format!("__EvV2_{}", rec2.name);
        let empty_ren = BTreeMap::new();
        let mut items: Vec<Item> = Vec::new();
        let r1_stripped = strip_evolve_attrs_record((*rec1).clone(), &v1_name);
        let r2_stripped = strip_evolve_attrs_record((*rec2).clone(), &v2_name);
        items.push(Item::Record(r1_stripped.clone()));
        items.push(Item::Record(r2_stripped.clone()));

        let mut rw_up: Option<FnDecl> = None;
        let mut rw_down: Option<FnDecl> = None;
        let mut rw_reup: Option<FnDecl> = None;

        for it in &v2.items {
            match it {
                Item::Record(r) if r.name != rec2.name => {
                    items.push(Item::Record(strip_evolve_attrs_record(r.clone(), &r.name)));
                }
                Item::Enum(e) => items.push(Item::Enum(e.clone())),
                Item::TypeAlias(ta) => items.push(Item::TypeAlias(ta.clone())),
                Item::Fn(f) if f.is_pure => {
                    let mut fc = f.clone();
                    fc.attrs.retain(|a| !a.name.starts_with("evolve."));
                    for p in &mut fc.params {
                        rewrite_versioned_ty(&mut p.ty, &rec2.name, &from_ver, &to_ver, &v1_name, &v2_name);
                    }
                    if let Some(rt) = &mut fc.ret_ty {
                        rewrite_versioned_ty(rt, &rec2.name, &from_ver, &to_ver, &v1_name, &v2_name);
                    }
                    rewrite_versioned_block(&mut fc.body, &rec2.name, &from_ver, &to_ver, &v1_name, &v2_name, &empty_ren);
                    if fc.name == up_fn.name {
                        rw_up = Some(fc.clone());
                    }
                    if down_fn.is_some_and(|d| d.name == fc.name) {
                        rw_down = Some(fc.clone());
                    }
                    if reup_fn.is_some_and(|r| r.name == fc.name) {
                        rw_reup = Some(fc.clone());
                    }
                    items.push(Item::Fn(fc));
                }
                _ => {}
            }
        }

        let mut base_prog = taut_syntax::parse("").unwrap();
        base_prog.items = items.clone();
        taut_syntax::assign_node_ids(&mut base_prog);
        let tot_rep = taut_verify::check_program(&base_prog);
        let totality_proved = up_fn.is_pure && tot_rep.ok;

        let mut details = Vec::new();
        for d in &tot_rep.diagnostics {
            details.push(format!("totality [{}]: {}", d.code, d.message));
        }

        let (roundtrip_proved, reup_proved) = if !totality_proved || down_fn.is_none() {
            (down_fn.is_none() && totality_proved, reup_fn.map(|_| false))
        } else if let (Some(u), Some(d)) = (rw_up.as_ref(), rw_down.as_ref()) {
            if let Some(theorems) = synthesize_lens_law_theorems(
                &r1_stripped,
                &r2_stripped,
                u,
                d,
                rw_reup.as_ref(),
                &retained,
            ) {
                let mut full_items = items;
                for th in theorems {
                    full_items.push(Item::Fn(th));
                }
                let mut full_prog = taut_syntax::parse("").unwrap();
                full_prog.items = full_items;
                taut_syntax::assign_node_ids(&mut full_prog);
                let full_rep = taut_verify::check_program(&full_prog);
                for d in &full_rep.diagnostics {
                    details.push(format!("lens [{}]: {}", d.code, d.message));
                }
                (full_rep.ok, reup_fn.map(|_| full_rep.ok))
            } else {
                details.push("lens: failed to synthesize beta-reduced roundtrip theorem".into());
                (false, reup_fn.map(|_| false))
            }
        } else {
            (false, reup_fn.map(|_| false))
        };

        out.push(VerifiedLensInfo {
            entity_id: eid.clone(),
            from_ver,
            to_ver,
            totality_proved,
            roundtrip_proved,
            reup_proved,
            retained_fields: retained,
            allow_loss_fields: allow_loss,
            details,
        });
    }
    out
}

/// Checks non-constant `where` refinement implications (e.g. `date_v1_buggy -> date_v2_fixed`)
/// using `taut_verify::check_program` for shared entities lacking a verified migration lens.
fn check_nontrivial_predicates(
    v1: &Program,
    v2: &Program,
    verified_lens_eids: &BTreeSet<String>,
) -> BTreeMap<String, String> {
    let mut failures = BTreeMap::new();
    let v1_ents = collect_schema_entities(v1);
    let v2_ents = collect_schema_entities(v2);

    let v1_fn_names: BTreeMap<String, String> = v1
        .items
        .iter()
        .filter_map(|it| match it {
            Item::Fn(f) if f.is_pure && is_user_file(v1, f.span.file_id) => {
                Some((f.name.clone(), format!("__ev1_{}", f.name)))
            }
            _ => None,
        })
        .collect();
    let v2_fn_names: BTreeMap<String, String> = v2
        .items
        .iter()
        .filter_map(|it| match it {
            Item::Fn(f) if f.is_pure && is_user_file(v2, f.span.file_id) => {
                Some((f.name.clone(), format!("__ev2_{}", f.name)))
            }
            _ => None,
        })
        .collect();

    for (eid, _, r1) in &v1_ents {
        if verified_lens_eids.contains(eid) {
            continue;
        }
        let Some((_, _, r2)) = v2_ents.iter().find(|(e2, _, _)| e2 == eid) else {
            continue;
        };
        let has_nontrivial = r2.where_clauses.iter().any(|w| {
            let mut b = IntRangeBounds::default();
            extract_int_bounds_for_var(w, "self", &mut b);
            b.has_non_const_pred
        }) || r2.fields.iter().any(|f| {
            f.predicate.as_ref().is_some_and(|p| {
                let mut b = IntRangeBounds::default();
                extract_int_bounds_for_var(p, "self", &mut b);
                b.has_non_const_pred
            })
        });
        if !has_nontrivial {
            continue;
        }

        let mut items: Vec<Item> = Vec::new();
        for it in &v1.items {
            if let Item::Fn(f) = it {
                if let Some(new_nm) = v1_fn_names.get(&f.name) {
                    let mut fc = f.clone();
                    fc.name = new_nm.clone();
                    fc.attrs.retain(|a| !a.name.starts_with("evolve."));
                    rewrite_versioned_block(&mut fc.body, "", "", "", "", "", &v1_fn_names);
                    items.push(Item::Fn(fc));
                }
            }
        }
        for it in &v2.items {
            if let Item::Fn(f) = it {
                if let Some(new_nm) = v2_fn_names.get(&f.name) {
                    let mut fc = f.clone();
                    fc.name = new_nm.clone();
                    fc.attrs.retain(|a| !a.name.starts_with("evolve."));
                    rewrite_versioned_block(&mut fc.body, "", "", "", "", "", &v2_fn_names);
                    items.push(Item::Fn(fc));
                }
            }
        }

        let v1_rec_nm = format!("__EvV1_{}", r1.name);
        let v2_rec_nm = format!("__EvV2_{}", r2.name);
        let mut r1c = strip_evolve_attrs_record((*r1).clone(), &v1_rec_nm);
        for f in &mut r1c.fields {
            if let Some(p) = &mut f.predicate {
                rewrite_versioned_expr(p, "", "", "", "", "", &v1_fn_names);
            }
        }
        for w in &mut r1c.where_clauses {
            rewrite_versioned_expr(w, "", "", "", "", "", &v1_fn_names);
        }
        let mut r2c = strip_evolve_attrs_record((*r2).clone(), &v2_rec_nm);
        for f in &mut r2c.fields {
            if let Some(p) = &mut f.predicate {
                rewrite_versioned_expr(p, "", "", "", "", "", &v2_fn_names);
            }
        }
        for w in &mut r2c.where_clauses {
            rewrite_versioned_expr(w, "", "", "", "", "", &v2_fn_names);
        }
        items.push(Item::Record(r1c));
        items.push(Item::Record(r2c));

        let r1_field_names: BTreeSet<&str> = r1.fields.iter().map(|f| f.name.as_str()).collect();
        let mut inits = Vec::new();
        let mut all_mapped = true;
        for f2 in &r2.fields {
            if f2.is_ghost {
                continue;
            }
            if r1_field_names.contains(f2.name.as_str()) {
                inits.push(format!("{} = old.{}", f2.name, f2.name));
            } else if f2.default.is_some() {
                continue;
            } else {
                all_mapped = false;
                break;
            }
        }
        if !all_mapped {
            continue;
        }
        let check_src = format!(
            "pub pure fn __ev_check_refinement(old {v1_rec_nm}) {v2_rec_nm} {{\n    {v2_rec_nm} {{ {} }}\n}}\n",
            inits.join(", ")
        );
        if let Ok(extra) = taut_syntax::parse(&check_src) {
            items.extend(extra.items);
            let mut synth = taut_syntax::parse("").unwrap();
            synth.items = items;
            taut_syntax::assign_node_ids(&mut synth);
            let rep = taut_verify::check_program(&synth);
            if !rep.ok {
                let detail = rep
                    .diagnostics
                    .first()
                    .map(|d| format!("[{}] {}", d.code, d.message))
                    .unwrap_or_else(|| "v2 refinement predicate is not implied by v1".into());
                failures.insert(eid.clone(), detail);
            }
        }
    }
    failures
}

// =========================================================================
// 3. ProgramSchema JSON Builder & `packages/taut-evolve` Invocation
// =========================================================================

fn build_program_schema_json(
    prog: &Program,
    label: &str,
    lenses: &[VerifiedLensInfo],
) -> String {
    let aliases = collect_aliases(prog);
    let pkg_name = Path::new(label)
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or("taut_schema");

    let mut entities_json = Vec::new();
    for (eid, ver, r) in collect_schema_entities(prog) {
        let mut reserved_tags = Vec::new();
        for a in &r.attrs {
            if a.name == "evolve.reserved" {
                for arg in &a.args {
                    if let Some(t) = attr_int(&arg.value) {
                        reserved_tags.push(t);
                    }
                }
            }
        }

        let mut fields_json = Vec::new();
        for (idx, f) in r.fields.iter().filter(|f| !f.is_ghost).enumerate() {
            let mut tag = (idx as i64) + 1;
            let mut renamed_from = String::new();
            let mut allow_loss = false;
            for a in &f.attrs {
                match a.name.as_str() {
                    "evolve.field" => {
                        for arg in &a.args {
                            match arg.key.as_deref() {
                                None | Some("tag") => {
                                    if let Some(t) = attr_int(&arg.value) {
                                        tag = t;
                                    }
                                }
                                Some("from") | Some("renamed_from") => {
                                    if let Some(s) = attr_str_or_ident(&arg.value) {
                                        renamed_from = s;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    "evolve.from" | "evolve.renamed_from" => {
                        if let Some(arg) = a.args.first() {
                            if let Some(s) = attr_str_or_ident(&arg.value) {
                                renamed_from = s;
                            }
                        }
                    }
                    "evolve.allow_loss" => allow_loss = true,
                    _ => {}
                }
            }

            let ty_disp = resolve_type_display(&f.ty, &aliases);
            let is_opt = ty_disp.starts_with("Option[");
            let has_default = f.default.is_some();
            let required = !is_opt && !has_default;
            let default_sql = f.default.as_ref().map(default_expr_to_sql).unwrap_or_default();

            let mut bounds = IntRangeBounds::default();
            if let Some(pred) = &f.predicate {
                extract_int_bounds_for_var(pred, "self", &mut bounds);
            }
            if let TypeExpr::Named { name, args, .. } = &f.ty {
                if args.is_empty() {
                    if let Some(ta) = aliases.get(name) {
                        if let Some(pred) = &ta.predicate {
                            let mut ab = IntRangeBounds::default();
                            extract_int_bounds_for_var(pred, "self", &mut ab);
                            bounds.merge(ab);
                        }
                    }
                }
            }
            for w in &r.where_clauses {
                let mut wb = IntRangeBounds::default();
                extract_int_bounds_for_var(w, &f.name, &mut wb);
                if wb.min.is_some() || wb.max.is_some() {
                    bounds.merge(wb);
                }
            }

            let mut fobj = serde_json::json!({
                "tag": tag,
                "name": f.name,
                "type": ty_disp,
                "required": required,
                "has_default": has_default,
            });
            if !default_sql.is_empty() {
                fobj["default_sql"] = serde_json::json!(default_sql);
            }
            if !renamed_from.is_empty() {
                fobj["renamed_from"] = serde_json::json!(renamed_from);
            }
            if allow_loss {
                fobj["allow_loss"] = serde_json::json!(true);
            }
            if bounds.min.is_some() || bounds.max.is_some() {
                let mut bobj = serde_json::Map::new();
                if let Some(lo) = bounds.min {
                    bobj.insert("min".into(), serde_json::json!(lo));
                }
                if let Some(hi) = bounds.max {
                    bobj.insert("max".into(), serde_json::json!(hi));
                }
                fobj["bounds"] = serde_json::Value::Object(bobj);
            }
            fields_json.push(fobj);
        }

        let where_checks: Vec<String> = r.where_clauses.iter().map(|w| format!("{:?}", w.kind)).collect();
        entities_json.push(serde_json::json!({
            "entity_id": eid,
            "record_name": r.name,
            "version": ver,
            "fields": fields_json,
            "reserved_tags": reserved_tags,
            "where_checks": where_checks,
        }));
    }

    let mut enums_json = Vec::new();
    for item in &prog.items {
        if let Item::Enum(e) = item {
            if e.is_pub && is_user_file(prog, e.span.file_id) && e.type_params.is_empty() {
                let repr = e
                    .attrs
                    .iter()
                    .find(|a| a.name == "ffi.repr")
                    .and_then(|a| a.args.first())
                    .and_then(|arg| attr_str_or_ident(&arg.value))
                    .unwrap_or_default();
                let variants: Vec<serde_json::Value> = e
                    .variants
                    .iter()
                    .enumerate()
                    .map(|(tag, v)| {
                        serde_json::json!({
                            "tag": tag,
                            "name": v.name,
                            "payload_types": v.fields.iter().map(|f| resolve_type_display(&f.ty, &aliases)).collect::<Vec<_>>(),
                        })
                    })
                    .collect();
                enums_json.push(serde_json::json!({
                    "name": e.name,
                    "repr": repr,
                    "variants": variants,
                }));
            }
        }
    }

    let mut caps_by_op: BTreeMap<String, (Vec<String>, Vec<String>)> = BTreeMap::new();
    let mut collect_cap_attrs = |attrs: &[Attr]| {
        for a in attrs {
            let is_req = a.name == "evolve.requires_cap";
            let is_sup = a.name == "evolve.supports_cap";
            if !is_req && !is_sup {
                continue;
            }
            if a.args.len() >= 2 {
                if let (Some(op), Some(cap)) =
                    (attr_str_or_ident(&a.args[0].value), attr_str_or_ident(&a.args[1].value))
                {
                    let ent = caps_by_op.entry(op).or_default();
                    let target = if is_req { &mut ent.0 } else { &mut ent.1 };
                    if !target.contains(&cap) {
                        target.push(cap);
                    }
                }
            }
        }
    };
    for item in &prog.items {
        match item {
            Item::Record(r) => collect_cap_attrs(&r.attrs),
            Item::Fn(f) => collect_cap_attrs(&f.attrs),
            _ => {}
        }
    }
    let capabilities_json: Vec<serde_json::Value> = caps_by_op
        .into_iter()
        .map(|(op, (req, sup))| {
            serde_json::json!({
                "operation": op,
                "required": req,
                "supported": sup,
            })
        })
        .collect();

    let lenses_json: Vec<serde_json::Value> = lenses
        .iter()
        .map(|l| {
            serde_json::json!({
                "entity": l.entity_id,
                "from_ver": l.from_ver,
                "to_ver": l.to_ver,
                "totality_proved": l.totality_proved,
                "roundtrip_proved": l.roundtrip_proved && l.reup_proved.unwrap_or(true),
                "retained_fields": l.retained_fields,
                "allow_loss_fields": l.allow_loss_fields,
            })
        })
        .collect();

    serde_json::to_string_pretty(&serde_json::json!({
        "schema_version": 1,
        "package": pkg_name,
        "label": label,
        "entities": entities_json,
        "enums": enums_json,
        "capabilities": capabilities_json,
        "lenses": lenses_json,
    }))
    .unwrap_or_else(|_| "{}".into())
}

/// Runs Pure-Taut `packages/taut-evolve` on `(v1, v2)` after verifying any declared
/// `@evolve.migration` lenses and non-trivial `where` refinements via `taut_verify`.
pub(crate) fn run_evolve_check(
    v1: &Program,
    v2: &Program,
    v1_label: &str,
    v2_label: &str,
    lock_path: Option<&Path>,
    migration_path: Option<&Path>,
) -> Result<serde_json::Value, String> {
    let bin = ensure_pure_tool_bin("taut-evolve", "TAUT_EVOLVE_BIN")?;
    let lenses = verify_migration_lenses(v1, v2);
    let verified_lens_eids: BTreeSet<String> = lenses
        .iter()
        .filter(|l| l.totality_proved && l.roundtrip_proved && l.reup_proved.unwrap_or(true))
        .map(|l| l.entity_id.clone())
        .collect();
    let failed_lenses: BTreeMap<String, Vec<String>> = lenses
        .iter()
        .filter(|l| !(l.totality_proved && l.roundtrip_proved && l.reup_proved.unwrap_or(true)))
        .map(|l| (l.entity_id.clone(), l.details.clone()))
        .collect();
    let smt_failures = check_nontrivial_predicates(v1, v2, &verified_lens_eids);

    let tmp_dir = make_unique_temp_dir("taut_evolve_run")?;
    let v1_json_path = tmp_dir.join("v1.schema.json");
    let v2_json_path = tmp_dir.join("v2.schema.json");
    fs::write(&v1_json_path, build_program_schema_json(v1, v1_label, &[]))
        .map_err(|e| format!("failed to write `{}`: {}", v1_json_path.display(), e))?;
    fs::write(&v2_json_path, build_program_schema_json(v2, v2_label, &lenses))
        .map_err(|e| format!("failed to write `{}`: {}", v2_json_path.display(), e))?;

    let mut cmd = Command::new(&bin);
    cmd.args([
        "check",
        "--v1",
        v1_json_path.to_str().unwrap_or(""),
        "--v2",
        v2_json_path.to_str().unwrap_or(""),
        "--json",
    ]);
    if let Some(lp) = lock_path {
        cmd.args(["--lock", lp.to_str().unwrap_or("")]);
    }
    if let Some(mp) = migration_path {
        cmd.args(["--emit-migration", mp.to_str().unwrap_or("")]);
    }

    let output = cmd.output();
    let _ = fs::remove_dir_all(&tmp_dir);
    let out = output.map_err(|e| format!("failed to invoke Pure-Taut `taut-evolve`: {}", e))?;
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();

    if stdout.is_empty() || out.status.code() == Some(2) {
        return Err(format!(
            "Pure-Taut `taut-evolve` failed (exit {:?}):\n{}",
            out.status.code(),
            if stderr.is_empty() { stdout } else { stderr }
        ));
    }
    let mut rep: serde_json::Value = serde_json::from_str(&stdout).map_err(|e| {
        format!(
            "Pure-Taut `taut-evolve` returned invalid JSON ({e}):\nstdout: {stdout}\nstderr: {stderr}"
        )
    })?;

    // Merge compiler-verified broken-lens and non-trivial `where` SMT failures fail-closed.
    if !failed_lenses.is_empty() || !smt_failures.is_empty() {
        rep["safe_to_release"] = serde_json::json!(false);
        if let Some(ents) = rep.get_mut("entities").and_then(|v| v.as_array_mut()) {
            for ent in ents {
                let eid = ent
                    .get("entity_id")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string();
                if let Some(details) = failed_lenses.get(&eid) {
                    ent["upgrade_safe"] = serde_json::json!(false);
                    ent["downgrade_safe"] = serde_json::json!(false);
                    if let Some(notes) = ent.get_mut("notes").and_then(|v| v.as_array_mut()) {
                        for d in details {
                            notes.push(serde_json::json!(d));
                        }
                    }
                }
                if let Some(detail) = smt_failures.get(&eid) {
                    ent["verdict"] = serde_json::json!("NarrowingBreaking");
                    ent["upgrade_safe"] = serde_json::json!(false);
                    ent["downgrade_safe"] = serde_json::json!(false);
                    if let Some(issues) = ent.get_mut("issues").and_then(|v| v.as_array_mut()) {
                        issues.push(serde_json::json!({
                            "kind": "RangeNarrowed",
                            "scope": eid,
                            "field": "",
                            "detail": format!("Z3 refinement implication failed: {detail}"),
                        }));
                    }
                }
            }
        }
    }

    Ok(rep)
}
