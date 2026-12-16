//! D-26 package-aware symbol, import, member, record-field, enum-variant, and local resolution
//! shared by LSP go-to-definition, hover, completion, and parameter inlay hints.

use super::format::{
    format_fn_hover, format_item_hover, impl_matches_receiver_type, type_head_base,
};
use super::protocol::{path_to_uri, span_file_uri, span_to_lsp_range};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use taut_syntax::{
    EnumDecl, Expr, FieldDecl, FnDecl, ImportKind, Item, LayoutEngine, Program, RecordDecl, Span,
    VariantDecl, ide_ast::CalleeShape,
};
use taut_verify::CheckReport;

/// Strip D-26 cross-package collision mangling (`__p<pkg_id>__name` -> `name`).
pub(super) fn strip_pkg_mangle(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("__p") {
        if let Some((digits, tail)) = rest.split_once("__") {
            if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) && !tail.is_empty()
            {
                return tail;
            }
        }
    }
    name
}

pub(super) fn item_name_and_span(item: &Item) -> Option<(&str, Span)> {
    match item {
        Item::Fn(f) => Some((&f.name, f.span)),
        Item::ExternFn(f) => Some((&f.name, f.span)),
        Item::Record(r) => Some((&r.name, r.span)),
        Item::Union(u) => Some((&u.name, u.span)),
        Item::Bitfield(b) => Some((&b.name, b.span)),
        Item::Enum(e) => Some((&e.name, e.span)),
        Item::Interface(i) => Some((&i.name, i.span)),
        Item::TypeAlias(t) => Some((&t.name, t.span)),
        Item::Const(c) => Some((&c.name, c.span)),
        Item::Macro(m) => Some((&m.name, m.span)),
        Item::AttrDecl(a) => Some((&a.name, a.span)),
        _ => None,
    }
}

pub(super) fn item_pkg_id(prog: &Program, span: Span) -> Option<u32> {
    prog.file_packages.get(span.file_id as usize).copied()
}

/// Find a top-level item whose unmangled name equals `sym` and whose defining package is in `pids`.
pub(super) fn find_item_in_packages<'a>(
    prog: &'a Program,
    pids: &[u32],
    sym: &str,
) -> Option<&'a Item> {
    if pids.is_empty() {
        return None;
    }
    for item in prog.items.iter().chain(prog.comptime_items.iter()) {
        let Some((name, span)) = item_name_and_span(item) else {
            continue;
        };
        if strip_pkg_mangle(name) != sym {
            continue;
        }
        if let Some(pid) = item_pkg_id(prog, span) {
            if pids.contains(&pid) {
                return Some(item);
            }
        }
    }
    None
}

/// Return the best primary `.taut` source file URI for a set of package IDs.
pub(super) fn primary_file_for_packages(
    prog: &Program,
    pids: &[u32],
    hint_stem: Option<&str>,
) -> Option<String> {
    let mut candidates: Vec<PathBuf> = Vec::new();
    for (fid, path_str) in prog.source_files.iter().enumerate() {
        if path_str.is_empty() || path_str.starts_with('<') {
            continue;
        }
        let Some(&pid) = prog.file_packages.get(fid) else {
            continue;
        };
        if !pids.contains(&pid) {
            continue;
        }
        let p = PathBuf::from(path_str);
        if p.file_name()
            .and_then(|s| s.to_str())
            .is_some_and(|n| n.ends_with("_test.taut"))
        {
            continue;
        }
        candidates.push(p);
    }
    if candidates.is_empty() {
        return None;
    }
    candidates.sort();
    let best = if let Some(stem) = hint_stem {
        let want = format!("{}.taut", stem);
        candidates
            .iter()
            .find(|p| p.file_name().and_then(|s| s.to_str()) == Some(want.as_str()))
    } else {
        None
    }
    .or_else(|| {
        candidates.iter().find(|p| {
            let dir_name = p
                .parent()
                .and_then(|d| d.file_name())
                .and_then(|s| s.to_str());
            let file_stem = p.file_stem().and_then(|s| s.to_str());
            dir_name.is_some() && dir_name == file_stem
        })
    })
    .or_else(|| {
        candidates.iter().find(|p| {
            matches!(
                p.file_name().and_then(|s| s.to_str()),
                Some("mod.taut" | "lib.taut" | "main.taut")
            )
        })
    })
    .or_else(|| candidates.first())?;
    Some(path_to_uri(best))
}

fn dir_primary_taut_file(dir: &Path, hint_stem: Option<&str>) -> Option<PathBuf> {
    let rd = std::fs::read_dir(dir).ok()?;
    let mut files: Vec<PathBuf> = rd
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.is_file()
                && p.extension().and_then(|e| e.to_str()) == Some("taut")
                && !p
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with("_test.taut"))
        })
        .collect();
    files.sort();
    if files.is_empty() {
        return None;
    }
    if let Some(stem) = hint_stem {
        let want = format!("{}.taut", stem);
        if let Some(hit) = files
            .iter()
            .find(|p| p.file_name().and_then(|s| s.to_str()) == Some(want.as_str()))
        {
            return Some(hit.clone());
        }
    }
    if let Some(dir_name) = dir.file_name().and_then(|s| s.to_str()) {
        let want = format!("{}.taut", dir_name);
        if let Some(hit) = files
            .iter()
            .find(|p| p.file_name().and_then(|s| s.to_str()) == Some(want.as_str()))
        {
            return Some(hit.clone());
        }
    }
    files
        .iter()
        .find(|p| {
            matches!(
                p.file_name().and_then(|s| s.to_str()),
                Some("mod.taut" | "lib.taut" | "main.taut")
            )
        })
        .or_else(|| files.first())
        .cloned()
}

fn find_pids_for_import_segments(prog: &Program, active_fid: u32, segs: &[String], alias: Option<&str>) -> Vec<u32> {
    if let Some(vis) = prog.file_visibility.get(active_fid as usize) {
        if let Some(al) = alias {
            if let Some((pids, _)) = vis.imported_namespaces.get(al) {
                return pids.clone();
            }
        }
        let dotted = segs.join(".");
        for (pids, ipath) in vis.imported_namespaces.values() {
            if ipath == &dotted {
                return pids.clone();
            }
        }
        if let Some(last) = segs.last() {
            if let Some((pids, _)) = vis.imported_namespaces.get(last) {
                return pids.clone();
            }
        }
    }
    // Match loaded source_files path suffix `/seg1/seg2/<file>.taut`
    if !segs.is_empty() {
        let suffix = segs.join("/");
        let mut out = Vec::new();
        for (fid, sf) in prog.source_files.iter().enumerate() {
            if sf.starts_with('<') {
                continue;
            }
            let norm = sf.replace('\\', "/");
            let matches_dir = Path::new(&norm)
                .parent()
                .map(|p| p.to_string_lossy().ends_with(&suffix))
                .unwrap_or(false);
            if matches_dir {
                if let Some(&pid) = prog.file_packages.get(fid) {
                    if !out.contains(&pid) {
                        out.push(pid);
                    }
                }
            }
        }
        if !out.is_empty() {
            return out;
        }
    }
    Vec::new()
}

/// Go-to-definition when cursor sits on an `import ...` line.
#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_import_line_definition(
    doc_path: Option<&Path>,
    active_uri: &str,
    active_text: &str,
    raw_prog: Option<&Program>,
    full_prog: &Program,
    active_fid: u32,
    line0: usize,
    word: &str,
) -> Option<Value> {
    let rp = raw_prog?;
    let target_line1 = line0 + 1;
    let imp = rp.items.iter().find(|it| {
        matches!(it, Item::Import { span, .. } if span.line == target_line1)
    })?;
    let Item::Import { path, alias, kind, .. } = imp else {
        return None;
    };
    let make_file_loc = |uri: String| {
        json!({
            "uri": uri,
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 0, "character": 0 }
            }
        })
    };
    let (segs, selective_target) = match kind {
        Some(ImportKind::Selective { segments, names }) => {
            let hit = names.iter().find(|n| {
                n.name == word || n.alias.as_deref() == Some(word)
            });
            (segments.clone(), hit.map(|n| n.name.clone()))
        }
        Some(ImportKind::Package(segments)) | Some(ImportKind::Glob(segments)) => {
            (segments.clone(), None)
        }
        _ => (
            path.split('.').map(|s| s.to_string()).collect::<Vec<_>>(),
            None,
        ),
    };
    let mut pids = find_pids_for_import_segments(full_prog, active_fid, &segs, alias.as_deref());
    // Selective import: jump directly to the imported symbol definition!
    if let Some(sym_name) = selective_target {
        if pids.is_empty() {
            if let Some(vis) = full_prog.file_visibility.get(active_fid as usize) {
                if let Some(direct_pids) = vis.direct_items.get(&sym_name) {
                    pids = direct_pids.clone();
                }
            }
        }
        if let Some(item) = find_item_in_packages(full_prog, &pids, &sym_name) {
            if let Some((_, sp)) = item_name_and_span(item) {
                let target_uri = span_file_uri(full_prog, sp, active_uri);
                let range = span_to_lsp_range(full_prog, active_uri, active_text, sp, sym_name.encode_utf16().count());
                return Some(json!({ "uri": target_uri, "range": range }));
            }
        }
    }
    // Check item-leaf import (e.g. `import std.text.contains`)
    if segs.len() >= 2 && word == segs.last().map(|s| s.as_str()).unwrap_or("") {
        let parent_segs = &segs[..segs.len() - 1];
        let parent_pids = find_pids_for_import_segments(full_prog, active_fid, parent_segs, None);
        if let Some(item) = find_item_in_packages(full_prog, &parent_pids, word) {
            if let Some((_, sp)) = item_name_and_span(item) {
                let target_uri = span_file_uri(full_prog, sp, active_uri);
                let range = span_to_lsp_range(full_prog, active_uri, active_text, sp, word.encode_utf16().count());
                return Some(json!({ "uri": target_uri, "range": range }));
            }
        }
    }
    // Package import: jump to the primary `.taut` file of the imported package!
    if let Some(uri) = primary_file_for_packages(full_prog, &pids, segs.last().map(|s| s.as_str())) {
        return Some(make_file_loc(uri));
    }
    // Disk fallback for `std.*` or local relative directory when not yet loaded into `full_prog`
    if segs.first().map(|s| s.as_str()) == Some("std") {
        let start = doc_path.unwrap_or_else(|| Path::new("."));
        if let Some(std_root) = taut_pkg::discover_std_root(start) {
            let mut dir = std_root;
            for seg in &segs[1..] {
                dir.push(seg);
            }
            if let Some(file) = dir_primary_taut_file(&dir, segs.last().map(|s| s.as_str())) {
                return Some(make_file_loc(path_to_uri(&file)));
            }
        }
    } else if let Some(dp) = doc_path.and_then(|p| p.parent()) {
        let mut dir = dp.to_path_buf();
        for seg in &segs {
            dir.push(seg);
        }
        if let Some(file) = dir_primary_taut_file(&dir, segs.last().map(|s| s.as_str())) {
            return Some(make_file_loc(path_to_uri(&file)));
        }
    }
    None
}

/// Look up namespace-qualified symbol (`ns.sym`) using D-26 `FileVisibility` package IDs.
pub(super) fn resolve_qualified_item<'a>(
    prog: &'a Program,
    active_fid: u32,
    cursor_off: usize,
    ns: &str,
    sym: &str,
) -> Option<&'a Item> {
    if let Some(vis) = prog.file_visibility.get(active_fid as usize) {
        // 1. Exact span recorded by `taut-pkg` for this qualified reference
        let span_pids = vis
            .qualified_spans
            .iter()
            .filter(|((s, e), _)| *s <= cursor_off && cursor_off <= *e)
            .min_by_key(|((s, e), _)| e.saturating_sub(*s))
            .map(|(_, pids)| pids.as_slice());
        if let Some(pids) = span_pids {
            if let Some(it) = find_item_in_packages(prog, pids, sym) {
                return Some(it);
            }
        }
        // 2. Imported namespace table (`import pkg.sub as ns` or `import pkg.ns`)
        if let Some((pids, _)) = vis.imported_namespaces.get(ns) {
            if let Some(it) = find_item_in_packages(prog, pids, sym) {
                return Some(it);
            }
        }
    }
    // 3. Legacy single-file/synthetic `ns__sym` fallback
    let legacy = format!("{}__{}", ns, sym);
    for item in prog.items.iter().chain(prog.comptime_items.iter()) {
        if let Some((name, _)) = item_name_and_span(item) {
            if name == legacy {
                return Some(item);
            }
        }
    }
    None
}

/// Resolve an imported namespace identifier itself (`a64` in `a64.enc_add(...)`) -> package entry file.
pub(super) fn resolve_namespace_location(
    prog: &Program,
    active_fid: u32,
    ns: &str,
) -> Option<Value> {
    let vis = prog.file_visibility.get(active_fid as usize)?;
    let (pids, ipath) = vis.imported_namespaces.get(ns)?;
    let stem = ipath.rsplit('.').next();
    let uri = primary_file_for_packages(prog, pids, stem)?;
    Some(json!({
        "uri": uri,
        "range": {
            "start": { "line": 0, "character": 0 },
            "end": { "line": 0, "character": 0 }
        }
    }))
}

/// Hover markdown for a package namespace identifier (`a64`, `collections`, etc.).
pub(super) fn format_namespace_hover(prog: &Program, active_fid: u32, ns: &str) -> Option<String> {
    let vis = prog.file_visibility.get(active_fid as usize)?;
    let (pids, ipath) = vis.imported_namespaces.get(ns)?;
    let pub_count = prog
        .items
        .iter()
        .filter(|it| {
            item_name_and_span(it).is_some_and(|(_, sp)| {
                item_pkg_id(prog, sp).is_some_and(|pid| pids.contains(&pid))
            }) && super::format::is_item_pub(it)
        })
        .count();
    let alias_part = if ipath.rsplit('.').next() == Some(ns) {
        String::new()
    } else {
        format!(" as {}", ns)
    };
    Some(format!(
        "```taut\nimport {}{}\n```\n\nImported package namespace (`{}` public item{}).",
        ipath,
        alias_part,
        pub_count,
        if pub_count == 1 { "" } else { "s" }
    ))
}

/// Hover markdown for a qualified symbol (`ns.sym`) resolved via D-26 `FileVisibility`.
pub(super) fn format_qualified_item_hover(
    prog: &Program,
    layout: &LayoutEngine,
    report: Option<&CheckReport>,
    active_fid: u32,
    cursor_off: usize,
    ns: &str,
    sym: &str,
) -> Option<String> {
    let item = resolve_qualified_item(prog, active_fid, cursor_off, ns, sym)?;
    let (actual_name, _) = item_name_and_span(item)?;
    format_item_hover(prog, layout, report, actual_name)
}

/// Map a selective-import alias (`import pkg.{Orig as Alias}`) back to `(Orig, pids)`.
fn resolve_selective_alias(
    raw_prog: Option<&Program>,
    full_prog: &Program,
    active_fid: u32,
    local_name: &str,
) -> Option<(String, Vec<u32>)> {
    let rp = raw_prog?;
    for it in &rp.items {
        if let Item::Import {
            kind: Some(ImportKind::Selective { segments, names }),
            ..
        } = it
        {
            for named in names {
                if named.alias.as_deref() == Some(local_name) {
                    let pids = find_pids_for_import_segments(full_prog, active_fid, segments, None);
                    return Some((named.name.clone(), pids));
                }
            }
        }
    }
    None
}

/// Resolve an unqualified symbol respecting D-26 package visibility priority:
/// own package -> selective imports -> wildcard imports -> any package -> enum variants.
pub(super) fn resolve_unqualified_item<'a>(
    prog: &'a Program,
    raw_prog: Option<&Program>,
    active_fid: u32,
    name: &str,
) -> Option<&'a Item> {
    if let Some((orig, pids)) = resolve_selective_alias(raw_prog, prog, active_fid, name) {
        if let Some(it) = find_item_in_packages(prog, &pids, &orig) {
            return Some(it);
        }
    }
    if let Some(vis) = prog.file_visibility.get(active_fid as usize) {
        // 1. Same directory package
        if vis.own_pkg_id != 0 {
            if let Some(it) = find_item_in_packages(prog, &[vis.own_pkg_id], name) {
                return Some(it);
            }
        }
        // 2. Explicitly imported items (`import pkg.{Foo}`)
        if let Some(pids) = vis.direct_items.get(name) {
            if let Some(it) = find_item_in_packages(prog, pids, name) {
                return Some(it);
            }
        }
        // 3. Wildcard imported packages (`import pkg.*`)
        if !vis.glob_pkgs.is_empty() {
            if let Some(it) = find_item_in_packages(prog, &vis.glob_pkgs, name) {
                return Some(it);
            }
        }
    }
    // 4. Fallback: exact match first, then unmangled match anywhere in loaded Program
    for item in prog.items.iter().chain(prog.comptime_items.iter()) {
        if let Some((n, _)) = item_name_and_span(item) {
            if n == name {
                return Some(item);
            }
        }
    }
    for item in prog.items.iter().chain(prog.comptime_items.iter()) {
        if let Some((n, _)) = item_name_and_span(item) {
            if strip_pkg_mangle(n) == name {
                return Some(item);
            }
        }
    }
    None
}

/// Resolve an unqualified enum variant (e.g. `Add` in `match op { Add => ... }` or `Some(x)`),
/// preferring enums visible in the active file's package/imports.
pub(super) fn resolve_bare_enum_variant<'a>(
    prog: &'a Program,
    active_fid: u32,
    variant_name: &str,
) -> Option<(&'a EnumDecl, &'a VariantDecl)> {
    let find_in = |allowed: Option<&[u32]>| -> Option<(&'a EnumDecl, &'a VariantDecl)> {
        for item in &prog.items {
            if let Item::Enum(e) = item {
                if let Some(pids) = allowed {
                    if !item_pkg_id(prog, e.span).is_some_and(|p| pids.contains(&p)) {
                        continue;
                    }
                }
                for v in &e.variants {
                    if v.name == variant_name {
                        return Some((e, v));
                    }
                }
            }
        }
        None
    };
    if let Some(vis) = prog.file_visibility.get(active_fid as usize) {
        if vis.own_pkg_id != 0 {
            if let Some(hit) = find_in(Some(&[vis.own_pkg_id])) {
                return Some(hit);
            }
        }
        if !vis.glob_pkgs.is_empty() {
            if let Some(hit) = find_in(Some(&vis.glob_pkgs)) {
                return Some(hit);
            }
        }
    }
    find_in(None)
}

pub(super) fn format_enum_variant_hover(
    e: &EnumDecl,
    v: &VariantDecl,
) -> String {
    let ename = strip_pkg_mangle(&e.name);
    let payload = if !v.fields.is_empty() {
        let ps: Vec<String> = v
            .fields
            .iter()
            .map(|f| {
                let vis = if f.is_pub { "pub " } else { "" };
                if f.name.is_empty() {
                    format!("{}{}", vis, f.ty.display_name())
                } else {
                    format!("{}{} {}", vis, f.name, f.ty.display_name())
                }
            })
            .collect();
        if v.is_named_fields() {
            format!(" {{ {} }}", ps.join(", "))
        } else {
            format!("({})", ps.join(", "))
        }
    } else if let Some(disc) = v.discriminant {
        format!(" = {}", disc)
    } else {
        String::new()
    };
    let where_part = if v.predicate.is_some() {
        " where ..."
    } else {
        ""
    };
    format!(
        "```taut\n{}.{}{}{}\n```\n\nVariant of enum `{}`.",
        ename, v.name, payload, where_part, ename
    )
}

/// Unwrap up to 4 hops of `TypeAlias` (e.g. `type MyMap = Map[Int, Int]`).
pub(super) fn unwrap_type_alias(prog: &Program, ty_disp: &str) -> String {
    let mut cur = ty_disp.to_string();
    for _ in 0..4 {
        let base = type_head_base(&cur);
        let found = prog.items.iter().find_map(|it| match it {
            Item::TypeAlias(ta) if strip_pkg_mangle(&ta.name) == base => {
                Some(ta.base.display_name())
            }
            _ => None,
        });
        if let Some(next) = found {
            if next == cur {
                break;
            }
            cur = next;
        } else {
            break;
        }
    }
    cur
}

/// Enhanced member resolution supporting package-mangled type names, `TypeAlias` unwrapping,
/// `dyn Interface` methods, and 2-level `ns.Enum.Variant` / `ns.Type.method` chains.
pub(super) fn resolve_member_span_enhanced(
    prog: &Program,
    active_fid: u32,
    grand_ns: Option<&str>,
    receiver_ty: &str,
    member: &str,
) -> Option<Span> {
    let unwrapped = unwrap_type_alias(prog, receiver_ty);
    let clean_rty = unwrapped.strip_prefix("dyn ").unwrap_or(&unwrapped).trim();
    let base = type_head_base(clean_rty);

    // Optional package filter if grandparent namespace was given (e.g. `ir.KirOp.Add`)
    let grand_pids: Option<&[u32]> = grand_ns.and_then(|gns| {
        prog.file_visibility
            .get(active_fid as usize)
            .and_then(|vis| vis.imported_namespaces.get(gns))
            .map(|(pids, _)| pids.as_slice())
    });
    let pkg_matches = |sp: Span| -> bool {
        grand_pids.is_none_or(|pids| item_pkg_id(prog, sp).is_some_and(|p| pids.contains(&p)))
    };

    // Pass 1: exact impl target match
    for item in &prog.items {
        if let Item::Impl(im) = item {
            let tdisp = im.target_ty.display_name();
            if (tdisp == clean_rty || strip_pkg_mangle(&tdisp) == clean_rty) && pkg_matches(im.span) {
                for m in &im.methods {
                    if m.name == member {
                        return Some(m.span);
                    }
                }
            }
        }
    }
    // Pass 2: generic impl, record/union/bitfield/enum/interface
    for item in &prog.items {
        match item {
            Item::Impl(im)
                if (impl_matches_receiver_type(im, clean_rty)
                    || strip_pkg_mangle(type_head_base(&im.target_ty.display_name())) == base)
                    && pkg_matches(im.span) =>
            {
                for m in &im.methods {
                    if m.name == member {
                        return Some(m.span);
                    }
                }
            }
            Item::Record(r) if strip_pkg_mangle(&r.name) == base && pkg_matches(r.span) => {
                for f in &r.fields {
                    if f.name == member {
                        return Some(f.span);
                    }
                }
            }
            Item::Union(u) if strip_pkg_mangle(&u.name) == base && pkg_matches(u.span) => {
                for f in &u.fields {
                    if f.name == member {
                        return Some(f.span);
                    }
                }
            }
            Item::Bitfield(b) if strip_pkg_mangle(&b.name) == base && pkg_matches(b.span) => {
                for f in &b.fields {
                    if f.name == member {
                        return Some(f.span);
                    }
                }
            }
            Item::Enum(e) if strip_pkg_mangle(&e.name) == base && pkg_matches(e.span) => {
                for v in &e.variants {
                    if v.name == member {
                        return Some(v.span);
                    }
                }
            }
            Item::Interface(i) if strip_pkg_mangle(&i.name) == base && pkg_matches(i.span) => {
                for m in &i.methods {
                    if m.name == member {
                        return Some(m.span);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/// Enhanced member hover (handles enum variants, interface methods, and mangled record/impl names).
pub(super) fn format_member_hover_enhanced(
    prog: &Program,
    active_fid: u32,
    grand_ns: Option<&str>,
    receiver_ty: &str,
    member: &str,
    report: Option<&CheckReport>,
) -> Option<String> {
    let unwrapped = unwrap_type_alias(prog, receiver_ty);
    let clean_rty = unwrapped.strip_prefix("dyn ").unwrap_or(&unwrapped).trim();
    let base = type_head_base(clean_rty);
    let grand_pids: Option<&[u32]> = grand_ns.and_then(|gns| {
        prog.file_visibility
            .get(active_fid as usize)
            .and_then(|vis| vis.imported_namespaces.get(gns))
            .map(|(pids, _)| pids.as_slice())
    });
    let pkg_matches = |sp: Span| -> bool {
        grand_pids.is_none_or(|pids| item_pkg_id(prog, sp).is_some_and(|p| pids.contains(&p)))
    };

    for item in &prog.items {
        match item {
            Item::Enum(e) if strip_pkg_mangle(&e.name) == base && pkg_matches(e.span) => {
                for v in &e.variants {
                    if v.name == member {
                        return Some(format_enum_variant_hover(e, v));
                    }
                }
            }
            Item::Record(r) if strip_pkg_mangle(&r.name) == base && pkg_matches(r.span) => {
                for f in &r.fields {
                    if f.name == member {
                        let rname = strip_pkg_mangle(&r.name);
                        return Some(format!(
                            "```taut\n{}.{} {}\n```\n\nField of record `{}`.",
                            rname,
                            f.name,
                            f.ty.display_name(),
                            rname
                        ));
                    }
                }
            }
            Item::Impl(im)
                if (impl_matches_receiver_type(im, clean_rty)
                    || strip_pkg_mangle(type_head_base(&im.target_ty.display_name())) == base)
                    && pkg_matches(im.span) =>
            {
                for m in &im.methods {
                    if m.name == member {
                        let tdisp = im.target_ty.display_name();
                        let tname = strip_pkg_mangle(&tdisp);
                        return Some(format_fn_hover(Some(prog), m, Some(tname), report));
                    }
                }
            }
            Item::Interface(i) if strip_pkg_mangle(&i.name) == base && pkg_matches(i.span) => {
                for m in &i.methods {
                    if m.name == member {
                        return Some(format!(
                            "```taut\n{}\n```\n\nInterface method on `{}`.",
                            super::format::format_iface_method_sig(m),
                            strip_pkg_mangle(&i.name)
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn resolve_record_decl<'a>(
    full_prog: &'a Program,
    raw_prog: Option<&Program>,
    active_fid: u32,
    rec_name: &str,
) -> Option<&'a RecordDecl> {
    if let Some((ns, short)) = rec_name.split_once('.') {
        if let Some(Item::Record(r)) = resolve_qualified_item(full_prog, active_fid, 0, ns, short) {
            return Some(r);
        }
    }
    if let Some(Item::Record(r)) = resolve_unqualified_item(full_prog, raw_prog, active_fid, rec_name) {
        return Some(r);
    }
    let unwrapped = unwrap_type_alias(full_prog, rec_name);
    let base = type_head_base(&unwrapped);
    full_prog.items.iter().find_map(|it| match it {
        Item::Record(r) if strip_pkg_mangle(&r.name) == base => Some(r),
        _ => None,
    })
}

/// Detect when cursor is on a field key inside `RecName { field = expr, ... }`,
/// `RecName { ..base, field = expr }`, or `Pattern::Record { name, fields }`.
pub(super) fn resolve_record_lit_field<'a>(
    raw_prog: Option<&Program>,
    full_prog: &'a Program,
    active_fid: u32,
    cursor_off: usize,
    word: &str,
) -> Option<(&'a RecordDecl, &'a FieldDecl)> {
    let rp = raw_prog?;
    let rec_name = taut_syntax::ide_ast::find_record_lit_field_owner(rp, cursor_off, word)?;
    let rdecl = resolve_record_decl(full_prog, raw_prog, active_fid, &rec_name)?;
    let fdecl = rdecl.fields.iter().find(|f| f.name == word)?;
    Some((rdecl, fdecl))
}

/// AST fallback for local variable / parameter / `for` / `match` pattern bindings when
/// `SemanticIndex` doesn't have an entry (e.g. during transient syntax error or pattern bindings).
pub(super) fn resolve_local_ast_fallback(
    raw_prog: Option<&Program>,
    cursor_off: usize,
    name: &str,
) -> Option<Span> {
    taut_syntax::ide_ast::resolve_local_binding_span(raw_prog?, cursor_off, name)
}

/// Resolve a callee `FnDecl` for call-site parameter name inlay hints.
pub(super) fn resolve_call_target_fn<'a>(
    callee: &Expr,
    full_prog: &'a Program,
    raw_prog: Option<&Program>,
    active_fid: u32,
    locals: &std::collections::BTreeMap<String, String>,
) -> Option<(&'a FnDecl, bool)> {
    match taut_syntax::ide_ast::extract_callee_shape(callee) {
        CalleeShape::Ident(name) => {
            if let Some(Item::Fn(f)) = resolve_unqualified_item(full_prog, raw_prog, active_fid, name) {
                return Some((f, false));
            }
            None
        }
        CalleeShape::FieldOnIdent { recv: ns, field, span } => {
            // 1. Package-qualified call: `ns.fn_name(...)`
            if let Some(Item::Fn(f)) = resolve_qualified_item(full_prog, active_fid, span.start, ns, field) {
                return Some((f, false));
            }
            // Associated method on Type: `TypeName.new(...)`
            if ns.chars().next().is_some_and(|c| c.is_uppercase()) {
                for it in &full_prog.items {
                    if let Item::Impl(im) = it {
                        if strip_pkg_mangle(type_head_base(&im.target_ty.display_name())) == ns {
                            if let Some(m) = im.methods.iter().find(|m| m.name == field) {
                                let has_self = m.params.first().is_some_and(|p| p.name == "self");
                                return Some((m, has_self));
                            }
                        }
                    }
                }
            }
            // Receiver variable method call: `x.method(...)`
            if let Some(rty) = locals.get(ns) {
                let unwrapped = unwrap_type_alias(full_prog, rty);
                let base = type_head_base(&unwrapped);
                for it in &full_prog.items {
                    if let Item::Impl(im) = it {
                        if impl_matches_receiver_type(im, &unwrapped)
                            || strip_pkg_mangle(type_head_base(&im.target_ty.display_name())) == base
                        {
                            if let Some(m) = im.methods.iter().find(|m| m.name == field) {
                                let has_self = m.params.first().is_some_and(|p| p.name == "self");
                                return Some((m, has_self));
                            }
                        }
                    }
                }
            }
            None
        }
        CalleeShape::Other => None,
    }
}

/// Extract display type string for a `For` loop binding from its iterator expression.
#[allow(dead_code)]
pub(super) fn infer_for_elem_type(
    iter: &Expr,
    locals: &std::collections::BTreeMap<String, String>,
) -> Option<String> {
    taut_syntax::ide_ast::infer_for_iter_elem_type(iter, locals)
}

/// Helper to check whether a `TypeExpr` is a named `Tuple` and split its display elements.
pub(super) fn split_tuple_type_display(ty_disp: &str) -> Option<Vec<String>> {
    let inner = ty_disp.strip_prefix('(')?.strip_suffix(')')?;
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(inner[start..idx].trim().to_string());
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        parts.push(tail.to_string());
    }
    if parts.len() >= 2 { Some(parts) } else { None }
}
