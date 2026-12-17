//! Minimal `api/taut*.txt` version-index loader & `E0236` stdlib API ceiling enforcer (`D-70`).
//!
//! Full canonical API spec parsing, AST extraction, and Liskov compatibility checking live in
//! Pure-Taut `packages/taut-pkg/api/` (`D-75` Stage 1 Wave 1E). This module retains ONLY the
//! lightweight `(pkg, symbol) -> earliest TautVersion` index and `E0236` AST walker required
//! during in-process package loading (`crates/taut-pkg/src/lib.rs`).

use crate::toolchain::TautVersion;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use taut_syntax::ast::*;
use taut_syntax::Span;

/// Maps stdlib symbols to the earliest `TautVersion` in which they were introduced.
#[derive(Debug, Clone, Default)]
pub struct StdApiVersionIndex {
    pub symbols: BTreeMap<(String, String), TautVersion>,
    pub min_version: Option<TautVersion>,
    pub max_version: Option<TautVersion>,
}

impl StdApiVersionIndex {
    pub fn record(&mut self, pkg: &str, sym: &str, ver: TautVersion) {
        let key = (pkg.to_string(), sym.to_string());
        self.symbols
            .entry(key)
            .and_modify(|cur| {
                if ver < *cur {
                    *cur = ver;
                }
            })
            .or_insert(ver);
        self.min_version = Some(match self.min_version {
            Some(cur) => cur.min(ver),
            None => ver,
        });
        self.max_version = Some(match self.max_version {
            Some(cur) => cur.max(ver),
            None => ver,
        });
    }

    pub fn introduced_in(&self, pkg: &str, sym: &str) -> Option<TautVersion> {
        self.symbols.get(&(pkg.to_string(), sym.to_string())).copied()
    }
}

fn first_ident_token(s: &str) -> &str {
    let s = s.trim_start();
    let end = s
        .find(|c: char| {
            c.is_whitespace() || matches!(c, '[' | '(' | '{' | ':' | '=' | ',')
        })
        .unwrap_or(s.len());
    &s[..end]
}

fn base_type_name(ty_str: &str) -> &str {
    ty_str.split('[').next().unwrap_or(ty_str).trim()
}

fn index_api_line(idx: &mut StdApiVersionIndex, raw: &str, ver: TautVersion) {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.starts_with('#') {
        return;
    }
    let Some(rest) = trimmed.strip_prefix("pkg ") else {
        return;
    };
    let Some((pkg, decl)) = rest.split_once(',') else {
        return;
    };
    let pkg = pkg.trim();
    let decl = decl.trim();
    if let Some(after) = decl.strip_prefix("method (") {
        let mut depth = 1i32;
        let mut close = None;
        for (i, ch) in after.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(i);
                        break;
                    }
                }
                _ => {}
            }
        }
        if let Some(c) = close {
            let recv_base = base_type_name(&after[..c]);
            let mname = first_ident_token(&after[c + 1..]);
            if !recv_base.is_empty() && !mname.is_empty() {
                idx.record(pkg, &format!("{}.{}", recv_base, mname), ver);
                idx.record(pkg, recv_base, ver);
            }
        }
        return;
    }
    if decl.starts_with("impl ") {
        return;
    }
    let after = decl
        .strip_prefix("fn ")
        .or_else(|| decl.strip_prefix("const "))
        .or_else(|| decl.strip_prefix("distinct type "))
        .or_else(|| decl.strip_prefix("type "))
        .or_else(|| decl.strip_prefix("ghost linear record "))
        .or_else(|| decl.strip_prefix("ghost record "))
        .or_else(|| decl.strip_prefix("linear record "))
        .or_else(|| decl.strip_prefix("record "))
        .or_else(|| decl.strip_prefix("enum "))
        .or_else(|| decl.strip_prefix("trait "))
        .or_else(|| decl.strip_prefix("attr "))
        .or_else(|| decl.strip_prefix("macro "))
        .or_else(|| decl.strip_prefix("bitfield "))
        .or_else(|| decl.strip_prefix("union "));
    if let Some(a) = after {
        let name = first_ident_token(a);
        if !name.is_empty() {
            idx.record(pkg, name, ver);
        }
    }
}

/// Loads `(pkg, symbol) -> earliest TautVersion` from all `api/taut*.txt` files.
pub fn load_std_api_version_index(api_dir: &Path) -> Result<StdApiVersionIndex, String> {
    if !api_dir.is_dir() {
        return Err(format!("API directory `{}` does not exist", api_dir.display()));
    }
    let mut versioned: Vec<(TautVersion, PathBuf)> = Vec::new();
    for ent in fs::read_dir(api_dir)
        .map_err(|e| format!("failed to read `{}`: {}", api_dir.display(), e))?
    {
        let p = ent.map_err(|e| e.to_string())?.path();
        if !p.is_file() {
            continue;
        }
        let Some(fname) = p.file_name().and_then(|s| s.to_str()) else {
            continue;
        };
        if let Some(ver) = TautVersion::parse_api_filename(fname) {
            versioned.push((ver, p));
        }
    }
    versioned.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    let mut index = StdApiVersionIndex::default();
    for (ver, p) in versioned {
        let text = fs::read_to_string(&p)
            .map_err(|e| format!("failed to read `{}`: {}", p.display(), e))?;
        for line in text.lines() {
            index_api_line(&mut index, line, ver);
        }
    }
    Ok(index)
}

/// Enforces `taut = "X.Y"` stdlib API ceilings (`E0236`) on non-`std` files in `prog`.
pub fn check_program_std_api_version(
    prog: &mut Program,
    file_taut_ceilings: &BTreeMap<u32, (TautVersion, String)>,
    api_index: &StdApiVersionIndex,
) {
    if file_taut_ceilings.is_empty() || api_index.symbols.is_empty() {
        return;
    }

    let mut pkg_id_to_std_name: BTreeMap<u32, String> = BTreeMap::new();
    for (fid, path_str) in prog.source_files.iter().enumerate() {
        if let Some(&pid) = prog.file_packages.get(fid)
            && let Some(std_pkg) = infer_std_pkg_name(path_str)
        {
            pkg_id_to_std_name.entry(pid).or_insert(std_pkg);
        }
    }

    let mut emitted: BTreeSet<(u32, String, String)> = BTreeSet::new();
    let mut new_diags: Vec<ComptimeDiagnostic> = Vec::new();

    for (&fid, &(declared_ver, ref manifest_label)) in file_taut_ceilings {
        let Some(vis) = prog.file_visibility.get(fid as usize) else {
            continue;
        };
        for (sym, pids) in &vis.direct_items {
            for pid in pids {
                if let Some(std_pkg) = pkg_id_to_std_name.get(pid) {
                    emit_e0236_if_exceeds(
                        fid,
                        std_pkg,
                        sym,
                        Span::new_in_file(0, 0, 0, 0, fid),
                        declared_ver,
                        manifest_label,
                        api_index,
                        &mut emitted,
                        &mut new_diags,
                    );
                }
            }
        }
    }

    for item in &prog.items {
        let fid = item_file_id(item);
        let Some(&(declared_ver, ref manifest_label)) = file_taut_ceilings.get(&fid) else {
            continue;
        };
        let Some(vis) = prog.file_visibility.get(fid as usize) else {
            continue;
        };
        let mut ns_to_std: BTreeMap<String, String> = BTreeMap::new();
        for (ns, (_pids, imp_path)) in &vis.imported_namespaces {
            if imp_path == "std" || imp_path.starts_with("std.") {
                ns_to_std.insert(ns.clone(), imp_path.clone());
            }
        }
        let mut glob_std_pkgs: Vec<String> = Vec::new();
        for pid in &vis.glob_pkgs {
            if let Some(sp) = pkg_id_to_std_name.get(pid)
                && !glob_std_pkgs.contains(sp)
            {
                glob_std_pkgs.push(sp.clone());
            }
        }
        let mut direct_sym_to_std: BTreeMap<String, String> = BTreeMap::new();
        for (sym, pids) in &vis.direct_items {
            for pid in pids {
                if let Some(sp) = pkg_id_to_std_name.get(pid) {
                    direct_sym_to_std.insert(sym.clone(), sp.clone());
                }
            }
        }
        if ns_to_std.is_empty() && glob_std_pkgs.is_empty() && direct_sym_to_std.is_empty() {
            continue;
        }
        let mut ctx = WalkCtx {
            fid,
            declared_ver,
            manifest_label,
            vis,
            pkg_id_to_std_name: &pkg_id_to_std_name,
            ns_to_std: &ns_to_std,
            glob_std_pkgs: &glob_std_pkgs,
            direct_sym_to_std: &direct_sym_to_std,
            api_index,
            emitted: &mut emitted,
            diags: &mut new_diags,
        };
        walk_item(item, &mut ctx);
    }

    prog.comptime_diagnostics.extend(new_diags);
}

fn unmangle_pkg_sym(raw: &str) -> &str {
    if let Some(rest) = raw.strip_prefix("__p")
        && let Some((digits, tail)) = rest.split_once("__")
        && !digits.is_empty()
        && digits.bytes().all(|b| b.is_ascii_digit())
        && !tail.is_empty()
    {
        return tail;
    }
    raw
}

fn infer_std_pkg_name(path_str: &str) -> Option<String> {
    let norm = path_str.replace('\\', "/");
    let after = if let Some(idx) = norm.rfind("/std/") {
        &norm[idx + 5..]
    } else if let Some(rest) = norm.strip_prefix("std/") {
        rest
    } else {
        return None;
    };
    let dir_part = after.rsplit_once('/')?.0;
    if dir_part.is_empty() {
        return None;
    }
    Some(format!("std.{}", dir_part.replace('/', ".")))
}

fn item_file_id(item: &Item) -> u32 {
    match item {
        Item::Import { span, .. } | Item::MacroCall { span, .. } => span.file_id,
        Item::Macro(d) => d.span.file_id,
        Item::AttrDecl(d) => d.span.file_id,
        Item::ComptimeBlock(b) => b.span.file_id,
        Item::TypeAlias(d) => d.span.file_id,
        Item::Record(d) => d.span.file_id,
        Item::Enum(d) => d.span.file_id,
        Item::Interface(d) => d.span.file_id,
        Item::Impl(d) => d.span.file_id,
        Item::Fn(d) => d.span.file_id,
        Item::ExternFn(d) => d.span.file_id,
        Item::Bitfield(d) => d.span.file_id,
        Item::Union(d) => d.span.file_id,
        Item::Const(d) => d.span.file_id,
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_e0236_if_exceeds(
    fid: u32,
    std_pkg: &str,
    sym: &str,
    span: Span,
    declared_ver: TautVersion,
    manifest_label: &str,
    api_index: &StdApiVersionIndex,
    emitted: &mut BTreeSet<(u32, String, String)>,
    diags: &mut Vec<ComptimeDiagnostic>,
) {
    let Some(intro_ver) = api_index.introduced_in(std_pkg, sym) else {
        return;
    };
    if declared_ver.allows_api_introduced_in(intro_ver) {
        return;
    }
    if !emitted.insert((fid, std_pkg.to_string(), sym.to_string())) {
        return;
    }
    diags.push(ComptimeDiagnostic {
        code: "E0236".to_string(),
        message: format!(
            "stdlib symbol `{}.{}` requires `taut = \"{}\"` in `taut.toml`, but current package declares `taut = \"{}\"`",
            std_pkg,
            sym,
            intro_ver.major_minor_string(),
            declared_ver
        ),
        span,
        notes: vec![format!(
            "upgrade `taut = \"{}\"` in `{}` to use standard library APIs introduced in Taut {}",
            intro_ver.major_minor_string(),
            manifest_label,
            intro_ver.major_minor_string()
        )],
        is_warning: false,
    });
}

struct WalkCtx<'a> {
    fid: u32,
    declared_ver: TautVersion,
    manifest_label: &'a str,
    vis: &'a FileVisibility,
    pkg_id_to_std_name: &'a BTreeMap<u32, String>,
    ns_to_std: &'a BTreeMap<String, String>,
    glob_std_pkgs: &'a [String],
    direct_sym_to_std: &'a BTreeMap<String, String>,
    api_index: &'a StdApiVersionIndex,
    emitted: &'a mut BTreeSet<(u32, String, String)>,
    diags: &'a mut Vec<ComptimeDiagnostic>,
}

impl<'a> WalkCtx<'a> {
    fn check(&mut self, std_pkg: &str, sym: &str, span: Span) {
        emit_e0236_if_exceeds(
            self.fid,
            std_pkg,
            unmangle_pkg_sym(sym),
            span,
            self.declared_ver,
            self.manifest_label,
            self.api_index,
            self.emitted,
            self.diags,
        );
    }

    fn check_unqualified(&mut self, sym: &str, span: Span) {
        if let Some(pids) = self.vis.qualified_spans.get(&(span.start, span.end)) {
            let mut matched = false;
            for pid in pids {
                if let Some(sp) = self.pkg_id_to_std_name.get(pid) {
                    let sp = sp.clone();
                    self.check(&sp, sym, span);
                    matched = true;
                }
            }
            if matched {
                return;
            }
        }
        let clean = unmangle_pkg_sym(sym);
        if let Some(sp) = self.direct_sym_to_std.get(clean).cloned() {
            self.check(&sp, clean, span);
        }
        for sp in self.glob_std_pkgs.to_vec() {
            self.check(&sp, clean, span);
        }
    }
}

fn walk_type(ty: &TypeExpr, ctx: &mut WalkCtx<'_>) {
    match ty {
        TypeExpr::Named { name, args, span, .. }
        | TypeExpr::Dyn { interface: name, args, span } => {
            if let Some((ns, sym)) = name.split_once('.') {
                if let Some(sp) = ctx.ns_to_std.get(ns).cloned() {
                    ctx.check(&sp, sym, *span);
                }
            } else {
                ctx.check_unqualified(name, *span);
            }
            for a in args {
                walk_type(a, ctx);
            }
        }
        TypeExpr::Tuple(ts, _) => {
            for t in ts {
                walk_type(t, ctx);
            }
        }
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                walk_type(p, ctx);
            }
            if let Some(r) = ret {
                walk_type(r, ctx);
            }
        }
        TypeExpr::Array { elem, .. } => walk_type(elem, ctx),
    }
}

fn walk_item(item: &Item, ctx: &mut WalkCtx<'_>) {
    match item {
        Item::Fn(f) => walk_fn(f, ctx),
        Item::Impl(imp) => {
            walk_type(&imp.target_ty, ctx);
            if let Some(iface) = &imp.interface {
                walk_type(iface, ctx);
            }
            for m in &imp.methods {
                walk_fn(m, ctx);
            }
        }
        Item::Record(r) => {
            for f in &r.fields {
                walk_type(&f.ty, ctx);
            }
            for w in &r.where_clauses {
                walk_expr(w, ctx);
            }
        }
        Item::Enum(e) => {
            for v in &e.variants {
                for f in &v.fields {
                    walk_type(&f.ty, ctx);
                }
            }
        }
        Item::TypeAlias(ta) => {
            walk_type(&ta.base, ctx);
            if let Some(p) = &ta.predicate {
                walk_expr(p, ctx);
            }
        }
        Item::Const(c) => {
            walk_type(&c.ty, ctx);
            walk_expr(&c.value, ctx);
        }
        _ => {}
    }
}

fn walk_fn(f: &FnDecl, ctx: &mut WalkCtx<'_>) {
    for p in &f.params {
        walk_type(&p.ty, ctx);
        if let Some(pred) = &p.predicate {
            walk_expr(pred, ctx);
        }
    }
    if let Some(rt) = &f.ret_ty {
        walk_type(rt, ctx);
    }
    for r in &f.requires {
        walk_expr(r, ctx);
    }
    for e in &f.ensures {
        walk_expr(e, ctx);
    }
    walk_block(&f.body, ctx);
}

fn walk_block(b: &Block, ctx: &mut WalkCtx<'_>) {
    for s in &b.stmts {
        match s {
            Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
                if let Some(t) = ty {
                    walk_type(t, ctx);
                }
                walk_expr(value, ctx);
            }
            Stmt::LetRecord { ty, value, .. } => {
                walk_type(ty, ctx);
                walk_expr(value, ctx);
            }
            Stmt::Assign { target, value, .. } => {
                walk_expr(target, ctx);
                walk_expr(value, ctx);
            }
            Stmt::Return { value: Some(v), .. } => walk_expr(v, ctx),
            Stmt::Break { value: Some(v), .. } => walk_expr(v, ctx),
            Stmt::Assert { cond, proof, .. } => {
                walk_expr(cond, ctx);
                if let Some(p) = proof {
                    walk_block(p, ctx);
                }
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                walk_block(body, ctx);
            }
            Stmt::While { cond, invariants, body, .. } => {
                walk_expr(cond, ctx);
                for inv in invariants {
                    walk_expr(inv, ctx);
                }
                walk_block(body, ctx);
            }
            Stmt::For { iter, step, invariants, body, .. } => {
                walk_expr(iter, ctx);
                if let Some(st) = step {
                    walk_expr(st, ctx);
                }
                for inv in invariants {
                    walk_expr(inv, ctx);
                }
                walk_block(body, ctx);
            }
            Stmt::Expr { expr, .. } => walk_expr(expr, ctx),
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        walk_expr(t, ctx);
    }
}

fn walk_expr(expr: &Expr, ctx: &mut WalkCtx<'_>) {
    match &expr.kind {
        ExprKind::Ident(name) => ctx.check_unqualified(name, expr.span),
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(ns) = &target.kind {
                if let Some(sp) = ctx.ns_to_std.get(ns).cloned() {
                    ctx.check(&sp, field, expr.span);
                    return;
                }
                let clean_ty = unmangle_pkg_sym(ns);
                let composite = format!("{}.{}", clean_ty, field);
                if let Some(pids) = ctx.vis.qualified_spans.get(&(target.span.start, target.span.end)) {
                    for pid in pids {
                        if let Some(sp) = ctx.pkg_id_to_std_name.get(pid) {
                            let sp = sp.clone();
                            ctx.check(&sp, clean_ty, target.span);
                            ctx.check(&sp, &composite, expr.span);
                        }
                    }
                }
                if let Some(sp) = ctx.direct_sym_to_std.get(clean_ty).cloned() {
                    ctx.check(&sp, clean_ty, target.span);
                    ctx.check(&sp, &composite, expr.span);
                }
                for sp in ctx.glob_std_pkgs.to_vec() {
                    ctx.check(&sp, &composite, expr.span);
                }
            }
            if let ExprKind::Field { target: inner_t, field: ty_name } = &target.kind
                && let ExprKind::Ident(ns) = &inner_t.kind
                && let Some(sp) = ctx.ns_to_std.get(ns).cloned()
            {
                ctx.check(&sp, ty_name, target.span);
                ctx.check(&sp, &format!("{}.{}", ty_name, field), expr.span);
                return;
            }
            walk_expr(target, ctx);
        }
        ExprKind::Call { callee, args } => {
            walk_expr(callee, ctx);
            for a in args {
                walk_expr(&a.value, ctx);
            }
        }
        ExprKind::GenericInst { expr: inner, type_args } => {
            walk_expr(inner, ctx);
            for t in type_args {
                walk_type(t, ctx);
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            walk_expr(left, ctx);
            walk_expr(right, ctx);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. } => walk_expr(inner, ctx),
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
            walk_expr(inner, ctx);
            walk_type(ty, ctx);
        }
        ExprKind::MatchPred { scrutinee, .. } => {
            walk_expr(scrutinee, ctx);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                walk_expr(e, ctx);
            }
        }
        ExprKind::RecordLit { name, fields, .. } => {
            if let Some((ns, sym)) = name.split_once('.') {
                if let Some(sp) = ctx.ns_to_std.get(ns).cloned() {
                    ctx.check(&sp, sym, expr.span);
                }
            } else {
                ctx.check_unqualified(name, expr.span);
            }
            for (_, v) in fields {
                walk_expr(v, ctx);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            walk_expr(base, ctx);
            for (_, v) in fields {
                walk_expr(v, ctx);
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            walk_expr(cond, ctx);
            walk_block(then_block, ctx);
            if let Some(eb) = else_branch {
                walk_expr(eb, ctx);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr(scrutinee, ctx);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    walk_expr(g, ctx);
                }
                walk_expr(&arm.body, ctx);
            }
        }
        ExprKind::Block(b) => walk_block(b, ctx),
        ExprKind::Lambda { body, .. } => walk_expr(body, ctx),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    #[test]
    fn loads_earliest_intro_versions_across_api_snapshots() {
        static CTR: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "taut_api_ver_idx_{}_{}",
            std::process::id(),
            CTR.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        fs::write(
            dir.join("taut0.5.txt"),
            concat!(
                "# baseline 0.5\n",
                "pkg std.core, fn clamp(x Int) Int pure\n",
                "pkg std.collections, method (Bytes[T]) len(self) Int pure\n",
                "pkg std.mem, linear record Scope (opaque)\n",
                "pkg std.mem, ghost linear record Token (opaque)\n",
                "pkg std.core, distinct type NonNeg = Int where self >= 0\n",
                "pkg std.core, impl Display for NonNeg\n",
            ),
        )
        .unwrap();
        fs::write(
            dir.join("taut0.6.txt"),
            concat!(
                "pkg std.core, fn clamp(x Int) Int pure\n",
                "pkg std.core, fn signum_int(n Int) Int pure\n",
                "pkg std.collections, method (Bytes) push(inout self, b UInt8) Unit pure\n",
            ),
        )
        .unwrap();
        fs::write(dir.join("except.txt"), "pkg std.core, fn ignored_ex() Unit\n").unwrap();

        let idx = load_std_api_version_index(&dir).unwrap();
        let v05 = TautVersion::parse("0.5").unwrap();
        let v06 = TautVersion::parse("0.6").unwrap();

        assert_eq!(idx.min_version, Some(v05));
        assert_eq!(idx.max_version, Some(v06));
        assert_eq!(idx.introduced_in("std.core", "clamp"), Some(v05));
        assert_eq!(idx.introduced_in("std.core", "signum_int"), Some(v06));
        assert_eq!(idx.introduced_in("std.core", "NonNeg"), Some(v05));
        assert_eq!(idx.introduced_in("std.mem", "Scope"), Some(v05));
        assert_eq!(idx.introduced_in("std.mem", "Token"), Some(v05));
        assert_eq!(idx.introduced_in("std.collections", "Bytes.len"), Some(v05));
        assert_eq!(idx.introduced_in("std.collections", "Bytes"), Some(v05));
        assert_eq!(idx.introduced_in("std.collections", "Bytes.push"), Some(v06));
        assert_eq!(idx.introduced_in("std.core", "ignored_ex"), None);

        let _ = fs::remove_dir_all(&dir);
    }
}
