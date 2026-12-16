//! Multi-File Package & `impl` Method Collector for Lean 4 Export (`taut check --export-lean4`).
//!
//! Resolves cross-file name collisions across subpackages (using `program.file_packages`) and
//! lifts pure `Item::Impl` methods (`impl MyRec { pure fn foo(self, ...) ... }`) into exportable
//! top-level `FnDecl` entries (`MyRec_foo`) so multi-file packages export 100% of their pure
//! verified contracts without silently dropping overloaded or impl-scoped theorems.

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

use super::{collect_type_named_refs, disambiguate_fn_key};

/// Sanitizes an arbitrary Taut identifier into an ASCII Lean 4 identifier stem suitable for
/// composing compound names (`{stem}_old`, `taut_obl_{stem}_ensures_0`, `h_ref_{stem}`) without
/// embedding French guillemets (`«...»`) in the middle of an identifier.
pub(crate) fn sanitize_lean_ident_raw(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for (i, ch) in s.chars().enumerate() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            if i == 0 && ch.is_ascii_digit() {
                out.push('_');
            }
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        return "_anon".to_string();
    }
    out
}

/// Sanitizes a Taut identifier for standalone use in Lean 4 code.
///
/// - Lean 4 soundness-auditor forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`,
///   `implemented_by`, `extern`, `native_decide`) receive a `_taut` suffix so the fail-closed
///   word-boundary auditor never false-positives on a user field/variable name.
/// - All other Lean 4 reserved keywords/tokens (including `attribute`, `section`, `open`,
///   `class`, `instance`, `def`, `theorem`, `where`, `match`, `with`, etc.) are escaped with
///   Lean 4 French guillemets `«...»`.
pub(crate) fn sanitize_lean_ident(s: &str) -> String {
    let out = sanitize_lean_ident_raw(s);
    match out.as_str() {
        "sorry" | "admit" | "axiom" | "unsafe" | "implemented_by" | "extern" | "native_decide"
        | "rec" => {
            format!("{}_taut", out)
        }
        "def" | "theorem" | "lemma" | "abbrev" | "opaque" | "constant" | "structure"
        | "inductive" | "coinductive" | "class" | "instance" | "example" | "mutual" | "where"
        | "extends" | "deriving" | "extending" | "import" | "export" | "open"
        | "namespace" | "section" | "end" | "prelude" | "module" | "public" | "private"
        | "protected" | "noncomputable" | "partial" | "local" | "scoped" | "meta" | "expose"
        | "variable" | "variables" | "universe" | "universes" | "attribute" | "renaming"
        | "hiding" | "set_option" | "initialize" | "builtin_initialize" | "init_quot" | "let"
        | "in" | "fun" | "match" | "with" | "nomatch" | "nofun" | "if" | "then" | "else"
        | "do" | "return" | "for" | "while" | "repeat" | "break" | "continue" | "mut" | "try"
        | "catch" | "finally" | "unless" | "by" | "have" | "show" | "from" | "suffices"
        | "calc" | "forall" | "exists" | "syntax" | "macro" | "macro_rules" | "elab"
        | "elab_rules" | "infix" | "infixl" | "infixr" | "prefix" | "postfix" | "notation"
        | "declare_syntax_cat" | "builtin_syntax" | "type" | "Prop" | "Type" | "Sort" | "true"
        | "false" => format!("«{}»", out),
        _ => out,
    }
}

/// Owned or borrowed candidate function ready for Lean 4 dependency analysis and export.
pub(super) struct ExportFnEntry {
    pub(super) key: String,
    pub(super) decl: FnDecl,
}

/// Returns `true` for primitive or `LEAN4_CORE_PRELUDE` built-in type names that MUST NOT
/// be re-emitted from imported `std/` declarations (would collide with Lean 4 core / prelude).
pub(super) fn is_lean4_prelude_builtin_type(name: &str) -> bool {
    let short = name.rsplit('.').next().unwrap_or(name);
    matches!(
        short,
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
            | "Bool"
            | "Float"
            | "Float32"
            | "Float64"
            | "Text"
            | "String"
            | "Unit"
            | "List"
            | "Bytes"
            | "BytesSlice"
            | "Map"
            | "Set"
            | "Option"
            | "Result"
            | "TautResult"
            | "GhostSeq"
            | "GhostMap"
            | "GhostSet"
            | "GhostMultiset"
    )
}

/// Returns `true` if `name` (or its unqualified tail) is in `needed_types`.
pub(super) fn type_in_closure(name: &str, needed_types: &BTreeSet<String>) -> bool {
    let short = name.rsplit('.').next().unwrap_or(name);
    needed_types.contains(name) || needed_types.contains(short)
}

fn collect_expr_type_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::RecordLit { name, fields, .. } => {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            out.insert(short.to_string());
            for (_, v) in fields {
                collect_expr_type_refs(v, out);
            }
        }
        ExprKind::RecordUpdate { name, base, fields, .. } => {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            out.insert(short.to_string());
            collect_expr_type_refs(base, out);
            for (_, v) in fields {
                collect_expr_type_refs(v, out);
            }
        }
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
            collect_type_named_refs(ty, out);
            collect_expr_type_refs(inner, out);
        }
        ExprKind::GenericInst {
            expr: inner,
            type_args,
        } => {
            for ta in type_args {
                collect_type_named_refs(ta, out);
            }
            collect_expr_type_refs(inner, out);
        }
        ExprKind::Ident(name) => {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            if short.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                out.insert(short.to_string());
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_expr_type_refs(left, out);
            collect_expr_type_refs(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Old(inner)
        | ExprKind::Await(inner) => collect_expr_type_refs(inner, out),
        ExprKind::Call { callee, args } => {
            collect_expr_type_refs(callee, out);
            for a in args {
                collect_expr_type_refs(&a.value, out);
            }
        }
        ExprKind::Field { target, field } => {
            if field.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                out.insert(field.clone());
            }
            collect_expr_type_refs(target, out);
        }
        ExprKind::TupleIndex { target, .. } => {
            collect_expr_type_refs(target, out);
        }
        ExprKind::Index { target, index } => {
            collect_expr_type_refs(target, out);
            collect_expr_type_refs(index, out);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_expr_type_refs(e, out);
            }
        }
        ExprKind::ArrayRepeat { value, .. } => collect_expr_type_refs(value, out),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_type_refs(cond, out);
            collect_block_type_refs(then_block, out);
            if let Some(eb) = else_branch {
                collect_expr_type_refs(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_type_refs(scrutinee, out);
            for a in arms {
                for pat in &a.patterns {
                    collect_pattern_type_refs(pat, out);
                }
                if let Some(g) = &a.guard {
                    collect_expr_type_refs(g, out);
                }
                collect_expr_type_refs(&a.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            collect_block_type_refs(b, out);
        }
        ExprKind::Quantifier {
            var_ty,
            lo,
            hi,
            body,
            ..
        } => {
            if let Some(ty) = var_ty {
                collect_type_named_refs(ty, out);
            }
            collect_expr_type_refs(lo, out);
            collect_expr_type_refs(hi, out);
            collect_expr_type_refs(body, out);
        }
        ExprKind::Lambda {
            params,
            ret_ty,
            body,
        } => {
            for p in params {
                if let Some(t) = &p.ty {
                    collect_type_named_refs(t, out);
                }
            }
            if let Some(rt) = ret_ty {
                collect_type_named_refs(rt, out);
            }
            collect_expr_type_refs(body, out);
        }
        _ => {}
    }
}

fn collect_pattern_type_refs(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Record { name, fields, .. } => {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            out.insert(short.to_string());
            for (_, p) in fields {
                collect_pattern_type_refs(p, out);
            }
        }
        Pattern::Variant { name, .. } => {
            if let Some((prefix, _)) = name.rsplit_once('.') {
                let short = prefix.rsplit('.').next().unwrap_or(prefix);
                if !short.is_empty() {
                    out.insert(short.to_string());
                }
            }
        }
        Pattern::VariantMulti { name, patterns, .. } => {
            if let Some((prefix, _)) = name.rsplit_once('.') {
                let short = prefix.rsplit('.').next().unwrap_or(prefix);
                if !short.is_empty() {
                    out.insert(short.to_string());
                }
            }
            for p in patterns {
                collect_pattern_type_refs(p, out);
            }
        }
        Pattern::Tuple(ps, _) => {
            for p in ps {
                collect_pattern_type_refs(p, out);
            }
        }
        Pattern::Bind { pat: inner, .. } => collect_pattern_type_refs(inner, out),
        _ => {}
    }
}

fn collect_block_type_refs(blk: &Block, out: &mut BTreeSet<String>) {
    for st in &blk.stmts {
        match st {
            Stmt::Let { ty, value, .. } => {
                if let Some(t) = ty {
                    collect_type_named_refs(t, out);
                }
                collect_expr_type_refs(value, out);
            }
            Stmt::LetTuple { value, .. }
            | Stmt::Expr { expr: value, .. }
            | Stmt::Assert { cond: value, .. } => collect_expr_type_refs(value, out),
            Stmt::LetRecord { ty, value, .. } => {
                collect_type_named_refs(ty, out);
                collect_expr_type_refs(value, out);
            }
            Stmt::Assign { value, .. } => collect_expr_type_refs(value, out),
            Stmt::Return { value: Some(v), .. } => collect_expr_type_refs(v, out),
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                collect_expr_type_refs(cond, out);
                for inv in invariants {
                    collect_expr_type_refs(inv, out);
                }
                if let Some(dec) = decreases {
                    collect_expr_type_refs(dec, out);
                }
                collect_block_type_refs(body, out);
            }
            Stmt::For {
                iter,
                invariants,
                body,
                ..
            } => {
                collect_expr_type_refs(iter, out);
                for inv in invariants {
                    collect_expr_type_refs(inv, out);
                }
                collect_block_type_refs(body, out);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_expr_type_refs(t, out);
    }
}

/// Computes the transitive closure of all type names (`Record`, `Enum`, `TypeAlias`) referenced
/// by non-stdlib items and `fn_entries`, so any imported `std/` type (e.g. `Handle` from
/// `std.core.arena`) used in exported signatures, records, or bodies is emitted in `TautSpec.lean`.
pub(super) fn collect_referenced_type_closure(
    program: &Program,
    fn_entries: &[ExportFnEntry],
    is_imported_std_fid: &impl Fn(u32) -> bool,
) -> BTreeSet<String> {
    let mut needed: BTreeSet<String> = BTreeSet::new();

    for item in &program.items {
        match item {
            Item::TypeAlias(ta) if !is_imported_std_fid(ta.span.file_id) => {
                collect_type_named_refs(&ta.base, &mut needed);
                if let Some(p) = &ta.predicate {
                    collect_expr_type_refs(p, &mut needed);
                }
            }
            Item::Enum(en) if !is_imported_std_fid(en.span.file_id) => {
                for v in &en.variants {
                    for f in &v.fields {
                        collect_type_named_refs(&f.ty, &mut needed);
                    }
                }
            }
            Item::Record(rec) if !is_imported_std_fid(rec.span.file_id) => {
                for f in &rec.fields {
                    collect_type_named_refs(&f.ty, &mut needed);
                }
                for w in &rec.where_clauses {
                    collect_expr_type_refs(w, &mut needed);
                }
            }
            Item::Bitfield(bf) if !is_imported_std_fid(bf.span.file_id) => {
                let short = bf.name.rsplit('.').next().unwrap_or(bf.name.as_str());
                needed.insert(short.to_string());
                collect_type_named_refs(&bf.backing_ty, &mut needed);
            }
            Item::Const(c) if !is_imported_std_fid(c.span.file_id) => {
                collect_type_named_refs(&c.ty, &mut needed);
                collect_expr_type_refs(&c.value, &mut needed);
            }
            Item::Impl(imp) if !is_imported_std_fid(imp.span.file_id) => {
                collect_type_named_refs(&imp.target_ty, &mut needed);
            }
            _ => {}
        }
    }

    for entry in fn_entries {
        let f = &entry.decl;
        for p in &f.params {
            collect_type_named_refs(&p.ty, &mut needed);
            if let Some(pr) = &p.predicate {
                collect_expr_type_refs(pr, &mut needed);
            }
        }
        if let Some(rt) = &f.ret_ty {
            collect_type_named_refs(rt, &mut needed);
        }
        for r in &f.requires {
            collect_expr_type_refs(r, &mut needed);
        }
        for e in &f.ensures {
            collect_expr_type_refs(e, &mut needed);
        }
        collect_block_type_refs(&f.body, &mut needed);
    }

    // Fixed-point closure over all declarations in `program.items` (including imported `std/` types).
    loop {
        let before = needed.len();
        for item in &program.items {
            match item {
                Item::TypeAlias(ta) if type_in_closure(&ta.name, &needed) => {
                    collect_type_named_refs(&ta.base, &mut needed);
                    if let Some(p) = &ta.predicate {
                        collect_expr_type_refs(p, &mut needed);
                    }
                }
                Item::Enum(en) if type_in_closure(&en.name, &needed) => {
                    for v in &en.variants {
                        for f in &v.fields {
                            collect_type_named_refs(&f.ty, &mut needed);
                        }
                    }
                }
                Item::Record(rec) if type_in_closure(&rec.name, &needed) => {
                    for f in &rec.fields {
                        collect_type_named_refs(&f.ty, &mut needed);
                    }
                    for w in &rec.where_clauses {
                        collect_expr_type_refs(w, &mut needed);
                    }
                }
                Item::Bitfield(bf) if type_in_closure(&bf.name, &needed) => {
                    collect_type_named_refs(&bf.backing_ty, &mut needed);
                }
                _ => {}
            }
        }
        if needed.len() == before {
            break;
        }
    }

    needed
}

/// Collect all non-stdlib `Item::Fn` AND pure `Item::Impl` methods across all files in `program`,
/// disambiguating both multi-arity overloads and same-name/same-arity functions in distinct subpackages.
pub(super) fn collect_package_export_fns(
    program: &Program,
    exported_layer3_names: &BTreeSet<String>,
    is_imported_std_fid: &impl Fn(u32) -> bool,
) -> (Vec<ExportFnEntry>, BTreeSet<String>) {
    // Track whether a nominal type is defined exclusively in imported `std/` files, so synthetic
    // `@derive` impls (if ever parsed with file_id 0) are never spuriously lifted as user methods.
    let mut std_defined_types: BTreeSet<String> = BTreeSet::new();
    let mut user_defined_types: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        let (tname, fid) = match item {
            Item::Record(r) => (&r.name, r.span.file_id),
            Item::Bitfield(bf) => (&bf.name, bf.span.file_id),
            Item::Enum(e) => (&e.name, e.span.file_id),
            Item::TypeAlias(t) => (&t.name, t.span.file_id),
            _ => continue,
        };
        let short = tname.rsplit('.').next().unwrap_or(tname.as_str());
        if is_imported_std_fid(fid) {
            std_defined_types.insert(tname.clone());
            std_defined_types.insert(short.to_string());
        } else {
            user_defined_types.insert(tname.clone());
            user_defined_types.insert(short.to_string());
        }
    }

    // 1. Gather raw candidates: top-level functions + pure inherent/interface impl methods.
    let mut raw: Vec<FnDecl> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if f.name == "main"
                    || exported_layer3_names.contains(&f.name)
                    || is_imported_std_fid(f.span.file_id)
                {
                    continue;
                }
                raw.push(f.clone());
            }
            Item::Impl(imp) => {
                if is_imported_std_fid(imp.span.file_id) {
                    continue;
                }
                let target_base = imp
                    .target_ty
                    .display_name()
                    .split('[')
                    .next()
                    .unwrap_or("Self")
                    .rsplit('.')
                    .next()
                    .unwrap_or("Self")
                    .to_string();
                let expanded_from_std = imp.methods.iter().any(|m| {
                    let tail_std = m
                        .body
                        .tail
                        .as_ref()
                        .and_then(|e| program.node_provenance.get(&e.id))
                        .and_then(|p| p.expansion_call_span)
                        .is_some_and(|s| is_imported_std_fid(s.file_id));
                    let stmt_std = m.body.stmts.iter().any(|st| {
                        let e_opt = match st {
                            Stmt::Let { value, .. }
                            | Stmt::LetTuple { value, .. }
                            | Stmt::LetRecord { value, .. }
                            | Stmt::Assign { value, .. }
                            | Stmt::Expr { expr: value, .. } => Some(value),
                            Stmt::Return { value, .. } => value.as_ref(),
                            _ => None,
                        };
                        e_opt
                            .and_then(|e| program.node_provenance.get(&e.id))
                            .and_then(|p| p.expansion_call_span)
                            .is_some_and(|s| is_imported_std_fid(s.file_id))
                    });
                    tail_std || stmt_std
                });
                let is_synthetic_std_derive = expanded_from_std
                    || (imp.span.file_id == 0
                        && imp.span.start == 0
                        && std_defined_types.contains(&target_base)
                        && !user_defined_types.contains(&target_base));
                if is_synthetic_std_derive {
                    continue;
                }
                let target_san = sanitize_lean_ident_raw(&target_base);
                for m in &imp.methods {
                    if !m.is_pure || m.ensures.is_empty() && m.requires.is_empty() {
                        // Still include pure helper methods without contracts if they don't use `inout`
                        // so caller theorems referencing them can resolve dependencies.
                        if !m.is_pure || m.params.iter().any(|p| p.is_inout) {
                            continue;
                        }
                    }
                    let mut lifted = m.clone();
                    lifted.name = format!("{}_{}", target_san, m.name);
                    for p in &mut lifted.params {
                        if p.name == "self" {
                            if matches!(&p.ty, TypeExpr::Named { name, .. } if name == "Self") {
                                p.ty = imp.target_ty.clone();
                            }
                        }
                    }
                    if let Some(TypeExpr::Named { name, .. }) = &lifted.ret_ty
                        && name == "Self"
                    {
                        lifted.ret_ty = Some(imp.target_ty.clone());
                    }
                    raw.push(lifted);
                }
            }
            _ => {}
        }
    }

    // 1b. Emit derived `@ffi.repr` unit-enum helpers (`<Enum>_tag`, `<Enum>_from_tag`,
    //     `<Enum>_name`) before user `impl` methods/functions so Lean 4 definitions always see
    //     them declared before any user function calling `.tag()`, `Enum.from_tag(...)`, or `.name()`
    //     (`DEF-60`, `DEF-183`).
    let mut unit_enum_synth_names: BTreeSet<String> = BTreeSet::new();
    for it in &program.items {
        if let Item::Enum(en) = it
            && en.variants.iter().all(|v| v.fields.is_empty())
        {
            let short = en.name.rsplit('.').next().unwrap_or(en.name.as_str());
            let stem = sanitize_lean_ident_raw(short);
            unit_enum_synth_names.insert(format!("{}_tag", stem));
            unit_enum_synth_names.insert(format!("{}_from_tag", stem));
            unit_enum_synth_names.insert(format!("{}_name", stem));
        }
    }
    if !unit_enum_synth_names.is_empty() {
        let mut synth_first = Vec::with_capacity(raw.len());
        let mut others = Vec::with_capacity(raw.len());
        for f in raw {
            if f.params.len() == 1 && unit_enum_synth_names.contains(&f.name) {
                synth_first.push(f);
            } else {
                others.push(f);
            }
        }
        synth_first.extend(others);
        raw = synth_first;
    }

    // 2. Detect arity overloads AND same-(name, arity) cross-package collisions.
    let mut name_arities: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut name_arity_counts: BTreeMap<(String, usize), usize> = BTreeMap::new();
    for f in &raw {
        name_arities
            .entry(f.name.clone())
            .or_default()
            .insert(f.params.len());
        *name_arity_counts
            .entry((f.name.clone(), f.params.len()))
            .or_insert(0) += 1;
    }
    let overloaded_names: BTreeSet<String> = name_arities
        .into_iter()
        .filter_map(|(k, arities)| if arities.len() > 1 { Some(k) } else { None })
        .collect();

    // 3. Assign unique deterministic Lean keys across all subpackages.
    let mut entries: Vec<ExportFnEntry> = Vec::with_capacity(raw.len());
    let mut seen_keys: BTreeSet<String> = BTreeSet::new();
    for f in raw {
        let base_key = disambiguate_fn_key(&f.name, f.params.len(), &overloaded_names);
        let key = if name_arity_counts
            .get(&(f.name.clone(), f.params.len()))
            .copied()
            .unwrap_or(0)
            > 1
        {
            let pkg_tag = program
                .source_files
                .get(f.span.file_id as usize)
                .and_then(|p| std::path::Path::new(p).file_stem().and_then(|s| s.to_str()))
                .filter(|s| !s.is_empty())
                .map(sanitize_lean_ident_raw)
                .unwrap_or_else(|| format!("pkg{}", f.span.file_id));
            let mut cand = format!("{}_{}", pkg_tag, base_key);
            if seen_keys.contains(&cand) {
                cand = format!("{}_f{}", cand, f.span.file_id);
            }
            cand
        } else {
            base_key
        };
        if !seen_keys.insert(key.clone()) {
            continue;
        }
        entries.push(ExportFnEntry { key, decl: f });
    }

    (entries, overloaded_names)
}

pub(super) fn short_named_type(ty: &TypeExpr) -> Option<String> {
    match ty {
        TypeExpr::Named { name, .. } => {
            Some(name.rsplit('.').next().unwrap_or(name.as_str()).to_string())
        }
        _ => None,
    }
}

pub(super) fn build_repr_tag_fn_map(
    program: &Program,
    fn_keys: &[String],
) -> BTreeMap<String, String> {
    let key_set: BTreeSet<&str> = fn_keys.iter().map(String::as_str).collect();
    let mut map = BTreeMap::new();
    for item in &program.items {
        if let Item::Enum(en) = item
            && en.variants.iter().all(|v| v.fields.is_empty())
        {
            let short = en.name.rsplit('.').next().unwrap_or(en.name.as_str());
            let tag_key = format!("{}_tag", sanitize_lean_ident_raw(short));
            if key_set.contains(tag_key.as_str()) {
                map.insert(short.to_string(), tag_key.clone());
                map.insert(en.name.clone(), tag_key);
            }
        }
    }
    map
}

pub(super) fn build_repr_from_tag_fn_map(
    program: &Program,
    fn_keys: &[String],
) -> BTreeMap<String, String> {
    let key_set: BTreeSet<&str> = fn_keys.iter().map(String::as_str).collect();
    let mut map = BTreeMap::new();
    for item in &program.items {
        if let Item::Enum(en) = item
            && en.variants.iter().all(|v| v.fields.is_empty())
        {
            let short = en.name.rsplit('.').next().unwrap_or(en.name.as_str());
            let ft_key = format!("{}_from_tag", sanitize_lean_ident_raw(short));
            if key_set.contains(ft_key.as_str()) {
                map.insert(short.to_string(), ft_key.clone());
                map.insert(en.name.clone(), ft_key);
            }
        }
    }
    map
}

pub(super) fn static_type_target_name(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { field, .. } => Some(field.as_str()),
        ExprKind::GenericInst { expr: inner, .. } => static_type_target_name(inner),
        _ => None,
    }
}

pub(super) fn build_lifted_method_fn_map(
    program: &Program,
    fn_keys: &[String],
) -> BTreeMap<(String, String), String> {
    let key_set: BTreeSet<&str> = fn_keys.iter().map(String::as_str).collect();
    let mut map = BTreeMap::new();
    for item in &program.items {
        if let Item::Impl(imp) = item {
            let target_base = imp
                .target_ty
                .display_name()
                .split('[')
                .next()
                .unwrap_or("Self")
                .rsplit('.')
                .next()
                .unwrap_or("Self")
                .to_string();
            let target_san = sanitize_lean_ident_raw(&target_base);
            for m in &imp.methods {
                if !m.is_pure
                    || m.params.iter().any(|p| p.is_inout)
                    || !m.params.first().is_some_and(|p| p.name == "self")
                {
                    continue;
                }
                let base_key = format!("{}_{}", target_san, m.name);
                let arity_key = format!("{}_a{}", base_key, m.params.len());
                let resolved = if key_set.contains(base_key.as_str()) {
                    Some(base_key)
                } else if key_set.contains(arity_key.as_str()) {
                    Some(arity_key)
                } else {
                    None
                };
                if let Some(k) = resolved {
                    map.entry((target_base.clone(), m.name.clone())).or_insert(k);
                }
            }
        }
    }
    map
}

pub(super) fn resolve_lean_alias_head(name: &str, layout: Option<&LayoutEngine>) -> String {
    let mut cur = strip_pkg_mangle_prefix(name.rsplit('.').next().unwrap_or(name)).to_string();
    let Some(le) = layout else {
        return cur;
    };
    for _ in 0..8 {
        let next = le
            .aliases
            .get(&cur)
            .or_else(|| {
                le.aliases.iter().find_map(|(k, v)| {
                    let ks = strip_pkg_mangle_prefix(k.rsplit('.').next().unwrap_or(k.as_str()));
                    (ks == cur).then_some(v)
                })
            });
        if let Some(TypeExpr::Named { name: base, .. }) = next {
            let bshort =
                strip_pkg_mangle_prefix(base.rsplit('.').next().unwrap_or(base.as_str())).to_string();
            if bshort == cur {
                break;
            }
            cur = bshort;
        } else {
            break;
        }
    }
    cur
}

pub(super) fn is_lean_seq_type(name: &str, layout: Option<&LayoutEngine>) -> bool {
    let head = resolve_lean_alias_head(name, layout);
    matches!(head.as_str(), "List" | "GhostSeq" | "Bytes" | "BytesSlice")
}

pub(super) fn is_lean_len_type(name: &str, layout: Option<&LayoutEngine>) -> bool {
    let head = resolve_lean_alias_head(name, layout);
    matches!(
        head.as_str(),
        "List" | "GhostSeq" | "Bytes" | "BytesSlice" | "Text" | "String"
    )
}

pub(super) fn is_lean_map_or_seq_type(name: &str, layout: Option<&LayoutEngine>) -> bool {
    let head = resolve_lean_alias_head(name, layout);
    matches!(
        head.as_str(),
        "List" | "GhostSeq" | "Bytes" | "BytesSlice" | "GhostMap" | "Map"
    )
}

pub(super) fn is_lean_set_like_type(name: &str, layout: Option<&LayoutEngine>) -> bool {
    let head = resolve_lean_alias_head(name, layout);
    matches!(
        head.as_str(),
        "GhostSet" | "Set" | "GhostMultiset" | "GhostMap" | "Map"
    )
}

pub(super) fn is_supported_lean_builtin_method(
    field: &str,
    argc: usize,
    target_ty: Option<&str>,
    layout: Option<&LayoutEngine>,
) -> bool {
    match field {
        "push" => argc == 1 && target_ty.is_none_or(|t| is_lean_seq_type(t, layout)),
        "len" => argc == 0 && target_ty.is_none_or(|t| is_lean_len_type(t, layout)),
        "get" => argc == 1 && target_ty.is_none_or(|t| is_lean_map_or_seq_type(t, layout)),
        "insert" => {
            (argc == 1 && target_ty.is_none_or(|t| is_lean_set_like_type(t, layout)))
                || (argc == 2 && target_ty.is_none_or(|t| is_lean_map_or_seq_type(t, layout)))
        }
        "contains" | "count" | "union" => {
            argc == 1 && target_ty.is_none_or(|t| is_lean_set_like_type(t, layout))
        }
        "wrapping_add"
        | "wrapping_sub"
        | "wrapping_mul"
        | "read_u16_le"
        | "read_u32_le"
        | "read_u64_le"
        | "write_u16_le"
        | "write_u32_le"
        | "write_u64_le"
        | "raw" => true,
        _ => false,
    }
}

pub(super) fn render_lean_method_call(
    field: &str,
    recv: &str,
    rargs: &[String],
    target_ty: Option<&str>,
    ctx: &super::LeanRenderCtx<'_>,
) -> String {
    match field {
        "empty" if rargs.is_empty() && recv.contains("GhostSeq") => "([] : List Int)".to_string(),
        "len" if rargs.is_empty() && target_ty.is_none_or(|t| is_lean_len_type(t, ctx.layout)) => {
            format!("(Int.ofNat {}.length)", recv)
        }
        "push"
            if rargs.len() == 1 && target_ty.is_none_or(|t| is_lean_seq_type(t, ctx.layout)) =>
        {
            format!("({} ++ [{}])", recv, rargs[0])
        }
        "get"
            if rargs.len() == 1
                && target_ty.is_none_or(|t| is_lean_map_or_seq_type(t, ctx.layout)) =>
        {
            format!("(tautGet {} {})", recv, rargs[0])
        }
        "insert"
            if rargs.len() == 1
                && target_ty.is_none_or(|t| is_lean_set_like_type(t, ctx.layout)) =>
        {
            format!("(tautSetInsert {} {})", recv, rargs[0])
        }
        "insert"
            if rargs.len() == 2
                && target_ty.is_none_or(|t| is_lean_map_or_seq_type(t, ctx.layout)) =>
        {
            format!("(tautMapInsert {} {} {})", recv, rargs[0], rargs[1])
        }
        "contains"
            if rargs.len() == 1
                && target_ty.is_none_or(|t| is_lean_set_like_type(t, ctx.layout)) =>
        {
            format!("(tautSetContains {} {})", recv, rargs[0])
        }
        "count"
            if rargs.len() == 1
                && target_ty.is_none_or(|t| is_lean_set_like_type(t, ctx.layout)) =>
        {
            format!("(tautMsetCount {} {})", recv, rargs[0])
        }
        "union"
            if rargs.len() == 1
                && target_ty.is_none_or(|t| is_lean_set_like_type(t, ctx.layout)) =>
        {
            format!("(tautSetUnion {} {})", recv, rargs[0])
        }
        "wrapping_add" if rargs.len() == 1 => format!("(tautWrapAdd {} {})", recv, rargs[0]),
        "wrapping_sub" if rargs.len() == 1 => format!("(tautWrapSub {} {})", recv, rargs[0]),
        "wrapping_mul" if rargs.len() == 1 => format!("(tautWrapMul {} {})", recv, rargs[0]),
        "read_u16_le" if rargs.len() == 1 => format!("(bytesReadU16Le {} {})", recv, rargs[0]),
        "read_u32_le" if rargs.len() == 1 => format!("(bytesReadU32Le {} {})", recv, rargs[0]),
        "read_u64_le" if rargs.len() == 1 => format!("(bytesReadU64Le {} {})", recv, rargs[0]),
        "write_u16_le" if rargs.len() == 2 => {
            format!("(bytesWriteU16Le {} {} {})", recv, rargs[0], rargs[1])
        }
        "write_u32_le" if rargs.len() == 2 => {
            format!("(bytesWriteU32Le {} {} {})", recv, rargs[0], rargs[1])
        }
        "write_u64_le" if rargs.len() == 2 => {
            format!("(bytesWriteU64Le {} {} {})", recv, rargs[0], rargs[1])
        }
        "tag" if rargs.is_empty() => {
            if let Some(enum_ty) = target_ty
                && let Some(tag_fn) = ctx.repr_tag_fns.get(enum_ty)
            {
                return format!("({} {})", sanitize_lean_ident(tag_fn), recv);
            }
            if let Some(ty_name) = target_ty
                && let Some(lifted) = ctx
                    .lifted_method_fns
                    .get(&(ty_name.to_string(), "tag".to_string()))
            {
                return format!("({} {})", sanitize_lean_ident(lifted), recv);
            }
            format!("({}.tag)", recv)
        }
        "from_tag" if rargs.len() == 1 => {
            let short_recv = recv.rsplit('.').next().unwrap_or(recv);
            if let Some(ft_fn) = ctx
                .repr_from_tag_fns
                .get(recv)
                .or_else(|| ctx.repr_from_tag_fns.get(short_recv))
            {
                return format!("({} {})", sanitize_lean_ident(ft_fn), rargs[0]);
            }
            format!("({}.from_tag {})", recv, rargs[0])
        }
        _ => {
            if let Some(ty_name) = target_ty
                && let Some(lifted) = ctx
                    .lifted_method_fns
                    .get(&(ty_name.to_string(), field.to_string()))
            {
                if rargs.is_empty() {
                    return format!("({} {})", sanitize_lean_ident(lifted), recv);
                }
                return format!(
                    "({} {} {})",
                    sanitize_lean_ident(lifted),
                    recv,
                    rargs.join(" ")
                );
            }
            if rargs.is_empty() {
                format!("({}.{})", recv, sanitize_lean_ident(field))
            } else {
                format!("({}.{} {})", recv, sanitize_lean_ident(field), rargs.join(" "))
            }
        }
    }
}

pub(super) fn build_record_field_type_map(
    program: &Program,
) -> BTreeMap<(String, String), String> {
    let mut map = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(rec) = item {
            let short_rec = rec.name.rsplit('.').next().unwrap_or(rec.name.as_str());
            for fld in &rec.fields {
                if let Some(ft) = short_named_type(&fld.ty) {
                    map.insert((short_rec.to_string(), fld.name.clone()), ft);
                }
            }
        }
    }
    map
}

pub(super) fn resolve_expr_type_name(
    expr: &Expr,
    local_types: &BTreeMap<String, String>,
    record_field_types: &BTreeMap<(String, String), String>,
    repr_tag_fns: &BTreeMap<String, String>,
) -> Option<String> {
    match &expr.kind {
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
            if let Some(t) = short_named_type(ty)
                && super::is_unsigned_scalar_name(&t)
            {
                return Some(t);
            }
            resolve_expr_type_name(inner, local_types, record_field_types, repr_tag_fns)
        }
        ExprKind::GenericInst { expr: inner, .. } => {
            resolve_expr_type_name(inner, local_types, record_field_types, repr_tag_fns)
        }
        ExprKind::Ident(name) => local_types.get(name).cloned(),
        ExprKind::List(_) => Some("List".to_string()),
        ExprKind::Str(_) => Some("Text".to_string()),
        ExprKind::ByteStr(_) => Some("Bytes".to_string()),
        ExprKind::RecordLit { name, .. } | ExprKind::RecordUpdate { name, .. } => {
            Some(name.rsplit('.').next().unwrap_or(name).to_string())
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if args.is_empty() && (field == "raw" || field == "tag") {
                    return resolve_expr_type_name(
                        target,
                        local_types,
                        record_field_types,
                        repr_tag_fns,
                    );
                }
                if args.len() <= 1
                    && matches!(
                        field.as_str(),
                        "from_raw" | "from" | "new" | "with_capacity" | "empty" | "zeroed"
                    )
                {
                    let inner_target = match &target.kind {
                        ExprKind::GenericInst { expr, .. } => expr.as_ref(),
                        _ => target.as_ref(),
                    };
                    match &inner_target.kind {
                        ExprKind::Ident(tn) => return Some(tn.clone()),
                        ExprKind::Field { field: tn, .. } => return Some(tn.clone()),
                        _ => {}
                    }
                }
                if matches!(field.as_str(), "push" | "insert" | "union") {
                    return resolve_expr_type_name(
                        target,
                        local_types,
                        record_field_types,
                        repr_tag_fns,
                    );
                }
            }
            None
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(tname) = &target.kind
                && repr_tag_fns.contains_key(tname)
            {
                return Some(tname.clone());
            }
            if let ExprKind::Field { field: sub_ty, .. } = &target.kind
                && repr_tag_fns.contains_key(sub_ty)
            {
                return Some(sub_ty.clone());
            }
            let recv_ty =
                resolve_expr_type_name(target, local_types, record_field_types, repr_tag_fns)?;
            record_field_types
                .get(&(recv_ty, field.clone()))
                .cloned()
        }
        ExprKind::Unary { expr: inner, .. } => {
            resolve_expr_type_name(inner, local_types, record_field_types, repr_tag_fns)
        }
        ExprKind::Binary { op, left, right }
            if matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::Shr
            ) =>
        {
            let lt = resolve_expr_type_name(left, local_types, record_field_types, repr_tag_fns);
            let rt = resolve_expr_type_name(right, local_types, record_field_types, repr_tag_fns);
            match (lt, rt) {
                (Some(l), Some(r)) => {
                    if super::is_unsigned_scalar_name(&l) || l != "Int" {
                        Some(l)
                    } else {
                        Some(r)
                    }
                }
                (Some(l), None) => Some(l),
                (None, Some(r)) => Some(r),
                (None, None) => None,
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => b
            .tail
            .as_deref()
            .and_then(|t| resolve_expr_type_name(t, local_types, record_field_types, repr_tag_fns)),
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => then_block
            .tail
            .as_deref()
            .and_then(|t| resolve_expr_type_name(t, local_types, record_field_types, repr_tag_fns))
            .or_else(|| {
                else_branch.as_deref().and_then(|e| {
                    resolve_expr_type_name(e, local_types, record_field_types, repr_tag_fns)
                })
            }),
        _ => None,
    }
}

fn collect_block_local_types(
    blk: &Block,
    locals: &mut BTreeMap<String, String>,
    record_field_types: &BTreeMap<(String, String), String>,
    repr_tag_fns: &BTreeMap<String, String>,
) {
    for st in &blk.stmts {
        match st {
            Stmt::Let {
                name, ty, value, ..
            } => {
                let resolved = ty.as_ref().and_then(short_named_type).or_else(|| {
                    resolve_expr_type_name(value, locals, record_field_types, repr_tag_fns)
                });
                if let Some(t) = resolved {
                    locals.insert(name.clone(), t);
                }
                locals.remove(&format!("__elem__{}", name));
                if let Some(t_expr) = ty.as_ref() {
                    insert_container_elem_type(locals, name, t_expr, true);
                }
                collect_expr_local_types(value, locals, record_field_types, repr_tag_fns);
            }
            Stmt::LetRecord {
                ty, fields, value, ..
            } => {
                let rec_ty = short_named_type(ty).or_else(|| {
                    resolve_expr_type_name(value, locals, record_field_types, repr_tag_fns)
                });
                if let Some(rn) = rec_ty {
                    for (fname, bname, _) in fields {
                        if bname != "_"
                            && let Some(ft) = record_field_types.get(&(rn.clone(), fname.clone()))
                        {
                            locals.insert(bname.clone(), ft.clone());
                        }
                    }
                }
                collect_expr_local_types(value, locals, record_field_types, repr_tag_fns);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_local_types(cond, locals, record_field_types, repr_tag_fns);
                collect_block_local_types(body, locals, record_field_types, repr_tag_fns);
            }
            Stmt::For { iter, body, .. } => {
                collect_expr_local_types(iter, locals, record_field_types, repr_tag_fns);
                collect_block_local_types(body, locals, record_field_types, repr_tag_fns);
            }
            Stmt::Expr { expr, .. } | Stmt::Return { value: Some(expr), .. } => {
                collect_expr_local_types(expr, locals, record_field_types, repr_tag_fns);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_expr_local_types(t, locals, record_field_types, repr_tag_fns);
    }
}

fn collect_expr_local_types(
    expr: &Expr,
    locals: &mut BTreeMap<String, String>,
    record_field_types: &BTreeMap<(String, String), String>,
    repr_tag_fns: &BTreeMap<String, String>,
) {
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) | ExprKind::Wrapping(b) => {
            collect_block_local_types(b, locals, record_field_types, repr_tag_fns);
        }
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            collect_block_local_types(then_block, locals, record_field_types, repr_tag_fns);
            if let Some(eb) = else_branch {
                collect_expr_local_types(eb, locals, record_field_types, repr_tag_fns);
            }
        }
        ExprKind::Match { arms, .. } => {
            for arm in arms {
                collect_expr_local_types(&arm.body, locals, record_field_types, repr_tag_fns);
            }
        }
        _ => {}
    }
}

pub(super) fn is_unsigned_scalar_name(name: &str) -> bool {
    let short = strip_pkg_mangle_prefix(name.rsplit('.').next().unwrap_or(name));
    matches!(
        short,
        "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
    )
}

fn strip_pkg_mangle_prefix(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("__p")
        && let Some(idx) = rest.find("__")
        && rest[..idx].chars().all(|c| c.is_ascii_digit())
    {
        return &rest[idx + 2..];
    }
    name
}

/// Resolves a type name (including `@distinct` aliases, plain type aliases, `@ffi.repr(UInt*)`
/// enums, and unsigned-backed bitfields) through `LayoutEngine` to decide whether its underlying
/// machine representation is an unsigned integer scalar (`DEF-83`, `DEF-132`).
pub(super) fn is_unsigned_type_name(name: &str, layout: Option<&LayoutEngine>) -> bool {
    if is_unsigned_scalar_name(name) {
        return true;
    }
    let Some(le) = layout else {
        return false;
    };
    let mut cur = name.to_string();
    for _ in 0..8 {
        let short = strip_pkg_mangle_prefix(cur.rsplit('.').next().unwrap_or(cur.as_str())).to_string();
        if is_unsigned_scalar_name(&short) {
            return true;
        }
        let next = le
            .aliases
            .get(&cur)
            .or_else(|| le.aliases.get(&short))
            .or_else(|| {
                le.aliases.iter().find_map(|(k, v)| {
                    let ks = strip_pkg_mangle_prefix(k.rsplit('.').next().unwrap_or(k.as_str()));
                    (ks == short).then_some(v)
                })
            })
            .or_else(|| {
                le.generic_aliases
                    .get(&cur)
                    .or_else(|| le.generic_aliases.get(&short))
                    .or_else(|| {
                        le.generic_aliases.iter().find_map(|(k, v)| {
                            let ks = strip_pkg_mangle_prefix(
                                k.rsplit('.').next().unwrap_or(k.as_str()),
                            );
                            (ks == short).then_some(v)
                        })
                    })
                    .map(|(_, base)| base)
            });
        if let Some(TypeExpr::Named { name: base, .. }) = next {
            cur = base.clone();
            continue;
        }
        let bf = le
            .bitfields
            .get(&cur)
            .or_else(|| le.bitfields.get(&short))
            .or_else(|| {
                le.bitfields.iter().find_map(|(k, v)| {
                    let ks = strip_pkg_mangle_prefix(k.rsplit('.').next().unwrap_or(k.as_str()));
                    (ks == short).then_some(v)
                })
            });
        if let Some(bf_decl) = bf {
            if let TypeExpr::Named { name: bname, .. } = &bf_decl.backing_ty {
                return is_unsigned_type_name(bname, Some(le));
            }
            if let Some(bl) = le.bitfield_layout(&bf_decl.name) {
                return bl.backing.is_unsigned();
            }
        }
        break;
    }
    false
}

/// Returns `true` iff `expr` has an unsigned integer type (`UInt8..UInt64`/`USize`/`Byte`),
/// including `.raw()` on `@distinct UInt*` or unsigned-backed bitfields, so `>>` lowers to
/// logical `tautUshr` (`BitVec.ushiftRight`) instead of signed arithmetic `tautShr` (`DEF-83`, `DEF-132`).
pub(super) fn expr_is_unsigned_int(expr: &Expr, ctx: &super::LeanRenderCtx<'_>) -> bool {
    match &expr.kind {
        ExprKind::Cast { ty, .. } | ExprKind::TryCast { ty, .. } => {
            if let TypeExpr::Named { name, .. } = ty {
                is_unsigned_type_name(name, ctx.layout)
            } else {
                false
            }
        }
        ExprKind::Ident(name) => ctx
            .local_types
            .get(name)
            .is_some_and(|t| is_unsigned_type_name(t, ctx.layout)),
        ExprKind::Field { target, field } => {
            resolve_expr_type_name(target, ctx.local_types, ctx.record_field_types, ctx.repr_tag_fns)
                .and_then(|recv| ctx.record_field_types.get(&(recv, field.clone())))
                .is_some_and(|ft| is_unsigned_type_name(ft, ctx.layout))
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if args.is_empty() && (field == "raw" || field == "tag") {
                    return expr_is_unsigned_int(target, ctx)
                        || resolve_expr_type_name(
                            target,
                            ctx.local_types,
                            ctx.record_field_types,
                            ctx.repr_tag_fns,
                        )
                        .is_some_and(|t| is_unsigned_type_name(&t, ctx.layout));
                }
                if args.len() == 1 && matches!(field.as_str(), "from" | "new" | "from_raw") {
                    let tname = match &target.kind {
                        ExprKind::Ident(tn) => Some(tn.as_str()),
                        ExprKind::Field { field: tn, .. } => Some(tn.as_str()),
                        _ => None,
                    };
                    if let Some(tn) = tname {
                        return is_unsigned_type_name(tn, ctx.layout);
                    }
                }
            }
            false
        }
        ExprKind::Binary { op, left, right } => {
            matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::Shr
            ) && (expr_is_unsigned_int(left, ctx) || expr_is_unsigned_int(right, ctx))
        }
        ExprKind::Unary { expr: inner, .. } | ExprKind::GenericInst { expr: inner, .. } => {
            expr_is_unsigned_int(inner, ctx)
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            b.tail.as_deref().is_some_and(|t| expr_is_unsigned_int(t, ctx))
        }
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            then_block
                .tail
                .as_deref()
                .is_some_and(|t| expr_is_unsigned_int(t, ctx))
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_is_unsigned_int(e, ctx))
        }
        ExprKind::Index { target, .. } => {
            if let ExprKind::Ident(v) = &target.kind {
                if let Some(et) = ctx.local_types.get(&format!("__elem__{}", v)) {
                    return is_unsigned_type_name(et, ctx.layout);
                }
                if ctx.local_types.get(v).is_some_and(|t| t == "Bytes") {
                    return true;
                }
            }
            false
        }
        ExprKind::Match { arms, .. } => arms.iter().any(|a| expr_is_unsigned_int(&a.body, ctx)),
        _ => false,
    }
}

/// `DEF-141`: Builds a map `sanitized_enum_name -> { raw & sanitized variant names }` for all enums
/// declared in `program` so Lean 4 `match` arms, `if`-chain pattern conditions, and bare enum
/// constructor expressions emit qualified `EnumName.Variant` names with zero ambiguity.
pub(super) fn build_enum_variant_sets(program: &Program) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for item in &program.items {
        if let Item::Enum(en) = item {
            let short = en.name.rsplit('.').next().unwrap_or(en.name.as_str());
            let ename = sanitize_lean_ident(short);
            let set = out.entry(ename).or_default();
            for v in &en.variants {
                set.insert(v.name.clone());
                set.insert(sanitize_lean_ident(&v.name));
            }
        }
    }
    out
}

/// Extracts a Lean enum name hint from a function's return type (`E`, `Option[E]`, or `Result[E, _]`).
pub(super) fn extract_ret_enum_hint(
    ret_ty: Option<&TypeExpr>,
    enum_variant_sets: &BTreeMap<String, BTreeSet<String>>,
) -> Option<String> {
    let rt = ret_ty?;
    if let TypeExpr::Named { name, args, .. } = rt {
        let short = name.rsplit('.').next().unwrap_or(name.as_str());
        let sanitized = sanitize_lean_ident(short);
        if enum_variant_sets.contains_key(&sanitized) {
            return Some(sanitized);
        }
        if matches!(short, "Option" | "Result") {
            for arg in args {
                if let Some(en) = extract_ret_enum_hint(Some(arg), enum_variant_sets) {
                    return Some(en);
                }
            }
        }
    }
    None
}

/// Resolves the Lean enum name of a `match` scrutinee (via `local_types`/`record_field_types`,
/// explicit pattern qualifiers, or unique consensus across all arm variant names).
pub(super) fn resolve_match_scrutinee_enum(
    scrutinee: &Expr,
    arms: &[MatchArm],
    ctx: &super::LeanRenderCtx<'_>,
) -> Option<String> {
    if ctx.enum_variant_sets.is_empty() {
        return None;
    }
    if let Some(ty_name) = resolve_expr_type_name(
        scrutinee,
        ctx.local_types,
        ctx.record_field_types,
        ctx.repr_tag_fns,
    ) {
        let short = ty_name.rsplit('.').next().unwrap_or(ty_name.as_str());
        let sanitized = sanitize_lean_ident(short);
        if ctx.enum_variant_sets.contains_key(&sanitized) {
            return Some(sanitized);
        }
    }
    // Fallback 1: any explicitly qualified variant pattern (`EnumName.Variant`) in arms.
    for arm in arms {
        for pat in &arm.patterns {
            let qname = match pat {
                Pattern::Variant { name, .. } | Pattern::VariantMulti { name, .. } => {
                    Some(name.as_str())
                }
                _ => None,
            };
            if let Some(qn) = qname
                && let Some((pfx, _)) = qn.rsplit_once('.')
                && !pfx.is_empty()
            {
                let short = pfx.rsplit('.').next().unwrap_or(pfx);
                let sanitized = sanitize_lean_ident(short);
                if ctx.enum_variant_sets.contains_key(&sanitized) {
                    return Some(sanitized);
                }
            }
        }
    }
    // Fallback 2: unique enum whose variant set covers all variant names in arms.
    let mut pat_variants: BTreeSet<&str> = BTreeSet::new();
    for arm in arms {
        for pat in &arm.patterns {
            match pat {
                Pattern::Variant { name, .. } | Pattern::VariantMulti { name, .. } => {
                    let short = name.rsplit('.').next().unwrap_or(name.as_str());
                    if !matches!(short, "Some" | "None" | "Ok" | "Err") {
                        pat_variants.insert(short);
                    }
                }
                Pattern::Ident(s, _) => {
                    if !matches!(s.as_str(), "Some" | "None" | "Ok" | "Err")
                        && ctx.enum_variant_sets.values().any(|vs| vs.contains(s.as_str()))
                    {
                        pat_variants.insert(s.as_str());
                    }
                }
                _ => {}
            }
        }
    }
    if !pat_variants.is_empty() {
        let matches: Vec<&String> = ctx
            .enum_variant_sets
            .iter()
            .filter(|(_, vs)| pat_variants.iter().all(|pv| vs.contains(*pv)))
            .map(|(en, _)| en)
            .collect();
        if matches.len() == 1 {
            return Some(matches[0].clone());
        }
    }
    None
}

/// Qualifies an enum variant name (including `D-76` target-typed `.Variant` shorthands)
/// to `EnumName.Variant` using `preferred_enum` first, falling back to a unique global owner
/// in `enum_variant_sets` (`DEF-141`, `DEF-183`).
pub(super) fn qualify_lean_enum_variant(
    raw_name: &str,
    preferred_enum: Option<&str>,
    enum_variant_sets: &BTreeMap<String, BTreeSet<String>>,
) -> Option<String> {
    let trimmed = raw_name.strip_prefix('.').unwrap_or(raw_name);
    if let Some(mapped) = super::map_lean_ctor_name(trimmed) {
        return Some(mapped.to_string());
    }
    if trimmed.contains('.') {
        let segs: Vec<&str> = trimmed.split('.').filter(|s| !s.is_empty()).collect();
        if segs.len() >= 2 {
            let en_cand = sanitize_lean_ident(segs[segs.len() - 2]);
            let v_cand = segs[segs.len() - 1];
            if enum_variant_sets
                .get(&en_cand)
                .is_some_and(|vs| vs.contains(v_cand))
            {
                return Some(format!("{}.{}", en_cand, sanitize_lean_ident(v_cand)));
            }
        }
        let parts: Vec<String> = segs.into_iter().map(sanitize_lean_ident).collect();
        return Some(parts.join("."));
    }
    if let Some(en) = preferred_enum
        && let Some(vs) = enum_variant_sets.get(en)
        && vs.contains(trimmed)
    {
        return Some(format!("{}.{}", en, sanitize_lean_ident(trimmed)));
    }
    let owners: Vec<&String> = enum_variant_sets
        .iter()
        .filter(|(_, vs)| vs.contains(trimmed))
        .map(|(en, _)| en)
        .collect();
    if owners.len() == 1 {
        return Some(format!("{}.{}", owners[0], sanitize_lean_ident(trimmed)));
    }
    None
}

fn insert_container_elem_type(
    locals: &mut BTreeMap<String, String>,
    key: &str,
    ty: &TypeExpr,
    overwrite: bool,
) {
    let elem_ty = match ty {
        TypeExpr::Named { name, args, .. }
            if (name == "List" || name == "Slice" || name == "GhostSeq") && args.len() == 1 =>
        {
            short_named_type(&args[0])
        }
        TypeExpr::Named { name, args, .. } if name == "Bytes" && args.is_empty() => {
            Some("UInt8".to_string())
        }
        TypeExpr::Array { elem, .. } => short_named_type(elem),
        _ => None,
    };
    if let Some(et) = elem_ty {
        let ek = format!("__elem__{}", key);
        if overwrite {
            locals.insert(ek, et);
        } else {
            locals.entry(ek).or_insert(et);
        }
    }
}

pub(super) fn build_fn_local_types(
    f: &FnDecl,
    record_field_types: &BTreeMap<(String, String), String>,
    repr_tag_fns: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut locals = BTreeMap::new();
    for p in &f.params {
        if let Some(t) = short_named_type(&p.ty) {
            locals.insert(p.name.clone(), t);
        }
        insert_container_elem_type(&mut locals, &p.name, &p.ty, true);
    }
    collect_block_local_types(&f.body, &mut locals, record_field_types, repr_tag_fns);
    if !locals.contains_key("result")
        && let Some(rt) = &f.ret_ty
    {
        if let Some(t) = short_named_type(rt) {
            locals.insert("result".to_string(), t);
        }
        insert_container_elem_type(&mut locals, "result", rt, false);
    }
    locals
}

/// Builds the local-type map for rendering `ensures` postconditions, unconditionally
/// binding `"result"` (and `"__elem__result"` for container return types) to the function's
/// declared return type.
pub(super) fn build_fn_post_local_types(
    f: &FnDecl,
    record_field_types: &BTreeMap<(String, String), String>,
    repr_tag_fns: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut locals = build_fn_local_types(f, record_field_types, repr_tag_fns);
    locals.remove("__elem__result");
    if let Some(rt) = &f.ret_ty {
        if let Some(t) = short_named_type(rt) {
            locals.insert("result".to_string(), t);
        }
        insert_container_elem_type(&mut locals, "result", rt, true);
    }
    locals
}

pub(super) fn expr_uses_bitwise(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary { op, left, right } => {
            matches!(
                op,
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
            ) || expr_uses_bitwise(left)
                || expr_uses_bitwise(right)
        }
        ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => expr_uses_bitwise(left) || expr_uses_bitwise(right),
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Old(inner)
        | ExprKind::GenericInst { expr: inner, .. } => expr_uses_bitwise(inner),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_uses_bitwise(cond)
                || block_uses_bitwise(then_block)
                || else_branch.as_deref().is_some_and(expr_uses_bitwise)
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            block_uses_bitwise(b)
        }
        ExprKind::Call { callee, args } => {
            expr_uses_bitwise(callee) || args.iter().any(|a| expr_uses_bitwise(&a.value))
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_uses_bitwise(scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_uses_bitwise)
                        || expr_uses_bitwise(&a.body)
                })
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().any(expr_uses_bitwise),
        ExprKind::ArrayRepeat { value, .. } => expr_uses_bitwise(value),
        ExprKind::RecordLit { fields, .. } => fields.iter().any(|(_, v)| expr_uses_bitwise(v)),
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_uses_bitwise(base) || fields.iter().any(|(_, v)| expr_uses_bitwise(v))
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_uses_bitwise(lo) || expr_uses_bitwise(hi) || expr_uses_bitwise(body)
        }
        ExprKind::Lambda { body, .. } => expr_uses_bitwise(body),
        _ => false,
    }
}

pub(super) fn block_uses_bitwise(b: &Block) -> bool {
    b.stmts.iter().any(|st| match st {
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::LetRecord { value, .. }
        | Stmt::Assign { value, .. }
        | Stmt::Expr { expr: value, .. }
        | Stmt::Assert { cond: value, .. } => expr_uses_bitwise(value),
        Stmt::Return { value: Some(v), .. } => expr_uses_bitwise(v),
        Stmt::While { cond, body, .. } => expr_uses_bitwise(cond) || block_uses_bitwise(body),
        Stmt::For { iter, body, .. } => expr_uses_bitwise(iter) || block_uses_bitwise(body),
        Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
            block_uses_bitwise(body)
        }
        _ => false,
    }) || b.tail.as_deref().is_some_and(expr_uses_bitwise)
}

pub(super) fn expr_uses_bytes_codec(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            let hit = match &callee.kind {
                ExprKind::Ident(s) => matches!(
                    s.as_str(),
                    "bytes_read_u16_le"
                        | "bytes_read_u32_le"
                        | "bytes_read_u64_le"
                        | "bytes_write_u16_le"
                        | "bytes_write_u32_le"
                        | "bytes_write_u64_le"
                        | "bytes_len"
                ),
                ExprKind::Field { field, .. } => matches!(
                    field.as_str(),
                    "read_u16_le"
                        | "read_u32_le"
                        | "read_u64_le"
                        | "write_u16_le"
                        | "write_u32_le"
                        | "write_u64_le"
                ),
                _ => false,
            };
            hit || expr_uses_bytes_codec(callee)
                || args.iter().any(|a| expr_uses_bytes_codec(&a.value))
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => expr_uses_bytes_codec(left) || expr_uses_bytes_codec(right),
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Old(inner)
        | ExprKind::GenericInst { expr: inner, .. } => expr_uses_bytes_codec(inner),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_uses_bytes_codec(cond)
                || block_uses_bytes_codec(then_block)
                || else_branch.as_deref().is_some_and(expr_uses_bytes_codec)
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            block_uses_bytes_codec(b)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_uses_bytes_codec(scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_uses_bytes_codec)
                        || expr_uses_bytes_codec(&a.body)
                })
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().any(expr_uses_bytes_codec),
        ExprKind::ArrayRepeat { value, .. } => expr_uses_bytes_codec(value),
        ExprKind::RecordLit { fields, .. } => fields.iter().any(|(_, v)| expr_uses_bytes_codec(v)),
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_uses_bytes_codec(base) || fields.iter().any(|(_, v)| expr_uses_bytes_codec(v))
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_uses_bytes_codec(lo) || expr_uses_bytes_codec(hi) || expr_uses_bytes_codec(body)
        }
        ExprKind::Lambda { body, .. } => expr_uses_bytes_codec(body),
        _ => false,
    }
}

pub(super) fn block_uses_bytes_codec(b: &Block) -> bool {
    b.stmts.iter().any(|st| match st {
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::LetRecord { value, .. }
        | Stmt::Assign { value, .. }
        | Stmt::Expr { expr: value, .. }
        | Stmt::Assert { cond: value, .. } => expr_uses_bytes_codec(value),
        Stmt::Return { value: Some(v), .. } => expr_uses_bytes_codec(v),
        Stmt::While { cond, body, .. } => {
            expr_uses_bytes_codec(cond) || block_uses_bytes_codec(body)
        }
        Stmt::For { iter, body, .. } => expr_uses_bytes_codec(iter) || block_uses_bytes_codec(body),
        Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
            block_uses_bytes_codec(body)
        }
        _ => false,
    }) || b.tail.as_deref().is_some_and(expr_uses_bytes_codec)
}

pub(super) fn rendered_lean_uses_bytes_prelude(s: &str) -> bool {
    s.contains("bytesReadU16Le")
        || s.contains("bytesReadU32Le")
        || s.contains("bytesReadU64Le")
        || s.contains("bytesWriteU16Le")
        || s.contains("bytesWriteU32Le")
        || s.contains("bytesWriteU64Le")
        || s.contains("bytesLen")
}

pub(super) fn rendered_lean_uses_bitwise_prelude(s: &str) -> bool {
    s.contains("tautBand")
        || s.contains("tautBor")
        || s.contains("tautBxor")
        || s.contains("tautShl")
        || s.contains("tautShr")
        || s.contains("tautUshr")
        || s.contains("tautBnot")
        || s.contains("tautPack")
        || s.contains("taut_bv_")
}
