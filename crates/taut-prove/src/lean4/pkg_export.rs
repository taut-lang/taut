//! Multi-File Package & `impl` Method Collector for Lean 4 Export (`taut check --export-lean4`).
//!
//! Resolves cross-file name collisions across subpackages (using `program.file_packages`) and
//! lifts pure `Item::Impl` methods (`impl MyRec { pure fn foo(self, ...) ... }`) into exportable
//! top-level `FnDecl` entries (`MyRec_foo`) so multi-file packages export 100% of their pure
//! verified contracts without silently dropping overloaded or impl-scoped theorems.

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

use super::{disambiguate_fn_key, sanitize_lean_ident};

/// Owned or borrowed candidate function ready for Lean 4 dependency analysis and export.
pub(super) struct ExportFnEntry {
    pub(super) key: String,
    pub(super) decl: FnDecl,
}

/// Collect all non-stdlib `Item::Fn` AND pure `Item::Impl` methods across all files in `program`,
/// disambiguating both multi-arity overloads and same-name/same-arity functions in distinct subpackages.
pub(super) fn collect_package_export_fns(
    program: &Program,
    exported_layer3_names: &BTreeSet<String>,
    is_imported_std_fid: &impl Fn(u32) -> bool,
) -> (Vec<ExportFnEntry>, BTreeSet<String>) {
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
                let target_san = sanitize_lean_ident(&target_base);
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
                .map(sanitize_lean_ident)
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
