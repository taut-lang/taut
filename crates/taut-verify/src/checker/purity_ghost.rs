//! Automatic purity and ghost-only inference passes (Milestone M1).
//!
//! Design invariants:
//! - **Private Purity Inference (`infer_private_pure_fns`)**: Module-local private functions
//!   (`!is_pub`, non-`async`, non-`inout`, no declared effects, no impure builtins/externs/`unsafe`/`await`)
//!   are inferred pure via a conservative call-graph fixed point, so everyday helper functions can be
//!   used directly in `requires`/`ensures`/`where`/`assert` without boilerplate `pure` annotations.
//!   Public (`pub fn`) functions without `pure` keep their explicit API purity boundary (`E0610`).
//! - **Automatic Ghost-Only Classification (`infer_ghost_only_fns`)**: Functions whose signature uses
//!   ghost types (`GhostSeq`/`GhostMap`/`GhostSet`/`GhostMultiset`/`ghost record`) or whose body is
//!   purely a tactic proof block (`proof { ... }` / `by { ... }`) are automatically classified as
//!   ghost-only (0-byte erased at runtime, `E0703` if called from runtime code), eliminating
//!   redundant `ghost fn` / `proof fn` boilerplate.

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Fixed-point purity inference for private (`!is_pub`) top-level functions.
/// Delegates to the single canonical implementation in [`taut_prove::purity`] so
/// `taut-verify` and `taut-prove::lean4` always agree on inferred private purity.
#[allow(clippy::too_many_arguments)]
pub(super) fn infer_private_pure_fns(
    program: &Program,
    all_fns: &BTreeMap<String, FnDecl>,
    fn_overloads: &BTreeMap<String, Vec<FnDecl>>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    records: &BTreeMap<String, RecordDecl>,
    enum_variants: &BTreeMap<String, super::VariantInfo>,
    inherent_methods: &BTreeMap<(String, String), Vec<FnDecl>>,
    impl_methods: &BTreeMap<(String, String), Vec<(String, FnDecl)>>,
) -> BTreeSet<String> {
    let method_flags = inherent_methods
        .iter()
        .flat_map(|((_, mname), cands)| {
            cands
                .iter()
                .map(move |m| (mname.as_str(), m.is_pure && !m.params.first().is_some_and(|p| p.is_inout)))
        })
        .chain(impl_methods.iter().flat_map(|((_, mname), cands)| {
            cands
                .iter()
                .map(move |(_, m)| (mname.as_str(), m.is_pure && !m.params.first().is_some_and(|p| p.is_inout)))
        }));
    let pure_method_names = taut_prove::build_pure_method_name_set(method_flags);
    let fn_is_pure: BTreeMap<String, bool> = all_fns
        .iter()
        .map(|(k, f)| (k.clone(), f.is_pure))
        .collect();
    let overloaded_fns: BTreeSet<String> = fn_overloads
        .iter()
        .filter_map(|(k, v)| (v.len() > 1).then_some(k.clone()))
        .collect();
    let extern_fn_names: BTreeSet<String> = extern_fns.keys().cloned().collect();
    let record_names: BTreeSet<String> = records.keys().cloned().collect();
    let enum_variant_names: BTreeSet<String> = enum_variants.keys().cloned().collect();
    let tables = taut_prove::PurityTables {
        fn_is_pure: &fn_is_pure,
        overloaded_fns: &overloaded_fns,
        extern_fn_names: &extern_fn_names,
        record_names: &record_names,
        enum_variant_names: &enum_variant_names,
        pure_method_names: &pure_method_names,
    };
    taut_prove::infer_private_pure_fns_with_tables(program, &tables)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn infer_private_pure_methods(
    program: &Program,
    all_fns: &BTreeMap<String, FnDecl>,
    fn_overloads: &BTreeMap<String, Vec<FnDecl>>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    records: &BTreeMap<String, RecordDecl>,
    enum_variants: &BTreeMap<String, super::VariantInfo>,
    inherent_methods: &BTreeMap<(String, String), Vec<FnDecl>>,
    impl_methods: &BTreeMap<(String, String), Vec<(String, FnDecl)>>,
    inferred_pure_fns: &BTreeSet<String>,
) -> BTreeSet<(String, String)> {
    let method_flags = inherent_methods
        .iter()
        .flat_map(|((_, mname), cands)| {
            cands
                .iter()
                .map(move |m| (mname.as_str(), m.is_pure && !m.params.first().is_some_and(|p| p.is_inout)))
        })
        .chain(impl_methods.iter().flat_map(|((_, mname), cands)| {
            cands
                .iter()
                .map(move |(_, m)| (mname.as_str(), m.is_pure && !m.params.first().is_some_and(|p| p.is_inout)))
        }));
    let pure_method_names = taut_prove::build_pure_method_name_set(method_flags);
    let fn_is_pure: BTreeMap<String, bool> = all_fns
        .iter()
        .map(|(k, f)| (k.clone(), f.is_pure))
        .collect();
    let overloaded_fns: BTreeSet<String> = fn_overloads
        .iter()
        .filter_map(|(k, v)| (v.len() > 1).then_some(k.clone()))
        .collect();
    let extern_fn_names: BTreeSet<String> = extern_fns.keys().cloned().collect();
    let record_names: BTreeSet<String> = records.keys().cloned().collect();
    let enum_variant_names: BTreeSet<String> = enum_variants.keys().cloned().collect();
    let tables = taut_prove::PurityTables {
        fn_is_pure: &fn_is_pure,
        overloaded_fns: &overloaded_fns,
        extern_fn_names: &extern_fn_names,
        record_names: &record_names,
        enum_variant_names: &enum_variant_names,
        pure_method_names: &pure_method_names,
    };
    taut_prove::infer_private_pure_methods_with_tables(program, &tables, inferred_pure_fns)
}

/// Returns `true` when `body` consists solely of tactic proof blocks (`proof { ... }` / `by { ... }`)
/// with zero runtime statements and no tail expression.
pub(crate) fn body_is_pure_tactic_proof(body: &Block) -> bool {
    body.tail.is_none()
        && !body.stmts.is_empty()
        && body
            .stmts
            .iter()
            .all(|s| matches!(s, Stmt::Ghost { proof_steps: Some(_), .. }))
}

/// Returns `true` when `body` contains ANY Layer-3 tactic proof block (`proof { ... }` / `by { ... }`)
/// anywhere inside its statements or nested expressions (delegating to the shared exhaustive
/// `taut_prove::tactic::collect_tactic_blocks_in_block` visitor so discovery and verification
/// never diverge).
pub(crate) fn block_contains_tactic_proof(body: &Block) -> bool {
    let mut blocks = Vec::new();
    taut_prove::tactic::collect_tactic_blocks_in_block(body, &mut blocks);
    !blocks.is_empty()
}

/// Returns `true` iff `f` is a Layer-3 proof function whose entire definition is erased to 0 bytes
/// at runtime (`proof fn` attribute or a body composed strictly of tactic proof blocks).
pub(crate) fn is_erased_layer3_proof_fn(f: &FnDecl) -> bool {
    f.attrs.iter().any(|a| a.name == "proof.fn") || body_is_pure_tactic_proof(&f.body)
}

/// Automatically infers functions that are ghost-only (0-byte erased at runtime, `E0703` if called
/// from runtime code) so users do not need to write `ghost fn` or `proof fn` on tactic theorems
/// or pure ghost-only helpers.
pub(super) fn infer_ghost_only_fns(
    program: &Program,
    records: &BTreeMap<String, RecordDecl>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> BTreeSet<String> {
    let _ = (records, type_aliases);
    let mut out = BTreeSet::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            if f.is_ghost || body_is_pure_tactic_proof(&f.body) {
                out.insert(f.name.clone());
            }
        }
    }
    out
}
