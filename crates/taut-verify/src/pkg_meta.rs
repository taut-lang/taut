//! Binary/Compact Per-Package Interface Summary (`.tautmeta`) & Separate Verification (`Wave 7A` + `Wave 8C`).
//!
//! Captures the verified public surface of a Taut package (`pub` / `pub(pkg)` functions,
//! records, enums, type aliases, constants, contracts, purity/modifies summaries,
//! `@mem.thread_local` flags, bare-metal `@codegen.*` attrs, and C-ABI layout digests) PLUS
//! exact `source_digest`, `upstream_iface_digests`, and verified per-package `proof_summary`
//! in a deterministic SHA-256-sealed binary envelope (`TAUTMETA\x00\x02`).
//!
//! Separate-verification `taut check` walks the topological package DAG, validates each
//! package's `.tautmeta` fail-closed (SHA-256 + `source_digest` + upstream public interface
//! digests), and completely skips Phase-1/Phase-2/MIR-CFG re-verification
//! for untouched or private-upstream-edit-isolated packages.

use crate::checker::{CheckReport, Diagnostic, ProofRecord, ProofTier};
use crate::db::{Sha256FmtWriter, canonical_std_rel_path, write_span_agnostic_debug};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use taut_syntax::Span;
use taut_syntax::ast::*;
use taut_syntax::layout::{
    LayoutEngine, codegen_link_section_attr, explicit_align_attr, has_codegen_naked_attr,
    has_codegen_used_attr, has_packed_attr, has_thread_local_type_attr, is_c_layout_attrs,
};

pub const PKG_META_FORMAT_VERSION: u32 = 4;
pub const PKG_META_MAGIC: &[u8; 10] = b"TAUTMETA\x00\x04";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedFieldMeta {
    pub name: String,
    pub ty: String,
    #[serde(default)]
    pub is_pub: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub byte_offset: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedRecordMeta {
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_params: Vec<String>,
    pub fields: Vec<ExportedFieldMeta>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub where_clauses: Vec<String>,
    #[serde(default)]
    pub is_linear: bool,
    #[serde(default)]
    pub is_thread_local: bool,
    #[serde(default)]
    pub is_c_layout: bool,
    #[serde(default)]
    pub is_packed: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub explicit_align: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub size_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub align_bytes: Option<usize>,
    pub layout_digest: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedVariantMeta {
    pub name: String,
    pub payload_tys: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedEnumMeta {
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_params: Vec<String>,
    pub variants: Vec<ExportedVariantMeta>,
    #[serde(default)]
    pub is_thread_local: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedTypeMeta {
    pub name: String,
    pub target: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub predicate: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedConstMeta {
    pub name: String,
    pub ty: String,
    pub is_static_global: bool,
    pub is_thread_local: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub link_section: Option<String>,
    #[serde(default)]
    pub is_used: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedParamMeta {
    pub name: String,
    pub ty: String,
    #[serde(default)]
    pub is_inout: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedFnMeta {
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_params: Vec<String>,
    pub params: Vec<ExportedParamMeta>,
    pub ret_ty: String,
    #[serde(default)]
    pub is_pure: bool,
    #[serde(default)]
    pub is_async: bool,
    #[serde(default)]
    pub is_unsafe: bool,
    #[serde(default)]
    pub is_no_heap: bool,
    #[serde(default)]
    pub is_no_cow: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ensures: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub modifies: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub link_section: Option<String>,
    #[serde(default)]
    pub is_naked: bool,
    #[serde(default)]
    pub is_used: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pure_body_digest: Option<String>,
}

/// Compact file-path-relative proof record stored inside `.tautmeta` so replaying cached
/// proofs across runs accurately re-anchors `span.file_id` even when `file_id` numbering shifts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CachedPkgProofEntry {
    pub file_idx: u16,
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
    pub tier: ProofTier,
    pub obligation: String,
    #[serde(default)]
    pub kind: crate::ObligationKind,
    #[serde(default)]
    pub category: crate::ObligationCategory,
    #[serde(default)]
    pub fn_name: String,
    #[serde(default)]
    pub ordinal: u32,
}

/// Compact file-path-relative warning record stored inside `.tautmeta` so cached checks
/// still surface suppressible warnings (e.g. `W0451`) with accurate `span.file_id`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CachedPkgWarningEntry {
    pub file_idx: u16,
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
    pub code: String,
    pub message: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
}

/// Verified per-package proof summary & compact proof entries for `.tautmeta` short-circuiting.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PkgProofSummary {
    pub l0_count: usize,
    pub l1_count: usize,
    pub lean4_count: usize,
    pub bounds_checks_elided: usize,
    pub overflow_free_ops: usize,
    pub nonzero_divs_proved: usize,
    pub infallible_casts: usize,
    pub contract_proofs: usize,
    pub farkas_kernel_audited: usize,
    /// Canonical file keys referenced by `proofs[i].file_idx` and `warnings[i].file_idx`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub file_table: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proofs: Vec<CachedPkgProofEntry>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<CachedPkgWarningEntry>,
}

pub(crate) fn canonical_meta_file_key(path: &str) -> String {
    if let Some(std_rel) = canonical_std_rel_path(path) {
        return std_rel;
    }
    if let Ok(canon) = std::fs::canonicalize(path) {
        return canon.to_string_lossy().replace('\\', "/");
    }
    path.replace('\\', "/")
}

impl PkgProofSummary {
    pub fn from_proof_records(
        prog: &Program,
        proofs: &[ProofRecord],
        warnings: &[Diagnostic],
        bounds_checks_elided: usize,
        overflow_free_ops: usize,
        nonzero_divs_proved: usize,
        infallible_casts: usize,
        farkas_kernel_audited: usize,
    ) -> Self {
        let mut file_table: Vec<String> = Vec::new();
        let mut key_to_idx: BTreeMap<String, u16> = BTreeMap::new();
        let mut intern_fid = |fid: u32| -> u16 {
            let fkey = prog
                .source_files
                .get(fid as usize)
                .map(|s| canonical_meta_file_key(s))
                .unwrap_or_else(|| "<inline>".to_string());
            if let Some(&idx) = key_to_idx.get(&fkey) {
                idx
            } else {
                let idx = file_table.len().min(u16::MAX as usize) as u16;
                file_table.push(fkey.clone());
                key_to_idx.insert(fkey, idx);
                idx
            }
        };
        let mut entries: Vec<CachedPkgProofEntry> = Vec::with_capacity(proofs.len());
        let mut l0_count = 0usize;
        let mut l1_count = 0usize;
        let mut lean4_count = 0usize;
        let mut contract_proofs = 0usize;

        for p in proofs {
            match p.tier {
                ProofTier::L0Fast => l0_count += 1,
                ProofTier::Lean4Verified => lean4_count += 1,
                ProofTier::L1Smt => l1_count += 1,
            }
            if !p.category.is_zero_annotation_safety() {
                contract_proofs += 1;
            }
            let fidx = intern_fid(p.span.file_id);
            entries.push(CachedPkgProofEntry {
                file_idx: fidx,
                start: p.span.start,
                end: p.span.end,
                line: p.span.line,
                col: p.span.col,
                tier: p.tier,
                obligation: p.obligation.clone(),
                kind: p.kind,
                category: p.category,
                fn_name: p.id.fn_name.clone(),
                ordinal: p.id.ordinal,
            });
        }

        let mut warning_entries: Vec<CachedPkgWarningEntry> = Vec::with_capacity(warnings.len());
        for w in warnings {
            let fidx = intern_fid(w.span.file_id);
            warning_entries.push(CachedPkgWarningEntry {
                file_idx: fidx,
                start: w.span.start,
                end: w.span.end,
                line: w.span.line,
                col: w.span.col,
                code: w.code.clone(),
                message: w.message.clone(),
                notes: w.notes.clone(),
            });
        }

        Self {
            l0_count,
            l1_count,
            lean4_count,
            bounds_checks_elided,
            overflow_free_ops,
            nonzero_divs_proved,
            infallible_casts,
            contract_proofs,
            farkas_kernel_audited,
            file_table,
            proofs: entries,
            warnings: warning_entries,
        }
    }

    /// Re-anchors stored proof entries to the live `file_id`s of `prog`.
    /// Returns `None` (fail-closed cache miss) if any referenced file cannot be mapped.
    pub fn reanchor_proof_records(&self, prog: &Program) -> Option<Vec<ProofRecord>> {
        let mut live_by_key: BTreeMap<String, u32> = BTreeMap::new();
        for (fid, path) in prog.source_files.iter().enumerate() {
            live_by_key.insert(canonical_meta_file_key(path), fid as u32);
        }
        self.reanchor_proof_records_with_map(&live_by_key)
    }

    pub(crate) fn reanchor_proof_records_with_map(
        &self,
        live_by_key: &BTreeMap<String, u32>,
    ) -> Option<Vec<ProofRecord>> {
        let mut idx_to_fid: Vec<u32> = Vec::with_capacity(self.file_table.len());
        for fkey in &self.file_table {
            if fkey == "<inline>" {
                idx_to_fid.push(0);
            } else {
                let &live_fid = live_by_key.get(fkey)?;
                idx_to_fid.push(live_fid);
            }
        }
        let mut out = Vec::with_capacity(self.proofs.len());
        for e in &self.proofs {
            let fid = *idx_to_fid.get(e.file_idx as usize)?;
            out.push(ProofRecord::new(
                e.obligation.clone(),
                e.tier,
                Span {
                    file_id: fid,
                    start: e.start,
                    end: e.end,
                    line: e.line,
                    col: e.col,
                },
                e.kind,
                e.category,
                e.fn_name.clone(),
                e.ordinal,
            ));
        }
        Some(out)
    }

    pub(crate) fn reanchor_warnings_with_map(
        &self,
        live_by_key: &BTreeMap<String, u32>,
    ) -> Option<Vec<Diagnostic>> {
        if self.warnings.is_empty() {
            return Some(Vec::new());
        }
        let mut idx_to_fid: Vec<u32> = Vec::with_capacity(self.file_table.len());
        for fkey in &self.file_table {
            if fkey == "<inline>" {
                idx_to_fid.push(0);
            } else {
                let &live_fid = live_by_key.get(fkey)?;
                idx_to_fid.push(live_fid);
            }
        }
        let mut out = Vec::with_capacity(self.warnings.len());
        for e in &self.warnings {
            let fid = *idx_to_fid.get(e.file_idx as usize)?;
            out.push(Diagnostic {
                code: e.code.clone(),
                message: e.message.clone(),
                span: Span {
                    file_id: fid,
                    start: e.start,
                    end: e.end,
                    line: e.line,
                    col: e.col,
                },
                notes: e.notes.clone(),
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        Some(out)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PackageMetaSummary {
    pub format_version: u32,
    pub compiler_version: String,
    pub package_name: String,
    /// Exact content/AST/config/Lean-proof digest of all `.taut` files in this package.
    #[serde(default)]
    pub source_digest: String,
    /// Imported upstream package name -> its verified `public_interface_digest`.
    #[serde(default)]
    pub upstream_iface_digests: BTreeMap<String, String>,
    pub public_interface_digest: String,
    #[serde(default)]
    pub proof_summary: PkgProofSummary,
    /// Phase-1 inferred postconditions for `pub pure` functions in this package.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub pub_inferred_ensures: BTreeMap<String, Vec<Expr>>,
    /// Verified `MirFnSummary` entries for `pub` functions in this package.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub pub_fn_summaries: BTreeMap<String, crate::mir::MirFnSummary>,
    /// True if this package contains global protocol/lock/sync/gpu-graph/layer3 items.
    #[serde(default)]
    pub has_global_checks: bool,
    /// Sandboxed `@embed` asset digests `(relative_posix_path, sha256_hex)` owned by this package.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub embedded_assets: Vec<(String, String)>,
    pub records: Vec<ExportedRecordMeta>,
    pub enums: Vec<ExportedEnumMeta>,
    pub types: Vec<ExportedTypeMeta>,
    pub consts: Vec<ExportedConstMeta>,
    pub fns: Vec<ExportedFnMeta>,
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    format!("{:x}", h.finalize())
}

fn span_agnostic_expr_digest(expr: &Expr) -> String {
    let mut w = Sha256FmtWriter::new();
    let raw = format!("{:?}", expr.kind);
    write_span_agnostic_debug(&mut w, &raw);
    w.finish_hex()
}

fn expr_brief(expr: &Expr) -> String {
    taut_syntax::ast_helpers::expr_brief(expr)
}

fn build_exported_fn_meta(
    f: &FnDecl,
    verified_pure_fns: &BTreeMap<String, bool>,
    verified_modifies: &BTreeMap<String, Vec<String>>,
    non_int_types: &std::collections::BTreeSet<String>,
) -> ExportedFnMeta {
    let is_pure = f.is_pure || verified_pure_fns.get(&f.name).copied().unwrap_or(false);
    let pure_body_digest = if is_pure
        && crate::pkg_digest::fn_body_may_unfold_as_pure_callee(f, non_int_types)
    {
        let mut w = Sha256FmtWriter::new();
        let raw = format!("{:?}", f.body);
        write_span_agnostic_debug(&mut w, &raw);
        Some(w.finish_hex())
    } else {
        None
    };
    let mut modifies: Vec<String> = verified_modifies
        .get(&f.name)
        .cloned()
        .unwrap_or_default();
    if modifies.is_empty() {
        modifies = f
            .params
            .iter()
            .filter(|p| p.is_inout)
            .map(|p| p.name.clone())
            .collect();
    }
    ExportedFnMeta {
        name: f.name.clone(),
        type_params: f.type_params.clone(),
        params: f
            .params
            .iter()
            .map(|p| ExportedParamMeta {
                name: p.name.clone(),
                ty: p.ty.display_name(),
                is_inout: p.is_inout,
            })
            .collect(),
        ret_ty: f
            .ret_ty
            .as_ref()
            .map(|t| t.display_name())
            .unwrap_or_else(|| "Unit".into()),
        is_pure,
        is_async: f.is_async,
        is_unsafe: f.is_unsafe,
        is_no_heap: f.attrs.iter().any(|a| a.name == "mem.no_heap"),
        is_no_cow: f.attrs.iter().any(|a| a.name == "mem.no_cow"),
        requires: f.requires.iter().map(expr_brief).collect(),
        ensures: f.ensures.iter().map(expr_brief).collect(),
        modifies,
        link_section: codegen_link_section_attr(&f.attrs).map(str::to_string),
        is_naked: has_codegen_naked_attr(&f.attrs),
        is_used: has_codegen_used_attr(&f.attrs),
        pure_body_digest,
    }
}

/// Builds a deterministic `.tautmeta` summary capturing ONLY the public interface
/// (`pub` / `pub(pkg)`) of the root user package (excluding private function bodies and `std/`).
pub fn build_pkg_meta(
    prog: &Program,
    package_name: &str,
    report: Option<&CheckReport>,
) -> PackageMetaSummary {
    let mut source_w = Sha256FmtWriter::new();
    let _ = writeln!(source_w, "pkg_src:v{}:{}", PKG_META_FORMAT_VERSION, package_name);
    for item in &prog.items {
        let fid = crate::db::item_file_id(item) as usize;
        let is_user = prog
            .source_files
            .get(fid)
            .is_none_or(|p| crate::db::canonical_std_rel_path(p).is_none());
        if is_user {
            let dbg = format!("{:?}", item);
            crate::db::write_node_id_agnostic_debug(&mut source_w, &dbg);
        }
    }
    let proof_summary = match report {
        Some(rep) => PkgProofSummary::from_proof_records(
            prog,
            &rep.proofs,
            &rep.warnings,
            rep.summary.bounds_checks_elided,
            rep.summary.overflow_free_ops,
            rep.summary.nonzero_divs_proved,
            rep.summary.infallible_casts,
            rep.summary.farkas_kernel_audited,
        ),
        None => PkgProofSummary::default(),
    };
    build_pkg_meta_for_scope(
        prog,
        None,
        package_name,
        source_w.finish_hex(),
        BTreeMap::new(),
        None,
        proof_summary,
        BTreeMap::new(),
        BTreeMap::new(),
        false,
        report,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_pkg_meta_for_scope(
    prog: &Program,
    target_pkg_id: Option<u32>,
    package_name: &str,
    source_digest: String,
    upstream_iface_digests: BTreeMap<String, String>,
    override_public_interface_digest: Option<String>,
    proof_summary: PkgProofSummary,
    pub_inferred_ensures: BTreeMap<String, Vec<Expr>>,
    pub_fn_summaries: BTreeMap<String, crate::mir::MirFnSummary>,
    has_global_checks: bool,
    report: Option<&CheckReport>,
) -> PackageMetaSummary {
    let layout_engine = LayoutEngine::from_program(prog);
    let mut verified_pure_fns = BTreeMap::new();
    let verified_modifies: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if let Some(rep) = report {
        for (name, sum) in &rep.mir.fn_summaries {
            verified_pure_fns.insert(name.clone(), sum.is_pure);
        }
    }
    for (name, sum) in &pub_fn_summaries {
        verified_pure_fns.insert(name.clone(), sum.is_pure);
    }

    let is_in_scope_file = |file_id: u32| -> bool {
        if let Some(pid) = target_pkg_id {
            return prog
                .file_packages
                .get(file_id as usize)
                .copied()
                .unwrap_or(0)
                == pid;
        }
        let Some(p) = prog.source_files.get(file_id as usize) else {
            return true;
        };
        crate::db::canonical_std_rel_path(p).is_none()
    };

    let non_int_types = crate::pkg_digest::collect_non_int_type_names(prog);
    let mut records = Vec::new();
    let mut enums = Vec::new();
    let mut types = Vec::new();
    let mut consts = Vec::new();
    let mut fns = Vec::new();

    for item in &prog.items {
        if !crate::pkg_digest::item_is_pub_visible(item) {
            continue;
        }
        match item {
            Item::Record(r) if is_in_scope_file(r.span.file_id) => {
                let c_lay = if is_c_layout_attrs(&r.attrs) {
                    layout_engine.struct_layout(&r.name)
                } else {
                    None
                };
                let mut lay_w = Sha256FmtWriter::new();
                let _ = writeln!(
                    lay_w,
                    "rec:{}:{}:{}:{:?}:{:?}",
                    r.name,
                    is_c_layout_attrs(&r.attrs),
                    has_packed_attr(&r.attrs),
                    explicit_align_attr(&r.attrs),
                    c_lay.as_ref().map(|l| (l.size, l.align))
                );
                let fields: Vec<ExportedFieldMeta> = r
                    .fields
                    .iter()
                    .map(|f| {
                        let off = c_lay.as_ref().and_then(|l| {
                            l.fields
                                .iter()
                                .find(|cf| cf.name == f.name)
                                .map(|cf| cf.byte_offset)
                        });
                        let _ = writeln!(lay_w, "f:{}:{}:{}:{:?}", f.is_pub, f.name, f.ty.display_name(), off);
                        ExportedFieldMeta {
                            name: f.name.clone(),
                            ty: f.ty.display_name(),
                            is_pub: f.is_pub,
                            byte_offset: off,
                        }
                    })
                    .collect();
                records.push(ExportedRecordMeta {
                    name: r.name.clone(),
                    type_params: r.type_params.clone(),
                    fields,
                    where_clauses: r.where_clauses.iter().map(expr_brief).collect(),
                    is_linear: r.is_linear,
                    is_thread_local: has_thread_local_type_attr(&r.attrs),
                    is_c_layout: is_c_layout_attrs(&r.attrs),
                    is_packed: has_packed_attr(&r.attrs),
                    explicit_align: explicit_align_attr(&r.attrs),
                    size_bytes: c_lay.as_ref().map(|l| l.size),
                    align_bytes: c_lay.as_ref().map(|l| l.align),
                    layout_digest: lay_w.finish_hex(),
                });
            }
            Item::Enum(e) if is_in_scope_file(e.span.file_id) => {
                enums.push(ExportedEnumMeta {
                    name: e.name.clone(),
                    type_params: e.type_params.clone(),
                    variants: e
                        .variants
                        .iter()
                        .map(|v| ExportedVariantMeta {
                            name: v.name.clone(),
                            payload_tys: v.fields.iter().map(|f| f.ty.display_name()).collect(),
                        })
                        .collect(),
                    is_thread_local: has_thread_local_type_attr(&e.attrs),
                });
            }
            Item::TypeAlias(t) if is_in_scope_file(t.span.file_id) => {
                types.push(ExportedTypeMeta {
                    name: t.name.clone(),
                    target: t.base.display_name(),
                    predicate: t.predicate.as_ref().map(expr_brief),
                });
            }
            Item::Const(c) if is_in_scope_file(c.span.file_id) => {
                consts.push(ExportedConstMeta {
                    name: c.name.clone(),
                    ty: c.ty.display_name(),
                    is_static_global: matches!(c.storage, StaticStorage::StaticGlobal),
                    is_thread_local: matches!(c.storage, StaticStorage::ThreadLocal),
                    link_section: codegen_link_section_attr(&c.attrs).map(str::to_string),
                    is_used: has_codegen_used_attr(&c.attrs),
                });
            }
            Item::Fn(f) if is_in_scope_file(f.span.file_id) => {
                fns.push(build_exported_fn_meta(
                    f,
                    &verified_pure_fns,
                    &verified_modifies,
                    &non_int_types,
                ));
            }
            _ => {}
        }
    }

    records.sort_by(|a, b| a.name.cmp(&b.name));
    enums.sort_by(|a, b| a.name.cmp(&b.name));
    types.sort_by(|a, b| a.name.cmp(&b.name));
    consts.sort_by(|a, b| a.name.cmp(&b.name));
    fns.sort_by(|a, b| a.name.cmp(&b.name));

    let public_interface_digest = match override_public_interface_digest {
        Some(d) => d,
        None => {
            // Compute canonical SHA-256 public interface digest over strictly public exported items.
            let mut dw = Sha256FmtWriter::new();
            let _ = writeln!(dw, "pkg_meta:v{}:{}", PKG_META_FORMAT_VERSION, package_name);
            for r in &records {
                let _ = writeln!(
                    dw,
                    "r:{}:{}:{}:{}:{:?}",
                    r.name, r.layout_digest, r.is_linear, r.is_thread_local, r.where_clauses
                );
            }
            for e in &enums {
                let _ = writeln!(dw, "e:{}:{}:{:?}", e.name, e.is_thread_local, e.variants);
            }
            for t in &types {
                let _ = writeln!(dw, "t:{}:{}:{:?}", t.name, t.target, t.predicate);
            }
            for c in &consts {
                let _ = writeln!(
                    dw,
                    "c:{}:{}:{}:{}:{:?}:{}",
                    c.name, c.ty, c.is_static_global, c.is_thread_local, c.link_section, c.is_used
                );
            }
            for f in &fns {
                let _ = writeln!(
                    dw,
                    "f:{}:{:?}->{}:{}:{}:{}:{}:{:?}:{:?}:{:?}:{:?}:{}:{}:{:?}",
                    f.name,
                    f.params,
                    f.ret_ty,
                    f.is_pure,
                    f.is_async,
                    f.is_unsafe,
                    f.is_no_heap,
                    f.requires,
                    f.ensures,
                    f.modifies,
                    f.link_section,
                    f.is_naked,
                    f.is_used,
                    f.pure_body_digest
                );
            }
            // Include exported pub const value digests so editing a `pub const` value updates the digest.
            let mut const_val_digests: Vec<(String, String)> = prog
                .items
                .iter()
                .filter_map(|item| {
                    if let Item::Const(c) = item
                        && (c.is_pub || c.is_pub_pkg)
                        && is_in_scope_file(c.span.file_id)
                    {
                        Some((c.name.clone(), span_agnostic_expr_digest(&c.value)))
                    } else {
                        None
                    }
                })
                .collect();
            const_val_digests.sort();
            for (cn, cd) in const_val_digests {
                let _ = writeln!(dw, "cv:{}:{}", cn, cd);
            }
            let mut scope_embeds: Vec<(String, String)> = prog
                .embedded_assets
                .iter()
                .filter(|(fid, _, _)| is_in_scope_file(*fid))
                .map(|(_, rel, sha)| (rel.clone(), sha.clone()))
                .collect();
            scope_embeds.sort();
            scope_embeds.dedup();
            for (rel, sha) in &scope_embeds {
                let _ = writeln!(dw, "embed:{}:{}", rel, sha);
            }
            for item in &prog.items {
                if let Item::Const(c) = item
                    && (c.is_pub || c.is_pub_pkg)
                    && is_in_scope_file(c.span.file_id)
                    && let Some(meta) = prog.embedded_dir_consts.get(&c.name)
                {
                    let _ = writeln!(dw, "embed_dir:{}:{}:{}", c.name, meta.dir_id, meta.entry_count);
                }
            }
            dw.finish_hex()
        }
    };

    let mut embedded_assets: Vec<(String, String)> = prog
        .embedded_assets
        .iter()
        .filter(|(fid, _, _)| is_in_scope_file(*fid))
        .map(|(_, rel, sha)| (rel.clone(), sha.clone()))
        .collect();
    embedded_assets.sort();
    embedded_assets.dedup();

    PackageMetaSummary {
        format_version: PKG_META_FORMAT_VERSION,
        compiler_version: env!("CARGO_PKG_VERSION").to_string(),
        package_name: package_name.to_string(),
        source_digest,
        upstream_iface_digests,
        public_interface_digest,
        proof_summary,
        pub_inferred_ensures,
        pub_fn_summaries,
        has_global_checks,
        embedded_assets,
        records,
        enums,
        types,
        consts,
        fns,
    }
}

/// Encodes a `PackageMetaSummary` into the compact SHA-256-sealed binary `.tautmeta` envelope:
///   `[0..10]`  : magic `b"TAUTMETA\x00\x04"`
///   `[10..42]` : 32-byte raw SHA-256 digest of payload bytes
///   `[42..46]` : little-endian u32 payload byte length
///   `[46..]`   : compact deterministic binary payload (`bin_codec`)
pub fn encode_pkg_meta(meta: &PackageMetaSummary) -> Result<Vec<u8>, String> {
    let payload = crate::bin_codec::to_vec(meta)
        .map_err(|e| format!("failed to serialize `.tautmeta`: {}", e))?;
    let payload_len = u32::try_from(payload.len())
        .map_err(|_| "`.tautmeta` payload exceeds 4 GiB limit".to_string())?;
    let digest = Sha256::digest(&payload);
    let mut out = Vec::with_capacity(PKG_META_MAGIC.len() + 32 + 4 + payload.len());
    out.extend_from_slice(PKG_META_MAGIC);
    out.extend_from_slice(&digest);
    out.extend_from_slice(&payload_len.to_le_bytes());
    out.extend_from_slice(&payload);
    Ok(out)
}

/// Decodes and cryptographically verifies a `.tautmeta` byte buffer, failing closed on any
/// bad magic, version mismatch, truncated/trailing bytes, or SHA-256 checksum tampering.
pub fn decode_pkg_meta_verified(bytes: &[u8]) -> Result<PackageMetaSummary, String> {
    let hdr_len = PKG_META_MAGIC.len() + 32 + 4;
    if bytes.len() < hdr_len {
        return Err("invalid `.tautmeta`: truncated header".into());
    }
    if &bytes[..PKG_META_MAGIC.len()] != PKG_META_MAGIC {
        return Err("invalid `.tautmeta`: bad magic or unsupported format version".into());
    }
    let expected_digest = &bytes[PKG_META_MAGIC.len()..PKG_META_MAGIC.len() + 32];
    let len_off = PKG_META_MAGIC.len() + 32;
    let payload_len = u32::from_le_bytes([
        bytes[len_off],
        bytes[len_off + 1],
        bytes[len_off + 2],
        bytes[len_off + 3],
    ]) as usize;
    let payload = &bytes[hdr_len..];
    if payload.len() != payload_len {
        return Err(format!(
            "invalid `.tautmeta`: payload length mismatch (header={}, actual={})",
            payload_len,
            payload.len()
        ));
    }
    let actual_digest = Sha256::digest(payload);
    if actual_digest.as_slice() != expected_digest {
        return Err(format!(
            "corrupted or tampered `.tautmeta`: SHA-256 mismatch (expected={}, actual={})",
            hex_slice(expected_digest),
            sha256_hex(payload)
        ));
    }
    let meta: PackageMetaSummary = crate::bin_codec::from_slice(payload)
        .map_err(|e| format!("invalid `.tautmeta` binary payload: {}", e))?;
    if meta.format_version != PKG_META_FORMAT_VERSION {
        return Err(format!(
            "unsupported `.tautmeta` format version {} (expected {})",
            meta.format_version, PKG_META_FORMAT_VERSION
        ));
    }
    Ok(meta)
}

fn hex_slice(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{:02x}", b);
    }
    s
}

/// Atomically writes a SHA-256-sealed `.tautmeta` file to `path`.
pub fn write_pkg_meta(path: &Path, meta: &PackageMetaSummary) -> Result<(), String> {
    let bytes = encode_pkg_meta(meta)?;
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create `.tautmeta` directory: {}", e))?;
    }
    let tmp = path.with_extension(format!("tautmeta.{}.tmp", std::process::id()));
    std::fs::write(&tmp, &bytes)
        .and_then(|_| std::fs::rename(&tmp, path))
        .map_err(|e| {
            let _ = std::fs::remove_file(&tmp);
            format!("failed to write `.tautmeta` `{}`: {}", path.display(), e)
        })
}

/// Reads and verifies a `.tautmeta` file from disk, failing closed on any tampering.
pub fn read_pkg_meta_verified(path: &Path) -> Result<PackageMetaSummary, String> {
    let bytes = std::fs::read(path)
        .map_err(|e| format!("failed to read `.tautmeta` `{}`: {}", path.display(), e))?;
    decode_pkg_meta_verified(&bytes)
}

/// Canonical per-package `.tautmeta` cache directory under `.taut-cache/pkg_meta_v2/`.
pub fn pkg_meta_cache_dir() -> PathBuf {
    taut_syntax::cache::cache_root().join(format!("pkg_meta_v{}", PKG_META_FORMAT_VERSION))
}

pub(crate) fn sanitize_pkg_cache_name(name: &str) -> String {
    let mut out = String::with_capacity(name.len().min(48));
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '-' {
            out.push(ch);
        } else {
            out.push('_');
        }
        if out.len() >= 48 {
            break;
        }
    }
    if out.is_empty() {
        "pkg".into()
    } else {
        out
    }
}

/// Deterministic on-disk `.tautmeta` path for a package cache key: `<cache_dir>/<pkg_key>.tautmeta`.
pub fn pkg_meta_cache_path(cache_dir: &Path, pkg_key: &str) -> PathBuf {
    cache_dir.join(format!("{}.tautmeta", pkg_key))
}

/// Atomically writes a package's `.tautmeta` summary at `<cache_dir>/<pkg_key>.tautmeta`.
pub fn store_pkg_meta_by_key(
    cache_dir: &Path,
    pkg_key: &str,
    meta: &PackageMetaSummary,
) -> Result<PathBuf, String> {
    let path = pkg_meta_cache_path(cache_dir, pkg_key);
    write_pkg_meta(&path, meta)?;
    Ok(path)
}

/// Filename for the target-fingerprint manifest inside a precomputed `std_meta` directory.
pub const STD_META_TARGET_FILE: &str = "std_meta_target.txt";

/// Loads and cryptographically verifies `<cache_dir>/<pkg_key>.tautmeta`.
/// Returns:
/// - `Ok(None)` if the file does not exist yet;
/// - `Ok(Some(meta))` if magic, version, length, and SHA-256 all verify;
/// - `Err(reason)` if the file exists but is corrupted or tampered (fail-closed!).
pub fn load_pkg_meta_by_key(
    cache_dir: &Path,
    pkg_key: &str,
) -> Result<Option<PackageMetaSummary>, String> {
    let path = pkg_meta_cache_path(cache_dir, pkg_key);
    match std::fs::read(&path) {
        Ok(bytes) => {
            let meta = decode_pkg_meta_verified(&bytes)?;
            taut_syntax::cache::touch_if_stale(&path);
            Ok(Some(meta))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("failed to read `.tautmeta` `{}`: {}", path.display(), e)),
    }
}

/// Read-only variant of [`load_pkg_meta_by_key`] for precomputed bundled `std_meta` directories:
/// performs the exact same SHA-256 + format verification without touching file mtimes on disk.
pub fn load_pkg_meta_by_key_readonly(
    cache_dir: &Path,
    pkg_key: &str,
) -> Result<Option<PackageMetaSummary>, String> {
    let path = pkg_meta_cache_path(cache_dir, pkg_key);
    match std::fs::read(&path) {
        Ok(bytes) => {
            let meta = decode_pkg_meta_verified(&bytes)?;
            Ok(Some(meta))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("failed to read `.tautmeta` `{}`: {}", path.display(), e)),
    }
}

/// Persists a verified `.tautmeta` summary into `<cache_dir>/<pkg>__<digest16>.tautmeta`.
pub fn store_pkg_meta_cached(
    cache_dir: &Path,
    meta: &PackageMetaSummary,
) -> Result<PathBuf, String> {
    let short_digest = &meta.public_interface_digest[..meta.public_interface_digest.len().min(16)];
    let path = cache_dir.join(format!(
        "{}__{}.tautmeta",
        sanitize_pkg_cache_name(&meta.package_name),
        short_digest
    ));
    write_pkg_meta(&path, meta)?;
    Ok(path)
}

/// Loads and verifies a cached `.tautmeta` summary by package name and public interface digest.
pub fn load_pkg_meta_cached(
    cache_dir: &Path,
    package_name: &str,
    public_interface_digest: &str,
) -> Option<PackageMetaSummary> {
    let short_digest = &public_interface_digest[..public_interface_digest.len().min(16)];
    let path = cache_dir.join(format!(
        "{}__{}.tautmeta",
        sanitize_pkg_cache_name(package_name),
        short_digest
    ));
    let meta = read_pkg_meta_verified(&path).ok()?;
    if meta.package_name == package_name && meta.public_interface_digest == public_interface_digest
    {
        Some(meta)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pkg_meta_roundtrip_private_body_invariance_and_tamper_rejection() {
        let src_a = r#"
@ffi.repr(C)
@mem.align(64)
pub record CacheLine {
    tag UInt64
    payload [UInt8; 56]
}

@mem.thread_local
pub record LocalScratch {
    id Int
}

fn priv_helper(x Int) Int {
    x + 1
}

pub fn api(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    priv_helper(x)
}
"#;
        let src_b = src_a.replace("x + 1", "x + 2");
        let pa = taut_syntax::parse(src_a).expect("parse a");
        let pb = taut_syntax::parse(&src_b).expect("parse b");
        let ma = build_pkg_meta(&pa, "demo_pkg", None);
        let mb = build_pkg_meta(&pb, "demo_pkg", None);

        assert_eq!(
            ma.public_interface_digest, mb.public_interface_digest,
            "private function body edit must NOT change public_interface_digest"
        );
        assert_ne!(
            ma.source_digest, mb.source_digest,
            "private function body edit MUST change source_digest"
        );
        assert_eq!(ma.records.len(), 2);
        let cl = ma.records.iter().find(|r| r.name == "CacheLine").unwrap();
        assert_eq!(cl.size_bytes, Some(64));
        assert_eq!(cl.align_bytes, Some(64));
        assert!(!cl.is_thread_local);
        let ls = ma.records.iter().find(|r| r.name == "LocalScratch").unwrap();
        assert!(ls.is_thread_local);

        let mut encoded = encode_pkg_meta(&ma).expect("encode");
        let decoded = decode_pkg_meta_verified(&encoded).expect("decode valid");
        assert_eq!(decoded, ma);

        // Tamper one payload byte -> fail-closed SHA-256 rejection!
        let last = encoded.len() - 1;
        encoded[last] ^= 0x01;
        let err = decode_pkg_meta_verified(&encoded).unwrap_err();
        assert!(
            err.contains("SHA-256 mismatch"),
            "expected SHA-256 mismatch error, got: {}",
            err
        );
    }
}
