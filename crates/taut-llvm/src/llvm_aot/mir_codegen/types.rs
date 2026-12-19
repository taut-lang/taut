//! Thin LLVM AOT Adapter over Shared `taut_mir::type_analysis::MirFnTypeTable`.
//!
//! Supplies LLVM-specific `FlatPodLayout`, SIMD LLVM vector metadata (`<4 x float>`, etc.),
//! and [`LlvmTypeEnv`] hooks (`enable_flat_lists = true`) while delegating all nominal type
//! classification and fixed-point propagation to `taut_mir::type_analysis`.

use super::super::*;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::type_analysis::{MirFnSigInfo, MirTypeEnv};
use taut_mir::{MirFunction, MirStackArrayMeta};
use taut_syntax::layout::SimdKind;

pub(super) use taut_mir::type_analysis::{
    MirFnTypeTable, MirListFlatKind as ListFlatKind, MirValKind, resolve_type_name_str,
};

/// Maps a [`SimdKind`] to LLVM vector metadata `(llvm_vec_ty, elem_bytes, flat_tag)`.
pub(super) fn simd_llvm_meta(kind: SimdKind) -> (&'static str, usize, i64) {
    match kind {
        SimdKind::F64x4 => ("<4 x double>", 32, 18),
        SimdKind::F32x8 => ("<8 x float>", 32, 18),
        SimdKind::I64x4 => ("<4 x i64>", 32, 18),
        SimdKind::F32x4 => ("<4 x float>", 16, 17),
        SimdKind::F16x8 => ("<8 x half>", 16, 17),
        SimdKind::I32x4 => ("<4 x i32>", 16, 17),
        SimdKind::U8x16 => ("<16 x i8>", 16, 17),
    }
}

pub(super) fn is_pod_record_layout(lay: &LlvmRecordLayout) -> bool {
    lay.c_layout.is_none()
        && lay.rc_mask == 0
        && !lay.has_drop
        && !lay.fields.is_empty()
        && lay.fields.len() <= 8
}

/// Computes compact naturally-aligned byte layout for `List[PodRecord]` (`TAG_FLAT_POD_LIST = 21`).
pub(super) fn compute_flat_pod_layout(
    rec: &LlvmRecordLayout,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> FlatPodLayout {
    let mut fields = Vec::with_capacity(rec.fields.len());
    let mut off = 0usize;
    let mut max_align = 1usize;
    let mut sum_widths = 0usize;
    let mut all_wide64 = true;
    for f in &rec.fields {
        let (width, is_signed, llvm_ty) = match resolve_alias_ty(&f.ty, alias_bases) {
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Int8" => (1usize, true, "i8"),
                "UInt8" | "Byte" | "Bool" => (1usize, false, "i8"),
                "Int16" => (2usize, true, "i16"),
                "UInt16" | "Float16" | "BFloat16" => (2usize, false, "i16"),
                "Int32" => (4usize, true, "i32"),
                "UInt32" | "Float32" => (4usize, false, "i32"),
                _ => (8usize, false, "i64"),
            },
            _ => (8usize, false, "i64"),
        };
        if width < 8 {
            all_wide64 = false;
        }
        max_align = max_align.max(width);
        off = (off + width - 1) & !(width - 1);
        fields.push(FlatPodFieldLayout {
            offset: off,
            width,
            is_signed,
            llvm_ty,
        });
        off += width;
        sum_widths += width;
    }
    let elem_bytes = ((off + max_align - 1) & !(max_align - 1)).max(1);
    FlatPodLayout {
        fields,
        elem_bytes,
        has_padding: elem_bytes > sum_widths,
        all_wide64,
    }
}

pub(super) fn stack_array_layout(
    meta: &MirStackArrayMeta,
    records: &BTreeMap<String, LlvmRecordLayout>,
    layout_engine: &LayoutEngine,
) -> (usize, usize, usize, bool) {
    taut_mir::type_analysis::stack_array_layout(
        meta,
        |name| {
            records
                .get(name)
                .and_then(|r| r.c_layout.as_ref())
                .map(|cl| (cl.size, cl.align))
        },
        layout_engine,
    )
}

/// Zero-allocation [`MirTypeEnv`] adapter over LLVM AOT `LayoutTable` references.
pub(super) struct LlvmTypeEnv<'a> {
    pub(super) alias_bases: &'a BTreeMap<String, TypeExpr>,
    pub(super) records: &'a BTreeMap<String, LlvmRecordLayout>,
    pub(super) record_names: &'a BTreeSet<String>,
    pub(super) enum_names: &'a BTreeSet<String>,
    pub(super) enum_variants: Option<&'a BTreeMap<String, LlvmEnumVariantLayout>>,
    pub(super) fn_metas: Option<&'a BTreeMap<String, LlvmFnMeta>>,
    pub(super) extern_fns: Option<&'a BTreeMap<String, ExternFnDecl>>,
    pub(super) dyn_interfaces: Option<&'a BTreeMap<String, DynInterfaceLayout>>,
    pub(super) vtable_ifaces: Option<&'a BTreeMap<String, String>>,
    pub(super) pointer_width: u8,
}

impl MirTypeEnv for LlvmTypeEnv<'_> {
    fn enable_flat_lists(&self) -> bool {
        true
    }
    fn pointer_width(&self) -> u8 {
        self.pointer_width
    }
    fn alias_base(&self, name: &str) -> Option<&TypeExpr> {
        self.alias_bases.get(name)
    }
    fn has_record(&self, name: &str) -> bool {
        self.records.contains_key(name) || self.record_names.contains(name)
    }
    fn has_enum(&self, name: &str) -> bool {
        self.enum_names.contains(name)
    }
    fn c_record_size(&self, name: &str) -> Option<usize> {
        self.records
            .get(name)
            .and_then(|r| r.c_layout.as_ref())
            .map(|cl| cl.size)
    }
    fn is_pod_record(&self, name: &str) -> bool {
        self.records.get(name).is_some_and(is_pod_record_layout)
    }
    fn record_field_ty(&self, record: &str, field: &str) -> Option<&TypeExpr> {
        self.records
            .get(record)?
            .fields
            .iter()
            .find(|fl| fl.name == field)
            .map(|fl| &fl.ty)
    }
    fn enum_variant_payload_ty(
        &self,
        enum_name: Option<&str>,
        variant: &str,
        index: usize,
    ) -> Option<&TypeExpr> {
        let evs = self.enum_variants?;
        let vl = enum_name
            .and_then(|en| evs.get(&format!("{en}.{variant}")))
            .or_else(|| evs.get(variant))?;
        vl.payload_tys.get(index)
    }
    fn unique_enum_payload_ty_name(&self, enum_name: &str, index: usize) -> Option<String> {
        let evs = self.enum_variants?;
        let mut uniq: Option<String> = None;
        for (k, vl) in evs {
            if vl.enum_name == enum_name
                && k.contains('.')
                && let Some(pt) = vl.payload_tys.get(index)
            {
                let dn = pt.display_name();
                match &uniq {
                    None => uniq = Some(dn),
                    Some(prev) if prev == &dn => {}
                    Some(_) => return None,
                }
            }
        }
        uniq
    }
    fn fn_sig_info(&self, callee: &str) -> Option<MirFnSigInfo<'_>> {
        let m = self.fn_metas?.get(callee)?;
        Some(MirFnSigInfo {
            param_tys: &m.param_tys,
            ret_ty: m.ret_ty.as_ref(),
            returns_rc: m.returns_rc,
            is_defined_taut_fn: m.is_defined_taut_fn,
        })
    }
    fn extern_fn_sig_info(&self, callee: &str) -> Option<(&[ParamDecl], Option<&TypeExpr>)> {
        let ef = self.extern_fns?.get(callee)?;
        Some((&ef.params, ef.ret_ty.as_ref()))
    }
    fn vtable_iface(&self, vtable_sym: &str) -> Option<&str> {
        self.vtable_ifaces?.get(vtable_sym).map(String::as_str)
    }
    fn dyn_method_ret(&self, iface: Option<&str>, method: &str) -> Option<(Option<&TypeExpr>, bool)> {
        let dis = self.dyn_interfaces?;
        let dm = iface
            .and_then(|ifn| dis.get(ifn))
            .and_then(|di| di.methods.iter().find(|m| m.name == method))
            .or_else(|| {
                let mut found = None;
                for di in dis.values() {
                    if let Some(m) = di.methods.iter().find(|m| m.name == method) {
                        if found.is_some() {
                            return None;
                        }
                        found = Some(m);
                    }
                }
                found
            })?;
        Some((dm.ret_ty.as_ref(), dm.returns_rc))
    }
    fn core_syscall_ret(&self, callee: &str) -> Option<(&'static str, bool)> {
        CORE_SYSCALLS
            .iter()
            .find(|s| s.taut_name == callee)
            .map(|s| (s.ret_ty, s.returns_rc))
    }
}

pub(super) fn classify_type_name_str(
    raw: &str,
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
    pointer_width: u8,
) -> Option<MirValKind> {
    let env = LlvmTypeEnv {
        alias_bases,
        records,
        record_names,
        enum_names,
        enum_variants: None,
        fn_metas: None,
        extern_fns: None,
        dyn_interfaces: None,
        vtable_ifaces: None,
        pointer_width,
    };
    taut_mir::type_analysis::classify_type_name_str(raw, &env)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn analyze_llvm_fn_types(
    f: &FnDecl,
    mfn: &MirFunction,
    reachable: &[usize],
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
    enum_variants: &BTreeMap<String, LlvmEnumVariantLayout>,
    fn_metas: &BTreeMap<String, LlvmFnMeta>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    dyn_interfaces: &BTreeMap<String, DynInterfaceLayout>,
    vtable_ifaces: &BTreeMap<String, String>,
    pointer_width: u8,
) -> MirFnTypeTable {
    let env = LlvmTypeEnv {
        alias_bases,
        records,
        record_names,
        enum_names,
        enum_variants: Some(enum_variants),
        fn_metas: Some(fn_metas),
        extern_fns: Some(extern_fns),
        dyn_interfaces: Some(dyn_interfaces),
        vtable_ifaces: Some(vtable_ifaces),
        pointer_width,
    };
    MirFnTypeTable::analyze(&f.params, f.ret_ty.as_ref(), mfn, reachable, &env)
}
