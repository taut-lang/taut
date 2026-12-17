//! Thin Cranelift JIT Adapter over Shared `taut_mir::type_analysis::MirFnTypeTable`.
//!
//! Supplies [`JitTypeEnv`] (`enable_flat_lists = false`, uniform 8-byte RC lists) while
//! delegating all nominal type classification and fixed-point propagation to `taut_mir::type_analysis`.

use super::super::*;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::type_analysis::{MirFnSigInfo, MirTypeEnv};
use taut_mir::{MirFunction, MirStackArrayMeta};

pub(super) use taut_mir::type_analysis::{
    MirFnTypeTable, MirValKind, parse_simple_type_expr, resolve_type_name_str,
};

pub(super) fn stack_array_layout(
    meta: &MirStackArrayMeta,
    records: &BTreeMap<String, RecordLayout>,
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

/// Zero-allocation [`MirTypeEnv`] adapter over Cranelift JIT `LayoutTable` references.
struct JitTypeEnv<'a> {
    alias_bases: &'a BTreeMap<String, TypeExpr>,
    records: &'a BTreeMap<String, RecordLayout>,
    record_names: &'a BTreeSet<String>,
    enum_names: &'a BTreeSet<String>,
    enum_variants: Option<&'a BTreeMap<String, EnumVariantLayout>>,
    fn_metas: Option<&'a BTreeMap<String, FnMeta>>,
    extern_fns: Option<&'a BTreeMap<String, ExternFnDecl>>,
    dyn_interfaces: Option<&'a BTreeMap<String, DynInterfaceLayout>>,
    vtable_ifaces: Option<&'a BTreeMap<String, String>>,
}

impl MirTypeEnv for JitTypeEnv<'_> {
    fn enable_flat_lists(&self) -> bool {
        false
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
    fn is_pod_record(&self, _name: &str) -> bool {
        false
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
    records: &BTreeMap<String, RecordLayout>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
) -> Option<MirValKind> {
    let env = JitTypeEnv {
        alias_bases,
        records,
        record_names,
        enum_names,
        enum_variants: None,
        fn_metas: None,
        extern_fns: None,
        dyn_interfaces: None,
        vtable_ifaces: None,
    };
    taut_mir::type_analysis::classify_type_name_str(raw, &env)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn analyze_jit_fn_types(
    f: &FnDecl,
    mfn: &MirFunction,
    reachable: &[usize],
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, RecordLayout>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
    enum_variants: &BTreeMap<String, EnumVariantLayout>,
    fn_metas: &BTreeMap<String, FnMeta>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    dyn_interfaces: &BTreeMap<String, DynInterfaceLayout>,
    vtable_ifaces: &BTreeMap<String, String>,
) -> MirFnTypeTable {
    let env = JitTypeEnv {
        alias_bases,
        records,
        record_names,
        enum_names,
        enum_variants: Some(enum_variants),
        fn_metas: Some(fn_metas),
        extern_fns: Some(extern_fns),
        dyn_interfaces: Some(dyn_interfaces),
        vtable_ifaces: Some(vtable_ifaces),
    };
    MirFnTypeTable::analyze(&f.params, f.ret_ty.as_ref(), mfn, reachable, &env)
}
