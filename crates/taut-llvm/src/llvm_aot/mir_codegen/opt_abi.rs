//! Specialized ABI Helpers (`opt_abi.rs`).
//!
//! Zero AST (`ExprKind` / `Stmt`) dependencies: classifies eligible `__sret` / `__opt_unboxed`
//! specialized entries purely from `FnDecl` signatures & `LayoutTable`.

use super::types::is_pod_record_layout;
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirInst, MirProgram, MirTerminator, MirVal};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in super::super) enum OptUnboxedMethodKind {
    IsSome,
    IsNone,
    UnwrapOr,
}

pub(super) fn llvm_sret_symbol(fname: &str) -> String {
    format!("taut_fn.{}.sret", sanitize(fname))
}

pub(super) fn llvm_opt_unboxed_symbol(fname: &str) -> String {
    format!("taut_fn.{}.opt_unboxed", sanitize(fname))
}

/// Fail-closed predicate for `Option[T]` unboxed `{ i1, i64 }` ABI eligibility (`DEF-227`):
/// only known non-RC primitive scalars and raw pointers qualify — unknown/unresolved type
/// parameter names (`T`, `Any`) MUST fail closed so an RC payload is never misclassified as scalar.
fn is_known_unboxed_option_payload(
    ty: &TypeExpr,
    alias_bases: &BTreeMap<String, TypeExpr>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
) -> bool {
    if is_rc_type_expr(ty, alias_bases, record_names, enum_names) {
        return false;
    }
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                ScalarKind::from_name(&name).is_some()
                    || matches!(name.as_str(), "Bool" | "Unit" | "CStr" | "CVoid")
            } else {
                matches!(name.as_str(), "Ptr" | "MutPtr")
            }
        }
        _ => false,
    }
}

/// Identifies POD record-returning functions eligible for `__sret` and `Option[Scalar]`-returning
/// functions eligible for `__opt_unboxed`, purely from `FnDecl` signatures & `LayoutTable`.
pub(in super::super) fn collect_specialized_abi_fns(
    sync_fns: &[&FnDecl],
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
) -> (BTreeMap<String, LlvmRecordLayout>, BTreeSet<String>) {
    let mut sret_pod_fns: BTreeMap<String, LlvmRecordLayout> = BTreeMap::new();
    let mut opt_unboxed_fns: BTreeSet<String> = BTreeSet::new();
    for f in sync_fns {
        if f.name == "main"
            || !f.type_params.is_empty()
            || extract_export_name(&f.attrs, &f.name).is_some()
            || f.attrs.iter().any(|a| {
                matches!(
                    a.name.as_str(),
                    "mem.arena" | "__taut_async_ctor" | "__taut_async_poll" | "codegen.naked"
                )
            })
        {
            continue;
        }
        let Some(rt) = &f.ret_ty else {
            continue;
        };
        let resolved = resolve_alias_ty(rt, alias_bases);
        if let TypeExpr::Named { name, args, .. } = resolved {
            if args.is_empty()
                && let Some(lay) = records.get(&name)
                && is_pod_record_layout(lay)
            {
                sret_pod_fns.insert(f.name.clone(), lay.clone());
            } else if name == "Option"
                && args.len() == 1
                && is_known_unboxed_option_payload(&args[0], alias_bases, record_names, enum_names)
            {
                opt_unboxed_fns.insert(f.name.clone());
            }
        }
    }
    (sret_pod_fns, opt_unboxed_fns)
}

/// Pure-MIR semantic classifier for `Option[T]` methods (`is_some`, `is_none`, `unwrap_or`) that
/// can safely fuse with `{ i1, i64 }` unboxed `Option` returns WITHOUT bypassing user overrides.
pub(in super::super) fn classify_opt_unboxed_mir_methods(
    mir: &MirProgram,
) -> BTreeMap<String, OptUnboxedMethodKind> {
    let mut out = BTreeMap::new();
    for mfn in &mir.functions {
        if !mfn.name.starts_with("__m__Option__") || mfn.params.is_empty() || mfn.params.len() > 2 {
            continue;
        }
        // Only accept completely pure, call-free, alloc-free MIR functions.
        let mut has_tag_check = false;
        let pure_opt_body = mfn.blocks.iter().all(|bb| {
            bb.insts.iter().all(|inst| match inst {
                MirInst::EnumTagEq { variant, .. }
                    if matches!(variant.as_str(), "Some" | "None") =>
                {
                    has_tag_check = true;
                    true
                }
                MirInst::LoadLocal { .. }
                | MirInst::StoreLocal { .. }
                | MirInst::DropLocal { .. }
                | MirInst::RcMove { .. }
                | MirInst::ConstInt { .. }
                | MirInst::ConstBool { .. }
                | MirInst::ConstUnit { .. }
                | MirInst::EnumFieldLoad { index: 0, .. }
                | MirInst::Trap { .. } => true,
                MirInst::Call { callee, .. } if matches!(callee.as_str(), "assert" | "__mir_assert") => true,
                _ => false,
            })
        });
        if !pure_opt_body || !has_tag_check {
            continue;
        }
        let sim = |is_some: bool, payload: i64, fallback: i64| -> Option<i64> {
            const SELF_SENTINEL: i64 = 0x4F50_5453_454C_4600;
            let mut locals: BTreeMap<String, i64> = BTreeMap::new();
            locals.insert(mfn.params[0].0.clone(), SELF_SENTINEL);
            if mfn.params.len() == 2 {
                locals.insert(mfn.params[1].0.clone(), fallback);
            }
            let mut vals: BTreeMap<MirVal, i64> = BTreeMap::new();
            let mut bb_id = mfn.blocks.first()?.id.0;
            for _ in 0..32 {
                let bb = mfn.blocks.iter().find(|b| b.id.0 == bb_id)?;
                for inst in &bb.insts {
                    match inst {
                        MirInst::ConstInt { dst, val, .. } => {
                            vals.insert(*dst, *val);
                        }
                        MirInst::ConstBool { dst, val } => {
                            vals.insert(*dst, i64::from(*val));
                        }
                        MirInst::ConstUnit { dst } => {
                            vals.insert(*dst, 0);
                        }
                        MirInst::LoadLocal { dst, name, .. } => {
                            vals.insert(*dst, *locals.get(name)?);
                        }
                        MirInst::StoreLocal { name, val } => {
                            locals.insert(name.clone(), *vals.get(val)?);
                        }
                        MirInst::EnumTagEq {
                            dst,
                            target,
                            variant,
                            ..
                        } => {
                            if *vals.get(target)? != SELF_SENTINEL {
                                return None;
                            }
                            let eq = match variant.as_str() {
                                "Some" => is_some,
                                "None" => !is_some,
                                _ => return None,
                            };
                            vals.insert(*dst, i64::from(eq));
                        }
                        MirInst::EnumFieldLoad {
                            dst,
                            target,
                            index: 0,
                            ..
                        } => {
                            if *vals.get(target)? != SELF_SENTINEL || !is_some {
                                return None;
                            }
                            vals.insert(*dst, payload);
                        }
                        MirInst::DropLocal { .. } | MirInst::RcMove { .. } => {}
                        _ => return None,
                    }
                }
                match &bb.term {
                    MirTerminator::Return(Some(rv)) => return vals.get(rv).copied(),
                    MirTerminator::Jump { target, args } => {
                        let arg_vals: Option<Vec<i64>> =
                            args.iter().map(|a| vals.get(a).copied()).collect();
                        let arg_vals = arg_vals?;
                        let tbb = mfn.blocks.iter().find(|b| b.id.0 == target.0)?;
                        for (bp, av) in tbb.params.iter().zip(arg_vals) {
                            vals.insert(bp.val, av);
                        }
                        bb_id = target.0;
                    }
                    MirTerminator::Branch {
                        cond,
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                    } => {
                        let c = *vals.get(cond)? != 0;
                        let (tgt, targs) = if c {
                            (then_bb.0, then_args)
                        } else {
                            (else_bb.0, else_args)
                        };
                        let arg_vals: Option<Vec<i64>> =
                            targs.iter().map(|a| vals.get(a).copied()).collect();
                        let arg_vals = arg_vals?;
                        let tbb = mfn.blocks.iter().find(|b| b.id.0 == tgt)?;
                        for (bp, av) in tbb.params.iter().zip(arg_vals) {
                            vals.insert(bp.val, av);
                        }
                        bb_id = tgt;
                    }
                    _ => return None,
                }
            }
            None
        };
        if mfn.params.len() == 1 {
            if let (Some(t), Some(f)) = (sim(true, 11111, 0), sim(false, 11111, 0)) {
                if t == 1 && f == 0 {
                    out.insert(mfn.name.clone(), OptUnboxedMethodKind::IsSome);
                } else if t == 0 && f == 1 {
                    out.insert(mfn.name.clone(), OptUnboxedMethodKind::IsNone);
                }
            }
        } else if mfn.params.len() == 2
            && sim(true, 11111, 22222) == Some(11111)
            && sim(false, 11111, 22222) == Some(22222)
        {
            out.insert(mfn.name.clone(), OptUnboxedMethodKind::UnwrapOr);
        }
    }
    out
}
