//! Pure MIR Reachability Pruning & Specialized ABI Helpers (`opt_abi.rs`).
//!
//! Zero AST (`ExprKind` / `Stmt`) dependencies: computes dead-function elimination over
//! `MirProgram` call/closure/vtable/async-poll/c-fn-ptr references, and classifies eligible
//! `__sret` / `__opt_unboxed` specialized entries purely from `FnDecl` signatures & `LayoutTable`.

use super::types::is_pod_record_layout;
use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{MirFunction, MirInst, MirProgram, MirTerminator, MirVal};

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

/// Pure MIR BFS reachability from `roots` (main, tests, `@ffi.export`, `@codegen.used`, drop impls,
/// C callbacks). Follows direct `Call`, `MethodCall` (mangled + `dyn` vtable methods),
/// `__make_closure` symbols, `__box_dyn` vtables, `__taut_async_alloc` poll fns, and
/// `__mir_c_fn_ptr` callback targets with ZERO AST traversal!
pub(in super::super) fn compute_reachable_mir_fns(
    mir: &MirProgram,
    vtable_by_sym: &BTreeMap<&str, &[String]>,
    roots: BTreeSet<String>,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let fn_map: BTreeMap<&str, &MirFunction> = mir
        .functions
        .iter()
        .map(|mf| (mf.name.as_str(), mf))
        .collect();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut used_vtables: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    for r in roots {
        if visited.insert(r.clone()) {
            queue.push_back(r);
        }
    }

    let enqueue = |name: String, visited: &mut BTreeSet<String>, queue: &mut VecDeque<String>| {
        if visited.insert(name.clone()) {
            queue.push_back(name);
        }
    };

    while let Some(cur) = queue.pop_front() {
        let Some(&mfn) = fn_map.get(cur.as_str()) else {
            continue;
        };
        let mut const_texts: BTreeMap<MirVal, &str> = BTreeMap::new();
        for bb in &mfn.blocks {
            for inst in &bb.insts {
                if let MirInst::ConstText { dst, val } = inst {
                    const_texts.insert(*dst, val.as_str());
                }
            }
        }
        for bb in &mfn.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::Call { callee, args, .. } => {
                        if fn_map.contains_key(callee.as_str()) {
                            enqueue(callee.clone(), &mut visited, &mut queue);
                        }
                        if callee == "__make_closure"
                            && let Some(a0) = args.first()
                            && let Some(&csym) = const_texts.get(a0)
                        {
                            enqueue(csym.to_string(), &mut visited, &mut queue);
                        } else if callee == "__box_dyn"
                            && let Some(a1) = args.get(1)
                            && let Some(&vsym) = const_texts.get(a1)
                        {
                            used_vtables.insert(vsym.to_string());
                            if let Some(mnames) = vtable_by_sym.get(vsym) {
                                for m in *mnames {
                                    enqueue(m.clone(), &mut visited, &mut queue);
                                }
                            }
                        } else if callee == "__taut_async_alloc"
                            && let Some(a1) = args.get(1)
                            && let Some(&poll_sym) = const_texts.get(a1)
                        {
                            enqueue(poll_sym.to_string(), &mut visited, &mut queue);
                        } else if callee == "__mir_c_fn_ptr"
                            && let Some(a0) = args.first()
                            && let Some(&cb_sym) = const_texts.get(a0)
                        {
                            enqueue(cb_sym.to_string(), &mut visited, &mut queue);
                        }
                    }
                    MirInst::MethodCall {
                        receiver, method, ..
                    } => {
                        if let Some(tn) = mfn.val_type_names.get(receiver) {
                            let mangled = format!("__m__{}__{}", tn, method);
                            if fn_map.contains_key(mangled.as_str()) {
                                enqueue(mangled, &mut visited, &mut queue);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    (visited, used_vtables)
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
                && !is_rc_type_expr(&args[0], alias_bases, record_names, enum_names)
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
