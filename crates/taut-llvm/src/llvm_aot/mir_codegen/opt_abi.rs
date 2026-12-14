//! Pure MIR Reachability Pruning & Specialized ABI Helpers (`opt_abi.rs`).
//!
//! Zero AST (`ExprKind` / `Stmt`) dependencies: computes dead-function elimination over
//! `MirProgram` call/closure/vtable/async-poll/c-fn-ptr references, and classifies eligible
//! `__sret` / `__opt_unboxed` specialized entries purely from `FnDecl` signatures & `LayoutTable`.

use super::types::is_pod_record_layout;
use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{MirFunction, MirInst, MirProgram, MirVal};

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
