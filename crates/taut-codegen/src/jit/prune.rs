//! Pure MIR reachability (dead-function) pruning for Cranelift JIT (`DEF-194`).
//!
//! Operates strictly over `taut_mir::MirProgram` (zero AST traversal, zero `taut-verify`
//! dependency) using BFS from entry roots (`main`, `@test`, `@ffi.export`, `@codegen.used`,
//! and `Drop` impls). Conservatively retains all transitively referenced direct calls,
//! method calls, closures, async poll state machines, C callback trampolines, and `dyn`
//! trait vtable methods.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{MirFunction, MirInst, MirProgram, MirVal};

pub(super) struct JitReachability {
    pub(super) reachable_fns: BTreeSet<String>,
    pub(super) used_vtables: BTreeSet<String>,
    pub(super) used_c_callbacks: BTreeSet<String>,
}

pub(super) fn compute_reachable_jit_fns(
    mir: &MirProgram,
    vtable_by_sym: &BTreeMap<&str, &[String]>,
    dyn_method_names: &BTreeSet<String>,
    all_c_callbacks: &BTreeSet<String>,
    roots: BTreeSet<String>,
) -> JitReachability {
    let fn_map: BTreeMap<&str, &MirFunction> = mir
        .functions
        .iter()
        .map(|mf| (mf.name.as_str(), mf))
        .collect();
    let mangled_method_fns: Vec<&str> = mir
        .functions
        .iter()
        .map(|mf| mf.name.as_str())
        .filter(|name| name.starts_with("__m__"))
        .collect();

    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut used_vtables: BTreeSet<String> = BTreeSet::new();
    let mut used_c_callbacks: BTreeSet<String> = BTreeSet::new();
    let mut expanded_wildcard_methods: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();

    let enqueue = |name: String, visited: &mut BTreeSet<String>, queue: &mut VecDeque<String>| {
        if visited.insert(name.clone()) {
            queue.push_back(name);
        }
    };

    for r in roots {
        if fn_map.contains_key(r.as_str()) {
            enqueue(r, &mut visited, &mut queue);
        }
    }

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
                        if callee == "__make_closure" {
                            if let Some(a0) = args.first()
                                && let Some(&csym) = const_texts.get(a0)
                            {
                                enqueue(csym.to_string(), &mut visited, &mut queue);
                            } else {
                                // Fail-safe conservative: retain all closure functions if symbol isn't constant.
                                for &name in fn_map.keys() {
                                    if name.contains("__closure_") || name.starts_with("__cl_") {
                                        enqueue(name.to_string(), &mut visited, &mut queue);
                                    }
                                }
                            }
                        } else if callee == "__box_dyn" {
                            if let Some(a1) = args.get(1)
                                && let Some(&vsym) = const_texts.get(a1)
                            {
                                used_vtables.insert(vsym.to_string());
                                if let Some(mnames) = vtable_by_sym.get(vsym) {
                                    for m in *mnames {
                                        enqueue(m.clone(), &mut visited, &mut queue);
                                    }
                                }
                            } else {
                                // Fail-safe conservative: retain all vtables and their impl methods.
                                for (&vsym, mnames) in vtable_by_sym {
                                    used_vtables.insert(vsym.to_string());
                                    for m in *mnames {
                                        enqueue(m.clone(), &mut visited, &mut queue);
                                    }
                                }
                            }
                        } else if callee == "__taut_async_alloc" {
                            if let Some(a1) = args.get(1)
                                && let Some(&poll_sym) = const_texts.get(a1)
                            {
                                enqueue(poll_sym.to_string(), &mut visited, &mut queue);
                            } else {
                                for &name in fn_map.keys() {
                                    if name.ends_with("__poll") {
                                        enqueue(name.to_string(), &mut visited, &mut queue);
                                    }
                                }
                            }
                        } else if callee == "__mir_c_fn_ptr" || callee == "c_fn_ptr" {
                            if let Some(a0) = args.first()
                                && let Some(&cb_sym) = const_texts.get(a0)
                            {
                                used_c_callbacks.insert(cb_sym.to_string());
                                enqueue(cb_sym.to_string(), &mut visited, &mut queue);
                            } else {
                                for cb in all_c_callbacks {
                                    used_c_callbacks.insert(cb.clone());
                                    enqueue(cb.clone(), &mut visited, &mut queue);
                                }
                            }
                        }
                    }
                    MirInst::MethodCall {
                        receiver, method, ..
                    } => {
                        let is_builtin_method = matches!(
                            method.as_str(),
                            "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "saturating_add"
                                | "saturating_sub"
                                | "saturating_mul"
                                | "rotl"
                                | "rotr"
                                | "len"
                                | "is_empty"
                                | "byte_at"
                                | "to_bytes"
                                | "get"
                                | "to_text"
                        );
                        if let Some(tn) = mfn.val_type_names.get(receiver) {
                            let mangled = format!("__m__{}__{}", tn, method);
                            if fn_map.contains_key(mangled.as_str()) {
                                enqueue(mangled, &mut visited, &mut queue);
                            }
                            // Also check overloaded variants for the known receiver type.
                            let ov_prefix = format!("__m__{}__{}__ov__", tn, method);
                            for &cand in &mangled_method_fns {
                                if cand.starts_with(&ov_prefix) {
                                    enqueue(cand.to_string(), &mut visited, &mut queue);
                                }
                            }
                        } else if !is_builtin_method
                            && !dyn_method_names.contains(method.as_str())
                            && expanded_wildcard_methods.insert(method.clone())
                        {
                            // Receiver type unknown in MIR and not a builtin/dyn method:
                            // fail-safe conservative fallback over inherent methods with this name.
                            let suffix = format!("__{}", method);
                            let ov_marker = format!("__{}__ov__", method);
                            for &cand in &mangled_method_fns {
                                if cand.ends_with(&suffix) || cand.contains(&ov_marker) {
                                    enqueue(cand.to_string(), &mut visited, &mut queue);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    JitReachability {
        reachable_fns: visited,
        used_vtables,
        used_c_callbacks,
    }
}
