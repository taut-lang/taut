//! Pure MIR reachability (dead-function) pruning for Cranelift JIT (`DEF-194`).
//!
//! Operates strictly over `taut_mir::MirProgram` (zero AST traversal, zero `taut-verify`
//! dependency) using BFS from entry roots (`main`, `@test`, root `@ffi.export`,
//! `@codegen.used`, and `Drop` impls). Conservatively retains all transitively referenced
//! direct calls, method calls, closures, async poll state machines, C callback trampolines,
//! and `dyn` trait vtable methods.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{MirFunction, MirInst, MirProgram, MirType, MirVal};

pub(super) struct JitReachability {
    pub(super) reachable_fns: BTreeSet<String>,
    pub(super) used_vtables: BTreeSet<String>,
    pub(super) used_c_callbacks: BTreeSet<String>,
}

fn strip_generic_args(ty: &str) -> &str {
    ty.split('[').next().unwrap_or(ty).trim()
}

pub(super) fn compute_reachable_jit_fns(
    mir: &MirProgram,
    vtable_by_sym: &BTreeMap<&str, &[String]>,
    dyn_interface_names: &BTreeSet<String>,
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
        let param_ty_map: BTreeMap<&str, &str> = mfn
            .params
            .iter()
            .map(|(n, t)| (n.as_str(), t.as_str()))
            .collect();
        let mut const_texts: BTreeMap<MirVal, &str> = BTreeMap::new();
        let mut known_exact_type: BTreeMap<MirVal, &str> = BTreeMap::new();
        let mut known_builtin_or_dyn: BTreeSet<MirVal> = BTreeSet::new();
        for bb in &mfn.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstText { dst, val } => {
                        const_texts.insert(*dst, val.as_str());
                        known_exact_type.insert(*dst, "Text");
                    }
                    MirInst::ConstInt { dst, .. }
                    | MirInst::ConstFloat { dst, .. }
                    | MirInst::ConstBool { dst, .. }
                    | MirInst::CastInt { dst, .. }
                    | MirInst::EnumTagEq { dst, .. } => {
                        known_builtin_or_dyn.insert(*dst);
                    }
                    MirInst::BinOp { dst, ty, .. } | MirInst::UnaryOp { dst, ty, .. } => {
                        if *ty == MirType::Text {
                            known_exact_type.insert(*dst, "Text");
                        } else if ty.is_int_like()
                            || matches!(ty, MirType::Bool | MirType::Float | MirType::Float32)
                        {
                            known_builtin_or_dyn.insert(*dst);
                        }
                    }
                    MirInst::AllocRecord { dst, record, .. } => {
                        known_exact_type.insert(*dst, record.as_str());
                    }
                    MirInst::AllocEnum { dst, enum_name, .. } => {
                        known_exact_type.insert(*dst, enum_name.as_str());
                    }
                    MirInst::AllocList { dst, .. } => {
                        known_builtin_or_dyn.insert(*dst);
                    }
                    MirInst::LoadLocal { dst, name, ty, .. } => {
                        if let Some(&pty) = param_ty_map.get(name.as_str()) {
                            let head = strip_generic_args(pty);
                            if head.starts_with("dyn ") || dyn_interface_names.contains(head) {
                                known_builtin_or_dyn.insert(*dst);
                            } else if !head.is_empty() && head != "Any" {
                                known_exact_type.insert(*dst, head);
                            }
                        } else if *ty == MirType::Text {
                            known_exact_type.insert(*dst, "Text");
                        } else if ty.is_int_like()
                            || matches!(ty, MirType::Bool | MirType::Float | MirType::Float32)
                        {
                            known_builtin_or_dyn.insert(*dst);
                        }
                    }
                    MirInst::Call {
                        dst, callee, ty, ..
                    } => {
                        if callee == "__box_dyn" {
                            known_builtin_or_dyn.insert(*dst);
                        } else if *ty == MirType::Text {
                            known_exact_type.insert(*dst, "Text");
                        } else if ty.is_int_like()
                            || matches!(ty, MirType::Bool | MirType::Float | MirType::Float32)
                        {
                            known_builtin_or_dyn.insert(*dst);
                        }
                    }
                    MirInst::FieldLoad { dst, ty, .. }
                    | MirInst::EnumFieldLoad { dst, ty, .. }
                    | MirInst::TupleLoad { dst, ty, .. } => {
                        if *ty == MirType::Text {
                            known_exact_type.insert(*dst, "Text");
                        } else if ty.is_int_like()
                            || matches!(ty, MirType::Bool | MirType::Float | MirType::Float32)
                        {
                            known_builtin_or_dyn.insert(*dst);
                        }
                    }
                    _ => {}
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
                        let resolved_ty = mfn
                            .val_type_names
                            .get(receiver)
                            .map(|s| strip_generic_args(s.as_str()))
                            .filter(|s| !s.is_empty() && *s != "Any")
                            .or_else(|| known_exact_type.get(receiver).copied());
                        if let Some(tn) = resolved_ty {
                            if !tn.starts_with("dyn ") && !dyn_interface_names.contains(tn) {
                                let mangled = format!("__m__{}__{}", tn, method);
                                if fn_map.contains_key(mangled.as_str()) {
                                    enqueue(mangled, &mut visited, &mut queue);
                                }
                                let ov_prefix = format!("__m__{}__{}__ov__", tn, method);
                                for &cand in &mangled_method_fns {
                                    if cand.starts_with(&ov_prefix) {
                                        enqueue(cand.to_string(), &mut visited, &mut queue);
                                    }
                                }
                            }
                        } else if known_builtin_or_dyn.contains(receiver) {
                            // Receiver is positively known to be a primitive, List, or `dyn`
                            // interface box (vtable impls are already enqueued via `__box_dyn`).
                        } else if expanded_wildcard_methods.insert(method.clone()) {
                            // Receiver type is genuinely unknown in MIR: fail-safe conservative
                            // fallback retains ALL inherent impls with this method name (even
                            // names like `get`/`len` or names shared with `dyn` trait methods).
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r1_p1_unknown_receiver_retains_inherent_get_and_dyn_named_methods() {
        let src = r#"
pub fn main(x Int) Int { x }
pub fn __m__MyMap__get(x Int) Int { x }
pub fn __m__MyBox__score(x Int) Int { x }
pub fn __m__DeadVec__len(x Int) Int { x }
"#;
        let parsed = taut_syntax::parse(src).expect("parse stub");
        let mut prog = taut_mir::lower_program_to_ssa_mir(&parsed, &Default::default());
        let main_fn = prog
            .functions
            .iter_mut()
            .find(|f| f.name == "main")
            .expect("main fn");
        main_fn.params = vec![("x".into(), "Any".into())];
        main_fn.param_types = vec![MirType::Any];
        main_fn.val_type_names.clear();
        let v_unk = MirVal(100);
        let v_txt = MirVal(101);
        main_fn.blocks[0].insts = vec![
            MirInst::LoadLocal {
                dst: v_unk,
                name: "x".into(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId::DUMMY,
            },
            MirInst::MethodCall {
                dst: MirVal(102),
                receiver: v_unk,
                method: "get".into(),
                args: Vec::new(),
                ty: MirType::Int,
                inout_slot: None,
                inout_field: None,
            },
            MirInst::MethodCall {
                dst: MirVal(103),
                receiver: v_unk,
                method: "score".into(),
                args: Vec::new(),
                ty: MirType::Int,
                inout_slot: None,
                inout_field: None,
            },
            MirInst::ConstText {
                dst: v_txt,
                val: "hi".into(),
            },
            MirInst::MethodCall {
                dst: MirVal(104),
                receiver: v_txt,
                method: "len".into(),
                args: Vec::new(),
                ty: MirType::Int,
                inout_slot: None,
                inout_field: None,
            },
        ];

        let dyn_ifaces: BTreeSet<String> = ["Scorer".to_string()].into_iter().collect();
        let roots: BTreeSet<String> = ["main".to_string()].into_iter().collect();
        let reach = compute_reachable_jit_fns(
            &prog,
            &BTreeMap::new(),
            &dyn_ifaces,
            &BTreeSet::new(),
            roots,
        );
        assert!(
            reach.reachable_fns.contains("__m__MyMap__get"),
            "R1 P1: unknown receiver `.get()` must conservatively retain `__m__MyMap__get`"
        );
        assert!(
            reach.reachable_fns.contains("__m__MyBox__score"),
            "R1 P1: unknown receiver `.score()` must conservatively retain `__m__MyBox__score`"
        );
        assert!(
            !reach.reachable_fns.contains("__m__DeadVec__len"),
            "positively-known `Text` receiver `.len()` must NOT pull in unrelated `__m__DeadVec__len`"
        );
    }
}
