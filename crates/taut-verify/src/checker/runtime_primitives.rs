//! Formal Verification for Runtime Systems Primitives (`D-35`):
//!   1. Restricted `@static_global var` / `@thread_local var` scalar/pointer module storage
//!      (0 RC/heap leaks by construction, mandatory `unsafe` access, pure-fn isolation).
//!   2. Raw-pointer atomic intrinsics (`atomic_load_raw`, `atomic_store_raw`, `atomic_xchg_raw`,
//!      `atomic_fetch_add_raw`, `atomic_fetch_sub_raw`, `atomic_cas_raw`, `atomic_cas_val_raw`,
//!      `atomic_fence`) with L0Fast + L1-Z3 static proof of C11/LLVM memory-ordering validity.

use super::*;

fn mk_int_lit(n: i64, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Int(n),
        span,
        id: Default::default(),
    }
}

fn mk_bin(op: BinOp, left: Expr, right: Expr, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        span,
        id: Default::default(),
    }
}

fn is_scalar_or_raw_ptr_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                matches!(
                    name.as_str(),
                    "Int"
                        | "Int64"
                        | "Int32"
                        | "Int16"
                        | "Int8"
                        | "UInt64"
                        | "UInt32"
                        | "UInt16"
                        | "UInt8"
                        | "USize"
                        | "ISize"
                        | "Bool"
                        | "Float"
                        | "Float64"
                        | "Float32"
                )
            } else {
                (name == "Ptr" || name == "MutPtr") && args.len() == 1
            }
        }
        _ => false,
    }
}

fn is_constant_static_init(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) => true,
        ExprKind::Unary { op: taut_syntax::UnOp::Neg, expr: inner } => {
            matches!(inner.kind, ExprKind::Int(_) | ExprKind::Float(_))
        }
        ExprKind::Cast { expr: inner, .. } => is_constant_static_init(inner),
        ExprKind::Call { callee, args } => {
            matches!(&callee.kind, ExprKind::Ident(n) if n == "null_ptr") && args.is_empty()
        }
        _ => false,
    }
}

impl CheckerCtx {
    /// Verifies `@static_global var` / `@thread_local var` storage invariants:
    ///   - Scalar / raw pointer type ONLY (prevents RC heap or linear resource leaks in globals).
    ///   - Compile-time constant initializer ONLY (zero static constructor order fiasco).
    pub(super) fn check_mutable_static_decl(&mut self, c: &ConstDecl) {
        let base_ty = self.resolve_base_type(&c.ty);
        if !is_scalar_or_raw_ptr_type(&base_ty) {
            let attr_lbl = if matches!(c.storage, StaticStorage::ThreadLocal) {
                "@thread_local"
            } else {
                "@static_global"
            };
            self.diagnostics.push(Diagnostic {
                code: "E0825".into(),
                message: format!(
                    "{} `{}` has disallowed type `{}`: only scalar primitives and `Ptr[T]`/`MutPtr[T]` are permitted",
                    attr_lbl,
                    c.name,
                    c.ty.display_name()
                ),
                span: c.span,
                notes: vec![
                    "restricting global/TLS storage to non-RC scalars & raw pointers guarantees zero Perceus leaks and zero static destructors".into(),
                ],
                counterexample: BTreeMap::new(),
            });
        }
        if !is_constant_static_init(&c.value) {
            self.diagnostics.push(Diagnostic {
                code: "E0825".into(),
                message: format!(
                    "mutable static `{}` requires a compile-time constant initializer",
                    c.name
                ),
                span: c.value.span,
                notes: vec!["use an integer/float/bool literal, `0 as MutPtr[T]`, or `null_ptr()`".into()],
                counterexample: BTreeMap::new(),
            });
        }
    }

    /// Enforces `unsafe` and non-`pure` access discipline when reading or writing a
    /// `@static_global` or `@thread_local` variable.
    pub(super) fn check_mutable_static_access(
        &mut self,
        name: &str,
        cdecl: &ConstDecl,
        cur_fn: &FnDecl,
        is_write: bool,
        span: Span,
    ) {
        if !cdecl.is_mutable_static() {
            return;
        }
        let kind_lbl = if matches!(cdecl.storage, StaticStorage::ThreadLocal) {
            "`@thread_local`"
        } else {
            "`@static_global`"
        };
        let op_lbl = if is_write { "writing" } else { "reading" };
        if !self.in_unsafe {
            self.diagnostics.push(Diagnostic {
                code: "E0800".into(),
                message: format!(
                    "{} {} variable `{}` requires an `unsafe` block",
                    op_lbl, kind_lbl, name
                ),
                span,
                notes: vec!["wrap mutable static / TLS access in `unsafe { ... }`".into()],
                counterexample: BTreeMap::new(),
            });
        }
        if cur_fn.is_pure {
            self.diagnostics.push(Diagnostic {
                code: "E0610".into(),
                message: format!(
                    "purity violation: `pure fn {}` cannot access {} variable `{}`",
                    cur_fn.name, kind_lbl, name
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
        }
    }

    fn prove_memory_order_pred(
        &mut self,
        pred: &Expr,
        label: &str,
        hint: &str,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) {
        if matches!(env.check_predicate(pred, None), L0Result::Proved) {
            self.proofs.push(ProofRecord {
                obligation: format!("valid C11/LLVM memory ordering for {}", label),
                tier: ProofTier::L0Fast,
                span,
            });
            return;
        }
        let mut q = self.new_smt_query();
        self.declare_query_vars(&mut q, smt_int_vars);
        for (pr, s) in smt_premises {
            let _ = q.add_premise_expr(pr, s);
        }
        if q.set_goal_expr(pred, &BTreeMap::new()).is_ok() {
            match q.solve() {
                SmtOutcome::Proved => {
                    self.proofs.push(ProofRecord {
                        obligation: format!("valid C11/LLVM memory ordering for {}", label),
                        tier: ProofTier::L1Smt,
                        span,
                    });
                    return;
                }
                SmtOutcome::Counterexample(ce) => {
                    self.diagnostics.push(Diagnostic {
                        code: "E0415".into(),
                        message: format!("invalid C11/LLVM memory ordering for {}", label),
                        span,
                        notes: vec![hint.to_string()],
                        counterexample: ce,
                    });
                    return;
                }
                _ => {}
            }
        }
        self.diagnostics.push(Diagnostic {
            code: "E0415".into(),
            message: format!(
                "unproved C11/LLVM memory ordering for {} (Fail-Closed)",
                label
            ),
            span,
            notes: vec![hint.to_string()],
            counterexample: BTreeMap::new(),
        });
    }

    fn is_raw_int_ptr_ty(&self, ty: &TypeExpr) -> bool {
        let base = self.resolve_base_type(ty);
        match base {
            TypeExpr::Named { name, args, .. } if (name == "Ptr" || name == "MutPtr") && args.len() == 1 => {
                let elem = self.resolve_base_type(&args[0]);
                matches!(
                    elem,
                    TypeExpr::Named { ref name, ref args, .. }
                        if args.is_empty()
                            && matches!(name.as_str(), "Int" | "Int64" | "UInt64" | "ISize" | "USize" | "Any")
                )
            }
            TypeExpr::Named { name, .. } if name == "Any" => true,
            _ => false,
        }
    }

    /// Formally verifies raw-pointer atomic intrinsics & `static_addr(...)` (`D-35`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_runtime_primitive_call(
        &mut self,
        fname: &str,
        args: &[CallArg],
        cur_fn: &FnDecl,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        if fname == "static_addr" && args.len() == 1 {
            if cur_fn.is_pure {
                self.diagnostics.push(Diagnostic {
                    code: "E0610".into(),
                    message: format!("purity violation: `pure fn {}` cannot call `static_addr`", cur_fn.name),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
            match &args[0].value.kind {
                ExprKind::Ident(target) => {
                    if let Some((cdecl, _, _)) = self.consts.get(target) {
                        if !cdecl.is_mutable_static() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "`static_addr({})` requires a `@static_global` or `@thread_local` variable, not immutable `const`",
                                    target
                                ),
                                span: args[0].value.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    } else {
                        self.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "`static_addr({})` target is not a `@static_global` or `@thread_local` variable",
                                target
                            ),
                            span: args[0].value.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                _ => {
                    self.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: "`static_addr` expects a `@static_global` or `@thread_local` identifier".into(),
                        span: args[0].value.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            return;
        }

        let is_raw_atomic = matches!(
            fname,
            "atomic_load_raw"
                | "atomic_store_raw"
                | "atomic_xchg_raw"
                | "atomic_fetch_add_raw"
                | "atomic_fetch_sub_raw"
                | "atomic_cas_raw"
                | "atomic_cas_val_raw"
                | "atomic_fence"
        );
        if !is_raw_atomic {
            return;
        }

        if fname != "atomic_fence" && !args.is_empty() {
            let pty = self.infer_expr_type(&args[0].value, var_types);
            if !self.is_raw_int_ptr_ty(&pty) {
                self.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "`{}` expects a 64-bit integer pointer (`Ptr[Int]` / `MutPtr[Int]`), found `{}`",
                        fname,
                        pty.display_name()
                    ),
                    span: args[0].value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
        }

        // Exact C11 / LLVM IR memory-ordering validity proofs:
        //   0 = Relaxed, 1 = Acquire, 2 = Release, 3 = AcqRel, 4 = SeqCst
        match fname {
            "atomic_load_raw" if args.len() == 2 => {
                let ord = args[1].value.clone();
                let sp = ord.span;
                let pred = mk_bin(
                    BinOp::Or,
                    mk_bin(BinOp::Or, mk_bin(BinOp::Eq, ord.clone(), mk_int_lit(0, sp), sp), mk_bin(BinOp::Eq, ord.clone(), mk_int_lit(1, sp), sp), sp),
                    mk_bin(BinOp::Eq, ord, mk_int_lit(4, sp), sp),
                    sp,
                );
                self.prove_memory_order_pred(
                    &pred,
                    "`atomic_load_raw` ordering in {Relaxed(0), Acquire(1), SeqCst(4)}",
                    "C11/LLVM forbids Release(2) or AcqRel(3) on atomic loads; use 0 (Relaxed), 1 (Acquire), or 4 (SeqCst)",
                    env,
                    smt_int_vars,
                    smt_premises,
                    sp,
                );
            }
            "atomic_store_raw" if args.len() == 3 => {
                let ord = args[2].value.clone();
                let sp = ord.span;
                let pred = mk_bin(
                    BinOp::Or,
                    mk_bin(BinOp::Or, mk_bin(BinOp::Eq, ord.clone(), mk_int_lit(0, sp), sp), mk_bin(BinOp::Eq, ord.clone(), mk_int_lit(2, sp), sp), sp),
                    mk_bin(BinOp::Eq, ord, mk_int_lit(4, sp), sp),
                    sp,
                );
                self.prove_memory_order_pred(
                    &pred,
                    "`atomic_store_raw` ordering in {Relaxed(0), Release(2), SeqCst(4)}",
                    "C11/LLVM forbids Acquire(1) or AcqRel(3) on atomic stores; use 0 (Relaxed), 2 (Release), or 4 (SeqCst)",
                    env,
                    smt_int_vars,
                    smt_premises,
                    sp,
                );
            }
            "atomic_xchg_raw" | "atomic_fetch_add_raw" | "atomic_fetch_sub_raw" if args.len() == 3 => {
                let ord = args[2].value.clone();
                let sp = ord.span;
                let pred = mk_bin(
                    BinOp::And,
                    mk_bin(BinOp::Ge, ord.clone(), mk_int_lit(0, sp), sp),
                    mk_bin(BinOp::Le, ord, mk_int_lit(4, sp), sp),
                    sp,
                );
                self.prove_memory_order_pred(
                    &pred,
                    &format!("`{}` ordering in 0..=4", fname),
                    "atomic RMW ordering must be proved within 0 (Relaxed) ..= 4 (SeqCst)",
                    env,
                    smt_int_vars,
                    smt_premises,
                    sp,
                );
            }
            "atomic_cas_raw" | "atomic_cas_val_raw" if args.len() == 5 => {
                let sord = args[3].value.clone();
                let ford = args[4].value.clone();
                let sp = sord.span.merge(ford.span);
                let s_valid = mk_bin(
                    BinOp::And,
                    mk_bin(BinOp::Ge, sord.clone(), mk_int_lit(0, sp), sp),
                    mk_bin(BinOp::Le, sord.clone(), mk_int_lit(4, sp), sp),
                    sp,
                );
                let f_valid = mk_bin(
                    BinOp::Or,
                    mk_bin(BinOp::Or, mk_bin(BinOp::Eq, ford.clone(), mk_int_lit(0, sp), sp), mk_bin(BinOp::Eq, ford.clone(), mk_int_lit(1, sp), sp), sp),
                    mk_bin(BinOp::Eq, ford.clone(), mk_int_lit(4, sp), sp),
                    sp,
                );
                // Exact C11 §7.17.7.4 / LLVM cmpxchg partial order:
                //   fail == Relaxed(0) => any valid succ in 0..=4
                //   fail == Acquire(1) => succ in {Acquire(1), AcqRel(3), SeqCst(4)} (NOT Release(2)!)
                //   fail == SeqCst(4)  => succ == SeqCst(4)
                let f_acq_ok = mk_bin(
                    BinOp::And,
                    mk_bin(BinOp::Eq, ford.clone(), mk_int_lit(1, sp), sp),
                    mk_bin(
                        BinOp::Or,
                        mk_bin(
                            BinOp::Or,
                            mk_bin(BinOp::Eq, sord.clone(), mk_int_lit(1, sp), sp),
                            mk_bin(BinOp::Eq, sord.clone(), mk_int_lit(3, sp), sp),
                            sp,
                        ),
                        mk_bin(BinOp::Eq, sord.clone(), mk_int_lit(4, sp), sp),
                        sp,
                    ),
                    sp,
                );
                let f_sc_ok = mk_bin(
                    BinOp::And,
                    mk_bin(BinOp::Eq, ford.clone(), mk_int_lit(4, sp), sp),
                    mk_bin(BinOp::Eq, sord, mk_int_lit(4, sp), sp),
                    sp,
                );
                let f_le_s = mk_bin(
                    BinOp::Or,
                    mk_bin(BinOp::Or, mk_bin(BinOp::Eq, ford, mk_int_lit(0, sp), sp), f_acq_ok, sp),
                    f_sc_ok,
                    sp,
                );
                let pred = mk_bin(BinOp::And, mk_bin(BinOp::And, s_valid, f_valid, sp), f_le_s, sp);
                self.prove_memory_order_pred(
                    &pred,
                    &format!("`{}` C11/LLVM (succ, fail) ordering validity", fname),
                    "C11/LLVM cmpxchg requires 0 <= succ <= 4, fail in {0 (Relaxed), 1 (Acquire), 4 (SeqCst)}, and fail no stronger than succ (Release(2) forbids Acquire(1) failure)",
                    env,
                    smt_int_vars,
                    smt_premises,
                    sp,
                );
            }
            "atomic_fence" if args.len() == 1 => {
                let ord = args[0].value.clone();
                let sp = ord.span;
                let pred = mk_bin(
                    BinOp::And,
                    mk_bin(BinOp::Ge, ord.clone(), mk_int_lit(1, sp), sp),
                    mk_bin(BinOp::Le, ord, mk_int_lit(4, sp), sp),
                    sp,
                );
                self.prove_memory_order_pred(
                    &pred,
                    "`atomic_fence` ordering in {Acquire(1), Release(2), AcqRel(3), SeqCst(4)}",
                    "LLVM forbids Relaxed(0) fences; use 1 (Acquire), 2 (Release), 3 (AcqRel), or 4 (SeqCst)",
                    env,
                    smt_int_vars,
                    smt_premises,
                    sp,
                );
            }
            _ => {}
        }
    }

    pub(super) fn check_c_call_ptr_call(
        &mut self,
        fname: &str,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        if args.is_empty() || args.len() > 9 {
            self.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: format!(
                    "builtin `{}` expects 1..=9 arguments (`fn_ptr` plus 0..=8 C-ABI args), found {}",
                    fname,
                    args.len()
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
        }
        for (idx, a) in args.iter().enumerate() {
            if let Some(ref k) = a.name {
                self.diagnostics.push(Diagnostic {
                    code: "E0202".into(),
                    message: format!("unknown named argument `{}` for builtin `{}`", k, fname),
                    span: a.value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
            let actual = self.infer_expr_type(&a.value, var_types);
            let base = self.resolve_base_type(&actual);
            let ok = match &base {
                TypeExpr::Named { name, args: ta, .. } => {
                    if matches!(name.as_str(), "Ptr" | "MutPtr") {
                        true
                    } else if ta.is_empty() {
                        if idx == 0 {
                            name == "Any"
                                || self.cur_type_params.contains(name)
                                || matches!(
                                    name.as_str(),
                                    "Int" | "Int64" | "UInt64" | "ISize" | "USize"
                                )
                        } else {
                            name == "Any"
                                || name == "Bool"
                                || self.cur_type_params.contains(name)
                                || matches!(ScalarKind::from_name(name), Some(k) if k.is_int())
                        }
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if !ok {
                let expect_msg = if idx == 0 {
                    "`Ptr[T]`, `MutPtr[T]`, or 64-bit integer address"
                } else {
                    "integer, `Bool`, `Ptr[T]`, or `MutPtr[T]` C-ABI scalar"
                };
                self.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "builtin `{}` argument {} expects {}, found `{}`",
                        fname,
                        idx,
                        expect_msg,
                        actual.display_name()
                    ),
                    span: a.value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }
}
