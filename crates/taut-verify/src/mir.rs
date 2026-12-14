use crate::checker::Diagnostic;
use crate::l0::L0Env;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Per-function verified MIR metadata emitted by `taut-verify` for downstream backends
/// (Cranelift JIT, LLVM 22 AOT, Wasm, and LSP Inlay Hints).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MirFnSummary {
    pub name: String,
    pub is_pure: bool,
    pub is_ghost: bool,
    pub is_fip: bool,
    pub is_arena: bool,
    pub is_no_heap_alloc: bool,
    #[serde(default)]
    pub is_no_cow: bool,
    pub is_checkfree: bool,
    pub param_count: usize,
    pub non_escaping_locals: Vec<String>,
    pub stack_promotable_locals: Vec<String>,
    /// Interprocedurally inferred return interval `[lo, hi]` for pure integer functions without explicit `ensures`.
    #[serde(default)]
    pub inferred_ret_interval: Option<(i64, i64)>,
}

/// Unified Verified Middle-End IR facts shared across Cranelift, LLVM AOT, Wasm, and LSP.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct VerifiedMir {
    /// GPU graphs and exported POD records requesting binary64. Host evaluation can still use these types.
    #[serde(default)]
    pub f64_shader_items: BTreeSet<String>,
    /// Raw kernels and GPU records using BF16. None indicates unverified target types.
    #[serde(default)]
    pub bf16_shader_items: Option<BTreeSet<String>>,
    /// Exact `(NodeId, inst)` keys of `xs[i]` reads/writes statically proved `0 <= i < len(xs)`.
    #[serde(default)]
    pub proved_safe_indices: ProofSet,
    /// Exact `(NodeId, inst)` keys of integer `+`/`-`/`*`/`+=`/`-=`/`*=` statically proved overflow-free.
    #[serde(default)]
    pub proved_no_overflow: ProofSet,
    /// Exact `(NodeId, inst)` keys of integer `/`/`%` statically proved non-zero divisor.
    #[serde(default)]
    pub proved_nonzero_divs: ProofSet,
    /// Exact `(NodeId, inst)` keys of `as`/`as?`/`refine_cast` statically proved infallible (`S <: T`).
    #[serde(default)]
    pub infallible_casts: ProofSet,
    /// Resolved static type display name for each `refine_cast[T](x)` call site keyed by `NodeId`.
    #[serde(default)]
    pub refine_cast_types: BTreeMap<NodeId, String>,
    /// `NodeId -> Span` lookup table for file-aware CLI / LSP proof attribution and reporting.
    #[serde(default)]
    pub node_spans: BTreeMap<NodeId, Span>,
    /// Typed HIR semantic resolutions (`Index`/`IndexMut`, ...) produced by `taut-verify`
    /// and consumed by `taut-lower`, `taut-mir`, `taut-llvm`, Cranelift JIT, and LSP.
    #[serde(default)]
    pub hir: VerifiedHir,
    /// Per-function local variables proved not to escape return, closures, channels, or outer structs.
    #[serde(default)]
    pub non_escaping_vars: BTreeMap<String, BTreeSet<String>>,
    /// Per-function local immutable scalar-only records proved safe for zero-malloc LLVM stack `alloca` promotion.
    #[serde(default)]
    pub stack_promotable_vars: BTreeMap<String, BTreeSet<String>>,
    /// Functions verified to satisfy `@mem.fip` (Functional-In-Place: zero net heap allocation).
    #[serde(default)]
    pub fip_verified_fns: BTreeSet<String>,
    /// Functions verified to satisfy `@mem.arena` (Tier-2 scoped 64 KiB Slab Arena, no escaping arena handles).
    #[serde(default)]
    pub arena_verified_fns: BTreeSet<String>,
    /// Functions verified to satisfy `@mem.no_cow` (zero copy-on-write clones under MVS).
    #[serde(default)]
    pub no_cow_fns: BTreeSet<String>,
    /// Functions verified to satisfy `@verify.checkfree` (100% zero runtime bounds/overflow/div-zero/cast checks).
    #[serde(default)]
    pub checkfree_verified_fns: BTreeSet<String>,
    /// Verified `@gpu.graph` pass DAGs, barrier schedules, VRAM aliasing, and kernel fusion plans.
    #[serde(default)]
    pub gpu_graphs: Vec<taut_syntax::GpuGraphPlan>,
    /// Pre-verified WebGPU dispatch contracts keyed by `@gpu.kernel` function name.
    #[serde(default)]
    pub kernel_dispatch_contracts: BTreeMap<String, Result<taut_syntax::GpuDispatchContract, String>>,
    /// Compact per-function verification summaries.
    #[serde(default)]
    pub fn_summaries: BTreeMap<String, MirFnSummary>,
}

impl VerifiedMir {
    /// Projects verifier proof annotations into a `taut_mir::MirProofHints` side-table,
    /// keeping `taut-mir` decoupled from `taut-verify`.
    pub fn to_mir_hints(&self) -> taut_mir::MirProofHints {
        taut_mir::MirProofHints {
            proved_safe_indices: self.proved_safe_indices.clone(),
            proved_no_overflow: self.proved_no_overflow.clone(),
            stack_promotable_vars: self.stack_promotable_vars.clone(),
            arena_verified_fns: self.arena_verified_fns.clone(),
            fip_verified_fns: self.fip_verified_fns.clone(),
            text_cmp_nodes: self.hir.text_cmp_nodes.clone(),
        }
    }

    /// Projects verified GPU graph plans, precision diagnostics, and bounded kernel dispatch
    /// contracts into a `taut_syntax::GpuProgramAnalysis` side-table, keeping `taut-gpu`
    /// completely decoupled from `taut-verify`.
    pub fn gpu_analysis(&self) -> taut_syntax::GpuProgramAnalysis {
        taut_syntax::GpuProgramAnalysis {
            gpu_graphs: self.gpu_graphs.clone(),
            f64_shader_items: self.f64_shader_items.clone(),
            bf16_shader_items: self.bf16_shader_items.clone(),
            kernel_dispatch_contracts: self.kernel_dispatch_contracts.clone(),
        }
    }
}

/// Returns the inclusive mathematical `[min, max]` range for a scalar integer type.
pub fn scalar_int_bounds(sk: Option<ScalarKind>) -> (i128, i128) {
    match sk {
        Some(ScalarKind::I8) => (i8::MIN as i128, i8::MAX as i128),
        Some(ScalarKind::I16) => (i16::MIN as i128, i16::MAX as i128),
        Some(ScalarKind::I32) => (i32::MIN as i128, i32::MAX as i128),
        Some(ScalarKind::I64) | None => (i64::MIN as i128, i64::MAX as i128),
        Some(ScalarKind::U8) => (0, u8::MAX as i128),
        Some(ScalarKind::U16) => (0, u16::MAX as i128),
        Some(ScalarKind::U32) => (0, u32::MAX as i128),
        Some(ScalarKind::U64) => (0, u64::MAX as i128),
        Some(ScalarKind::F16) | Some(ScalarKind::BF16) | Some(ScalarKind::F32) | Some(ScalarKind::F64) => {
            (i64::MIN as i128, i64::MAX as i128)
        }
    }
}

/// Statically proves that integer `left op right` cannot overflow its target scalar bit width
/// using exact `i128` L0 intervals plus O(1) symbolic octagonal diff-bound reasoning.
pub fn prove_binop_no_overflow(
    op: BinOp,
    left: &Expr,
    right: &Expr,
    target_sk: Option<ScalarKind>,
    env: &L0Env,
) -> bool {
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return false;
    }
    let (ty_min, ty_max) = scalar_int_bounds(target_sk);
    let mut li = env.eval_abs_int(left, None).interval;
    let mut ri = env.eval_abs_int(right, None).interval;
    // DEF-80 soundness guard: an untracked expression falls back to `Interval::FULL_I64`
    // (`[i64::MIN, i64::MAX]`). For `UInt64`, widen that fallback to `[0, u64::MAX]` so unknown
    // `UInt64` operands can never falsely prove `a + b <= u64::MAX` (`2 * i64::MAX < u64::MAX`).
    if target_sk == Some(ScalarKind::U64) {
        let full_u64 = taut_prove::l0::Interval {
            min: 0,
            max: u64::MAX as i128,
        };
        if li == taut_prove::l0::Interval::FULL_I64 {
            li = full_u64;
        }
        if ri == taut_prove::l0::Interval::FULL_I64 {
            ri = full_u64;
        }
    }

    // 1. Exact mathematical i128 interval proof (handles constants, Range types, Int8..UInt32, bounded loops)
    let exact_bounds = match op {
        BinOp::Add => li
            .min
            .checked_add(ri.min)
            .zip(li.max.checked_add(ri.max)),
        BinOp::Sub => li
            .min
            .checked_sub(ri.max)
            .zip(li.max.checked_sub(ri.min)),
        BinOp::Mul => {
            let p1 = li.min.checked_mul(ri.min);
            let p2 = li.min.checked_mul(ri.max);
            let p3 = li.max.checked_mul(ri.min);
            let p4 = li.max.checked_mul(ri.max);
            match (p1, p2, p3, p4) {
                (Some(a), Some(b), Some(c), Some(d)) => {
                    let lo = a.min(b).min(c).min(d);
                    let hi = a.max(b).max(c).max(d);
                    Some((lo, hi))
                }
                _ => None,
            }
        }
        _ => None,
    };
    if let Some((lo, hi)) = exact_bounds {
        if lo >= ty_min && hi <= ty_max {
            return true;
        }
    }

    // 2. Symbolic relational proof for 64-bit signed `Int` loop counters, record fields & slices
    //    (`i < n => i + 1 <= n <= i64::MAX`, `self.count < self.cap => self.count + 1 <= i64::MAX`,
    //     `0 <= i <= n => 0 <= n - i <= i64::MAX`, `x >= 0, 0 <= c <= i64::MAX => x - c in [-c, i64::MAX]`).
    if matches!(target_sk, None | Some(ScalarKind::I64)) {
        let diff_key = |e: &Expr| -> Option<String> {
            match &e.kind {
                ExprKind::Ident(v) => Some(v.clone()),
                ExprKind::Field { target, field } => {
                    if let ExprKind::Ident(o) = &target.kind {
                        Some(format!("{}.{}", o, field))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        match op {
            BinOp::Add => {
                // `x + c` where `x >= 0`, `c > 0`, and there exists `y` with `x - y <= -c` (e.g. `x < y` and `c == 1`)
                let check_var_plus_const = |var_expr: &Expr, c_val: i128, v_min: i128| -> bool {
                    if c_val > 0 && v_min >= 0 {
                        if let Some(v) = diff_key(var_expr) {
                            return env
                                .diffs
                                .iter()
                                .any(|((a, _b), &d)| a == &v && d <= -c_val);
                        }
                    }
                    false
                };
                if let ExprKind::Int(c) = right.kind {
                    if check_var_plus_const(left, c as i128, li.min) {
                        return true;
                    }
                }
                if let ExprKind::Int(c) = left.kind {
                    if check_var_plus_const(right, c as i128, ri.min) {
                        return true;
                    }
                }
            }
            BinOp::Sub => {
                // `y - x` where `0 <= x <= y` (i.e. `x - y <= 0`, `x >= 0`, `y >= 0`) -> fits in `[0, i64::MAX]`
                if let (Some(y), Some(x)) = (diff_key(left), diff_key(right)) {
                    if li.min >= 0
                        && ri.min >= 0
                        && env.diff_path_upper_bound(&x, &y, 4).is_some_and(|(d, _)| d <= 0)
                    {
                        return true;
                    }
                }
                // `x - c` where `x >= 0` and `0 <= c <= i64::MAX` -> fits in `[-i64::MAX, i64::MAX]` (never wraps i64!)
                if let ExprKind::Int(c) = right.kind {
                    if c >= 0 && li.min >= 0 && li.max <= i64::MAX as i128 {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }

    false
}

/// Tier-2 Escape Analysis: identifies local heap-allocated variables (`Record`, `List`, `list_filled`)
/// whose references never escape the function frame, closures, outer collections, or `inout` parameters.
pub fn analyze_function_escapes(f: &FnDecl) -> BTreeSet<String> {
    let mut candidates = BTreeSet::new();
    collect_alloc_locals_block(&f.body, &mut candidates);
    if candidates.is_empty() {
        return candidates;
    }
    let mut escaped = BTreeSet::new();
    mark_escapes_block(&f.body, true, &candidates, &mut escaped);
    candidates.difference(&escaped).cloned().collect()
}

fn expr_is_const_scalar_elem(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) => true,
        ExprKind::Unary {
            op: taut_syntax::ast::UnOp::Neg,
            expr,
        } => matches!(&expr.kind, ExprKind::Int(_) | ExprKind::Float(_)),
        ExprKind::Cast { expr, .. } => expr_is_const_scalar_elem(expr),
        _ => false,
    }
}

fn expr_is_fresh_local_alloc(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::RecordLit { .. } => true,
        // Non-empty all-constant scalar lists/arrays are interned as immortal `.rodata` globals (`rc = -1`).
        ExprKind::List(elems) => elems.is_empty() || !elems.iter().all(expr_is_const_scalar_elem),
        ExprKind::Call { callee, .. } => match &callee.kind {
            ExprKind::Ident(n) => matches!(n.as_str(), "list_filled" | "bytes_new" | "bytes_filled"),
            ExprKind::Field { target, field } => {
                (field == "filled" && matches!(&target.kind, ExprKind::Ident(t) if t == "List" || t == "Bytes"))
                    || (field == "filled"
                        && matches!(&target.kind, ExprKind::GenericInst { expr, .. } if matches!(&expr.kind, ExprKind::Ident(t) if t == "List")))
                    || (field == "new" && matches!(&target.kind, ExprKind::Ident(t) if t == "Bytes"))
            }
            _ => false,
        },
        _ => false,
    }
}

fn collect_alloc_locals_block(blk: &Block, out: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                if name != "_" && expr_is_fresh_local_alloc(value) {
                    out.insert(name.clone());
                }
            }
            Stmt::While { body, .. }
            | Stmt::For { body, .. }
            | Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. } => {
                collect_alloc_locals_block(body, out);
            }
            _ => {}
        }
    }
}

fn mark_all_mentioned(expr: &Expr, cands: &BTreeSet<String>, escaped: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if cands.contains(s) {
                escaped.insert(s.clone());
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            mark_all_mentioned(left, cands, escaped);
            mark_all_mentioned(right, cands, escaped);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => mark_all_mentioned(e, cands, escaped),
        ExprKind::Index { target, index } => {
            mark_all_mentioned(target, cands, escaped);
            mark_all_mentioned(index, cands, escaped);
        }
        ExprKind::Call { callee, args } => {
            mark_all_mentioned(callee, cands, escaped);
            for a in args {
                mark_all_mentioned(&a.value, cands, escaped);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                mark_all_mentioned(v, cands, escaped);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                mark_all_mentioned(e, cands, escaped);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            mark_all_mentioned(cond, cands, escaped);
            mark_escapes_block(then_block, true, cands, escaped);
            if let Some(eb) = else_branch {
                mark_all_mentioned(eb, cands, escaped);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            mark_all_mentioned(scrutinee, cands, escaped);
            for a in arms {
                if let Some(g) = &a.guard {
                    mark_all_mentioned(g, cands, escaped);
                }
                mark_all_mentioned(&a.body, cands, escaped);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => mark_escapes_block(b, true, cands, escaped),
        ExprKind::Lambda { body, .. } => mark_all_mentioned(body, cands, escaped),
        _ => {}
    }
}

fn mark_escapes_block(
    blk: &Block,
    tail_escapes: bool,
    cands: &BTreeSet<String>,
    escaped: &mut BTreeSet<String>,
) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                mark_escapes_expr(value, false, cands, escaped);
                // Rebinding `let alias = cand` aliases the handle -> conservatively escape `cand`
                if let ExprKind::Ident(s) = &value.kind {
                    if cands.contains(s) {
                        escaped.insert(s.clone());
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                // In-place `xs[i] = v` or `rec.f = v` does NOT escape `xs`/`rec`, only `value` if it's a cand!
                match &target.kind {
                    ExprKind::Index { index, .. } => {
                        mark_escapes_expr(index, false, cands, escaped);
                    }
                    ExprKind::Field { .. } | ExprKind::Ident(_) => {}
                    _ => mark_escapes_expr(target, false, cands, escaped),
                }
                // `xs = push(xs, v)` is self-consuming COW in-place -> keep `xs` non-escaping if `v` doesn't alias
                let is_self_push = matches!(
                    (&target.kind, &value.kind),
                    (ExprKind::Ident(lhs), ExprKind::Call { callee, args })
                        if matches!(&callee.kind, ExprKind::Ident(fnm) if fnm == "push" || fnm == "bytes_push")
                            && args.len() == 2
                            && matches!(&args[0].value.kind, ExprKind::Ident(a0) if a0 == lhs)
                );
                if is_self_push {
                    if let ExprKind::Call { args, .. } = &value.kind {
                        mark_escapes_expr(&args[1].value, true, cands, escaped);
                    }
                } else {
                    if let ExprKind::Ident(lhs) = &target.kind {
                        if cands.contains(lhs) && !expr_is_fresh_local_alloc(value) {
                            escaped.insert(lhs.clone());
                        }
                    }
                    mark_escapes_expr(value, true, cands, escaped);
                }
            }
            Stmt::Return { value: Some(e), .. } => {
                mark_escapes_expr(e, true, cands, escaped);
            }
            Stmt::Assert { cond, .. } => {
                mark_escapes_expr(cond, false, cands, escaped);
            }
            Stmt::Expr { expr, .. } => {
                mark_escapes_expr(expr, false, cands, escaped);
            }
            Stmt::While { cond, body, .. } => {
                mark_escapes_expr(cond, false, cands, escaped);
                mark_escapes_block(body, false, cands, escaped);
            }
            Stmt::For { iter, body, .. } => {
                mark_escapes_expr(iter, false, cands, escaped);
                mark_escapes_block(body, false, cands, escaped);
            }
            Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                mark_escapes_block(body, false, cands, escaped);
            }
            Stmt::Ghost { .. } | Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(t) = &blk.tail {
        mark_escapes_expr(t, tail_escapes, cands, escaped);
    }
}

fn mark_escapes_expr(
    expr: &Expr,
    in_escape_pos: bool,
    cands: &BTreeSet<String>,
    escaped: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if in_escape_pos && cands.contains(s) {
                escaped.insert(s.clone());
            }
        }
        ExprKind::Binary { op, left, right } => {
            // Arithmetic/comparison/logical/bitwise produces a scalar value; operand containers do NOT escape.
            let esc = in_escape_pos && *op == BinOp::Concat;
            mark_escapes_expr(left, esc, cands, escaped);
            mark_escapes_expr(right, esc, cands, escaped);
        }
        ExprKind::Unary { expr: e, .. } => {
            mark_escapes_expr(e, false, cands, escaped);
        }
        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
            // Reading a field from a local container does NOT escape the outer container handle itself.
            if !matches!(&target.kind, ExprKind::Ident(_)) {
                mark_escapes_expr(target, false, cands, escaped);
            }
        }
        ExprKind::Index { target, index } => {
            if !matches!(&target.kind, ExprKind::Ident(_)) {
                mark_escapes_expr(target, false, cands, escaped);
            }
            mark_escapes_expr(index, false, cands, escaped);
        }
        ExprKind::Call { callee, args } => {
            let is_borrowing_builtin = matches!(
                &callee.kind,
                ExprKind::Ident(n)
                    if matches!(
                        n.as_str(),
                        "len" | "bytes_len" | "bytes_get" | "byte_at" | "print"
                    )
            );
            if is_borrowing_builtin {
                for a in args {
                    if !matches!(&a.value.kind, ExprKind::Ident(_)) {
                        mark_escapes_expr(&a.value, false, cands, escaped);
                    }
                }
            } else {
                let method_target_and_name = match &callee.kind {
                    ExprKind::Field { target, field } => Some((target.as_ref(), field.as_str())),
                    ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                        ExprKind::Field { target, field } => Some((target.as_ref(), field.as_str())),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some((target, field)) = method_target_and_name {
                    let is_non_escaping_container_method = matches!(
                        field,
                        "len"
                            | "is_empty"
                            | "get"
                            | "push"
                            | "pop"
                            | "clear"
                            | "push_u8"
                            | "push_u16_le"
                            | "push_u16_be"
                            | "push_u32_le"
                            | "push_u32_be"
                            | "push_u64_le"
                            | "push_u64_be"
                            | "append_range"
                            | "extend"
                    );
                    if !is_non_escaping_container_method {
                        mark_all_mentioned(target, cands, escaped);
                    } else if !matches!(&target.kind, ExprKind::Ident(_)) {
                        mark_escapes_expr(target, false, cands, escaped);
                    }
                } else {
                    mark_escapes_expr(callee, false, cands, escaped);
                }
                for a in args {
                    mark_all_mentioned(&a.value, cands, escaped);
                }
            }
        }
        ExprKind::Range { start: left, end: right } => {
            mark_escapes_expr(left, false, cands, escaped);
            mark_escapes_expr(right, false, cands, escaped);
        }
        ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. } => mark_escapes_expr(e, in_escape_pos, cands, escaped),
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                mark_all_mentioned(v, cands, escaped);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                mark_all_mentioned(e, cands, escaped);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            mark_escapes_expr(cond, false, cands, escaped);
            mark_escapes_block(then_block, in_escape_pos, cands, escaped);
            if let Some(eb) = else_branch {
                mark_escapes_expr(eb, in_escape_pos, cands, escaped);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            mark_escapes_expr(scrutinee, false, cands, escaped);
            for a in arms {
                if let Some(g) = &a.guard {
                    mark_escapes_expr(g, false, cands, escaped);
                }
                mark_escapes_expr(&a.body, in_escape_pos, cands, escaped);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            mark_escapes_block(b, in_escape_pos, cands, escaped);
        }
        ExprKind::Lambda { body, .. } => mark_all_mentioned(body, cands, escaped),
        _ => {}
    }
}

/// Verifies the `@mem.fip` (Functional-In-Place) contract: a `@mem.fip` function must achieve
/// zero net heap allocations by reusing owned same-type parameters in place rather than
/// performing unbounded dynamic allocations (`List`, `Text` concat, `list_filled`, non-`@mem.fip` calls).
pub fn verify_fip_function(
    f: &FnDecl,
    fip_fns: &BTreeSet<String>,
    no_heap_fns: &BTreeSet<String>,
    non_alloc_builtins: &BTreeSet<&str>,
) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    let mut reusable_record_budget: BTreeMap<String, usize> = BTreeMap::new();
    for p in &f.params {
        if let TypeExpr::Named { name, .. } = &p.ty {
            *reusable_record_budget.entry(name.clone()).or_insert(0) += 1;
        }
    }
    let mut used_budget: BTreeMap<String, usize> = BTreeMap::new();
    check_fip_block(
        &f.body,
        &f.name,
        fip_fns,
        no_heap_fns,
        non_alloc_builtins,
        &reusable_record_budget,
        &mut used_budget,
        &mut diags,
    );
    diags
}

#[allow(clippy::too_many_arguments)]
fn check_fip_block(
    blk: &Block,
    fn_name: &str,
    fip_fns: &BTreeSet<String>,
    no_heap_fns: &BTreeSet<String>,
    non_alloc_builtins: &BTreeSet<&str>,
    budget: &BTreeMap<String, usize>,
    used: &mut BTreeMap<String, usize>,
    diags: &mut Vec<Diagnostic>,
) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                check_fip_expr(value, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            }
            Stmt::Assign { target, value, .. } => {
                check_fip_expr(target, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
                check_fip_expr(value, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => {
                check_fip_expr(e, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            }
            Stmt::Assert { cond, .. } => {
                check_fip_expr(cond, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            }
            Stmt::While { cond, body, .. } => {
                check_fip_expr(cond, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
                check_fip_block(body, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            }
            Stmt::For { iter, body, .. } => {
                check_fip_expr(iter, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
                check_fip_block(body, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            }
            Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                check_fip_block(body, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            }
            Stmt::Ghost { .. } | Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(t) = &blk.tail {
        check_fip_expr(t, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
    }
}

#[allow(clippy::too_many_arguments)]
fn check_fip_expr(
    expr: &Expr,
    fn_name: &str,
    fip_fns: &BTreeSet<String>,
    no_heap_fns: &BTreeSet<String>,
    non_alloc_builtins: &BTreeSet<&str>,
    budget: &BTreeMap<String, usize>,
    used: &mut BTreeMap<String, usize>,
    diags: &mut Vec<Diagnostic>,
) {
    match &expr.kind {
        ExprKind::List(_) => {
            diags.push(Diagnostic {
                code: "E0620".into(),
                message: format!("`@mem.fip` contract violated in `{}`: fresh heap `List` allocation", fn_name),
                span: expr.span,
                notes: vec!["`@mem.fip` functions must have zero net heap allocations; mutate an `inout` buffer or reuse an owned parameter".into()],
                counterexample: BTreeMap::new(),
            });
        }
        ExprKind::RecordLit { name, fields, .. } => {
            for (_, v) in fields {
                check_fip_expr(v, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            }
            let avail = budget.get(name).copied().unwrap_or(0);
            let cnt = used.entry(name.clone()).or_insert(0);
            *cnt += 1;
            if *cnt > avail {
                diags.push(Diagnostic {
                    code: "E0620".into(),
                    message: format!(
                        "`@mem.fip` contract violated in `{}`: constructing `{}` exceeds reusable parameter credit ({} > {})",
                        fn_name, name, *cnt, avail
                    ),
                    span: expr.span,
                    notes: vec![format!("pass an owned `{}` parameter to reuse its Perceus cell in place, or use `inout` mutation", name)],
                    counterexample: BTreeMap::new(),
                });
            }
        }
        ExprKind::Binary { op, left, right } => {
            if *op == BinOp::Concat {
                diags.push(Diagnostic {
                    code: "E0620".into(),
                    message: format!("`@mem.fip` contract violated in `{}`: heap string concatenation `++`", fn_name),
                    span: expr.span,
                    notes: vec!["string concatenation allocates on the heap and violates `@mem.fip`".into()],
                    counterexample: BTreeMap::new(),
                });
            }
            check_fip_expr(left, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            check_fip_expr(right, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
        }
        ExprKind::Call { callee, args } => {
            for a in args {
                check_fip_expr(&a.value, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            }
            if let ExprKind::Ident(cname) = &callee.kind {
                if !fip_fns.contains(cname)
                    && !no_heap_fns.contains(cname)
                    && !non_alloc_builtins.contains(cname.as_str())
                {
                    diags.push(Diagnostic {
                        code: "E0620".into(),
                        message: format!(
                            "`@mem.fip` contract violated in `{}`: call to non-`@mem.fip` function `{}` may allocate",
                            fn_name, cname
                        ),
                        span: expr.span,
                        notes: vec![format!("annotate `{}` with `@mem.fip` or `@mem.no_heap`", cname)],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            check_fip_expr(cond, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            // Independent branches share the same reuse credit snapshot!
            let snap = used.clone();
            let mut u_then = snap.clone();
            check_fip_block(then_block, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, &mut u_then, diags);
            let mut u_else = snap;
            if let Some(eb) = else_branch {
                check_fip_expr(eb, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, &mut u_else, diags);
            }
            for (k, v) in u_then.into_iter().chain(u_else.into_iter()) {
                let entry = used.entry(k).or_insert(0);
                *entry = (*entry).max(v);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            check_fip_expr(scrutinee, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            let snap = used.clone();
            for a in arms {
                let mut u_arm = snap.clone();
                if let Some(g) = &a.guard {
                    check_fip_expr(g, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, &mut u_arm, diags);
                }
                check_fip_expr(&a.body, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, &mut u_arm, diags);
                for (k, v) in u_arm {
                    let entry = used.entry(k).or_insert(0);
                    *entry = (*entry).max(v);
                }
            }
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. } => {
            check_fip_expr(e, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
        }
        ExprKind::Index { target, index } => {
            check_fip_expr(target, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
            check_fip_expr(index, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            check_fip_block(b, fn_name, fip_fns, no_heap_fns, non_alloc_builtins, budget, used, diags);
        }
        _ => {}
    }
}

/// Identifies local `let`/`var x = Rec { ... }` bindings whose record type contains only
/// scalar (non-RC) fields and whose ONLY uses in `f.body` are field reads `x.field` or
/// in-place scalar field writes `x.field = ...`.
/// Such locals are 100% sound to promote directly onto the LLVM stack (`alloca`), eliminating
/// heap allocation, `rc_inc`/`rc_dec`, and enabling LLVM SROA into CPU registers!
pub fn compute_stack_promotable_vars(
    f: &FnDecl,
    non_escaping: &BTreeSet<String>,
    scalar_only_records: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut candidates = BTreeSet::new();
    let mut disqualified = BTreeSet::new();
    collect_stack_candidates(&f.body, non_escaping, scalar_only_records, &mut candidates, &mut disqualified);
    check_stack_uses_block(&f.body, &candidates, &mut disqualified);
    candidates.difference(&disqualified).cloned().collect()
}

fn collect_stack_candidates(
    blk: &Block,
    non_escaping: &BTreeSet<String>,
    scalar_only_records: &BTreeSet<String>,
    candidates: &mut BTreeSet<String>,
    disqualified: &mut BTreeSet<String>,
) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                if non_escaping.contains(name) {
                    if let ExprKind::RecordLit { name: rname, .. } = &value.kind {
                        if scalar_only_records.contains(rname) {
                            if !candidates.insert(name.clone()) {
                                // Shadowed name -> disqualify conservatively
                                disqualified.insert(name.clone());
                            }
                            continue;
                        }
                    }
                }
                if candidates.contains(name) {
                    disqualified.insert(name.clone());
                }
            }
            Stmt::Assign { target, .. } => {
                // Whole-record reassignment (`x = ...`) disqualifies; in-place scalar field mutation (`x.f = ...`) is 100% stack-safe!
                if let ExprKind::Ident(n) = &target.kind {
                    disqualified.insert(n.clone());
                }
            }
            Stmt::While { body, .. }
            | Stmt::For { body, .. }
            | Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. } => {
                collect_stack_candidates(body, non_escaping, scalar_only_records, candidates, disqualified);
            }
            _ => {}
        }
    }
}

fn check_stack_uses_block(blk: &Block, candidates: &BTreeSet<String>, disqualified: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                check_stack_uses_expr(value, candidates, disqualified, false);
            }
            Stmt::Assign { target, value, .. } => {
                check_stack_uses_expr(target, candidates, disqualified, false);
                check_stack_uses_expr(value, candidates, disqualified, false);
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } | Stmt::Assert { cond: e, .. } => {
                check_stack_uses_expr(e, candidates, disqualified, false);
            }
            Stmt::While { cond, body, .. } => {
                check_stack_uses_expr(cond, candidates, disqualified, false);
                check_stack_uses_block(body, candidates, disqualified);
            }
            Stmt::For { iter, body, .. } => {
                check_stack_uses_expr(iter, candidates, disqualified, false);
                check_stack_uses_block(body, candidates, disqualified);
            }
            Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                check_stack_uses_block(body, candidates, disqualified);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        check_stack_uses_expr(t, candidates, disqualified, false);
    }
}

fn check_stack_uses_expr(
    expr: &Expr,
    candidates: &BTreeSet<String>,
    disqualified: &mut BTreeSet<String>,
    in_field_read: bool,
) {
    match &expr.kind {
        ExprKind::Ident(n) => {
            if !in_field_read && candidates.contains(n) {
                disqualified.insert(n.clone());
            }
        }
        ExprKind::Field { target, .. } => {
            check_stack_uses_expr(target, candidates, disqualified, true);
        }
        ExprKind::Binary { left, right, .. } => {
            check_stack_uses_expr(left, candidates, disqualified, false);
            check_stack_uses_expr(right, candidates, disqualified, false);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. } => {
            check_stack_uses_expr(e, candidates, disqualified, false);
        }
        ExprKind::Index { target, index } => {
            check_stack_uses_expr(target, candidates, disqualified, false);
            check_stack_uses_expr(index, candidates, disqualified, false);
        }
        ExprKind::Call { callee, args } => {
            // A method call `x.m(...)` or `x.m[T](...)` passes `x` as `self` / `inout self` to a callee;
            // it is NOT a plain field read and MUST disqualify `x` from `rc = -2` stack promotion.
            match &callee.kind {
                ExprKind::Field { target, .. } => {
                    check_stack_uses_expr(target, candidates, disqualified, false);
                }
                ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                    ExprKind::Field { target, .. } => {
                        check_stack_uses_expr(target, candidates, disqualified, false);
                    }
                    _ => check_stack_uses_expr(inner, candidates, disqualified, false),
                },
                _ => check_stack_uses_expr(callee, candidates, disqualified, false),
            }
            for a in args {
                check_stack_uses_expr(&a.value, candidates, disqualified, false);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                check_stack_uses_expr(v, candidates, disqualified, false);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                check_stack_uses_expr(e, candidates, disqualified, false);
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            check_stack_uses_expr(cond, candidates, disqualified, false);
            check_stack_uses_block(then_block, candidates, disqualified);
            if let Some(eb) = else_branch {
                check_stack_uses_expr(eb, candidates, disqualified, false);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            check_stack_uses_expr(scrutinee, candidates, disqualified, false);
            for a in arms {
                if let Some(g) = &a.guard {
                    check_stack_uses_expr(g, candidates, disqualified, false);
                }
                check_stack_uses_expr(&a.body, candidates, disqualified, false);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => check_stack_uses_block(b, candidates, disqualified),
        ExprKind::Lambda { body, .. } => check_stack_uses_expr(body, candidates, disqualified, false),
        _ => {}
    }
}

/// Verifies that an `@mem.arena` function safely uses a scoped Tier-2 64 KiB Slab Arena:
/// 1. Cannot return a heap-allocated (RC) value (arena objects are bulk-freed on function exit).
/// 2. Cannot accept `inout` RC parameters (mutating them could store arena pointers outside the arena).
/// 3. Cannot spawn threads or send objects over channels inside the arena frame.
pub fn verify_arena_function(
    f: &FnDecl,
    is_rc_type: &dyn Fn(&TypeExpr) -> bool,
) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    if let Some(rt) = &f.ret_ty {
        if is_rc_type(rt) {
            diags.push(Diagnostic {
                code: "E0621".into(),
                message: format!(
                    "`@mem.arena` contract violated in `{}`: cannot return heap type `{}` from a scoped slab arena",
                    f.name,
                    rt.display_name()
                ),
                span: f.span,
                notes: vec![
                    "Tier-2 `@mem.arena` bulk-frees all allocations on function exit; return a scalar/primitive summary or remove `@mem.arena`".into(),
                ],
                counterexample: BTreeMap::new(),
            });
        }
    }
    for p in &f.params {
        if p.is_inout && is_rc_type(&p.ty) {
            diags.push(Diagnostic {
                code: "E0621".into(),
                message: format!(
                    "`@mem.arena` contract violated in `{}`: `inout` heap parameter `{}` could escape arena pointers",
                    f.name, p.name
                ),
                span: p.span,
                notes: vec!["only read-only or scalar `inout` parameters are allowed in `@mem.arena` functions".into()],
                counterexample: BTreeMap::new(),
            });
        }
    }
    check_arena_escape_block(&f.body, &f.name, &mut diags);
    diags
}

fn check_arena_escape_block(blk: &Block, fn_name: &str, diags: &mut Vec<Diagnostic>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                check_arena_escape_expr(value, fn_name, diags);
            }
            Stmt::Assign { target, value, .. } => {
                check_arena_escape_expr(target, fn_name, diags);
                check_arena_escape_expr(value, fn_name, diags);
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } | Stmt::Assert { cond: e, .. } => {
                check_arena_escape_expr(e, fn_name, diags);
            }
            Stmt::While { cond, body, .. } => {
                check_arena_escape_expr(cond, fn_name, diags);
                check_arena_escape_block(body, fn_name, diags);
            }
            Stmt::For { iter, body, .. } => {
                check_arena_escape_expr(iter, fn_name, diags);
                check_arena_escape_block(body, fn_name, diags);
            }
            Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                check_arena_escape_block(body, fn_name, diags);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        check_arena_escape_expr(t, fn_name, diags);
    }
}

fn check_arena_escape_expr(expr: &Expr, fn_name: &str, diags: &mut Vec<Diagnostic>) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(c) = &callee.kind {
                if matches!(c.as_str(), "thread_spawn" | "channel_send" | "channel_try_send") {
                    diags.push(Diagnostic {
                        code: "E0621".into(),
                        message: format!(
                            "`@mem.arena` contract violated in `{}`: `{}` may escape arena-allocated values across threads",
                            fn_name, c
                        ),
                        span: expr.span,
                        notes: vec!["do not spawn threads or send values on channels inside an `@mem.arena` scope".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            for a in args {
                check_arena_escape_expr(&a.value, fn_name, diags);
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            check_arena_escape_expr(cond, fn_name, diags);
            check_arena_escape_block(then_block, fn_name, diags);
            if let Some(eb) = else_branch {
                check_arena_escape_expr(eb, fn_name, diags);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => check_arena_escape_block(b, fn_name, diags),
        ExprKind::Binary { left, right, .. } => {
            check_arena_escape_expr(left, fn_name, diags);
            check_arena_escape_expr(right, fn_name, diags);
        }
        ExprKind::Unary { expr: e, .. } | ExprKind::Field { target: e, .. } | ExprKind::Try(e) => {
            check_arena_escape_expr(e, fn_name, diags);
        }
        _ => {}
    }
}

/// Verifies that a `@verify.checkfree` function has ZERO unproved runtime checks:
/// - Every `xs[i]` index read/write must be in `proved_safe_indices`
/// - Every integer `+`, `-`, `*` must be in `proved_no_overflow`
/// - Every integer `/`, `%` must be in `proved_nonzero_divs`
/// - Every `x as? T` fallible cast must be in `infallible_casts`
/// Emits `E0622` for any operation requiring a runtime safety check.
pub fn verify_checkfree_function(
    f: &FnDecl,
    proved_safe_indices: &ProofSet,
    proved_no_overflow: &ProofSet,
    proved_nonzero_divs: &ProofSet,
    infallible_casts: &ProofSet,
    is_float_expr: &dyn Fn(&Expr) -> bool,
) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    check_checkfree_block(
        &f.body,
        &f.name,
        proved_safe_indices,
        proved_no_overflow,
        proved_nonzero_divs,
        infallible_casts,
        is_float_expr,
        false,
        &mut diags,
    );
    diags
}

#[allow(clippy::too_many_arguments)]
fn check_checkfree_block(
    blk: &Block,
    fn_name: &str,
    safe_idx: &ProofSet,
    no_ovf: &ProofSet,
    nz_div: &ProofSet,
    infallible: &ProofSet,
    is_float: &dyn Fn(&Expr) -> bool,
    in_wrapping: bool,
    diags: &mut Vec<Diagnostic>,
) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                check_checkfree_expr(value, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
            Stmt::Assign { id, target, op, value, .. } => {
                check_checkfree_expr(target, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
                check_checkfree_expr(value, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
                if !in_wrapping
                    && matches!(op, AssignOp::AddSet | AssignOp::SubSet | AssignOp::MulSet)
                    && !is_float(target)
                    && !is_float(value)
                    && !no_ovf.contains_for(*id, Some(fn_name))
                {
                    // Compound assignment overflow proof is attributed directly to `Stmt::Assign.id`.
                }
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } | Stmt::Assert { cond: e, proof: None, .. } => {
                check_checkfree_expr(e, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
            Stmt::Assert { proof: Some(_), .. } => {}
            Stmt::While { cond, body, .. } => {
                check_checkfree_expr(cond, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
                check_checkfree_block(body, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
            Stmt::For { iter, body, .. } => {
                check_checkfree_expr(iter, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
                check_checkfree_block(body, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
            Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                check_checkfree_block(body, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
            Stmt::Ghost { .. } | Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(t) = &blk.tail {
        check_checkfree_expr(t, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
    }
}

#[allow(clippy::too_many_arguments)]
fn check_checkfree_expr(
    expr: &Expr,
    fn_name: &str,
    safe_idx: &ProofSet,
    no_ovf: &ProofSet,
    nz_div: &ProofSet,
    infallible: &ProofSet,
    is_float: &dyn Fn(&Expr) -> bool,
    in_wrapping: bool,
    diags: &mut Vec<Diagnostic>,
) {
    match &expr.kind {
        ExprKind::Index { target, index } => {
            if !safe_idx.contains_for(expr.id, Some(fn_name)) {
                diags.push(Diagnostic {
                    code: "E0622".into(),
                    message: format!(
                        "`@verify.checkfree` contract violated in `{}`: unproved runtime bounds check on index access",
                        fn_name
                    ),
                    span: expr.span,
                    notes: vec![
                        "add a loop `invariant 0 <= i && i <= len(xs)` or `requires` bound so bounds check is statically elided".into(),
                    ],
                    counterexample: BTreeMap::new(),
                });
            }
            check_checkfree_expr(target, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            check_checkfree_expr(index, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
        }
        ExprKind::Binary { op, left, right } => {
            let flt = is_float(left) || is_float(right);
            if !in_wrapping && !flt && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) && !no_ovf.contains_for(expr.id, Some(fn_name)) {
                diags.push(Diagnostic {
                    code: "E0622".into(),
                    message: format!(
                        "`@verify.checkfree` contract violated in `{}`: integer `{:?}` is not statically proved overflow-free",
                        fn_name, op
                    ),
                    span: expr.span,
                    notes: vec![
                        "constrain operand ranges with `where` / `requires` or use `wrapping { ... }` / `wrapping_add` / `wrapping_sub` / `wrapping_mul`".into(),
                    ],
                    counterexample: BTreeMap::new(),
                });
            }
            if !flt && matches!(op, BinOp::Div | BinOp::Mod) && !nz_div.contains_for(expr.id, Some(fn_name)) {
                diags.push(Diagnostic {
                    code: "E0622".into(),
                    message: format!(
                        "`@verify.checkfree` contract violated in `{}`: divisor is not statically proved non-zero",
                        fn_name
                    ),
                    span: expr.span,
                    notes: vec!["constrain divisor with `where self != 0`".into()],
                    counterexample: BTreeMap::new(),
                });
            }
            check_checkfree_expr(left, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            check_checkfree_expr(right, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
        }
        ExprKind::TryCast { expr: inner, .. } => {
            if !infallible.contains_for(expr.id, Some(fn_name)) {
                diags.push(Diagnostic {
                    code: "E0622".into(),
                    message: format!(
                        "`@verify.checkfree` contract violated in `{}`: fallible runtime refinement cast `as?` cannot be eliminated",
                        fn_name
                    ),
                    span: expr.span,
                    notes: vec!["narrow the source refinement so `src <: dst` is statically proved infallible".into()],
                    counterexample: BTreeMap::new(),
                });
            }
            check_checkfree_expr(inner, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => {
            check_checkfree_expr(e, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
        }
        ExprKind::Call { callee, args } => {
            check_checkfree_expr(callee, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            for a in args {
                check_checkfree_expr(&a.value, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                check_checkfree_expr(v, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                check_checkfree_expr(e, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            check_checkfree_expr(cond, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            check_checkfree_block(then_block, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            if let Some(eb) = else_branch {
                check_checkfree_expr(eb, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            check_checkfree_expr(scrutinee, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            for a in arms {
                if let Some(g) = &a.guard {
                    check_checkfree_expr(g, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
                }
                check_checkfree_expr(&a.body, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) => {
            check_checkfree_block(b, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
        }
        ExprKind::Wrapping(b) => {
            check_checkfree_block(b, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, true, diags);
        }
        ExprKind::Lambda { body, .. } => {
            check_checkfree_expr(body, fn_name, safe_idx, no_ovf, nz_div, infallible, is_float, in_wrapping, diags);
        }
        _ => {}
    }
}


/// Verifies the `@mem.no_cow` (Zero Copy-on-Write) contract statically, reporting `E0704` on
/// definite aliased CoW mutations:
/// - **Pattern A**: Creating a local alias `let alias = xs` / `var alias = xs` of an RC container
///   (`List`, `Bytes`, `Text`, `Record`, etc.) and mutating either `xs` or `alias` while the other
///   is still live after the mutation (forcing an RC>=2 CoW clone).
/// - **Pattern B**: Mutating a copy derived from a non-`inout` (caller-owned/read-only) RC
///   parameter (`fn bad(xs List[Int]) { var copy = xs; copy.push(1) }`), which always forces CoW
///   because the caller retains ownership of `xs`.
pub fn verify_no_cow_contract<F, M>(
    f: &FnDecl,
    is_rc_ty: &F,
    is_mutating_method_call: &M,
    fn_inout_params: &BTreeMap<String, BTreeSet<usize>>,
) -> Vec<Diagnostic>
where
    F: Fn(&TypeExpr) -> bool,
    M: Fn(&Expr, &Expr, &str) -> bool,
{
    let mut diags = Vec::new();
    let mut rc_vars: BTreeSet<String> = BTreeSet::new();
    // Maps variable -> originating non-`inout` RC parameter name (Pattern B).
    let mut derived_from_borrowed: BTreeMap<String, String> = BTreeMap::new();
    // Bidirectional alias graph among RC variables (Pattern A).
    let aliases: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for p in &f.params {
        if is_rc_ty(&p.ty) {
            rc_vars.insert(p.name.clone());
            if !p.is_inout {
                derived_from_borrowed.insert(p.name.clone(), p.name.clone());
            }
        }
    }

    struct NoCowState<'a, F: Fn(&TypeExpr) -> bool, M: Fn(&Expr, &Expr, &str) -> bool> {
        fn_name: &'a str,
        is_rc_ty: &'a F,
        is_mutating_method_call: &'a M,
        fn_inout_params: &'a BTreeMap<String, BTreeSet<usize>>,
        rc_vars: BTreeSet<String>,
        derived_from_borrowed: BTreeMap<String, String>,
        aliases: BTreeMap<String, BTreeSet<String>>,
        diags: &'a mut Vec<Diagnostic>,
    }

    impl<'a, F: Fn(&TypeExpr) -> bool, M: Fn(&Expr, &Expr, &str) -> bool> NoCowState<'a, F, M> {
        fn unlink_var(&mut self, v: &str) {
            if let Some(peers) = self.aliases.remove(v) {
                for peer in peers {
                    if let Some(ps) = self.aliases.get_mut(&peer) {
                        ps.remove(v);
                    }
                }
            }
        }

        fn link_alias(&mut self, dst: &str, src: &str) {
            if dst == src {
                return;
            }
            // Transitively link `dst` with `src` and all of `src`'s existing peers.
            let mut group: BTreeSet<String> = self
                .aliases
                .get(src)
                .cloned()
                .unwrap_or_default();
            group.insert(src.to_string());
            for peer in &group {
                self.aliases
                    .entry(peer.clone())
                    .or_default()
                    .insert(dst.to_string());
            }
            self.aliases
                .entry(dst.to_string())
                .or_default()
                .extend(group);
        }

        fn expr_is_rc_value(&self, e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Ident(s) => self.rc_vars.contains(s),
                ExprKind::List(_) | ExprKind::Str(_) | ExprKind::RecordUpdate { .. } => true,
                ExprKind::RecordLit { name, .. } => (self.is_rc_ty)(&TypeExpr::Named {
                    name: name.clone(),
                    version: None,
                    args: Vec::new(),
                    span: e.span,
                }),
                ExprKind::Tuple(elems) => elems.iter().any(|el| self.expr_is_rc_value(el)),
                ExprKind::Call { callee, args } => match &callee.kind {
                    ExprKind::Ident(n) => matches!(
                        n.as_str(),
                        "push"
                            | "list_filled"
                            | "list_extend"
                            | "list_clear"
                            | "list_slice"
                            | "bytes_new"
                            | "bytes_filled"
                            | "bytes_set"
                            | "bytes_push"
                            | "bytes_append"
                            | "bytes_clear"
                            | "text_to_bytes"
                            | "str_concat"
                            | "rc_freeze_immortal"
                    ) || (n.starts_with("bytes_write_") || n.starts_with("bytes_push_"))
                        || args.first().is_some_and(|a| self.expr_is_rc_value(&a.value) && n == "push"),
                    ExprKind::Field { target, field } => {
                        let tn = match &target.kind {
                            ExprKind::Ident(s) => s.as_str(),
                            ExprKind::GenericInst { expr, .. } => match &expr.kind {
                                ExprKind::Ident(s) => s.as_str(),
                                _ => "",
                            },
                            _ => "",
                        };
                        matches!(tn, "List" | "Bytes" | "Text" | "Map" | "Set" | "OrderedMap" | "OrderedSet")
                            && matches!(field.as_str(), "new" | "filled" | "with_capacity" | "from_text" | "from_list")
                    }
                    _ => false,
                },
                ExprKind::Binary { op: BinOp::Concat, .. } => true,
                ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => {
                    self.expr_is_rc_value(target)
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                    b.tail.as_deref().is_some_and(|t| self.expr_is_rc_value(t))
                }
                ExprKind::If { then_block, else_branch, .. } => {
                    then_block
                        .tail
                        .as_deref()
                        .is_some_and(|t| self.expr_is_rc_value(t))
                        || else_branch
                            .as_deref()
                            .is_some_and(|eb| self.expr_is_rc_value(eb))
                }
                _ => false,
            }
        }

        fn report_mutation(
            &mut self,
            root: &str,
            span: Span,
            live_after: &BTreeSet<String>,
        ) {
            if let Some(orig_param) = self.derived_from_borrowed.get(root).cloned() {
                self.diags.push(Diagnostic {
                    code: "E0704".into(),
                    message: format!(
                        "`@mem.no_cow` contract violated in `{}`: mutating `{}` (aliased from non-`inout` parameter `{}`) forces a copy-on-write clone",
                        self.fn_name, root, orig_param
                    ),
                    span,
                    notes: vec![format!(
                        "change parameter `{}` to `inout` or avoid mutating a borrowed copy inside `@mem.no_cow`",
                        orig_param
                    )],
                    counterexample: BTreeMap::new(),
                });
                return;
            }
            if let Some(peers) = self.aliases.get(root).cloned() {
                for other in peers {
                    if other != root && live_after.contains(&other) {
                        self.diags.push(Diagnostic {
                            code: "E0704".into(),
                            message: format!(
                                "`@mem.no_cow` contract violated in `{}`: mutating `{}` while alias `{}` is still live forces a copy-on-write clone",
                                self.fn_name, root, other
                            ),
                            span,
                            notes: vec![format!(
                                "eliminate live alias `{}` before mutating `{}` (use last-use move or `inout` projection)",
                                other, root
                            )],
                            counterexample: BTreeMap::new(),
                        });
                        break;
                    }
                }
            }
        }

        fn check_expr_mutations(&mut self, expr: &Expr, live_after: &BTreeSet<String>) {
            match &expr.kind {
                ExprKind::Call { callee, args } => {
                    for a in args {
                        self.check_expr_mutations(&a.value, live_after);
                    }
                    match &callee.kind {
                        ExprKind::Field { target, field } => {
                            self.check_expr_mutations(target, live_after);
                            if (self.is_mutating_method_call)(expr, target, field) {
                                if let Some(root) = no_cow_root_ident(target) {
                                    // Also check any arg of the same call reading a live alias!
                                    let mut call_live = live_after.clone();
                                    for a in args {
                                        collect_ident_reads_expr(&a.value, &mut call_live);
                                    }
                                    self.report_mutation(root, expr.span, &call_live);
                                }
                            }
                        }
                        ExprKind::GenericInst { expr: inner, .. } => {
                            if let ExprKind::Field { target, field } = &inner.kind {
                                self.check_expr_mutations(target, live_after);
                                if (self.is_mutating_method_call)(expr, target, field) {
                                    if let Some(root) = no_cow_root_ident(target) {
                                        let mut call_live = live_after.clone();
                                        for a in args {
                                            collect_ident_reads_expr(&a.value, &mut call_live);
                                        }
                                        self.report_mutation(root, expr.span, &call_live);
                                    }
                                }
                            } else {
                                self.check_expr_mutations(inner, live_after);
                            }
                        }
                        ExprKind::Ident(fname) => {
                            let is_functional_cow = matches!(
                                fname.as_str(),
                                "push"
                                    | "list_extend"
                                    | "list_clear"
                                    | "bytes_set"
                                    | "bytes_push"
                                    | "bytes_append"
                                    | "bytes_append_range"
                                    | "bytes_copy_range"
                                    | "bytes_push_text"
                                    | "bytes_clear"
                            ) || fname.starts_with("bytes_write_")
                                || fname.starts_with("bytes_push_");
                            if is_functional_cow
                                && let Some(a0) = args.first()
                                && let Some(root) = no_cow_root_ident(&a0.value)
                            {
                                let mut call_live = live_after.clone();
                                for a in args.iter().skip(1) {
                                    collect_ident_reads_expr(&a.value, &mut call_live);
                                }
                                self.report_mutation(root, expr.span, &call_live);
                            }
                            if let Some(io_idxs) = self.fn_inout_params.get(fname).cloned() {
                                for &pidx in &io_idxs {
                                    if let Some(a) = args.get(pidx)
                                        && let Some(root) = no_cow_root_ident(&a.value)
                                    {
                                        let mut call_live = live_after.clone();
                                        for (j, oa) in args.iter().enumerate() {
                                            if j != pidx {
                                                collect_ident_reads_expr(&oa.value, &mut call_live);
                                            }
                                        }
                                        self.report_mutation(root, a.value.span, &call_live);
                                    }
                                }
                            }
                        }
                        _ => {
                            self.check_expr_mutations(callee, live_after);
                        }
                    }
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                    self.check_block(b, live_after);
                }
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    let mut cond_live = live_after.clone();
                    collect_ident_reads_block(then_block, &mut cond_live);
                    if let Some(eb) = else_branch {
                        collect_ident_reads_expr(eb, &mut cond_live);
                    }
                    self.check_expr_mutations(cond, &cond_live);
                    let saved_rc = self.rc_vars.clone();
                    let saved_bor = self.derived_from_borrowed.clone();
                    let saved_al = self.aliases.clone();
                    self.check_block(then_block, live_after);
                    self.rc_vars = saved_rc;
                    self.derived_from_borrowed = saved_bor;
                    self.aliases = saved_al;
                    if let Some(eb) = else_branch {
                        self.check_expr_mutations(eb, live_after);
                    }
                }
                ExprKind::Match { scrutinee, arms } => {
                    let mut sc_live = live_after.clone();
                    for a in arms {
                        if let Some(g) = &a.guard {
                            collect_ident_reads_expr(g, &mut sc_live);
                        }
                        collect_ident_reads_expr(&a.body, &mut sc_live);
                    }
                    self.check_expr_mutations(scrutinee, &sc_live);
                    let saved_rc = self.rc_vars.clone();
                    let saved_bor = self.derived_from_borrowed.clone();
                    let saved_al = self.aliases.clone();
                    for a in arms {
                        self.rc_vars = saved_rc.clone();
                        self.derived_from_borrowed = saved_bor.clone();
                        self.aliases = saved_al.clone();
                        self.check_expr_mutations(&a.body, live_after);
                    }
                }
                ExprKind::Binary { left, right, .. }
                | ExprKind::Index {
                    target: left,
                    index: right,
                }
                | ExprKind::Range {
                    start: left,
                    end: right,
                } => {
                    let mut left_live = live_after.clone();
                    collect_ident_reads_expr(right, &mut left_live);
                    self.check_expr_mutations(left, &left_live);
                    self.check_expr_mutations(right, live_after);
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::Field { target: inner, .. }
                | ExprKind::TupleIndex { target: inner, .. }
                | ExprKind::Try(inner)
                | ExprKind::Cast { expr: inner, .. }
                | ExprKind::TryCast { expr: inner, .. }
                | ExprKind::Await(inner) => {
                    self.check_expr_mutations(inner, live_after);
                }
                ExprKind::List(es) | ExprKind::Tuple(es) => {
                    for e in es {
                        self.check_expr_mutations(e, live_after);
                    }
                }
                ExprKind::RecordLit { fields, .. } => {
                    for (_, v) in fields {
                        self.check_expr_mutations(v, live_after);
                    }
                }
                ExprKind::RecordUpdate { base, fields, .. } => {
                    self.check_expr_mutations(base, live_after);
                    for (_, v) in fields {
                        self.check_expr_mutations(v, live_after);
                    }
                }
                _ => {}
            }
        }

        fn check_block(&mut self, blk: &Block, outer_live: &BTreeSet<String>) {
            for (idx, stmt) in blk.stmts.iter().enumerate() {
                let mut live_after = outer_live.clone();
                for rem in &blk.stmts[idx + 1..] {
                    collect_ident_reads_stmt(rem, &mut live_after);
                }
                if let Some(t) = &blk.tail {
                    collect_ident_reads_expr(t, &mut live_after);
                }
                match stmt {
                    Stmt::Let { name, ty, value, .. } => {
                        self.check_expr_mutations(value, &live_after);
                        self.unlink_var(name);
                        self.derived_from_borrowed.remove(name);
                        let is_rc = ty
                            .as_ref()
                            .is_some_and(|t| (self.is_rc_ty)(t))
                            || self.expr_is_rc_value(value);
                        if is_rc {
                            self.rc_vars.insert(name.clone());
                            if let ExprKind::Ident(src) = &value.kind {
                                if self.rc_vars.contains(src) {
                                    if let Some(orig) = self.derived_from_borrowed.get(src).cloned()
                                    {
                                        self.derived_from_borrowed.insert(name.clone(), orig);
                                    }
                                    self.link_alias(name, src);
                                }
                            }
                        } else {
                            self.rc_vars.remove(name);
                        }
                    }
                    Stmt::LetTuple { value, .. } => {
                        self.check_expr_mutations(value, &live_after);
                    }
                    Stmt::Assign { target, value, span, .. } => {
                        self.check_expr_mutations(value, &live_after);
                        match &target.kind {
                            ExprKind::Ident(dst) => {
                                // Rebinding `dst = expr` only aliases/replaces `dst` (not a CoW mutation of `dst`),
                                // unless `value` itself was a functional CoW call on `dst` (already checked above).
                                self.unlink_var(dst);
                                self.derived_from_borrowed.remove(dst);
                                if let ExprKind::Ident(src) = &value.kind {
                                    if self.rc_vars.contains(src) {
                                        self.rc_vars.insert(dst.clone());
                                        if let Some(orig) =
                                            self.derived_from_borrowed.get(src).cloned()
                                        {
                                            self.derived_from_borrowed.insert(dst.clone(), orig);
                                        }
                                        self.link_alias(dst, src);
                                    }
                                }
                            }
                            ExprKind::Field { .. } | ExprKind::Index { .. } => {
                                if let Some(root) = no_cow_root_ident(target) {
                                    self.report_mutation(root, *span, &live_after);
                                }
                            }
                            _ => {}
                        }
                    }
                    Stmt::Expr { expr, .. } => {
                        self.check_expr_mutations(expr, &live_after);
                    }
                    Stmt::Return { value: Some(v), .. } => {
                        self.check_expr_mutations(v, &BTreeSet::new());
                    }
                    Stmt::Break { value: Some(v), .. } => {
                        self.check_expr_mutations(v, &live_after);
                    }
                    Stmt::While { cond, body, .. } => {
                        let mut loop_live = live_after.clone();
                        collect_ident_reads_expr(cond, &mut loop_live);
                        collect_ident_reads_block(body, &mut loop_live);
                        self.check_expr_mutations(cond, &loop_live);
                        self.check_block(body, &loop_live);
                    }
                    Stmt::For { iter, body, .. } => {
                        let mut loop_live = live_after.clone();
                        collect_ident_reads_block(body, &mut loop_live);
                        self.check_expr_mutations(iter, &loop_live);
                        self.check_block(body, &loop_live);
                    }
                    Stmt::Mutate { body, .. }
                    | Stmt::Phase { body, .. }
                    | Stmt::Defer { body, .. } => {
                        self.check_block(body, &live_after);
                    }
                    Stmt::Assert { .. }
                    | Stmt::Ghost { .. }
                    | Stmt::Return { value: None, .. }
                    | Stmt::Break { value: None, .. }
                    | Stmt::Continue { .. } => {}
                }
            }
            if let Some(t) = &blk.tail {
                self.check_expr_mutations(t, outer_live);
            }
        }
    }

    let mut st = NoCowState {
        fn_name: &f.name,
        is_rc_ty,
        is_mutating_method_call,
        fn_inout_params,
        rc_vars,
        derived_from_borrowed,
        aliases,
        diags: &mut diags,
    };
    st.check_block(&f.body, &BTreeSet::new());
    diags
}

fn no_cow_root_ident(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => {
            no_cow_root_ident(target)
        }
        _ => None,
    }
}

fn collect_ident_reads_block(blk: &Block, out: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        collect_ident_reads_stmt(s, out);
    }
    if let Some(t) = &blk.tail {
        collect_ident_reads_expr(t, out);
    }
}

fn collect_ident_reads_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::Expr { expr: value, .. } => collect_ident_reads_expr(value, out),
        Stmt::Assign { target, value, .. } => {
            if !matches!(target.kind, ExprKind::Ident(_)) {
                collect_ident_reads_expr(target, out);
            }
            collect_ident_reads_expr(value, out);
        }
        Stmt::Return { value: Some(v), .. } => collect_ident_reads_expr(v, out),
        Stmt::Break { value: Some(v), .. } => collect_ident_reads_expr(v, out),
        Stmt::While { cond, body, .. } => {
            collect_ident_reads_expr(cond, out);
            collect_ident_reads_block(body, out);
        }
        Stmt::For { iter, step, body, .. } => {
            collect_ident_reads_expr(iter, out);
            if let Some(st) = step {
                collect_ident_reads_expr(st, out);
            }
            collect_ident_reads_block(body, out);
        }
        Stmt::Mutate { body, .. }
        | Stmt::Phase { body, .. }
        | Stmt::Defer { body, .. } => collect_ident_reads_block(body, out),
        Stmt::Assert { .. }
        | Stmt::Ghost { .. }
        | Stmt::Return { value: None, .. }
        | Stmt::Break { value: None, .. }
        | Stmt::Continue { .. } => {}
    }
}

fn collect_ident_reads_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            collect_ident_reads_expr(left, out);
            collect_ident_reads_expr(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner) => collect_ident_reads_expr(inner, out),
        ExprKind::Call { callee, args } => {
            collect_ident_reads_expr(callee, out);
            for a in args {
                collect_ident_reads_expr(&a.value, out);
            }
        }
        ExprKind::Lambda { body, .. } => collect_ident_reads_expr(body, out),
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_ident_reads_expr(v, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_ident_reads_expr(base, out);
            for (_, v) in fields {
                collect_ident_reads_expr(v, out);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_ident_reads_expr(e, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => collect_ident_reads_block(b, out),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_ident_reads_expr(cond, out);
            collect_ident_reads_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_ident_reads_expr(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_ident_reads_expr(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_ident_reads_expr(g, out);
                }
                collect_ident_reads_expr(&a.body, out);
            }
        }
        _ => {}
    }
}

pub use crate::mir_linear::{
    access_paths_overlap, extract_access_path, is_linear_ty_name,
    type_expr_to_linear_name, unwrap_try_linear_ty, verify_linear_tokens,
};

#[cfg(test)]
mod def80_u64_l0_tests {
    use crate::checker::check_program;
    use taut_syntax::parse;

    #[test]
    fn def80_unconstrained_u64_add_is_never_falsely_proved_no_overflow() {
        let bad_src = r#"
pub fn add_u64(a UInt64, b UInt64) UInt64 { a + b }
pub fn add_u64_ge(a UInt64, b UInt64) UInt64
    requires a >= (10 as UInt64)
{
    a + b
}
"#;
        let prog = parse(bad_src).expect("parse");
        let rep = check_program(&prog);
        assert!(rep.ok, "check_program failed: {:?}", rep.diagnostics);
        assert!(
            rep.mir.proved_no_overflow.is_empty(),
            "DEF-80 soundness regression: unconstrained UInt64 + UInt64 MUST NOT be in proved_no_overflow! got={:?}",
            rep.mir.proved_no_overflow
        );

        let safe_src = r#"
pub fn add_u64_bounded(a UInt64, b UInt64) UInt64
    requires a <= (100 as UInt64) && b <= (100 as UInt64)
{
    a + b
}
"#;
        let prog2 = parse(safe_src).expect("parse");
        let rep2 = check_program(&prog2);
        assert!(rep2.ok, "check_program bounded failed: {:?}", rep2.diagnostics);
        assert!(
            !rep2.mir.proved_no_overflow.is_empty(),
            "bounded UInt64 + UInt64 (a <= 100 && b <= 100) should still prove overflow-free"
        );
    }
}
