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
            proved_nonzero_divs: self.proved_nonzero_divs.clone(),
            stack_promotable_vars: self.stack_promotable_vars.clone(),
            arena_verified_fns: self.arena_verified_fns.clone(),
            fip_verified_fns: self.fip_verified_fns.clone(),
            text_cmp_nodes: self.hir.text_cmp_nodes.clone(),
            infallible_casts: self.infallible_casts.clone(),
            wrapping_arith_nodes: self.hir.wrapping_arith_nodes.clone(),
            const_if_conds: self.hir.const_if_conds.clone(),
            try_error_conversions: self.hir.try_error_conversions.clone(),
            cast_conversions: self.hir.cast_conversions.clone(),
            comptime_type_props: self.hir.comptime_type_props.clone(),
            niche_types: self.hir.niche_types.clone(),
            type_pool: self.hir.type_pool.clone(),
            expr_type_ids: self.hir.expr_type_ids.clone(),
            drop_impls: self
                .hir
                .drop_impls
                .values()
                .filter(|d| d.type_params.is_empty())
                .cloned()
                .collect(),
            unchecked_overflow: false,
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
    let dom = sk
        .and_then(taut_prove::IntRangeDomain::from_scalar_kind)
        .unwrap_or(taut_prove::IntRangeDomain::I64);
    (dom.min, dom.max)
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
        if li == taut_prove::l0::Interval::FULL_I64 || li == taut_prove::l0::Interval::TOP {
            li = full_u64;
        }
        if ri == taut_prove::l0::Interval::FULL_I64 || ri == taut_prove::l0::Interval::TOP {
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

    // 2. Symbolic relational proof for signed/unsigned integer loop counters, record fields & slices
    //    (`a < b => a + 1 <= b <= ty_max`, `self.count < self.cap => self.count + 1 <= ty_max`,
    //     `0 <= x <= y => 0 <= y - x <= ty_max`, `x >= 0, 0 <= c <= i64::MAX => x - c in [-c, i64::MAX]`).
    let diff_key = |e: &Expr| -> Option<String> { taut_prove::l0::expr_var_name(e, None) };
    if matches!(target_sk, None | Some(ScalarKind::I64)) {
        match op {
            BinOp::Add => {
                // `v + c` where `c > 0`, `v >= ty_min` (so `v + c >= ty_min`), and there exists
                // an in-type bound `b` (`b.max <= ty_max`) with `v - b <= -c` (e.g. `a < b` and `c == 1`).
                let check_var_plus_const = |var_expr: &Expr, c_val: i128, v_min: i128| -> bool {
                    if c_val > 0 && v_min >= ty_min {
                        if let Some(v) = diff_key(var_expr) {
                            return env.diffs.iter().any(|((a, b), &d)| {
                                a == &v
                                    && d <= -c_val
                                    && env.get_int(b).interval.max <= ty_max
                            });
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
                        && li.max <= ty_max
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
    } else if target_sk.is_some_and(|sk| sk.is_unsigned()) {
        // Unsigned relational subtraction `y - x` where `x <= y` and `0 <= x, y <= ty_max` never underflows/overflows!
        if op == BinOp::Sub
            && let (Some(y), Some(x)) = (diff_key(left), diff_key(right))
            && li.min >= 0
            && ri.min >= 0
            && li.max <= ty_max
            && env.diff_path_upper_bound(&x, &y, 4).is_some_and(|(d, _)| d <= 0)
        {
            return true;
        }
    }

    // 3. S3 `grind` Farkas multi-variable linear overflow proof (e.g. `steps + rem <= n` => `steps + 1 <= ty_max`).
    if matches!(op, BinOp::Add | BinOp::Sub)
        && !env.linear_ineqs.is_empty()
        && ty_min >= i64::MIN as i128
        && ty_max <= i64::MAX as i128
    {
        let safe_lo = ty_min.max((i64::MIN as i128) / 2) as i64;
        let safe_hi = ty_max.min((i64::MAX as i128) / 2) as i64;
        let comb = Expr::new(
            ExprKind::Binary {
                op,
                left: Box::new(left.clone()),
                right: Box::new(right.clone()),
            },
            left.span,
        );
        let lo_e = Expr::new(ExprKind::Int(safe_lo), left.span);
        let hi_e = Expr::new(ExprKind::Int(safe_hi), left.span);
        if env.grind_prove_cmp_farkas(BinOp::Ge, &comb, &lo_e, None).is_some()
            && env.grind_prove_cmp_farkas(BinOp::Le, &comb, &hi_e, None).is_some()
        {
            return true;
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
           
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. } => {
                collect_alloc_locals_block(body, out);
            }
            _ => {}
        }
    }
}

fn mark_all_mentioned(expr: &Expr, cands: &BTreeSet<String>, escaped: &mut BTreeSet<String>) {
    struct MentionMarker<'a> {
        cands: &'a BTreeSet<String>,
        escaped: &'a mut BTreeSet<String>,
    }
    impl<'ast> AstVisitor<'ast> for MentionMarker<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_block(&mut self, blk: &'ast Block) {
            mark_escapes_block(blk, true, self.cands, self.escaped);
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            match &expr.kind {
                ExprKind::Ident(s) => {
                    if self.cands.contains(s) {
                        self.escaped.insert(s.clone());
                    }
                }
                ExprKind::Old(_)
                | ExprKind::Quantifier { .. }
                | ExprKind::Comptime(_)
                | ExprKind::ComptimeIf { .. }
                | ExprKind::ComptimeFor { .. }
                | ExprKind::MacroCall { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_)
                | ExprKind::MatchPred { .. }
                | ExprKind::RecordUpdate { .. } => {}
                _ => walk_expr(self, expr),
            }
        }
    }
    MentionMarker { cands, escaped }.visit_expr(expr);
}

fn mark_escapes_block(
    blk: &Block,
    tail_escapes: bool,
    cands: &BTreeSet<String>,
    escaped: &mut BTreeSet<String>,
) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => {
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
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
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
    FipVisitor {
        fn_name: &f.name,
        fip_fns,
        no_heap_fns,
        non_alloc_builtins,
        budget: &reusable_record_budget,
        used: BTreeMap::new(),
        diags: &mut diags,
    }
    .visit_block(&f.body);
    diags
}

struct FipVisitor<'a> {
    fn_name: &'a str,
    fip_fns: &'a BTreeSet<String>,
    no_heap_fns: &'a BTreeSet<String>,
    non_alloc_builtins: &'a BTreeSet<&'a str>,
    budget: &'a BTreeMap<String, usize>,
    used: BTreeMap<String, usize>,
    diags: &'a mut Vec<Diagnostic>,
}

impl FipVisitor<'_> {
    fn push_e0620(&mut self, span: Span, msg: String, note: String) {
        self.diags.push(Diagnostic {
            code: "E0620".into(),
            message: format!("`@mem.fip` contract violated in `{}`: {}", self.fn_name, msg),
            span,
            notes: vec![note],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }
}

impl<'ast> AstVisitor<'ast> for FipVisitor<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, body, .. } => {
                self.visit_expr(iter);
                self.visit_block(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            Stmt::Ghost { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::List(_) => self.push_e0620(
                expr.span,
                "fresh heap `List` allocation".into(),
                "`@mem.fip` functions must have zero net heap allocations; mutate an `inout` buffer or reuse an owned parameter".into(),
            ),
            ExprKind::RecordLit { name, fields, .. } => {
                for (_, v) in fields {
                    self.visit_expr(v);
                }
                let avail = self.budget.get(name).copied().unwrap_or(0);
                let cnt = self.used.entry(name.clone()).or_insert(0);
                *cnt += 1;
                if *cnt > avail {
                    let cur = *cnt;
                    self.push_e0620(
                        expr.span,
                        format!("constructing `{}` exceeds reusable parameter credit ({} > {})", name, cur, avail),
                        format!("pass an owned `{}` parameter to reuse its Perceus cell in place, or use `inout` mutation", name),
                    );
                }
            }
            ExprKind::Binary { op, .. } => {
                if *op == BinOp::Concat {
                    self.push_e0620(
                        expr.span,
                        "heap string concatenation `++`".into(),
                        "string concatenation allocates on the heap and violates `@mem.fip`".into(),
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Call { callee, args } => {
                for a in args {
                    self.visit_expr(&a.value);
                }
                if let ExprKind::Ident(cname) = &callee.kind
                    && !self.fip_fns.contains(cname)
                    && !self.no_heap_fns.contains(cname)
                    && !self.non_alloc_builtins.contains(cname.as_str())
                {
                    self.push_e0620(
                        expr.span,
                        format!("call to non-`@mem.fip` function `{}` may allocate", cname),
                        format!("annotate `{}` with `@mem.fip` or `@mem.no_heap`", cname),
                    );
                }
            }
            ExprKind::If { cond, then_block, else_branch } => {
                self.visit_expr(cond);
                // Independent branches share the same reuse credit snapshot!
                let snap = self.used.clone();
                self.visit_block(then_block);
                let u_then = std::mem::replace(&mut self.used, snap);
                if let Some(eb) = else_branch {
                    self.visit_expr(eb);
                }
                for (k, v) in u_then {
                    let entry = self.used.entry(k).or_insert(0);
                    *entry = (*entry).max(v);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                let snap = self.used.clone();
                let mut merged = snap.clone();
                for a in arms {
                    self.used = snap.clone();
                    if let Some(g) = &a.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&a.body);
                    for (k, v) in std::mem::take(&mut self.used) {
                        let entry = merged.entry(k).or_insert(0);
                        *entry = (*entry).max(v);
                    }
                }
                self.used = merged;
            }
            ExprKind::Unary { .. }
            | ExprKind::Field { .. }
            | ExprKind::TupleIndex { .. }
            | ExprKind::Try(_)
            | ExprKind::Cast { .. }
            | ExprKind::TryCast { .. }
            | ExprKind::Index { .. }
            | ExprKind::Block(_)
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_) => walk_expr(self, expr),
            _ => {}
        }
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
           
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. } => {
                collect_stack_candidates(body, non_escaping, scalar_only_records, candidates, disqualified);
            }
            _ => {}
        }
    }
}

fn check_stack_uses_block(blk: &Block, candidates: &BTreeSet<String>, disqualified: &mut BTreeSet<String>) {
    struct StackUseVisitor<'a> {
        candidates: &'a BTreeSet<String>,
        disqualified: &'a mut BTreeSet<String>,
        in_field_read: bool,
    }
    impl<'ast> AstVisitor<'ast> for StackUseVisitor<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_block(&mut self, blk: &'ast Block) {
            let prev = self.in_field_read;
            self.in_field_read = false;
            walk_block(self, blk);
            self.in_field_read = prev;
        }
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            match stmt {
                Stmt::While { cond, body, .. } => {
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { iter, body, .. } => {
                    self.visit_expr(iter);
                    self.visit_block(body);
                }
                Stmt::Assert { cond, .. } => self.visit_expr(cond),
                Stmt::Break { .. } | Stmt::Continue { .. } => {}
                _ => walk_stmt(self, stmt),
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            match &expr.kind {
                ExprKind::Ident(n) => {
                    if !self.in_field_read && self.candidates.contains(n) {
                        self.disqualified.insert(n.clone());
                    }
                }
                ExprKind::Field { target, .. } => {
                    let prev = self.in_field_read;
                    self.in_field_read = true;
                    self.visit_expr(target);
                    self.in_field_read = prev;
                }
                ExprKind::Call { callee, args } => {
                    let prev = self.in_field_read;
                    self.in_field_read = false;
                    // A method call `x.m(...)` or `x.m[T](...)` passes `x` as `self` / `inout self` to a callee;
                    // it is NOT a plain field read and MUST disqualify `x` from `rc = -2` stack promotion.
                    match &callee.kind {
                        ExprKind::Field { target, .. } => self.visit_expr(target),
                        ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                            ExprKind::Field { target, .. } => self.visit_expr(target),
                            _ => self.visit_expr(inner),
                        },
                        _ => self.visit_expr(callee),
                    }
                    for a in args {
                        self.visit_expr(&a.value);
                    }
                    self.in_field_read = prev;
                }
                ExprKind::Binary { .. }
                | ExprKind::Unary { .. }
                | ExprKind::TupleIndex { .. }
                | ExprKind::Try(_)
                | ExprKind::Cast { .. }
                | ExprKind::TryCast { .. }
                | ExprKind::Index { .. }
                | ExprKind::RecordLit { .. }
                | ExprKind::List(_)
                | ExprKind::Tuple(_)
                | ExprKind::If { .. }
                | ExprKind::Match { .. }
                | ExprKind::Block(_)
                | ExprKind::Unsafe(_)
                | ExprKind::Wrapping(_)
                | ExprKind::Lambda { .. } => {
                    let prev = self.in_field_read;
                    self.in_field_read = false;
                    walk_expr(self, expr);
                    self.in_field_read = prev;
                }
                _ => {}
            }
        }
    }
    StackUseVisitor { candidates, disqualified, in_field_read: false }.visit_block(blk);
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
                counterexample: BTreeMap::new(), counterexample_kind: None,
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
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }
    check_arena_escape_block(&f.body, &f.name, &mut diags);
    diags
}

fn check_arena_escape_block(blk: &Block, fn_name: &str, diags: &mut Vec<Diagnostic>) {
    struct ArenaEscapeVisitor<'a> {
        fn_name: &'a str,
        diags: &'a mut Vec<Diagnostic>,
    }
    impl<'ast> AstVisitor<'ast> for ArenaEscapeVisitor<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            match stmt {
                Stmt::While { cond, body, .. } => {
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { iter, body, .. } => {
                    self.visit_expr(iter);
                    self.visit_block(body);
                }
                Stmt::Assert { cond, .. } => self.visit_expr(cond),
                Stmt::Break { .. } | Stmt::Continue { .. } => {}
                _ => walk_stmt(self, stmt),
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            match &expr.kind {
                ExprKind::Call { callee, args } => {
                    if let ExprKind::Ident(c) = &callee.kind
                        && matches!(c.as_str(), "thread_spawn" | "channel_send" | "channel_try_send")
                    {
                        self.diags.push(Diagnostic {
                            code: "E0621".into(),
                            message: format!(
                                "`@mem.arena` contract violated in `{}`: `{}` may escape arena-allocated values across threads",
                                self.fn_name, c
                            ),
                            span: expr.span,
                            notes: vec!["do not spawn threads or send values on channels inside an `@mem.arena` scope".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    for a in args {
                        self.visit_expr(&a.value);
                    }
                }
                ExprKind::If { .. }
                | ExprKind::Block(_)
                | ExprKind::Unsafe(_)
                | ExprKind::Wrapping(_)
                | ExprKind::Binary { .. }
                | ExprKind::Unary { .. }
                | ExprKind::Field { .. }
                | ExprKind::Try(_) => walk_expr(self, expr),
                _ => {}
            }
        }
    }
    ArenaEscapeVisitor { fn_name, diags }.visit_block(blk);
}

/// Verifies that a `@verify.checkfree` function has ZERO unproved runtime checks:
/// - Every `xs[i]` index read/write must be in `proved_safe_indices`
/// - Every integer `+`, `-`, `*`, compound `+=`/`-=`/`*=`, unary `-`, and shift `<<`/`>>` (outside `wrapping { ... }`) must be in `proved_no_overflow`
/// - Every integer `/`, `%`, `/=` must be in BOTH `proved_nonzero_divs` and `proved_no_overflow` (`MIN / -1`)
/// - Every narrowing/sign-changing integer `as` cast (outside `wrapping { ... }`) and every `as?` cast must be in `infallible_casts`
/// Emits `E0622` for any operation requiring a runtime safety check.
#[allow(clippy::too_many_arguments)]
pub fn verify_checkfree_function(
    f: &FnDecl,
    proved_safe_indices: &ProofSet,
    proved_no_overflow: &ProofSet,
    proved_nonzero_divs: &ProofSet,
    infallible_casts: &ProofSet,
    unproved_narrow_casts: &[(NodeId, Span, String)],
    is_float_expr: &dyn Fn(&Expr) -> bool,
) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    CheckfreeVisitor {
        fn_name: &f.name,
        safe_idx: proved_safe_indices,
        no_ovf: proved_no_overflow,
        nz_div: proved_nonzero_divs,
        is_float: is_float_expr,
        in_wrapping: false,
        diags: &mut diags,
    }
    .visit_block(&f.body);
    for (cid, sp, dst_name) in unproved_narrow_casts {
        if !infallible_casts.contains_for(*cid, Some(&f.name)) {
            diags.push(Diagnostic {
                code: "E0622".into(),
                message: format!(
                    "`@verify.checkfree` contract violated in `{}`: narrowing/sign-changing cast `as {}` is not statically proved in-range",
                    f.name, dst_name
                ),
                span: *sp,
                notes: vec![
                    "bound or mask the source expression (e.g. `(v & 0xFF).as(UInt8)`), use `.as?(T)` for fallible conversion, or `.wrapping_as(T)` for explicit bit truncation".into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }
    diags
}

struct CheckfreeVisitor<'a> {
    fn_name: &'a str,
    safe_idx: &'a ProofSet,
    no_ovf: &'a ProofSet,
    nz_div: &'a ProofSet,
    is_float: &'a dyn Fn(&Expr) -> bool,
    in_wrapping: bool,
    diags: &'a mut Vec<Diagnostic>,
}

impl CheckfreeVisitor<'_> {
    fn push_e0622(&mut self, span: Span, msg: String, note: &str) {
        self.diags.push(Diagnostic {
            code: "E0622".into(),
            message: format!("`@verify.checkfree` contract violated in `{}`: {}", self.fn_name, msg),
            span,
            notes: vec![note.into()],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }
}

impl<'ast> AstVisitor<'ast> for CheckfreeVisitor<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Assign { id, target, op, value, span } => {
                self.visit_expr(target);
                self.visit_expr(value);
                let flt = (self.is_float)(target) || (self.is_float)(value);
                if !self.in_wrapping
                    && !flt
                    && matches!(op, AssignOp::AddSet | AssignOp::SubSet | AssignOp::MulSet)
                    && !self.no_ovf.contains_for(*id, Some(self.fn_name))
                {
                    self.push_e0622(
                        *span,
                        format!("compound assignment `{:?}` is not statically proved overflow-free", op),
                        "constrain operand ranges with `where` / `requires` / `invariant` or wrap in `wrapping { ... }`",
                    );
                }
                if !flt && matches!(op, AssignOp::DivSet) {
                    if !self.nz_div.contains_for(*id, Some(self.fn_name)) {
                        self.push_e0622(
                            *span,
                            "divisor in `/=` is not statically proved non-zero".into(),
                            "constrain divisor with `where self != 0`",
                        );
                    }
                    if !self.no_ovf.contains_for(*id, Some(self.fn_name)) {
                        self.push_e0622(
                            *span,
                            "signed `/=` is not statically proved free of `MIN / -1` overflow".into(),
                            "constrain dividend `> MIN` or divisor `!= -1`",
                        );
                    }
                }
                if !flt
                    && matches!(op, AssignOp::ShlSet | AssignOp::ShrSet)
                    && !self.no_ovf.contains_for(*id, Some(self.fn_name))
                {
                    self.push_e0622(
                        *span,
                        format!("compound shift `{:?}` count is not statically proved within bit width", op),
                        "constrain shift count to `0 <= shift < bit_width`",
                    );
                }
            }
            Stmt::Assert { cond, proof: None, .. } => self.visit_expr(cond),
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, body, .. } => {
                self.visit_expr(iter);
                self.visit_block(body);
            }
            Stmt::Assert { proof: Some(_), .. }
            | Stmt::Ghost { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => {}
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Index { .. } => {
                if !self.safe_idx.contains_for(expr.id, Some(self.fn_name)) {
                    self.push_e0622(
                        expr.span,
                        "unproved runtime bounds check on index access".into(),
                        "add a loop `invariant 0 <= i && i <= len(xs)` or `requires` bound so bounds check is statically elided",
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Binary { op, left, right } => {
                let flt = (self.is_float)(left) || (self.is_float)(right);
                if !self.in_wrapping
                    && !flt
                    && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                    && !self.no_ovf.contains_for(expr.id, Some(self.fn_name))
                {
                    self.push_e0622(
                        expr.span,
                        format!("integer `{:?}` is not statically proved overflow-free", op),
                        "constrain operand ranges with `where` / `requires` or use `wrapping { ... }` / `wrapping_add` / `wrapping_sub` / `wrapping_mul`",
                    );
                }
                if !flt && matches!(op, BinOp::Div | BinOp::Mod) {
                    if !self.nz_div.contains_for(expr.id, Some(self.fn_name)) {
                        self.push_e0622(
                            expr.span,
                            "divisor is not statically proved non-zero".into(),
                            "constrain divisor with `where self != 0`",
                        );
                    }
                    if !self.no_ovf.contains_for(expr.id, Some(self.fn_name)) {
                        self.push_e0622(
                            expr.span,
                            format!("signed `{:?}` is not statically proved free of `MIN / -1` overflow", op),
                            "constrain dividend `> MIN` or divisor `> 0` / `!= -1`",
                        );
                    }
                }
                if !flt
                    && matches!(op, BinOp::Shl | BinOp::Shr)
                    && !self.no_ovf.contains_for(expr.id, Some(self.fn_name))
                {
                    self.push_e0622(
                        expr.span,
                        format!("shift `{:?}` count is not statically proved within bit width", op),
                        "constrain shift count with `0 <= shift < bit_width`",
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Unary { op, expr: e } => {
                if *op == UnOp::Neg
                    && !self.in_wrapping
                    && !(self.is_float)(e)
                    && !self.no_ovf.contains_for(expr.id, Some(self.fn_name))
                {
                    self.push_e0622(
                        expr.span,
                        "unary integer negation `-x` is not statically proved overflow-free".into(),
                        "constrain operand `> MIN` (or `== 0` for unsigned) or wrap in `wrapping { ... }`",
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Wrapping(b) => {
                let prev = self.in_wrapping;
                self.in_wrapping = true;
                self.visit_block(b);
                self.in_wrapping = prev;
            }
            ExprKind::Old(_)
            | ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::Range { .. }
            | ExprKind::RecordUpdate { .. } => {}
            _ => walk_expr(self, expr),
        }
    }
}


pub use crate::mir_linear::{
    access_paths_overlap, extract_access_path, is_linear_ty_name,
    type_expr_to_linear_name, unwrap_try_linear_ty, verify_linear_tokens,
};
pub use crate::mir_nocow::verify_no_cow_contract;

#[cfg(test)]
mod def80_u64_l0_tests {
    use crate::checker::check_program;
    use taut_syntax::parse;

    #[test]
    fn def80_unconstrained_u64_add_is_never_falsely_proved_no_overflow() {
        let bad_src = r#"
pub fn add_u64(a UInt64, b UInt64) UInt64 { a + b }
pub fn add_u64_ge(a UInt64, b UInt64) UInt64
    requires a >= 10u64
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
    requires a <= 100u64 && b <= 100u64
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
