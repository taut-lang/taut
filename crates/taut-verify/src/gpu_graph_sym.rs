//! Symbolic GPU thread/workgroup index algebra and barrier/write safety helpers.

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum GpuCoord {
    GlobalX,
    GlobalY,
    GlobalZ,
    LocalX,
    LocalY,
    LocalZ,
    GroupX,
    GroupY,
    GroupZ,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SymIdx {
    Const(i64),
    Coord(GpuCoord),
    Var(usize, String),
    Add(Box<SymIdx>, Box<SymIdx>),
    Sub(Box<SymIdx>, Box<SymIdx>),
    Mul(Box<SymIdx>, Box<SymIdx>),
    Div(Box<SymIdx>, Box<SymIdx>),
    Mod(Box<SymIdx>, Box<SymIdx>),
    Bit(BinOp, Box<SymIdx>, Box<SymIdx>),
    Neg(Box<SymIdx>),
    Cast(String, Box<SymIdx>),
    /// Non-algebraic expression (e.g. function call / load) retaining coordinate provenance.
    Opaque { has_global: bool, has_local: bool },
}

pub(crate) fn gpu_coord_of_builtin(fname: &str) -> Option<GpuCoord> {
    match fname {
        "gpu_global_id_x" => Some(GpuCoord::GlobalX),
        "gpu_global_id_y" => Some(GpuCoord::GlobalY),
        "gpu_global_id_z" => Some(GpuCoord::GlobalZ),
        "gpu_local_id_x" => Some(GpuCoord::LocalX),
        "gpu_local_id_y" => Some(GpuCoord::LocalY),
        "gpu_local_id_z" => Some(GpuCoord::LocalZ),
        "gpu_group_id_x" => Some(GpuCoord::GroupX),
        "gpu_group_id_y" => Some(GpuCoord::GroupY),
        "gpu_group_id_z" => Some(GpuCoord::GroupZ),
        "gpu_lane_id" | "gpu_simdgroup_id" => Some(GpuCoord::LocalX),
        _ => None,
    }
}

pub(crate) fn sym_coord_presence(idx: &SymIdx) -> (bool, bool) {
    match idx {
        SymIdx::Const(_) | SymIdx::Var(_, _) => (false, false),
        SymIdx::Coord(c) => match c {
            GpuCoord::GlobalX
            | GpuCoord::GlobalY
            | GpuCoord::GlobalZ
            | GpuCoord::GroupX
            | GpuCoord::GroupY
            | GpuCoord::GroupZ => (true, false),
            GpuCoord::LocalX | GpuCoord::LocalY | GpuCoord::LocalZ => (false, true),
        },
        SymIdx::Add(a, b)
        | SymIdx::Sub(a, b)
        | SymIdx::Mul(a, b)
        | SymIdx::Div(a, b)
        | SymIdx::Mod(a, b)
        | SymIdx::Bit(_, a, b) => {
            let (ga, la) = sym_coord_presence(a);
            let (gb, lb) = sym_coord_presence(b);
            (ga || gb, la || lb)
        }
        SymIdx::Neg(a) | SymIdx::Cast(_, a) => sym_coord_presence(a),
        SymIdx::Opaque { has_global, has_local } => (*has_global, *has_local),
    }
}

pub(crate) fn sym_contains_opaque_or_var(idx: &SymIdx) -> bool {
    match idx {
        SymIdx::Const(_) | SymIdx::Coord(_) => false,
        SymIdx::Var(_, _) | SymIdx::Opaque { .. } | SymIdx::Cast(_, _) => true,
        SymIdx::Add(a, b)
        | SymIdx::Sub(a, b)
        | SymIdx::Mul(a, b)
        | SymIdx::Div(a, b)
        | SymIdx::Mod(a, b)
        | SymIdx::Bit(_, a, b) => {
            sym_contains_opaque_or_var(a) || sym_contains_opaque_or_var(b)
        }
        SymIdx::Neg(a) => sym_contains_opaque_or_var(a),
    }
}

pub(crate) fn simplify_sym_binop(op: BinOp, l: SymIdx, r: SymIdx) -> SymIdx {
    match op {
        BinOp::Add => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) => SymIdx::Const(a.wrapping_add(b)),
            (SymIdx::Const(0), x) | (x, SymIdx::Const(0)) => x,
            (a, b) => SymIdx::Add(Box::new(a), Box::new(b)),
        },
        BinOp::Sub => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) => SymIdx::Const(a.wrapping_sub(b)),
            (x, SymIdx::Const(0)) => x,
            (a, b) if a == b && !sym_contains_opaque_or_var(&a) => SymIdx::Const(0),
            (a, b) => SymIdx::Sub(Box::new(a), Box::new(b)),
        },
        BinOp::Mul => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) => SymIdx::Const(a.wrapping_mul(b)),
            (SymIdx::Const(0), _) | (_, SymIdx::Const(0)) => SymIdx::Const(0),
            (SymIdx::Const(1), x) | (x, SymIdx::Const(1)) => x,
            (a, b) => SymIdx::Mul(Box::new(a), Box::new(b)),
        },
        BinOp::Div => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) if b != 0 => SymIdx::Const(a.wrapping_div(b)),
            (SymIdx::Const(0), _) => SymIdx::Const(0),
            (x, SymIdx::Const(1)) => x,
            (a, b) => SymIdx::Div(Box::new(a), Box::new(b)),
        },
        BinOp::Mod => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) if b != 0 => SymIdx::Const(a.wrapping_rem(b)),
            (SymIdx::Const(0), _) | (_, SymIdx::Const(1)) => SymIdx::Const(0),
            (a, b) => SymIdx::Mod(Box::new(a), Box::new(b)),
        },
        BinOp::BitAnd => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) => SymIdx::Const(a & b),
            (SymIdx::Const(0), _) | (_, SymIdx::Const(0)) => SymIdx::Const(0),
            (a, b) => SymIdx::Bit(BinOp::BitAnd, Box::new(a), Box::new(b)),
        },
        BinOp::BitOr => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) => SymIdx::Const(a | b),
            (SymIdx::Const(0), x) | (x, SymIdx::Const(0)) => x,
            (a, b) => SymIdx::Bit(BinOp::BitOr, Box::new(a), Box::new(b)),
        },
        BinOp::BitXor => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) => SymIdx::Const(a ^ b),
            (a, b) if a == b && !sym_contains_opaque_or_var(&a) => SymIdx::Const(0),
            (SymIdx::Const(0), x) | (x, SymIdx::Const(0)) => x,
            (a, b) => SymIdx::Bit(BinOp::BitXor, Box::new(a), Box::new(b)),
        },
        BinOp::Shl => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) if (0..64).contains(&b) => {
                SymIdx::Const(a.wrapping_shl(b as u32))
            }
            (x, SymIdx::Const(0)) => x,
            (SymIdx::Const(0), _) => SymIdx::Const(0),
            (a, b) => SymIdx::Bit(BinOp::Shl, Box::new(a), Box::new(b)),
        },
        BinOp::Shr => match (l, r) {
            (SymIdx::Const(a), SymIdx::Const(b)) if (0..64).contains(&b) => {
                SymIdx::Const(a.wrapping_shr(b as u32))
            }
            (x, SymIdx::Const(0)) => x,
            (SymIdx::Const(0), _) => SymIdx::Const(0),
            (a, b) => SymIdx::Bit(BinOp::Shr, Box::new(a), Box::new(b)),
        },
        _ => {
            let (gl, ll) = sym_coord_presence(&l);
            let (gr, lr) = sym_coord_presence(&r);
            SymIdx::Opaque {
                has_global: gl || gr,
                has_local: ll || lr,
            }
        }
    }
}

pub(crate) fn assign_op_to_binop(op: AssignOp) -> BinOp {
    match op {
        AssignOp::AddSet => BinOp::Add,
        AssignOp::SubSet => BinOp::Sub,
        AssignOp::MulSet => BinOp::Mul,
        AssignOp::DivSet => BinOp::Div,
        AssignOp::BitAndSet => BinOp::BitAnd,
        AssignOp::BitOrSet => BinOp::BitOr,
        AssignOp::BitXorSet => BinOp::BitXor,
        AssignOp::ShlSet => BinOp::Shl,
        AssignOp::ShrSet => BinOp::Shr,
        AssignOp::Set => unreachable!(),
    }
}

/// Returns `true` when an index expression's core (after peeling additive/multiplicative constants)
/// is a collapsing projection (`i % k`, `i / k`, `i & mask`, `i >> k`, `i | mask`) over thread coords.
pub(crate) fn is_collapsing_projection(idx: &SymIdx) -> bool {
    let mut cur = idx;
    loop {
        match cur {
            SymIdx::Add(a, b) | SymIdx::Sub(a, b) | SymIdx::Mul(a, b) => {
                let (ga, la) = sym_coord_presence(a);
                let (gb, lb) = sym_coord_presence(b);
                if !ga && !la {
                    cur = b;
                } else if !gb && !lb {
                    cur = a;
                } else {
                    return false;
                }
            }
            SymIdx::Neg(inner) | SymIdx::Cast(_, inner) => cur = inner,
            SymIdx::Mod(lhs, _)
            | SymIdx::Div(lhs, _)
            | SymIdx::Bit(BinOp::BitAnd | BinOp::Shr | BinOp::BitOr, lhs, _) => {
                let (g, l) = sym_coord_presence(lhs);
                return g || l;
            }
            _ => return false,
        }
    }
}

/// Splits a symbolic index into `(base, constant_offset)` by peeling outer `+ Const` / `- Const`.
pub(crate) fn split_base_const_offset(idx: &SymIdx) -> (SymIdx, i64) {
    match idx {
        SymIdx::Add(a, b) => match (a.as_ref(), b.as_ref()) {
            (SymIdx::Const(c), other) | (other, SymIdx::Const(c)) => {
                let (base, off) = split_base_const_offset(other);
                (base, off.wrapping_add(*c))
            }
            _ => (idx.clone(), 0),
        },
        SymIdx::Sub(a, b) => {
            if let SymIdx::Const(c) = b.as_ref() {
                let (base, off) = split_base_const_offset(a);
                (base, off.wrapping_sub(*c))
            } else {
                (idx.clone(), 0)
            }
        }
        _ => (idx.clone(), 0),
    }
}

/// Checks whether a base index expression varies with unit stride (stride 1) in a global thread
/// coordinate, so shifting it by a nonzero constant offset `c` (e.g. `out[i]` vs `out[i + 1]`)
/// collides between adjacent threads (`t` and `t + c`).
pub(crate) fn is_unit_stride_global_base(idx: &SymIdx) -> bool {
    match idx {
        SymIdx::Coord(GpuCoord::GlobalX | GpuCoord::GlobalY | GpuCoord::GlobalZ) => true,
        SymIdx::Add(a, b) | SymIdx::Sub(a, b) => {
            // E.g. `row * cols + col` or `base + gid_x` — only when one additive term itself has
            // unit stride in a global coord (not `2 * pair` or `i * 2`).
            is_unit_stride_global_base(a) || is_unit_stride_global_base(b)
        }
        _ => false,
    }
}

pub(crate) fn is_known_safe_kernel_builtin(fname: &str) -> bool {
    matches!(
        fname,
        "gpu_global_id_x"
            | "gpu_global_id_y"
            | "gpu_global_id_z"
            | "gpu_local_id_x"
            | "gpu_local_id_y"
            | "gpu_local_id_z"
            | "gpu_group_id_x"
            | "gpu_group_id_y"
            | "gpu_group_id_z"
            | "gpu_lane_id"
            | "gpu_simdgroup_id"
            | "gpu_simd_sum"
            | "gpu_simd_max"
            | "gpu_u16_bits_to_f32"
            | "gpu_u16_bits_to_f16"
            | "gpu_u8_to_i8_f32"
            | "gpu_fma"
            | "gpu_mma_zero"
            | "gpu_mma_load_a"
            | "gpu_mma_load_b"
            | "gpu_mma_load_c"
            | "gpu_mma_mad"
            | "gpu_mma_store_sh"
            | "gpu_barrier"
            | "gpu_simd_barrier"
            | "gpu_shared_f32"
            | "gpu_shared_f16"
            | "gpu_shared_i32"
            | "gpu_shared_u32"
            | "gpu_exp"
            | "gpu_sqrt"
            | "gpu_rsqrt"
            | "gpu_cos"
            | "gpu_sin"
            | "gpu_pow"
            | "gpu_tanh"
            | "gpu_target_has_subgroups"
            | "gpu_target_has_f16"
            | "gpu_target_is_wgsl"
            | "len"
            | "int_to_float"
            | "float_to_int"
            | "clz"
            | "ctz"
            | "popcnt"
            | "bswap16"
            | "bswap32"
            | "bswap64"
            | "rotl64"
            | "rotr64"
            | "wrapping_add"
            | "wrapping_sub"
            | "wrapping_mul"
            | "saturating_add"
            | "saturating_sub"
            | "saturating_mul"
            | "float_is_nan"
            | "is_finite"
            | "float_bits"
            | "f32_from_bits"
            | "f32_to_bits"
            | "f64_from_bits"
            | "f64_to_bits"
    )
}

pub(crate) fn root_ident_of_lvalue(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, .. }
        | ExprKind::Index { target, .. }
        | ExprKind::TupleIndex { target, .. } => root_ident_of_lvalue(target),
        _ => None,
    }
}

/// Collects the lexical `VarId`s of outer bindings (present in `outer_env`) that are mutated via
/// assignment inside `blk`, respecting inner `let` / `let (...)` / `for` / `match` shadowing.
pub(crate) fn collect_mutated_outer_var_ids_in_block(
    blk: &Block,
    outer_env: &BTreeMap<String, usize>,
    out: &mut BTreeSet<usize>,
) {
    let mut env = outer_env.clone();
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Assign { target, value, .. } => {
                if let Some(root) = root_ident_of_lvalue(target) {
                    if let Some(&id) = env.get(&root) {
                        out.insert(id);
                    }
                }
                collect_mutated_outer_var_ids_in_expr(value, &env, out);
            }
            Stmt::Let { name, value, .. } => {
                collect_mutated_outer_var_ids_in_expr(value, &env, out);
                // Shadowing `let` introduces a new inner binding; subsequent assigns to `name`
                // inside this block cannot mutate the outer binding.
                env.remove(name);
            }
            Stmt::LetTuple { names, value, .. } => {
                collect_mutated_outer_var_ids_in_expr(value, &env, out);
                for n in names {
                    env.remove(n);
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                collect_mutated_outer_var_ids_in_expr(value, &env, out);
                for (_, bname, _) in fields {
                    env.remove(bname);
                }
            }
            Stmt::While { cond, body, .. } => {
                collect_mutated_outer_var_ids_in_expr(cond, &env, out);
                collect_mutated_outer_var_ids_in_block(body, &env, out);
            }
            Stmt::For { binding, iter, body, .. } => {
                collect_mutated_outer_var_ids_in_expr(iter, &env, out);
                let mut inner_env = env.clone();
                match binding {
                    ForBinding::Ident(s) => {
                        inner_env.remove(s);
                    }
                    ForBinding::Tuple(vs) => {
                        for s in vs {
                            inner_env.remove(s);
                        }
                    }
                }
                collect_mutated_outer_var_ids_in_block(body, &inner_env, out);
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                collect_mutated_outer_var_ids_in_block(body, &env, out);
            }
            Stmt::Expr { expr, .. } => collect_mutated_outer_var_ids_in_expr(expr, &env, out),
            Stmt::Return { value: Some(e), .. } => {
                collect_mutated_outer_var_ids_in_expr(e, &env, out);
            }
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_mutated_outer_var_ids_in_expr(tail, &env, out);
    }
}

pub(crate) fn collect_mutated_outer_var_ids_in_expr(
    expr: &Expr,
    outer_env: &BTreeMap<String, usize>,
    out: &mut BTreeSet<usize>,
) {
    match &expr.kind {
        ExprKind::If { cond, then_block, else_branch } => {
            collect_mutated_outer_var_ids_in_expr(cond, outer_env, out);
            collect_mutated_outer_var_ids_in_block(then_block, outer_env, out);
            if let Some(eb) = else_branch {
                collect_mutated_outer_var_ids_in_expr(eb, outer_env, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_mutated_outer_var_ids_in_expr(scrutinee, outer_env, out);
            for a in arms {
                let mut arm_env = outer_env.clone();
                let mut pat_names = Vec::new();
                for p in &a.patterns {
                    collect_pattern_bindings(p, &mut pat_names);
                }
                for n in &pat_names {
                    arm_env.remove(n);
                }
                if let Some(g) = &a.guard {
                    collect_mutated_outer_var_ids_in_expr(g, &arm_env, out);
                }
                collect_mutated_outer_var_ids_in_expr(&a.body, &arm_env, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_mutated_outer_var_ids_in_block(b, outer_env, out);
        }
        ExprKind::Call { callee, args } => {
            collect_mutated_outer_var_ids_in_expr(callee, outer_env, out);
            for a in args {
                collect_mutated_outer_var_ids_in_expr(&a.value, outer_env, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_mutated_outer_var_ids_in_expr(left, outer_env, out);
            collect_mutated_outer_var_ids_in_expr(right, outer_env, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Field { target: inner, .. } => {
            collect_mutated_outer_var_ids_in_expr(inner, outer_env, out);
        }
        ExprKind::Index { target, index } => {
            collect_mutated_outer_var_ids_in_expr(target, outer_env, out);
            collect_mutated_outer_var_ids_in_expr(index, outer_env, out);
        }
        _ => {}
    }
}

pub(crate) fn collect_pattern_bindings(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s, _) => out.push(s.clone()),
        Pattern::Variant { binding: Some(b), .. } => out.push(b.clone()),
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pattern_bindings(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_bindings(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                out.push(name.clone());
            }
            collect_pattern_bindings(pat, out);
        }
        _ => {}
    }
}

// Tuple literals can be lowered component by component without a shader tuple ABI.
pub(crate) fn shader_pattern_supported(pattern: &Pattern, value: &Expr, alternatives: bool) -> bool {
    match (pattern, &value.kind) {
        (Pattern::Wildcard(_), _) => true,
        (Pattern::Tuple(ps, _), ExprKind::Tuple(xs)) => ps.len() == xs.len()
            && ps.iter().zip(xs).all(|(p, x)| shader_pattern_supported(p, x, alternatives)),
        (_, ExprKind::Tuple(_)) => false,
        (Pattern::Ident(_, _), _) => !alternatives,
        (Pattern::Bind { pat: inner, .. }, _) => !alternatives && shader_pattern_supported(inner, value, alternatives),
        (Pattern::Int(_, _) | Pattern::Range { .. } | Pattern::Bool(_, _), _) => true,
        _ => false,
    }
}

pub(crate) fn is_unit_stride_local_base(idx: &SymIdx) -> bool {
    match idx {
        SymIdx::Coord(GpuCoord::LocalX | GpuCoord::LocalY | GpuCoord::LocalZ) => true,
        SymIdx::Add(a, b) | SymIdx::Sub(a, b) => {
            is_unit_stride_local_base(a) || is_unit_stride_local_base(b)
        }
        _ => false,
    }
}

pub(crate) fn is_gpu_shared_alloc_builtin(fname: &str) -> bool {
    matches!(
        fname,
        "gpu_shared_f32" | "gpu_shared_f16" | "gpu_shared_i32" | "gpu_shared_u32"
    )
}

pub(crate) fn peel_cast(idx: &SymIdx) -> &SymIdx {
    let mut cur = idx;
    while let SymIdx::Cast(_, inner) = cur {
        cur = inner;
    }
    cur
}

/// Returns `true` when `read_idx` is provably disjoint from `write_idx` under an active
/// tree-reduction guard:
/// 1. Full-workgroup guard: `write_idx < step` with `read_idx == write_idx + step`
///    (writers access `[0, step)`, reads access `[step, 2*step)`).
/// 2. Sub-workgroup lane guard: `(write_idx & mask) < s` (or `write_idx % m < s`) with
///    `read_idx == write_idx + s` and `0 < s && 2 * s <= lane_group_size`
///    (e.g., `lane = tid & 15; if lane < 8 { sh[tid] = sh[tid] + sh[tid + 8] }`).
pub(crate) fn is_tree_reduce_disjoint(
    write_idx: &SymIdx,
    read_idx: &SymIdx,
    upper_bounds: &[(SymIdx, SymIdx)],
) -> bool {
    if let SymIdx::Add(a, b) = peel_cast(read_idx) {
        let w = peel_cast(write_idx);
        let pa = peel_cast(a);
        let pb = peel_cast(b);
        let step = if pa == w {
            pb
        } else if pb == w {
            pa
        } else {
            return false;
        };
        // 3. Bit-masked / modulo-bounded write index `w = x & mask` (in `[0, mask]`) or `x % m`
        //    vs shifted read `w + c` with `c > mask` (or `c >= m`) — ranges `[0, mask]` and
        //    `[c, c + mask]` are strictly disjoint across all threads!
        if let SymIdx::Const(c) = step
            && *c > 0
        {
            match w {
                SymIdx::Bit(BinOp::BitAnd, _, mask) => {
                    if let SymIdx::Const(m) = peel_cast(mask)
                        && *m >= 0
                        && *c > *m
                    {
                        return true;
                    }
                }
                SymIdx::Mod(_, modulus) => {
                    if let SymIdx::Const(m) = peel_cast(modulus)
                        && *m > 0
                        && *c >= *m
                    {
                        return true;
                    }
                }
                _ => {}
            }
        }
        for (lhs, bound) in upper_bounds {
            let pl = peel_cast(lhs);
            let pbound = peel_cast(bound);
            if pl == w && step == pbound {
                return true;
            }
            if let (SymIdx::Const(s), SymIdx::Const(bs)) = (step, pbound)
                && *s > 0
                && *s == *bs
            {
                match pl {
                    SymIdx::Bit(BinOp::BitAnd, inner, mask) => {
                        if peel_cast(inner) == w
                            && let SymIdx::Const(m) = peel_cast(mask)
                            && *m > 0
                            && (*m & (*m + 1)) == 0
                            && s.saturating_mul(2) <= *m + 1
                        {
                            return true;
                        }
                    }
                    SymIdx::Mod(inner, modulus) => {
                        if peel_cast(inner) == w
                            && let SymIdx::Const(m) = peel_cast(modulus)
                            && *m > 0
                            && s.saturating_mul(2) <= *m
                        {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

/// Returns `true` if two branch paths are mutually exclusive (one took `then` and the other took
/// `else` of the same `if` statement).
pub(crate) fn branch_paths_mutually_exclusive(a: &[(usize, bool)], b: &[(usize, bool)]) -> bool {
    for &(id_a, side_a) in a {
        for &(id_b, side_b) in b {
            if id_a == id_b && side_a != side_b {
                return true;
            }
        }
    }
    false
}

/// Extracts explicit `workgroup_size = (wx, wy, wz)` from `@gpu.kernel(...)` attributes when present.
pub(crate) fn extract_kernel_workgroup_dims(f: &FnDecl) -> Option<(i64, i64, i64)> {
    for attr in &f.attrs {
        if attr.name == "gpu.kernel" {
            for arg in &attr.args {
                if arg.key.as_deref() == Some("workgroup_size") {
                    if let ExprKind::Tuple(es) = &arg.value.kind
                        && es.len() == 3
                        && let (ExprKind::Int(x), ExprKind::Int(y), ExprKind::Int(z)) =
                            (&es[0].kind, &es[1].kind, &es[2].kind)
                    {
                        return Some((*x, *y, *z));
                    }
                }
            }
        }
    }
    None
}

