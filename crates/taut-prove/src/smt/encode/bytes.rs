//! SMT-LIB2 McCarthy byte-array encoding for `Bytes` endian read/write/length algebraic axioms.
//!
//! Encodes `bytes_read_u{16,32,64}_{le,be}`, `bytes_write_u{16,32,64}_{le,be}`, `bytes_len`,
//! `bytes_set`, and `bytes_filled` in Horner byte form over `(Array Int Int)` + exact `__len__*`
//! length tracking so Z3 discharges:
//! - Roundtrip: `read(write(b, off, x), off) == x & mask` (when `0 <= off && off + W <= len(b)`)
//! - Length preservation: `len(write(b, off, x)) == len(b)`
//! - Disjoint-offset frame preservation: `off2 + w2 <= off1 || off1 + w1 <= off2 => read(write(b, off1, x), off2) == read(b, off2)`

use super::*;

pub(in crate::smt) fn flatten_smt_field_path(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(v) => {
            let v_res = subst.get(v).map(|s| s.as_str()).unwrap_or(v.as_str());
            Some(v_res.replace('.', "__"))
        }
        ExprKind::Field { target, field } => {
            let parent = flatten_smt_field_path(target, subst)?;
            Some(format!("{}__{}", parent, field))
        }
        _ => None,
    }
}

pub(in crate::smt) fn parse_bytes_read_name(name: &str) -> Option<(usize, bool)> {
    match name {
        "read_u16_le" | "bytes_read_u16_le" => Some((2, true)),
        "read_u16_be" | "bytes_read_u16_be" => Some((2, false)),
        "read_u32_le" | "bytes_read_u32_le" => Some((4, true)),
        "read_u32_be" | "bytes_read_u32_be" => Some((4, false)),
        "read_u64_le" | "bytes_read_u64_le" => Some((8, true)),
        "read_u64_be" | "bytes_read_u64_be" => Some((8, false)),
        _ => None,
    }
}

pub(in crate::smt) fn parse_bytes_write_name(name: &str) -> Option<(usize, bool)> {
    match name {
        "write_u16_le" | "bytes_write_u16_le" => Some((2, true)),
        "write_u16_be" | "bytes_write_u16_be" => Some((2, false)),
        "write_u32_le" | "bytes_write_u32_le" => Some((4, true)),
        "write_u32_be" | "bytes_write_u32_be" => Some((4, false)),
        "write_u64_le" | "bytes_write_u64_le" => Some((8, true)),
        "write_u64_be" | "bytes_write_u64_be" => Some((8, false)),
        _ => None,
    }
}

pub(in crate::smt) fn parse_smt_bytes_read_helper(name: &str) -> Option<(usize, bool)> {
    match name {
        "__smt_bytes_read_u16_le" => Some((2, true)),
        "__smt_bytes_read_u16_be" => Some((2, false)),
        "__smt_bytes_read_u32_le" => Some((4, true)),
        "__smt_bytes_read_u32_be" => Some((4, false)),
        "__smt_bytes_read_u64_le" => Some((8, true)),
        "__smt_bytes_read_u64_be" => Some((8, false)),
        _ => None,
    }
}

pub(in crate::smt) fn parse_smt_bytes_write_helper(name: &str) -> Option<(usize, bool)> {
    match name {
        "__smt_bytes_write_u16_le" => Some((2, true)),
        "__smt_bytes_write_u16_be" => Some((2, false)),
        "__smt_bytes_write_u32_le" => Some((4, true)),
        "__smt_bytes_write_u32_be" => Some((4, false)),
        "__smt_bytes_write_u64_le" => Some((8, true)),
        "__smt_bytes_write_u64_be" => Some((8, false)),
        _ => None,
    }
}

pub(in crate::smt) fn parse_smt_bytes_push_helper(name: &str) -> Option<(usize, bool)> {
    match name {
        "__smt_bytes_push_u8" => Some((1, true)),
        "__smt_bytes_push_u16_le" => Some((2, true)),
        "__smt_bytes_push_u16_be" => Some((2, false)),
        "__smt_bytes_push_u32_le" => Some((4, true)),
        "__smt_bytes_push_u32_be" => Some((4, false)),
        "__smt_bytes_push_u64_le" => Some((8, true)),
        "__smt_bytes_push_u64_be" => Some((8, false)),
        _ => None,
    }
}

/// Returns `true` when `expr` is a functional `Bytes` constructor/write expression
/// (`bytes_write_u*`, `bytes_set`, or `bytes_filled`).
pub(in crate::smt) fn is_smt_bytes_value_call(expr: &Expr) -> bool {
    if let ExprKind::Call { callee, args } = &expr.kind
        && let ExprKind::Ident(fname) = &callee.kind
    {
        return (parse_bytes_write_name(fname).is_some() && args.len() == 3)
            || (fname == "bytes_set" && args.len() == 3)
            || (fname == "bytes_filled" && args.len() == 2);
    }
    false
}

/// Extracts an exact power-of-two modulus `2^k` (`k in 1..=64`) for a constant mask `2^k - 1`
/// in `x & mask`, covering plain literals (`0xffff`, `0xffffffff`, `0x7fffffffffffffff`) and
/// explicitly unsigned-cast literals (`0xffffu16`, `0xffffffffu32`, `0xffffffffffffffffu64`).
/// Returns `Some(0)` when the mask is literal `0`.
pub(in crate::smt) fn extract_smt_pow2_bitand_modulus(expr: &Expr) -> Option<u128> {
    let raw_u64 = match &expr.kind {
        ExprKind::Int(m) => {
            if *m == 0 {
                return Some(0);
            }
            if *m < 0 {
                // Signed `-1` is `x & -1 == x` (not unsigned mod 2^64 when x < 0), so fail closed!
                return None;
            }
            *m as u64
        }
        ExprKind::Cast { expr: inner, ty, .. } => {
            let ExprKind::Int(m) = inner.kind else {
                return None;
            };
            let TypeExpr::Named { name, args, .. } = ty else {
                return None;
            };
            if !args.is_empty() {
                return None;
            }
            let u = match name.as_str() {
                "UInt8" => (m as u8) as u64,
                "UInt16" => (m as u16) as u64,
                "UInt32" => (m as u32) as u64,
                "UInt64" | "USize" => m as u64,
                "Int" | "Int64" if m >= 0 => m as u64,
                _ => return None,
            };
            if u == 0 {
                return Some(0);
            }
            u
        }
        _ => return None,
    };
    let next = (raw_u64 as u128) + 1;
    if next.is_power_of_two() {
        Some(next)
    } else {
        None
    }
}

/// Encode `Bytes` endian read in Horner form (`b0 + 256*(b1 + 256*(...))`) so Z3 telescopes
/// chained Euclidean `div`/`mod` 256 writes in O(W) linear time (even for 8-byte `u64`).
pub(in crate::smt) fn encode_bytes_read_smt(
    arr_s: &str,
    len_s: &str,
    off_s: &str,
    width: usize,
    is_le: bool,
) -> String {
    let sel_at = |k: usize| -> String {
        if k == 0 {
            format!("(select {} __tn_boff)", arr_s)
        } else {
            format!("(select {} (+ __tn_boff {}))", arr_s, k)
        }
    };
    let horner = if is_le {
        let mut acc = sel_at(width - 1);
        for k in (0..width - 1).rev() {
            acc = format!("(+ {} (* 256 {}))", sel_at(k), acc);
        }
        acc
    } else {
        let mut acc = sel_at(0);
        for k in 1..width {
            acc = format!("(+ {} (* 256 {}))", sel_at(k), acc);
        }
        acc
    };
    format!(
        "(let ((__tn_boff {off})) (ite (and (>= __tn_boff 0) (<= (+ __tn_boff {w}) {len})) {horner} 0))",
        off = off_s,
        w = width,
        len = len_s,
        horner = horner
    )
}

/// Encode `W`-byte endian store chain using chained Euclidean `/ 256` & `mod 256` `let`-bindings.
pub(in crate::smt) fn encode_bytes_write_stores_smt(
    arr_s: &str,
    off_s: &str,
    val_s: &str,
    width: usize,
    is_le: bool,
) -> String {
    let mut prefix = format!("(let ((__tn_bw_v0 {}) (__tn_bw_off {})) ", val_s, off_s);
    let mut closes = 1usize;
    for k in 0..width {
        if k + 1 < width {
            prefix.push_str(&format!(
                "(let ((__tn_bw_b{k} (mod __tn_bw_v{k} 256)) (__tn_bw_v{n} (div __tn_bw_v{k} 256))) ",
                k = k,
                n = k + 1
            ));
        } else {
            prefix.push_str(&format!(
                "(let ((__tn_bw_b{k} (mod __tn_bw_v{k} 256))) ",
                k = k
            ));
        }
        closes += 1;
    }
    let mut store_chain = arr_s.to_string();
    for k in 0..width {
        let byte_off = if is_le { k } else { width - 1 - k };
        let idx = if byte_off == 0 {
            "__tn_bw_off".to_string()
        } else {
            format!("(+ __tn_bw_off {})", byte_off)
        };
        store_chain = format!("(store {} {} __tn_bw_b{})", store_chain, idx, k);
    }
    prefix.push_str(&store_chain);
    for _ in 0..closes {
        prefix.push(')');
    }
    prefix
}

pub(in crate::smt) fn encode_bytes_write_guarded_smt(
    arr_s: &str,
    len_s: &str,
    off_s: &str,
    val_s: &str,
    width: usize,
    is_le: bool,
) -> String {
    let stores = encode_bytes_write_stores_smt(arr_s, "__tn_bg_off", val_s, width, is_le);
    format!(
        "(let ((__tn_bg_off {off})) (ite (and (>= __tn_bg_off 0) (<= (+ __tn_bg_off {w}) {len})) {stores} {arr}))",
        off = off_s,
        w = width,
        len = len_s,
        stores = stores,
        arr = arr_s
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn encode_bytes_expr_arr_len(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<(String, String), String> {
    if let Some(flat) = flatten_smt_field_path(expr, subst) {
        let ak = format!("__arr__{}", flat);
        let lk = format!("__len__{}", flat);
        let arr_s = subst
            .get(&ak)
            .map(|r| smt_ident(r))
            .unwrap_or_else(|| smt_ident(&ak));
        let len_s = subst
            .get(&lk)
            .map(|r| smt_ident(r))
            .unwrap_or_else(|| smt_ident(&lk));
        return Ok((arr_s, len_s));
    }
    if let ExprKind::Call { callee, args } = &expr.kind
        && let ExprKind::Ident(fname) = &callee.kind
    {
        if let Some((width, is_le)) = parse_bytes_write_name(fname)
            && args.len() == 3
        {
            let (a_s, l_s) = encode_bytes_expr_arr_len(
                &args[0].value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
            )?;
            let off_s = encode_expr_with_float_env_and_aliases(
                &args[1].value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                None,
            )?;
            let val_s = encode_expr_with_float_env_and_aliases(
                &args[2].value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                None,
            )?;
            return Ok((
                encode_bytes_write_guarded_smt(&a_s, &l_s, &off_s, &val_s, width, is_le),
                l_s,
            ));
        }
        if fname == "bytes_set" && args.len() == 3 {
            let (a_s, l_s) = encode_bytes_expr_arr_len(
                &args[0].value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
            )?;
            let idx_s = encode_expr_with_float_env_and_aliases(
                &args[1].value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                None,
            )?;
            let val_s = encode_expr_with_float_env_and_aliases(
                &args[2].value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                None,
            )?;
            return Ok((
                encode_bytes_write_guarded_smt(&a_s, &l_s, &idx_s, &val_s, 1, true),
                l_s,
            ));
        }
        if fname == "bytes_filled" && args.len() == 2 {
            let n_s = encode_expr_with_float_env_and_aliases(
                &args[0].value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                None,
            )?;
            let fill_s = encode_expr_with_float_env_and_aliases(
                &args[1].value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                None,
            )?;
            return Ok((
                format!("((as const (Array Int Int)) (mod {} 256))", fill_s),
                format!("(ite (>= {} 0) {} 0)", n_s, n_s),
            ));
        }
    }
    Err("complex Bytes target in SMT".into())
}
