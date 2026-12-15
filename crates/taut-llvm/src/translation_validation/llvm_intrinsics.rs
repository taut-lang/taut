use super::llvm_eval::{
    check_unnamed_addr_cast, has_balanced_parens_outside_quotes, record_llvm_cast_flag_definedness,
};
use super::llvm_ir_parse::{
    LlvmMemState, RET_FLAG_HEAP_HANDLE, RET_FLAG_PTRTOINT_ANY, RET_FLAG_PTRTOINT_DERIVED,
    RET_FLAG_PTRTOINT_ORIG, RET_FLAG_UNNAMED_ADDR, TvLlvmFn, canon_llvm_global_sym,
    canon_llvm_local_sym, find_llvm_at_outside_quotes, find_matching_paren, join_taints,
    parse_llvm_operand, scan_llvm_at_symbol, scan_llvm_quoted_end, scan_llvm_token,
    split_top_level_commas,
};
use super::*;

pub(super) struct GlobalDeclHeader<'a> {
    pub(super) sym: String,
    pub(super) is_constant: bool,
    pub(super) is_unnamed_addr: bool,
    pub(super) is_nonnull_def: bool,
    pub(super) is_distinct_defined: bool,
    pub(super) after_storage: &'a str,
}

/// Returns `Some((is_nonzero_size, rest_after_type))` for a concrete LLVM value type prefix
/// (scalars, non-empty arrays, non-empty structs). Opaque/unknown/zero-sized types (`{}`,
/// `<{}>`, `[0 x ...]`, `%T`) return `false` for `is_nonzero_size` (fail closed!).
fn scan_llvm_sized_type(s: &str, depth: usize) -> Option<(bool, &str)> {
    if depth > 8 {
        return None;
    }
    let t = s.trim_start();
    if t.is_empty() {
        return None;
    }
    if let Some(after_open) = t.strip_prefix('[') {
        let x_pos = after_open.find(" x ")?;
        let count_s = after_open[..x_pos].trim();
        let count = count_s.parse::<u64>().ok()?;
        let (elem_nz, after_elem) = scan_llvm_sized_type(&after_open[x_pos + 3..], depth + 1)?;
        let rem = after_elem.trim_start().strip_prefix(']')?;
        return Some((count > 0 && elem_nz, rem));
    }
    let (is_packed, after_brace) = if let Some(r) = t.strip_prefix("<{") {
        (true, r)
    } else if let Some(r) = t.strip_prefix('{') {
        (false, r)
    } else {
        let end = t
            .find(|c: char| c.is_whitespace() || matches!(c, ',' | ')' | ']' | '}' | '>'))
            .unwrap_or(t.len());
        if end == 0 {
            return None;
        }
        let (tok, rem) = (&t[..end], &t[end..]);
        let nz = matches!(
            tok,
            "i1" | "i8" | "i16" | "i32" | "i64" | "i128" | "half" | "bfloat" | "float" | "double"
                | "fp128" | "ptr"
        ) || (tok.starts_with('i')
            && tok[1..].parse::<u32>().is_ok_and(|bits| bits > 0));
        return Some((nz, rem));
    };
    let close_pat = if is_packed { "}>" } else { "}" };
    let mut rem = after_brace.trim_start();
    if let Some(after_close) = rem.strip_prefix(close_pat) {
        return Some((false, after_close));
    }
    let mut any_nz = false;
    loop {
        let (fnz, next) = scan_llvm_sized_type(rem, depth + 1)?;
        any_nz |= fnz;
        let nt = next.trim_start();
        if let Some(after_comma) = nt.strip_prefix(',') {
            rem = after_comma.trim_start();
        } else if let Some(after_close) = nt.strip_prefix(close_pat) {
            return Some((any_nz, after_close));
        } else {
            return None;
        }
    }
}

/// Returns `true` iff `after_storage` begins with a concrete non-zero-sized LLVM type followed by
/// an explicit initializer (not an empty/zero-sized type `{}` / `[0 x ...]` or external declaration).
pub(super) fn is_definitely_nonzero_sized_llvm_global(after_storage: &str) -> bool {
    let Some((nz, rem)) = scan_llvm_sized_type(after_storage, 0) else {
        return false;
    };
    if !nz {
        return false;
    }
    let init = rem.trim_start();
    !init.is_empty() && !init.starts_with(',')
}

/// Grammar-aware LLVM module-level global declaration header parser.
/// Scans ONLY valid unquoted prefix specifiers before `constant` / `global` / `alias` / `ifunc`,
/// skipping balanced `(...)` arguments (e.g. `thread_local(localexec)`, `addrspace(1)`).
/// Classifies `is_nonnull_def` and `is_distinct_defined` using strict positive evidence so
/// `alias`, `ifunc`, `extern_weak`, weak/interposable, `unnamed_addr`, and zero-sized globals
/// can NEVER receive unsound `!= 0` or `distinct` axioms!
pub(super) fn parse_llvm_global_decl_header(t: &str) -> Option<GlobalDeclHeader<'_>> {
    let (end, _) = scan_llvm_at_symbol(t, 0)?;
    let sym = canon_llvm_global_sym(&t[..end])?;
    let rhs = t[end..].trim_start().strip_prefix('=')?;
    let bytes = rhs.as_bytes();
    let mut i = 0usize;
    let mut is_unnamed_addr = false;
    let mut is_extern_weak = false;
    let mut is_external_decl = false;
    let mut is_interposable_or_weak = false;
    let mut has_thread_local = false;
    let mut has_nonzero_addrspace = false;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            return None;
        }
        if !bytes[i].is_ascii_alphabetic() && bytes[i] != b'_' {
            return None;
        }
        let start = i;
        while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        let tok = &rhs[start..i];
        match tok {
            "unnamed_addr" | "local_unnamed_addr" => is_unnamed_addr = true,
            "constant" | "global" | "alias" | "ifunc" => {
                let is_constant = tok == "constant";
                let is_global_def = matches!(tok, "constant" | "global");
                let after_storage = rhs[i..].trim_start();
                let has_abs_sym = after_storage.contains("!absolute_symbol");
                let is_nonnull_def = is_global_def
                    && !is_extern_weak
                    && !is_external_decl
                    && !has_nonzero_addrspace
                    && !has_abs_sym;
                let is_distinct_defined = is_global_def
                    && !is_unnamed_addr
                    && !is_interposable_or_weak
                    && !has_thread_local
                    && !has_nonzero_addrspace
                    && !has_abs_sym
                    && is_definitely_nonzero_sized_llvm_global(after_storage);
                return Some(GlobalDeclHeader {
                    sym,
                    is_constant,
                    is_unnamed_addr,
                    is_nonnull_def,
                    is_distinct_defined,
                    after_storage,
                });
            }
            "thread_local" | "addrspace" => {
                if tok == "thread_local" {
                    has_thread_local = true;
                }
                let mut j = i;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'(' {
                    let close = find_matching_paren(rhs, j)?;
                    if tok == "addrspace" && rhs[j + 1..close].trim() != "0" {
                        has_nonzero_addrspace = true;
                    }
                    i = close + 1;
                }
            }
            "extern_weak" => {
                is_extern_weak = true;
                is_external_decl = true;
                is_interposable_or_weak = true;
            }
            "external" => {
                is_external_decl = true;
                is_interposable_or_weak = true;
            }
            "available_externally"
            | "linkonce"
            | "weak"
            | "common"
            | "appending"
            | "linkonce_odr"
            | "weak_odr" => {
                is_interposable_or_weak = true;
            }
            "private"
            | "internal"
            | "dso_local"
            | "dso_preemptable"
            | "default"
            | "hidden"
            | "protected"
            | "dllimport"
            | "dllexport"
            | "externally_initialized" => {}
            _ => return None,
        }
    }
    None
}

/// Returns `true` iff an LLVM `define` header mentions an unquoted `addrspace` qualifier
/// followed by optional whitespace and `(` (e.g. `addrspace(1)` or `addrspace (1)`),
/// so non-default address space functions never receive a default `!= 0` non-null axiom.
pub(super) fn llvm_header_has_addrspace(t: &str) -> bool {
    let bytes = t.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    while i < n {
        if bytes[i] == b'"' {
            i = scan_llvm_quoted_end(bytes, i);
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if &t[start..i] == "addrspace" {
                let mut j = i;
                while j < n && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < n && bytes[j] == b'(' {
                    return true;
                }
            }
            continue;
        }
        i += 1;
    }
    false
}

/// Maximum safe word-offset magnitude (`|off| < 2^50`) ensuring byte displacement `8 * (o1 - o2)`
/// can NEVER wrap modulo `2^64` (`|8 * (o1 - o2)| < 2^54 < 2^64`).
pub(super) const MAX_SAFE_WORD_OFF: i64 = 1i64 << 50;

pub(super) fn checked_word_off_add(base_off: i64, delta: i64, ctx: &str) -> Result<i64, String> {
    let sum = base_off.checked_add(delta).ok_or_else(|| {
        format!(
            "{}word offset overflow in {} (fail closed)",
            TV_HARD_FAIL_PREFIX, ctx
        )
    })?;
    if sum.checked_mul(8).is_none() || sum.abs() >= MAX_SAFE_WORD_OFF {
        return Err(format!(
            "{}huge/wrapping pointer offset ({} words) in {} cannot be modeled without mod-2^64 wraparound (fail closed)",
            TV_HARD_FAIL_PREFIX, sum, ctx
        ));
    }
    Ok(sum)
}

fn parse_flat_i64_array_ty(ty: &str) -> Option<u64> {
    let inner = ty.trim().strip_prefix('[')?.strip_suffix(" x i64]")?;
    let trimmed = inner.trim();
    if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    trimmed.parse::<u64>().ok()
}

fn parse_flat_stack_array_struct_ty(ty: &str) -> Option<u64> {
    let mid = ty.trim().strip_prefix("{ [5 x i64], ")?.strip_suffix(" }")?;
    parse_flat_i64_array_ty(mid)
}

pub(super) fn parse_llvm_int_bits(ty_tok: &str) -> Option<u32> {
    ty_tok.strip_prefix('i')?.parse::<u32>().ok()
}

pub(super) fn parse_llvm_bv64_bits(ty_tok: &str) -> Result<u8, String> {
    let Some(bits) = parse_llvm_int_bits(ty_tok) else {
        return Err(format!(
            "unsupported LLVM integer type `{}` in BV64 TV subset",
            ty_tok
        ));
    };
    if bits == 0 || bits > 64 {
        return Err(format!(
            "{}LLVM integer width `{}` exceeds BV64 TV subset",
            TV_HARD_FAIL_PREFIX, ty_tok
        ));
    }
    Ok(bits as u8)
}

/// Validates that every field type of an LLVM aggregate `{ T0, T1, ... }` stays strictly within
/// the scalar BV64 TV subset (rejecting wide integers like `i128` and nested aggregates/vectors
/// fail-closed with `TV_HARD_FAIL_PREFIX`!).
pub(super) fn validate_llvm_struct_fields_bv64(fields: &[String]) -> Result<(), String> {
    for ft in fields {
        let f = ft.trim();
        if f == "double" || f == "ptr" {
            continue;
        }
        if parse_llvm_int_bits(f).is_some() {
            let _ = parse_llvm_bv64_bits(f)?;
            continue;
        }
        return Err(format!(
            "{}unsupported aggregate field type `{}` outside BV64 TV subset (fail closed)",
            TV_HARD_FAIL_PREFIX, f
        ));
    }
    Ok(())
}

pub(super) fn norm_width(expr: BvExpr, bits: u8, signed: bool) -> BvExpr {
    if bits == 64 || bits == 0 {
        expr
    } else {
        BvExpr::CastInt {
            expr: Box::new(expr),
            bits,
            signed,
        }
    }
}

/// Evaluates pure LLVM 18–22 scalar intrinsics synthesized by `-O2`/`-O3` (`InstCombine` /
/// `SimplifyCFG` / `VectorCombine`), e.g. `@llvm.smax.i64`, `@llvm.abs.i64`, `@llvm.fshl.i64`.
/// Rejects wide integer widths (`> 64` or `0`, e.g. `i128`) fail-closed with `TV_HARD_FAIL_PREFIX`,
/// and enforces the `is_int_min_poison` (`cargs[1]`) poison obligation on `@llvm.abs.iN`!
pub(super) fn try_eval_llvm_intrinsic(
    sym: &str,
    cargs: &[BvExpr],
    path_cond: &BvExpr,
    assume_checks: &mut Vec<BvExpr>,
) -> Option<Result<BvExpr, String>> {
    for (prefix, cmp_op, signed) in [
        ("llvm.smax.i", "bvsgt", true),
        ("llvm.smin.i", "bvslt", true),
        ("llvm.umax.i", "bvugt", false),
        ("llvm.umin.i", "bvult", false),
    ] {
        if let Some(w_str) = sym.strip_prefix(prefix)
            && cargs.len() == 2
        {
            let bits = match parse_llvm_bv64_bits(&format!("i{}", w_str)) {
                Ok(b) => b,
                Err(e) => return Some(Err(e)),
            };
            let a = norm_width(cargs[0].clone(), bits, signed);
            let b = norm_width(cargs[1].clone(), bits, signed);
            let c = BvExpr::Cmp(cmp_op, Box::new(a.clone()), Box::new(b.clone()));
            return Some(Ok(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify()));
        }
    }
    if let Some(w_str) = sym.strip_prefix("llvm.abs.i")
        && cargs.len() == 2
    {
        let bits = match parse_llvm_bv64_bits(&format!("i{}", w_str)) {
            Ok(b) => b,
            Err(e) => return Some(Err(e)),
        };
        let a = norm_width(cargs[0].clone(), bits, true);
        // Per LLVM LangRef, `@llvm.abs.iN(x, true)` produces poison iff `x == INT_MIN(N)`.
        let is_poison_flag = cargs[1].clone().simplify();
        if is_poison_flag != BvExpr::Const(0) {
            let smin: i64 = if bits == 64 {
                i64::MIN
            } else {
                -(1i64 << (bits - 1))
            };
            let is_min = BvExpr::Cmp("eq", Box::new(a.clone()), Box::new(BvExpr::Const(smin)));
            let flag_nz = BvExpr::Cmp(
                "ne",
                Box::new(is_poison_flag),
                Box::new(BvExpr::Const(0)),
            );
            let defined = BvExpr::BoolNot(Box::new(bv_and_bool(flag_nz, is_min))).simplify();
            let obligation = BvExpr::Ite(
                Box::new(path_cond.clone()),
                Box::new(defined),
                Box::new(BvExpr::Const(1)),
            )
            .simplify();
            if obligation != BvExpr::Const(1) && !assume_checks.contains(&obligation) {
                assume_checks.push(obligation);
            }
        }
        let is_neg = BvExpr::Cmp("bvslt", Box::new(a.clone()), Box::new(BvExpr::Const(0)));
        let neg_a = norm_width(BvExpr::Neg(Box::new(a.clone())), bits, true);
        return Some(Ok(BvExpr::Ite(Box::new(is_neg), Box::new(neg_a), Box::new(a)).simplify()));
    }
    if sym == "llvm.fshl.i64" && cargs.len() == 3 {
        let a = cargs[0].clone();
        let b = cargs[1].clone();
        let k = BvExpr::Bin("bvand", Box::new(cargs[2].clone()), Box::new(BvExpr::Const(63)));
        let inv_k = BvExpr::Bin("bvsub", Box::new(BvExpr::Const(64)), Box::new(k.clone()));
        let hi = BvExpr::Bin("bvshl", Box::new(a.clone()), Box::new(k.clone()));
        let lo = BvExpr::Bin("bvlshr", Box::new(b), Box::new(inv_k));
        let combined = BvExpr::Bin("bvor", Box::new(hi), Box::new(lo));
        let is_zero = BvExpr::Cmp("eq", Box::new(k), Box::new(BvExpr::Const(0)));
        return Some(Ok(BvExpr::Ite(Box::new(is_zero), Box::new(a), Box::new(combined)).simplify()));
    }
    if sym == "llvm.fshr.i64" && cargs.len() == 3 {
        let a = cargs[0].clone();
        let b = cargs[1].clone();
        let k = BvExpr::Bin("bvand", Box::new(cargs[2].clone()), Box::new(BvExpr::Const(63)));
        let inv_k = BvExpr::Bin("bvsub", Box::new(BvExpr::Const(64)), Box::new(k.clone()));
        let lo = BvExpr::Bin("bvlshr", Box::new(b.clone()), Box::new(k.clone()));
        let hi = BvExpr::Bin("bvshl", Box::new(a), Box::new(inv_k));
        let combined = BvExpr::Bin("bvor", Box::new(hi), Box::new(lo));
        let is_zero = BvExpr::Cmp("eq", Box::new(k), Box::new(BvExpr::Const(0)));
        return Some(Ok(BvExpr::Ite(Box::new(is_zero), Box::new(b), Box::new(combined)).simplify()));
    }
    None
}

fn parse_llvm_bv65_operand(tok: &str, mem: &LlvmMemState) -> Result<Bv65Expr, String> {
    let t = tok.trim().trim_end_matches(',');
    let canon = canon_llvm_local_sym(t);
    if let Some(w) = mem.wide65_regs.get(&canon) {
        return Ok(w.clone());
    }
    if t == "undef" || t == "poison" {
        return Err(format!(
            "{}reachable LLVM i65 `{}` operand cannot be materialized (fail closed)",
            TV_HARD_FAIL_PREFIX, t
        ));
    }
    if let Ok(v) = t.parse::<i128>() {
        return Ok(Bv65Expr::Const((v as u128) & BV65_MASK));
    }
    if let Ok(v) = t.parse::<u128>()
        && v <= BV65_MASK
    {
        return Ok(Bv65Expr::Const(v));
    }
    Err(format!(
        "{}unresolved LLVM i65 operand `{}`",
        TV_HARD_FAIL_PREFIX, t
    ))
}

/// Evaluates exact 65-bit LLVM `-O2` SCEV instructions (`zext/sext -> i65`, unflagged `i65`
/// arithmetic/shifts with constant `< 65` shift amounts, and `trunc [nuw] [nsw] i65 -> iN` with
/// exact bit-64 poison obligations). Returns `Ok(true)` if handled, `Ok(false)` otherwise.
pub(super) fn try_eval_llvm_i65_inst(
    rhs: &str,
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    path_cond: &BvExpr,
    assume_checks: &mut Vec<BvExpr>,
) -> Result<bool, String> {
    if let Some(rest) = rhs.strip_prefix("zext ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        let mut ti = 0usize;
        let mut has_nneg = false;
        while ti < toks.len() && toks[ti] == "nneg" {
            has_nneg = true;
            ti += 1;
        }
        if ti + 3 < toks.len() && toks[ti + 2] == "to" && toks[ti + 3] == "i65" {
            let src_bits = parse_llvm_bv64_bits(toks[ti])?;
            let v = parse_llvm_operand(toks[ti + 1], regs)?;
            check_unnamed_addr_cast(toks[ti + 1], &v, mem)?;
            record_llvm_cast_flag_definedness(
                false,
                false,
                false,
                has_nneg,
                src_bits,
                64,
                &v,
                path_cond,
                assume_checks,
            );
            let v64 = if src_bits == 1 {
                BvExpr::Cmp("ne", Box::new(v), Box::new(BvExpr::Const(0)))
            } else {
                norm_width(v, src_bits, false)
            };
            mem.wide65_regs
                .insert(dst.to_string(), Bv65Expr::Zext64(Box::new(v64)));
            regs.remove(dst);
            return Ok(true);
        }
    }
    if let Some(rest) = rhs.strip_prefix("sext ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() >= 4 && toks[2] == "to" && toks[3] == "i65" {
            let src_bits = parse_llvm_bv64_bits(toks[0])?;
            let v = parse_llvm_operand(toks[1], regs)?;
            check_unnamed_addr_cast(toks[1], &v, mem)?;
            let v64 = norm_width(v, src_bits, true);
            mem.wide65_regs
                .insert(dst.to_string(), Bv65Expr::Sext64(Box::new(v64)));
            regs.remove(dst);
            return Ok(true);
        }
    }
    if let Some(rest) = rhs.strip_prefix("trunc ") {
        let toks: Vec<&str> = rest.split_whitespace().collect();
        let mut ti = 0usize;
        let mut has_nuw = false;
        let mut has_nsw = false;
        while ti < toks.len() && matches!(toks[ti], "nuw" | "nsw") {
            if toks[ti] == "nuw" {
                has_nuw = true;
            } else {
                has_nsw = true;
            }
            ti += 1;
        }
        if ti + 3 < toks.len() && toks[ti] == "i65" && toks[ti + 2] == "to" {
            let dst_bits = parse_llvm_bv64_bits(toks[ti + 3])?;
            let w = parse_llvm_bv65_operand(toks[ti + 1], mem)?;
            let low64 = BvExpr::Trunc65To64(Box::new(w.clone())).simplify();
            let bit64 = BvExpr::Bit64Of65(Box::new(w)).simplify();
            let mut conds = Vec::new();
            if has_nuw {
                conds.push(
                    BvExpr::Cmp("eq", Box::new(bit64.clone()), Box::new(BvExpr::Const(0)))
                        .simplify(),
                );
                if dst_bits < 64 {
                    conds.push(
                        BvExpr::Cmp(
                            "eq",
                            Box::new(low64.clone()),
                            Box::new(norm_width(low64.clone(), dst_bits, false)),
                        )
                        .simplify(),
                    );
                }
            }
            if has_nsw {
                let sign63 =
                    BvExpr::Cmp("bvslt", Box::new(low64.clone()), Box::new(BvExpr::Const(0)));
                conds.push(BvExpr::Cmp("eq", Box::new(bit64), Box::new(sign63)).simplify());
                if dst_bits < 64 {
                    conds.push(
                        BvExpr::Cmp(
                            "eq",
                            Box::new(low64.clone()),
                            Box::new(norm_width(low64.clone(), dst_bits, true)),
                        )
                        .simplify(),
                    );
                }
            }
            for defined in conds {
                let obligation = BvExpr::Ite(
                    Box::new(path_cond.clone()),
                    Box::new(defined),
                    Box::new(BvExpr::Const(1)),
                )
                .simplify();
                if obligation != BvExpr::Const(1) && !assume_checks.contains(&obligation) {
                    assume_checks.push(obligation);
                }
            }
            regs.insert(dst.to_string(), norm_width(low64, dst_bits, false));
            return Ok(true);
        }
    }
    let toks: Vec<&str> = rhs.split_whitespace().collect();
    if toks.len() >= 4 && toks[1] == "i65" {
        let smt_op = match toks[0] {
            "add" => Some("bvadd"),
            "sub" => Some("bvsub"),
            "mul" => Some("bvmul"),
            "and" => Some("bvand"),
            "or" => Some("bvor"),
            "xor" => Some("bvxor"),
            "shl" => Some("bvshl"),
            "lshr" => Some("bvlshr"),
            "ashr" => Some("bvashr"),
            _ => None,
        };
        if let Some(sop) = smt_op {
            let a = parse_llvm_bv65_operand(toks[2], mem)?;
            let b = parse_llvm_bv65_operand(toks[3], mem)?;
            if matches!(sop, "bvshl" | "bvlshr" | "bvashr") {
                match b.clone().simplify() {
                    Bv65Expr::Const(k) if k < 65 => {}
                    _ => {
                        return Err(format!(
                            "{}non-constant or out-of-range i65 shift in `{}` (fail closed)",
                            TV_HARD_FAIL_PREFIX, rhs
                        ));
                    }
                }
            }
            mem.wide65_regs.insert(
                dst.to_string(),
                Bv65Expr::Bin(sop, Box::new(a), Box::new(b)).simplify(),
            );
            regs.remove(dst);
            return Ok(true);
        }
    }
    Ok(false)
}

/// Parses an LLVM direct call `call [tail/fastcc/...] <ret_ty> @<sym>(<ty> <arg>, ...)` returning
/// `(symbol_name, evaluated_args, arg_taint_flags)`. NEVER resolves indirect `%reg(...)` calls!
pub(super) fn parse_llvm_direct_call(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<Option<(String, Vec<BvExpr>, Vec<u8>)>, String> {
    Ok(parse_llvm_call_args_and_sym(rhs, regs, mem, None)?
        .map(|(sym, args, taints, _)| (sym, args, taints)))
}

/// Parses a direct `@<sym>(...)` OR a verified indirect closure/fn-pointer call `%reg(...)`.
/// Indirect `%reg(...)` calls are resolved ONLY when `%reg` maps deterministically in
/// `mem.ptr_map` to `(base, 0)` where `base` is `@<fn_sym>` AND `<fn_sym>` is positively a
/// **defined function in `llvm_fns`** (NEVER a data global like `@taut_rc_inc = global i64 0`,
/// NEVER an undeclared extern, and NEVER an `llvm.*` intrinsic!). Returns `is_indirect = true`
/// so callers never dispatch indirect calls into hardcoded runtime-helper shortcuts.
pub(super) fn parse_llvm_call_with_fns(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
) -> Result<Option<(String, Vec<BvExpr>, Vec<u8>, bool)>, String> {
    parse_llvm_call_args_and_sym(rhs, regs, mem, Some(llvm_fns))
}

fn parse_llvm_call_args_and_sym(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    defined_fns: Option<&BTreeMap<String, TvLlvmFn>>,
) -> Result<Option<(String, Vec<BvExpr>, Vec<u8>, bool)>, String> {
    let trimmed = rhs.trim();
    let after_call = if let Some(r) = trimmed.strip_prefix("tail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("musttail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("notail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("call ") {
        r
    } else {
        return Ok(None);
    };
    let direct_callee = find_llvm_at_outside_quotes(after_call).and_then(|at_pos| {
        if !has_balanced_parens_outside_quotes(&after_call[..at_pos]) {
            return None;
        }
        let (end_pos, sym) = scan_llvm_at_symbol(after_call, at_pos)?;
        let rest = &after_call[end_pos..];
        rest.trim_start().starts_with('(').then_some((sym, rest))
    });
    let (sym, rest, is_indirect) = if let Some((sym, rest)) = direct_callee {
        (sym, rest, false)
    } else {
        let Some(fns) = defined_fns else {
            return Ok(None);
        };
        let ab = after_call.as_bytes();
        let n = ab.len();
        let mut i = 0usize;
        let mut depth = 0usize;
        let mut bdepth = 0usize;
        let mut cdepth = 0usize;
        let mut found_reg: Option<(String, usize)> = None;
        while i < n {
            if depth == 0 && bdepth == 0 && cdepth == 0 && matches!(ab[i], b'[' | b'#') {
                if found_reg.is_some() {
                    break;
                }
            }
            if depth == 0 && bdepth == 0 && cdepth == 0 && ab[i] == b'%' {
                let end = if i + 1 < n && ab[i + 1] == b'"' {
                    scan_llvm_quoted_end(ab, i + 1)
                } else {
                    let mut j = i + 1;
                    while j < n
                        && (ab[j].is_ascii_alphanumeric()
                            || matches!(ab[j], b'_' | b'.' | b'-' | b'$'))
                    {
                        j += 1;
                    }
                    j
                };
                let mut next_idx = end;
                while next_idx < n && ab[next_idx].is_ascii_whitespace() {
                    next_idx += 1;
                }
                if next_idx < n && ab[next_idx] == b'(' {
                    found_reg = Some((canon_llvm_local_sym(&after_call[i..end]), end));
                    if let Some(rp) = find_matching_paren(after_call, next_idx) {
                        i = rp + 1;
                        continue;
                    }
                    break;
                }
                i = end.max(i + 1);
                continue;
            }
            if ab[i] == b'"' {
                i = scan_llvm_quoted_end(ab, i);
                continue;
            }
            match ab[i] {
                b'(' => depth += 1,
                b')' => depth = depth.saturating_sub(1),
                b'[' => bdepth += 1,
                b']' => bdepth = bdepth.saturating_sub(1),
                b'{' => cdepth += 1,
                b'}' => cdepth = cdepth.saturating_sub(1),
                _ => {}
            }
            i += 1;
        }
        let Some((reg_sym, end_pos)) = found_reg else {
            return Ok(None);
        };
        let Some((base, 0)) = mem.ptr_map.get(&reg_sym) else {
            return Ok(None);
        };
        let Some(fn_sym) = base.strip_prefix('@') else {
            return Ok(None);
        };
        if fn_sym.starts_with("llvm.") || !fns.contains_key(fn_sym) {
            return Ok(None);
        }
        (fn_sym.to_string(), &after_call[end_pos..], true)
    };
    if !rest.trim_start().starts_with('(') {
        return Ok(None);
    }
    let Some(lp) = rest.find('(') else {
        return Ok(None);
    };
    let Some(rp) = find_matching_paren(rest, lp) else {
        return Err(format!("malformed call args `{}`", rhs));
    };
    let arg_str = rest[lp + 1..rp].trim();
    let mut args = Vec::new();
    let mut arg_taints = Vec::new();
    if !arg_str.is_empty() {
        for part in split_top_level_commas(arg_str) {
            let pt = part.trim();
            if pt.is_empty() {
                continue;
            }
            if let Some(p_idx) = pt.find("ptrtoint (")
                && p_idx > 0
                && pt.as_bytes()[p_idx - 1].is_ascii_whitespace()
                && !pt[..p_idx].contains('"')
                && let Some(inner) = pt[p_idx + "ptrtoint (".len()..].strip_suffix(')')
                && let Some((v, flags)) = eval_llvm_ptrtoint(inner, mem)?
            {
                args.push(v);
                arg_taints.push(flags);
                continue;
            }
            let mut rem = pt;
            let mut last_tok = None;
            while let Some((tok, next)) = scan_llvm_token(rem) {
                last_tok = Some(tok);
                rem = next;
            }
            let val_tok = last_tok
                .ok_or_else(|| format!("malformed call arg `{}`", pt))?;
            let v = parse_llvm_operand(val_tok, regs)?.simplify();
            let flags = mem.operand_taints(val_tok, &v);
            args.push(v);
            arg_taints.push(flags);
        }
    }
    Ok(Some((sym, args, arg_taints, is_indirect)))
}

/// Evaluates an LLVM `getelementptr [inbounds] [nusw] [nuw] <ty>, ptr <base>, ...` into
/// `(base, word_offset)`, preserving quoted global names with spaces and rejecting `poison`/`undef`!
pub(super) fn eval_llvm_gep(
    rhs: &str,
    mem: &LlvmMemState,
    regs: &BTreeMap<String, BvExpr>,
) -> Result<(String, i64), String> {
    let mut rest = rhs
        .strip_prefix("getelementptr")
        .ok_or_else(|| format!("not a gep: `{}`", rhs))?
        .trim();
    let mut has_inbounds = false;
    let mut has_nuw = false;
    let mut has_nusw = false;
    loop {
        if let Some(r) = rest
            .strip_prefix("inbounds")
            .filter(|r| r.starts_with(char::is_whitespace))
        {
            has_inbounds = true;
            rest = r.trim_start();
        } else if let Some(r) = rest
            .strip_prefix("nusw")
            .filter(|r| r.starts_with(char::is_whitespace))
        {
            has_nusw = true;
            rest = r.trim_start();
        } else if let Some(r) = rest
            .strip_prefix("nuw")
            .filter(|r| r.starts_with(char::is_whitespace))
        {
            has_nuw = true;
            rest = r.trim_start();
        } else {
            break;
        }
    }
    let has_poison_flag = has_inbounds || has_nuw || has_nusw;
    let parts = split_top_level_commas(rest);
    if parts.len() < 3 {
        return Err(format!("malformed gep: `{}`", rhs));
    }
    let elem_ty = parts[0];
    let (_, after_ptr_ty) =
        scan_llvm_token(parts[1]).ok_or_else(|| format!("malformed gep base: `{}`", rhs))?;
    let (base_tok, _) =
        scan_llvm_token(after_ptr_ty).ok_or_else(|| format!("malformed gep base: `{}`", rhs))?;
    if base_tok == "poison" || base_tok == "undef" {
        return Err(format!(
            "{}reachable LLVM `getelementptr ... ptr {}` (fail closed)",
            TV_HARD_FAIL_PREFIX, base_tok
        ));
    }
    let (base, base_off) = mem.resolve_ptr(base_tok);
    let idx_const = |part: &str| -> Result<i64, String> {
        let (ty_tok, after_ty) =
            scan_llvm_token(part).ok_or_else(|| format!("malformed gep idx: `{}`", part))?;
        let idx_bits: u8 = match ty_tok {
            "i8" => 8,
            "i16" => 16,
            "i32" => 32,
            "i64" => 64,
            _ => {
                return Err(format!(
                    "{}unsupported GEP index integer width `{}` in `{}` (fail closed)",
                    TV_HARD_FAIL_PREFIX, ty_tok, part
                ));
            }
        };
        let (tok, _) =
            scan_llvm_token(after_ty).ok_or_else(|| format!("malformed gep idx: `{}`", part))?;
        let raw = parse_llvm_operand(tok, regs)?;
        let tf = mem.operand_taints(tok, &raw);
        if (tf & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR)) != 0 {
            return Err(format!(
                "{}address-tainted GEP index `{}` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX, part
            ));
        }
        match raw.simplify() {
            BvExpr::Const(k) => {
                let sext = match idx_bits {
                    8 => (k as i8) as i64,
                    16 => (k as i16) as i64,
                    32 => (k as i32) as i64,
                    _ => k,
                };
                if has_poison_flag && sext < 0 {
                    return Err(format!(
                        "{}negative index ({}) on `getelementptr inbounds/nuw/nusw` risks LLVM poison (fail closed)",
                        TV_HARD_FAIL_PREFIX, sext
                    ));
                }
                Ok(sext)
            }
            _ => Err(format!("non-constant gep index `{}`", part)),
        }
    };
    let check_gep_result = |final_off: i64| -> Result<(String, i64), String> {
        if has_poison_flag && (base_off < 0 || final_off < 0) {
            return Err(format!(
                "{}negative pointer offset ({} -> {}) on `getelementptr inbounds/nuw/nusw` produces LLVM poison (fail closed)",
                TV_HARD_FAIL_PREFIX, base_off, final_off
            ));
        }
        Ok((base, final_off))
    };
    if parse_flat_stack_array_struct_ty(elem_ty).is_some()
        && (parts.len() == 4 || parts.len() == 5)
    {
        let i0 = idx_const(parts[2])?;
        let i1 = idx_const(parts[3])?;
        if i0 != 0 {
            return Err(format!("non-zero outer struct gep index {}", i0));
        }
        let field_word_base = match i1 {
            0 => 0i64,
            1 => 5i64,
            _ => return Err(format!("unsupported stack-array struct field index {}", i1)),
        };
        let i2 = if parts.len() == 5 { idx_const(parts[4])? } else { 0 };
        let step1 = checked_word_off_add(base_off, field_word_base, "getelementptr")?;
        let final_off = checked_word_off_add(step1, i2, "getelementptr")?;
        check_gep_result(final_off)
    } else if parse_flat_i64_array_ty(elem_ty).is_some() && parts.len() == 4 {
        let i0 = idx_const(parts[2])?;
        let i1 = idx_const(parts[3])?;
        if i0 != 0 {
            return Err(format!("non-zero outer array gep index {}", i0));
        }
        let final_off = checked_word_off_add(base_off, i1, "getelementptr")?;
        check_gep_result(final_off)
    } else if elem_ty == "i64" && parts.len() == 3 {
        let k = idx_const(parts[2])?;
        let final_off = checked_word_off_add(base_off, k, "getelementptr")?;
        check_gep_result(final_off)
    } else if elem_ty == "i8" && parts.len() == 3 {
        let bytes = idx_const(parts[2])?;
        if bytes == i64::MIN || bytes % 8 != 0 {
            return Err(format!("unaligned or overflowing i8 gep offset {}", bytes));
        }
        let final_off = checked_word_off_add(base_off, bytes / 8, "getelementptr")?;
        check_gep_result(final_off)
    } else if elem_ty.starts_with('[') && elem_ty.contains("x i64]") {
        Err(format!(
            "{}unsupported nested/multi-index array gep `{}` ({} parts) (fail closed)",
            TV_HARD_FAIL_PREFIX, elem_ty, parts.len()
        ))
    } else {
        Err(format!("unsupported gep type `{}` in `{}`", elem_ty, rhs))
    }
}

/// Evaluates `ptrtoint <src_ty> <ptr_tok> to <dst_ty>` (given `rest` after `"ptrtoint "`),
/// returning `(bv_val, provenance_flags)`. Recognizes resolved `null` pointers BEFORE allocating
/// synthetic handles, rejects `poison`/`undef`, and preserves `unnamed_addr` + `PTRTOINT_ORIG`.
pub(super) fn eval_llvm_ptrtoint(
    rest: &str,
    mem: &mut LlvmMemState,
) -> Result<Option<(BvExpr, u8)>, String> {
    let Some((src_ty, after_ty)) = scan_llvm_token(rest) else {
        return Ok(None);
    };
    if src_ty != "ptr" {
        return Ok(None);
    }
    let Some((ptr_tok, after_ptr)) = scan_llvm_token(after_ty) else {
        return Ok(None);
    };
    let Some(after_to) = after_ptr.trim_start().strip_prefix("to ") else {
        return Ok(None);
    };
    let Some((dst_ty, dst_rem)) = scan_llvm_token(after_to) else {
        return Ok(None);
    };
    let dst_rem_t = dst_rem.trim();
    if dst_ty != "i64" || (!dst_rem_t.is_empty() && !dst_rem_t.starts_with(',')) {
        return Ok(None);
    }
    if ptr_tok == "poison" || ptr_tok == "undef" {
        return Err(format!(
            "{}reachable LLVM `ptrtoint ptr {}` cannot be materialized as a concrete handle (fail closed)",
            TV_HARD_FAIL_PREFIX, ptr_tok
        ));
    }
    if ptr_tok == "null" {
        return Ok(Some((BvExpr::Const(0), 0)));
    }
    if let Some((hid, is_unnamed)) = mem.materialize_global_ptr_ex(ptr_tok) {
        let sym_name = canon_llvm_global_sym(ptr_tok).unwrap_or_else(|| ptr_tok.to_string());
        let s = mem.make_sym_addr(&sym_name, 0, is_unnamed, hid);
        let flags = RET_FLAG_PTRTOINT_ORIG | (if is_unnamed { RET_FLAG_UNNAMED_ADDR } else { 0 });
        return Ok(Some((BvExpr::SymAddr(s), flags)));
    }
    let loc = mem.resolve_ptr(ptr_tok);
    if loc.0 == "poison" || loc.0 == "undef" {
        return Err(format!(
            "{}reachable LLVM `ptrtoint` of `{}` pointer (fail closed)",
            TV_HARD_FAIL_PREFIX, loc.0
        ));
    }
    if loc.0 == "null" {
        if loc.1 == 0 {
            return Ok(Some((BvExpr::Const(0), 0)));
        }
        return Err(format!(
            "{}reachable LLVM `ptrtoint` of non-zero offset from null pointer (fail closed)",
            TV_HARD_FAIL_PREFIX
        ));
    }
    if loc.1.checked_mul(8).is_none() || loc.1.abs() >= MAX_SAFE_WORD_OFF {
        return Err(format!(
            "{}huge/wrapping `ptrtoint` offset ({} words) on `{}` cannot be safely materialized (fail closed)",
            TV_HARD_FAIL_PREFIX, loc.1, loc.0
        ));
    }
    if let Some((base_hid, is_unnamed)) = mem.materialize_global_ptr_ex(&loc.0) {
        let byte_off = loc.1.checked_mul(8);
        if !is_unnamed
            && loc.1 != 0
            && !byte_off.is_some_and(|b| (0..0x1_0000_0000i64).contains(&b))
        {
            return Err(format!(
                "{}out-of-window derived global GEP offset ({} words) on `{}` cannot be safely materialized (fail closed)",
                TV_HARD_FAIL_PREFIX, loc.1, loc.0
            ));
        }
        let hid = if loc.1 == 0 {
            base_hid
        } else {
            mem.ptr_handles
                .iter()
                .find_map(|(&id, l)| (*l == loc).then_some(id))
                .unwrap_or_else(|| mem.alloc_handle(loc.clone()))
        };
        let s = mem.make_sym_addr(&loc.0, loc.1, is_unnamed, hid);
        let flags = RET_FLAG_PTRTOINT_ORIG | (if is_unnamed { RET_FLAG_UNNAMED_ADDR } else { 0 });
        return Ok(Some((BvExpr::SymAddr(s), flags)));
    }
    let hid = mem
        .ptr_handles
        .iter()
        .find_map(|(&id, l)| (*l == loc).then_some(id))
        .unwrap_or_else(|| mem.alloc_handle(loc.clone()));
    let s = mem.make_sym_addr(&loc.0, loc.1, false, hid);
    Ok(Some((BvExpr::SymAddr(s), RET_FLAG_PTRTOINT_ORIG)))
}

pub(super) fn eval_llvm_sym_handle_with_taint<F>(
    expr: &BvExpr,
    f: &F,
) -> Option<(BvExpr, u8)>
where
    F: Fn(i64) -> Option<(BvExpr, u8)>,
{
    match expr {
        BvExpr::Const(hid) => f(*hid),
        BvExpr::Ite(cond, t, e) => {
            let (tv, tt) = eval_llvm_sym_handle_with_taint(t, f)?;
            let (ev, te) = eval_llvm_sym_handle_with_taint(e, f)?;
            let jt = join_taints(tt, &tv, te, &ev);
            Some((BvExpr::Ite(cond.clone(), Box::new(tv), Box::new(ev)).simplify(), jt))
        }
        _ => None,
    }
}

pub(super) fn eval_llvm_sym_handle<F>(expr: &BvExpr, f: &F) -> Option<BvExpr>
where
    F: Fn(i64) -> Option<BvExpr>,
{
    match expr {
        BvExpr::Const(hid) => f(*hid),
        BvExpr::Ite(cond, t, e) => {
            let tv = eval_llvm_sym_handle(t, f)?;
            let ev = eval_llvm_sym_handle(e, f)?;
            Some(BvExpr::Ite(cond.clone(), Box::new(tv), Box::new(ev)).simplify())
        }
        _ => None,
    }
}

/// Evaluates an authenticated heap/global object handle expression (`SymAddr`, `$heap_` `Const`,
/// `Const(0)` null, or conditional `Ite` over handles) into a value + provenance pair.
pub(super) fn eval_llvm_obj_handle_with_taint<F>(
    expr: &BvExpr,
    mem: &LlvmMemState,
    f: &F,
) -> Option<(BvExpr, u8)>
where
    F: Fn(i64) -> Option<(BvExpr, u8)>,
{
    match expr {
        BvExpr::Ite(cond, t, e) => {
            let (tv, tt) = eval_llvm_obj_handle_with_taint(t, mem, f)?;
            let (ev, te) = eval_llvm_obj_handle_with_taint(e, mem, f)?;
            let jt = join_taints(tt, &tv, te, &ev);
            Some((BvExpr::Ite(cond.clone(), Box::new(tv), Box::new(ev)).simplify(), jt))
        }
        other => mem.resolve_expr_handle(other).and_then(f),
    }
}

pub(super) fn check_ptrtoint_icmp(
    pred: &str,
    a_tok: &str,
    raw_a: &BvExpr,
    b_tok: &str,
    raw_b: &BvExpr,
    mem: &LlvmMemState,
) -> Result<(), String> {
    let ta = mem.operand_taints(a_tok, raw_a);
    let tb = mem.operand_taints(b_tok, raw_b);
    let a_any = (ta & RET_FLAG_PTRTOINT_ANY) != 0;
    let b_any = (tb & RET_FLAG_PTRTOINT_ANY) != 0;
    if !a_any && !b_any {
        return Ok(());
    }
    if !matches!(pred, "eq" | "ne") {
        return Err(format!(
            "{}ordered `icmp {}` on synthetic `ptrtoint` address is non-portable (fail closed)",
            TV_HARD_FAIL_PREFIX, pred
        ));
    }
    let a_ok = (ta & RET_FLAG_PTRTOINT_ORIG) != 0 && (ta & RET_FLAG_PTRTOINT_DERIVED) == 0;
    let b_ok = (tb & RET_FLAG_PTRTOINT_ORIG) != 0 && (tb & RET_FLAG_PTRTOINT_DERIVED) == 0;
    let a_zero = !a_any && *raw_a == BvExpr::Const(0);
    let b_zero = !b_any && *raw_b == BvExpr::Const(0);
    if !((a_ok && b_ok) || (a_ok && b_zero) || (b_ok && a_zero)) {
        return Err(format!(
            "{}comparing arithmetic/derived `ptrtoint` address or comparing against arbitrary integer is non-portable (fail closed)",
            TV_HARD_FAIL_PREFIX
        ));
    }
    Ok(())
}

/// Evaluates portable `icmp eq`/`ne` on authenticated non-`unnamed_addr` `SymAddr` / `HeapHandle`
/// operands matching the exact Z3 `emit_sym_addr_decls_and_axioms` model (returning `None` for
/// `alias`, `ifunc`, `extern_weak`, undeclared globals, symbolic `Ite`, or cross-global non-zero
/// offsets so Z3 checks all valid LLVM pointer placements).
pub(super) fn eval_portable_sym_addr_icmp(
    pred: &str,
    a: &BvExpr,
    b: &BvExpr,
    mem: &LlvmMemState,
) -> Option<BvExpr> {
    let is_eq = match pred {
        "eq" => true,
        "ne" => false,
        _ => return None,
    };
    let bool_bv = |v: bool| BvExpr::Const(if v { 1 } else { 0 });
    match (a, b) {
        (BvExpr::HeapHandle(_), BvExpr::Const(0)) | (BvExpr::Const(0), BvExpr::HeapHandle(_)) => {
            Some(bool_bv(!is_eq))
        }
        (BvExpr::HeapHandle(ha), BvExpr::HeapHandle(hb)) if ha == hb => Some(bool_bv(is_eq)),
        (BvExpr::SymAddr(s), BvExpr::Const(0)) | (BvExpr::Const(0), BvExpr::SymAddr(s))
            if mem.sym_addr_info.get(s).is_some_and(|(_, base, off, _)| {
                *off == 0 && (!base.starts_with('@') || mem.nonnull_globals.contains(base))
            }) =>
        {
            Some(bool_bv(!is_eq))
        }
        (BvExpr::SymAddr(sa), BvExpr::SymAddr(sb)) => {
            if sa == sb {
                return Some(bool_bv(is_eq));
            }
            let (_, ba, oa, ua) = mem.sym_addr_info.get(sa)?;
            let (_, bb, ob, ub) = mem.sym_addr_info.get(sb)?;
            if *ua || *ub {
                return None;
            }
            if ba == bb && oa != ob {
                if oa.abs() < MAX_SAFE_WORD_OFF
                    && ob.abs() < MAX_SAFE_WORD_OFF
                    && oa.checked_sub(*ob).and_then(|d| d.checked_mul(8)).is_some()
                {
                    return Some(bool_bv(!is_eq));
                }
                return None;
            }
            if ba != bb
                && *oa == 0
                && *ob == 0
                && mem.distinct_defined_globals.contains(ba)
                && mem.distinct_defined_globals.contains(bb)
            {
                return Some(bool_bv(!is_eq));
            }
            None
        }
        _ => None,
    }
}

/// Resolves an unmodified `SymAddr(s)` / `HeapHandle(hid)` OR an authenticated small aligned
/// byte-offset addition `bvadd(inner, Const(k))` (accumulated byte offset in `0..0x1_0000`,
/// `k % 8 == 0`, matching LLVM's stack-object / `.unit_enum` / `.cobj` / `$heap_` field
/// addressing) into `(base, word_off, is_unnamed)`.
/// Strictly rejects `bvsub`, `bvmul`, `bvlshr`, `bvor`, negative/huge offsets, and ALL raw `Const`s!
pub(super) fn resolve_sym_addr_offset(
    expr: &BvExpr,
    mem: &LlvmMemState,
) -> Option<(String, i64, bool)> {
    fn rec(e: &BvExpr, mem: &LlvmMemState, depth: usize) -> Option<(String, i64, i64, bool)> {
        if depth > 8 {
            return None;
        }
        match e {
            BvExpr::SymAddr(s) => {
                let (_, base, off, is_u) = mem.sym_addr_info.get(s)?;
                Some((base.clone(), *off, 0, *is_u))
            }
            BvExpr::HeapHandle(hid) => {
                if !mem.synthetic_heap_hids.contains(hid) {
                    return None;
                }
                let (base, off) = mem.ptr_handles.get(hid)?;
                Some((base.clone(), *off, 0, false))
            }
            BvExpr::Bin("bvadd", a, b) => {
                let (inner, k) = match (a.as_ref(), b.as_ref()) {
                    (other, BvExpr::Const(c)) | (BvExpr::Const(c), other) => (other, *c),
                    _ => return None,
                };
                if !(0..0x1_0000).contains(&k) || k % 8 != 0 {
                    return None;
                }
                let (base, off, acc_bytes, is_u) = rec(inner, mem, depth + 1)?;
                let next_bytes = acc_bytes.checked_add(k)?;
                if !(0..0x1_0000).contains(&next_bytes) {
                    return None;
                }
                let next_off = off.checked_add(k / 8)?;
                if next_off.checked_mul(8).is_none() || next_off.abs() >= MAX_SAFE_WORD_OFF {
                    return None;
                }
                Some((base, next_off, next_bytes, is_u))
            }
            _ => None,
        }
    }
    rec(expr, mem, 0).map(|(b, o, _, u)| (b, o, u))
}

/// Computes result provenance flags for an integer binary op, preserving `RET_FLAG_HEAP_HANDLE`
/// ONLY for aligned small-offset `bvadd` on an authenticated `$heap_` handle (`0..0x1_0000`, `% 8 == 0`).
pub(super) fn compute_binop_taints(
    sop: &str,
    bits: u8,
    a_tok: &str,
    raw_a: &BvExpr,
    b_tok: &str,
    raw_b: &BvExpr,
    res_unnamed: bool,
    mem: &LlvmMemState,
) -> u8 {
    let ta = mem.operand_taints(a_tok, raw_a);
    let tb = mem.operand_taints(b_tok, raw_b);
    // Exact 64-bit identity copy (`add i64 %x, 0`, emitted by LLVM codegen as register `mov`)
    // preserves the operand's exact provenance without downgrading `ORIG` or `HEAP_HANDLE`!
    if sop == "bvadd" && bits == 64 {
        if *raw_b == BvExpr::Const(0) && tb == 0 {
            return ta | (if res_unnamed { RET_FLAG_UNNAMED_ADDR } else { 0 });
        }
        if *raw_a == BvExpr::Const(0) && ta == 0 {
            return tb | (if res_unnamed { RET_FLAG_UNNAMED_ADDR } else { 0 });
        }
    }
    let mut out = super::llvm_ir_parse::downgrade_taint_to_derived(ta | tb)
        | (if res_unnamed { RET_FLAG_UNNAMED_ADDR } else { 0 });
    if sop == "bvadd" && bits == 64 && ((ta | tb) & RET_FLAG_PTRTOINT_ANY) == 0 {
        let ha = (ta & RET_FLAG_HEAP_HANDLE) != 0;
        let hb = (tb & RET_FLAG_HEAP_HANDLE) != 0;
        if ha != hb {
            let off_e = if ha { raw_b } else { raw_a };
            if let BvExpr::Const(k) = off_e.clone().simplify()
                && (0..0x1_0000).contains(&k)
                && k % 8 == 0
            {
                out |= RET_FLAG_HEAP_HANDLE;
            }
        }
    }
    out
}

/// Strictly authenticates `inttoptr i64 <tok> to ptr`:
/// - `SymAddr(s)` MUST carry `PTRTOINT_ORIG && !PTRTOINT_DERIVED` (resolves via `sym_addr_info`).
/// - `HeapHandle(hid)` MUST be in `synthetic_heap_hids` with `!PTRTOINT_ANY` (resolves via `ptr_handles`).
/// - Authenticated aligned byte-offset `bvadd(SymAddr|HeapHandle, Const(k))` (`0 <= k < 0x1_0000`,
///   `k % 8 == 0`) resolves strictly to `(base, off + k/8)`.
/// - ALL raw `BvExpr::Const(_)` integers are unconditionally rejected fail-closed!
pub(super) fn eval_llvm_inttoptr_checked(
    tok: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &LlvmMemState,
    line: &str,
) -> Result<(String, i64), String> {
    let t = tok.trim().trim_end_matches(',');
    if !t.starts_with('%') {
        return Err(format!(
            "{}inttoptr from non-register literal `{}` cannot forge synthetic handle (fail closed)",
            TV_HARD_FAIL_PREFIX, t
        ));
    }
    let val = parse_llvm_operand(t, regs)?.simplify();
    let flags = mem.operand_taints(t, &val);
    match &val {
        BvExpr::SymAddr(s) => {
            if (flags & RET_FLAG_PTRTOINT_DERIVED) != 0 || (flags & RET_FLAG_PTRTOINT_ORIG) == 0 {
                return Err(format!(
                    "{}inttoptr from non-ORIG/derived `SymAddr` `{}` cannot forge handle provenance (fail closed)",
                    TV_HARD_FAIL_PREFIX, t
                ));
            }
            if let Some((_, base, off, _)) = mem.sym_addr_info.get(s) {
                return Ok((base.clone(), *off));
            }
        }
        BvExpr::HeapHandle(hid) => {
            if (flags & RET_FLAG_PTRTOINT_ANY) != 0 || !mem.synthetic_heap_hids.contains(hid) {
                return Err(format!(
                    "{}inttoptr from non-provenance heap handle `{}` (fail closed)",
                    TV_HARD_FAIL_PREFIX, t
                ));
            }
            if let Some(loc) = mem.ptr_handles.get(hid).cloned() {
                return Ok(loc);
            }
        }
        BvExpr::Bin("bvadd", _, _) => {
            if let Some((base, off, _)) = resolve_sym_addr_offset(&val, mem) {
                return Ok((base, off));
            }
            if (flags & RET_FLAG_PTRTOINT_DERIVED) != 0 {
                return Err(format!(
                    "{}inttoptr from arithmetic/derived `ptrtoint` integer `{}` cannot forge handle provenance (fail closed)",
                    TV_HARD_FAIL_PREFIX, t
                ));
            }
        }
        BvExpr::Const(_) => {
            if (flags & RET_FLAG_PTRTOINT_DERIVED) != 0 {
                return Err(format!(
                    "{}inttoptr from arithmetic/derived `ptrtoint` integer `{}` cannot forge handle provenance (fail closed)",
                    TV_HARD_FAIL_PREFIX, t
                ));
            }
            return Err(format!(
                "{}inttoptr from non-provenance integer `{}` cannot forge synthetic/interior pointer (fail closed)",
                TV_HARD_FAIL_PREFIX, t
            ));
        }
        _ => {
            if (flags & RET_FLAG_PTRTOINT_DERIVED) != 0 {
                return Err(format!(
                    "{}inttoptr from arithmetic/derived `ptrtoint` integer `{}` cannot forge handle provenance (fail closed)",
                    TV_HARD_FAIL_PREFIX, t
                ));
            }
        }
    }
    Err(format!("unresolved inttoptr handle in `{}`", line))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_eval_llvm_runtime_call(
    sym: &str,
    cargs: &[BvExpr],
    arg_taints: &[u8],
    dst: &str,
    regs: &mut BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
    path_cond: &BvExpr,
    emitted_assume_checks: &mut Vec<BvExpr>,
) -> Result<bool, String> {
    if matches!(sym, "__tn_rc_inc" | "taut_rc_inc") && cargs.len() == 1 {
        mem.set_reg_taint(dst, arg_taints[0]);
        regs.insert(dst.to_string(), cargs[0].clone());
        return Ok(true);
    }
    if sym == "taut_rc_alloc" && cargs.len() >= 2 {
        let t0 = arg_taints.first().copied().unwrap_or(0);
        let t1 = arg_taints.get(1).copied().unwrap_or(0);
        if ((t0 | t1) & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR)) != 0 {
            return Err(format!(
                "{}address-tainted tag/count in `taut_rc_alloc` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX
            ));
        }
        if let (BvExpr::Const(tag), BvExpr::Const(nfields)) = (&cargs[0], &cargs[1]) {
            let lu = (*nfields).max(0);
            let cap = lu.max(1);
            let (base, hid) = mem.alloc_synthetic_heap_base("enum");
            mem.enum_tags.insert(hid, *tag);
            mem.list_lens.insert(hid, lu);
            mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
            mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(*tag));
            mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(lu));
            mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(cap));
            mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
            for fi in 0..cap.min(64) {
                mem.slots.insert(LlvmMemState::slot_key(&base, 5 + fi), BvExpr::Const(0));
                mem.enum_slots.insert((hid, fi), BvExpr::Const(0));
            }
            mem.set_reg_taint(dst, RET_FLAG_HEAP_HANDLE);
            regs.insert(dst.to_string(), BvExpr::HeapHandle(hid));
            return Ok(true);
        }
    }
    if matches!(sym, "__tn_rc_ensure_unique" | "taut_rc_ensure_unique") && cargs.len() == 1 {
        if (arg_taints.first().copied().unwrap_or(0) & RET_FLAG_PTRTOINT_DERIVED) != 0 {
            return Err(format!(
                "{}address-derived handle in `{}` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX, sym
            ));
        }
        if let Some(old_hid) = mem.resolve_expr_handle(&cargs[0].clone().simplify())
            && old_hid != 0
        {
            let old_loc = mem.ptr_handles.get(&old_hid).cloned();
            let (tg_expr, tg_t) = old_loc
                .as_ref()
                .and_then(|(ob, oo)| {
                    let sk = LlvmMemState::slot_key(ob, oo + 1);
                    mem.slots.get(&sk).cloned().map(|v| (v, mem.get_slot_taint(&sk)))
                })
                .or_else(|| {
                    if !mem.invalidated_enum_tags.contains(&old_hid) {
                        mem.enum_tags.get(&old_hid).copied().map(|tg| (BvExpr::Const(tg), 0))
                    } else {
                        None
                    }
                })
                .ok_or_else(|| {
                    format!(
                        "{}`{}` cannot copy object with unresolved header tag (fail closed)",
                        TV_HARD_FAIL_PREFIX, sym
                    )
                })?;
            let (ll_expr, ll_t) = old_loc
                .as_ref()
                .and_then(|(ob, oo)| {
                    let sk = LlvmMemState::slot_key(ob, oo + 2);
                    mem.slots.get(&sk).cloned().map(|v| (v, mem.get_slot_taint(&sk)))
                })
                .or_else(|| {
                    if !mem.invalidated_list_lens.contains(&old_hid) {
                        mem.list_lens.get(&old_hid).copied().map(|ll| (BvExpr::Const(ll), 0))
                    } else {
                        None
                    }
                })
                .ok_or_else(|| {
                    format!(
                        "{}`{}` cannot copy object with unresolved header length (fail closed)",
                        TV_HARD_FAIL_PREFIX, sym
                    )
                })?;
            let BvExpr::Const(ll_val) = ll_expr.clone().simplify() else {
                return Err(format!(
                    "{}`{}` cannot copy object with symbolic header length (fail closed)",
                    TV_HARD_FAIL_PREFIX, sym
                ));
            };
            if !(0..=64).contains(&ll_val) {
                return Err(format!(
                    "{}`{}` out-of-range header length {} (fail closed)",
                    TV_HARD_FAIL_PREFIX, sym, ll_val
                ));
            }
            let (cap_expr, cap_t) = old_loc
                .as_ref()
                .and_then(|(ob, oo)| {
                    let sk = LlvmMemState::slot_key(ob, oo + 3);
                    mem.slots.get(&sk).cloned().map(|v| (v, mem.get_slot_taint(&sk)))
                })
                .unwrap_or((BvExpr::Const(ll_val.max(1)), 0));
            let (base, new_hid) = mem.alloc_synthetic_heap_base("cow");
            mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
            mem.slots.insert(LlvmMemState::slot_key(&base, 1), tg_expr.clone());
            mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(ll_val));
            mem.slots.insert(LlvmMemState::slot_key(&base, 3), cap_expr);
            mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
            mem.set_slot_taint(LlvmMemState::slot_key(&base, 1), tg_t);
            mem.set_slot_taint(LlvmMemState::slot_key(&base, 2), ll_t);
            mem.set_slot_taint(LlvmMemState::slot_key(&base, 3), cap_t);
            if let BvExpr::Const(tg_c) = tg_expr.simplify() {
                mem.enum_tags.insert(new_hid, tg_c);
            }
            mem.list_lens.insert(new_hid, ll_val);
            let copy_count = ll_val.max(0);
            if let Some((old_base, old_off)) = &old_loc {
                for sidx in 0..32.max(copy_count) {
                    let osk = LlvmMemState::slot_key(old_base, old_off + 5 + sidx);
                    if let Some(v) = mem.slots.get(&osk).cloned() {
                        let nsk = LlvmMemState::slot_key(&base, 5 + sidx);
                        let tf = mem.get_slot_taint(&osk);
                        mem.slots.insert(nsk.clone(), v.clone());
                        mem.enum_slots.insert((new_hid, sidx), v);
                        mem.set_slot_taint(nsk, tf);
                        mem.set_enum_slot_taint((new_hid, sidx), tf);
                    }
                }
            }
            for idx_i in 0..copy_count {
                if let Some(v) = mem.enum_slots.get(&(old_hid, idx_i)).cloned() {
                    let nsk = LlvmMemState::slot_key(&base, 5 + idx_i);
                    let tf = mem.get_enum_slot_taint((old_hid, idx_i));
                    mem.slots.insert(nsk.clone(), v.clone());
                    mem.enum_slots.insert((new_hid, idx_i), v);
                    mem.set_slot_taint(nsk, tf);
                    mem.set_enum_slot_taint((new_hid, idx_i), tf);
                }
            }
            mem.set_reg_taint(dst, RET_FLAG_HEAP_HANDLE);
            regs.insert(dst.to_string(), BvExpr::HeapHandle(new_hid));
            return Ok(true);
        }
    }
    if matches!(sym, "taut_list_filled" | "__tn_list_filled") && cargs.len() >= 2 {
        if (arg_taints.first().copied().unwrap_or(0)
            & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR))
            != 0
        {
            return Err(format!(
                "{}address-tainted length in `{}` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX, sym
            ));
        }
        if let BvExpr::Const(n) = &cargs[0]
            && (0..=64).contains(n)
        {
            let lu = (*n).max(0);
            let cap = lu.max(1);
            let (base, hid) = mem.alloc_synthetic_heap_base("listfill");
            mem.list_lens.insert(hid, lu);
            mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
            mem.slots.insert(
                LlvmMemState::slot_key(&base, 1),
                BvExpr::Const(taut_rt_src::abi::TAG_LIST),
            );
            mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(lu));
            mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(cap));
            mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
            let f1 = arg_taints.get(1).copied().unwrap_or(0);
            for idx_i in 0..lu {
                let sk = LlvmMemState::slot_key(&base, 5 + idx_i);
                mem.slots.insert(sk.clone(), cargs[1].clone());
                mem.enum_slots.insert((hid, idx_i), cargs[1].clone());
                mem.set_slot_taint(sk, f1);
                mem.set_enum_slot_taint((hid, idx_i), f1);
            }
            mem.set_reg_taint(dst, RET_FLAG_HEAP_HANDLE);
            regs.insert(dst.to_string(), BvExpr::HeapHandle(hid));
            return Ok(true);
        }
    }
    if sym == "__tn_rc_len" && cargs.len() == 1 {
        if (arg_taints.first().copied().unwrap_or(0) & RET_FLAG_PTRTOINT_DERIVED) != 0 {
            return Err(format!(
                "{}address-derived handle in `__tn_rc_len` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX
            ));
        }
        if let Some(hid) = mem.resolve_expr_handle(&cargs[0].clone().simplify())
            && hid != 0
        {
            let slot_len = mem.resolve_handle_backing(hid).and_then(|(b, o)| {
                let sk = LlvmMemState::slot_key(&b, o + 2);
                mem.slots.get(&sk).cloned().map(|v| (v, mem.get_slot_taint(&sk)))
            });
            let resolved = slot_len.or_else(|| {
                if !mem.invalidated_list_lens.contains(&hid) {
                    mem.list_lens.get(&hid).copied().map(|ll| (BvExpr::Const(ll), 0))
                } else {
                    None
                }
            });
            if let Some((len_e, tf)) = resolved {
                mem.set_reg_taint(dst, tf);
                regs.insert(dst.to_string(), len_e);
                return Ok(true);
            }
        }
    }
    if matches!(sym, "__tn_list_push" | "taut_list_push") && cargs.len() == 2 {
        if (arg_taints.first().copied().unwrap_or(0) & RET_FLAG_PTRTOINT_DERIVED) != 0 {
            return Err(format!(
                "{}address-derived handle in `{}` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX, sym
            ));
        }
        if let Some(old_hid) = mem.resolve_expr_handle(&cargs[0].clone().simplify())
            && old_hid != 0
        {
            let old_loc = mem.ptr_handles.get(&old_hid).cloned();
            let ll_opt = old_loc
                .as_ref()
                .and_then(|(ob, oo)| mem.slots.get(&LlvmMemState::slot_key(ob, oo + 2)))
                .and_then(|v| match v.clone().simplify() {
                    BvExpr::Const(n) => Some(n),
                    _ => None,
                })
                .or_else(|| {
                    if !mem.invalidated_list_lens.contains(&old_hid) {
                        mem.list_lens.get(&old_hid).copied()
                    } else {
                        None
                    }
                });
            if let Some(ll) = ll_opt
                && (0..=64).contains(&ll)
            {
                let old_cap_expr = old_loc
                    .as_ref()
                    .and_then(|(ob, oo)| mem.slots.get(&LlvmMemState::slot_key(ob, oo + 3)))
                    .cloned()
                    .ok_or_else(|| {
                        format!(
                            "{}`{}` cannot push onto object with missing header capacity (fail closed)",
                            TV_HARD_FAIL_PREFIX, sym
                        )
                    })?;
                let BvExpr::Const(old_cap) = old_cap_expr.simplify() else {
                    return Err(format!(
                        "{}`{}` cannot push onto object with symbolic header capacity (fail closed)",
                        TV_HARD_FAIL_PREFIX, sym
                    ));
                };
                if old_cap < 0 {
                    return Err(format!(
                        "{}`{}` negative header capacity {} (fail closed)",
                        TV_HARD_FAIL_PREFIX, sym, old_cap
                    ));
                }
                let new_cap = if ll < old_cap {
                    old_cap
                } else {
                    let doubled = if old_cap >= 134_217_728 {
                        268_435_456
                    } else {
                        old_cap * 2
                    };
                    doubled.max(ll + 1).max(8)
                };
                let (tg_expr, tg_t) = old_loc
                    .as_ref()
                    .and_then(|(ob, oo)| {
                        let sk = LlvmMemState::slot_key(ob, oo + 1);
                        mem.slots.get(&sk).cloned().map(|v| (v, mem.get_slot_taint(&sk)))
                    })
                    .or_else(|| {
                        if !mem.invalidated_enum_tags.contains(&old_hid) {
                            mem.enum_tags
                                .get(&old_hid)
                                .copied()
                                .map(|tg| (BvExpr::Const(tg), 0))
                        } else {
                            None
                        }
                    })
                    .unwrap_or((BvExpr::Const(taut_rt_src::abi::TAG_LIST), 0));
                let ll_t = old_loc
                    .as_ref()
                    .map(|(ob, oo)| mem.get_slot_taint(&LlvmMemState::slot_key(ob, oo + 2)))
                    .unwrap_or(0);
                let (base, new_hid) = mem.alloc_synthetic_heap_base("listpush");
                mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
                mem.slots.insert(LlvmMemState::slot_key(&base, 1), tg_expr.clone());
                mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(ll + 1));
                mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(new_cap));
                mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
                mem.set_slot_taint(LlvmMemState::slot_key(&base, 1), tg_t);
                mem.set_slot_taint(LlvmMemState::slot_key(&base, 2), ll_t);
                if let BvExpr::Const(tg_c) = tg_expr.simplify() {
                    mem.enum_tags.insert(new_hid, tg_c);
                }
                for idx_i in 0..ll {
                    let slot_val = old_loc.as_ref().and_then(|(ob, oo)| {
                        let osk = LlvmMemState::slot_key(ob, oo + 5 + idx_i);
                        mem.slots
                            .get(&osk)
                            .cloned()
                            .map(|v| (v, mem.get_slot_taint(&osk)))
                    });
                    let elem = slot_val.or_else(|| {
                        mem.enum_slots
                            .get(&(old_hid, idx_i))
                            .cloned()
                            .map(|v| (v, mem.get_enum_slot_taint((old_hid, idx_i))))
                    });
                    if let Some((v, tf)) = elem {
                        let sk = LlvmMemState::slot_key(&base, 5 + idx_i);
                        mem.slots.insert(sk.clone(), v.clone());
                        mem.enum_slots.insert((new_hid, idx_i), v);
                        mem.set_slot_taint(sk, tf);
                        mem.set_enum_slot_taint((new_hid, idx_i), tf);
                    }
                }
                let new_sk = LlvmMemState::slot_key(&base, 5 + ll);
                mem.slots.insert(new_sk.clone(), cargs[1].clone());
                mem.enum_slots.insert((new_hid, ll), cargs[1].clone());
                let f1 = arg_taints.get(1).copied().unwrap_or(0);
                mem.set_slot_taint(new_sk, f1);
                mem.set_enum_slot_taint((new_hid, ll), f1);
                mem.list_lens.insert(new_hid, ll + 1);
                mem.set_reg_taint(dst, RET_FLAG_HEAP_HANDLE);
                regs.insert(dst.to_string(), BvExpr::HeapHandle(new_hid));
                return Ok(true);
            }
        }
    }
    if matches!(
        sym,
        "__tn_list_get" | "__tn_list_get_unchecked" | "__tn_list_get_nonnull"
    ) && cargs.len() == 2
    {
        let t0 = arg_taints.first().copied().unwrap_or(0);
        let t1 = arg_taints.get(1).copied().unwrap_or(0);
        if (t0 & RET_FLAG_PTRTOINT_DERIVED) != 0
            || (t1 & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR)) != 0
        {
            return Err(format!(
                "{}address-tainted handle/index in `{}` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX, sym
            ));
        }
        let is_unchecked = sym == "__tn_list_get_unchecked";
        if let Some(hid) = mem.resolve_expr_handle(&cargs[0].clone().simplify()) {
            if hid == 0 {
                if sym == "__tn_list_get" {
                    mem.set_reg_taint(dst, 0);
                    regs.insert(dst.to_string(), BvExpr::Const(0));
                    return Ok(true);
                }
                return Err(format!(
                    "{}null handle dereference in `{}` (fail closed)",
                    TV_HARD_FAIL_PREFIX, sym
                ));
            }
            let ll_opt = mem
                .resolve_handle_backing(hid)
                .and_then(|(b, o)| {
                    let sk = LlvmMemState::slot_key(&b, o + 2);
                    mem.slots.get(&sk).cloned()
                })
                .map(|v| match v.simplify() {
                    BvExpr::Const(n) => Some(n),
                    _ => None,
                })
                .unwrap_or_else(|| {
                    if !mem.invalidated_list_lens.contains(&hid) {
                        mem.list_lens.get(&hid).copied()
                    } else {
                        None
                    }
                });
            let Some(ll) = ll_opt else {
                return Err(format!(
                    "{}`{}` on object with symbolic/unresolved length (fail closed)",
                    TV_HARD_FAIL_PREFIX, sym
                ));
            };
            if ll < 0 {
                return Err(format!(
                    "{}`{}` on object with negative header length {} (unsigned `ult` wraparound, fail closed)",
                    TV_HARD_FAIL_PREFIX, sym, ll
                ));
            }
            let read_elem = |mem: &LlvmMemState, sidx: i64| -> Option<(BvExpr, u8)> {
                if let Some(v) = mem.enum_slots.get(&(hid, sidx)).cloned() {
                    let mut tf = mem.get_enum_slot_taint((hid, sidx));
                    if let Some((b, o)) = mem.resolve_handle_backing(hid) {
                        tf |= mem.get_slot_taint(&LlvmMemState::slot_key(&b, o + 5 + sidx));
                    }
                    return Some((v, tf));
                }
                if let Some((b, o)) = mem.resolve_handle_backing(hid) {
                    let sk = LlvmMemState::slot_key(&b, o + 5 + sidx);
                    if let Some(v) = mem.slots.get(&sk).cloned() {
                        return Some((v, mem.get_slot_taint(&sk)));
                    }
                }
                None
            };
            if let BvExpr::Const(sidx) = &cargs[1] {
                if (*sidx as u64) >= (ll as u64) {
                    if is_unchecked {
                        return Err(format!(
                            "{}out-of-bounds `{}` index {} (len={}) is LLVM UB (fail closed)",
                            TV_HARD_FAIL_PREFIX, sym, sidx, ll
                        ));
                    }
                    mem.set_reg_taint(dst, 0);
                    regs.insert(dst.to_string(), BvExpr::Const(0));
                    return Ok(true);
                }
                if let Some((v, mut tf)) = read_elem(mem, *sidx) {
                    if mem.expr_mentions_unnamed_addr(&v) {
                        tf |= RET_FLAG_UNNAMED_ADDR;
                    }
                    mem.set_reg_taint(dst, tf);
                    regs.insert(dst.to_string(), v);
                    return Ok(true);
                }
            } else {
                if is_unchecked {
                    // Exact `inline_helpers.ll` semantics: `getelementptr inbounds` + `load`
                    // without bounds check requires `bvult(idx, ll)`!
                    let in_bounds = if ll == 0 {
                        BvExpr::Const(0)
                    } else {
                        BvExpr::Cmp(
                            "bvult",
                            Box::new(cargs[1].clone()),
                            Box::new(BvExpr::Const(ll)),
                        )
                    };
                    let obligation = BvExpr::Ite(
                        Box::new(path_cond.clone()),
                        Box::new(in_bounds),
                        Box::new(BvExpr::Const(1)),
                    )
                    .simplify();
                    if obligation != BvExpr::Const(1)
                        && !emitted_assume_checks.contains(&obligation)
                    {
                        emitted_assume_checks.push(obligation);
                    }
                }
                if ll == 0 {
                    mem.set_reg_taint(dst, 0);
                    regs.insert(dst.to_string(), BvExpr::Const(0));
                    return Ok(true);
                }
                if ll <= 64 {
                    // Exact `inline_helpers.ll` semantics: out-of-bounds (`!(idx <_u ll)`) returns 0,
                    // NEVER silently falls through to `elems[ll - 1]`!
                    let mut acc = BvExpr::Const(0);
                    let mut acc_t = 0u8;
                    let mut ok_all = true;
                    for idx_i in (0..ll).rev() {
                        if let Some((sv, st)) = read_elem(mem, idx_i) {
                            acc_t = join_taints(st, &sv, acc_t, &acc);
                            let cond = BvExpr::Cmp(
                                "eq",
                                Box::new(cargs[1].clone()),
                                Box::new(BvExpr::Const(idx_i)),
                            );
                            acc = BvExpr::Ite(Box::new(cond), Box::new(sv), Box::new(acc))
                                .simplify();
                        } else {
                            ok_all = false;
                            break;
                        }
                    }
                    if ok_all {
                        if mem.expr_mentions_unnamed_addr(&acc) {
                            acc_t |= RET_FLAG_UNNAMED_ADDR;
                        }
                        mem.set_reg_taint(dst, acc_t);
                        regs.insert(dst.to_string(), acc);
                        return Ok(true);
                    }
                }
            }
        }
    }
    if matches!(sym, "__tn_rc_tag" | "taut_rc_get_tag") && cargs.len() == 1 {
        if (arg_taints.first().copied().unwrap_or(0) & RET_FLAG_PTRTOINT_DERIVED) != 0 {
            return Err(format!(
                "{}address-derived handle in `{}` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX, sym
            ));
        }
        if let Some((tag_expr, tf)) =
            eval_llvm_obj_handle_with_taint(&cargs[0].clone().simplify(), mem, &|hid| {
                if hid == 0 {
                    return Some((BvExpr::Const(-1), 0));
                }
                if let Some((base, off)) = mem.ptr_handles.get(&hid) {
                    let sk = LlvmMemState::slot_key(base, off + 1);
                    if let Some(v) = mem.slots.get(&sk).cloned() {
                        return Some((v, mem.get_slot_taint(&sk)));
                    }
                }
                if !mem.invalidated_enum_tags.contains(&hid) {
                    mem.enum_tags
                        .get(&hid)
                        .copied()
                        .map(|tg| (BvExpr::Const(tg), 0))
                } else {
                    None
                }
            })
        {
            mem.set_reg_taint(dst, tf);
            regs.insert(dst.to_string(), tag_expr);
            return Ok(true);
        }
    }
    if sym == "__tn_slot_get" && cargs.len() == 2 {
        let t0 = arg_taints.first().copied().unwrap_or(0);
        let t1 = arg_taints.get(1).copied().unwrap_or(0);
        if (t0 & RET_FLAG_PTRTOINT_DERIVED) != 0
            || (t1 & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR)) != 0
        {
            return Err(format!(
                "{}address-tainted handle/index in `__tn_slot_get` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX
            ));
        }
        if let BvExpr::Const(sidx) = &cargs[1] {
            let sidx = *sidx;
            let h_simp = cargs[0].clone().simplify();
            if let Some((val_expr, mut tf)) =
                eval_llvm_obj_handle_with_taint(&h_simp, mem, &|hid| {
                    if let Some(v) = mem.enum_slots.get(&(hid, sidx)).cloned() {
                        let mut f = mem.get_enum_slot_taint((hid, sidx));
                        if let Some((b, o)) = mem.resolve_handle_backing(hid) {
                            f |= mem.get_slot_taint(&LlvmMemState::slot_key(&b, o + 5 + sidx));
                        }
                        return Some((v, f));
                    }
                    if let Some((base, off)) = mem.resolve_handle_backing(hid) {
                        let sk = LlvmMemState::slot_key(&base, off + 5 + sidx);
                        if let Some(v) = mem.slots.get(&sk).cloned() {
                            return Some((v, mem.get_slot_taint(&sk)));
                        }
                    }
                    None
                })
            {
                if mem.expr_mentions_unnamed_addr(&val_expr) {
                    tf |= RET_FLAG_UNNAMED_ADDR;
                }
                mem.set_reg_taint(dst, tf);
                regs.insert(dst.to_string(), val_expr);
                return Ok(true);
            }
        }
    }
    if (sym == "taut_cstruct_alloc" && cargs.len() == 1)
        || (sym == "taut_cstruct_alloc_aligned" && cargs.len() == 2)
    {
        if arg_taints
            .iter()
            .any(|&f| (f & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR)) != 0)
        {
            return Err(format!(
                "{}address-tainted size in `{}` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX, sym
            ));
        }
        let (_base, hid) = mem.alloc_synthetic_heap_base("cstruct");
        if let BvExpr::Const(bytes) = &cargs[0] {
            mem.list_lens.insert(hid, *bytes / 8);
        }
        mem.set_reg_taint(dst, RET_FLAG_HEAP_HANDLE);
        regs.insert(dst.to_string(), BvExpr::HeapHandle(hid));
        return Ok(true);
    }
    if sym == "__tn_cstruct_data_ptr" && cargs.len() == 1 {
        if let Some(hid) = mem.resolve_expr_handle(&cargs[0].clone().simplify())
            && let Some((base, off)) = mem.ptr_handles.get(&hid).cloned()
            && base.starts_with("%stka_")
        {
            let data_hid = mem.alloc_handle((base, off + 5));
            mem.synthetic_heap_hids.insert(data_hid);
            mem.set_reg_taint(dst, RET_FLAG_HEAP_HANDLE);
            regs.insert(dst.to_string(), BvExpr::HeapHandle(data_hid));
            return Ok(true);
        }
        mem.set_reg_taint(dst, arg_taints.first().copied().unwrap_or(0));
        regs.insert(dst.to_string(), cargs[0].clone());
        return Ok(true);
    }
    if sym == "__tn_record_new" {
        if (arg_taints.first().copied().unwrap_or(0)
            & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR))
            != 0
        {
            return Err(format!(
                "{}address-tainted capacity in `__tn_record_new` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX
            ));
        }
        let (base, hid) = mem.alloc_synthetic_heap_base("heaprec");
        let cap = cargs
            .first()
            .and_then(|v| match v {
                BvExpr::Const(n) => Some((*n).max(1)),
                _ => None,
            })
            .unwrap_or(1);
        mem.slots.insert(LlvmMemState::slot_key(&base, 0), BvExpr::Const(1));
        mem.slots.insert(LlvmMemState::slot_key(&base, 1), BvExpr::Const(0));
        mem.slots.insert(LlvmMemState::slot_key(&base, 2), BvExpr::Const(0));
        mem.slots.insert(LlvmMemState::slot_key(&base, 3), BvExpr::Const(cap));
        mem.slots.insert(LlvmMemState::slot_key(&base, 4), BvExpr::Const(0));
        for fi in 0..cap.min(64) {
            mem.slots.insert(LlvmMemState::slot_key(&base, 5 + fi), BvExpr::Const(0));
            mem.enum_slots.insert((hid, fi), BvExpr::Const(0));
        }
        mem.set_reg_taint(dst, RET_FLAG_HEAP_HANDLE);
        regs.insert(dst.to_string(), BvExpr::HeapHandle(hid));
        return Ok(true);
    }
    if sym == "__tn_record_get" && cargs.len() == 2 {
        let t0 = arg_taints.first().copied().unwrap_or(0);
        let t1 = arg_taints.get(1).copied().unwrap_or(0);
        if (t0 & RET_FLAG_PTRTOINT_DERIVED) != 0
            || (t1 & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR)) != 0
        {
            return Err(format!(
                "{}address-tainted handle/index in `__tn_record_get` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX
            ));
        }
        if let (Some(hid), BvExpr::Const(fidx)) = (
            mem.resolve_expr_handle(&cargs[0].clone().simplify()),
            &cargs[1],
        ) && hid != 0
            && let Some((base, off)) = mem.ptr_handles.get(&hid).cloned()
        {
            let sk = LlvmMemState::slot_key(&base, off + 5 + *fidx);
            if let Some(v) = mem.slots.get(&sk).cloned() {
                let mut tf = mem.get_slot_taint(&sk);
                if mem.expr_mentions_unnamed_addr(&v) {
                    tf |= RET_FLAG_UNNAMED_ADDR;
                }
                mem.set_reg_taint(dst, tf);
                regs.insert(dst.to_string(), v);
                return Ok(true);
            }
        }
    }
    if sym == "__tn_record_set" && cargs.len() == 3 {
        let t0 = arg_taints.first().copied().unwrap_or(0);
        let t1 = arg_taints.get(1).copied().unwrap_or(0);
        if (t0 & RET_FLAG_PTRTOINT_DERIVED) != 0
            || (t1 & (RET_FLAG_PTRTOINT_ANY | RET_FLAG_UNNAMED_ADDR)) != 0
        {
            return Err(format!(
                "{}address-tainted handle/index in `__tn_record_set` is non-portable (fail closed)",
                TV_HARD_FAIL_PREFIX
            ));
        }
        if let (Some(hid), BvExpr::Const(fidx)) = (
            mem.resolve_expr_handle(&cargs[0].clone().simplify()),
            &cargs[1],
        ) && hid != 0
            && let Some((base, off)) = mem.ptr_handles.get(&hid).cloned()
        {
            let val_flags = arg_taints.get(2).copied().unwrap_or(0);
            mem.write_scalar_slot(&base, off + 5 + *fidx, cargs[2].clone(), val_flags);
            regs.insert(dst.to_string(), BvExpr::Const(0));
            return Ok(true);
        }
    }
    Ok(false)
}

/// Evaluates an LLVM scalar value expression — either an inline `ptrtoint (ptr ... to i64)`
/// constant expression or a single register/literal token — returning `(bv_val, provenance_flags)`.
pub(super) fn eval_llvm_value_expr(
    raw: &str,
    regs: &BTreeMap<String, BvExpr>,
    mem: &mut LlvmMemState,
) -> Result<(BvExpr, u8), String> {
    let mut trimmed = raw.trim();
    while let Some(after) = trimmed.strip_prefix("noundef ") {
        trimmed = after.trim_start();
    }
    if let Some(after_p) = trimmed.strip_prefix("ptrtoint")
        && let Some(inner) = after_p
            .trim_start()
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
        && let Some((v, flags)) = eval_llvm_ptrtoint(inner, mem)?
    {
        return Ok((v, flags));
    }
    let (val_tok, trailing) =
        scan_llvm_token(trimmed).ok_or_else(|| format!("malformed LLVM value `{}`", trimmed))?;
    if !trailing.trim().is_empty() {
        return Err(format!("unresolved LLVM operand `{}`", trimmed));
    }
    let v = parse_llvm_operand(val_tok, regs)?;
    let flags = mem.operand_taints(val_tok, &v);
    Ok((v, flags))
}
