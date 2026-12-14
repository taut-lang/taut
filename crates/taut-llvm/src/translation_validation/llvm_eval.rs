use super::mir_eval::{MAX_TV_BLOCK_VISITS, MAX_TV_CALL_DEPTH, MAX_TV_DEPTH, MAX_TV_SYM_BRANCHES};
use super::*;

// =================================================================================================
// 3. Formal LLVM IR Text Parser & Operational Semantics -> BvExpr
// =================================================================================================

#[derive(Debug, Clone)]
struct LlvmBlock {
    label: String,
    lines: Vec<String>,
}

pub(super) fn parse_llvm_operand(tok: &str, regs: &BTreeMap<String, BvExpr>) -> Result<BvExpr, String> {
    let t = tok.trim().trim_end_matches(',');
    if let Some(v) = regs.get(t) {
        return Ok(v.clone());
    }
    if t == "true" {
        return Ok(BvExpr::Const(1));
    }
    if t == "false" || t == "undef" || t == "poison" {
        return Ok(BvExpr::Const(0));
    }
    if let Ok(k) = t.parse::<i64>() {
        return Ok(BvExpr::Const(k));
    }
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        if let Ok(bits) = u64::from_str_radix(hex, 16) {
            return Ok(BvExpr::Const(bits as i64));
        }
    }
    if let Ok(f) = t.parse::<f64>() {
        return Ok(BvExpr::Const(f.to_bits() as i64));
    }
    Err(format!("unresolved LLVM operand `{}`", t))
}

#[derive(Debug, Clone)]
pub(super) struct TvLlvmFn {
    pub(super) params: Vec<String>,
    pub(super) entry_lbl: String,
    pub(super) blocks: BTreeMap<String, Vec<String>>,
    pub(super) block_order: BTreeMap<String, usize>,
}

fn strip_llvm_comment(s: &str) -> &str {
    let mut in_quotes = false;
    let bytes = s.as_bytes();
    for i in 0..bytes.len() {
        match bytes[i] {
            b'"' => in_quotes = !in_quotes,
            b';' if !in_quotes => return s[..i].trim(),
            _ => {}
        }
    }
    s.trim()
}

fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (off, ch) in s[open_idx..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(open_idx + off);
                }
            }
            _ => {}
        }
    }
    None
}

pub(super) fn parse_all_llvm_fns(ir: &str) -> BTreeMap<String, TvLlvmFn> {
    let mut out = BTreeMap::new();
    let mut cur_sym: Option<String> = None;
    let mut cur_params: Vec<String> = Vec::new();
    let mut cur_blocks: Vec<LlvmBlock> = Vec::new();
    let mut cur_label = String::from("entry");
    let mut cur_lines: Vec<String> = Vec::new();
    let mut saw_any_label = false;

    for raw in ir.lines() {
        let t = strip_llvm_comment(raw);
        if cur_sym.is_none() {
            if t.starts_with("define ") && (t.contains("@taut_fn_") || t.contains("@taut_fn.") || t.contains("@\"taut_fn")) && t.ends_with('{') {
                if let Some(at_pos) = t
                    .find("@taut_fn_")
                    .or_else(|| t.find("@taut_fn."))
                    .or_else(|| t.find("@\"taut_fn"))
                {
                    let after_at = &t[at_pos + 1..];
                    if let Some(lp_rel) = after_at.find('(') {
                        let sym = after_at[..lp_rel].trim().trim_matches('"').to_string();
                        let lp = at_pos + 1 + lp_rel;
                        if let Some(rp) = find_matching_paren(t, lp) {
                            cur_sym = Some(sym);
                            cur_params.clear();
                            cur_blocks.clear();
                            cur_lines.clear();
                            saw_any_label = false;
                            let mut unnamed_idx = 0usize;
                            for part in t[lp + 1..rp].split(',') {
                                let pt = part.trim();
                                if !pt.is_empty() {
                                    let tok = pt.split_whitespace().last().unwrap_or("");
                                    if tok.starts_with('%') {
                                        cur_params.push(tok.to_string());
                                    } else {
                                        cur_params.push(format!("%{}", unnamed_idx));
                                        unnamed_idx += 1;
                                    }
                                }
                            }
                            // In LLVM IR, an unnamed entry block has label `%<unnamed_param_count>`.
                            cur_label = unnamed_idx.to_string();
                        }
                    }
                }
            }
            continue;
        }
        if t == "}" {
            if !cur_lines.is_empty() || !cur_blocks.is_empty() {
                cur_blocks.push(LlvmBlock {
                    label: cur_label.clone(),
                    lines: std::mem::take(&mut cur_lines),
                });
            }
            if let Some(sym) = cur_sym.take() {
                if !cur_blocks.is_empty() {
                    let entry_lbl = cur_blocks[0].label.clone();
                    let mut blocks = BTreeMap::new();
                    let mut block_order = BTreeMap::new();
                    for (i, b) in cur_blocks.drain(..).enumerate() {
                        block_order.insert(b.label.clone(), i);
                        blocks.insert(b.label, b.lines);
                    }
                    out.insert(
                        sym,
                        TvLlvmFn {
                            params: std::mem::take(&mut cur_params),
                            entry_lbl,
                            blocks,
                            block_order,
                        },
                    );
                }
            }
            continue;
        }
        if t.is_empty() {
            continue;
        }
        if let Some(lbl) = t.strip_suffix(':') {
            if !cur_lines.is_empty() {
                cur_blocks.push(LlvmBlock {
                    label: cur_label.clone(),
                    lines: std::mem::take(&mut cur_lines),
                });
            }
            cur_label = lbl.trim().to_string();
            saw_any_label = true;
        } else {
            let _ = saw_any_label;
            cur_lines.push(t.to_string());
        }
    }
    out
}

#[derive(Debug, Clone)]
pub(super) struct LlvmMemState {
    pub(super) slots: BTreeMap<String, BvExpr>,
    pub(super) ptr_map: BTreeMap<String, (String, i64)>,
    pub(super) ptr_handles: BTreeMap<i64, (String, i64)>,
    pub(super) enum_tags: BTreeMap<i64, i64>,
    pub(super) list_lens: BTreeMap<i64, i64>,
    pub(super) enum_slots: BTreeMap<(i64, i64), BvExpr>,
    pub(super) next_ptr_id: i64,
}

impl LlvmMemState {
    pub(super) fn new() -> Self {
        Self {
            slots: BTreeMap::new(),
            ptr_map: BTreeMap::new(),
            ptr_handles: BTreeMap::new(),
            enum_tags: BTreeMap::new(),
            list_lens: BTreeMap::new(),
            enum_slots: BTreeMap::new(),
            next_ptr_id: -0x6000_0000_0000_0000i64,
        }
    }

    pub(super) fn resolve_ptr(&self, tok: &str) -> (String, i64) {
        self.ptr_map
            .get(tok)
            .cloned()
            .unwrap_or_else(|| (tok.to_string(), 0))
    }

    pub(super) fn slot_key(base: &str, off: i64) -> String {
        if off == 0 {
            base.to_string()
        } else {
            format!("{}@{}", base, off)
        }
    }

    pub(super) fn store_ptr(&mut self, ptr_tok: &str, val: BvExpr) {
        let (base, off) = self.resolve_ptr(ptr_tok);
        self.slots.insert(Self::slot_key(&base, off), val);
    }

    pub(super) fn load_ptr(&self, ptr_tok: &str) -> Option<BvExpr> {
        let (base, off) = self.resolve_ptr(ptr_tok);
        self.slots.get(&Self::slot_key(&base, off)).cloned()
    }

    pub(super) fn alloc_handle(&mut self, loc: (String, i64)) -> i64 {
        let id = self.next_ptr_id;
        // Reserve a 64 KiB non-overlapping address range per handle so byte-offset pointer
        // arithmetic (`add i64 %base, 24` -> `inttoptr`) resolves cleanly back to `(base, off + delta/8)`.
        self.next_ptr_id = self.next_ptr_id.wrapping_sub(0x1_0000);
        self.ptr_handles.insert(id, loc);
        id
    }

    /// Merges newly allocated heap state from a branch or callee back into `self` without
    /// clobbering caller-local `%alloca` stack slots or `ptr_map`.
    pub(super) fn merge_heap_from(&mut self, other: &LlvmMemState) {
        if other.next_ptr_id < self.next_ptr_id {
            self.next_ptr_id = other.next_ptr_id;
        }
        for (k, v) in &other.ptr_handles {
            self.ptr_handles.entry(*k).or_insert_with(|| v.clone());
        }
        for (k, v) in &other.enum_tags {
            self.enum_tags.entry(*k).or_insert(*v);
        }
        for (k, v) in &other.list_lens {
            self.list_lens.entry(*k).or_insert(*v);
        }
        for (k, v) in &other.enum_slots {
            self.enum_slots.entry(*k).or_insert_with(|| v.clone());
        }
        for (k, v) in &other.slots {
            if k.starts_with('@') {
                self.slots.entry(k.clone()).or_insert_with(|| v.clone());
            }
        }
    }
}

fn eval_llvm_sym_handle<F>(expr: &BvExpr, f: &F) -> Option<BvExpr>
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

fn eval_llvm_sym_handle_partial<F>(expr: &BvExpr, f: &F) -> Option<BvExpr>
where
    F: Fn(i64) -> Option<BvExpr>,
{
    match expr {
        BvExpr::Const(hid) => f(*hid),
        BvExpr::Ite(cond, t, e) => match (
            eval_llvm_sym_handle_partial(t, f),
            eval_llvm_sym_handle_partial(e, f),
        ) {
            (Some(tv), Some(ev)) => {
                Some(BvExpr::Ite(cond.clone(), Box::new(tv), Box::new(ev)).simplify())
            }
            (Some(tv), None) => {
                Some(BvExpr::Ite(cond.clone(), Box::new(tv), Box::new(BvExpr::Const(0))).simplify())
            }
            (None, Some(ev)) => {
                Some(BvExpr::Ite(cond.clone(), Box::new(BvExpr::Const(0)), Box::new(ev)).simplify())
            }
            (None, None) => None,
        },
        _ => None,
    }
}

/// Splits a comma-separated LLVM operand list at top-level commas (outside `{...}` / `[...]`).
fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth: i32 = 0;
    let mut start = 0usize;
    for (i, b) in s.bytes().enumerate() {
        match b {
            b'{' | b'[' | b'(' => depth += 1,
            b'}' | b']' | b')' => depth = (depth - 1).max(0),
            b',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        out.push(s[start..].trim());
    }
    out
}

/// Evaluates an LLVM `getelementptr [inbounds] [nusw] [nuw] <ty>, ptr %base, ...` into `(base, word_offset)`.
pub(super) fn eval_llvm_gep(rhs: &str, mem: &LlvmMemState, regs: &BTreeMap<String, BvExpr>) -> Result<(String, i64), String> {
    let mut rest = rhs
        .strip_prefix("getelementptr")
        .ok_or_else(|| format!("not a gep: `{}`", rhs))?
        .trim();
    loop {
        let next = rest
            .strip_prefix("inbounds")
            .or_else(|| rest.strip_prefix("nusw"))
            .or_else(|| rest.strip_prefix("nuw"))
            .filter(|r| r.starts_with(char::is_whitespace));
        if let Some(r) = next {
            rest = r.trim_start();
        } else {
            break;
        }
    }
    let parts = split_top_level_commas(rest);
    if parts.len() < 3 {
        return Err(format!("malformed gep: `{}`", rhs));
    }
    let elem_ty = parts[0];
    let base_tok = parts[1]
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| format!("malformed gep base: `{}`", rhs))?;
    let (base, base_off) = mem.resolve_ptr(base_tok);
    let idx_const = |part: &str| -> Result<i64, String> {
        let tok = part
            .split_whitespace()
            .nth(1)
            .ok_or_else(|| format!("malformed gep idx: `{}`", part))?;
        match parse_llvm_operand(tok, regs)?.simplify() {
            BvExpr::Const(k) => Ok(k),
            _ => Err(format!("non-constant gep index `{}`", part)),
        }
    };
    if elem_ty.starts_with("{ [5 x i64], [") && elem_ty.ends_with("x i64] }") && parts.len() >= 4 {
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
        let i2 = if parts.len() >= 5 { idx_const(parts[4])? } else { 0 };
        Ok((base, base_off + field_word_base + i2))
    } else if elem_ty.starts_with('[') && elem_ty.contains("x i64]") && parts.len() >= 4 {
        let i0 = idx_const(parts[2])?;
        let i1 = idx_const(parts[3])?;
        if i0 != 0 {
            return Err(format!("non-zero outer array gep index {}", i0));
        }
        Ok((base, base_off + i1))
    } else if elem_ty == "i64" && parts.len() == 3 {
        let k = idx_const(parts[2])?;
        Ok((base, base_off + k))
    } else if elem_ty == "i8" && parts.len() == 3 {
        let bytes = idx_const(parts[2])?;
        if bytes % 8 != 0 {
            return Err(format!("unaligned i8 gep offset {}", bytes));
        }
        Ok((base, base_off + bytes / 8))
    } else {
        Err(format!("unsupported gep type `{}` in `{}`", elem_ty, rhs))
    }
}

/// Parses an LLVM direct call `call [tail/fastcc/...] <ret_ty> @<sym>(<ty> <arg>, ...)`
pub(super) fn parse_llvm_direct_call(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
) -> Result<Option<(String, Vec<BvExpr>)>, String> {
    let trimmed = rhs.trim();
    let after_call = if let Some(r) = trimmed.strip_prefix("tail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("musttail call ") {
        r
    } else if let Some(r) = trimmed.strip_prefix("call ") {
        r
    } else {
        return Ok(None);
    };
    let Some(at_pos) = after_call.find('@') else {
        return Ok(None);
    };
    let rest = &after_call[at_pos + 1..];
    let Some(lp) = rest.find('(') else {
        return Ok(None);
    };
    let sym = rest[..lp].trim().to_string();
    let Some(rp) = find_matching_paren(rest, lp) else {
        return Err(format!("malformed call args `{}`", rhs));
    };
    let arg_str = rest[lp + 1..rp].trim();
    let mut args = Vec::new();
    if !arg_str.is_empty() {
        for part in arg_str.split(',') {
            let pt = part.trim();
            if pt.is_empty() {
                continue;
            }
            let val_tok = pt
                .split_whitespace()
                .last()
                .ok_or_else(|| format!("malformed call arg `{}`", pt))?;
            args.push(parse_llvm_operand(val_tok, regs)?.simplify());
        }
    }
    Ok(Some((sym, args)))
}

pub(super) fn is_llvm_overflow_trap_block(blocks: &BTreeMap<String, Vec<String>>, lbl: &str) -> bool {
    let Some(lines) = blocks.get(lbl) else {
        return false;
    };
    let has_trap = lines
        .iter()
        .any(|l| l.contains("@taut_rt_overflow_trap(") || l.contains("@taut_rt_assert_fail("));
    let ends_unreach = lines.last().is_some_and(|l| l.trim() == "unreachable");
    has_trap && ends_unreach
}

fn parse_llvm_int_bits(ty_tok: &str) -> Option<u8> {
    ty_tok.strip_prefix('i')?.parse::<u8>().ok()
}

fn norm_width(expr: BvExpr, bits: u8, signed: bool) -> BvExpr {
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
pub(super) fn try_eval_llvm_intrinsic(sym: &str, cargs: &[BvExpr]) -> Option<BvExpr> {
    if let Some(w_str) = sym.strip_prefix("llvm.smax.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, true);
        let b = norm_width(cargs[1].clone(), bits, true);
        let c = BvExpr::Cmp("bvsgt", Box::new(a.clone()), Box::new(b.clone()));
        return Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify());
    }
    if let Some(w_str) = sym.strip_prefix("llvm.smin.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, true);
        let b = norm_width(cargs[1].clone(), bits, true);
        let c = BvExpr::Cmp("bvslt", Box::new(a.clone()), Box::new(b.clone()));
        return Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify());
    }
    if let Some(w_str) = sym.strip_prefix("llvm.umax.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, false);
        let b = norm_width(cargs[1].clone(), bits, false);
        let c = BvExpr::Cmp("bvugt", Box::new(a.clone()), Box::new(b.clone()));
        return Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify());
    }
    if let Some(w_str) = sym.strip_prefix("llvm.umin.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, false);
        let b = norm_width(cargs[1].clone(), bits, false);
        let c = BvExpr::Cmp("bvult", Box::new(a.clone()), Box::new(b.clone()));
        return Some(BvExpr::Ite(Box::new(c), Box::new(a), Box::new(b)).simplify());
    }
    if let Some(w_str) = sym.strip_prefix("llvm.abs.i")
        && let Ok(bits) = w_str.parse::<u8>()
        && cargs.len() == 2
    {
        let a = norm_width(cargs[0].clone(), bits, true);
        let is_neg = BvExpr::Cmp("bvslt", Box::new(a.clone()), Box::new(BvExpr::Const(0)));
        let neg_a = norm_width(BvExpr::Neg(Box::new(a.clone())), bits, true);
        return Some(BvExpr::Ite(Box::new(is_neg), Box::new(neg_a), Box::new(a)).simplify());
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
        return Some(BvExpr::Ite(Box::new(is_zero), Box::new(a), Box::new(combined)).simplify());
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
        return Some(BvExpr::Ite(Box::new(is_zero), Box::new(b), Box::new(combined)).simplify());
    }
    None
}

pub(super) fn try_eval_llvm_overflow_op(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
) -> Option<Result<BvExpr, String>> {
    try_eval_llvm_overflow_op_with_flag(rhs, regs, false).map(|r| r.map(|(v, _)| v))
}

/// Evaluates `@llvm.{s,u}{add,sub,mul}.with.overflow.iN` and `extractvalue { iN, i1 } %t, {0,1}`.
/// When `track_exact_flag` is true, returns `(result_expr, Some(overflow_flag_expr))` for the
/// intrinsic call and looks up the exact overflow flag on `extractvalue ..., 1` so Alive2
/// non-trapping path guards (`no_trap_assumes`) capture checked-overflow bounds precisely.
fn try_eval_llvm_overflow_op_with_flag(
    rhs: &str,
    regs: &BTreeMap<String, BvExpr>,
    track_exact_flag: bool,
) -> Option<Result<(BvExpr, Option<BvExpr>), String>> {
    if let Some(rest) = rhs.strip_prefix("extractvalue ")
        && rest.contains(", i1 }")
    {
        // `extractvalue { i64, i1 } %tup, 0` or `, 1` (overflow intrinsic tuple only — NOT `{ i1, i64 }` unboxed Option!)
        let comma = rest.rfind(',')?;
        let idx_str = rest[comma + 1..].trim();
        let before = rest[..comma].trim();
        let tup_tok = before.split_whitespace().last()?;
        if idx_str == "0" {
            return Some(parse_llvm_operand(tup_tok, regs).map(|v| (v, None)));
        }
        if idx_str == "1" {
            if track_exact_flag {
                let flag_key = format!("{}__ov_flag", tup_tok);
                if let Some(fv) = regs.get(&flag_key) {
                    return Some(Ok((fv.clone(), None)));
                }
            }
            return Some(Ok((BvExpr::Const(0), None)));
        }
    }
    let is_call = rhs.starts_with("call ")
        || rhs.starts_with("tail call ")
        || rhs.starts_with("musttail call ");
    if is_call && rhs.contains(".with.overflow.i") {
        let bv_op = if rhs.contains("@llvm.sadd.with.overflow.i")
            || rhs.contains("@llvm.uadd.with.overflow.i")
        {
            "bvadd"
        } else if rhs.contains("@llvm.ssub.with.overflow.i")
            || rhs.contains("@llvm.usub.with.overflow.i")
        {
            "bvsub"
        } else if rhs.contains("@llvm.smul.with.overflow.i")
            || rhs.contains("@llvm.umul.with.overflow.i")
        {
            "bvmul"
        } else {
            return None;
        };
        let at_pos = rhs.find("@llvm.")?;
        let open = at_pos + rhs[at_pos..].find('(')?;
        let close = find_matching_paren(rhs, open)?;
        let sym = &rhs[at_pos + 1..open];
        let bits = sym
            .rsplit(".i")
            .next()
            .and_then(|s| s.parse::<u8>().ok())
            .unwrap_or(64);
        let is_signed = sym.contains(".sadd.") || sym.contains(".ssub.") || sym.contains(".smul.");
        let arg_str = &rhs[open + 1..close];
        let parts: Vec<&str> = arg_str.split(',').map(|s| s.trim()).collect();
        if parts.len() == 2 {
            let a_tok = parts[0].split_whitespace().last()?;
            let b_tok = parts[1].split_whitespace().last()?;
            return Some((|| {
                let raw_a = parse_llvm_operand(a_tok, regs)?;
                let raw_b = parse_llvm_operand(b_tok, regs)?;
                let a = norm_width(raw_a, bits, is_signed).simplify();
                let b = norm_width(raw_b, bits, is_signed).simplify();
                let raw_res = BvExpr::Bin(bv_op, Box::new(a.clone()), Box::new(b.clone())).simplify();
                let res = norm_width(raw_res.clone(), bits, is_signed).simplify();
                let ov_flag = if track_exact_flag {
                    let flag = match (bv_op, is_signed) {
                        ("bvadd", true) => {
                            // Signed add overflow: sign(a) == sign(b) != sign(res)
                            let xa = BvExpr::Bin("bvxor", Box::new(a), Box::new(res.clone()));
                            let xb = BvExpr::Bin("bvxor", Box::new(b), Box::new(res.clone()));
                            let both = BvExpr::Bin("bvand", Box::new(xa), Box::new(xb));
                            BvExpr::Cmp("bvslt", Box::new(both), Box::new(BvExpr::Const(0)))
                        }
                        ("bvsub", true) => {
                            // Signed sub overflow: sign(a) != sign(b) && sign(res) != sign(a)
                            let xab = BvExpr::Bin("bvxor", Box::new(a.clone()), Box::new(b));
                            let xar = BvExpr::Bin("bvxor", Box::new(a), Box::new(res.clone()));
                            let both = BvExpr::Bin("bvand", Box::new(xab), Box::new(xar));
                            BvExpr::Cmp("bvslt", Box::new(both), Box::new(BvExpr::Const(0)))
                        }
                        ("bvadd", false) => {
                            // Unsigned add overflow: res <u a
                            BvExpr::Cmp("bvult", Box::new(res.clone()), Box::new(a))
                        }
                        ("bvsub", false) => {
                            // Unsigned sub overflow: a <u b
                            BvExpr::Cmp("bvult", Box::new(a), Box::new(b))
                        }
                        ("bvmul", signed) => {
                            if bits <= 32 {
                                BvExpr::Cmp("ne", Box::new(raw_res), Box::new(res.clone()))
                            } else {
                                BvExpr::MulOverflow {
                                    lhs: Box::new(a),
                                    rhs: Box::new(b),
                                    signed,
                                }
                            }
                        }
                        _ => BvExpr::Const(0),
                    };
                    Some(flag.simplify())
                } else {
                    None
                };
                Ok((res, ov_flag))
            })());
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_llvm_block(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label_init: &str,
    prev_label_init: Option<&str>,
    regs: BTreeMap<String, BvExpr>,
    mem: LlvmMemState,
    visits: &BTreeMap<String, usize>,
    depth: usize,
    call_depth: usize,
    sym_branches: &mut usize,
) -> Result<BvExpr, String> {
    let mut ignored = Vec::new();
    let mut ignored_checks = Vec::new();
    eval_llvm_block_with_assumes(
        llvm_fns,
        blocks,
        label_init,
        prev_label_init,
        regs,
        mem,
        visits,
        depth,
        call_depth,
        sym_branches,
        BvExpr::Const(1),
        &mut ignored,
        &mut ignored_checks,
    )
    .map(|(v, _)| v)
}

#[allow(clippy::too_many_arguments)]
fn eval_llvm_block_with_assumes(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    blocks: &BTreeMap<String, Vec<String>>,
    label_init: &str,
    prev_label_init: Option<&str>,
    mut regs: BTreeMap<String, BvExpr>,
    mut mem: LlvmMemState,
    visits: &BTreeMap<String, usize>,
    mut depth: usize,
    call_depth: usize,
    sym_branches: &mut usize,
    path_cond: BvExpr,
    no_trap_assumes: &mut Vec<BvExpr>,
    emitted_assume_checks: &mut Vec<BvExpr>,
) -> Result<(BvExpr, LlvmMemState), String> {
    let mut cur_label = label_init.to_string();
    let mut prev_label_owned: Option<String> = prev_label_init.map(str::to_string);
    let mut next_vis = visits.clone();
    'cfg: loop {
    let label = cur_label.as_str();
    let prev_label = prev_label_owned.as_deref();
    let cur_visits = next_vis.get(label).copied().unwrap_or(0);
    if depth > MAX_TV_DEPTH || cur_visits >= MAX_TV_BLOCK_VISITS {
        return Err(format!("unbounded LLVM CFG loop at `%{}` outside bounded TV subset", label));
    }
    let lines = blocks
        .get(label)
        .ok_or_else(|| format!("missing LLVM block `%{}`", label))?;
    next_vis.insert(label.to_string(), cur_visits + 1);

    // Snapshot incoming register environment for simultaneous parallel-`phi` evaluation at block entry.
    let mut idx = 0usize;
    let has_leading_phi = lines.first().is_some_and(|l| l.contains(" = phi "));
    if has_leading_phi {
        let pred = prev_label
            .ok_or_else(|| format!("phi in entry block `%{}` without predecessor", label))?;
        let entry_regs = regs.clone();
        let mut phi_updates: Vec<(String, BvExpr)> = Vec::new();
        while idx < lines.len() {
            let raw_line = &lines[idx];
            let line = raw_line.split(", !").next().unwrap_or(raw_line).trim();
            if let Some((lhs_raw, rhs_raw)) = line.split_once(" = ")
                && let Some(rest) = rhs_raw.trim().strip_prefix("phi ")
            {
                let mut found_val = None;
                for seg in rest.split('[') {
                    if let Some(inner) = seg.split(']').next() {
                        if let Some((val_part, lbl_part)) = inner.split_once(',') {
                            if lbl_part.trim().strip_prefix('%') == Some(pred) {
                                found_val = Some(parse_llvm_operand(val_part.trim(), &entry_regs)?);
                                break;
                            }
                        }
                    }
                }
                let v = found_val
                    .ok_or_else(|| format!("phi `{}` missing incoming pred `%{}`", line, pred))?;
                phi_updates.push((lhs_raw.trim().to_string(), v));
                idx += 1;
                continue;
            }
            break;
        }
        for (dst, v) in phi_updates {
            regs.insert(dst, v);
        }
    }

    while idx < lines.len() {
        let raw_line = &lines[idx];
        idx += 1;
        // Strip trailing metadata `, !tbaa ...` / `, !dbg ...`
        let line = raw_line.split(", !").next().unwrap_or(raw_line).trim();
        let line_no_tail = line
            .strip_prefix("tail ")
            .or_else(|| line.strip_prefix("musttail "))
            .unwrap_or(line);
        if line_no_tail.starts_with("call void @llvm.assume(") {
            // NEVER blindly assume LLVM IR `@llvm.assume(i1 %cond)` (which would allow vacuous
            // proofs on UB assumes!). Instead, record `(path_cond => cond != 0)` as a PROOF
            // OBLIGATION verified against source `FnDecl.requires` + non-trapping path guards!
            if let Some((_, cargs)) = parse_llvm_direct_call(line_no_tail, &regs)?
                && cargs.len() == 1
            {
                let obligation = BvExpr::Ite(
                    Box::new(path_cond.clone()),
                    Box::new(BvExpr::Cmp(
                        "ne",
                        Box::new(cargs[0].clone()),
                        Box::new(BvExpr::Const(0)),
                    )),
                    Box::new(BvExpr::Const(1)),
                )
                .simplify();
                if obligation != BvExpr::Const(1) && !emitted_assume_checks.contains(&obligation) {
                    emitted_assume_checks.push(obligation);
                }
            }
            continue;
        }
        if line_no_tail.starts_with("call void @llvm.lifetime.")
            || line_no_tail.starts_with("call void @llvm.dbg.")
            || line_no_tail.starts_with("call void @__tn_rc_inc(")
            || line_no_tail.starts_with("call void @__tn_rc_dec(")
            || line_no_tail.starts_with("call void @taut_rc_inc(")
            || line_no_tail.starts_with("call void @taut_rc_dec(")
            || line_no_tail.starts_with("call void @__tn_rc_set_rc_mask(")
            || line_no_tail.starts_with("call void @__tn_assume_unique(")
        {
            continue;
        }
        if line.starts_with("call void @__tn_slot_set_prim(")
            || line.starts_with("call void @__tn_slot_set(")
            || line.starts_with("call void @__tn_slot_set_rc(")
            || line.starts_with("call void @__tn_list_set_prim_unchecked(")
            || line.starts_with("call void @__tn_list_set_prim_nonnull(")
            || line.starts_with("call void @__tn_list_set_prim(")
        {
            if let Some((_, cargs)) = parse_llvm_direct_call(line, &regs)? {
                if cargs.len() == 3 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            mem.enum_slots.insert((*hid, *sidx), cargs[2].clone());
                            if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                                mem.slots.insert(
                                    LlvmMemState::slot_key(&base, off + 5 + *sidx),
                                    cargs[2].clone(),
                                );
                            }
                            continue;
                        } else if let Some(&llen) = mem.list_lens.get(hid) {
                            for idx_i in 0..llen {
                                if let Some(old_v) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                    let cond = BvExpr::Cmp(
                                        "eq",
                                        Box::new(cargs[1].clone()),
                                        Box::new(BvExpr::Const(idx_i)),
                                    );
                                    let nv = BvExpr::Ite(
                                        Box::new(cond),
                                        Box::new(cargs[2].clone()),
                                        Box::new(old_v),
                                    )
                                    .simplify();
                                    mem.enum_slots.insert((*hid, idx_i), nv);
                                }
                            }
                            continue;
                        }
                    }
                }
            }
        }
        if line == "unreachable" {
            return Ok((BvExpr::Const(0), mem));
        }
        if let Some(rest) = line.strip_prefix("ret ") {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.first() == Some(&"void") {
                return Ok((BvExpr::Const(0), mem));
            }
            if toks.len() >= 2 {
                let val_tok = toks.last().copied().unwrap_or(toks[1]);
                let rv = parse_llvm_operand(val_tok, &regs)?.simplify();
                return Ok((rv, mem));
            }
            return Err(format!("malformed LLVM ret: `{}`", line));
        }
        if let Some(rest) = line.strip_prefix("br label %") {
            let tgt = rest.trim().to_string();
            prev_label_owned = Some(cur_label);
            cur_label = tgt;
            depth += 1;
            continue 'cfg;
        }
        if let Some(rest) = line.strip_prefix("br i1 ") {
            // `br i1 %c, label %t, label %e`
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() != 3 {
                return Err(format!("malformed LLVM conditional br: `{}`", line));
            }
            let c = parse_llvm_operand(parts[0], &regs)?.simplify();
            let t_lbl = parts[1]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[1]))?;
            let e_lbl = parts[2]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad br target `{}`", parts[2]))?;
            if is_llvm_overflow_trap_block(blocks, t_lbl) && !is_llvm_overflow_trap_block(blocks, e_lbl) {
                if call_depth == 0 {
                    // Alive2 refinement: non-trapping path assumes `path_cond => (c == 0)`.
                    let guard = BvExpr::Ite(
                        Box::new(path_cond.clone()),
                        Box::new(BvExpr::BoolNot(Box::new(c))),
                        Box::new(BvExpr::Const(1)),
                    )
                    .simplify();
                    if guard != BvExpr::Const(1) {
                        no_trap_assumes.push(guard);
                    }
                }
                prev_label_owned = Some(cur_label);
                cur_label = e_lbl.to_string();
                depth += 1;
                continue 'cfg;
            }
            if is_llvm_overflow_trap_block(blocks, e_lbl) && !is_llvm_overflow_trap_block(blocks, t_lbl) {
                if call_depth == 0 {
                    // Alive2 refinement: non-trapping path assumes `path_cond => (c != 0)`.
                    let guard = BvExpr::Ite(
                        Box::new(path_cond.clone()),
                        Box::new(BvExpr::Cmp("ne", Box::new(c), Box::new(BvExpr::Const(0)))),
                        Box::new(BvExpr::Const(1)),
                    )
                    .simplify();
                    if guard != BvExpr::Const(1) {
                        no_trap_assumes.push(guard);
                    }
                }
                prev_label_owned = Some(cur_label);
                cur_label = t_lbl.to_string();
                depth += 1;
                continue 'cfg;
            }
            if let BvExpr::Const(v) = c {
                let tgt = if v != 0 { t_lbl } else { e_lbl }.to_string();
                prev_label_owned = Some(cur_label);
                cur_label = tgt;
                depth += 1;
                continue 'cfg;
            }
            *sym_branches += 1;
            if *sym_branches > MAX_TV_SYM_BRANCHES {
                return Err(format!("symbolic branch budget exceeded at `%{}`", label));
            }
            let then_path = BvExpr::Ite(
                Box::new(path_cond.clone()),
                Box::new(c.clone()),
                Box::new(BvExpr::Const(0)),
            )
            .simplify();
            let else_path = BvExpr::Ite(
                Box::new(path_cond),
                Box::new(BvExpr::BoolNot(Box::new(c.clone()))),
                Box::new(BvExpr::Const(0)),
            )
            .simplify();
            let (tv, mem_t) = eval_llvm_block_with_assumes(llvm_fns, blocks, t_lbl, Some(label), regs.clone(), mem.clone(), &next_vis, depth + 1, call_depth, sym_branches, then_path, no_trap_assumes, emitted_assume_checks)?;
            mem.merge_heap_from(&mem_t);
            let (ev, mem_e) = eval_llvm_block_with_assumes(llvm_fns, blocks, e_lbl, Some(label), regs, mem.clone(), &next_vis, depth + 1, call_depth, sym_branches, else_path, no_trap_assumes, emitted_assume_checks)?;
            mem.merge_heap_from(&mem_e);
            return Ok((BvExpr::Ite(Box::new(c), Box::new(tv), Box::new(ev)), mem));
        }
        if let Some(rest) = line.strip_prefix("switch ") {
            // Multi-arm LLVM `switch i64 %val, label %def [ i64 k1, label %b1 ... ]`
            let mut full = rest.to_string();
            while !full.contains(']') && idx < lines.len() {
                full.push(' ');
                full.push_str(lines[idx].trim());
                idx += 1;
            }
            let Some((head, body_with_close)) = full.split_once('[') else {
                return Err(format!("malformed LLVM switch: `{}`", full));
            };
            let body = body_with_close.split(']').next().unwrap_or("").trim();
            let head_parts: Vec<&str> = head.split(',').map(|s| s.trim()).collect();
            if head_parts.len() != 2 {
                return Err(format!("malformed LLVM switch header: `{}`", head));
            }
            let val_tok = head_parts[0]
                .split_whitespace()
                .nth(1)
                .ok_or_else(|| format!("malformed switch scrutinee: `{}`", head))?;
            let scrut = parse_llvm_operand(val_tok, &regs)?.simplify();
            let def_lbl = head_parts[1]
                .strip_prefix("label %")
                .ok_or_else(|| format!("bad switch default `{}`", head_parts[1]))?
                .trim();
            // Parse pairs `i64 <k>, label %<lbl>`
            let body_toks: Vec<&str> = body.split_whitespace().collect();
            let mut cases: Vec<(i64, String)> = Vec::new();
            let mut bi = 0usize;
            while bi + 3 < body_toks.len() {
                let k_str = body_toks[bi + 1].trim_end_matches(',');
                let k = k_str
                    .parse::<i64>()
                    .map_err(|_| format!("bad switch case int `{}`", k_str))?;
                let lbl = body_toks[bi + 3]
                    .strip_prefix('%')
                    .ok_or_else(|| format!("bad switch target `{}`", body_toks[bi + 3]))?;
                cases.push((k, lbl.to_string()));
                bi += 4;
            }
            if let BvExpr::Const(kv) = scrut {
                let tgt = cases
                    .iter()
                    .find(|(k, _)| *k == kv)
                    .map(|(_, l)| l.as_str())
                    .unwrap_or(def_lbl)
                    .to_string();
                prev_label_owned = Some(cur_label);
                cur_label = tgt;
                depth += 1;
                continue 'cfg;
            }
            *sym_branches += cases.len();
            if *sym_branches > MAX_TV_SYM_BRANCHES {
                return Err(format!("symbolic branch budget exceeded in switch at `%{}`", label));
            }
            let mut def_path = path_cond.clone();
            for (k, _) in &cases {
                let ne_k = BvExpr::Cmp("ne", Box::new(scrut.clone()), Box::new(BvExpr::Const(*k)));
                def_path = BvExpr::Ite(Box::new(def_path), Box::new(ne_k), Box::new(BvExpr::Const(0))).simplify();
            }
            let (mut acc, def_mem) = eval_llvm_block_with_assumes(
                llvm_fns,
                blocks,
                def_lbl,
                Some(label),
                regs.clone(),
                mem.clone(),
                &next_vis,
                depth + 1,
                call_depth,
                sym_branches,
                def_path,
                no_trap_assumes,
                emitted_assume_checks,
            )?;
            mem.merge_heap_from(&def_mem);
            for (k, clbl) in cases.into_iter().rev() {
                let cond = BvExpr::Cmp("eq", Box::new(scrut.clone()), Box::new(BvExpr::Const(k)));
                let arm_path = BvExpr::Ite(
                    Box::new(path_cond.clone()),
                    Box::new(cond.clone()),
                    Box::new(BvExpr::Const(0)),
                )
                .simplify();
                let (arm_v, arm_mem) = eval_llvm_block_with_assumes(
                    llvm_fns,
                    blocks,
                    &clbl,
                    Some(label),
                    regs.clone(),
                    mem.clone(),
                    &next_vis,
                    depth + 1,
                    call_depth,
                    sym_branches,
                    arm_path,
                    no_trap_assumes,
                    emitted_assume_checks,
                )?;
                mem.merge_heap_from(&arm_mem);
                acc = BvExpr::Ite(Box::new(cond), Box::new(arm_v), Box::new(acc));
            }
            return Ok((acc, mem));
        }
        if let Some(rest) = line.strip_prefix("store ") {
            // `store i64 %v, ptr %slot`
            let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
            if parts.len() >= 2 {
                let val_tok = parts[0]
                    .split_whitespace()
                    .nth(1)
                    .ok_or_else(|| format!("malformed store val: `{}`", line))?;
                let ptr_tok = parts[1]
                    .split_whitespace()
                    .nth(1)
                    .ok_or_else(|| format!("malformed store ptr: `{}`", line))?;
                let v = parse_llvm_operand(val_tok, &regs)?;
                mem.store_ptr(ptr_tok, v);
                continue;
            }
        }
        if let Some((lhs_raw, rhs_raw)) = line.split_once(" = ") {
            let dst = lhs_raw.trim().to_string();
            let rhs = rhs_raw.trim();
            if let Some(ov_res) = try_eval_llvm_overflow_op_with_flag(rhs, &regs, true) {
                let (val, ov_flag) = ov_res?;
                if let Some(fv) = ov_flag {
                    regs.insert(format!("{}__ov_flag", dst), fv);
                }
                regs.insert(dst, val);
                continue;
            }
            if rhs.starts_with("alloca ") {
                mem.ptr_map.insert(dst.clone(), (dst.clone(), 0));
                mem.slots.entry(dst).or_insert(BvExpr::Const(0));
                continue;
            }
            if rhs.starts_with("getelementptr") {
                let loc = eval_llvm_gep(rhs, &mem, &regs)?;
                mem.ptr_map.insert(dst, loc);
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("ptrtoint ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    if let Some(tag_str) = toks[1].strip_prefix("@.unit_enum.") {
                        if let Ok(tag) = tag_str.parse::<i64>() {
                            let hid = mem.alloc_handle((toks[1].to_string(), 0));
                            mem.enum_tags.insert(hid, tag);
                            regs.insert(dst, BvExpr::Const(hid));
                            continue;
                        }
                    }
                    let loc = mem.resolve_ptr(toks[1]);
                    let hid = mem.alloc_handle(loc);
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("inttoptr ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    if let BvExpr::Const(hid) = parse_llvm_operand(toks[1], &regs)?.simplify() {
                        if let Some(loc) = mem.ptr_handles.get(&hid).cloned() {
                            mem.ptr_map.insert(dst, loc);
                            continue;
                        }
                        if let Some((&base_id, (base, off))) = mem.ptr_handles.range(..=hid).next_back() {
                            let delta = hid.wrapping_sub(base_id);
                            if (0..0x1_0000).contains(&delta) && delta % 8 == 0 {
                                mem.ptr_map.insert(dst, (base.clone(), *off + delta / 8));
                                continue;
                            }
                        }
                    }
                    return Err(format!("unresolved inttoptr handle in `{}`", line));
                }
            }
            if let Some((sym, cargs)) = parse_llvm_direct_call(rhs, &regs)? {
                if matches!(sym.as_str(), "__tn_rc_inc" | "taut_rc_inc") && cargs.len() == 1 {
                    regs.insert(dst, cargs[0].clone());
                    continue;
                }
                if sym == "taut_rc_alloc" && cargs.len() >= 2 {
                    if let (BvExpr::Const(tag), BvExpr::Const(nfields)) = (&cargs[0], &cargs[1]) {
                        let base = format!("@enum_{}", mem.next_ptr_id.unsigned_abs());
                        let hid = mem.alloc_handle((base, 0));
                        mem.enum_tags.insert(hid, *tag);
                        mem.list_lens.insert(hid, *nfields);
                        regs.insert(dst, BvExpr::Const(hid));
                        continue;
                    }
                }
                if sym == "__tn_rc_ensure_unique" && cargs.len() == 1 {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        let base = format!("@cow_{}", mem.next_ptr_id.unsigned_abs());
                        let new_hid = mem.alloc_handle((base.clone(), 0));
                        if let Some(&tg) = mem.enum_tags.get(old_hid) {
                            mem.enum_tags.insert(new_hid, tg);
                        }
                        if let Some((old_base, old_off)) = mem.ptr_handles.get(old_hid).cloned() {
                            for sidx in 0..32 {
                                if let Some(v) = mem
                                    .slots
                                    .get(&LlvmMemState::slot_key(&old_base, old_off + 5 + sidx))
                                    .cloned()
                                {
                                    mem.slots
                                        .insert(LlvmMemState::slot_key(&base, 5 + sidx), v.clone());
                                    mem.enum_slots.insert((new_hid, sidx), v);
                                }
                            }
                        }
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            mem.list_lens.insert(new_hid, ll);
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                }
                            }
                        }
                        regs.insert(dst, BvExpr::Const(new_hid));
                        continue;
                    }
                }
                if matches!(sym.as_str(), "taut_list_filled" | "__tn_list_filled") && cargs.len() >= 2 {
                    if let BvExpr::Const(n) = &cargs[0]
                        && (0..=64).contains(n)
                    {
                        let base = format!("@listfill_{}", mem.next_ptr_id.unsigned_abs());
                        let hid = mem.alloc_handle((base, 0));
                        mem.list_lens.insert(hid, *n);
                        for idx_i in 0..*n {
                            mem.enum_slots.insert((hid, idx_i), cargs[1].clone());
                        }
                        regs.insert(dst, BvExpr::Const(hid));
                        continue;
                    }
                }
                if sym == "__tn_rc_len" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(hid) {
                            regs.insert(dst, BvExpr::Const(ll));
                            continue;
                        }
                    }
                }
                if sym == "__tn_list_push" && cargs.len() == 2 {
                    if let BvExpr::Const(old_hid) = &cargs[0] {
                        if let Some(&ll) = mem.list_lens.get(old_hid) {
                            let base = format!("@listpush_{}", mem.next_ptr_id.unsigned_abs());
                            let new_hid = mem.alloc_handle((base, 0));
                            if let Some(&tg) = mem.enum_tags.get(old_hid) {
                                mem.enum_tags.insert(new_hid, tg);
                            }
                            for idx_i in 0..ll {
                                if let Some(v) = mem.enum_slots.get(&(*old_hid, idx_i)).cloned() {
                                    mem.enum_slots.insert((new_hid, idx_i), v);
                                }
                            }
                            mem.enum_slots.insert((new_hid, ll), cargs[1].clone());
                            mem.list_lens.insert(new_hid, ll + 1);
                            regs.insert(dst, BvExpr::Const(new_hid));
                            continue;
                        }
                    }
                }
                if matches!(
                    sym.as_str(),
                    "__tn_list_get" | "__tn_list_get_unchecked" | "__tn_list_get_nonnull"
                ) && cargs.len() == 2
                {
                    if let BvExpr::Const(hid) = &cargs[0] {
                        if let BvExpr::Const(sidx) = &cargs[1] {
                            if let Some(v) = mem.enum_slots.get(&(*hid, *sidx)).cloned() {
                                regs.insert(dst, v);
                                continue;
                            }
                        } else if let Some(&ll) = mem.list_lens.get(hid) {
                            if ll > 0 {
                                if let Some(mut acc) = mem.enum_slots.get(&(*hid, ll - 1)).cloned() {
                                    let mut ok_all = true;
                                    for idx_i in (0..ll - 1).rev() {
                                        if let Some(sv) = mem.enum_slots.get(&(*hid, idx_i)).cloned() {
                                            let cond = BvExpr::Cmp(
                                                "eq",
                                                Box::new(cargs[1].clone()),
                                                Box::new(BvExpr::Const(idx_i)),
                                            );
                                            acc = BvExpr::Ite(
                                                Box::new(cond),
                                                Box::new(sv),
                                                Box::new(acc),
                                            )
                                            .simplify();
                                        } else {
                                            ok_all = false;
                                            break;
                                        }
                                    }
                                    if ok_all {
                                        regs.insert(dst, acc);
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                if matches!(sym.as_str(), "__tn_rc_tag" | "taut_rc_get_tag") && cargs.len() == 1 {
                    if let Some(tag_expr) = eval_llvm_sym_handle(&cargs[0].clone().simplify(), &|hid| {
                        if hid == 0 {
                            return Some(BvExpr::Const(-1));
                        }
                        mem.enum_tags.get(&hid).copied().map(BvExpr::Const).or_else(|| {
                            mem.ptr_handles.get(&hid).and_then(|(base, off)| {
                                mem.slots
                                    .get(&LlvmMemState::slot_key(base, off + 1))
                                    .cloned()
                            })
                        })
                    }) {
                        regs.insert(dst, tag_expr);
                        continue;
                    }
                }
                if sym == "__tn_slot_get" && cargs.len() == 2 {
                    if let BvExpr::Const(sidx) = &cargs[1] {
                        let sidx = *sidx;
                        if let Some(val_expr) =
                            eval_llvm_sym_handle_partial(&cargs[0].clone().simplify(), &|hid| {
                                if let Some(v) = mem.enum_slots.get(&(hid, sidx)).cloned() {
                                    return Some(v);
                                }
                                if let Some((base, off)) = mem.ptr_handles.get(&hid).cloned() {
                                    if let Some(v) = mem
                                        .slots
                                        .get(&LlvmMemState::slot_key(&base, off + 5 + sidx))
                                        .cloned()
                                    {
                                        return Some(v);
                                    }
                                }
                                None
                            })
                        {
                            regs.insert(dst, val_expr);
                            continue;
                        }
                    }
                }
                if (sym == "taut_cstruct_alloc" && cargs.len() == 1)
                    || (sym == "taut_cstruct_alloc_aligned" && cargs.len() == 2)
                {
                    let base = format!("@cstruct_{}", mem.next_ptr_id.unsigned_abs());
                    let hid = mem.alloc_handle((base, 0));
                    if let BvExpr::Const(bytes) = &cargs[0] {
                        mem.list_lens.insert(hid, *bytes / 8);
                    }
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
                if sym == "__tn_cstruct_data_ptr" && cargs.len() == 1 {
                    if let BvExpr::Const(hid) = &cargs[0]
                        && let Some((base, off)) = mem.ptr_handles.get(hid).cloned()
                        && base.starts_with("%stka_")
                    {
                        let data_hid = mem.alloc_handle((base, off + 5));
                        regs.insert(dst, BvExpr::Const(data_hid));
                        continue;
                    }
                    regs.insert(dst, cargs[0].clone());
                    continue;
                }
                if sym == "__tn_record_new" {
                    let base = format!("@heaprec_{}", mem.next_ptr_id.unsigned_abs());
                    let hid = mem.alloc_handle((base, 0));
                    regs.insert(dst, BvExpr::Const(hid));
                    continue;
                }
                if sym == "__tn_record_get" && cargs.len() == 2 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            if let Some(v) = mem.slots.get(&LlvmMemState::slot_key(&base, off + 5 + *fidx)).cloned() {
                                regs.insert(dst, v);
                                continue;
                            }
                        }
                    }
                }
                if sym == "__tn_record_set" && cargs.len() == 3 {
                    if let (BvExpr::Const(hid), BvExpr::Const(fidx)) = (&cargs[0], &cargs[1]) {
                        if let Some((base, off)) = mem.ptr_handles.get(hid).cloned() {
                            mem.slots.insert(LlvmMemState::slot_key(&base, off + 5 + *fidx), cargs[2].clone());
                            regs.insert(dst, BvExpr::Const(0));
                            continue;
                        }
                    }
                }
                if let Some(iv) = try_eval_llvm_intrinsic(&sym, &cargs) {
                    regs.insert(dst, iv);
                    continue;
                }
                if call_depth < MAX_TV_CALL_DEPTH {
                    if let Some(callee_fn) = llvm_fns.get(&sym) {
                        if callee_fn.params.len() == cargs.len() {
                            let mut cregs = BTreeMap::new();
                            for (p, av) in callee_fn.params.iter().zip(cargs.into_iter()) {
                                cregs.insert(p.clone(), av);
                            }
                            let mut cmem = mem.clone();
                            cmem.ptr_map.clear();
                            let (res, cmem_out) = eval_llvm_block_with_assumes(
                                llvm_fns,
                                &callee_fn.blocks,
                                &callee_fn.entry_lbl,
                                None,
                                cregs,
                                cmem,
                                &BTreeMap::new(),
                                0,
                                call_depth + 1,
                                sym_branches,
                                path_cond.clone(),
                                no_trap_assumes,
                                emitted_assume_checks,
                            )?;
                            mem.merge_heap_from(&cmem_out);
                            regs.insert(dst, res.simplify());
                            continue;
                        }
                    }
                }
                return Err(format!("unsupported LLVM call `@{}` in TV subset", sym));
            }
            if rhs.starts_with("load atomic ") && rhs.contains("@taut_preempt_flag") {
                // Cooperative scheduler safepoint poll has no pure scalar effect on function return value.
                regs.insert(dst, BvExpr::Const(0));
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("insertvalue ") {
                // `insertvalue { ... } <agg>, <ty> <val>, <idx>`
                if let Some(rb) = rest.find('}') {
                    let after_ty = rest[rb + 1..].trim();
                    let parts: Vec<&str> = after_ty.split(',').map(|s| s.trim()).collect();
                    if parts.len() == 3 {
                        let agg_tok = parts[0];
                        let val_tok = parts[1].split_whitespace().last().unwrap_or("");
                        if let Ok(idx_i) = parts[2].parse::<i64>() {
                            let val = parse_llvm_operand(val_tok, &regs)?.simplify();
                            let base = format!("@agg_{}", mem.next_ptr_id.unsigned_abs());
                            let new_hid = mem.alloc_handle((base, 0));
                            if let Ok(BvExpr::Const(old_hid)) =
                                parse_llvm_operand(agg_tok, &regs).map(BvExpr::simplify)
                            {
                                let existing: Vec<(i64, BvExpr)> = mem
                                    .enum_slots
                                    .range((old_hid, i64::MIN)..=(old_hid, i64::MAX))
                                    .map(|(&(_, k), v)| (k, v.clone()))
                                    .collect();
                                for (k, v) in existing {
                                    mem.enum_slots.insert((new_hid, k), v);
                                }
                            }
                            mem.enum_slots.insert((new_hid, idx_i), val);
                            regs.insert(dst, BvExpr::Const(new_hid));
                            continue;
                        }
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("extractvalue ") {
                // `extractvalue { ... } <agg>, <idx>`
                if let Some(rb) = rest.find('}') {
                    let after_ty = rest[rb + 1..].trim();
                    if let Some((agg_part, idx_part)) = after_ty.split_once(',') {
                        if let Ok(idx_i) = idx_part.trim().parse::<i64>() {
                            let agg_expr = parse_llvm_operand(agg_part.trim(), &regs)?.simplify();
                            if let Some(ev) = eval_llvm_sym_handle_partial(&agg_expr, &|hid| {
                                mem.enum_slots.get(&(hid, idx_i)).cloned()
                            }) {
                                regs.insert(dst, ev);
                                continue;
                            }
                        }
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("phi ") {
                let pred = prev_label
                    .ok_or_else(|| format!("phi in entry block `%{}` without predecessor", label))?;
                let mut found_val = None;
                for seg in rest.split('[') {
                    if let Some(inner) = seg.split(']').next() {
                        if let Some((val_part, lbl_part)) = inner.split_once(',') {
                            if lbl_part.trim().strip_prefix('%') == Some(pred) {
                                found_val = Some(parse_llvm_operand(val_part.trim(), &regs)?);
                                break;
                            }
                        }
                    }
                }
                let v = found_val
                    .ok_or_else(|| format!("phi `{}` missing incoming pred `%{}`", line, pred))?;
                regs.insert(dst, v);
                continue;
            }
            if let Some(rest) = rhs.strip_prefix("load ") {
                // `load i64, ptr %slot`
                let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
                if parts.len() >= 2 {
                    let ptr_tok = parts[1]
                        .split_whitespace()
                        .nth(1)
                        .ok_or_else(|| format!("malformed load ptr: `{}`", line))?;
                    let v = mem
                        .load_ptr(ptr_tok)
                        .ok_or_else(|| format!("load from unknown slot `{}`", ptr_tok))?;
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("freeze ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 2 {
                    let v = parse_llvm_operand(toks.last().copied().unwrap_or(""), &regs)?;
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("zext ") {
                // `zext [nneg] i1 %x to i64` or `zext [nneg] i8 %x to i64`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let mut ti = 0usize;
                while ti < toks.len() && toks[ti] == "nneg" {
                    ti += 1;
                }
                if ti + 3 < toks.len() {
                    let v = parse_llvm_operand(toks[ti + 1], &regs)?;
                    let src_bits: u8 = parse_llvm_int_bits(toks[ti]).unwrap_or(64);
                    let res = if src_bits == 1 {
                        BvExpr::Cmp("ne", Box::new(v), Box::new(BvExpr::Const(0)))
                    } else {
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_bits,
                            signed: false,
                        }
                    };
                    regs.insert(dst, res);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("sext ") {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4 {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    let src_bits: u8 = parse_llvm_int_bits(toks[0]).unwrap_or(64);
                    regs.insert(
                        dst,
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: src_bits,
                            signed: true,
                        },
                    );
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("trunc ") {
                // `trunc [nuw] [nsw] i64 %x to i32`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let mut ti = 0usize;
                while ti < toks.len() && matches!(toks[ti], "nuw" | "nsw") {
                    ti += 1;
                }
                if ti + 3 < toks.len() {
                    let v = parse_llvm_operand(toks[ti + 1], &regs)?;
                    let dst_bits: u8 = parse_llvm_int_bits(toks[ti + 3]).unwrap_or(64);
                    regs.insert(
                        dst,
                        BvExpr::CastInt {
                            expr: Box::new(v),
                            bits: dst_bits,
                            signed: false,
                        },
                    );
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("bitcast ") {
                // `bitcast i64 %x to double` or `bitcast double %x to i64`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() >= 4
                    && matches!(
                        (toks[0], toks[3]),
                        ("i64", "double") | ("double", "i64")
                    )
                {
                    let v = parse_llvm_operand(toks[1], &regs)?;
                    regs.insert(dst, v);
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("fneg ") {
                // `fneg [fast-math flags...] double %x`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos + 1 < toks.len() {
                        let v = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        regs.insert(dst, BvExpr::FpNeg(Box::new(v)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("fcmp ") {
                // `fcmp [fast-math flags...] <pred> double %a, %b`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                    if ty_pos >= 1 && ty_pos + 2 < toks.len() {
                        let pred = toks[ty_pos - 1];
                        let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                        let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                        let smt_pred = match pred {
                            "oeq" => "oeq",
                            "une" => "une",
                            "olt" => "olt",
                            "ole" => "ole",
                            "ogt" => "ogt",
                            "oge" => "oge",
                            other => return Err(format!("unsupported fcmp pred `{}`", other)),
                        };
                        regs.insert(dst, BvExpr::FpCmp(smt_pred, Box::new(a), Box::new(b)));
                        continue;
                    }
                }
            }
            if let Some(rest) = rhs.strip_prefix("icmp ") {
                // `icmp [samesign] slt i64 %a, %b`
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let mut ti = 0usize;
                while ti < toks.len() && toks[ti] == "samesign" {
                    ti += 1;
                }
                if ti + 3 < toks.len() {
                    let pred = toks[ti];
                    let bits = parse_llvm_int_bits(toks[ti + 1]).unwrap_or(64);
                    let raw_a = parse_llvm_operand(toks[ti + 2], &regs)?;
                    let raw_b = parse_llvm_operand(toks[ti + 3], &regs)?;
                    let is_signed_pred = matches!(pred, "slt" | "sle" | "sgt" | "sge");
                    let a = norm_width(raw_a, bits, is_signed_pred);
                    let b = norm_width(raw_b, bits, is_signed_pred);
                    let smt_pred = match pred {
                        "eq" => "eq",
                        "ne" => "ne",
                        "slt" => "bvslt",
                        "sle" => "bvsle",
                        "sgt" => "bvsgt",
                        "sge" => "bvsge",
                        "ult" => "bvult",
                        "ule" => "bvule",
                        "ugt" => "bvugt",
                        "uge" => "bvuge",
                        other => return Err(format!("unsupported icmp pred `{}`", other)),
                    };
                    regs.insert(dst, BvExpr::Cmp(smt_pred, Box::new(a), Box::new(b)));
                    continue;
                }
            }
            if let Some(rest) = rhs.strip_prefix("select ") {
                // `select [fast-math flags...] i1 %c, i64 %t, i64 %e`
                let parts: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
                if parts.len() == 3 {
                    let c = parse_llvm_operand(parts[0].split_whitespace().last().unwrap_or(""), &regs)?;
                    let t = parse_llvm_operand(parts[1].split_whitespace().last().unwrap_or(""), &regs)?;
                    let e = parse_llvm_operand(parts[2].split_whitespace().last().unwrap_or(""), &regs)?;
                    regs.insert(dst, BvExpr::Ite(Box::new(c), Box::new(t), Box::new(e)));
                    continue;
                }
            }
            // Binary arithmetic/bitwise ops: `<op> [nsw] [nuw] [exact] [disjoint] i64 %a, %b`
            let toks: Vec<&str> = rhs.split_whitespace().collect();
            if !toks.is_empty() {
                let op = toks[0];
                let fp_op = match op {
                    "fadd" => Some("fp.add"),
                    "fsub" => Some("fp.sub"),
                    "fmul" => Some("fp.mul"),
                    "fdiv" => Some("fp.div"),
                    _ => None,
                };
                if let Some(fop) = fp_op {
                    if let Some(ty_pos) = toks.iter().position(|&t| t == "double") {
                        if ty_pos + 2 < toks.len() {
                            let a = parse_llvm_operand(toks[ty_pos + 1], &regs)?;
                            let b = parse_llvm_operand(toks[ty_pos + 2], &regs)?;
                            regs.insert(dst, BvExpr::FpBin(fop, Box::new(a), Box::new(b)));
                            continue;
                        }
                    }
                }
                let smt_op = match op {
                    "add" => Some("bvadd"),
                    "sub" => Some("bvsub"),
                    "mul" => Some("bvmul"),
                    "sdiv" => Some("bvsdiv"),
                    "udiv" => Some("bvudiv"),
                    "srem" => Some("bvsrem"),
                    "urem" => Some("bvurem"),
                    "and" => Some("bvand"),
                    "or" => Some("bvor"),
                    "xor" => Some("bvxor"),
                    "shl" => Some("bvshl"),
                    "ashr" => Some("bvashr"),
                    "lshr" => Some("bvlshr"),
                    _ => None,
                };
                if let Some(sop) = smt_op {
                    // Skip flags `nsw`, `nuw`, `exact`, `disjoint` until type token `i64`/`i32`...
                    let mut ti = 1usize;
                    while ti < toks.len()
                        && matches!(toks[ti], "nsw" | "nuw" | "exact" | "disjoint")
                    {
                        ti += 1;
                    }
                    if ti + 2 < toks.len() {
                        let bits = parse_llvm_int_bits(toks[ti]).unwrap_or(64);
                        let raw_a = parse_llvm_operand(toks[ti + 1], &regs)?;
                        let raw_b = parse_llvm_operand(toks[ti + 2], &regs)?;
                        let (a, b) = if bits < 64 {
                            let signed_inputs = matches!(sop, "bvashr" | "bvsdiv" | "bvsrem");
                            (
                                norm_width(raw_a, bits, signed_inputs),
                                norm_width(raw_b, bits, signed_inputs),
                            )
                        } else {
                            (raw_a, raw_b)
                        };
                        let res = BvExpr::Bin(sop, Box::new(a), Box::new(b));
                        regs.insert(dst, norm_width(res, bits, false));
                        continue;
                    }
                }
            }
            return Err(format!("unsupported LLVM instruction in TV subset: `{}`", line));
        }
        return Err(format!("unsupported LLVM statement in TV subset: `{}`", line));
    }
    return Err(format!("LLVM block `%{}` fell through without terminator", label));
    }
}

pub(super) fn encode_llvm_fn_full(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    sym: &str,
) -> Result<(BvExpr, Vec<BvExpr>, Vec<BvExpr>), String> {
    let f = llvm_fns
        .get(sym)
        .ok_or_else(|| format!("LLVM function `@{}` not found in IR", sym))?;
    let mut regs = BTreeMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        regs.insert(p.clone(), BvExpr::Param(idx));
    }
    let mut sym_branches: usize = 0;
    let mut no_trap_assumes = Vec::new();
    let mut emitted_assume_checks = Vec::new();
    let (expr, _) = eval_llvm_block_with_assumes(
        llvm_fns,
        &f.blocks,
        &f.entry_lbl,
        None,
        regs,
        LlvmMemState::new(),
        &BTreeMap::new(),
        0,
        0,
        &mut sym_branches,
        BvExpr::Const(1),
        &mut no_trap_assumes,
        &mut emitted_assume_checks,
    )?;
    Ok((expr, no_trap_assumes, emitted_assume_checks))
}

#[allow(dead_code)]
pub(super) fn encode_llvm_fn_with_assumes(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    sym: &str,
) -> Result<(BvExpr, Vec<BvExpr>), String> {
    let (expr, assumes, _) = encode_llvm_fn_full(llvm_fns, sym)?;
    Ok((expr, assumes))
}

#[allow(dead_code)]
pub(super) fn encode_llvm_fn(
    llvm_fns: &BTreeMap<String, TvLlvmFn>,
    sym: &str,
) -> Result<BvExpr, String> {
    encode_llvm_fn_with_assumes(llvm_fns, sym).map(|(e, _)| e)
}

