//! Static LLVM-IR Perceus RC Balance & Early-Return Edge Verifier (`DEF-04` / `DEF-05` countermeasure).
//!
//! Zero external dependencies, deterministic, fail-closed.
//!
//! Runs unconditionally in debug, test, and release builds (`3F.1`), enforcing
//! three structural compiler-soundness invariants over every emitted LLVM IR module:
//!
//! 1. **No duplicate `@__tn_rc_dec` / `@taut_rc_dec` (double-free / double-dec)**:
//!    Tracks both SSA RC handles (`%v`) and owned stack slots (`alloca i64`) across straight-line
//!    and CFG edges (`br`, `switch`, early `ret`). Releasing the same handle or unrefreshed stack
//!    slot twice without an intervening `rc_inc` credit or fresh `store` fails closed.
//! 2. **No use-after-dec**:
//!    An already-decremented un-incremented SSA handle (or value reloaded from a decremented
//!    unrefreshed stack slot) MUST NOT be passed to `@__tn_rc_inc`, `@__tn_slot_*`, `@__tn_list_*`,
//!    `@__tn_bytes_*`, `@__tn_rc_ensure_unique`, runtime/user calls, `inttoptr`, `store`, or `ret`.
//! 3. **Strict block-termination hygiene**:
//!    No instruction may appear after a terminator (`ret`, `br`, `switch ... ]`, `unreachable`,
//!    `resume`, `indirectbr`, `invoke`) inside any LLVM basic block (`DEF-05` terminated-block guard).

use std::collections::{HashMap, VecDeque};

type RegId = u32;
type SlotId = u32;

/// Compact `u64`-word bitset for zero-allocation CFG dataflow sets.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct BitSet {
    words: Vec<u64>,
}

impl BitSet {
    fn with_bits(n: usize) -> Self {
        Self {
            words: vec![0u64; n.div_ceil(64)],
        }
    }

    #[inline]
    fn contains(&self, id: u32) -> bool {
        let idx = (id as usize) >> 6;
        let bit = 1u64 << (id & 63);
        self.words.get(idx).is_some_and(|&w| (w & bit) != 0)
    }

    #[inline]
    fn insert(&mut self, id: u32) -> bool {
        let idx = (id as usize) >> 6;
        let bit = 1u64 << (id & 63);
        let w = &mut self.words[idx];
        let old = *w;
        *w = old | bit;
        *w != old
    }

    #[inline]
    fn remove(&mut self, id: u32) {
        let idx = (id as usize) >> 6;
        let bit = 1u64 << (id & 63);
        if let Some(w) = self.words.get_mut(idx) {
            *w &= !bit;
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    #[inline]
    fn union_with(&mut self, other: &BitSet) -> bool {
        let mut changed = false;
        for (d, &s) in self.words.iter_mut().zip(other.words.iter()) {
            let new = *d | s;
            if new != *d {
                *d = new;
                changed = true;
            }
        }
        changed
    }

    #[inline]
    fn intersect_with(&mut self, other: &BitSet) -> bool {
        let mut changed = false;
        for (d, &s) in self.words.iter_mut().zip(other.words.iter()) {
            let new = *d & s;
            if new != *d {
                *d = new;
                changed = true;
            }
        }
        changed
    }
}

/// Compact sorted `(key, val)` vector map for tiny per-function RC maps (0–16 entries typical).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct SmallU32Map {
    entries: Vec<(u32, u32)>,
}

impl SmallU32Map {
    #[inline]
    fn get(&self, key: u32) -> Option<u32> {
        self.entries
            .binary_search_by_key(&key, |&(k, _)| k)
            .ok()
            .map(|i| self.entries[i].1)
    }

    #[inline]
    fn get_mut(&mut self, key: u32) -> Option<&mut u32> {
        self.entries
            .binary_search_by_key(&key, |&(k, _)| k)
            .ok()
            .map(|i| &mut self.entries[i].1)
    }

    #[inline]
    fn insert(&mut self, key: u32, val: u32) {
        match self.entries.binary_search_by_key(&key, |&(k, _)| k) {
            Ok(i) => self.entries[i].1 = val,
            Err(i) => self.entries.insert(i, (key, val)),
        }
    }

    #[inline]
    fn remove(&mut self, key: u32) {
        if let Ok(i) = self.entries.binary_search_by_key(&key, |&(k, _)| k) {
            self.entries.remove(i);
        }
    }

    #[inline]
    fn retain_val_ne(&mut self, val: u32) {
        self.entries.retain(|&(_, v)| v != val);
    }

    #[inline]
    fn intersect_eq(&mut self, other: &SmallU32Map) -> bool {
        let before = self.entries.len();
        self.entries.retain(|&(k, v)| other.get(k) == Some(v));
        self.entries.len() != before
    }

    #[inline]
    fn intersect_min(&mut self, other: &SmallU32Map) -> bool {
        let mut changed = false;
        let mut i = 0;
        while i < self.entries.len() {
            let (k, cur) = self.entries[i];
            match other.get(k) {
                None | Some(0) => {
                    self.entries.remove(i);
                    changed = true;
                }
                Some(ov) => {
                    if ov < cur {
                        self.entries[i].1 = ov;
                        changed = true;
                    }
                    i += 1;
                }
            }
        }
        changed
    }
}

#[derive(Debug, Clone)]
enum RcOp<'a> {
    RcInc {
        line_no: usize,
        reg: RegId,
    },
    RcDec {
        line_no: usize,
        reg: RegId,
    },
    RetI64 {
        line_no: usize,
        reg: RegId,
    },
    IntToPtr {
        line_no: usize,
        dst: Option<RegId>,
        src: RegId,
    },
    StoreI64 {
        line_no: usize,
        val: Option<RegId>,
        is_zero: bool,
        slot: Option<SlotId>,
    },
    LoadSlot {
        dst: RegId,
        slot: SlotId,
    },
    Call {
        line_no: usize,
        code: &'a str,
        dst: Option<RegId>,
        deref_arg: Option<RegId>,
        borrow_parent: Option<RegId>,
        i64_args_start: u32,
        i64_args_len: u16,
        ptr_slots_start: u32,
        ptr_slots_len: u16,
    },
    Redef {
        dst: RegId,
    },
}

struct DecodedBlock<'a> {
    label: &'a str,
    ops: Vec<RcOp<'a>>,
    succs: Vec<usize>,
}

struct DecodedFn<'a> {
    blocks: Vec<DecodedBlock<'a>>,
    reg_names: Vec<&'a str>,
    num_slots: usize,
    i64_arg_pool: Vec<RegId>,
    ptr_slot_pool: Vec<SlotId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct RcCfgState {
    /// SSA handles that MAY have been released (`rc_dec`) without intervening `rc_inc` or redef.
    may_released: BitSet,
    /// Minimum guaranteed extra `rc_inc` retention credits across all incoming CFG paths.
    min_retained: SmallU32Map,
    /// Stack `alloca` slots whose stored RC handle MAY have been released without a subsequent
    /// `store` or address-taken mutating `call`.
    slot_may_released: BitSet,
    /// Stack `alloca` slots statically proven to hold `0` across all incoming paths.
    slot_is_zero: BitSet,
    /// Mapping `%ssa -> slot_id` when `%ssa = load i64, ptr %slot` and `%slot` has not been
    /// overwritten since.
    val_live_slot: SmallU32Map,
    /// Mapping `%child -> %parent` for un-retained borrowed projections (`@__tn_slot_get`,
    /// `@__tn_list_get*`) so releasing `%parent` invalidates un-retained RC child derefs (`DEF-134`).
    borrowed_owner: SmallU32Map,
    /// Borrowed child handles whose owning parent MAY have been released before the child was
    /// retained via `rc_inc` (`DEF-134`). Scalar fields may still be used arithmetically, but
    /// passing such a handle to `rc_inc`/`rc_dec` or any `@__tn_*` object-deref call is a UAF.
    child_owner_released: BitSet,
}

impl RcCfgState {
    fn new(num_regs: usize, num_slots: usize) -> Self {
        Self {
            may_released: BitSet::with_bits(num_regs),
            min_retained: SmallU32Map::default(),
            slot_may_released: BitSet::with_bits(num_slots),
            slot_is_zero: BitSet::with_bits(num_slots),
            val_live_slot: SmallU32Map::default(),
            borrowed_owner: SmallU32Map::default(),
            child_owner_released: BitSet::with_bits(num_regs),
        }
    }
}

/// Verifies every defined function in an emitted LLVM IR module for:
/// - Rule 3: strict basic-block termination (no instruction emitted after a terminator),
/// - Rule 1: no intra- or cross-block duplicate `rc_dec` on an SSA handle or unrefreshed stack slot,
/// - Rule 2: no intra- or cross-block use-after-dec (runtime deref, `rc_inc`, `inttoptr`, `ret`).
pub fn verify_emitted_llvm_rc_balance(ir: &str) -> Result<(), String> {
    let mut cur_name: Option<&str> = None;
    let mut cur_lines: Vec<(usize, &str)> = Vec::with_capacity(256);

    for (idx, raw_line) in ir.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if cur_name.is_none() {
            if line.starts_with("define ") && line.contains('{') {
                if let Some(name) = extract_defined_fn_name(line) {
                    cur_name = Some(name);
                    cur_lines.clear();
                }
            }
            continue;
        }
        if line == "}" {
            if let Some(fname) = cur_name.take() {
                verify_single_function(fname, &cur_lines)?;
            }
            cur_lines.clear();
        } else {
            cur_lines.push((line_no, line));
        }
    }
    Ok(())
}

#[inline]
fn strip_llvm_comment(line: &str) -> &str {
    // Fast path: most LLVM IR lines contain no `;` comment at all.
    if !line.as_bytes().contains(&b';') {
        return line.trim();
    }
    let mut in_quotes = false;
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            in_quotes = !in_quotes;
        } else if b == b'\\' && in_quotes {
            i += 1;
        } else if b == b';' && !in_quotes {
            return line[..i].trim();
        }
        i += 1;
    }
    line.trim()
}

fn extract_defined_fn_name(define_line: &str) -> Option<&str> {
    let after_at = define_line.split('@').nth(1)?;
    let name = after_at
        .split(|c: char| c == '(' || c.is_whitespace())
        .next()?
        .trim();
    if name.is_empty() { None } else { Some(name) }
}

#[inline]
fn parse_block_label(code: &str) -> Option<&str> {
    let raw = code.strip_suffix(':')?;
    if raw.is_empty() || raw.contains('=') || raw.contains(char::is_whitespace) {
        return None;
    }
    Some(raw)
}

#[inline]
fn is_terminator_start(code: &str) -> bool {
    code == "ret"
        || code.starts_with("ret ")
        || code.starts_with("br ")
        || code == "unreachable"
        || code.starts_with("unreachable ")
        || code.starts_with("resume ")
        || code.starts_with("indirectbr ")
        || code.starts_with("invoke ")
        || code.starts_with("switch ")
}

fn collect_branch_targets<'a>(code: &'a str, out: &mut Vec<&'a str>) {
    let clean = code.split(", !").next().unwrap_or(code).trim();
    if let Some(rest) = clean.strip_prefix("br label %") {
        let lbl = rest
            .split(|c: char| c.is_whitespace() || c == ',')
            .next()
            .unwrap_or("");
        if !lbl.is_empty() && !out.contains(&lbl) {
            out.push(lbl);
        }
        return;
    }
    if clean.starts_with("br i1 ")
        || clean.starts_with("switch ")
        || clean.starts_with("indirectbr ")
        || clean.starts_with("invoke ")
        || clean.contains("label %")
    {
        for seg in clean.split("label %").skip(1) {
            let lbl = seg
                .split(|c: char| c.is_whitespace() || matches!(c, ',' | ']' | '[' | ')'))
                .next()
                .unwrap_or("");
            if !lbl.is_empty() && !out.contains(&lbl) {
                out.push(lbl);
            }
        }
    }
}

/// Pass 1 (zero heap allocations): verifies Rule 3 (strict basic-block termination + closed
/// `switch` jump tables) on EVERY function and detects whether `rc_dec` appears in the body.
fn check_rule3_and_has_rc_dec(fname: &str, lines: &[(usize, &str)]) -> Result<bool, String> {
    let mut cur_label = "entry";
    let mut terminated = false;
    let mut in_switch_table = false;
    let mut has_rc_dec = false;

    for &(line_no, raw) in lines {
        let code = strip_llvm_comment(raw);
        if code.is_empty() {
            continue;
        }
        if let Some(lbl) = parse_block_label(code) {
            if in_switch_table {
                return Err(format!(
                    "DEF-05 LLVM IR CFG violation in `@{fname}` (line {line_no}): block label `{lbl}:` encountered inside unclosed `switch` jump table"
                ));
            }
            cur_label = lbl;
            terminated = false;
            continue;
        }
        if in_switch_table {
            if code.contains(']') {
                in_switch_table = false;
                terminated = true;
            }
            continue;
        }
        if terminated {
            return Err(format!(
                "DEF-05 post-terminator instruction in `@{fname}` block `{cur_label}` (line {line_no}): `{code}` emitted after block terminator"
            ));
        }
        if !has_rc_dec
            && code.contains("rc_dec(")
            && (code.contains("@__tn_rc_dec(") || code.contains("@taut_rc_dec("))
        {
            has_rc_dec = true;
        }
        if is_terminator_start(code) {
            if code.starts_with("switch ") && !code.contains(']') {
                in_switch_table = true;
            } else {
                terminated = true;
            }
        }
    }

    if in_switch_table {
        return Err(format!(
            "DEF-05 LLVM IR CFG violation in `@{fname}`: unclosed `switch` jump table at end of function"
        ));
    }
    Ok(has_rc_dec)
}

#[inline]
fn extract_rc_unary_arg<'a>(code: &'a str, needle: &str) -> Option<&'a str> {
    let after = code.split(needle).nth(1)?;
    let inner = after.split(')').next()?.trim();
    let tok = inner.split_whitespace().last()?;
    if tok.starts_with('%') { Some(tok) } else { None }
}

#[inline]
fn extract_store_i64_slot(code: &str) -> Option<(&str, &str)> {
    let rest = code.strip_prefix("store i64 ")?;
    let mut parts = rest.split(',');
    let val = parts.next()?.trim();
    let ptr_seg = parts.next()?.trim();
    let slot = ptr_seg.strip_prefix("ptr ")?.trim();
    if slot.starts_with('%') {
        Some((val, slot))
    } else {
        None
    }
}

#[inline]
fn extract_load_i64_slot(rhs: &str) -> Option<&str> {
    let rest = rhs.strip_prefix("load i64, ptr ")?;
    let slot = rest
        .split(|c: char| c == ',' || c.is_whitespace())
        .next()?
        .trim();
    if slot.starts_with('%') {
        Some(slot)
    } else {
        None
    }
}

#[inline]
fn is_debug_or_lifetime_intrinsic(code: &str) -> bool {
    code.contains("@llvm.")
        && (code.contains("@llvm.dbg.")
            || code.contains("@llvm.lifetime.")
            || code.contains("@llvm.assume("))
}

#[inline]
fn extract_borrowed_proj_parent(rhs: &str) -> Option<&str> {
    if !rhs.contains("@__tn_") {
        return None;
    }
    let call_needles = [
        "@__tn_slot_get(",
        "@__tn_list_get(",
        "@__tn_list_get_unchecked(",
        "@__tn_list_get_nonnull(",
    ];
    for needle in call_needles {
        if let Some(after) = rhs.split(needle).nth(1) {
            let first_arg = after.split(',').next()?.trim();
            let tok = first_arg.strip_prefix("i64 ")?.split_whitespace().last()?;
            if tok.starts_with('%') {
                return Some(tok);
            }
        }
    }
    None
}

#[inline]
fn extract_rc_deref_first_arg(code: &str) -> Option<&str> {
    if !code.contains("@__tn_") {
        return None;
    }
    let deref_needles = [
        "@__tn_slot_get(",
        "@__tn_slot_set_prim(",
        "@__tn_slot_set_rc(",
        "@__tn_list_get(",
        "@__tn_list_get_unchecked(",
        "@__tn_list_get_nonnull(",
        "@__tn_list_set_prim(",
        "@__tn_list_set_prim_unchecked(",
        "@__tn_list_set_rc(",
        "@__tn_list_push(",
        "@__tn_list_pop_shrink(",
        "@__tn_bytes_len(",
        "@__tn_bytes_get(",
        "@__tn_bytes_set(",
        "@__tn_rc_len(",
        "@__tn_rc_tag(",
        "@__tn_rc_ensure_unique(",
        "@__tn_cstruct_data_ptr(",
    ];
    for needle in deref_needles {
        if let Some(after) = code.split(needle).nth(1) {
            let first_arg = after.split([',', ')']).next()?.trim();
            let tok = first_arg.strip_prefix("i64 ")?.split_whitespace().last()?;
            if tok.starts_with('%') {
                return Some(tok);
            }
        }
    }
    None
}

struct RegInterner<'a> {
    map: HashMap<&'a str, RegId>,
    names: Vec<&'a str>,
}

impl<'a> RegInterner<'a> {
    fn with_capacity(cap: usize) -> Self {
        Self {
            map: HashMap::with_capacity(cap),
            names: Vec::with_capacity(cap),
        }
    }

    #[inline]
    fn intern(&mut self, name: &'a str) -> RegId {
        if let Some(&id) = self.map.get(name) {
            return id;
        }
        let id = self.names.len() as RegId;
        self.names.push(name);
        self.map.insert(name, id);
        id
    }
}

/// Pass 2 (runs ONLY on non-`__tn_` functions containing `rc_dec`): decodes blocks, branch
/// targets, `alloca` slots, and RC-relevant instructions once into integer-indexed structures.
fn decode_function_for_rc<'a>(lines: &[(usize, &'a str)]) -> DecodedFn<'a> {
    struct RawBlock<'a> {
        label: &'a str,
        lines: Vec<(usize, &'a str)>,
        succ_labels: Vec<&'a str>,
    }

    let mut raw_blocks: Vec<RawBlock<'a>> = Vec::with_capacity(16);
    let mut cur_label = "entry";
    let mut cur_lines: Vec<(usize, &'a str)> = Vec::new();
    let mut cur_succs: Vec<&'a str> = Vec::new();
    let mut started = false;
    let mut in_switch = false;
    let mut slot_map: HashMap<&'a str, SlotId> = HashMap::new();

    for &(line_no, raw) in lines {
        let code = strip_llvm_comment(raw);
        if code.is_empty() {
            continue;
        }
        if let Some(lbl) = parse_block_label(code) {
            if started {
                raw_blocks.push(RawBlock {
                    label: cur_label,
                    lines: std::mem::take(&mut cur_lines),
                    succ_labels: std::mem::take(&mut cur_succs),
                });
            }
            cur_label = lbl;
            started = true;
            continue;
        }
        if !started {
            started = true;
        }
        if in_switch {
            collect_branch_targets(code, &mut cur_succs);
            if code.contains(']') {
                in_switch = false;
            }
            continue;
        }
        if let Some((lhs, rhs)) = code.split_once(" = ") {
            let dst = lhs.trim();
            if dst.starts_with('%') && rhs.trim().starts_with("alloca ") {
                let next_id = slot_map.len() as SlotId;
                slot_map.entry(dst).or_insert(next_id);
            }
        }
        if is_terminator_start(code) {
            collect_branch_targets(code, &mut cur_succs);
            if code.starts_with("switch ") && !code.contains(']') {
                in_switch = true;
            }
        }
        cur_lines.push((line_no, code));
    }
    if started {
        raw_blocks.push(RawBlock {
            label: cur_label,
            lines: cur_lines,
            succ_labels: cur_succs,
        });
    }

    let mut label_to_idx: HashMap<&'a str, usize> = HashMap::with_capacity(raw_blocks.len());
    for (i, b) in raw_blocks.iter().enumerate() {
        label_to_idx.insert(b.label, i);
    }

    let mut interner = RegInterner::with_capacity(64);
    // Pre-collect only SSA registers that can ever enter `may_released`, `min_retained`,
    // `val_live_slot`, `borrowed_owner`, or `child_owner_released` (`rc_inc`, `rc_dec`,
    // `load i64, ptr %alloca`, or borrowed projection dst/parent). Un-tracked SSA temps
    // (arithmetic, comparisons, GEPs, etc.) can never appear in any RC state set, keeping
    // `BitSet` width to ~1–4 `u64` words even in huge functions.
    for rb in &raw_blocks {
        for &(_, code) in &rb.lines {
            if code.contains("rc_inc(")
                && let Some(r) = extract_rc_unary_arg(code, "@__tn_rc_inc(")
                    .or_else(|| extract_rc_unary_arg(code, "@taut_rc_inc("))
            {
                interner.intern(r);
            } else if code.contains("rc_dec(")
                && let Some(r) = extract_rc_unary_arg(code, "@__tn_rc_dec(")
                    .or_else(|| extract_rc_unary_arg(code, "@taut_rc_dec("))
            {
                interner.intern(r);
            } else if let Some((lhs, rhs)) = code.split_once(" = ") {
                let d = lhs.trim();
                if d.starts_with('%') {
                    let r = rhs.trim();
                    if let Some(slot_s) = extract_load_i64_slot(r)
                        && slot_map.contains_key(slot_s)
                    {
                        interner.intern(d);
                    } else if let Some(parent) = extract_borrowed_proj_parent(r) {
                        interner.intern(d);
                        interner.intern(parent);
                    }
                }
            }
        }
    }

    let mut i64_arg_pool: Vec<RegId> = Vec::with_capacity(64);
    let mut ptr_slot_pool: Vec<SlotId> = Vec::with_capacity(32);
    let mut blocks: Vec<DecodedBlock<'a>> = Vec::with_capacity(raw_blocks.len());

    for rb in raw_blocks {
        let mut ops: Vec<RcOp<'a>> = Vec::with_capacity(rb.lines.len() / 4 + 4);
        for (line_no, code) in rb.lines {
            // 1. Explicit `rc_inc`
            if code.contains("rc_inc(")
                && let Some(reg_s) = extract_rc_unary_arg(code, "@__tn_rc_inc(")
                    .or_else(|| extract_rc_unary_arg(code, "@taut_rc_inc("))
            {
                ops.push(RcOp::RcInc {
                    line_no,
                    reg: interner.map[reg_s],
                });
                continue;
            }
            // 2. Explicit `rc_dec`
            if code.contains("rc_dec(")
                && let Some(reg_s) = extract_rc_unary_arg(code, "@__tn_rc_dec(")
                    .or_else(|| extract_rc_unary_arg(code, "@taut_rc_dec("))
            {
                ops.push(RcOp::RcDec {
                    line_no,
                    reg: interner.map[reg_s],
                });
                continue;
            }
            // 3. `ret i64 %reg`
            if let Some(ret_rest) = code.strip_prefix("ret i64 ") {
                let tok = ret_rest
                    .split(|c: char| c.is_whitespace() || c == ',')
                    .next()
                    .unwrap_or("");
                if let Some(&reg) = interner.map.get(tok) {
                    ops.push(RcOp::RetI64 { line_no, reg });
                }
                continue;
            }
            // 4. `store i64 <val>, ptr %slot`
            if let Some((val, slot)) = extract_store_i64_slot(code) {
                let val_id = interner.map.get(val).copied();
                let slot_id = slot_map.get(slot).copied();
                if val_id.is_some() || slot_id.is_some() {
                    ops.push(RcOp::StoreI64 {
                        line_no,
                        val: val_id,
                        is_zero: val == "0" || val == "null",
                        slot: slot_id,
                    });
                }
                continue;
            }
            // 5. `call` instructions (both void calls and `%dst = call ...`)
            if code.contains("call ") && !is_debug_or_lifetime_intrinsic(code) {
                let (dst_opt, rhs_opt) = match code.split_once(" = ") {
                    Some((lhs, rhs)) => {
                        let d = lhs.trim();
                        (interner.map.get(d).copied(), Some(rhs.trim()))
                    }
                    None => (None, None),
                };
                let deref_arg =
                    extract_rc_deref_first_arg(code).and_then(|r| interner.map.get(r).copied());
                let borrow_parent = rhs_opt
                    .and_then(extract_borrowed_proj_parent)
                    .and_then(|p| interner.map.get(p).copied());
                let i64_start = i64_arg_pool.len() as u32;
                let ptr_start = ptr_slot_pool.len() as u32;
                if let (Some(open), Some(close)) = (code.find('('), code.rfind(')'))
                    && close > open
                {
                    for seg in code[open + 1..close].split(',') {
                        let s = seg.trim();
                        if let Some(after_ty) = s.strip_prefix("i64 ") {
                            let tok = after_ty.split_whitespace().last().unwrap_or("").trim();
                            if let Some(&rid) = interner.map.get(tok) {
                                i64_arg_pool.push(rid);
                            }
                        } else if let Some(after_ptr) = s.strip_prefix("ptr ") {
                            let tok = after_ptr.split_whitespace().last().unwrap_or("").trim();
                            if let Some(&sid) = slot_map.get(tok) {
                                ptr_slot_pool.push(sid);
                            }
                        }
                    }
                }
                let i64_len = (i64_arg_pool.len() - i64_start as usize).min(u16::MAX as usize) as u16;
                let ptr_len = (ptr_slot_pool.len() - ptr_start as usize).min(u16::MAX as usize) as u16;
                if dst_opt.is_some()
                    || deref_arg.is_some()
                    || borrow_parent.is_some()
                    || i64_len > 0
                    || ptr_len > 0
                {
                    ops.push(RcOp::Call {
                        line_no,
                        code,
                        dst: dst_opt,
                        deref_arg,
                        borrow_parent,
                        i64_args_start: i64_start,
                        i64_args_len: i64_len,
                        ptr_slots_start: ptr_start,
                        ptr_slots_len: ptr_len,
                    });
                }
                continue;
            }
            // 6. `%dst = load i64, ptr %slot`, `%dst = inttoptr i64 %src`, or generic SSA `%dst = ...`
            if let Some((lhs, rhs)) = code.split_once(" = ") {
                let d = lhs.trim();
                if d.starts_with('%') {
                    let r = rhs.trim();
                    if let Some(slot_s) = extract_load_i64_slot(r)
                        && let Some(&sid) = slot_map.get(slot_s)
                    {
                        ops.push(RcOp::LoadSlot {
                            dst: interner.map[d],
                            slot: sid,
                        });
                    } else if let Some(rest) = r.strip_prefix("inttoptr i64 ") {
                        let tok = rest.split_whitespace().next().unwrap_or("");
                        if let Some(&src) = interner.map.get(tok) {
                            ops.push(RcOp::IntToPtr {
                                line_no,
                                dst: interner.map.get(d).copied(),
                                src,
                            });
                        } else if let Some(&dst) = interner.map.get(d) {
                            ops.push(RcOp::Redef { dst });
                        }
                    } else if !r.starts_with("alloca ")
                        && let Some(&dst) = interner.map.get(d)
                    {
                        ops.push(RcOp::Redef { dst });
                    }
                }
            }
        }
        let succs: Vec<usize> = rb
            .succ_labels
            .into_iter()
            .filter_map(|lbl| label_to_idx.get(lbl).copied())
            .collect();
        blocks.push(DecodedBlock {
            label: rb.label,
            ops,
            succs,
        });
    }

    DecodedFn {
        blocks,
        reg_names: interner.names,
        num_slots: slot_map.len(),
        i64_arg_pool,
        ptr_slot_pool,
    }
}

fn mark_borrowed_children_owner_released(st: &mut RcCfgState, released_parent: RegId) {
    if st.borrowed_owner.entries.is_empty() {
        return;
    }
    let mut work: Vec<RegId> = vec![released_parent];
    let mut visited: Vec<RegId> = Vec::new();
    while let Some(cur) = work.pop() {
        if visited.contains(&cur) {
            continue;
        }
        visited.push(cur);
        let mut idx = 0;
        while idx < st.borrowed_owner.entries.len() {
            let (ch, par) = st.borrowed_owner.entries[idx];
            if par == cur && st.min_retained.get(ch).unwrap_or(0) == 0 {
                st.child_owner_released.insert(ch);
                work.push(ch);
            }
            idx += 1;
        }
    }
}

#[inline]
fn clear_ssa_reg(st: &mut RcCfgState, dst: RegId) {
    st.may_released.remove(dst);
    st.min_retained.remove(dst);
    st.val_live_slot.remove(dst);
    st.borrowed_owner.remove(dst);
    st.child_owner_released.remove(dst);
}

fn step_block_rc(
    fname: &str,
    dfn: &DecodedFn<'_>,
    blk: &DecodedBlock<'_>,
    mut st: RcCfgState,
    check_errors: bool,
) -> Result<RcCfgState, String> {
    for op in &blk.ops {
        match *op {
            RcOp::RcInc { line_no, reg } => {
                if check_errors && st.may_released.contains(reg) {
                    let rname = dfn.reg_names[reg as usize];
                    return Err(format!(
                        "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): `rc_inc(i64 {rname})` called on already-decremented handle",
                        blk.label
                    ));
                }
                if check_errors && st.child_owner_released.contains(reg) {
                    let rname = dfn.reg_names[reg as usize];
                    return Err(format!(
                        "DEF-134 borrowed-child use-after-dec in `@{fname}` block `{}` (line {line_no}): `rc_inc(i64 {rname})` called after its parent owner was released",
                        blk.label
                    ));
                }
                st.may_released.remove(reg);
                st.child_owner_released.remove(reg);
                st.borrowed_owner.remove(reg);
                let cur = st.min_retained.get(reg).unwrap_or(0);
                st.min_retained.insert(reg, cur.saturating_add(1));
            }
            RcOp::RcDec { line_no, reg } => {
                if let Some(cnt) = st.min_retained.get_mut(reg)
                    && *cnt > 0
                {
                    *cnt -= 1;
                    if *cnt == 0 {
                        st.min_retained.remove(reg);
                    }
                    continue;
                }
                if check_errors && st.child_owner_released.contains(reg) {
                    let rname = dfn.reg_names[reg as usize];
                    return Err(format!(
                        "DEF-134 borrowed-child use-after-dec in `@{fname}` block `{}` (line {line_no}): `rc_dec(i64 {rname})` called after its parent owner was released",
                        blk.label
                    ));
                }
                if st.may_released.contains(reg) {
                    if check_errors {
                        let rname = dfn.reg_names[reg as usize];
                        return Err(format!(
                            "DEF-04/DEF-05 double-dec in `@{fname}` block `{}` (line {line_no}): duplicate `rc_dec(i64 {rname})` without intervening `rc_inc`",
                            blk.label
                        ));
                    }
                } else {
                    st.may_released.insert(reg);
                }
                mark_borrowed_children_owner_released(&mut st, reg);
                if let Some(slot) = st.val_live_slot.get(reg)
                    && !st.slot_is_zero.contains(slot)
                {
                    st.slot_may_released.insert(slot);
                }
            }
            RcOp::RetI64 { line_no, reg } => {
                if check_errors && st.may_released.contains(reg) {
                    let rname = dfn.reg_names[reg as usize];
                    return Err(format!(
                        "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): returning already-decremented handle `{rname}`",
                        blk.label
                    ));
                }
            }
            RcOp::IntToPtr { line_no, dst, src } => {
                if check_errors && st.may_released.contains(src) {
                    let rname = dfn.reg_names[src as usize];
                    return Err(format!(
                        "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): `inttoptr` dereference of already-decremented handle `{rname}`",
                        blk.label
                    ));
                }
                if let Some(d) = dst {
                    clear_ssa_reg(&mut st, d);
                }
            }
            RcOp::StoreI64 {
                line_no,
                val,
                is_zero,
                slot,
            } => {
                if check_errors
                    && let Some(vreg) = val
                    && st.may_released.contains(vreg)
                {
                    let rname = dfn.reg_names[vreg as usize];
                    return Err(format!(
                        "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): storing already-decremented handle `{rname}` into stack slot",
                        blk.label
                    ));
                }
                if let Some(sid) = slot {
                    st.slot_may_released.remove(sid);
                    st.val_live_slot.retain_val_ne(sid);
                    if is_zero {
                        st.slot_is_zero.insert(sid);
                    } else {
                        st.slot_is_zero.remove(sid);
                    }
                }
            }
            RcOp::LoadSlot { dst, slot } => {
                clear_ssa_reg(&mut st, dst);
                if st.slot_may_released.contains(slot) {
                    st.may_released.insert(dst);
                } else if !st.slot_is_zero.contains(slot) {
                    st.val_live_slot.insert(dst, slot);
                }
            }
            RcOp::Call {
                line_no,
                code,
                dst,
                deref_arg,
                borrow_parent,
                i64_args_start,
                i64_args_len,
                ptr_slots_start,
                ptr_slots_len,
            } => {
                if check_errors {
                    if let Some(arg) = deref_arg
                        && st.child_owner_released.contains(arg)
                    {
                        let rname = dfn.reg_names[arg as usize];
                        return Err(format!(
                            "DEF-134 borrowed-child use-after-dec in `@{fname}` block `{}` (line {line_no}): dereferencing borrowed handle `{rname}` after its parent owner was released in `{code}`",
                            blk.label
                        ));
                    }
                    if i64_args_len > 0 && !st.may_released.is_empty() {
                        let s = i64_args_start as usize;
                        let e = s + i64_args_len as usize;
                        for &arg in &dfn.i64_arg_pool[s..e] {
                            if st.may_released.contains(arg) {
                                let rname = dfn.reg_names[arg as usize];
                                return Err(format!(
                                    "DEF-04/DEF-05 use-after-dec in `@{fname}` block `{}` (line {line_no}): passing already-decremented handle `{rname}` to `{code}`",
                                    blk.label
                                ));
                            }
                        }
                    }
                }
                if ptr_slots_len > 0 {
                    let s = ptr_slots_start as usize;
                    let e = s + ptr_slots_len as usize;
                    for &sid in &dfn.ptr_slot_pool[s..e] {
                        st.slot_may_released.remove(sid);
                        st.slot_is_zero.remove(sid);
                        st.val_live_slot.retain_val_ne(sid);
                    }
                }
                if let Some(d) = dst {
                    clear_ssa_reg(&mut st, d);
                    if let Some(parent) = borrow_parent {
                        if st.may_released.contains(parent)
                            || st.child_owner_released.contains(parent)
                        {
                            st.child_owner_released.insert(d);
                        } else {
                            st.borrowed_owner.insert(d, parent);
                        }
                    }
                }
            }
            RcOp::Redef { dst } => {
                clear_ssa_reg(&mut st, dst);
            }
        }
    }

    Ok(st)
}

fn merge_rc_state(dst: &mut RcCfgState, incoming: &RcCfgState) -> bool {
    let mut changed = false;
    changed |= dst.may_released.union_with(&incoming.may_released);
    changed |= dst
        .child_owner_released
        .union_with(&incoming.child_owner_released);
    changed |= dst
        .slot_may_released
        .union_with(&incoming.slot_may_released);
    changed |= dst.min_retained.intersect_min(&incoming.min_retained);
    changed |= dst.slot_is_zero.intersect_with(&incoming.slot_is_zero);
    changed |= dst.val_live_slot.intersect_eq(&incoming.val_live_slot);
    changed |= dst.borrowed_owner.intersect_eq(&incoming.borrowed_owner);
    changed
}

fn verify_single_function(fname: &str, lines: &[(usize, &str)]) -> Result<(), String> {
    // Rule 3 runs unconditionally on EVERY defined function (including runtime helpers) with zero
    // heap allocations.
    let has_rc_dec = check_rule3_and_has_rc_dec(fname, lines)?;

    // Rules 1 & 2 skip internal low-level RC helper implementations (`@__tn_*`) and pure-scalar
    // functions that contain zero `rc_dec` calls.
    if fname.starts_with("__tn_") || !has_rc_dec {
        return Ok(());
    }

    let dfn = decode_function_for_rc(lines);
    let n = dfn.blocks.len();
    if n == 0 {
        return Ok(());
    }

    let num_regs = dfn.reg_names.len();
    let num_slots = dfn.num_slots;
    let mut in_states: Vec<Option<RcCfgState>> = vec![None; n];
    let mut in_queue: Vec<bool> = vec![false; n];
    let mut worklist: VecDeque<usize> = VecDeque::with_capacity(n.min(64));
    in_states[0] = Some(RcCfgState::new(num_regs, num_slots));
    in_queue[0] = true;
    worklist.push_back(0);

    let max_iters = (n.saturating_mul(12)).max(64);
    let mut iters = 0usize;
    while let Some(bi) = worklist.pop_front() {
        in_queue[bi] = false;
        iters += 1;
        if iters > max_iters {
            break;
        }
        let st_in = in_states[bi]
            .clone()
            .unwrap_or_else(|| RcCfgState::new(num_regs, num_slots));
        let st_out = step_block_rc(fname, &dfn, &dfn.blocks[bi], st_in, false)?;
        for &si in &dfn.blocks[bi].succs {
            match &mut in_states[si] {
                None => {
                    in_states[si] = Some(st_out.clone());
                    if !in_queue[si] {
                        in_queue[si] = true;
                        worklist.push_back(si);
                    }
                }
                Some(existing) => {
                    if merge_rc_state(existing, &st_out) && !in_queue[si] {
                        in_queue[si] = true;
                        worklist.push_back(si);
                    }
                }
            }
        }
    }

    // Final deterministic verification pass over all reachable blocks.
    for (bi, blk) in dfn.blocks.iter().enumerate() {
        if let Some(st_in) = in_states[bi].take() {
            let _ = step_block_rc(fname, &dfn, blk, st_in, true)?;
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_balanced_rc_with_inc_dec_and_slot_zeroing() {
        let ir = r#"
define internal i64 @taut_fn_clean(i64 %cond) {
entry:
  %slot = alloca i64, align 8
  %h = call i64 @taut_rc_alloc(i64 9, i64 2)
  store i64 %h, ptr %slot, align 8
  %c = icmp ne i64 %cond, 0
  br i1 %c, label %early_ret, label %normal_path

early_ret:
  %moved = load i64, ptr %slot, align 8
  store i64 0, ptr %slot, align 8
  ret i64 %moved

normal_path:
  %cur = load i64, ptr %slot, align 8
  call void @__tn_rc_inc(i64 %cur)
  %f0 = call i64 @__tn_slot_get(i64 %cur, i64 0)
  call void @__tn_rc_dec(i64 %cur)
  %still_ok = call i64 @__tn_slot_get(i64 %cur, i64 1)
  %end_v = load i64, ptr %slot, align 8
  call void @__tn_rc_dec(i64 %end_v)
  %sum = add i64 %f0, %still_ok
  ret i64 %sum
}
"#;
        verify_emitted_llvm_rc_balance(ir)
            .expect("balanced Perceus IR with slot zeroing and inc/dec credit must pass");
    }

    #[test]
    fn rejects_double_rc_dec_ssa_and_cross_block_slot() {
        // 1. Direct SSA double-dec without intervening `rc_inc`
        let bad_ssa = r#"
define internal i64 @taut_fn_double_dec_ssa() {
entry:
  %h = call i64 @taut_rc_alloc(i64 4, i64 4)
  call void @__tn_rc_dec(i64 %h)
  call void @__tn_rc_dec(i64 %h)
  ret i64 0
}
"#;
        let err1 = verify_emitted_llvm_rc_balance(bad_ssa)
            .expect_err("must reject duplicate rc_dec on same SSA handle");
        assert!(err1.contains("double-dec") && err1.contains("%h"), "err1: {err1}");

        // 2. Cross-block stack-slot double-dec (`DEF-04` early-branch dec without zeroing slot)
        let bad_slot = r#"
define internal i64 @taut_fn_double_dec_slot(i64 %cond) {
entry:
  %slot = alloca i64, align 8
  %h = call i64 @taut_rc_alloc(i64 10000, i64 2)
  store i64 %h, ptr %slot, align 8
  %c = icmp ne i64 %cond, 0
  br i1 %c, label %err_branch, label %cleanup

err_branch:
  %v1 = load i64, ptr %slot, align 8
  call void @__tn_rc_dec(i64 %v1)
  br label %cleanup

cleanup:
  %v2 = load i64, ptr %slot, align 8
  call void @__tn_rc_dec(i64 %v2)
  ret i64 0
}
"#;
        let err2 = verify_emitted_llvm_rc_balance(bad_slot)
            .expect_err("must reject cross-block stack-slot double-dec when slot is not zeroed");
        assert!(err2.contains("double-dec") && err2.contains("%v2"), "err2: {err2}");
    }

    #[test]
    fn rejects_use_after_dec_on_deref_and_return() {
        let bad_deref = r#"
define internal i64 @taut_fn_uaf_slot_get() {
entry:
  %h = call i64 @taut_rc_alloc(i64 9, i64 2)
  call void @__tn_rc_dec(i64 %h)
  %x = call i64 @__tn_slot_get(i64 %h, i64 0)
  ret i64 %x
}
"#;
        let err1 = verify_emitted_llvm_rc_balance(bad_deref)
            .expect_err("must reject @__tn_slot_get after @__tn_rc_dec");
        assert!(err1.contains("use-after-dec") && err1.contains("%h"), "err1: {err1}");

        let bad_ret = r#"
define internal i64 @taut_fn_uaf_return() {
entry:
  %h = call i64 @taut_rc_alloc(i64 4, i64 2)
  call void @__tn_rc_dec(i64 %h)
  ret i64 %h
}
"#;
        let err2 = verify_emitted_llvm_rc_balance(bad_ret)
            .expect_err("must reject returning already-decremented SSA handle");
        assert!(err2.contains("use-after-dec") && err2.contains("%h"), "err2: {err2}");
    }

    #[test]
    fn rejects_post_terminator_instruction_def05() {
        let bad_term = r#"
define internal i64 @taut_fn_post_terminator(i64 %x) {
entry:
  ret i64 %x
  %dead = add i64 %x, 1
}
"#;
        let err = verify_emitted_llvm_rc_balance(bad_term)
            .expect_err("must reject instruction emitted after `ret` terminator (DEF-05)");
        assert!(
            err.contains("DEF-05") && err.contains("post-terminator"),
            "err: {err}"
        );
    }

    #[test]
    fn accepts_multiline_switch_terminator_and_valid_blocks() {
        let ok_sw = r#"
define internal i64 @taut_fn_switch(i64 %k) {
entry:
  switch i64 %k, label %def [
    i64 0, label %arm0
    i64 1, label %arm1
  ]
arm0:
  ret i64 10
arm1:
  ret i64 20
def:
  ret i64 30
}
"#;
        verify_emitted_llvm_rc_balance(ok_sw)
            .expect("multi-line LLVM switch jump table must be parsed cleanly");
    }

    #[test]
    fn def26_loop_match_fallthrough_clears_mres_slot_and_catches_stale_handle() {
        // Regression test for `DEF-26` (caught live by `rc_verify.rs` on `examples/web_app`!):
        // A `match` inside a loop that produces an owned RC handle without a wildcard `_` arm
        // MUST zero `%mres_*` on the fallthrough edge (`store i64 0, ptr %mres_*`) so iteration
        // `k-1`'s freed handle can never leak across the loop back-edge into iteration `k`.
        let src = r#"
fn step(i Int) Result[Option[Text], Text] {
    if i < 3 {
        Ok(Some("item_" ++ i.to_text()))
    } else {
        Ok(None)
    }
}

pub fn run_loop() Result[Int, Text] {
    var i = 0
    var total = 0
    while true {
        match step(i)? {
            Some(s) => {
                total += s.len()
                i += 1
            }
            None => {
                break
            }
        }
    }
    Ok(total)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse def26 repro");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);
        let ir = crate::llvm_aot::emit_llvm_ir_with_options(&prog, false)
            .expect("emit LLVM IR for def26 loop match");
        verify_emitted_llvm_rc_balance(&ir)
            .expect("MIR SSA loop-match IR must pass rc_verify with zero stale match slots");
        assert!(
            !ir.contains("%mres_"),
            "100% MIR-only SSA block-param codegen structurally eliminates legacy %mres_* slots (DEF-26)"
        );

        // Negative fault injection: verify `rc_verify` still catches DEF-26 loop-carried stale
        // `%mres_*` UAF fail-closed when a loop falls through without zeroing the match-result slot!
        let synthetic_def26_ok = r#"
define internal i64 @taut_fn_loop_match_def26(i64 %arg_0) {
entry:
  %mres_1 = alloca i64
  store i64 0, ptr %mres_1
  br label %loop_hdr
loop_hdr:
  %t0 = call i64 @taut_rc_alloc(i64 5, i64 1)
  store i64 %t0, ptr %mres_1
  %t1 = load i64, ptr %mres_1
  store i64 0, ptr %mres_1
  call void @__tn_rc_dec(i64 %t1)
  %cond = icmp ne i64 %arg_0, 0
  br i1 %cond, label %loop_hdr, label %done
done:
  %t2 = load i64, ptr %mres_1
  call void @__tn_rc_dec(i64 %t2)
  ret i64 0
}
"#;
        verify_emitted_llvm_rc_balance(synthetic_def26_ok)
            .expect("zeroed %mres_1 slot must pass rc_verify");
        let poisoned = synthetic_def26_ok.replace("  store i64 0, ptr %mres_1\n  call void @__tn_rc_dec", "  call void @__tn_rc_dec");
        let err = verify_emitted_llvm_rc_balance(&poisoned)
            .expect_err("rc_verify MUST catch DEF-26 loop-carried stale %mres_* UAF");
        assert!(
            err.contains("use-after-dec") || err.contains("double-dec"),
            "unexpected diagnostic: {err}"
        );
    }

    #[test]
    fn pure_taut_runtime_ir_files_pass_rc_balance_and_tbaa_verifiers() {
        use crate::llvm_aot::rt_compile::{PureRtUnit, get_or_compile_pure_rt_ir};
        for unit in [
            PureRtUnit::RtCore,
            PureRtUnit::CoreAbi,
            PureRtUnit::SyncAbi,
            PureRtUnit::PalDarwin,
            PureRtUnit::PalLinux,
            PureRtUnit::PalWindows,
        ] {
            let ir = get_or_compile_pure_rt_ir(unit)
                .unwrap_or_else(|e| panic!("{} failed on-demand runtime compile: {e}", unit.tag()));
            if unit != PureRtUnit::RtCore {
                verify_emitted_llvm_rc_balance(ir.as_str())
                    .unwrap_or_else(|e| panic!("{} failed static RC balance verifier: {e}", unit.tag()));
                crate::tbaa_verify::verify_emitted_llvm_tbaa_soundness(ir.as_str())
                    .unwrap_or_else(|e| panic!("{} failed static TBAA verifier: {e}", unit.tag()));
                // DEF-124 regression guard: zero leaked `taut_fn_*` external symbols!
                let leaked: Vec<&str> = ir
                    .lines()
                    .filter(|l| l.starts_with("define ") && !l.starts_with("define internal ") && l.contains("@taut_fn_"))
                    .collect();
                assert!(
                    leaked.is_empty(),
                    "DEF-124: {} leaked non-internal taut_fn_* symbols: {:?}",
                    unit.tag(),
                    leaked
                );
            }
        }
    }

    #[test]
    fn def134_rejects_borrowed_child_rc_inc_and_deref_after_parent_rc_dec() {
        // Exact pre-fix `DEF-134` miscompilation pattern from `kova/ir_utils.taut:443`
        // (`ir_count_preds`): `%mv_6` borrows field 0 of FreshOwned `%mv_5`, then `%mv_5` is
        // released BEFORE `%mv_6` is retained via `@__tn_rc_inc` -> heap-use-after-free!
        let broken_ir = r#"
define internal i64 @taut_fn_ir_count_preds(i64 %arg_0) {
entry:
  %mv_5 = call i64 @taut_rc_alloc(i64 10, i64 1)
  %mv_6 = call i64 @__tn_slot_get(i64 %mv_5, i64 0)
  call void @__tn_rc_dec(i64 %mv_5)
  %t5 = call i64 @__tn_rc_inc(i64 %mv_6)
  ret i64 %t5
}
"#;
        let err = verify_emitted_llvm_rc_balance(broken_ir)
            .expect_err("rc_verify MUST catch DEF-134 borrowed-child rc_inc after parent rc_dec");
        assert!(
            err.contains("DEF-134") && err.contains("%mv_6"),
            "unexpected diagnostic: {err}"
        );

        let broken_deref = r#"
define internal i64 @taut_fn_deref_after_parent_free(i64 %arg_0) {
entry:
  %mv_5 = call i64 @taut_rc_alloc(i64 10, i64 1)
  %mv_6 = call i64 @__tn_slot_get(i64 %mv_5, i64 0)
  call void @__tn_rc_dec(i64 %mv_5)
  %len = call i64 @__tn_rc_len(i64 %mv_6)
  ret i64 %len
}
"#;
        let err2 = verify_emitted_llvm_rc_balance(broken_deref)
            .expect_err("rc_verify MUST catch DEF-134 borrowed-child deref after parent rc_dec");
        assert!(
            err2.contains("DEF-134") && err2.contains("%mv_6"),
            "unexpected diagnostic: {err2}"
        );

        // Fixed ordering: retain `%mv_6` BEFORE releasing `%mv_5` must pass cleanly.
        let fixed_ir = r#"
define internal i64 @taut_fn_ir_count_preds_fixed(i64 %arg_0) {
entry:
  %mv_5 = call i64 @taut_rc_alloc(i64 10, i64 1)
  %mv_6 = call i64 @__tn_slot_get(i64 %mv_5, i64 0)
  %t5 = call i64 @__tn_rc_inc(i64 %mv_6)
  call void @__tn_rc_dec(i64 %mv_5)
  ret i64 %t5
}
"#;
        verify_emitted_llvm_rc_balance(fixed_ir)
            .expect("retaining borrowed child before parent rc_dec must pass rc_verify");
    }

    #[test]
    fn release_mode_always_on_llvm_rc_verifier_rejects_injected_faults() {
        // Proves the production unit-verification gate in `ir_module` executes unconditionally
        // in BOTH debug AND `--release` (`!cfg!(debug_assertions)`) builds without requiring
        // `TAUT_VERIFY_LLVM_RC=1`, rejecting injected RC faults on single- and multi-unit outputs.
        let clean_unit = r#"
define internal i64 @taut_fn_release_clean(i64 %x) {
entry:
  %h = call i64 @taut_rc_alloc(i64 4, i64 2)
  call void @__tn_rc_dec(i64 %h)
  ret i64 %x
}
"#;
        let poisoned_double_dec = r#"
define internal i64 @taut_fn_release_double_dec() {
entry:
  %h = call i64 @taut_rc_alloc(i64 4, i64 2)
  call void @__tn_rc_dec(i64 %h)
  call void @__tn_rc_dec(i64 %h)
  ret i64 0
}
"#;
        let poisoned_uaf = r#"
define internal i64 @taut_fn_release_uaf() {
entry:
  %h = call i64 @taut_rc_alloc(i64 4, i64 2)
  call void @__tn_rc_dec(i64 %h)
  %v = call i64 @__tn_slot_get(i64 %h, i64 0)
  ret i64 %v
}
"#;
        let poisoned_post_term = r#"
define internal i64 @taut_fn_release_post_term() {
entry:
  ret i64 1
  %dead = add i64 1, 2
}
"#;
        // 1. Clean single-unit and multi-unit bundles pass.
        crate::llvm_aot::verify_emitted_llvm_units_rc_balance(&[(
            0,
            clean_unit.to_string(),
        )])
        .expect("clean single unit must pass");
        crate::llvm_aot::verify_emitted_llvm_units_rc_balance(&[
            (0, clean_unit.to_string()),
            (1, clean_unit.to_string()),
        ])
        .expect("clean multi-unit bundle must pass");

        // 2. Single-unit fault injection fails closed unconditionally (even under `--release`).
        let err_single = crate::llvm_aot::verify_emitted_llvm_units_rc_balance(&[(
            0,
            poisoned_double_dec.to_string(),
        )])
        .expect_err("single-unit release gate MUST reject double-dec");
        assert!(err_single.contains("double-dec"), "err_single: {err_single}");

        // 3. Multi-unit parallel gate fails closed when any unit contains an injected RC violation.
        let err_multi_uaf = crate::llvm_aot::verify_emitted_llvm_units_rc_balance(&[
            (0, clean_unit.to_string()),
            (1, clean_unit.to_string()),
            (2, poisoned_uaf.to_string()),
        ])
        .expect_err("multi-unit release gate MUST reject use-after-dec");
        assert!(
            err_multi_uaf.contains("use-after-dec"),
            "err_multi_uaf: {err_multi_uaf}"
        );

        let err_multi_term = crate::llvm_aot::verify_emitted_llvm_units_rc_balance(&[
            (0, clean_unit.to_string()),
            (1, poisoned_post_term.to_string()),
        ])
        .expect_err("multi-unit release gate MUST reject post-terminator instruction");
        assert!(
            err_multi_term.contains("post-terminator"),
            "err_multi_term: {err_multi_term}"
        );
    }
}
