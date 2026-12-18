//! Independent Always-On Emitted-KIR RC & Drop Balance Verifier (`Phase 4.2b`).
//!
//! Zero planner dependencies, zero external dependencies, deterministic, fail-closed.
//!
//! Mirrors `taut_llvm::rc_verify::verify_emitted_llvm_rc_balance` on **emitted Kova KIR text**
//! and runs **unconditionally in debug, test, and `--release` builds** (never gated behind
//! `debug_assert!` or `cfg!(debug_assertions)`), independently auditing every emitted function:
//!
//! 1. **Strict block-termination & CFG target hygiene (ALL functions, including helpers)**:
//!    No instruction may appear after a terminator (`ret`, `jmp`, `br`, `br.cold`, `br.hot`,
//!    `switch ... ]`, `tailcall`, `trap`, `unreachable`), every `switch` table must close, and
//!    every branch/jump/switch target label must exist in the function.
//! 2. **No double-drop / double-`rc_dec`**:
//!    Tracks both SSA RC handles (`%r`) and local `stack_slot`s across straight-line and CFG
//!    paths. Releasing the same handle or unrefreshed stack slot twice (`@kova_taut_rc_dec`,
//!    `@taut_rc_dec`, `@kova_taut_free_words`, `@kova_taut_rec_rc_dec_shared`, `@__kova_drop_*`)
//!    without an intervening retain credit or `store` / `inout` refresh fails closed.
//! 3. **No use-after-drop / use-after-`rc_dec`**:
//!    An already-released or consumed SSA handle (or value reloaded from a released unrefreshed
//!    stack slot) MUST NOT be retained (`rc_inc`/`rec_rc_inc`), passed to any `call` /
//!    `call_indirect` / `tailcall`, dereferenced via `load` / `store` / `ptr_add`, returned via
//!    `ret`, or forwarded as a CFG block-parameter edge argument.
//! 4. **No drop / use after move-taking consuming callees**:
//!    Consuming CoW / move-taking callees (`@kova_taut_push_*`, `@__kova_mk_list_push_*`,
//!    `@kova_taut_flat_*_{push,set}`, `@kova_taut_index_set_*`, `@kova_taut_list_{pop_shrink,clear,extend}`,
//!    `@__kova_drop_pop_list_*`, `@kova_taut_bytes_{set,push*,write*,append*,clear}`,
//!    `@kova_taut_ensure_unique`, `@taut_rc_ensure_unique`, `@taut_list_*`, `@taut_bytes_*`)
//!    consume `args[0]` (consuming 1 retain credit or marking `args[0]` and its live source slot
//!    released). Subsequent drop or use without intervening retain/store fails closed.
//! 5. **No provably leaked fresh allocations / critical-edge drop imbalance**:
//!    Freshly allocated handles (`@kova_taut_alloc_words`, `@kova_taut_list_new*`,
//!    `@kova_taut_flat_*_list_new*`, `@kova_taut_closure_alloc*`, `@kova_taut_cell_alloc*`,
//!    `@kova_taut_box_dyn`, `@__kova_cow_clone_*`, `@taut_rc_alloc*`, `@taut_bytes_new`,
//!    `@taut_text_new`) that never escape into memory (`store`), a sink call, `ret`/`tailcall`,
//!    a CFG block param, freeze-immortal, or release MUST NOT remain unreleased at any
//!    non-trapping `ret`/`tailcall` (catches missing drops on one arm of a CFG diamond).

use std::collections::{HashMap, VecDeque};

type RegId = u32;
type SlotId = u32;

/// Compact `u64`-word bitset for fast zero-allocation CFG dataflow sets.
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
    fn first_set(&self) -> Option<u32> {
        for (wi, &w) in self.words.iter().enumerate() {
            if w != 0 {
                return Some((wi as u32) * 64 + w.trailing_zeros());
            }
        }
        None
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

/// Compact sorted `(key, val)` map for tiny per-function RC maps.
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CalleeKind {
    Retain { amount: u32 },
    CondRetain,
    Release,
    CondRelease,
    ConsumeFirst,
    FreshAlloc,
    ReadOnly,
    FreezeImmortal,
    Other,
}

#[derive(Debug, Clone)]
enum KirOp<'a> {
    Retain {
        line_no: usize,
        reg: RegId,
        amount: u32,
        conditional: bool,
    },
    Release {
        line_no: usize,
        callee: &'a str,
        reg: RegId,
        conditional: bool,
    },
    Call {
        line_no: usize,
        callee: &'a str,
        kind: CalleeKind,
        dst: Option<RegId>,
        args_start: u32,
        args_len: u16,
        slots_start: u32,
        slots_len: u16,
        is_tailcall: bool,
    },
    CallIndirect {
        line_no: usize,
        dst: Option<RegId>,
        fn_ptr: Option<RegId>,
        args_start: u32,
        args_len: u16,
        slots_start: u32,
        slots_len: u16,
    },
    LoadSlot {
        dst: RegId,
        slot: SlotId,
    },
    LoadPtr {
        line_no: usize,
        dst: Option<RegId>,
        addr: RegId,
    },
    StoreSlot {
        line_no: usize,
        slot: SlotId,
        val: Option<RegId>,
        is_zero: bool,
    },
    StorePtr {
        line_no: usize,
        addr: RegId,
        val: Option<RegId>,
        is_agg_reset_m2: bool,
    },
    PtrAdd {
        line_no: usize,
        dst: Option<RegId>,
        base: RegId,
        is_neg8: bool,
    },
    AliasCopy {
        line_no: usize,
        dst: RegId,
        src: RegId,
    },
    Ret {
        line_no: usize,
        val: Option<RegId>,
    },
    BranchEdge {
        line_no: usize,
        args_start: u32,
        args_len: u16,
    },
    Redef {
        dst: RegId,
    },
}

struct DecodedBlock<'a> {
    label: &'a str,
    params: Vec<RegId>,
    ops: Vec<KirOp<'a>>,
    succs: Vec<usize>,
}

struct DecodedKirFn<'a> {
    blocks: Vec<DecodedBlock<'a>>,
    reg_names: Vec<&'a str>,
    num_slots: usize,
    arg_pool: Vec<RegId>,
    slot_pool: Vec<SlotId>,
    agg_slot_regs: BitSet,
    has_arena: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct KirRcState {
    may_released: BitSet,
    min_retained: SmallU32Map,
    slot_may_released: BitSet,
    slot_is_zero: BitSet,
    val_live_slot: SmallU32Map,
    fresh_unreleased: BitSet,
    /// Maps `%hp -> %agg` when `%hp = ptr_add %agg, -8` on a stack `agg_slot` so
    /// `store %hp, -2` resets `%agg`'s lifetime on loop reuse without allowing UAF.
    agg_hdr_base: SmallU32Map,
}

impl KirRcState {
    fn new(num_regs: usize, num_slots: usize) -> Self {
        Self {
            may_released: BitSet::with_bits(num_regs),
            min_retained: SmallU32Map::default(),
            slot_may_released: BitSet::with_bits(num_slots),
            slot_is_zero: BitSet::with_bits(num_slots),
            val_live_slot: SmallU32Map::default(),
            fresh_unreleased: BitSet::with_bits(num_regs),
            agg_hdr_base: SmallU32Map::default(),
        }
    }
}

/// Independently verifies emitted Kova KIR text (single function or complete module) for:
/// - Rule 1: strict basic-block termination & valid CFG branch targets (ALL functions),
/// - Rule 2: no intra- or cross-block double-drop / double-`rc_dec`,
/// - Rule 3: no intra- or cross-block use-after-drop / use-after-`rc_dec`,
/// - Rule 4: no drop or use after a move-taking consuming callee,
/// - Rule 5: no provably leaked fresh RC allocations / critical-edge drop imbalance.
///
/// Runs unconditionally in both debug and `--release` builds.
pub fn verify_emitted_kir_rc_balance(kir: &str) -> Result<(), String> {
    let mut cur_name: Option<&str> = None;
    let mut cur_lines: Vec<(usize, &str)> = Vec::with_capacity(256);

    for (idx, raw_line) in kir.lines().enumerate() {
        let line_no = idx + 1;
        let line = strip_kir_comment(raw_line);
        if cur_name.is_none() {
            if !line.starts_with("extern ")
                && line.contains("fn ")
                && line.ends_with('{')
                && let Some(name) = extract_kir_fn_name(line)
            {
                cur_name = Some(name);
                cur_lines.clear();
            }
            continue;
        }
        if line == "}" {
            if let Some(fname) = cur_name.take() {
                verify_single_kir_fn(fname, &cur_lines)?;
            }
            cur_lines.clear();
        } else {
            cur_lines.push((line_no, line));
        }
    }
    Ok(())
}

#[inline]
fn strip_kir_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    if !bytes.contains(&b';') && !line.contains("//") {
        return line.trim();
    }
    let mut in_quotes = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            in_quotes = !in_quotes;
        } else if b == b'\\' && in_quotes {
            i += 1;
        } else if !in_quotes && (b == b';' || (b == b'/' && bytes.get(i + 1) == Some(&b'/'))) {
            return line[..i].trim();
        }
        i += 1;
    }
    line.trim()
}

fn extract_kir_fn_name(header: &str) -> Option<&str> {
    let after_fn = header.split("fn ").nth(1)?;
    let after_at = after_fn.split('@').nth(1)?;
    let name = after_at
        .split(|c: char| c == '(' || c.is_whitespace())
        .next()?
        .trim();
    if name.is_empty() { None } else { Some(name) }
}

/// Strip split-unit deduplication suffix `_u<8hex>` when matching runtime helper names.
fn strip_unit_suffix(name: &str) -> &str {
    if let Some((base, suf)) = name.rsplit_once("_u")
        && suf.len() == 8
        && suf.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return base;
    }
    name
}

fn is_low_level_runtime_helper(fname: &str) -> bool {
    let base = strip_unit_suffix(fname);
    base.starts_with("kova_taut_")
        || base.starts_with("__kova_mk_")
        || base.starts_with("__kova_cold_")
        || base.starts_with("__kova_drop_")
        || base.starts_with("__kova_freeze_")
        || base.starts_with("__kova_cow_clone_")
        || base.starts_with("__kova_static_")
        || base.starts_with("__tn_")
        || base.starts_with("taut_rt_")
}

/// Parse a KIR block header `label():`, `label(ptr<as0> %p, i64 %x):`, or `label:`.
fn parse_kir_block_header(code: &str) -> Option<(&str, &str)> {
    let without_colon = code.strip_suffix(':')?;
    if without_colon.is_empty() || without_colon.contains(" = ") {
        return None;
    }
    if let Some((lbl, rest)) = without_colon.split_once('(') {
        let lbl = lbl.trim();
        let params = rest.strip_suffix(')')?;
        if lbl.is_empty() || lbl.contains(char::is_whitespace) {
            return None;
        }
        Some((lbl, params))
    } else if !without_colon.contains(char::is_whitespace) {
        Some((without_colon, ""))
    } else {
        None
    }
}

#[inline]
fn is_kir_terminator(code: &str) -> bool {
    code == "ret"
        || code.starts_with("ret ")
        || code.starts_with("jmp ")
        || code.starts_with("br ")
        || code.starts_with("br.cold ")
        || code.starts_with("br.hot ")
        || code.starts_with("switch ")
        || code.starts_with("tailcall ")
        || code == "trap"
        || code.starts_with("trap ")
        || code == "unreachable"
        || code.starts_with("unreachable ")
}

/// Extract target labels and branch edge register arguments from a KIR terminator line.
fn parse_kir_term_targets<'a>(
    code: &'a str,
    targets: &mut Vec<&'a str>,
    edge_regs: &mut Vec<&'a str>,
) {
    let mut push_target = |seg: &'a str| {
        let s = seg.trim();
        let (lbl, args_str) = if let Some((l, rest)) = s.split_once('(') {
            (l.trim(), rest.split(')').next().unwrap_or(""))
        } else {
            (
                s.split(|c: char| c.is_whitespace() || c == ',' || c == ']')
                    .next()
                    .unwrap_or(""),
                "",
            )
        };
        if !lbl.is_empty() && !targets.contains(&lbl) {
            targets.push(lbl);
        }
        for tok in args_str.split(',') {
            let t = tok.trim();
            if t.starts_with('%') {
                edge_regs.push(t);
            }
        }
    };

    if let Some(rest) = code.strip_prefix("jmp ") {
        push_target(rest);
    } else if let Some(rest) = code
        .strip_prefix("br.cold ")
        .or_else(|| code.strip_prefix("br.hot "))
        .or_else(|| code.strip_prefix("br "))
    {
        // `br %cond, then_lbl(a, b), else_lbl(c)`
        if let Some((_, after_cond)) = rest.split_once(',') {
            // Split top-level comma outside parentheses.
            let mut depth = 0usize;
            let mut split_at = None;
            for (i, ch) in after_cond.char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => depth = depth.saturating_sub(1),
                    ',' if depth == 0 => {
                        split_at = Some(i);
                        break;
                    }
                    _ => {}
                }
            }
            if let Some(pos) = split_at {
                push_target(&after_cond[..pos]);
                push_target(&after_cond[pos + 1..]);
            } else {
                push_target(after_cond);
            }
        }
    } else if let Some(rest) = code.strip_prefix("switch ") {
        // `switch %scrut, default_lbl(), [ 0 => arm0(), 1 => arm1() ]`
        if let Some((_, after_scrut)) = rest.split_once(',') {
            if let Some((def_part, bracket_part)) = after_scrut.split_once('[') {
                push_target(def_part.trim().trim_end_matches(','));
                let inner = bracket_part.split(']').next().unwrap_or(bracket_part);
                for seg in inner.split("=>").skip(1) {
                    push_target(seg);
                }
            } else {
                push_target(after_scrut.trim().trim_end_matches(','));
            }
        }
    } else if code.contains("=>") {
        // Multi-line `switch` case continuation line.
        let inner = code.split(']').next().unwrap_or(code);
        for seg in inner.split("=>").skip(1) {
            push_target(seg);
        }
    }
}

fn classify_callee(raw_callee: &str, const_arg1: Option<i64>) -> CalleeKind {
    let c = strip_unit_suffix(raw_callee);
    // 1. Unconditional retains
    if matches!(c, "kova_taut_rc_inc" | "kova_taut_rec_rc_inc" | "taut_rc_inc") {
        return CalleeKind::Retain { amount: 1 };
    }
    if c == "kova_taut_rc_inc_n" {
        let amt = const_arg1.and_then(|v| (v > 0).then_some(v as u32)).unwrap_or(1);
        return CalleeKind::Retain { amount: amt };
    }
    // 2. Conditional retains (paired with field_borrow_promote / shared-parent CoW)
    if c.starts_with("kova_taut_rc_inc_if_")
        || c.starts_with("kova_taut_rc_inc_and_share_list_if_")
    {
        return CalleeKind::CondRetain;
    }
    // 3. Unconditional releases (NOTE: `__kova_drop_pop_list_*` is consuming, not void release!)
    if matches!(
        c,
        "kova_taut_rc_dec"
            | "taut_rc_dec"
            | "kova_taut_free_words"
            | "kova_taut_rec_rc_dec_shared"
            | "__kova_drop_flat_shell"
    ) || (c.starts_with("__kova_drop_") && !c.starts_with("__kova_drop_pop_list_"))
    {
        return CalleeKind::Release;
    }
    // 4. Conditional release
    if c == "kova_taut_rc_dec_if_rec_unique" {
        return CalleeKind::CondRelease;
    }
    // 5. Move-taking consuming callees (consume `args[0]` heap handle, return fresh handle in `dst`).
    // NOTE: `kova_taut_list_pop_rec` and `kova_taut_list_pop_rec_discard` take `ptr<as0> %slot`
    // (an `inout` stack-slot pointer, NOT a heap handle) and update the slot in place, so they
    // intentionally stay `CalleeKind::Other` (slot refresh).
    if matches!(
        c,
        "kova_taut_ensure_unique"
            | "__kova_cold_ensure_unique"
            | "taut_rc_ensure_unique"
            | "kova_taut_list_pop_shrink"
            | "kova_taut_list_pop_shrink_cow"
            | "__kova_mk_list_pop_shrink"
            | "kova_taut_list_clear"
            | "kova_taut_list_extend"
            | "taut_list_push"
            | "taut_list_pop_shrink"
            | "taut_list_clear"
            | "taut_list_extend"
            | "taut_flat_list_push"
            | "kova_taut_bytes_set"
            | "__kova_mk_bytes_set"
            | "kova_taut_bytes_push"
            | "kova_taut_bytes_push_text"
            | "kova_taut_bytes_append"
            | "kova_taut_bytes_append_range"
            | "kova_taut_bytes_clear"
            | "__kova_mk_bytes_clear"
            | "kova_taut_bytes_copy_range"
            | "taut_bytes_set"
            | "taut_bytes_push"
            | "taut_bytes_clear"
            | "kova_taut_flat_pod_push"
            | "kova_taut_flat_enum_push"
            | "kova_taut_flat_enum_set"
            | "kova_taut_flat_u8_push"
    ) || c.starts_with("kova_taut_push_")
        || c.starts_with("kova_taut_list_push_")
        || c.starts_with("__kova_mk_list_push_")
        || c.starts_with("__kova_cold_list_push_")
        || c.starts_with("__kova_cold_push_")
        || c.starts_with("__kova_mk_flat_pod_push_")
        || c.starts_with("__kova_cold_flat_pod_push")
        || c.starts_with("__kova_mk_flat_pod_set_")
        || c.starts_with("__kova_cold_flat_pod_set")
        || c.starts_with("__kova_mk_flat_i32_push")
        || c.starts_with("__kova_mk_flat_i16_push")
        || c.starts_with("__kova_mk_flat_u8_push")
        || c.starts_with("kova_taut_index_set_")
        || c.starts_with("__kova_cold_index_set_")
        || c.starts_with("__kova_drop_pop_list_")
        || c.starts_with("kova_taut_bytes_push_")
        || c.starts_with("kova_taut_bytes_write_")
        || c.starts_with("__kova_mk_bytes_write_")
        || c.starts_with("taut_bytes_push_")
        || c.starts_with("taut_bytes_write_")
    {
        return CalleeKind::ConsumeFirst;
    }
    // 6. Immortal freeze sinks
    if c == "kova_taut_rc_freeze_immortal" || c.starts_with("__kova_freeze_") {
        return CalleeKind::FreezeImmortal;
    }
    // 7. Compiler-emitted managed fresh owned allocations (Rule 5).
    // Note: raw `unsafe` runtime primitives like `taut_rc_alloc_raw_abi` return nullable `Int`
    // addresses inside `packages/taut-rt` (with manual `if ptr == 0 { return 0 }` OOM paths)
    // and are intentionally excluded from non-null managed `FreshAlloc` leak checks.
    if matches!(
        c,
        "kova_taut_alloc_words"
            | "kova_taut_list_new"
            | "kova_taut_list_new_rc"
            | "kova_taut_flat_i32_list_new"
            | "kova_taut_flat_i16_list_new"
            | "kova_taut_flat_u8_list_new"
            | "kova_taut_flat_pod_list_new"
            | "kova_taut_bytes_filled"
            | "kova_taut_flat_u8_filled"
            | "kova_taut_closure_alloc"
            | "kova_taut_closure_alloc_tagged"
            | "kova_taut_cell_alloc"
            | "kova_taut_cell_alloc_tagged"
            | "kova_taut_box_dyn"
    ) || c.starts_with("__kova_cow_clone_")
    {
        return CalleeKind::FreshAlloc;
    }
    // 8. Pure read-only runtime queries (never take ownership of arguments!)
    if matches!(
        c,
        "kova_taut_len"
            | "__kova_mk_len"
            | "__kova_mk_len_inv"
            | "kova_taut_rc_is_unique"
            | "kova_taut_rec_is_immortal"
            | "kova_taut_ptr_eq"
            | "kova_taut_ptr_cmp"
            | "kova_taut_list_last_i64"
            | "kova_taut_bytes_to_text"
            | "kova_taut_text_to_bytes"
            | "kova_taut_text_concat"
            | "taut_text_eq"
            | "taut_text_cmp"
            | "taut_bytes_get"
            | "taut_byte_at"
            | "kova_taut_closure_get"
            | "kova_taut_flat_enum_load"
            | "kova_taut_take_list_slot"
    ) || c.starts_with("kova_taut_index_get_")
        || c.starts_with("kova_taut_bytes_read_")
        || c.starts_with("__kova_mk_bytes_read_")
    {
        return CalleeKind::ReadOnly;
    }
    CalleeKind::Other
}

/// Rule 1 (runs unconditionally on ALL functions, including runtime helpers):
/// verifies strict block termination, closed `switch` tables, and valid branch targets.
fn check_rule1_cfg_hygiene<'a>(
    fname: &str,
    lines: &[(usize, &'a str)],
) -> Result<(bool, bool), String> {
    let mut labels: Vec<&'a str> = Vec::with_capacity(16);
    for &(_, code) in lines {
        if let Some((lbl, _)) = parse_kir_block_header(code) {
            labels.push(lbl);
        }
    }

    let mut cur_label = "entry";
    let mut terminated = false;
    let mut in_switch = false;
    let mut has_rc_activity = false;
    let mut has_arena = false;
    let mut tmp_targets: Vec<&'a str> = Vec::new();
    let mut tmp_edge_regs: Vec<&'a str> = Vec::new();

    for &(line_no, code) in lines {
        if code.is_empty() {
            continue;
        }
        if let Some((lbl, _)) = parse_kir_block_header(code) {
            if in_switch {
                return Err(format!(
                    "Kova KIR CFG violation in `@{fname}` (line {line_no}): block `{lbl}:` encountered inside unclosed `switch` jump table"
                ));
            }
            cur_label = lbl;
            terminated = false;
            continue;
        }
        if in_switch {
            tmp_targets.clear();
            tmp_edge_regs.clear();
            parse_kir_term_targets(code, &mut tmp_targets, &mut tmp_edge_regs);
            for t in &tmp_targets {
                if !labels.contains(t) {
                    return Err(format!(
                        "Kova KIR CFG violation in `@{fname}` block `{cur_label}` (line {line_no}): switch target `{t}` does not exist"
                    ));
                }
            }
            if code.contains(']') {
                in_switch = false;
                terminated = true;
            }
            continue;
        }
        if terminated {
            return Err(format!(
                "Kova KIR post-terminator instruction in `@{fname}` block `{cur_label}` (line {line_no}): `{code}` emitted after block terminator"
            ));
        }
        if !has_arena
            && (code.contains("@kova_taut_arena_enter") || code.contains("@kova_taut_arena_exit"))
        {
            has_arena = true;
        }
        if !has_rc_activity
            && (code.contains("rc_dec")
                || code.contains("free_words")
                || code.contains("__kova_drop_")
                || code.contains("kova_taut_alloc_words")
                || code.contains("kova_taut_push_")
                || code.contains("kova_taut_list_")
                || code.contains("kova_taut_bytes_")
                || code.contains("kova_taut_index_set_")
                || code.contains("kova_taut_ensure_unique")
                || code.contains("kova_taut_flat_")
                || code.contains("__kova_mk_")
                || code.contains("__kova_cold_")
                || code.contains("__kova_cow_clone_")
                || code.contains("@taut_rc_")
                || code.contains("@taut_list_")
                || code.contains("@taut_bytes_"))
        {
            has_rc_activity = true;
        }
        if is_kir_terminator(code) {
            tmp_targets.clear();
            tmp_edge_regs.clear();
            parse_kir_term_targets(code, &mut tmp_targets, &mut tmp_edge_regs);
            for t in &tmp_targets {
                if !labels.contains(t) {
                    return Err(format!(
                        "Kova KIR CFG violation in `@{fname}` block `{cur_label}` (line {line_no}): branch/jump target `{t}` does not exist"
                    ));
                }
            }
            if code.starts_with("switch ") && !code.contains(']') {
                in_switch = true;
            } else {
                terminated = true;
            }
        }
    }

    if in_switch {
        return Err(format!(
            "Kova KIR CFG violation in `@{fname}`: unclosed `switch` jump table at end of function"
        ));
    }
    Ok((has_rc_activity, has_arena))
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

/// Extract `@callee` and parenthesized `%arg` tokens from a KIR `call.*` or `tailcall`.
fn parse_kir_call<'a>(expr: &'a str) -> Option<(&'a str, &'a str)> {
    let at_pos = expr.find('@')?;
    let after_at = &expr[at_pos + 1..];
    let lparen = after_at.find('(')?;
    let callee = after_at[..lparen].trim();
    let rest = &after_at[lparen + 1..];
    let rparen = rest.rfind(')')?;
    Some((callee, &rest[..rparen]))
}

/// Extract fn_ptr `%fp` and parenthesized `%arg` list from `call_indirect.<ty> %fp(%a, %b)`.
fn parse_kir_call_indirect<'a>(expr: &'a str) -> Option<(&'a str, &'a str)> {
    let rest = expr.strip_prefix("call_indirect.")?;
    let after_ty = rest.split_once(char::is_whitespace)?.1.trim();
    let lparen = after_ty.find('(')?;
    let fn_ptr = after_ty[..lparen].trim();
    let inside = &after_ty[lparen + 1..];
    let rparen = inside.rfind(')')?;
    Some((fn_ptr, &inside[..rparen]))
}

/// Extract `(addr_reg, val_reg)` from `store %addr, %val, align N`.
fn parse_kir_store(code: &str) -> Option<(&str, &str)> {
    let rest = code.strip_prefix("store ")?;
    let mut parts = rest.split(',');
    let addr = parts.next()?.trim();
    let val = parts.next()?.trim();
    if addr.starts_with('%') {
        Some((addr, val))
    } else {
        None
    }
}

/// Extract `addr_reg` from `load.<ty> %addr, align N` (or `load.invariant.<ty> %addr, align N`).
fn parse_kir_load(rhs: &str) -> Option<&str> {
    if !rhs.starts_with("load.") {
        return None;
    }
    let after_op = rhs.split_once(char::is_whitespace)?.1.trim();
    let addr = after_op
        .split(|c: char| c == ',' || c.is_whitespace())
        .next()?
        .trim();
    if addr.starts_with('%') { Some(addr) } else { None }
}

/// Extract `(base_reg, off_reg)` from `ptr_add.ptr<as0> %base, %off`.
fn parse_kir_ptr_add(rhs: &str) -> Option<(&str, &str)> {
    if !rhs.starts_with("ptr_add.") {
        return None;
    }
    let after_op = rhs.split_once(char::is_whitespace)?.1.trim();
    let (b, o) = after_op.split_once(',')?;
    let base = b.trim();
    let off = o.trim();
    if base.starts_with('%') && off.starts_with('%') {
        Some((base, off))
    } else {
        None
    }
}

fn is_tracked_local_slot(name: &str, rhs: &str) -> bool {
    if !rhs.starts_with("stack_slot") {
        return false;
    }
    // Exclude bitcast scratch slots (`%bcast*`, `%b`, `%bc*`), aggregate record/enum frame buffers
    // (`%agg_raw_*`, `%fl_raw_*`, `%arr_*`), and non-8-byte slots.
    if name == "%b"
        || name.starts_with("%bcast")
        || name.starts_with("%agg_raw_")
        || name.starts_with("%fl_raw_")
        || name.starts_with("%arr_")
    {
        return false;
    }
    // Only track 8-byte scalar/pointer slots (`stack_slot[.noescape].ptr<as0> 8, align 8`).
    rhs.contains(" 8,") || rhs.ends_with(" 8")
}

fn decode_kir_fn<'a>(lines: &[(usize, &'a str)], has_arena: bool) -> DecodedKirFn<'a> {
    struct RawBlock<'a> {
        label: &'a str,
        param_names: Vec<&'a str>,
        lines: Vec<(usize, &'a str)>,
        succ_labels: Vec<&'a str>,
    }

    let mut raw_blocks: Vec<RawBlock<'a>> = Vec::with_capacity(16);
    let mut cur_label = "entry";
    let mut cur_params: Vec<&'a str> = Vec::new();
    let mut cur_lines: Vec<(usize, &'a str)> = Vec::new();
    let mut cur_succs: Vec<&'a str> = Vec::new();
    let mut started = false;
    let mut in_switch = false;

    let mut slot_map: HashMap<&'a str, SlotId> = HashMap::new();
    let mut const_ints: HashMap<&'a str, i64> = HashMap::new();
    let mut raw_agg_slots: HashMap<&'a str, bool> = HashMap::new();
    let mut agg_slot_reg_names: Vec<&'a str> = Vec::new();

    for &(line_no, code) in lines {
        if code.is_empty() {
            continue;
        }
        if let Some((lbl, params_str)) = parse_kir_block_header(code) {
            if started {
                raw_blocks.push(RawBlock {
                    label: cur_label,
                    param_names: std::mem::take(&mut cur_params),
                    lines: std::mem::take(&mut cur_lines),
                    succ_labels: std::mem::take(&mut cur_succs),
                });
            }
            cur_label = lbl;
            cur_params.clear();
            for p in params_str.split(',') {
                if let Some(tok) = p.split_whitespace().last()
                    && tok.starts_with('%')
                {
                    cur_params.push(tok);
                }
            }
            started = true;
            continue;
        }
        if !started {
            started = true;
        }
        if in_switch {
            let mut dummy_regs = Vec::new();
            parse_kir_term_targets(code, &mut cur_succs, &mut dummy_regs);
            if code.contains(']') {
                in_switch = false;
            }
            continue;
        }
        if let Some((lhs, rhs)) = code.split_once(" = ") {
            let dst = lhs.trim();
            let rhs = rhs.trim();
            if dst.starts_with('%') {
                if let Some(val_s) = rhs.strip_prefix("const.i64 ") {
                    if let Ok(v) = val_s.trim().parse::<i64>() {
                        const_ints.insert(dst, v);
                    }
                } else if rhs.starts_with("stack_slot") {
                    if is_tracked_local_slot(dst, rhs) {
                        let sid = slot_map.len() as SlotId;
                        slot_map.entry(dst).or_insert(sid);
                    } else if dst.starts_with("%agg_raw_") || dst.starts_with("%fl_raw_") {
                        raw_agg_slots.insert(dst, true);
                    }
                } else if let Some((base, off)) = parse_kir_ptr_add(rhs)
                    && raw_agg_slots.contains_key(base)
                    && const_ints.get(off) == Some(&8)
                {
                    agg_slot_reg_names.push(dst);
                }
            }
        }
        if is_kir_terminator(code) {
            let mut dummy_regs = Vec::new();
            parse_kir_term_targets(code, &mut cur_succs, &mut dummy_regs);
            if code.starts_with("switch ") && !code.contains(']') {
                in_switch = true;
            }
        }
        cur_lines.push((line_no, code));
    }
    if started {
        raw_blocks.push(RawBlock {
            label: cur_label,
            param_names: cur_params,
            lines: cur_lines,
            succ_labels: cur_succs,
        });
    }

    let mut label_to_idx: HashMap<&'a str, usize> = HashMap::with_capacity(raw_blocks.len());
    for (i, b) in raw_blocks.iter().enumerate() {
        label_to_idx.insert(b.label, i);
    }

    // Intern only SSA registers that can enter RC tracking (block params, retain/release/consume
    // targets, fresh allocs, slot loads, alias copies, stack agg_slot bases & their `-8` headers).
    let mut interner = RegInterner::with_capacity(64);
    for &an in &agg_slot_reg_names {
        interner.intern(an);
    }
    for rb in &raw_blocks {
        for &p in &rb.param_names {
            interner.intern(p);
        }
        for &(_, code) in &rb.lines {
            let (dst_opt, expr) = match code.split_once(" = ") {
                Some((l, r)) => (Some(l.trim()), r.trim()),
                None => (None, code),
            };
            if expr.starts_with("call.") || expr.starts_with("tailcall ") {
                if let Some((callee, args_str)) = parse_kir_call(expr) {
                    let mut arg_it = args_str.split(',').map(str::trim).filter(|s| s.starts_with('%'));
                    let a0 = arg_it.next();
                    let a1 = arg_it.next();
                    let kind = classify_callee(callee, a1.and_then(|r| const_ints.get(r).copied()));
                    match kind {
                        CalleeKind::Retain { .. }
                        | CalleeKind::CondRetain
                        | CalleeKind::Release
                        | CalleeKind::CondRelease => {
                            if let Some(r0) = a0 {
                                interner.intern(r0);
                            }
                        }
                        CalleeKind::ConsumeFirst => {
                            if let Some(r0) = a0 {
                                interner.intern(r0);
                            }
                            if let Some(d) = dst_opt
                                && d.starts_with('%')
                            {
                                interner.intern(d);
                            }
                        }
                        CalleeKind::FreshAlloc => {
                            if let Some(d) = dst_opt
                                && d.starts_with('%')
                            {
                                interner.intern(d);
                            }
                        }
                        _ => {}
                    }
                }
            } else if let Some(d) = dst_opt
                && d.starts_with('%')
            {
                if let Some(addr) = parse_kir_load(expr) {
                    if slot_map.contains_key(addr) {
                        interner.intern(d);
                    }
                } else if let Some(src) = expr
                    .strip_prefix("freeze.ptr<as0> ")
                    .or_else(|| expr.strip_prefix("bitcast.ptr<as0> "))
                {
                    let s = src.trim();
                    if s.starts_with('%') {
                        interner.intern(s);
                        interner.intern(d);
                    }
                } else if let Some((base, off)) = parse_kir_ptr_add(expr)
                    && const_ints.get(off) == Some(&-8)
                    && agg_slot_reg_names.contains(&base)
                {
                    interner.intern(d);
                }
            }
        }
    }

    let mut agg_slot_regs = BitSet::with_bits(interner.names.len());
    for &an in &agg_slot_reg_names {
        if let Some(&id) = interner.map.get(an) {
            agg_slot_regs.insert(id);
        }
    }

    let mut arg_pool: Vec<RegId> = Vec::with_capacity(64);
    let mut slot_pool: Vec<SlotId> = Vec::with_capacity(32);
    let mut blocks: Vec<DecodedBlock<'a>> = Vec::with_capacity(raw_blocks.len());

    for rb in raw_blocks {
        let params: Vec<RegId> = rb
            .param_names
            .iter()
            .filter_map(|p| interner.map.get(p).copied())
            .collect();
        let mut ops: Vec<KirOp<'a>> = Vec::with_capacity(rb.lines.len() / 3 + 4);
        for (line_no, code) in rb.lines {
            let (dst_opt, expr) = match code.split_once(" = ") {
                Some((l, r)) => (Some(l.trim()), r.trim()),
                None => (None, code),
            };
            // 1. Direct calls & tailcalls
            if expr.starts_with("call.") || expr.starts_with("tailcall ") {
                if let Some((callee, args_str)) = parse_kir_call(expr) {
                    let is_tailcall = expr.starts_with("tailcall ");
                    let args_start = arg_pool.len() as u32;
                    let slots_start = slot_pool.len() as u32;
                    let mut first_arg_raw: Option<&'a str> = None;
                    let mut second_arg_raw: Option<&'a str> = None;
                    for (ai, seg) in args_str.split(',').enumerate() {
                        let tok = seg.trim();
                        if !tok.starts_with('%') {
                            continue;
                        }
                        if ai == 0 {
                            first_arg_raw = Some(tok);
                        } else if ai == 1 {
                            second_arg_raw = Some(tok);
                        }
                        if let Some(&rid) = interner.map.get(tok) {
                            arg_pool.push(rid);
                        }
                        if let Some(&sid) = slot_map.get(tok) {
                            slot_pool.push(sid);
                        }
                    }
                    let args_len = (arg_pool.len() - args_start as usize).min(u16::MAX as usize) as u16;
                    let slots_len =
                        (slot_pool.len() - slots_start as usize).min(u16::MAX as usize) as u16;
                    let kind = classify_callee(
                        callee,
                        second_arg_raw.and_then(|r| const_ints.get(r).copied()),
                    );
                    let dst_id = dst_opt.and_then(|d| interner.map.get(d).copied());
                    match kind {
                        CalleeKind::Retain { amount } if !is_tailcall => {
                            if let Some(r0) = first_arg_raw.and_then(|r| interner.map.get(r).copied()) {
                                ops.push(KirOp::Retain {
                                    line_no,
                                    reg: r0,
                                    amount,
                                    conditional: false,
                                });
                            }
                        }
                        CalleeKind::CondRetain if !is_tailcall => {
                            if let Some(r0) = first_arg_raw.and_then(|r| interner.map.get(r).copied()) {
                                ops.push(KirOp::Retain {
                                    line_no,
                                    reg: r0,
                                    amount: 1,
                                    conditional: true,
                                });
                            }
                        }
                        CalleeKind::Release if !is_tailcall => {
                            if let Some(r0) = first_arg_raw.and_then(|r| interner.map.get(r).copied()) {
                                ops.push(KirOp::Release {
                                    line_no,
                                    callee,
                                    reg: r0,
                                    conditional: false,
                                });
                            }
                        }
                        CalleeKind::CondRelease if !is_tailcall => {
                            if let Some(r0) = first_arg_raw.and_then(|r| interner.map.get(r).copied()) {
                                ops.push(KirOp::Release {
                                    line_no,
                                    callee,
                                    reg: r0,
                                    conditional: true,
                                });
                            }
                        }
                        _ => {
                            if dst_id.is_some() || args_len > 0 || slots_len > 0 || is_tailcall {
                                ops.push(KirOp::Call {
                                    line_no,
                                    callee,
                                    kind,
                                    dst: dst_id,
                                    args_start,
                                    args_len,
                                    slots_start,
                                    slots_len,
                                    is_tailcall,
                                });
                            }
                        }
                    }
                    continue;
                }
            }
            // 2. Indirect calls
            if expr.starts_with("call_indirect.")
                && let Some((fp_s, args_str)) = parse_kir_call_indirect(expr)
            {
                let args_start = arg_pool.len() as u32;
                let slots_start = slot_pool.len() as u32;
                for seg in args_str.split(',') {
                    let tok = seg.trim();
                    if let Some(&rid) = interner.map.get(tok) {
                        arg_pool.push(rid);
                    }
                    if let Some(&sid) = slot_map.get(tok) {
                        slot_pool.push(sid);
                    }
                }
                let args_len = (arg_pool.len() - args_start as usize).min(u16::MAX as usize) as u16;
                let slots_len =
                    (slot_pool.len() - slots_start as usize).min(u16::MAX as usize) as u16;
                let dst_id = dst_opt.and_then(|d| interner.map.get(d).copied());
                let fp_id = interner.map.get(fp_s).copied();
                if dst_id.is_some() || fp_id.is_some() || args_len > 0 || slots_len > 0 {
                    ops.push(KirOp::CallIndirect {
                        line_no,
                        dst: dst_id,
                        fn_ptr: fp_id,
                        args_start,
                        args_len,
                        slots_start,
                        slots_len,
                    });
                }
                continue;
            }
            // 3. `store %addr, %val, align N`
            if let Some((addr_s, val_s)) = parse_kir_store(code) {
                let val_id = interner.map.get(val_s).copied();
                let is_zero = const_ints.get(val_s) == Some(&0) || val_s == "0";
                let is_m2 = const_ints.get(val_s) == Some(&-2);
                if let Some(&sid) = slot_map.get(addr_s) {
                    ops.push(KirOp::StoreSlot {
                        line_no,
                        slot: sid,
                        val: val_id,
                        is_zero,
                    });
                } else if let Some(&addr_id) = interner.map.get(addr_s) {
                    ops.push(KirOp::StorePtr {
                        line_no,
                        addr: addr_id,
                        val: val_id,
                        is_agg_reset_m2: is_m2,
                    });
                } else if let Some(vid) = val_id {
                    // Storing a tracked RC value into an untracked address (e.g. heap field
                    // `ptr_add` or `%bcast` or `inout` param): check UAF and mark escaped from
                    // `fresh_unreleased`!
                    ops.push(KirOp::StorePtr {
                        line_no,
                        addr: u32::MAX,
                        val: Some(vid),
                        is_agg_reset_m2: false,
                    });
                }
                continue;
            }
            // 4. `ret` / `ret %v`
            if code == "ret" || code.starts_with("ret ") {
                let val = code
                    .strip_prefix("ret ")
                    .and_then(|r| interner.map.get(r.trim()).copied());
                ops.push(KirOp::Ret { line_no, val });
                continue;
            }
            // 5. `jmp` / `br` edge args
            if code.starts_with("jmp ")
                || code.starts_with("br ")
                || code.starts_with("br.cold ")
                || code.starts_with("br.hot ")
            {
                let mut dummy_t = Vec::new();
                let mut eregs = Vec::new();
                parse_kir_term_targets(code, &mut dummy_t, &mut eregs);
                let args_start = arg_pool.len() as u32;
                for r in eregs {
                    if let Some(&rid) = interner.map.get(r) {
                        arg_pool.push(rid);
                    }
                }
                let args_len = (arg_pool.len() - args_start as usize).min(u16::MAX as usize) as u16;
                if args_len > 0 {
                    ops.push(KirOp::BranchEdge {
                        line_no,
                        args_start,
                        args_len,
                    });
                }
                continue;
            }
            // 6. Assignment instructions: `load`, `ptr_add`, `freeze`/`bitcast`, or generic redef
            if let Some(d) = dst_opt
                && d.starts_with('%')
            {
                let dst_id = interner.map.get(d).copied();
                if let Some(addr_s) = parse_kir_load(expr) {
                    if let Some(&sid) = slot_map.get(addr_s)
                        && let Some(did) = dst_id
                    {
                        ops.push(KirOp::LoadSlot { dst: did, slot: sid });
                    } else if let Some(&addr_id) = interner.map.get(addr_s) {
                        ops.push(KirOp::LoadPtr {
                            line_no,
                            dst: dst_id,
                            addr: addr_id,
                        });
                    } else if let Some(did) = dst_id {
                        ops.push(KirOp::Redef { dst: did });
                    }
                } else if let Some((base_s, off_s)) = parse_kir_ptr_add(expr) {
                    if let Some(&base_id) = interner.map.get(base_s) {
                        ops.push(KirOp::PtrAdd {
                            line_no,
                            dst: dst_id,
                            base: base_id,
                            is_neg8: const_ints.get(off_s) == Some(&-8),
                        });
                    } else if let Some(did) = dst_id {
                        ops.push(KirOp::Redef { dst: did });
                    }
                } else if let Some(src_s) = expr
                    .strip_prefix("freeze.ptr<as0> ")
                    .or_else(|| expr.strip_prefix("bitcast.ptr<as0> "))
                    && let (Some(did), Some(&sid)) = (dst_id, interner.map.get(src_s.trim()))
                {
                    ops.push(KirOp::AliasCopy {
                        line_no,
                        dst: did,
                        src: sid,
                    });
                } else if let Some(did) = dst_id {
                    ops.push(KirOp::Redef { dst: did });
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
            params,
            ops,
            succs,
        });
    }

    DecodedKirFn {
        blocks,
        reg_names: interner.names,
        num_slots: slot_map.len(),
        arg_pool,
        slot_pool,
        agg_slot_regs,
        has_arena,
    }
}

#[inline]
fn clear_ssa_reg(st: &mut KirRcState, dst: RegId) {
    st.may_released.remove(dst);
    st.min_retained.remove(dst);
    st.val_live_slot.remove(dst);
    st.fresh_unreleased.remove(dst);
    st.agg_hdr_base.remove(dst);
}

#[inline]
fn check_not_released(
    fname: &str,
    blk_label: &str,
    dfn: &DecodedKirFn<'_>,
    st: &KirRcState,
    reg: RegId,
    line_no: usize,
    ctx: &str,
    check_errors: bool,
) -> Result<(), String> {
    if check_errors && st.may_released.contains(reg) {
        let rname = dfn.reg_names[reg as usize];
        return Err(format!(
            "Kova KIR use-after-release in `@{fname}` block `{blk_label}` (line {line_no}): {ctx} uses already-released/consumed handle `{rname}`"
        ));
    }
    Ok(())
}

#[inline]
fn check_no_leaked_fresh(
    fname: &str,
    blk_label: &str,
    dfn: &DecodedKirFn<'_>,
    st: &KirRcState,
    line_no: usize,
    check_errors: bool,
) -> Result<(), String> {
    if check_errors
        && !dfn.has_arena
        && let Some(leaked) = st.fresh_unreleased.first_set()
    {
        let rname = dfn.reg_names[leaked as usize];
        return Err(format!(
            "Kova KIR unreleased fresh allocation / critical-edge imbalance in `@{fname}` block `{blk_label}` (line {line_no}): freshly allocated handle `{rname}` escapes function return without release or ownership transfer"
        ));
    }
    Ok(())
}

fn step_kir_block(
    fname: &str,
    dfn: &DecodedKirFn<'_>,
    blk: &DecodedBlock<'_>,
    mut st: KirRcState,
    check_errors: bool,
) -> Result<KirRcState, String> {
    for &p in &blk.params {
        clear_ssa_reg(&mut st, p);
    }

    for op in &blk.ops {
        match *op {
            KirOp::Retain {
                line_no,
                reg,
                amount,
                conditional,
            } => {
                check_not_released(fname, blk.label, dfn, &st, reg, line_no, "retain", check_errors)?;
                st.may_released.remove(reg);
                let cur = st.min_retained.get(reg).unwrap_or(0);
                // Conditional retains (`rc_inc_if_rec_shared`) guard a paired CoW mutation;
                // granting +1 credit ensures zero false positives on conditional-shared paths.
                let delta = if conditional { 1 } else { amount };
                st.min_retained.insert(reg, cur.saturating_add(delta));
            }
            KirOp::Release {
                line_no,
                callee,
                reg,
                conditional,
            } => {
                if conditional {
                    check_not_released(
                        fname,
                        blk.label,
                        dfn,
                        &st,
                        reg,
                        line_no,
                        callee,
                        check_errors,
                    )?;
                    st.fresh_unreleased.remove(reg);
                    continue;
                }
                if let Some(cnt) = st.min_retained.get_mut(reg)
                    && *cnt > 0
                {
                    *cnt -= 1;
                    if *cnt == 0 {
                        st.min_retained.remove(reg);
                    }
                    st.fresh_unreleased.remove(reg);
                    continue;
                }
                if st.may_released.contains(reg) {
                    if check_errors {
                        let rname = dfn.reg_names[reg as usize];
                        return Err(format!(
                            "Kova KIR double-drop / double-release in `@{fname}` block `{}` (line {line_no}): duplicate `@{callee}({rname})` without intervening retain or store",
                            blk.label
                        ));
                    }
                } else {
                    st.may_released.insert(reg);
                }
                st.fresh_unreleased.remove(reg);
                if let Some(slot) = st.val_live_slot.get(reg)
                    && !st.slot_is_zero.contains(slot)
                {
                    st.slot_may_released.insert(slot);
                }
            }
            KirOp::Call {
                line_no,
                callee,
                kind,
                dst,
                args_start,
                args_len,
                slots_start,
                slots_len,
                is_tailcall,
            } => {
                let args = &dfn.arg_pool[args_start as usize..args_start as usize + args_len as usize];
                let slots =
                    &dfn.slot_pool[slots_start as usize..slots_start as usize + slots_len as usize];
                for &a in args {
                    check_not_released(
                        fname,
                        blk.label,
                        dfn,
                        &st,
                        a,
                        line_no,
                        &format!("call `@{callee}`"),
                        check_errors,
                    )?;
                }
                match kind {
                    CalleeKind::ConsumeFirst => {
                        if let Some(&a0) = args.first() {
                            if let Some(cnt) = st.min_retained.get_mut(a0)
                                && *cnt > 0
                            {
                                *cnt -= 1;
                                if *cnt == 0 {
                                    st.min_retained.remove(a0);
                                }
                            } else {
                                st.may_released.insert(a0);
                                if let Some(slot) = st.val_live_slot.get(a0)
                                    && !st.slot_is_zero.contains(slot)
                                {
                                    st.slot_may_released.insert(slot);
                                }
                            }
                            st.fresh_unreleased.remove(a0);
                        }
                        // `push_ptr(list, elem)` / `index_set_ptr(list, idx, elem)` take ownership
                        // of pointer element args, whereas `flat_pod_push` / `flat_enum_push`
                        // value-copy the element without taking ownership of its shell.
                        let base = strip_unit_suffix(callee);
                        let value_copy_elem = base.contains("flat_pod_") || base.contains("flat_enum_");
                        if !value_copy_elem {
                            for &a in args.iter().skip(1) {
                                st.fresh_unreleased.remove(a);
                            }
                        }
                    }
                    CalleeKind::ReadOnly => {
                        // Read-only queries do NOT release or take ownership of fresh allocations.
                    }
                    CalleeKind::FreezeImmortal | CalleeKind::Other | CalleeKind::FreshAlloc => {
                        for &a in args {
                            st.fresh_unreleased.remove(a);
                        }
                    }
                    CalleeKind::Retain { .. }
                    | CalleeKind::CondRetain
                    | CalleeKind::Release
                    | CalleeKind::CondRelease => {}
                }
                // Address-taken local slots passed to a callee (`inout` / out-param) may be refreshed.
                for &sid in slots {
                    st.slot_may_released.remove(sid);
                    st.slot_is_zero.remove(sid);
                    st.val_live_slot.retain_val_ne(sid);
                }
                if is_tailcall {
                    check_no_leaked_fresh(fname, blk.label, dfn, &st, line_no, check_errors)?;
                }
                if let Some(d) = dst {
                    clear_ssa_reg(&mut st, d);
                    if matches!(kind, CalleeKind::FreshAlloc | CalleeKind::ConsumeFirst)
                        && !is_tailcall
                    {
                        st.fresh_unreleased.insert(d);
                    }
                }
            }
            KirOp::CallIndirect {
                line_no,
                dst,
                fn_ptr,
                args_start,
                args_len,
                slots_start,
                slots_len,
            } => {
                if let Some(fp) = fn_ptr {
                    check_not_released(
                        fname,
                        blk.label,
                        dfn,
                        &st,
                        fp,
                        line_no,
                        "call_indirect target",
                        check_errors,
                    )?;
                }
                let args = &dfn.arg_pool[args_start as usize..args_start as usize + args_len as usize];
                let slots =
                    &dfn.slot_pool[slots_start as usize..slots_start as usize + slots_len as usize];
                for &a in args {
                    check_not_released(
                        fname,
                        blk.label,
                        dfn,
                        &st,
                        a,
                        line_no,
                        "call_indirect arg",
                        check_errors,
                    )?;
                    st.fresh_unreleased.remove(a);
                }
                for &sid in slots {
                    st.slot_may_released.remove(sid);
                    st.slot_is_zero.remove(sid);
                    st.val_live_slot.retain_val_ne(sid);
                }
                if let Some(d) = dst {
                    clear_ssa_reg(&mut st, d);
                }
            }
            KirOp::LoadSlot { dst, slot } => {
                clear_ssa_reg(&mut st, dst);
                if st.slot_may_released.contains(slot) && !st.slot_is_zero.contains(slot) {
                    st.may_released.insert(dst);
                }
                st.val_live_slot.insert(dst, slot);
            }
            KirOp::LoadPtr { line_no, dst, addr } => {
                check_not_released(fname, blk.label, dfn, &st, addr, line_no, "load", check_errors)?;
                if let Some(d) = dst {
                    clear_ssa_reg(&mut st, d);
                }
            }
            KirOp::StoreSlot {
                line_no,
                slot,
                val,
                is_zero,
            } => {
                if let Some(v) = val {
                    check_not_released(
                        fname,
                        blk.label,
                        dfn,
                        &st,
                        v,
                        line_no,
                        "store value",
                        check_errors,
                    )?;
                    st.fresh_unreleased.remove(v);
                }
                st.slot_may_released.remove(slot);
                if is_zero {
                    st.slot_is_zero.insert(slot);
                } else {
                    st.slot_is_zero.remove(slot);
                }
                st.val_live_slot.retain_val_ne(slot);
            }
            KirOp::StorePtr {
                line_no,
                addr,
                val,
                is_agg_reset_m2,
            } => {
                if addr != u32::MAX {
                    if is_agg_reset_m2
                        && let Some(agg_base) = st.agg_hdr_base.get(addr)
                    {
                        // Explicit stack `agg_slot` header reset (`ptr[-8] = -2`) begins a fresh
                        // stack lifetime on loop reuse.
                        clear_ssa_reg(&mut st, agg_base);
                    } else {
                        check_not_released(
                            fname,
                            blk.label,
                            dfn,
                            &st,
                            addr,
                            line_no,
                            "store target",
                            check_errors,
                        )?;
                    }
                }
                if let Some(v) = val {
                    check_not_released(
                        fname,
                        blk.label,
                        dfn,
                        &st,
                        v,
                        line_no,
                        "store value",
                        check_errors,
                    )?;
                    st.fresh_unreleased.remove(v);
                }
            }
            KirOp::PtrAdd {
                line_no,
                dst,
                base,
                is_neg8,
            } => {
                let is_agg_hdr_addr = is_neg8 && dfn.agg_slot_regs.contains(base);
                if !is_agg_hdr_addr {
                    check_not_released(
                        fname,
                        blk.label,
                        dfn,
                        &st,
                        base,
                        line_no,
                        "ptr_add",
                        check_errors,
                    )?;
                }
                if let Some(d) = dst {
                    clear_ssa_reg(&mut st, d);
                    if is_agg_hdr_addr {
                        st.agg_hdr_base.insert(d, base);
                    }
                }
            }
            KirOp::AliasCopy { line_no, dst, src } => {
                check_not_released(
                    fname,
                    blk.label,
                    dfn,
                    &st,
                    src,
                    line_no,
                    "freeze/bitcast",
                    check_errors,
                )?;
                clear_ssa_reg(&mut st, dst);
                if st.fresh_unreleased.contains(src) {
                    st.fresh_unreleased.remove(src);
                    st.fresh_unreleased.insert(dst);
                }
                if let Some(slot) = st.val_live_slot.get(src) {
                    st.val_live_slot.insert(dst, slot);
                }
                if let Some(c) = st.min_retained.get(src) {
                    st.min_retained.insert(dst, c);
                }
            }
            KirOp::Ret { line_no, val } => {
                if let Some(v) = val {
                    check_not_released(fname, blk.label, dfn, &st, v, line_no, "ret", check_errors)?;
                    st.fresh_unreleased.remove(v);
                }
                check_no_leaked_fresh(fname, blk.label, dfn, &st, line_no, check_errors)?;
            }
            KirOp::BranchEdge {
                line_no,
                args_start,
                args_len,
            } => {
                let args = &dfn.arg_pool[args_start as usize..args_start as usize + args_len as usize];
                for &a in args {
                    check_not_released(
                        fname,
                        blk.label,
                        dfn,
                        &st,
                        a,
                        line_no,
                        "branch edge arg",
                        check_errors,
                    )?;
                    st.fresh_unreleased.remove(a);
                }
            }
            KirOp::Redef { dst } => {
                clear_ssa_reg(&mut st, dst);
            }
        }
    }

    Ok(st)
}

fn join_kir_states(dst: &mut KirRcState, incoming: &KirRcState) -> bool {
    let mut changed = false;
    changed |= dst.may_released.union_with(&incoming.may_released);
    changed |= dst.slot_may_released.union_with(&incoming.slot_may_released);
    changed |= dst.slot_is_zero.intersect_with(&incoming.slot_is_zero);
    changed |= dst.min_retained.intersect_min(&incoming.min_retained);
    changed |= dst.val_live_slot.intersect_eq(&incoming.val_live_slot);
    changed |= dst.fresh_unreleased.union_with(&incoming.fresh_unreleased);
    changed |= dst.agg_hdr_base.intersect_eq(&incoming.agg_hdr_base);
    changed
}

fn verify_single_kir_fn(fname: &str, lines: &[(usize, &str)]) -> Result<(), String> {
    let (has_rc_activity, has_arena) = check_rule1_cfg_hygiene(fname, lines)?;
    if !has_rc_activity || is_low_level_runtime_helper(fname) {
        return Ok(());
    }

    let dfn = decode_kir_fn(lines, has_arena);
    if dfn.blocks.is_empty() {
        return Ok(());
    }
    let num_regs = dfn.reg_names.len();
    let num_slots = dfn.num_slots;
    if num_regs == 0 && num_slots == 0 {
        return Ok(());
    }

    // Fast path for single-block functions: one straight-line checked pass.
    if dfn.blocks.len() == 1 {
        let init = KirRcState::new(num_regs, num_slots);
        step_kir_block(fname, &dfn, &dfn.blocks[0], init, true)?;
        return Ok(());
    }

    let mut in_states: Vec<Option<KirRcState>> = vec![None; dfn.blocks.len()];
    let mut in_queue: Vec<bool> = vec![false; dfn.blocks.len()];
    let mut worklist: VecDeque<usize> = VecDeque::with_capacity(dfn.blocks.len());
    in_states[0] = Some(KirRcState::new(num_regs, num_slots));
    in_queue[0] = true;
    worklist.push_back(0);

    // Phase 1: monotone forward CFG worklist fixpoint (always terminates).
    while let Some(bi) = worklist.pop_front() {
        in_queue[bi] = false;
        let Some(entry_st) = in_states[bi].clone() else {
            continue;
        };
        let out_st = step_kir_block(fname, &dfn, &dfn.blocks[bi], entry_st, false)?;
        for &si in &dfn.blocks[bi].succs {
            let changed = match &mut in_states[si] {
                None => {
                    in_states[si] = Some(out_st.clone());
                    true
                }
                Some(existing) => join_kir_states(existing, &out_st),
            };
            if changed && !in_queue[si] {
                in_queue[si] = true;
                worklist.push_back(si);
            }
        }
    }

    // Phase 2: checked audit pass over every reachable block at fixpoint.
    for (bi, blk) in dfn.blocks.iter().enumerate() {
        if let Some(entry_st) = in_states[bi].clone() {
            step_kir_block(fname, &dfn, blk, entry_st, true)?;
        }
    }
    Ok(())
}
