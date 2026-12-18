//! Record MVS Copy-on-Write Emitters & Uniqueness/Fresh-Return Analyses.
//! Extracted from `validate.rs` to keep modules concise (`H15`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::prep::KovaProgramMeta;
use super::types::*;
use super::validate::is_non_escaping_readonly_sig;

/// Returns `true` when `tn_opt` is a Perceus refcounted COW/immutable heap value
/// (`List[...]`, `Bytes`, `Array`, or `Text`).
/// True iff `raw` refers to a user-declared record or enum in `meta` (which uses heap-record /
/// boxed-enum Perceus headers rather than runtime `TautObj*` COW headers, even when its short
/// name collides with a runtime handle name such as `Arena` or `Cell` — `DEF-201`).
pub(crate) fn is_user_declared_record_or_enum(
    raw: &str,
    short_base: &str,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    let Some(m) = meta else {
        return false;
    };
    let trimmed = raw.trim();
    let no_dyn = trimmed.strip_prefix("dyn ").unwrap_or(trimmed).trim();
    let qual_base = no_dyn.split('[').next().unwrap_or(no_dyn).trim();
    if m.record_fields.contains_key(qual_base) || m.record_fields.contains_key(short_base) {
        return true;
    }
    if m.record_fields
        .keys()
        .any(|rn| rn.rsplit('.').next().unwrap_or(rn.as_str()) == short_base)
    {
        return true;
    }
    m.enum_variant_fields.keys().any(|(en, _)| {
        let ebase = en.split('[').next().unwrap_or(en).trim();
        ebase == qual_base || ebase.rsplit('.').next().unwrap_or(ebase) == short_base
    })
}

/// True iff `raw` is a non-List runtime `TautObj*` handle type that is NOT shadowed by a
/// user-declared record or enum in `meta` (`DEF-201`).
pub(crate) fn is_runtime_cow_handle_ty(
    raw: &str,
    include_array: bool,
    include_cell: bool,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    let base = strip_type_generics(raw);
    if matches!(base.as_str(), "Bytes" | "Text") || (include_array && base == "Array") {
        return true;
    }
    let is_rt_handle = matches!(
        base.as_str(),
        "Mutex"
            | "Channel"
            | "AtomicInt"
            | "Weak"
            | "RwLock"
            | "CondVar"
            | "Arena"
            | "BytesSlice"
            | "StringBuf"
    ) || (include_cell && base == "Cell");
    is_rt_handle && !is_user_declared_record_or_enum(raw, &base, meta)
}

pub(crate) fn is_cow_rc_ty(
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    is_known_list_ty_name(tn_opt)
        || flat_pod_list_words_if_enabled(tn_opt, flat_pod_enabled, meta).is_some()
        || tn_opt.is_some_and(|t| {
            is_closure_ty_name(t) || is_runtime_cow_handle_ty(t, true, true, meta)
        })
}

/// Visits `MirVal` operands of `inst` that are actually read at KIR codegen for Perceus
/// heap-record / boxed-enum `RecRcPlan` liveness & single-move eligibility (`DEF-199`).
///
/// Mirrors `taut_mir::rc_analysis::plan_builder` (`313–346`): `taut-mir` lowers nested `inout`
/// call arguments and method receivers by storing the moved-out leaf into an owning temp slot
/// (`__mir_inout_*` / `__mir_rmw_*`) and still listing that SSA value in `Call.args[ai]` /
/// `MethodCall.receiver`. Kova's `calls.rs` and `calls_method.rs` pass `&%slot` and never read
/// the SSA register; skipping ONLY those slot-backed `inout` positions lets `owned_single_move_vals`
/// transfer `+1` into the slot without a spurious `@kova_taut_rec_rc_inc` (which otherwise forces
/// unconditional `rclone_slow` + O(N^2) CoW amplification), while still visiting any non-`inout`
/// aliased uses of the same value (e.g. `self.a.merge(self.a)`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn visit_effective_rec_rc_inst_uses(
    f: &MirFunction,
    inst: &MirInst,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    perceus_plan: &taut_mir::perceus::MirPerceusPlan,
    inout_param_names: &BTreeSet<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    mut cb: impl FnMut(MirVal),
) {
    let is_owning_rec_slot = |sn: &str, fallback_val: MirVal| -> bool {
        (perceus_plan.is_managed(sn)
            || inout_param_names.contains(sn)
            || sn.starts_with("__mir_rmw_"))
            && super::rec_rc::is_rc_rec_or_enum_ty(
                local_ty_names
                    .get(sn)
                    .or_else(|| val_ty_names.get(&fallback_val))
                    .map(String::as_str),
                layouts,
                unboxed_scalar_records,
                flat_pod_enabled,
                meta,
            )
    };
    match inst {
        MirInst::Call {
            dst, callee, args, ..
        } if f.call_inout_writebacks.contains_key(dst) => {
            let csig = sigs.get(callee);
            let wbs = &f.call_inout_writebacks[dst];
            for (ai, &u) in args.iter().enumerate() {
                let is_slot_backed_inout = csig.is_some_and(|s| s.inout_indices.contains(&ai))
                    && wbs
                        .iter()
                        .any(|(pi, sn)| *pi == ai && is_owning_rec_slot(sn, u));
                if !is_slot_backed_inout {
                    cb(u);
                }
            }
        }
        MirInst::MethodCall {
            dst,
            receiver,
            method,
            args,
            inout_slot,
            ..
        } if inout_slot.is_some() || f.call_inout_writebacks.contains_key(dst) => {
            let msig = resolve_method_sig(
                sigs,
                val_ty_names.get(receiver).map(String::as_str),
                method,
            );
            let is_builtin_method = matches!(
                method.as_str(),
                "push"
                    | "pop"
                    | "clear"
                    | "len"
                    | "is_empty"
                    | "append"
                    | "append_range"
                    | "to_bytes"
                    | "to_text"
                    | "push_u16_le"
                    | "push_u32_le"
                    | "push_u64_le"
                    | "write_u16_le"
                    | "write_u32_le"
                    | "write_u64_le"
                    | "read_u16_le"
                    | "read_u32_le"
                    | "read_u64_le"
                    | "wrapping_add"
                    | "wrapping_sub"
                    | "wrapping_mul"
                    | "saturating_add"
                    | "saturating_sub"
                    | "saturating_mul"
                    | "rotl"
                    | "rotr"
                    | "clz"
                    | "ctz"
                    | "popcnt"
                    | "bswap"
                    | "to_bits"
                    | "byte_at"
            );
            let recv_slot_backed = !is_builtin_method
                && msig.is_some_and(|s| s.inout_indices.contains(&0))
                && inout_slot
                    .as_deref()
                    .is_some_and(|sn| is_owning_rec_slot(sn, *receiver));
            if !recv_slot_backed {
                cb(*receiver);
            }
            let wbs = f.call_inout_writebacks.get(dst);
            for (ai, &u) in args.iter().enumerate() {
                let pidx = ai + 1;
                let is_slot_backed_inout = !is_builtin_method
                    && msig.is_some_and(|s| s.inout_indices.contains(&pidx))
                    && wbs.is_some_and(|pairs| {
                        pairs
                            .iter()
                            .any(|(pi, sn)| *pi == pidx && is_owning_rec_slot(sn, u))
                    });
                if !is_slot_backed_inout {
                    cb(u);
                }
            }
        }
        _ => super::ssa_opt::visit_inst_uses(inst, cb),
    }
}

pub(crate) use super::containers::{
    emit_drop_exclusive_rec_cows, emit_mark_list_extend_shared_if_needed,
    emit_mark_list_records_shared_if_needed, emit_mark_list_records_shared_if_rc_shared,
};

/// Emit `call.void @kova_taut_rc_inc(vreg)` if `vreg` holds a COW container (`List`/`Bytes`/`Text`).
/// Note: `List[BoxedRec]` elements remain `hdr = 3` across read-only shares (`@__kova_drop_list_*`
/// drops them once at `rc == 1`) and are marked shared lazily iff a CoW-cloning mutation sees `rc != 1`.
pub(crate) fn emit_cow_rc_inc(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) {
    if is_cow_rc_ty(tn_opt, flat_pod_enabled, meta) {
        extern_decls.insert(
            "kova_taut_rc_inc".to_string(),
            "extern fn @kova_taut_rc_inc(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc({})", vreg);
    }
}

/// Increment a heap record or boxed enum's Perceus reference count (`ptr[-8] += 1` iff `> 0`),
/// ignoring static `.rodata` (`0`), immortal (`-4`), and stack `agg_slots` (`-2`) headers.
pub(crate) fn emit_rec_rc_inc(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt || !layouts.is_known_heap_record_or_enum(tn_opt, unboxed_scalar_records) {
        return;
    }
    extern_decls.insert(
        "kova_taut_rec_rc_inc".to_string(),
        "extern fn @kova_taut_rec_rc_inc(ptr<as0>) -> () cc(c)".to_string(),
    );
    let _ = writeln!(body_out, "    call.void @kova_taut_rec_rc_inc({})", vreg);
}

/// Minimum record word count to emit a shared out-of-line cold CoW clone helper
/// `@__kova_cow_clone_<Record>` instead of inline-expanding the word-copy + `rc_inc` loop
/// at every mutation site (`DEF-215b`).
pub(crate) const OUT_OF_LINE_COW_CLONE_MIN_WORDS: usize = 3;

/// Descriptor for a shared out-of-line record CoW clone helper `@__kova_cow_clone_<Key>`
/// placed in the shared helper unit (`FnKind::DropHelper`), mirroring `@__kova_drop_rec_*`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct CowCloneHelperSpec {
    pub(crate) helper_name: String,
    /// Per-word kind for `0..nwords`:
    /// - `0`: raw 8-byte scalar word (`load.i64` + `store`)
    /// - `1`: Perceus COW container (`load.ptr<as0>` + `@kova_taut_rc_inc` + `store`)
    /// - `2`: Perceus heap record / boxed enum (`load.ptr<as0>` + `@kova_taut_rec_rc_inc` + `store`)
    pub(crate) word_kinds: Vec<u8>,
}

impl CowCloneHelperSpec {
    #[inline]
    pub(crate) fn has_rc_words(&self) -> bool {
        self.word_kinds.iter().any(|&k| k != 0)
    }
}

fn cow_clone_word_kinds_hash(word_kinds: &[u8]) -> u32 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    h ^= word_kinds.len() as u64;
    h = h.wrapping_mul(0x0000_0100_0000_01b3);
    for &b in word_kinds {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    (h ^ (h >> 32)) as u32
}

fn sanitize_cow_clone_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    let trimmed = out.trim_matches('_');
    if trimmed.is_empty() {
        "Rec".to_string()
    } else {
        trimmed.to_string()
    }
}

/// Computes `(helper_name, has_rc_words)` and registers the shared out-of-line CoW clone helper
/// `@__kova_cow_clone_<Record>` in `needed_cow_clone_helpers`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn register_cow_clone_helper(
    needed_cow_clone_helpers: &mut BTreeMap<String, CowCloneHelperSpec>,
    rec_tn: Option<&str>,
    nwords: usize,
    field_tys: &[String],
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> (String, bool) {
    let nw = nwords.max(1);
    let mut word_kinds = Vec::with_capacity(nw);
    for w in 0..nw {
        let fty_opt = field_tys
            .get(w)
            .map(|s| s.as_str())
            .filter(|s| !s.is_empty());
        let is_cow = uses_taut_rt && is_cow_rc_ty(fty_opt, flat_pod_enabled, meta);
        let is_nested_rec = uses_taut_rt
            && !is_cow
            && layouts.is_known_heap_record_or_enum(fty_opt, unboxed_scalar_records);
        let kind = if is_cow {
            1u8
        } else if is_nested_rec {
            2u8
        } else {
            0u8
        };
        word_kinds.push(kind);
    }
    let has_rc = word_kinds.iter().any(|&k| k != 0);
    let base = match rec_tn.map(str::trim).filter(|s| !s.is_empty() && *s != "Any") {
        Some(rn) => format!("__kova_cow_clone_{}", sanitize_cow_clone_ident(rn)),
        None => format!(
            "__kova_cow_clone_w{}_{:08x}",
            nw,
            cow_clone_word_kinds_hash(&word_kinds)
        ),
    };
    let helper_name = match needed_cow_clone_helpers.get(&base) {
        None => {
            needed_cow_clone_helpers.insert(
                base.clone(),
                CowCloneHelperSpec {
                    helper_name: base.clone(),
                    word_kinds,
                },
            );
            base
        }
        Some(existing) if existing.word_kinds == word_kinds => base,
        Some(_) => {
            let disambig = format!("{}_{:08x}", base, cow_clone_word_kinds_hash(&word_kinds));
            needed_cow_clone_helpers
                .entry(disambig.clone())
                .or_insert_with(|| CowCloneHelperSpec {
                    helper_name: disambig.clone(),
                    word_kinds,
                });
            disambig
        }
    };
    (helper_name, has_rc)
}

/// Emits pure-KIR definitions for all referenced `@__kova_cow_clone_<Record>` cold helpers
/// into the shared helper unit (`FnKind::DropHelper`, zero inline N-word clone bloat!).
pub(crate) fn emit_needed_cow_clone_helpers(
    needed_cow_clone_helpers: &BTreeMap<String, CowCloneHelperSpec>,
    extern_decls: &mut BTreeMap<String, String>,
    out: &mut String,
) {
    if needed_cow_clone_helpers.is_empty() {
        return;
    }
    extern_decls.insert(
        "kova_taut_alloc_words".to_string(),
        "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
    );
    let mut needs_cow_inc = false;
    let mut needs_rec_inc = false;
    for spec in needed_cow_clone_helpers.values() {
        let nw = spec.word_kinds.len().max(1);
        let has_rc = spec.has_rc_words();
        if has_rc {
            let _ = writeln!(
                out,
                "\nfn @{}(ptr<as0>, i64) -> (ptr<as0>) cc(c) {{",
                spec.helper_name
            );
            let _ = writeln!(out, "entry(ptr<as0> %src, i64 %skip):");
        } else {
            let _ = writeln!(
                out,
                "\nfn @{}(ptr<as0>) -> (ptr<as0>) cc(c) {{",
                spec.helper_name
            );
            let _ = writeln!(out, "entry(ptr<as0> %src):");
        }
        let _ = writeln!(out, "    %nw = const.i64 {}", nw);
        let _ = writeln!(out, "    %dst = call.ptr<as0> @kova_taut_alloc_words(%nw)");
        // Copy all scalar words unconditionally first (zero branches).
        for (w, &kind) in spec.word_kinds.iter().enumerate() {
            if kind != 0 {
                continue;
            }
            let _ = writeln!(out, "    %so_{w} = const.i64 {}", w * 8);
            let _ = writeln!(out, "    %sp_{w} = ptr_add.ptr<as0> %src, %so_{w}");
            let _ = writeln!(out, "    %dp_{w} = ptr_add.ptr<as0> %dst, %so_{w}");
            let _ = writeln!(out, "    %sv_{w} = load.i64 %sp_{w}, align 8");
            let _ = writeln!(out, "    store %dp_{w}, %sv_{w}, align 8");
        }
        // Copy RC-bearing words gated by `%skip != w` (leaving skipped word zeroed from alloc_words).
        for (w, &kind) in spec.word_kinds.iter().enumerate() {
            if kind == 0 {
                continue;
            }
            if kind == 1 {
                needs_cow_inc = true;
            } else {
                needs_rec_inc = true;
            }
            let _ = writeln!(out, "    %wk_{w} = const.i64 {w}");
            let _ = writeln!(out, "    %do_{w} = icmp.ne.i1 %skip, %wk_{w}");
            let _ = writeln!(out, "    br %do_{w}, cp_{w}(), nx_{w}()");
            let _ = writeln!(out, "cp_{w}():");
            let _ = writeln!(out, "    %ro_{w} = const.i64 {}", w * 8);
            let _ = writeln!(out, "    %rsp_{w} = ptr_add.ptr<as0> %src, %ro_{w}");
            let _ = writeln!(out, "    %rdp_{w} = ptr_add.ptr<as0> %dst, %ro_{w}");
            let _ = writeln!(out, "    %rv_{w} = load.ptr<as0> %rsp_{w}, align 8");
            if kind == 1 {
                let _ = writeln!(out, "    call.void @kova_taut_rc_inc(%rv_{w})");
            } else {
                let _ = writeln!(out, "    call.void @kova_taut_rec_rc_inc(%rv_{w})");
            }
            let _ = writeln!(out, "    store %rdp_{w}, %rv_{w}, align 8");
            let _ = writeln!(out, "    jmp nx_{w}()");
            let _ = writeln!(out, "nx_{w}():");
        }
        let _ = writeln!(out, "    ret %dst");
        let _ = writeln!(out, "}}");
    }
    if needs_cow_inc {
        extern_decls.insert(
            "kova_taut_rc_inc".to_string(),
            "extern fn @kova_taut_rc_inc(ptr<as0>) -> () cc(c)".to_string(),
        );
    }
    if needs_rec_inc {
        extern_decls.insert(
            "kova_taut_rec_rc_inc".to_string(),
            "extern fn @kova_taut_rec_rc_inc(ptr<as0>) -> () cc(c)".to_string(),
        );
    }
}

/// Emit a fresh heap clone of a record (`@kova_taut_alloc_words(nwords)` with header `[-8] == 1`),
/// copying every non-`skip_slot` word, emitting `@kova_taut_rc_inc` on every copied COW
/// `List`/`Bytes` field, and marking every copied nested heap-record field as shared (`[-8] = 2`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_clone_record(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    src_ptr: &str,
    nwords: usize,
    field_tys: &[String],
    skip_slot: Option<usize>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> String {
    extern_decls.insert(
        "kova_taut_alloc_words".to_string(),
        "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
    );
    let nw = next_tmp("cnw");
    let cloned = next_tmp("rcl");
    let _ = writeln!(body_out, "    {} = const.i64 {}", nw, nwords.max(1));
    let _ = writeln!(
        body_out,
        "    {} = call.ptr<as0> @kova_taut_alloc_words({})",
        cloned, nw
    );
    for w in 0..nwords.max(1) {
        if skip_slot == Some(w) {
            continue;
        }
        let coff = next_tmp("coff");
        let sptr = next_tmp("csptr");
        let dptr = next_tmp("cdptr");
        let cval = next_tmp("cw");
        let _ = writeln!(body_out, "    {} = const.i64 {}", coff, w * 8);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sptr, src_ptr, coff);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", dptr, cloned, coff);
        let fty_opt = field_tys
            .get(w)
            .map(|s| s.as_str())
            .filter(|s| !s.is_empty());
        let is_cow = uses_taut_rt && is_cow_rc_ty(fty_opt, flat_pod_enabled, meta);
        let is_nested_rec = uses_taut_rt
            && !is_cow
            && layouts.is_known_heap_record_or_enum(fty_opt, unboxed_scalar_records);
        if is_cow {
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cval, sptr);
            emit_cow_rc_inc(
                body_out,
                extern_decls,
                &cval,
                fty_opt,
                flat_pod_enabled,
                meta,
            );
            let _ = writeln!(body_out, "    store {}, {}, align 8", dptr, cval);
        } else if is_nested_rec {
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cval, sptr);
            emit_rec_rc_inc(
                body_out,
                extern_decls,
                &cval,
                fty_opt,
                layouts,
                unboxed_scalar_records,
                uses_taut_rt,
            );
            let _ = writeln!(body_out, "    store {}, {}, align 8", dptr, cval);
        } else {
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", cval, sptr);
            let _ = writeln!(body_out, "    store {}, {}, align 8", dptr, cval);
        }
    }
    cloned
}

/// Runtime MVS uniqueness check + cold-path one-time CoW clone for a non-unique heap record.
///
/// Fast path (`src_ptr[-8] == 1`): 0 allocations, 0 `rc_inc`s, direct fallthrough (`O(1)`).
/// Cold path (`src_ptr[-8] != 1`): clones once via `emit_clone_record` (`cloned[-8] == 1`),
/// optionally updates `update_slot` (`store sreg, %cloned`), and merges via `rclone_done_K`.
/// Eliminates `O(N^2)` cloning/CoW blowups when an aliased record is mutated inside a loop!
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_ensure_unique_record(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    needed_cow_clone_helpers: &mut BTreeMap<String, CowCloneHelperSpec>,
    next_tmp: &mut impl FnMut(&str) -> String,
    split_counter: &mut usize,
    bb_id: u32,
    src_ptr: &str,
    rec_tn: Option<&str>,
    nwords: usize,
    field_tys: &[String],
    skip_slot: Option<usize>,
    update_slot: Option<&str>,
    release_borrow_on_clone: bool,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> String {
    let sid = *split_counter;
    *split_counter += 1;
    let slow_lbl = format!("rclone_slow_{}_{}", bb_id, sid);
    let done_lbl = format!("rclone_done_{}_{}", bb_id, sid);
    let m8 = next_tmp("rm8");
    let hp = next_tmp("rhp");
    let rc = next_tmp("rrc");
    let c1 = next_tmp("rc1");
    let cm2 = next_tmp("rcm2");
    let n1 = next_tmp("rn1");
    let nm2 = next_tmp("rnm2");
    let shared = next_tmp("rsh");
    let uniq = next_tmp("runiq");
    let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, src_ptr, m8);
    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", rc, hp);
    let _ = writeln!(body_out, "    {} = const.i64 1", c1);
    let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", n1, rc, c1);
    let _ = writeln!(body_out, "    {} = const.i64 -2", cm2);
    let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", nm2, rc, cm2);
    let _ = writeln!(body_out, "    {} = and.i1 {}, {}", shared, n1, nm2);
    let _ = writeln!(
        body_out,
        "    br.cold {}, {}(), {}({})",
        shared, slow_lbl, done_lbl, src_ptr
    );
    let _ = writeln!(body_out, "{}():", slow_lbl);
    let cloned = if uses_taut_rt && nwords >= OUT_OF_LINE_COW_CLONE_MIN_WORDS {
        let (helper_name, has_rc) = register_cow_clone_helper(
            needed_cow_clone_helpers,
            rec_tn,
            nwords,
            field_tys,
            layouts,
            unboxed_scalar_records,
            flat_pod_enabled,
            meta,
            uses_taut_rt,
        );
        let rcl = next_tmp("rcl");
        if has_rc {
            let sk = next_tmp("csk");
            let sk_val = skip_slot.map(|s| s as i64).unwrap_or(-1);
            let _ = writeln!(body_out, "    {} = const.i64 {}", sk, sk_val);
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @{}({}, {})",
                rcl, helper_name, src_ptr, sk
            );
        } else {
            let _ = writeln!(
                body_out,
                "    {} = call.ptr<as0> @{}({})",
                rcl, helper_name, src_ptr
            );
        }
        rcl
    } else {
        emit_clone_record(
            body_out,
            extern_decls,
            next_tmp,
            src_ptr,
            nwords,
            field_tys,
            skip_slot,
            layouts,
            unboxed_scalar_records,
            flat_pod_enabled,
            meta,
            uses_taut_rt,
        )
    };
    if let Some(sreg) = update_slot {
        let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, cloned);
    }
    if uses_taut_rt {
        let _ = release_borrow_on_clone;
        extern_decls.insert(
            "kova_taut_rec_rc_dec_shared".to_string(),
            "extern fn @kova_taut_rec_rc_dec_shared(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(
            body_out,
            "    call.void @kova_taut_rec_rc_dec_shared({})",
            src_ptr
        );
    }
    let _ = writeln!(body_out, "    jmp {}({})", done_lbl, cloned);
    let _ = writeln!(body_out, "{}(ptr<as0> {}):", done_lbl, uniq);
    uniq
}

/// Fail-closed uniqueness analysis for locally owned (and uniquely-owned `inout`) heap records.
///
/// A local `L` is in `unique_local_records` iff:
/// - `L` is NOT a by-value parameter and NOT address-taken (`escaping_locals`).
/// - Every `StoreLocal(L, val)` stores ONLY a fresh single-use `AllocRecord`, a self-updating
///   `FieldStore` on `L`, or a fresh single-use return from `fresh_record_return_fns`.
/// - `L` NEVER escapes into another local, container/aggregate, `BlockParam`, or escaping call
///   (and if `L` is an `inout` param, `L` is never returned either).
/// - Under the Unique-Inout Record Invariant (callers clone non-unique records before passing
///   them as `inout`), an `inout` param satisfying these rules is guaranteed uniquely owned!
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_unique_local_records(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    fresh_record_return_fns: &BTreeSet<String>,
    inout_preserves_unique: &BTreeMap<String, BTreeSet<usize>>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut unique = BTreeSet::new();
    let by_val_params: BTreeSet<&str> = f
        .params
        .iter()
        .enumerate()
        .filter(|(pi, _)| !f.inout_params.contains(pi))
        .map(|(_, (n, _))| n.as_str())
        .collect();

    let mut candidates: BTreeSet<String> = BTreeSet::new();
    for (lname, tn) in local_ty_names {
        if by_val_params.contains(lname.as_str()) || escaping_locals.contains(lname) {
            continue;
        }
        if layouts.is_known_heap_record(Some(tn.as_str()), unboxed_scalar_records) {
            candidates.insert(lname.clone());
        }
    }
    // Also consider non-by-val locals mutated via `FieldStore` when local type name was erased to `Any`.
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::FieldStore { target, .. } = inst
                && let Some(ln) = val_local_origin.get(target)
                && !by_val_params.contains(ln.as_str())
                && !escaping_locals.contains(ln)
            {
                let tn = local_ty_names.get(ln).map(String::as_str);
                if tn.is_none()
                    || tn == Some("Any")
                    || layouts.is_known_heap_record(tn, unboxed_scalar_records)
                {
                    candidates.insert(ln.clone());
                }
            }
        }
    }
    if candidates.is_empty() {
        return unique;
    }

    // Count uses of each SSA value so fresh `AllocRecord` / fresh-return values cannot be
    // simultaneously stored into two locals or an aggregate AND a candidate local.
    let mut val_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { val, .. } => *val_uses.entry(*val).or_insert(0) += 1,
                MirInst::FieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::EnumTagEq { target, .. } => *val_uses.entry(*target).or_insert(0) += 1,
                MirInst::FieldStore { target, val, .. } => {
                    *val_uses.entry(*target).or_insert(0) += 1;
                    *val_uses.entry(*val).or_insert(0) += 1;
                }
                MirInst::LoadIndex { target, index, .. } => {
                    *val_uses.entry(*target).or_insert(0) += 1;
                    *val_uses.entry(*index).or_insert(0) += 1;
                }
                MirInst::StoreIndex { index, val, .. } => {
                    *val_uses.entry(*index).or_insert(0) += 1;
                    *val_uses.entry(*val).or_insert(0) += 1;
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        *val_uses.entry(*e).or_insert(0) += 1;
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        *val_uses.entry(*fv).or_insert(0) += 1;
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        *val_uses.entry(*fv).or_insert(0) += 1;
                    }
                }
                MirInst::Call { args, .. } => {
                    for a in args {
                        *val_uses.entry(*a).or_insert(0) += 1;
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    *val_uses.entry(*receiver).or_insert(0) += 1;
                    for a in args {
                        *val_uses.entry(*a).or_insert(0) += 1;
                    }
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    *val_uses.entry(*lhs).or_insert(0) += 1;
                    *val_uses.entry(*rhs).or_insert(0) += 1;
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    *val_uses.entry(*operand).or_insert(0) += 1;
                }
                MirInst::MemLoad { ptr, .. } => *val_uses.entry(*ptr).or_insert(0) += 1,
                MirInst::MemStore { ptr, val, .. } => {
                    *val_uses.entry(*ptr).or_insert(0) += 1;
                    *val_uses.entry(*val).or_insert(0) += 1;
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => *val_uses.entry(*v).or_insert(0) += 1,
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    *val_uses.entry(*a).or_insert(0) += 1;
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                *val_uses.entry(*cond).or_insert(0) += 1;
                for a in then_args.iter().chain(else_args.iter()) {
                    *val_uses.entry(*a).or_insert(0) += 1;
                }
            }
            _ => {}
        }
    }

    enum RecSrc {
        FreshSingle,
        SelfFieldStore(String),
    }
    let mut val_rec_src: BTreeMap<MirVal, RecSrc> = BTreeMap::new();
    let mut fs_dst_to_local: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord { dst, .. } => {
                    if val_uses.get(dst).copied().unwrap_or(0) <= 1 {
                        val_rec_src.insert(*dst, RecSrc::FreshSingle);
                    }
                }
                MirInst::FieldStore { dst, target, .. } => {
                    if let Some(ln) = val_local_origin.get(target) {
                        val_rec_src.insert(*dst, RecSrc::SelfFieldStore(ln.clone()));
                        fs_dst_to_local.insert(*dst, ln.clone());
                    }
                }
                MirInst::Call { dst, callee, .. } => {
                    if fresh_record_return_fns.contains(callee)
                        && val_uses.get(dst).copied().unwrap_or(0) <= 1
                    {
                        val_rec_src.insert(*dst, RecSrc::FreshSingle);
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    ..
                } => {
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    if let Some(msig) = resolve_method_sig(sigs, recv_tn, method)
                        && sigs
                            .iter()
                            .find(|(_, s)| s.kir_name == msig.kir_name)
                            .is_some_and(|(orig, _)| fresh_record_return_fns.contains(orig))
                        && val_uses.get(dst).copied().unwrap_or(0) <= 1
                    {
                        val_rec_src.insert(*dst, RecSrc::FreshSingle);
                    }
                }
                _ => {}
            }
        }
    }

    let mut disqualified: BTreeSet<String> = BTreeSet::new();
    let mut initialized: BTreeSet<String> = BTreeSet::new();
    for pname in inout_param_map.keys() {
        if candidates.contains(pname) {
            initialized.insert(pname.clone());
        }
    }
    // Disqualify any local passed TWICE as inout to the exact same call (`foo(r, r)`).
    for pairs in f.call_inout_writebacks.values() {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        for (_, ln) in pairs {
            if !seen.insert(ln.as_str()) {
                disqualified.insert(ln.clone());
            }
        }
    }
    let disq_val = |v: &MirVal, disq: &mut BTreeSet<String>| {
        if let Some(ln) = val_local_origin.get(v) {
            disq.insert(ln.clone());
        }
        if let Some(ln) = fs_dst_to_local.get(v) {
            disq.insert(ln.clone());
        }
    };

    let mut fs_stored_to_self: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if candidates.contains(name) {
                        match val_rec_src.get(val) {
                            Some(RecSrc::FreshSingle) => {
                                initialized.insert(name.clone());
                            }
                            Some(RecSrc::SelfFieldStore(src_ln)) if src_ln == name => {
                                fs_stored_to_self.insert(*val);
                            }
                            _ => {
                                disqualified.insert(name.clone());
                                disq_val(val, &mut disqualified);
                            }
                        }
                    } else {
                        disq_val(val, &mut disqualified);
                    }
                }
                MirInst::FieldLoad { .. } => {}
                MirInst::FieldStore { dst: _, target: _, val, .. } => {
                    disq_val(val, &mut disqualified);
                }
                MirInst::TupleLoad { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::EnumTagEq { target, .. } => {
                    disq_val(target, &mut disqualified);
                }
                MirInst::LoadIndex { target, index, .. } => {
                    disq_val(target, &mut disqualified);
                    disq_val(index, &mut disqualified);
                }
                MirInst::StoreIndex { index, val, .. } => {
                    disq_val(index, &mut disqualified);
                    disq_val(val, &mut disqualified);
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        disq_val(e, &mut disqualified);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        disq_val(fv, &mut disqualified);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        disq_val(fv, &mut disqualified);
                    }
                }
                MirInst::MemLoad { ptr, .. } => disq_val(ptr, &mut disqualified),
                MirInst::MemStore { ptr, val, .. } => {
                    disq_val(ptr, &mut disqualified);
                    disq_val(val, &mut disqualified);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    disq_val(lhs, &mut disqualified);
                    disq_val(rhs, &mut disqualified);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    disq_val(operand, &mut disqualified);
                }
                MirInst::Call { dst, callee, args, .. } => {
                    let preserved_set = inout_preserves_unique.get(callee);
                    let mut wb_slots: BTreeSet<&str> = BTreeSet::new();
                    let mut preserved_arg_idxs: BTreeSet<usize> = BTreeSet::new();
                    if let Some(ps) = f.call_inout_writebacks.get(dst) {
                        for (pi, sn) in ps {
                            wb_slots.insert(sn.as_str());
                            if preserved_set.is_some_and(|set| set.contains(pi)) {
                                preserved_arg_idxs.insert(*pi);
                            } else {
                                disqualified.insert(sn.clone());
                            }
                        }
                    }
                    let csig = sigs.get(callee);
                    let is_ro_non_esc = csig.is_some_and(is_non_escaping_readonly_sig);
                    if !is_ro_non_esc {
                        for (ai, a) in args.iter().enumerate() {
                            if preserved_arg_idxs.contains(&ai) {
                                continue;
                            }
                            let aliases_wb = val_local_origin
                                .get(a)
                                .is_some_and(|ln| wb_slots.contains(ln.as_str()));
                            let arg_ro = !aliases_wb
                                && csig.is_some_and(|s| s.param_is_non_escaping_ro(ai));
                            if !arg_ro {
                                disq_val(a, &mut disqualified);
                            }
                        }
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    args,
                    inout_slot,
                    ..
                } => {
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    let msig = resolve_method_sig(sigs, recv_tn, method);
                    let callee_orig = msig.and_then(|ms| {
                        sigs.iter()
                            .find(|(_, s)| s.kir_name == ms.kir_name)
                            .map(|(orig, _)| orig.as_str())
                    });
                    let preserved_set = callee_orig.and_then(|c| inout_preserves_unique.get(c));
                    let mut wb_slots: BTreeSet<&str> = BTreeSet::new();
                    let mut preserved_pidxs: BTreeSet<usize> = BTreeSet::new();
                    if let Some(sn) = inout_slot {
                        wb_slots.insert(sn.as_str());
                        if preserved_set.is_some_and(|set| set.contains(&0)) {
                            preserved_pidxs.insert(0);
                        } else {
                            disqualified.insert(sn.clone());
                        }
                    }
                    if let Some(ps) = f.call_inout_writebacks.get(dst) {
                        for (pi, sn) in ps {
                            wb_slots.insert(sn.as_str());
                            if preserved_set.is_some_and(|set| set.contains(pi)) {
                                preserved_pidxs.insert(*pi);
                            } else {
                                disqualified.insert(sn.clone());
                            }
                        }
                    }
                    let is_ro_non_esc = msig.is_some_and(is_non_escaping_readonly_sig);
                    if !is_ro_non_esc {
                        if !preserved_pidxs.contains(&0) {
                            let aliases_wb = val_local_origin
                                .get(receiver)
                                .is_some_and(|ln| wb_slots.contains(ln.as_str()));
                            let recv_ro = !aliases_wb
                                && msig.is_some_and(|s| s.param_is_non_escaping_ro(0));
                            if !recv_ro {
                                disq_val(receiver, &mut disqualified);
                            }
                        }
                        for (ai, a) in args.iter().enumerate() {
                            let pidx = ai + 1;
                            if preserved_pidxs.contains(&pidx) {
                                continue;
                            }
                            let aliases_wb = val_local_origin
                                .get(a)
                                .is_some_and(|ln| wb_slots.contains(ln.as_str()));
                            let arg_ro = !aliases_wb
                                && msig.is_some_and(|s| s.param_is_non_escaping_ro(pidx));
                            if !arg_ro {
                                disq_val(a, &mut disqualified);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => {
                // Returning a non-inout unique local at exit is safe (no post-return mutations),
                // but returning an `inout` parameter would alias the caller's slot!
                if let Some(ln) = val_local_origin.get(v)
                    && inout_param_map.contains_key(ln)
                {
                    disqualified.insert(ln.clone());
                }
                if let Some(ln) = fs_dst_to_local.get(v) {
                    disqualified.insert(ln.clone());
                }
            }
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    disq_val(a, &mut disqualified);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                disq_val(cond, &mut disqualified);
                for a in then_args.iter().chain(else_args.iter()) {
                    disq_val(a, &mut disqualified);
                }
            }
            _ => {}
        }
    }
    // Any `FieldStore` on a candidate local whose result was NOT stored back into that same local
    // (e.g. stored into another local or used elsewhere) disqualifies the local.
    for (fs_dst, ln) in &fs_dst_to_local {
        if !fs_stored_to_self.contains(fs_dst) {
            disqualified.insert(ln.clone());
        }
    }

    for ln in candidates {
        if initialized.contains(&ln) && !disqualified.contains(&ln) {
            unique.insert(ln);
        }
    }
    unique
}

/// Module-wide fixed-point identifying functions whose EVERY `Return(Some(rv))` returns a
/// freshly allocated, unaliased heap record (e.g. `Map.new`, `State.new`, builders).
pub(crate) fn compute_fresh_record_return_fns(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut fresh_fns: BTreeSet<String> = BTreeSet::new();
    let mut per_fn_info: Vec<(
        BTreeMap<MirVal, String>,
        BTreeSet<String>,
        BTreeMap<String, usize>,
        BTreeSet<MirVal>,
        BTreeMap<MirVal, String>,
    )> = Vec::with_capacity(funcs.len());

    for (idx, f) in funcs.iter().enumerate() {
        let (_, _, val_ty_names, _) = &inferred_funcs[idx];
        let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut escaping: BTreeSet<String> = BTreeSet::new();
        let mut alloc_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut call_callee: BTreeMap<MirVal, String> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } => {
                        val_local_origin.insert(*dst, name.clone());
                    }
                    MirInst::AllocRecord { dst, .. } => {
                        alloc_vals.insert(*dst);
                    }
                    MirInst::Call { dst, callee, args, .. } => {
                        if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                            && !args.is_empty()
                            && let Some(ln) = val_local_origin.get(&args[0])
                        {
                            escaping.insert(ln.clone());
                        }
                        call_callee.insert(*dst, callee.clone());
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        ..
                    } => {
                        let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                        if let Some(msig) = resolve_method_sig(sigs, recv_tn, method)
                            && let Some((orig, _)) =
                                sigs.iter().find(|(_, s)| s.kir_name == msig.kir_name)
                        {
                            call_callee.insert(*dst, orig.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut inout_map = BTreeMap::new();
        for &pi in &f.inout_params {
            if let Some((pn, _)) = f.params.get(pi) {
                inout_map.insert(pn.clone(), pi);
            }
        }
        per_fn_info.push((val_local_origin, escaping, inout_map, alloc_vals, call_callee));
    }

    loop {
        let before = fresh_fns.len();
        for (idx, f) in funcs.iter().enumerate() {
            if fresh_fns.contains(&f.name) {
                continue;
            }
            let sig = &sigs[&f.name];
            if sig.ret != KirRet::Scalar(KirScalar::Ptr) {
                continue;
            }
            let (_, _, val_ty_names, local_ty_names) = &inferred_funcs[idx];
            let (val_local_origin, escaping, inout_map, alloc_vals, call_callee) = &per_fn_info[idx];
            let empty_preserves: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
            let uniq_recs = compute_unique_local_records(
                f,
                sigs,
                val_ty_names,
                local_ty_names,
                val_local_origin,
                escaping,
                inout_map,
                &fresh_fns,
                &empty_preserves,
                layouts,
                unboxed_scalar_records,
            );
            let reachable = super::reclaim::compute_reachable_block_ids(f);
            let mut saw_ret = false;
            let mut all_fresh = true;
            for bb in &f.blocks {
                if !reachable.contains(&bb.id) || super::reclaim::block_always_traps(bb) {
                    continue;
                }
                if let MirTerminator::Return(Some(rv)) = &bb.term {
                    saw_ret = true;
                    let is_ok = alloc_vals.contains(rv)
                        || call_callee
                            .get(rv)
                            .is_some_and(|c| fresh_fns.contains(c))
                        || val_local_origin.get(rv).is_some_and(|ln| {
                            uniq_recs.contains(ln) && !inout_map.contains_key(ln)
                        });
                    if !is_ok {
                        all_fresh = false;
                        break;
                    }
                }
            }
            if saw_ret && all_fresh {
                fresh_fns.insert(f.name.clone());
            }
        }
        if fresh_fns.len() == before {
            break;
        }
    }
    fresh_fns
}

/// Module-wide greatest fixed point identifying `(fn_name, inout_param_idx)` pairs that
/// strictly preserve heap-record uniqueness across the call (i.e., if the caller passes a
/// uniquely-owned `rc == 1` record, it NEVER aliases, returns, escapes, or overwrites the
/// `inout` slot with a non-fresh record, so the caller's slot remains uniquely owned after
/// return — e.g. `Deque.push_back`/`pop_front`, `NativeCtx.clear_trap`, `Instance.step`).
pub(crate) fn compute_inout_preserves_unique_params(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    fresh_record_return_fns: &BTreeSet<String>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> BTreeMap<String, BTreeSet<usize>> {
    let mut preserves: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut per_fn_info: Vec<(
        BTreeMap<MirVal, String>,
        BTreeSet<String>,
        BTreeMap<String, usize>,
    )> = Vec::with_capacity(funcs.len());

    for (idx, f) in funcs.iter().enumerate() {
        let (_, _, _, local_ty_names) = &inferred_funcs[idx];
        let sig = &sigs[&f.name];
        let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut escaping: BTreeSet<String> = BTreeSet::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } => {
                        val_local_origin.insert(*dst, name.clone());
                    }
                    MirInst::Call { callee, args, .. }
                        if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                            && !args.is_empty() =>
                    {
                        if let Some(ln) = val_local_origin.get(&args[0]) {
                            escaping.insert(ln.clone());
                        }
                    }
                    MirInst::AddrOfLocal { name, .. } => {
                        escaping.insert(name.clone());
                    }
                    _ => {}
                }
            }
        }
        let mut inout_map: BTreeMap<String, usize> = BTreeMap::new();
        let mut seed_idxs: BTreeSet<usize> = BTreeSet::new();
        for &pi in &f.inout_params {
            if let Some((pn, _)) = f.params.get(pi) {
                inout_map.insert(pn.clone(), pi);
                let ptn = local_ty_names
                    .get(pn)
                    .map(String::as_str)
                    .or_else(|| sig.param_ty_names.get(pi).map(String::as_str));
                if !escaping.contains(pn)
                    && layouts.is_known_heap_record(ptn, unboxed_scalar_records)
                {
                    seed_idxs.insert(pi);
                }
            }
        }
        if !seed_idxs.is_empty() {
            preserves.insert(f.name.clone(), seed_idxs);
        }
        per_fn_info.push((val_local_origin, escaping, inout_map));
    }

    loop {
        let mut changed = false;
        for (idx, f) in funcs.iter().enumerate() {
            let Some(cur_set) = preserves.get(&f.name).cloned() else {
                continue;
            };
            if cur_set.is_empty() {
                continue;
            }
            let (_, _, val_ty_names, local_ty_names) = &inferred_funcs[idx];
            let (val_local_origin, escaping, inout_map) = &per_fn_info[idx];
            let uniq = compute_unique_local_records(
                f,
                sigs,
                val_ty_names,
                local_ty_names,
                val_local_origin,
                escaping,
                inout_map,
                fresh_record_return_fns,
                &preserves,
                layouts,
                unboxed_scalar_records,
            );
            let mut next_set = BTreeSet::new();
            for pi in cur_set {
                if let Some((pn, _)) = f.params.get(pi)
                    && uniq.contains(pn)
                {
                    next_set.insert(pi);
                }
            }
            if next_set.len() != preserves[&f.name].len() {
                changed = true;
                if next_set.is_empty() {
                    preserves.remove(&f.name);
                } else {
                    preserves.insert(f.name.clone(), next_set);
                }
            }
        }
        if !changed {
            break;
        }
    }
    preserves
}

/// Identifies leaf `FieldLoad`/`LoadIndex` instructions eligible for Kova zero-CoW unique
/// move-out from BOTH:
/// 1. `MirFunction::inout_move_out_loads` (direct AST -> MIR nested `inout` places), AND
/// 2. `taut-lower`'s lowered RMW temporaries (`StoreLocal { name: "__io_val_*" | "__rmw_val_*" }`),
///    subject to the Same-Block Zero-Hole-Observation Invariant (no intervening reads/escapes of
///    `root_local` between move-out and matching writeback, except disjoint depth-1 fields in
///    multi-arg `__io_val_*` batches such as `swap(vp.left, vp.right)`).
///
/// Populates `mvs_cow.kova_move_out_loads` (`dst -> ordered ancestors above target`) and removes
/// moved-out leaves from `mvs_cow.val_borrowed_extract`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_kova_move_out_loads(
    mvs_cow: &mut super::validate::MvsCowInfo,
    f: &MirFunction,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_i32_enabled: &BTreeSet<String>,
    flat_enums: &super::flat_enum::FlatEnumRegistry,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt {
        return;
    }
    let anc_supported = |a: &MirVal| -> bool {
        let tn = val_ty_names.get(a).map(String::as_str);
        layouts.is_known_heap_record(tn, unboxed_scalar_records)
            || is_cow_rc_ty(tn, flat_pod_enabled, meta)
    };
    let leaf_supported = |inst: &MirInst, ancs: &[MirVal]| -> Option<MirVal> {
        if !ancs.iter().all(anc_supported) {
            return None;
        }
        match inst {
            MirInst::FieldLoad {
                dst, target, field, ..
            } => {
                let ttn = val_ty_names.get(target).map(String::as_str);
                if !layouts.is_known_heap_record(ttn, unboxed_scalar_records)
                    || val_tys.get(dst).copied() != Some(KirScalar::Ptr)
                {
                    return None;
                }
                let dtn = layouts
                    .field_type_name(ttn, field)
                    .or_else(|| val_ty_names.get(dst).cloned());
                let is_cow = is_cow_rc_ty(dtn.as_deref(), flat_pod_enabled, meta);
                let is_rec = !is_cow
                    && layouts.is_known_heap_record(dtn.as_deref(), unboxed_scalar_records);
                (is_cow || is_rec).then_some(*dst)
            }
            MirInst::LoadIndex { dst, target, .. } => {
                let ttn = val_ty_names.get(target).map(String::as_str);
                let is_boxed_list = is_known_list_ty_name(ttn)
                    && super::analysis::flat_pod_list_words_if_enabled(
                        ttn,
                        flat_pod_enabled,
                        meta,
                    )
                    .is_none()
                    && !flat_enums.is_flat_enum_list(ttn)
                    && flat_scalar_list_if_enabled(ttn, flat_i32_enabled).is_none();
                if !is_boxed_list || val_tys.get(dst).copied() != Some(KirScalar::Ptr) {
                    return None;
                }
                let dtn = val_ty_names
                    .get(dst)
                    .cloned()
                    .or_else(|| ttn.and_then(|t| extract_generic_arg(t, "List", 0)));
                let is_cow = is_cow_rc_ty(dtn.as_deref(), flat_pod_enabled, meta);
                let is_rec = !is_cow
                    && layouts.is_known_heap_record(dtn.as_deref(), unboxed_scalar_records);
                (is_cow || is_rec).then_some(*dst)
            }
            _ => None,
        }
    };

    let all_blocks: Vec<usize> = (0..f.blocks.len()).collect();
    let leaf_supported_bool = |inst: &MirInst, ancs: &[MirVal]| leaf_supported(inst, ancs).is_some();
    let policy = taut_mir::rc_analysis::RmwMoveOutPolicy {
        leaf_supported: &leaf_supported_bool,
        is_consuming_first_arg: &|_| false,
        is_val_rc: &|_| false,
        override_val_local_origin: Some(val_local_origin),
        precomputed_use_counts: None,
        dedup_pass_a_per_block: true,
        enable_pass_c: false,
        enable_single_trap_chains: false,
    };
    let found = taut_mir::rc_analysis::find_rmw_move_out_loads(f, &all_blocks, &policy);
    for (dst, ancs) in found {
        mvs_cow.kova_move_out_loads.insert(dst, ancs);
        mvs_cow.val_borrowed_extract.remove(&dst);
    }

    // Any `__mir_rmw_*` slot whose every `StoreLocal` value is already handled by
    // `kova_move_out_loads` already emits its own uniqueness-gated `mo_uniq` (zero parent slot)
    // / `mo_sh` (`kova_taut_rc_inc`) guard on the load. Record it in `rmw_move_out_slots` so
    // `emit_rmw_parent_cow_guard` does NOT emit a second `rc_inc` (permanent +1 Perceus leak!).
    if !mvs_cow.kova_move_out_loads.is_empty() {
        let mut rmw_all_move_out: BTreeMap<String, bool> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::StoreLocal { name, val } = inst
                    && name.starts_with("__mir_rmw_")
                {
                    let is_mo = mvs_cow.kova_move_out_loads.contains_key(val);
                    rmw_all_move_out
                        .entry(name.clone())
                        .and_modify(|ok| *ok = *ok && is_mo)
                        .or_insert(is_mo);
                }
            }
        }
        for (slot, all_mo) in rmw_all_move_out {
            if all_mo {
                mvs_cow.rmw_move_out_slots.insert(slot.clone());
                mvs_cow.rmw_list_ancestors.remove(&slot);
                mvs_cow.rmw_list_parent_val.remove(&slot);
            }
        }
    }
}

/// Emits a combined `i1` uniqueness predicate across `ancestors` (`(hdr & 1) != 0` for Kova heap
/// records; `@kova_taut_rc_is_unique(a) != 0` for Perceus `TautObj*` containers).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_ancestors_unique_i1(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    ancestors: &[MirVal],
    val_ty_names: &BTreeMap<MirVal, String>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> String {
    let mut acc: Option<String> = None;
    for a in ancestors {
        let tn = val_ty_names.get(a).map(String::as_str);
        let cur_u = if layouts.is_known_heap_record(tn, unboxed_scalar_records) {
            let m8 = next_tmp("am8");
            let hp = next_tmp("ahp");
            let h = next_tmp("ah");
            let c1 = next_tmp("ac1");
            let cm2 = next_tmp("acm2");
            let u1 = next_tmp("au1");
            let u2 = next_tmp("au2");
            let u = next_tmp("au");
            let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, reg_name(*a), m8);
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", h, hp);
            let _ = writeln!(body_out, "    {} = const.i64 1", c1);
            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", u1, h, c1);
            let _ = writeln!(body_out, "    {} = const.i64 -2", cm2);
            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", u2, h, cm2);
            let _ = writeln!(body_out, "    {} = or.i1 {}, {}", u, u1, u2);
            u
        } else {
            extern_decls.insert(
                "kova_taut_rc_is_unique".to_string(),
                "extern fn @kova_taut_rc_is_unique(ptr<as0>) -> (i64) cc(c)".to_string(),
            );
            let r = next_tmp("aru");
            let z = next_tmp("arz");
            let u = next_tmp("au");
            let _ = writeln!(
                body_out,
                "    {} = call.i64 @kova_taut_rc_is_unique({})",
                r,
                reg_name(*a)
            );
            let _ = writeln!(body_out, "    {} = const.i64 0", z);
            let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", u, r, z);
            u
        };
        acc = Some(match acc {
            None => cur_u,
            Some(prev) => {
                let both = next_tmp("auand");
                let _ = writeln!(body_out, "    {} = and.i1 {}, {}", both, prev, cur_u);
                both
            }
        });
    }
    match acc {
        Some(r) => r,
        None => {
            let t = next_tmp("au1");
            let _ = writeln!(body_out, "    {} = const.i1 1", t);
            t
        }
    }
}

/// Emits the shared-parent MVS/RC guard for a `__mir_rmw_*` COW container handle before in-place
/// mutation (`StoreIndex` or `MethodCall`), ensuring shared parent records trigger CoW cloning
/// instead of sharing an `rc == 1` container across old and newly cloned parents (Bug 1 fix!).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_rmw_parent_cow_guard(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    target_slot: &str,
    cur_p: &str,
    target_tn: Option<&str>,
    mvs_cow: &super::validate::MvsCowInfo,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt
        || !target_slot.starts_with("__mir_rmw_")
        || mvs_cow.rmw_move_out_slots.contains(target_slot)
        || !is_cow_rc_ty(target_tn, flat_pod_enabled, meta)
    {
        return;
    }
    if let Some(ancs) = mvs_cow.rmw_list_ancestors.get(target_slot)
        && !ancs.is_empty()
    {
        if ancs.len() == 1 {
            // Note: `StoreIndex`/`push`/`pop`/`clear` lazily increments `List[Rec]`/`List[Enum]`
            // element refcounts iff `list.rc != 1`, so only bump the outer list refcount here.
            let rcfn = "kova_taut_rc_inc_if_rec_shared";
            extern_decls.insert(
                rcfn.to_string(),
                format!("extern fn @{}(ptr<as0>, ptr<as0>) -> () cc(c)", rcfn),
            );
            let _ = writeln!(
                body_out,
                "    call.void @{}({}, {})",
                rcfn,
                reg_name(ancs[0]),
                cur_p
            );
        } else {
            // Multiple enclosing record ancestors (`a.b.list[i] = v`): OR their shared flags so
            // `taut_rc_inc` executes AT MOST ONCE when one or more ancestors are shared!
            let mut any_sh: Option<String> = None;
            for a in ancs {
                let m8 = next_tmp("rm8");
                let hp = next_tmp("rhp");
                let h = next_tmp("rh");
                let c1 = next_tmp("rc1");
                let cm2 = next_tmp("rcm2");
                let n1 = next_tmp("rn1");
                let nm2 = next_tmp("rnm2");
                let sh = next_tmp("rsh");
                let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, reg_name(*a), m8);
                let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", h, hp);
                let _ = writeln!(body_out, "    {} = const.i64 1", c1);
                let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", n1, h, c1);
                let _ = writeln!(body_out, "    {} = const.i64 -2", cm2);
                let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", nm2, h, cm2);
                let _ = writeln!(body_out, "    {} = and.i1 {}, {}", sh, n1, nm2);
                any_sh = Some(match any_sh {
                    None => sh,
                    Some(prev) => {
                        let o = next_tmp("rshor");
                        let _ = writeln!(body_out, "    {} = or.i1 {}, {}", o, prev, sh);
                        o
                    }
                });
            }
            let flag_i64 = next_tmp("rshf");
            let lr_i64 = next_tmp("rshlr");
            let _ = writeln!(body_out, "    {} = zext.i64 {}", flag_i64, any_sh.unwrap());
            let _ = writeln!(body_out, "    {} = const.i64 0", lr_i64);
            extern_decls.insert(
                "kova_taut_rc_inc_if_any_rec_shared".to_string(),
                "extern fn @kova_taut_rc_inc_if_any_rec_shared(i64, ptr<as0>, i64) -> () cc(c)"
                    .to_string(),
            );
            let _ = writeln!(
                body_out,
                "    call.void @kova_taut_rc_inc_if_any_rec_shared({}, {}, {})",
                flag_i64, cur_p, lr_i64
            );
        }
    } else {
        // Fail closed when `__mir_rmw_*` came from `LoadIndex` (2D list `xs[i][j] = v`) or
        // cross-block stores without a known single parent record.
        emit_cow_rc_inc(body_out, extern_decls, cur_p, target_tn, flat_pod_enabled, meta);
    }
}

pub(crate) use taut_mir::rc_analysis::compute_val_use_counts;

/// Identifies fresh single-use temporary `MirVal`s that are NEVER stored into a local slot and
/// can be safely reclaimed immediately after a read-only call or flat-POD value-copy push:
/// - `fresh_temp_recs`: `AllocRecord` (not stack-slotted) or `Call`/`MethodCall` returning a
///   boxed heap record (whose runtime `ptr[-8] & 3 == 1` guard fails closed if ever shared).
/// - `fresh_temp_lists`: `AllocList` (not stack-array) guaranteed to hold `rc == 1`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_fresh_temp_vals(
    f: &MirFunction,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_use_counts: &BTreeMap<MirVal, usize>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &crate::validate::MvsCowInfo,
    borrowed_flat_loads: &BTreeSet<MirVal>,
    flat_pod_boxed_loads: &BTreeSet<MirVal>,
    inline_pod_fields: &BTreeMap<MirVal, Vec<MirVal>>,
    agg_slots: &BTreeMap<MirVal, String>,
    stack_arrays: &super::containers::StackArrayPlan,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    uses_taut_rt: bool,
) -> (BTreeSet<MirVal>, BTreeSet<MirVal>, BTreeSet<MirVal>) {
    let mut recs = BTreeSet::new();
    let mut lists = BTreeSet::new();
    let mut enums = BTreeSet::new();
    if !uses_taut_rt {
        return (recs, lists, enums);
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord { dst, .. }
                | MirInst::Call { dst, .. }
                | MirInst::MethodCall { dst, .. }
                | MirInst::LoadIndex { dst, .. } => {
                    let is_flat_box = matches!(inst, MirInst::LoadIndex { .. });
                    if (!is_flat_box || flat_pod_boxed_loads.contains(dst))
                        && val_use_counts.get(dst).copied().unwrap_or(0) == 1
                        && !val_local_origin.contains_key(dst)
                        && !val_live_local_copy.contains(dst)
                        && (is_flat_box || !mvs_cow.val_borrowed_extract.contains(dst))
                        && !borrowed_flat_loads.contains(dst)
                        && !inline_pod_fields.contains_key(dst)
                        && !agg_slots.contains_key(dst)
                    {
                        let tn = val_ty_names.get(dst).map(String::as_str);
                        if layouts.is_known_heap_record(tn, unboxed_scalar_records) {
                            recs.insert(*dst);
                        }
                    }
                }
                MirInst::AllocEnum { dst, fields, .. } if !fields.is_empty() => {
                    if val_use_counts.get(dst).copied().unwrap_or(0) == 1
                        && !val_local_origin.contains_key(dst)
                        && !val_live_local_copy.contains(dst)
                        && !mvs_cow.val_borrowed_extract.contains(dst)
                        && !agg_slots.contains_key(dst)
                    {
                        enums.insert(*dst);
                    }
                }
                MirInst::AllocList { dst, .. } => {
                    if val_use_counts.get(dst).copied().unwrap_or(0) == 1
                        && !val_local_origin.contains_key(dst)
                        && !val_live_local_copy.contains(dst)
                        && !mvs_cow.val_borrowed_extract.contains(dst)
                        && !stack_arrays.init_allocs.contains_key(dst)
                    {
                        lists.insert(*dst);
                    }
                }
                _ => {}
            }
        }
    }
    (recs, lists, enums)
}

/// Identifies unused (`!used_vals.contains(param.val)`) pointer `BlockParam`s (such as the
/// discarded `?` unwrap merge value in `discard pop_expect(...)?`) whose EVERY incoming edge
/// transfers exclusive ownership (`dead_move_zero_sites` or `fresh_temp_recs`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_unused_owned_block_params(
    f: &MirFunction,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &crate::validate::MvsCowInfo,
    perceus_plan: &taut_mir::perceus::MirPerceusPlan,
    fresh_temp_recs: &BTreeSet<MirVal>,
    record_drop_graph: &super::drop_ir::RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    uses_taut_rt: bool,
) -> BTreeMap<taut_mir::BlockId, Vec<(MirVal, String)>> {
    let mut res: BTreeMap<taut_mir::BlockId, Vec<(MirVal, String)>> = BTreeMap::new();
    if !uses_taut_rt || f.blocks.len() <= 1 {
        return res;
    }
    let mut incoming: BTreeMap<(taut_mir::BlockId, usize), Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        match &bb.term {
            taut_mir::MirTerminator::Jump { target, args } => {
                for (pi, a) in args.iter().enumerate() {
                    incoming.entry((*target, pi)).or_default().push(*a);
                }
            }
            taut_mir::MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                for (pi, a) in then_args.iter().enumerate() {
                    incoming.entry((*then_bb, pi)).or_default().push(*a);
                }
                for (pi, a) in else_args.iter().enumerate() {
                    incoming.entry((*else_bb, pi)).or_default().push(*a);
                }
            }
            _ => {}
        }
    }
    for bb in f.blocks.iter().skip(1) {
        for (pi, p) in bb.params.iter().enumerate() {
            if mvs_cow.used_vals.contains(&p.val)
                || val_tys.get(&p.val).copied() != Some(KirScalar::Ptr)
            {
                continue;
            }
            let Some(args) = incoming.get(&(bb.id, pi)) else {
                continue;
            };
            if args.is_empty() {
                continue;
            }
            let all_moved_owned = args.iter().all(|a| {
                !val_live_local_copy.contains(a)
                    && !mvs_cow.val_borrowed_extract.contains(a)
                    && (perceus_plan.dead_move_zero_sites.contains(a)
                        || fresh_temp_recs.contains(a))
            });
            if !all_moved_owned {
                continue;
            }
            let tn = val_ty_names.get(&p.val).map(String::as_str);
            let drop_key = if let Some(ek) = record_drop_graph.list_elem_rec_key(tn, flat_pod_enabled) {
                Some(super::drop_ir::RecordDropGraph::list_drop_root_key(&ek))
            } else if let Some(ck) = record_drop_graph.chan_elem_drop_key(tn, flat_pod_enabled) {
                Some(super::drop_ir::RecordDropGraph::chan_drop_root_key(&ck))
            } else if let Some(desc) = record_drop_graph.descriptor_for(tn) {
                Some(desc.canonical_name.clone())
            } else if record_drop_graph.is_flat_shell_record(tn) {
                Some(super::drop_ir::FLAT_SHELL_DROP_KEY.to_string())
            } else {
                None
            };
            if let Some(dk) = drop_key {
                res.entry(bb.id).or_default().push((p.val, dk));
            }
        }
    }
    res
}


pub(crate) use super::field_borrow_promote::{
    field_store_cow_reclaim_suppressed, promote_conflicting_cow_field_loads,
    prune_unreclaimed_cow_field_store_moves,
};

/// Identifies RC `TupleLoad` instructions that can move ownership out of an owned, non-escaping,
/// same-block destructured tuple (`let (a, b) = make_pair()` / `make_pair_res()?` / nested tuples).
///
/// Mirrors `RecRcPlan`'s exact ownership sources (`AllocTuple`, non-extern/`__closure_get`/
/// `__cell_get` `Call`, `MethodCall`, reachable non-loop `BlockParam`, and fixpoint nested moving
/// `TupleLoad`) and requires every use of the tuple across the function to be a distinct-index
/// `TupleLoad` in the tuple's defining block, plus a concrete tuple drop descriptor in
/// `record_drop_graph` so `RecRcPlan` drops the shell (and any discarded `_` slots) right after
/// the last `TupleLoad`. Runtime codegen still guards slot zeroing on `ptr[-8] == 1 || -2`,
/// failing closed to `rc_inc` if a callee ever returned a shared (`rc >= 2`) tuple.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_moving_tuple_unwraps(
    f: &MirFunction,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    record_drop_graph: &super::drop_ir::RecordDropGraph,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> BTreeSet<MirVal> {
    let mut moving: BTreeSet<MirVal> = BTreeSet::new();
    if !uses_taut_rt || f.blocks.is_empty() {
        return moving;
    }

    let is_owned_droppable_tuple = |v: MirVal| -> bool {
        if val_tys.get(&v) != Some(&KirScalar::Ptr) {
            return false;
        }
        let Some(tn) = val_ty_names.get(&v).map(String::as_str) else {
            return false;
        };
        super::drop_ir::canonical_tuple_drop_key(tn).is_some()
            && super::rec_rc::is_rc_rec_or_enum_ty(
                Some(tn),
                layouts,
                unboxed_scalar_records,
                flat_pod_enabled,
                meta,
            )
            && record_drop_graph.descriptor_for(Some(tn)).is_some()
    };

    let is_movable_elem = |v: MirVal| -> bool {
        if val_tys.get(&v) != Some(&KirScalar::Ptr) {
            return false;
        }
        let tn = val_ty_names.get(&v).map(String::as_str);
        is_cow_rc_ty(tn, flat_pod_enabled, meta)
            || super::rec_rc::is_rc_rec_or_enum_ty(
                tn,
                layouts,
                unboxed_scalar_records,
                flat_pod_enabled,
                meta,
            )
    };

    // Match `RecRcPlan`'s exact reachability & non-loop BlockParam classification.
    let reachable = super::reclaim::compute_reachable_block_ids(f);
    let mut succs: BTreeMap<taut_mir::BlockId, Vec<taut_mir::BlockId>> = BTreeMap::new();
    let mut preds: BTreeMap<taut_mir::BlockId, Vec<taut_mir::BlockId>> = BTreeMap::new();
    let mut incoming_bp: BTreeMap<(taut_mir::BlockId, usize), Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || super::reclaim::block_always_traps(bb) {
            succs.insert(bb.id, Vec::new());
            continue;
        }
        let ss = match &bb.term {
            MirTerminator::Jump { target, args } => {
                for (k, a) in args.iter().enumerate() {
                    incoming_bp.entry((*target, k)).or_default().push(*a);
                }
                vec![*target]
            }
            MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                for (k, a) in then_args.iter().enumerate() {
                    incoming_bp.entry((*then_bb, k)).or_default().push(*a);
                }
                for (k, a) in else_args.iter().enumerate() {
                    incoming_bp.entry((*else_bb, k)).or_default().push(*a);
                }
                if then_bb == else_bb {
                    vec![*then_bb]
                } else {
                    vec![*then_bb, *else_bb]
                }
            }
            _ => Vec::new(),
        };
        for &s in &ss {
            preds.entry(s).or_default().push(bb.id);
        }
        succs.insert(bb.id, ss);
    }

    let entry = f.blocks[0].id;
    let is_loop_hdr = |hdr: taut_mir::BlockId| -> bool {
        let Some(ps) = preds.get(&hdr) else {
            return false;
        };
        let mut without_hdr = BTreeSet::new();
        if entry != hdr {
            let mut st = vec![entry];
            while let Some(c) = st.pop() {
                if c == hdr || !without_hdr.insert(c) {
                    continue;
                }
                if let Some(ns) = succs.get(&c) {
                    st.extend(ns.iter().copied());
                }
            }
        }
        ps.iter().any(|p| *p == hdr || (reachable.contains(p) && !without_hdr.contains(p)))
    };

    let extern_fns = meta.map(|m| &m.extern_fns);
    let dead_bparams = taut_mir::perceus::compute_dead_block_params(f);
    let mut def_bb: BTreeMap<MirVal, taut_mir::BlockId> = BTreeMap::new();
    let mut owned_tuples: BTreeSet<MirVal> = BTreeSet::new();

    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        let loop_hdr = !bb.params.is_empty() && is_loop_hdr(bb.id);
        if !loop_hdr {
            for (k, bp) in bb.params.iter().enumerate() {
                if !dead_bparams.contains(&bp.val)
                    && is_owned_droppable_tuple(bp.val)
                    && incoming_bp
                        .get(&(bb.id, k))
                        .is_some_and(|v| !v.is_empty())
                {
                    def_bb.insert(bp.val, bb.id);
                    owned_tuples.insert(bp.val);
                }
            }
        }
        for inst in &bb.insts {
            match inst {
                MirInst::AllocTuple { dst, .. } if is_owned_droppable_tuple(*dst) => {
                    def_bb.insert(*dst, bb.id);
                    owned_tuples.insert(*dst);
                }
                MirInst::Call { dst, callee, .. }
                    if is_owned_droppable_tuple(*dst)
                        && !matches!(callee.as_str(), "__closure_get" | "__cell_get")
                        && extern_fns.is_none_or(|ef| !ef.contains_key(callee)) =>
                {
                    def_bb.insert(*dst, bb.id);
                    owned_tuples.insert(*dst);
                }
                MirInst::MethodCall { dst, .. } if is_owned_droppable_tuple(*dst) => {
                    def_bb.insert(*dst, bb.id);
                    owned_tuples.insert(*dst);
                }
                MirInst::TupleLoad { dst, .. } => {
                    def_bb.insert(*dst, bb.id);
                }
                _ => {}
            }
        }
    }

    if owned_tuples.is_empty() {
        return moving;
    }

    // Check every use of every value across all blocks: a tuple is destructure-only iff EVERY
    // use is a `TupleLoad` in its defining block with distinct slot indices.
    let mut disqualified: BTreeSet<MirVal> = BTreeSet::new();
    let mut seen_indices: BTreeMap<MirVal, BTreeSet<usize>> = BTreeMap::new();
    let mut loads_by_target: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::TupleLoad {
                dst, target, index, ..
            } = inst
            {
                if def_bb.get(target).copied() != Some(bb.id)
                    || !seen_indices.entry(*target).or_default().insert(*index)
                {
                    disqualified.insert(*target);
                } else {
                    loads_by_target.entry(*target).or_default().push(*dst);
                }
            } else {
                super::ssa_opt::visit_inst_uses(inst, |v| {
                    disqualified.insert(v);
                });
            }
        }
        super::ssa_opt::visit_term_uses(&bb.term, |v| {
            disqualified.insert(v);
        });
    }

    // Fixpoint over nested tuples (`let ((a, b), c) = make_nested()`).
    let mut changed = true;
    while changed {
        changed = false;
        let cur_tuples: Vec<MirVal> = owned_tuples.iter().copied().collect();
        for t in cur_tuples {
            if disqualified.contains(&t) {
                continue;
            }
            let Some(dsts) = loads_by_target.get(&t) else {
                continue;
            };
            for &dst in dsts {
                if !is_movable_elem(dst) {
                    continue;
                }
                if moving.insert(dst) {
                    changed = true;
                    if is_owned_droppable_tuple(dst) {
                        owned_tuples.insert(dst);
                    }
                }
            }
        }
    }
    moving
}
