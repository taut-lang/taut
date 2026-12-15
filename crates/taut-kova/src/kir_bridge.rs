//! On-Demand Pure-KIR Runtime Bridge Microkernels (`Wave 6C De-C`).
//!
//! Replaces self-contained C helpers previously embedded in `driver_bridge.rs` with pure KIR v0.1
//! definitions emitted strictly on-demand (zero KIR emitted when unused). Because definitions
//! live inside the KIR module (and are cloned per-unit as `FnKind::Microkernel` in `split.rs`),
//! Kova inlines record-header state machines, bitcasts, saturating ops, raw/volatile pointer
//! accesses, and thin runtime thunks straight into callers with zero C bridge overhead.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Materializes pure-KIR definitions for every migrated `kova_taut_*` symbol currently present in
/// `extern_decls` (iterating to fixed point for transitive bridge-to-bridge calls), removing the
/// materialized symbols from `extern_decls` and registering any underlying `@taut_*`/`@free` C
/// runtime imports they invoke.
pub(crate) fn emit_needed_kir_bridge_helpers(
    extern_decls: &mut BTreeMap<String, String>,
    out: &mut String,
) {
    let mut emitted: BTreeSet<String> = BTreeSet::new();
    loop {
        let pending: Vec<String> = extern_decls
            .keys()
            .filter(|k| !emitted.contains(*k) && is_kir_bridge_helper(k))
            .cloned()
            .collect();
        if pending.is_empty() {
            break;
        }
        for name in pending {
            extern_decls.remove(&name);
            emitted.insert(name.clone());
            emit_one_kir_bridge_helper(&name, extern_decls, out);
        }
    }
    // Strip any already-emitted helper re-inserted by a later helper's transitive `decl(...)`.
    for name in &emitted {
        extern_decls.remove(name);
    }
}

pub(crate) const ALL_KIR_BRIDGE_HELPERS: &[&str] = &[
    // Group A: Record header, Perceus RC & tracked-borrow helpers
    "kova_taut_free_words",
    "kova_taut_rec_rc_inc",
    "kova_taut_rec_rc_dec_shared",
    "kova_taut_borrow_slot_rec",
    "kova_taut_release_rec_borrow",
    "kova_taut_mark_rec_slot_owned",
    "kova_taut_mark_rec_slot_owned_rmw",
    "kova_taut_mark_rec_slot_owned_field",
    "kova_taut_mark_rec_slot_owned_list",
    "kova_taut_promote_rec_to_local",
    "kova_taut_rec_is_immortal",
    "kova_taut_mark_rec_shared",
    "kova_taut_mark_rec_shared_if_slot_owned",
    "kova_taut_mark_rec_shared_if_container_shared",
    "kova_taut_rc_dec_if_rec_unique",
    "kova_taut_rc_inc_if_rec_shared",
    "kova_taut_rc_inc_and_share_list_if_rec_shared",
    "kova_taut_rc_inc_if_any_rec_shared",
    "kova_taut_mark_list_records_shared",
    "kova_taut_mark_list_records_shared_if_shared",
    "kova_taut_mark_list_cows_shared",
    "kova_taut_mark_list_cows_shared_if_shared",
    "kova_taut_rc_is_unique",
    "kova_taut_take_list_slot",
    "kova_taut_drop_exclusive_rec_cows",
    "kova_taut_drop_parent_rec_cows",
    "kova_taut_list_pop_rec",
    "kova_taut_list_pop_rec_discard",
    // Group B: Pure arithmetic, float bitcast, float/int conversions & F16/BF16 shims
    "kova_taut_saturating_add_i64",
    "kova_taut_saturating_sub_i64",
    "kova_taut_f32_to_bits",
    "kova_taut_f32_from_bits",
    "kova_taut_f64_to_bits",
    "kova_taut_f64_from_bits",
    "kova_taut_f32_round",
    "kova_taut_u64_to_f32",
    "kova_taut_u64_to_f64",
    "kova_taut_f64_to_u64",
    "kova_taut_float_fmt_fixed",
    "kova_taut_float_to_text",
    "kova_taut_f32_to_text",
    "kova_taut_parse_float",
    "kova_taut_parse_f32",
    "kova_taut_f64_to_f16",
    "kova_taut_f64_to_bf16",
    "kova_taut_f16_to_f64",
    "kova_taut_bf16_to_f64",
    // Group C: Raw pointer & volatile reads/writes
    "kova_taut_ptr_read_u8",
    "kova_taut_ptr_read_i8",
    "kova_taut_ptr_read_u16",
    "kova_taut_ptr_read_i16",
    "kova_taut_ptr_read_u32",
    "kova_taut_ptr_read_i32",
    "kova_taut_ptr_read_i64",
    "kova_taut_ptr_read_f32",
    "kova_taut_ptr_read_f64",
    "kova_taut_ptr_write_i8",
    "kova_taut_ptr_write_i16",
    "kova_taut_ptr_write_i32",
    "kova_taut_ptr_write_i64",
    "kova_taut_ptr_write_f32",
    "kova_taut_ptr_write_f64",
    "kova_taut_volatile_read_u8",
    "kova_taut_volatile_read_i8",
    "kova_taut_volatile_read_u16",
    "kova_taut_volatile_read_i16",
    "kova_taut_volatile_read_u32",
    "kova_taut_volatile_read_i32",
    "kova_taut_volatile_read_i64",
    "kova_taut_volatile_read_f32",
    "kova_taut_volatile_read_f64",
    "kova_taut_volatile_write_i8",
    "kova_taut_volatile_write_i16",
    "kova_taut_volatile_write_i32",
    "kova_taut_volatile_write_i64",
    "kova_taut_volatile_write_f32",
    "kova_taut_volatile_write_f64",
    // Group D: Container, closure, dyn box, RC, Wave-5/7 guards & thin `taut_*` thunks
    "__kova_asm_barrier",
    "kova_taut_box_dyn",
    "kova_taut_closure_alloc",
    "kova_taut_closure_set",
    "kova_taut_closure_get",
    "kova_taut_chan_bounded",
    "kova_taut_chan_new",
    "kova_taut_list_new",
    "kova_taut_list_new_rc",
    "kova_taut_ensure_unique",
    "kova_taut_len",
    "kova_taut_list_last_i64",
    "kova_taut_bytes_data_ptr",
    "kova_taut_list_data_ptr",
    "kova_taut_rc_inc",
    "kova_taut_rc_dec",
    "kova_taut_rc_freeze_immortal",
    "kova_taut_rc_is_immortal",
    "kova_taut_no_cow_enter",
    "kova_taut_no_cow_exit",
    "kova_taut_arena_enter",
    "kova_taut_arena_exit",
    "kova_taut_bytes_new",
    "kova_taut_bytes_new_cap",
    "kova_taut_bytes_filled",
    "kova_taut_bytes_clear",
    "kova_taut_list_clear",
    "kova_taut_list_pop_shrink",
    "kova_taut_list_pop_shrink_cow",
    "kova_taut_bytes_push_u16_le",
    "kova_taut_bytes_push_u32_le",
    "kova_taut_bytes_push_u64_le",
    "kova_taut_bytes_write_u16_le",
    "kova_taut_bytes_write_u32_le",
    "kova_taut_bytes_write_u64_le",
    "kova_taut_bytes_read_u16_le",
    "kova_taut_bytes_read_u32_le",
    "kova_taut_bytes_read_u64_le",
    "kova_taut_text_new",
    "kova_taut_text_concat",
    "kova_taut_bytes_to_text",
    "kova_taut_int_to_text",
    "kova_taut_byte_to_text",
    "kova_taut_ptr_eq",
    "kova_taut_text_cmp",
    "kova_taut_ptr_cmp",
    "kova_taut_list_filled_i64",
    "kova_taut_list_filled_ptr",
    "kova_taut_list_filled_ptr_rc",
    "kova_taut_push_i64",
    "kova_taut_push_ptr",
    "kova_taut_push_f64",
    "kova_taut_flat_i32_list_new",
    "kova_taut_flat_i32_filled",
    "kova_taut_flat_i32_push",
    "kova_taut_flat_i32_set",
    "kova_taut_flat_i16_list_new",
    "kova_taut_flat_i16_filled",
    "kova_taut_flat_i16_push",
    "kova_taut_flat_i16_set",
    "kova_taut_flat_u8_list_new",
    "kova_taut_flat_u8_filled",
    "kova_taut_flat_u8_push",
    "kova_taut_flat_u8_set",
    "kova_taut_flat_pod_list_new",
    "kova_taut_flat_pod_push",
    "kova_taut_index_get_i64",
    "kova_taut_index_get_ptr",
    "kova_taut_index_get_f64",
    "kova_taut_index_set_i64",
    "kova_taut_index_set_ptr",
    "kova_taut_index_set_f64",
];

pub(crate) fn is_kir_bridge_helper(name: &str) -> bool {
    ALL_KIR_BRIDGE_HELPERS.contains(&name)
}

pub(crate) fn decl(extern_decls: &mut BTreeMap<String, String>, sym: &str, sig: &str) {
    extern_decls.insert(sym.to_string(), sig.to_string());
}

fn emit_one_kir_bridge_helper(
    name: &str,
    extern_decls: &mut BTreeMap<String, String>,
    out: &mut String,
) {
    match name {
        // =========================================================================
        // Group A: Record Header, Tracked-Borrow State Machine & RC Guards
        // =========================================================================
        "kova_taut_free_words" => {
            decl(
                extern_decls,
                "kova_taut_libc_free",
                "extern fn @kova_taut_libc_free(ptr<as0>) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_free_words(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c1 = const.i64 1\n\
                     %ok = icmp.eq.i1 %h, %c1\n\
                     br %ok, do_free(), chk_gt()\n\
                 chk_gt():\n\
                     %gt = icmp.sgt.i1 %h, %c1\n\
                     br %gt, do_dec(), done()\n\
                 do_dec():\n\
                     %nh = sub.i64 %h, %c1\n\
                     store %hp, %nh, align 8\n\
                     jmp done()\n\
                 do_free():\n\
                     store %hp, %z, align 8\n\
                     call.void @kova_taut_libc_free(%hp)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rec_rc_inc" => {
            out.push_str(
                "\nfn @kova_taut_rec_rc_inc(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %pos = icmp.sgt.i1 %h, %z\n\
                     br %pos, inc(), done()\n\
                 inc():\n\
                     %c1 = const.i64 1\n\
                     %nh = add.wrap.i64 %h, %c1\n\
                     store %hp, %nh, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rec_rc_dec_shared" => {
            out.push_str(
                "\nfn @kova_taut_rec_rc_dec_shared(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c1 = const.i64 1\n\
                     %gt = icmp.sgt.i1 %h, %c1\n\
                     br %gt, dec(), done()\n\
                 dec():\n\
                     %nh = sub.i64 %h, %c1\n\
                     store %hp, %nh, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "__kova_asm_barrier" => {
            out.push_str(
                "\nfn @__kova_asm_barrier() -> () cc(c) {\n\
                 entry():\n\
                     barrier.system\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_borrow_slot_rec" => {
            out.push_str(
                "\nfn @kova_taut_borrow_slot_rec(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c3 = const.i64 3\n\
                     %is3 = icmp.eq.i1 %h, %c3\n\
                     br %is3, set10(), chk_tb()\n\
                 set10():\n\
                     %c10 = const.i64 10\n\
                     store %hp, %c10, align 8\n\
                     jmp done()\n\
                 chk_tb():\n\
                     %c7 = const.i64 7\n\
                     %c2 = const.i64 2\n\
                     %low = and.i64 %h, %c7\n\
                     %is2 = icmp.eq.i1 %low, %c2\n\
                     %k = ashr.i64 %h, %c3\n\
                     %pos = icmp.sgt.i1 %k, %z\n\
                     %cmax = const.i64 268435456\n\
                     %ltm = icmp.slt.i1 %k, %cmax\n\
                     %a1 = and.i1 %is2, %pos\n\
                     %oktb = and.i1 %a1, %ltm\n\
                     br %oktb, inc_tb(), chk_poison()\n\
                 inc_tb():\n\
                     %c1 = const.i64 1\n\
                     %k1 = add.wrap.i64 %k, %c1\n\
                     %sh = shl.i64 %k1, %c3\n\
                     %nh = or.i64 %sh, %c2\n\
                     store %hp, %nh, align 8\n\
                     jmp done()\n\
                 chk_poison():\n\
                     %nz = icmp.ne.i1 %h, %z\n\
                     %n2 = icmp.ne.i1 %h, %c2\n\
                     %cm4 = const.i64 -4\n\
                     %nm4 = icmp.ne.i1 %h, %cm4\n\
                     %p1 = and.i1 %nz, %n2\n\
                     %p2 = and.i1 %p1, %nm4\n\
                     br %p2, set2(), done()\n\
                 set2():\n\
                     store %hp, %c2, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_release_rec_borrow" => {
            out.push_str(
                "\nfn @kova_taut_release_rec_borrow(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c7 = const.i64 7\n\
                     %c2 = const.i64 2\n\
                     %low = and.i64 %h, %c7\n\
                     %is2 = icmp.eq.i1 %low, %c2\n\
                     %c3 = const.i64 3\n\
                     %k = ashr.i64 %h, %c3\n\
                     %pos = icmp.sgt.i1 %k, %z\n\
                     %ok = and.i1 %is2, %pos\n\
                     br %ok, dec(), done()\n\
                 dec():\n\
                     %c1 = const.i64 1\n\
                     %k1 = sub.wrap.i64 %k, %c1\n\
                     %isz = icmp.eq.i1 %k1, %z\n\
                     %sh = shl.i64 %k1, %c3\n\
                     %nh = or.i64 %sh, %c2\n\
                     %fin = select.i64 %isz, %c3, %nh\n\
                     store %hp, %fin, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_rec_slot_owned" => {
            out.push_str(
                "\nfn @kova_taut_mark_rec_slot_owned(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %cm4 = const.i64 -4\n\
                     %c2 = const.i64 2\n\
                     %is0 = icmp.eq.i1 %h, %z\n\
                     %im = icmp.eq.i1 %h, %cm4\n\
                     %sh = icmp.eq.i1 %h, %c2\n\
                     %s0 = or.i1 %im, %sh\n\
                     %skip = or.i1 %s0, %is0\n\
                     br %skip, done(), upd()\n\
                 upd():\n\
                     %c1 = const.i64 1\n\
                     %c3 = const.i64 3\n\
                     %is1 = icmp.eq.i1 %h, %c1\n\
                     %nh = select.i64 %is1, %c3, %c2\n\
                     store %hp, %nh, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_rec_slot_owned_rmw" => {
            out.push_str(
                "\nfn @kova_taut_mark_rec_slot_owned_rmw(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c1 = const.i64 1\n\
                     %is1 = icmp.eq.i1 %h, %c1\n\
                     br %is1, set3(), done()\n\
                 set3():\n\
                     %c3 = const.i64 3\n\
                     store %hp, %c3, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_rec_slot_owned_field" => {
            out.push_str(
                "\nfn @kova_taut_mark_rec_slot_owned_field(ptr<as0>, ptr<as0>, ptr<as0>, ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %op, ptr<as0> %np, ptr<as0> %ov, ptr<as0> %nv):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %nv, align 8\n\
                     %nvi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %nvi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %nv, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %cm4 = const.i64 -4\n\
                     %is0 = icmp.eq.i1 %h, %z\n\
                     %im = icmp.eq.i1 %h, %cm4\n\
                     %skip0 = or.i1 %im, %is0\n\
                     br %skip0, done(), chk_same()\n\
                 chk_same():\n\
                     store %b, %op, align 8\n\
                     %opi = load.i64 %b, align 8\n\
                     store %b, %np, align 8\n\
                     %npi = load.i64 %b, align 8\n\
                     store %b, %ov, align 8\n\
                     %ovi = load.i64 %b, align 8\n\
                     %sp = icmp.eq.i1 %opi, %npi\n\
                     %sv = icmp.eq.i1 %ovi, %nvi\n\
                     %both = and.i1 %sp, %sv\n\
                     %c1 = const.i64 1\n\
                     %c3 = const.i64 3\n\
                     %is1 = icmp.eq.i1 %h, %c1\n\
                     br %both, same_path(), diff_path()\n\
                 same_path():\n\
                     br %is1, set3(), done()\n\
                 set3():\n\
                     store %hp, %c3, align 8\n\
                     jmp done()\n\
                 diff_path():\n\
                     %c2 = const.i64 2\n\
                     %is2 = icmp.eq.i1 %h, %c2\n\
                     br %is2, done(), upd()\n\
                 upd():\n\
                     %nh = select.i64 %is1, %c3, %c2\n\
                     store %hp, %nh, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_rec_slot_owned_list" => {
            out.push_str(
                "\nfn @kova_taut_mark_rec_slot_owned_list(ptr<as0>, i64, ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %lst, i64 %idx, ptr<as0> %nv):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %nv, align 8\n\
                     %nvi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %nvi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %nv, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %cm4 = const.i64 -4\n\
                     %c2 = const.i64 2\n\
                     %is0 = icmp.eq.i1 %h, %z\n\
                     %im = icmp.eq.i1 %h, %cm4\n\
                     %sh = icmp.eq.i1 %h, %c2\n\
                     %s0 = or.i1 %im, %sh\n\
                     %skip = or.i1 %s0, %is0\n\
                     br %skip, done(), chk1()\n\
                 chk1():\n\
                     %c1 = const.i64 1\n\
                     %is1 = icmp.eq.i1 %h, %c1\n\
                     br %is1, set3(), chk_lst()\n\
                 set3():\n\
                     %c3 = const.i64 3\n\
                     store %hp, %c3, align 8\n\
                     jmp done()\n\
                 chk_lst():\n\
                     store %b, %lst, align 8\n\
                     %li = load.i64 %b, align 8\n\
                     %ln = icmp.eq.i1 %li, %z\n\
                     br %ln, set2(), chk_rc()\n\
                 chk_rc():\n\
                     %rc = load.i64 %lst, align 8\n\
                     %cuniq = const.i64 4294967297\n\
                     %isu = icmp.eq.i1 %rc, %cuniq\n\
                     br %isu, chk_tag(), set2()\n\
                 chk_tag():\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %lst, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c4 = const.i64 4\n\
                     %ist = icmp.eq.i1 %tag, %c4\n\
                     br %ist, chk_ib(), set2()\n\
                 chk_ib():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %lst, %c16\n\
                     %len = load.i64 %lp, align 8\n\
                     %oob = icmp.uge.i1 %idx, %len\n\
                     br %oob, set2(), chk_eq()\n\
                 chk_eq():\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %lst, %c40\n\
                     %sh3 = const.i64 3\n\
                     %off = shl.i64 %idx, %sh3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %old = load.i64 %ep, align 8\n\
                     %same = icmp.eq.i1 %old, %nvi\n\
                     br %same, done(), set2()\n\
                 set2():\n\
                     store %hp, %c2, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_promote_rec_to_local" => {
            out.push_str(
                "\nfn @kova_taut_promote_rec_to_local(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c3 = const.i64 3\n\
                     %is3 = icmp.eq.i1 %h, %c3\n\
                     br %is3, set1(), done()\n\
                 set1():\n\
                     %c1 = const.i64 1\n\
                     store %hp, %c1, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rec_is_immortal" => {
            out.push_str(
                "\nfn @kova_taut_rec_is_immortal(ptr<as0>) -> (i64) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, ret0(), chk()\n\
                 ret0():\n\
                     ret %z\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %cm4 = const.i64 -4\n\
                     %eq = icmp.eq.i1 %h, %cm4\n\
                     %r = zext.i64 %eq\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_mark_rec_shared" => {
            out.push_str(
                "\nfn @kova_taut_mark_rec_shared(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c2 = const.i64 2\n\
                     %cm4 = const.i64 -4\n\
                     %n0 = icmp.ne.i1 %h, %z\n\
                     %n2 = icmp.ne.i1 %h, %c2\n\
                     %nm4 = icmp.ne.i1 %h, %cm4\n\
                     %a1 = and.i1 %n0, %n2\n\
                     %ok = and.i1 %a1, %nm4\n\
                     br %ok, set2(), done()\n\
                 set2():\n\
                     store %hp, %c2, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_rec_shared_if_slot_owned" => {
            out.push_str(
                "\nfn @kova_taut_mark_rec_shared_if_slot_owned(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %p, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c3 = const.i64 3\n\
                     %is3 = icmp.eq.i1 %h, %c3\n\
                     br %is3, set2(), done()\n\
                 set2():\n\
                     %c2 = const.i64 2\n\
                     store %hp, %c2, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_rec_shared_if_container_shared" => {
            out.push_str(
                "\nfn @kova_taut_mark_rec_shared_if_container_shared(ptr<as0>, ptr<as0>, ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %pr, ptr<as0> %lo, ptr<as0> %el):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %el, align 8\n\
                     %eli = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %eln = icmp.eq.i1 %eli, %z\n\
                     br %eln, done(), chk_pr()\n\
                 chk_pr():\n\
                     store %b, %pr, align 8\n\
                     %pri = load.i64 %b, align 8\n\
                     %prn = icmp.eq.i1 %pri, %z\n\
                     br %prn, chk_lo(), chk_pr_hdr()\n\
                 chk_pr_hdr():\n\
                     %m8 = const.i64 -8\n\
                     %php = ptr_add.ptr<as0> %pr, %m8\n\
                     %ph = load.i64 %php, align 8\n\
                     %c1 = const.i64 1\n\
                     %pb = and.i64 %ph, %c1\n\
                     %psh = icmp.eq.i1 %pb, %z\n\
                     br %psh, mark_el(), chk_lo()\n\
                 chk_lo():\n\
                     store %b, %lo, align 8\n\
                     %loi = load.i64 %b, align 8\n\
                     %lon = icmp.eq.i1 %loi, %z\n\
                     br %lon, done(), chk_lo_rc()\n\
                 chk_lo_rc():\n\
                     %rc = load.i64 %lo, align 8\n\
                     %m32 = const.i64 4294967295\n\
                     %low = and.i64 %rc, %m32\n\
                     %c1b = const.i64 1\n\
                     %lsh = icmp.ugt.i1 %low, %c1b\n\
                     br %lsh, mark_el(), done()\n\
                 mark_el():\n\
                     %m8b = const.i64 -8\n\
                     %ehp = ptr_add.ptr<as0> %el, %m8b\n\
                     %eh = load.i64 %ehp, align 8\n\
                     %c2 = const.i64 2\n\
                     %cm4 = const.i64 -4\n\
                     %n0 = icmp.ne.i1 %eh, %z\n\
                     %n2 = icmp.ne.i1 %eh, %c2\n\
                     %nm4 = icmp.ne.i1 %eh, %cm4\n\
                     %a1 = and.i1 %n0, %n2\n\
                     %ok = and.i1 %a1, %nm4\n\
                     br %ok, set2(), done()\n\
                 set2():\n\
                     store %ehp, %c2, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rc_dec_if_rec_unique" => {
            decl(
                extern_decls,
                "taut_rc_dec",
                "extern fn @taut_rc_dec(i64) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_rc_dec_if_rec_unique(ptr<as0>, ptr<as0>, ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %rec, ptr<as0> %oldp, ptr<as0> %newp):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %rec, align 8\n\
                     %ri = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %rn = icmp.eq.i1 %ri, %z\n\
                     br %rn, chk_old(), chk_rec()\n\
                 chk_rec():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %rec, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c1 = const.i64 1\n\
                     %sh = icmp.ne.i1 %h, %c1\n\
                     br %sh, done(), chk_old()\n\
                 chk_old():\n\
                     store %b, %oldp, align 8\n\
                     %oi = load.i64 %b, align 8\n\
                     store %b, %newp, align 8\n\
                     %ni = load.i64 %b, align 8\n\
                     %nz = icmp.ne.i1 %oi, %z\n\
                     %df = icmp.ne.i1 %oi, %ni\n\
                     %ok = and.i1 %nz, %df\n\
                     br %ok, do_dec(), done()\n\
                 do_dec():\n\
                     call.void @taut_rc_dec(%oi)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rc_inc_if_rec_shared" => {
            decl(
                extern_decls,
                "taut_rc_inc",
                "extern fn @taut_rc_inc(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_rc_inc_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %rec, ptr<as0> %val):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %rec, align 8\n\
                     %ri = load.i64 %b, align 8\n\
                     store %b, %val, align 8\n\
                     %vi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %rn = icmp.eq.i1 %ri, %z\n\
                     %vn = icmp.eq.i1 %vi, %z\n\
                     %anyn = or.i1 %rn, %vn\n\
                     br %anyn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %rec, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c1 = const.i64 1\n\
                     %n1 = icmp.ne.i1 %h, %c1\n\
                     %cm2 = const.i64 -2\n\
                     %nm2 = icmp.ne.i1 %h, %cm2\n\
                     %sh = and.i1 %n1, %nm2\n\
                     br %sh, do_inc(), done()\n\
                 do_inc():\n\
                     %_ = call.i64 @taut_rc_inc(%vi)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rc_inc_and_share_list_if_rec_shared" => {
            decl(
                extern_decls,
                "taut_rc_inc",
                "extern fn @taut_rc_inc(i64) -> (i64) cc(c)",
            );
            decl(
                extern_decls,
                "kova_taut_mark_list_records_shared",
                "extern fn @kova_taut_mark_list_records_shared(ptr<as0>) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_rc_inc_and_share_list_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %rec, ptr<as0> %lo):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %rec, align 8\n\
                     %ri = load.i64 %b, align 8\n\
                     store %b, %lo, align 8\n\
                     %li = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %rn = icmp.eq.i1 %ri, %z\n\
                     %ln = icmp.eq.i1 %li, %z\n\
                     %anyn = or.i1 %rn, %ln\n\
                     br %anyn, done(), chk()\n\
                 chk():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %rec, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c1 = const.i64 1\n\
                     %n1 = icmp.ne.i1 %h, %c1\n\
                     %cm2 = const.i64 -2\n\
                     %nm2 = icmp.ne.i1 %h, %cm2\n\
                     %sh = and.i1 %n1, %nm2\n\
                     br %sh, do_inc(), done()\n\
                 do_inc():\n\
                     %_ = call.i64 @taut_rc_inc(%li)\n\
                     call.void @kova_taut_mark_list_records_shared(%lo)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rc_inc_if_any_rec_shared" => {
            decl(
                extern_decls,
                "taut_rc_inc",
                "extern fn @taut_rc_inc(i64) -> (i64) cc(c)",
            );
            decl(
                extern_decls,
                "kova_taut_mark_list_records_shared",
                "extern fn @kova_taut_mark_list_records_shared(ptr<as0>) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_rc_inc_if_any_rec_shared(i64, ptr<as0>, i64) -> () cc(c) {\n\
                 entry(i64 %any_sh, ptr<as0> %val, i64 %is_lrec):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %z = const.i64 0\n\
                     %sh = icmp.ne.i1 %any_sh, %z\n\
                     br %sh, chk_val(), done()\n\
                 chk_val():\n\
                     store %b, %val, align 8\n\
                     %vi = load.i64 %b, align 8\n\
                     %nz = icmp.ne.i1 %vi, %z\n\
                     br %nz, do_inc(), done()\n\
                 do_inc():\n\
                     %_ = call.i64 @taut_rc_inc(%vi)\n\
                     %lr = icmp.ne.i1 %is_lrec, %z\n\
                     br %lr, do_share(), done()\n\
                 do_share():\n\
                     call.void @kova_taut_mark_list_records_shared(%val)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_list_records_shared_if_shared" => {
            decl(
                extern_decls,
                "kova_taut_mark_list_records_shared",
                "extern fn @kova_taut_mark_list_records_shared(ptr<as0>) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_mark_list_records_shared_if_shared(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk_rc()\n\
                 chk_rc():\n\
                     %rc = load.i64 %p, align 8\n\
                     %m32 = const.i64 4294967295\n\
                     %rc32 = and.i64 %rc, %m32\n\
                     %c1 = const.i64 1\n\
                     %is_sh = icmp.ne.i1 %rc32, %c1\n\
                     br %is_sh, do_share(), done()\n\
                 do_share():\n\
                     call.void @kova_taut_mark_list_records_shared(%p)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_list_records_shared" => {
            out.push_str(
                "\nfn @kova_taut_mark_list_records_shared(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk_tag()\n\
                 chk_tag():\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %p, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c4 = const.i64 4\n\
                     %is4 = icmp.eq.i1 %tag, %c4\n\
                     br %is4, prep(), done()\n\
                 prep():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %ln = load.i64 %lp, align 8\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %p, %c40\n\
                     %c1 = const.i64 1\n\
                     %c3 = const.i64 3\n\
                     %m8 = const.i64 -8\n\
                     jmp loop(%z)\n\
                 loop(i64 %i):\n\
                     %cont = icmp.slt.i1 %i, %ln\n\
                     br %cont, body(), done()\n\
                 body():\n\
                     %off = shl.i64 %i, %c3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %el = load.ptr<as0> %ep, align 8\n\
                     store %b, %el, align 8\n\
                     %eli = load.i64 %b, align 8\n\
                     %eln = icmp.eq.i1 %eli, %z\n\
                     br %eln, next(), chk_el()\n\
                 chk_el():\n\
                     %hp = ptr_add.ptr<as0> %el, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %pos = icmp.sgt.i1 %h, %z\n\
                     br %pos, inc_el(), next()\n\
                 inc_el():\n\
                     %nh = add.wrap.i64 %h, %c1\n\
                     store %hp, %nh, align 8\n\
                     jmp next()\n\
                 next():\n\
                     %i1 = add.wrap.i64 %i, %c1\n\
                     jmp loop(%i1)\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_list_cows_shared_if_shared" => {
            decl(
                extern_decls,
                "kova_taut_mark_list_cows_shared",
                "extern fn @kova_taut_mark_list_cows_shared(ptr<as0>) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_mark_list_cows_shared_if_shared(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk_rc()\n\
                 chk_rc():\n\
                     %rc = load.i64 %p, align 8\n\
                     %m32 = const.i64 4294967295\n\
                     %rc32 = and.i64 %rc, %m32\n\
                     %c1 = const.i64 1\n\
                     %is_sh = icmp.ne.i1 %rc32, %c1\n\
                     br %is_sh, do_share(), done()\n\
                 do_share():\n\
                     call.void @kova_taut_mark_list_cows_shared(%p)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_mark_list_cows_shared" => {
            decl(
                extern_decls,
                "kova_taut_rc_inc",
                "extern fn @kova_taut_rc_inc(ptr<as0>) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_mark_list_cows_shared(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk_tag()\n\
                 chk_tag():\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %p, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c4 = const.i64 4\n\
                     %is4 = icmp.eq.i1 %tag, %c4\n\
                     br %is4, prep(), done()\n\
                 prep():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %ln = load.i64 %lp, align 8\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %p, %c40\n\
                     %c1 = const.i64 1\n\
                     %c3 = const.i64 3\n\
                     jmp loop(%z)\n\
                 loop(i64 %i):\n\
                     %cont = icmp.slt.i1 %i, %ln\n\
                     br %cont, body(), done()\n\
                 body():\n\
                     %off = shl.i64 %i, %c3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %el = load.ptr<as0> %ep, align 8\n\
                     call.void @kova_taut_rc_inc(%el)\n\
                     %i1 = add.wrap.i64 %i, %c1\n\
                     jmp loop(%i1)\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rc_is_unique" => {
            out.push_str(
                "\nfn @kova_taut_rc_is_unique(ptr<as0>) -> (i64) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, ret0(), chk()\n\
                 ret0():\n\
                     ret %z\n\
                 chk():\n\
                     %rc = load.i64 %p, align 8\n\
                     %pos = icmp.sgt.i1 %rc, %z\n\
                     %m32 = const.i64 4294967295\n\
                     %low = and.i64 %rc, %m32\n\
                     %c1 = const.i64 1\n\
                     %is1 = icmp.eq.i1 %low, %c1\n\
                     %u = and.i1 %pos, %is1\n\
                     %r = zext.i64 %u\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_take_list_slot" => {
            decl(
                extern_decls,
                "taut_rc_inc",
                "extern fn @taut_rc_inc(i64) -> (i64) cc(c)",
            );
            decl(
                extern_decls,
                "kova_taut_mark_list_records_shared",
                "extern fn @kova_taut_mark_list_records_shared(ptr<as0>) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_take_list_slot(ptr<as0>, i64, i64, i64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %lp, i64 %idx, i64 %au, i64 %ecow, i64 %erec):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %lp, align 8\n\
                     %lpi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %lpi, %z\n\
                     br %isn, retnull(), chk_oob()\n\
                 retnull():\n\
                     store %b, %z, align 8\n\
                     %np = load.ptr<as0> %b, align 8\n\
                     ret %np\n\
                 chk_oob():\n\
                     %c16 = const.i64 16\n\
                     %lenp = ptr_add.ptr<as0> %lp, %c16\n\
                     %len = load.i64 %lenp, align 8\n\
                     %oob = icmp.uge.i1 %idx, %len\n\
                     br.cold %oob, do_trap(), load_val()\n\
                 do_trap():\n\
                     trap 2\n\
                 load_val():\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %lp, %c40\n\
                     %c3 = const.i64 3\n\
                     %off = shl.i64 %idx, %c3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %val = load.ptr<as0> %ep, align 8\n\
                     store %b, %val, align 8\n\
                     %vi = load.i64 %b, align 8\n\
                     %rc = load.i64 %lp, align 8\n\
                     %aok = icmp.ne.i1 %au, %z\n\
                     %pos = icmp.sgt.i1 %rc, %z\n\
                     %m32 = const.i64 4294967295\n\
                     %low = and.i64 %rc, %m32\n\
                     %c1 = const.i64 1\n\
                     %is1 = icmp.eq.i1 %low, %c1\n\
                     %u1 = and.i1 %aok, %pos\n\
                     %u2 = and.i1 %u1, %is1\n\
                     br %u2, chk_rec_take(), slow()\n\
                 chk_rec_take():\n\
                     %isrec = icmp.ne.i1 %erec, %z\n\
                     %iscow = icmp.ne.i1 %ecow, %z\n\
                     %vn = icmp.eq.i1 %vi, %z\n\
                     br %isrec, chk_rec_cow(), do_take()\n\
                 chk_rec_cow():\n\
                     br %iscow, do_take(), chk_rec_nonnull()\n\
                 chk_rec_nonnull():\n\
                     br %vn, do_take(), chk_eh1()\n\
                 chk_eh1():\n\
                     %m8 = const.i64 -8\n\
                     %ehp = ptr_add.ptr<as0> %val, %m8\n\
                     %eh = load.i64 %ehp, align 8\n\
                     %is1e = icmp.eq.i1 %eh, %c1\n\
                     br %is1e, do_take(), slow()\n\
                 do_take():\n\
                     store %ep, %z, align 8\n\
                     ret %val\n\
                 slow():\n\
                     %vnz = icmp.ne.i1 %vi, %z\n\
                     br %vnz, slow_nonnull(), ret_val()\n\
                 slow_nonnull():\n\
                     %scow = icmp.ne.i1 %ecow, %z\n\
                     br %scow, slow_cow(), slow_chk_rec()\n\
                 slow_cow():\n\
                     %_ = call.i64 @taut_rc_inc(%vi)\n\
                     %slr = icmp.ne.i1 %erec, %z\n\
                     br %slr, slow_share_list(), ret_val()\n\
                 slow_share_list():\n\
                     call.void @kova_taut_mark_list_records_shared(%val)\n\
                     jmp ret_val()\n\
                 slow_chk_rec():\n\
                     %srec = icmp.ne.i1 %erec, %z\n\
                     br %srec, slow_inc_rec(), ret_val()\n\
                 slow_inc_rec():\n\
                     %sm8 = const.i64 -8\n\
                     %sehp = ptr_add.ptr<as0> %val, %sm8\n\
                     %seh = load.i64 %sehp, align 8\n\
                     %spos = icmp.sgt.i1 %seh, %z\n\
                     br %spos, slow_do_inc(), ret_val()\n\
                 slow_do_inc():\n\
                     %snh = add.wrap.i64 %seh, %c1\n\
                     store %sehp, %snh, align 8\n\
                     jmp ret_val()\n\
                 ret_val():\n\
                     ret %val\n\
                 }\n",
            );
        }
        "kova_taut_drop_exclusive_rec_cows" => {
            decl(
                extern_decls,
                "taut_rc_dec",
                "extern fn @taut_rc_dec(i64) -> () cc(c)",
            );
            decl(
                extern_decls,
                "kova_taut_libc_free",
                "extern fn @kova_taut_libc_free(ptr<as0>) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_drop_exclusive_rec_cows(ptr<as0>, ptr<as0>, i64) -> () cc(c) {\n\
                 entry(ptr<as0> %oldr, ptr<as0> %newr, i64 %mask):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %oldr, align 8\n\
                     %oi = load.i64 %b, align 8\n\
                     store %b, %newr, align 8\n\
                     %ni = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %oi, %z\n\
                     %same = icmp.eq.i1 %oi, %ni\n\
                     %skip = or.i1 %isn, %same\n\
                     br %skip, done(), chk_hdr()\n\
                 chk_hdr():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %oldr, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c3 = const.i64 3\n\
                     %c1 = const.i64 1\n\
                     %c8 = const.i64 8\n\
                     %is3 = icmp.eq.i1 %h, %c3\n\
                     br %is3, do_drop(), chk_tb()\n\
                 do_drop():\n\
                     store %hp, %z, align 8\n\
                     jmp loop(%mask, %z)\n\
                 loop(i64 %m, i64 %off):\n\
                     %more = icmp.ne.i1 %m, %z\n\
                     br %more, body(), finish_free()\n\
                 body():\n\
                     %bit = and.i64 %m, %c1\n\
                     %has = icmp.ne.i1 %bit, %z\n\
                     br %has, dec_slot(), next()\n\
                 dec_slot():\n\
                     %fp = ptr_add.ptr<as0> %oldr, %off\n\
                     %fv = load.i64 %fp, align 8\n\
                     %fnz = icmp.ne.i1 %fv, %z\n\
                     br %fnz, call_dec(), next()\n\
                 call_dec():\n\
                     call.void @taut_rc_dec(%fv)\n\
                     jmp next()\n\
                 next():\n\
                     %m2 = lshr.i64 %m, %c1\n\
                     %off2 = add.wrap.i64 %off, %c8\n\
                     jmp loop(%m2, %off2)\n\
                 finish_free():\n\
                     call.void @kova_taut_libc_free(%hp)\n\
                     jmp done()\n\
                 chk_tb():\n\
                     %c7 = const.i64 7\n\
                     %c2 = const.i64 2\n\
                     %low = and.i64 %h, %c7\n\
                     %is2 = icmp.eq.i1 %low, %c2\n\
                     %k = ashr.i64 %h, %c3\n\
                     %pos = icmp.sgt.i1 %k, %z\n\
                     %ok = and.i1 %is2, %pos\n\
                     br %ok, handoff(), done()\n\
                 handoff():\n\
                     %sole = icmp.eq.i1 %k, %c1\n\
                     %nh = select.i64 %sole, %c1, %c2\n\
                     store %hp, %nh, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_drop_parent_rec_cows" => {
            decl(
                extern_decls,
                "kova_taut_drop_exclusive_rec_cows",
                "extern fn @kova_taut_drop_exclusive_rec_cows(ptr<as0>, ptr<as0>, i64) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_drop_parent_rec_cows(ptr<as0>, ptr<as0>, ptr<as0>, i64) -> () cc(c) {\n\
                 entry(ptr<as0> %pr, ptr<as0> %oldr, ptr<as0> %newr, i64 %mask):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %pr, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, do_drop(), chk_pr()\n\
                 chk_pr():\n\
                     %m8 = const.i64 -8\n\
                     %hp = ptr_add.ptr<as0> %pr, %m8\n\
                     %h = load.i64 %hp, align 8\n\
                     %c1 = const.i64 1\n\
                     %bit = and.i64 %h, %c1\n\
                     %sh = icmp.eq.i1 %bit, %z\n\
                     br %sh, done(), do_drop()\n\
                 do_drop():\n\
                     call.void @kova_taut_drop_exclusive_rec_cows(%oldr, %newr, %mask)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_list_pop_shrink_cow" => {
            decl(
                extern_decls,
                "kova_taut_rc_dec",
                "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)",
            );
            decl(
                extern_decls,
                "kova_taut_list_pop_shrink",
                "extern fn @kova_taut_list_pop_shrink(ptr<as0>) -> (ptr<as0>) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_list_pop_shrink_cow(ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, slow(), chk_rc()\n\
                 chk_rc():\n\
                     %rc = load.i64 %p, align 8\n\
                     %pos = icmp.sgt.i1 %rc, %z\n\
                     %m32 = const.i64 4294967295\n\
                     %low = and.i64 %rc, %m32\n\
                     %c1 = const.i64 1\n\
                     %is1 = icmp.eq.i1 %low, %c1\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %p, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c4 = const.i64 4\n\
                     %is4 = icmp.eq.i1 %tag, %c4\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %ln = load.i64 %lp, align 8\n\
                     %has = icmp.sgt.i1 %ln, %z\n\
                     %a1 = and.i1 %pos, %is1\n\
                     %a2 = and.i1 %is4, %has\n\
                     %ok = and.i1 %a1, %a2\n\
                     br %ok, fast(), slow()\n\
                 fast():\n\
                     %idx = sub.wrap.i64 %ln, %c1\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %p, %c40\n\
                     %c3 = const.i64 3\n\
                     %off = shl.i64 %idx, %c3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %el = load.ptr<as0> %ep, align 8\n\
                     store %ep, %z, align 8\n\
                     store %lp, %idx, align 8\n\
                     call.void @kova_taut_rc_dec(%el)\n\
                     ret %p\n\
                 slow():\n\
                     %r = call.ptr<as0> @kova_taut_list_pop_shrink(%p)\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_list_pop_rec" | "kova_taut_list_pop_rec_discard" => {
            let promote_on_uniq = name == "kova_taut_list_pop_rec";
            decl(
                extern_decls,
                "taut_list_pop_shrink",
                "extern fn @taut_list_pop_shrink(i64) -> (i64) cc(c)",
            );
            let _ = writeln!(out, "\nfn @{}(ptr<as0>) -> (ptr<as0>) cc(c) {{", name);
            out.push_str(
                "entry(ptr<as0> %slot):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %slot, align 8\n\
                     %si = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %sn = icmp.eq.i1 %si, %z\n\
                     br %sn, retnull(), load_list()\n\
                 load_list():\n\
                     %o = load.ptr<as0> %slot, align 8\n\
                     store %b, %o, align 8\n\
                     %oi = load.i64 %b, align 8\n\
                     %on = icmp.eq.i1 %oi, %z\n\
                     br %on, retnull(), chk_list()\n\
                 retnull():\n\
                     store %b, %z, align 8\n\
                     %np = load.ptr<as0> %b, align 8\n\
                     ret %np\n\
                 chk_list():\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %o, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c4 = const.i64 4\n\
                     %t4 = icmp.eq.i1 %tag, %c4\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %o, %c16\n\
                     %len = load.i64 %lp, align 8\n\
                     %posl = icmp.sgt.i1 %len, %z\n\
                     %ok = and.i1 %t4, %posl\n\
                     br %ok, pop_elem(), retnull()\n\
                 pop_elem():\n\
                     %c1 = const.i64 1\n\
                     %idx = sub.wrap.i64 %len, %c1\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %o, %c40\n\
                     %c3 = const.i64 3\n\
                     %off = shl.i64 %idx, %c3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %el = load.ptr<as0> %ep, align 8\n\
                     store %b, %el, align 8\n\
                     %eli = load.i64 %b, align 8\n\
                     %rc = load.i64 %o, align 8\n\
                     %posr = icmp.sgt.i1 %rc, %z\n\
                     %m32 = const.i64 4294967295\n\
                     %low = and.i64 %rc, %m32\n\
                     %is1 = icmp.eq.i1 %low, %c1\n\
                     %uniq = and.i1 %posr, %is1\n\
                     br %uniq, fast_uniq(), slow_shared()\n\
                 fast_uniq():\n\
                     store %ep, %z, align 8\n\
                     store %lp, %idx, align 8\n\
                     jmp ret_el()\n\
                 slow_shared():\n\
                     %sm8 = const.i64 -8\n\
                     jmp sp_loop(%z)\n\
                 sp_loop(i64 %si2):\n\
                     %scont = icmp.slt.i1 %si2, %idx\n\
                     br %scont, sp_body(), sp_after()\n\
                 sp_body():\n\
                     %soff = shl.i64 %si2, %c3\n\
                     %sep = ptr_add.ptr<as0> %data, %soff\n\
                     %sel = load.ptr<as0> %sep, align 8\n\
                     store %b, %sel, align 8\n\
                     %seli = load.i64 %b, align 8\n\
                     %seln = icmp.eq.i1 %seli, %z\n\
                     br %seln, sp_next(), sp_chk()\n\
                 sp_chk():\n\
                     %shp = ptr_add.ptr<as0> %sel, %sm8\n\
                     %sh = load.i64 %shp, align 8\n\
                     %spos = icmp.sgt.i1 %sh, %z\n\
                     br %spos, sp_inc(), sp_next()\n\
                 sp_inc():\n\
                     %snh = add.wrap.i64 %sh, %c1\n\
                     store %shp, %snh, align 8\n\
                     jmp sp_next()\n\
                 sp_next():\n\
                     %si3 = add.wrap.i64 %si2, %c1\n\
                     jmp sp_loop(%si3)\n\
                 sp_after():\n",
            );
            if promote_on_uniq {
                out.push_str(
                    "    %selnz = icmp.ne.i1 %eli, %z\n\
                         br %selnz, inc_popped(), do_shrink()\n\
                     inc_popped():\n\
                         %pehp = ptr_add.ptr<as0> %el, %sm8\n\
                         %peh = load.i64 %pehp, align 8\n\
                         %ppos = icmp.sgt.i1 %peh, %z\n\
                         br %ppos, inc_popped_do(), do_shrink()\n\
                     inc_popped_do():\n\
                         %pnh = add.wrap.i64 %peh, %c1\n\
                         store %pehp, %pnh, align 8\n\
                         jmp do_shrink()\n",
                );
            } else {
                out.push_str("    jmp do_shrink()\n");
            }
            let shrink_ret_bb = if promote_on_uniq { "ret_el()" } else { "retnull()" };
            let _ = writeln!(
                out,
                "do_shrink():\n\
                     %nl = call.i64 @taut_list_pop_shrink(%oi)\n\
                     store %b, %nl, align 8\n\
                     %nlp = load.ptr<as0> %b, align 8\n\
                     store %slot, %nlp, align 8\n\
                     jmp {shrink_ret_bb}\n\
                 ret_el():\n\
                     ret %el\n\
                 }}"
            );
        }

        // =========================================================================
        // Group B: Pure Arithmetic, Float Bitcasts, Conversions & F16/BF16 Shims
        // =========================================================================
        "kova_taut_saturating_add_i64" => {
            out.push_str(
                "\nfn @kova_taut_saturating_add_i64(i64, i64) -> (i64) cc(c) {\n\
                 entry(i64 %a, i64 %b):\n\
                     %sum = add.wrap.i64 %a, %b\n\
                     %sa = xor.i64 %sum, %a\n\
                     %sb = xor.i64 %sum, %b\n\
                     %ov = and.i64 %sa, %sb\n\
                     %z = const.i64 0\n\
                     %is_ov = icmp.slt.i1 %ov, %z\n\
                     %bge = icmp.sge.i1 %b, %z\n\
                     %cmax = const.i64 9223372036854775807\n\
                     %cm1 = const.i64 -1\n\
                     %cmin = xor.i64 %cmax, %cm1\n\
                     %sat = select.i64 %bge, %cmax, %cmin\n\
                     %r = select.i64 %is_ov, %sat, %sum\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_saturating_sub_i64" => {
            out.push_str(
                "\nfn @kova_taut_saturating_sub_i64(i64, i64) -> (i64) cc(c) {\n\
                 entry(i64 %a, i64 %b):\n\
                     %diff = sub.wrap.i64 %a, %b\n\
                     %ab = xor.i64 %a, %b\n\
                     %ad = xor.i64 %a, %diff\n\
                     %ov = and.i64 %ab, %ad\n\
                     %z = const.i64 0\n\
                     %is_ov = icmp.slt.i1 %ov, %z\n\
                     %blt = icmp.slt.i1 %b, %z\n\
                     %cmax = const.i64 9223372036854775807\n\
                     %cm1 = const.i64 -1\n\
                     %cmin = xor.i64 %cmax, %cm1\n\
                     %sat = select.i64 %blt, %cmax, %cmin\n\
                     %r = select.i64 %is_ov, %sat, %diff\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_f32_to_bits" => {
            out.push_str(
                "\nfn @kova_taut_f32_to_bits(f64) -> (i64) cc(c) {\n\
                 entry(f64 %v):\n\
                     %f = ftrunc.f32 %v\n\
                     %u = bitcast.i32 %f\n\
                     %r = zext.i64 %u\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_f32_from_bits" => {
            out.push_str(
                "\nfn @kova_taut_f32_from_bits(i64) -> (f64) cc(c) {\n\
                 entry(i64 %bits):\n\
                     %u = trunc.i32 %bits\n\
                     %f = bitcast.f32 %u\n\
                     %r = fext.f64 %f\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_f64_to_bits" => {
            out.push_str(
                "\nfn @kova_taut_f64_to_bits(f64) -> (i64) cc(c) {\n\
                 entry(f64 %v):\n\
                     %r = bitcast.i64 %v\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_f64_from_bits" => {
            out.push_str(
                "\nfn @kova_taut_f64_from_bits(i64) -> (f64) cc(c) {\n\
                 entry(i64 %bits):\n\
                     %r = bitcast.f64 %bits\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_f32_round" => {
            out.push_str(
                "\nfn @kova_taut_f32_round(f64) -> (f64) cc(c) {\n\
                 entry(f64 %v):\n\
                     %f = ftrunc.f32 %v\n\
                     %r = fext.f64 %f\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_u64_to_f32" => {
            out.push_str(
                "\nfn @kova_taut_u64_to_f32(i64) -> (f64) cc(c) {\n\
                 entry(i64 %x):\n\
                     %f = uitofp.f32 %x\n\
                     %r = fext.f64 %f\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_u64_to_f64" => {
            out.push_str(
                "\nfn @kova_taut_u64_to_f64(i64) -> (f64) cc(c) {\n\
                 entry(i64 %x):\n\
                     %r = uitofp.f64 %x\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_f64_to_u64" => {
            out.push_str(
                "\nfn @kova_taut_f64_to_u64(f64) -> (i64) cc(c) {\n\
                 entry(f64 %x):\n\
                     %r = fptoui.i64 %x\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_float_fmt_fixed" => {
            decl(
                extern_decls,
                "taut_float_fmt_fixed",
                "extern fn @taut_float_fmt_fixed(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_float_fmt_fixed(f64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(f64 %v, i64 %prec):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %bits = bitcast.i64 %v\n\
                     %r = call.i64 @taut_float_fmt_fixed(%bits, %prec)\n\
                     store %b, %r, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_float_to_text" => {
            decl(
                extern_decls,
                "taut_float_to_text",
                "extern fn @taut_float_to_text(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_float_to_text(f64) -> (ptr<as0>) cc(c) {\n\
                 entry(f64 %v):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %bits = bitcast.i64 %v\n\
                     %r = call.i64 @taut_float_to_text(%bits)\n\
                     store %b, %r, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_f32_to_text" => {
            decl(
                extern_decls,
                "taut_f32_to_text",
                "extern fn @taut_f32_to_text(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_f32_to_text(f64) -> (ptr<as0>) cc(c) {\n\
                 entry(f64 %v):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %f = ftrunc.f32 %v\n\
                     %u = bitcast.i32 %f\n\
                     %bits = zext.i64 %u\n\
                     %r = call.i64 @taut_f32_to_text(%bits)\n\
                     store %b, %r, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_parse_float" => {
            decl(
                extern_decls,
                "taut_parse_float",
                "extern fn @taut_parse_float(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_parse_float(ptr<as0>) -> (f64) cc(c) {\n\
                 entry(ptr<as0> %s):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %s, align 8\n\
                     %si = load.i64 %b, align 8\n\
                     %bits = call.i64 @taut_parse_float(%si)\n\
                     %r = bitcast.f64 %bits\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_parse_f32" => {
            decl(
                extern_decls,
                "taut_parse_float",
                "extern fn @taut_parse_float(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_parse_f32(ptr<as0>) -> (f64) cc(c) {\n\
                 entry(ptr<as0> %s):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %s, align 8\n\
                     %si = load.i64 %b, align 8\n\
                     %bits = call.i64 @taut_parse_float(%si)\n\
                     %d = bitcast.f64 %bits\n\
                     %f = ftrunc.f32 %d\n\
                     %r = fext.f64 %f\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_f64_to_f16" | "kova_taut_f64_to_bf16" => {
            let cs = if name == "kova_taut_f64_to_f16" {
                "taut_f64_to_f16"
            } else {
                "taut_f64_to_bf16"
            };
            decl(
                extern_decls,
                cs,
                &format!("extern fn @{}(i64) -> (i64) cc(c)", cs),
            );
            let _ = write!(
                out,
                "\nfn @{}(f64) -> (i64) cc(c) {{\n\
                 entry(f64 %x):\n\
                     %bits = bitcast.i64 %x\n\
                     %r = call.i64 @{}(%bits)\n\
                     ret %r\n\
                 }}\n",
                name, cs
            );
        }
        "kova_taut_f16_to_f64" | "kova_taut_bf16_to_f64" => {
            let cs = if name == "kova_taut_f16_to_f64" {
                "taut_f16_to_f64"
            } else {
                "taut_bf16_to_f64"
            };
            decl(
                extern_decls,
                cs,
                &format!("extern fn @{}(i64) -> (i64) cc(c)", cs),
            );
            let _ = write!(
                out,
                "\nfn @{}(i64) -> (f64) cc(c) {{\n\
                 entry(i64 %h):\n\
                     %bits = call.i64 @{}(%h)\n\
                     %r = bitcast.f64 %bits\n\
                     ret %r\n\
                 }}\n",
                name, cs
            );
        }

        // =========================================================================
        // Group C: Raw Pointer & Volatile Read/Write Helpers
        // =========================================================================
        n if n.starts_with("kova_taut_ptr_read_") => {
            emit_ptr_read(out, n, n.strip_prefix("kova_taut_ptr_read_").unwrap(), false);
        }
        n if n.starts_with("kova_taut_ptr_write_") => {
            emit_ptr_write(out, n, n.strip_prefix("kova_taut_ptr_write_").unwrap(), false);
        }
        n if n.starts_with("kova_taut_volatile_read_") => {
            emit_ptr_read(out, n, n.strip_prefix("kova_taut_volatile_read_").unwrap(), true);
        }
        n if n.starts_with("kova_taut_volatile_write_") => {
            emit_ptr_write(out, n, n.strip_prefix("kova_taut_volatile_write_").unwrap(), true);
        }

        _ => super::kir_bridge_rt::emit_one_rt_bridge_helper(name, extern_decls, out),
    }
}

fn emit_ptr_read(out: &mut String, name: &str, suffix: &str, volatile: bool) {
    let (ret_ty, ld_ty, ext_op, nat_align) = match suffix {
        "u8" => ("i64", "i8", Some("zext.i64"), 1),
        "i8" => ("i64", "i8", Some("sext.i64"), 1),
        "u16" => ("i64", "i16", Some("zext.i64"), 2),
        "i16" => ("i64", "i16", Some("sext.i64"), 2),
        "u32" => ("i64", "i32", Some("zext.i64"), 4),
        "i32" => ("i64", "i32", Some("sext.i64"), 4),
        "i64" => ("i64", "i64", None, 8),
        "f32" => ("f64", "f32", Some("fext.f64"), 4),
        "f64" => ("f64", "f64", None, 8),
        _ => return,
    };
    let ld_op = if volatile {
        format!("load.volatile.{}", ld_ty)
    } else {
        format!("load.{}", ld_ty)
    };
    let align = if volatile { nat_align } else { 1 };
    let _ = write!(
        out,
        "\nfn @{}(i64) -> ({}) cc(c) {{\n\
         entry(i64 %addr):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             %z = const.i64 0\n\
             %isn = icmp.eq.i1 %addr, %z\n\
             br %isn, ret0(), do_ld()\n\
         ret0():\n",
        name, ret_ty
    );
    if ret_ty == "f64" {
        out.push_str("    %fz = bitcast.f64 %z\n    ret %fz\n");
    } else {
        out.push_str("    ret %z\n");
    }
    let _ = write!(
        out,
        "do_ld():\n\
             store %b, %addr, align 8\n\
             %p = load.ptr<as0> %b, align 8\n\
             %raw = {} %p, align {}\n",
        ld_op, align
    );
    if let Some(ext) = ext_op {
        let _ = write!(out, "    %r = {} %raw\n    ret %r\n}}\n", ext);
    } else {
        out.push_str("    ret %raw\n}\n");
    }
}

fn emit_ptr_write(out: &mut String, name: &str, suffix: &str, volatile: bool) {
    let (val_ty, conv_op, nat_align) = match suffix {
        "i8" => ("i64", Some("trunc.i8"), 1),
        "i16" => ("i64", Some("trunc.i16"), 2),
        "i32" => ("i64", Some("trunc.i32"), 4),
        "i64" => ("i64", None, 8),
        "f32" => ("f64", Some("ftrunc.f32"), 4),
        "f64" => ("f64", None, 8),
        _ => return,
    };
    let st_op = if volatile { "store.volatile" } else { "store" };
    let align = if volatile { nat_align } else { 1 };
    let _ = write!(
        out,
        "\nfn @{}(i64, {}) -> () cc(c) {{\n\
         entry(i64 %addr, {} %val):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             %z = const.i64 0\n\
             %isn = icmp.eq.i1 %addr, %z\n\
             br %isn, done(), do_st()\n\
         do_st():\n\
             store %b, %addr, align 8\n\
             %p = load.ptr<as0> %b, align 8\n",
        name, val_ty, val_ty
    );
    if let Some(conv) = conv_op {
        let _ = write!(
            out,
            "    %cv = {} %val\n    {} %p, %cv, align {}\n    jmp done()\n",
            conv, st_op, align
        );
    } else {
        let _ = write!(
            out,
            "    {} %p, %val, align {}\n    jmp done()\n",
            st_op, align
        );
    }
    out.push_str("done():\n    ret\n}\n");
}

/// Emit pure-KIR helper `@__kova_drop_pop_list_<ElemRec>(ptr<as0>) -> (ptr<as0>)` for
/// `discard xs.pop()` on `List[BoxedRec]`: when `xs` is uniquely owned (`rc == 1`, `tag == 4`)
/// and non-empty, zeroes & pops the tail slot and drops the popped record with `is_child = 1`
/// (honoring tracked borrows!). When shared (`rc > 1`) or empty, delegates to
/// `@kova_taut_list_pop_shrink` (CoW-cloning the prefix while leaving the shared original intact).
pub(crate) fn emit_pop_drop_list_helper(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    pop_helper_name: &str,
    elem_drop_helper_name: &str,
    elem_is_list: bool,
) {
    decl(
        extern_decls,
        "kova_taut_list_pop_shrink",
        "extern fn @kova_taut_list_pop_shrink(ptr<as0>) -> (ptr<as0>) cc(c)",
    );
    if elem_is_list {
        decl(
            extern_decls,
            "kova_taut_rc_inc",
            "extern fn @kova_taut_rc_inc(ptr<as0>) -> () cc(c)",
        );
    }
    let fast_drop_call = if elem_is_list {
        format!(
            "             store %b, %z, align 8\n\
             %zn = load.ptr<as0> %b, align 8\n\
             call.void @{}(%el, %zn)",
            elem_drop_helper_name
        )
    } else {
        format!("             call.void @{}(%el)", elem_drop_helper_name)
    };
    let slow_inc_blocks = if elem_is_list {
        "         sp_chk():\n\
             call.void @kova_taut_rc_inc(%els)\n\
             jmp sp_next()"
    } else {
        "         sp_chk():\n\
             %shps = ptr_add.ptr<as0> %els, %m8s\n\
             %shs = load.i64 %shps, align 8\n\
             %sposs = icmp.sgt.i1 %shs, %z\n\
             br %sposs, sp_inc(), sp_next()\n\
         sp_inc():\n\
             %snhs = add.wrap.i64 %shs, %c1s\n\
             store %shps, %snhs, align 8\n\
             jmp sp_next()"
    };
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>) -> (ptr<as0>) cc(c) {{\n\
         entry(ptr<as0> %p):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             store %b, %p, align 8\n\
             %pi = load.i64 %b, align 8\n\
             %z = const.i64 0\n\
             %isn = icmp.eq.i1 %pi, %z\n\
             br %isn, slow(), chk_rc()\n\
         chk_rc():\n\
             %rc = load.i64 %p, align 8\n\
             %pos = icmp.sgt.i1 %rc, %z\n\
             %m32 = const.i64 4294967295\n\
             %low = and.i64 %rc, %m32\n\
             %c1 = const.i64 1\n\
             %is1 = icmp.eq.i1 %low, %c1\n\
             %c8 = const.i64 8\n\
             %tp = ptr_add.ptr<as0> %p, %c8\n\
             %tag = load.i64 %tp, align 8\n\
             %c4 = const.i64 4\n\
             %is4 = icmp.eq.i1 %tag, %c4\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %has = icmp.sgt.i1 %ln, %z\n\
             %a1 = and.i1 %pos, %is1\n\
             %a2 = and.i1 %is4, %has\n\
             %ok = and.i1 %a1, %a2\n\
             br %ok, fast(), slow()\n\
         fast():\n\
             %idx = sub.wrap.i64 %ln, %c1\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %c3 = const.i64 3\n\
             %off = shl.i64 %idx, %c3\n\
             %ep = ptr_add.ptr<as0> %data, %off\n\
             %el = load.ptr<as0> %ep, align 8\n\
             store %ep, %z, align 8\n\
             store %lp, %idx, align 8\n\
{}\n\
             ret %p\n\
         slow():\n\
             %c16s = const.i64 16\n\
             %lps = ptr_add.ptr<as0> %p, %c16s\n\
             %lns = load.i64 %lps, align 8\n\
             %c1s = const.i64 1\n\
             %lim = sub.wrap.i64 %lns, %c1s\n\
             %hasp = icmp.sgt.i1 %lim, %z\n\
             br %hasp, sp_prep(), do_sh()\n\
         sp_prep():\n\
             %c40s = const.i64 40\n\
             %datas = ptr_add.ptr<as0> %p, %c40s\n\
             %c3s = const.i64 3\n\
             %m8s = const.i64 -8\n\
             jmp sp_loop(%z)\n\
         sp_loop(i64 %i):\n\
             %lt = icmp.slt.i1 %i, %lim\n\
             br %lt, sp_body(), do_sh()\n\
         sp_body():\n\
             %offs = shl.i64 %i, %c3s\n\
             %eps = ptr_add.ptr<as0> %datas, %offs\n\
             %els = load.ptr<as0> %eps, align 8\n\
             store %b, %els, align 8\n\
             %elsi = load.i64 %b, align 8\n\
             %elsn = icmp.eq.i1 %elsi, %z\n\
             br %elsn, sp_next(), sp_chk()\n\
{}\n\
         sp_next():\n\
             %i2 = add.wrap.i64 %i, %c1s\n\
             jmp sp_loop(%i2)\n\
         do_sh():\n\
             %r = call.ptr<as0> @kova_taut_list_pop_shrink(%p)\n\
             ret %r\n\
         }}",
        pop_helper_name, fast_drop_call, slow_inc_blocks
    );
}

/// Emits a concise, ownership-preserving KIR body for `List.pop` on `List[BoxedRec]`:
/// pops via `@kova_taut_list_pop_rec(%p0)` so unique-list pops transfer `ptr[-8] == 3`
/// (`SLOT_OWNED`) directly into `Option.Some(elem)` without poisoning the element to `2`,
/// while shared-list pops mark `elem[-8] = 2` and CoW-shrink the list.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_emit_list_pop_rec_fn(
    f: &taut_mir::MirFunction,
    sig: &super::types::FnSig,
    layouts: &super::types::LayoutTables,
    record_drop_graph: &super::drop_ir::RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    enum_tag_blob_cache: &mut BTreeMap<i64, String>,
    data_blobs: &mut Vec<(String, Vec<u8>)>,
    extern_decls: &mut BTreeMap<String, String>,
    body_out: &mut String,
    uses_taut_rt: bool,
) -> bool {
    if !uses_taut_rt
        || !(f.name.starts_with("__m__List__pop__") || f.name.starts_with("__tn_bi_List_pop__"))
        || sig.params.len() != 1
        || sig.params[0] != super::types::KirScalar::Ptr
        || !sig.inout_indices.contains(&0)
        || sig.ret != super::types::KirRet::Scalar(super::types::KirScalar::Ptr)
        || super::types::strip_type_generics(&sig.ret_ty_name) != "Option"
    {
        return false;
    }
    let list_tn = sig.param_ty_names.first().map(String::as_str);
    let Some(ek) = record_drop_graph.list_elem_rec_key(list_tn, flat_pod_enabled) else {
        return false;
    };
    if ek.starts_with(super::drop_ir::LIST_DROP_KEY_PREFIX) {
        return false;
    }
    let (Some(&none_tag), Some(&some_tag)) = (
        layouts.variant_tag.get("None"),
        layouts.variant_tag.get("Some"),
    ) else {
        return false;
    };
    let none_sym = if let Some(existing) = enum_tag_blob_cache.get(&none_tag) {
        existing.clone()
    } else {
        let name = format!("__kova_enum_tag_{}", none_tag);
        let mut blob = Vec::with_capacity(16);
        blob.extend_from_slice(&0i64.to_le_bytes());
        blob.extend_from_slice(&none_tag.to_le_bytes());
        data_blobs.push((name.clone(), blob));
        enum_tag_blob_cache.insert(none_tag, name.clone());
        name
    };
    extern_decls.insert(
        "kova_taut_list_pop_rec".to_string(),
        "extern fn @kova_taut_list_pop_rec(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
    );
    extern_decls.insert(
        "kova_taut_alloc_words".to_string(),
        "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
    );
    let _ = writeln!(
        body_out,
        "\nfn @{}(ptr<as0>) -> (ptr<as0>) cc(c) {{\n\
         entry(noalias ptr<as0> %p0):\n\
         \x20   %elem = call.ptr<as0> @kova_taut_list_pop_rec(%p0)\n\
         \x20   %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
         \x20   store %b, %elem, align 8\n\
         \x20   %ei = load.i64 %b, align 8\n\
         \x20   %z = const.i64 0\n\
         \x20   %isn = icmp.eq.i1 %ei, %z\n\
         \x20   br %isn, none_bb(), some_bb()\n\
         none_bb():\n\
         \x20   %etraw = sym_addr.ptr<as0> @{}\n\
         \x20   %c8 = const.i64 8\n\
         \x20   %nonep = ptr_add.ptr<as0> %etraw, %c8\n\
         \x20   ret %nonep\n\
         some_bb():\n\
         \x20   %nw = const.i64 2\n\
         \x20   %box = call.ptr<as0> @kova_taut_alloc_words(%nw)\n\
         \x20   %stag = const.i64 {}\n\
         \x20   store %box, %stag, align 8\n\
         \x20   %o8 = const.i64 8\n\
         \x20   %ep = ptr_add.ptr<as0> %box, %o8\n\
         \x20   store %ep, %elem, align 8\n\
         \x20   ret %box\n\
         }}",
        sig.kir_name, none_sym, some_tag
    );
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::driver::{find_kova_binary, map_target_to_kova, unique_temp_path};
    use crate::driver_bridge::KOVA_TAUT_RT_BRIDGE_EXT_C;
    use crate::ffi_bridge::try_compile_file_ex_in_process;
    use crate::kbc::encode_kir_text_to_kbc;
    use std::fs;
    use std::path::Path;
    use std::process::Command;

    #[test]
    fn kir_bridge_strictly_on_demand_and_transitive_resolution() {
        let mut decls: BTreeMap<String, String> = BTreeMap::new();
        decls.insert(
            "kova_taut_println_i64".into(),
            "extern fn @kova_taut_println_i64(i64) -> () cc(c)".into(),
        );
        let mut out = String::new();
        emit_needed_kir_bridge_helpers(&mut decls, &mut out);
        assert!(out.is_empty(), "unused bridge helpers must emit ZERO KIR");
        assert!(decls.contains_key("kova_taut_println_i64"));

        // Transitive dependency: `rc_inc_and_share_list_if_rec_shared` -> `mark_list_records_shared`
        decls.insert(
            "kova_taut_rc_inc_and_share_list_if_rec_shared".into(),
            "extern fn @kova_taut_rc_inc_and_share_list_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c)"
                .into(),
        );
        emit_needed_kir_bridge_helpers(&mut decls, &mut out);
        assert!(out.contains("fn @kova_taut_rc_inc_and_share_list_if_rec_shared("));
        assert!(out.contains("fn @kova_taut_mark_list_records_shared("));
        assert!(!decls.contains_key("kova_taut_rc_inc_and_share_list_if_rec_shared"));
        assert!(!decls.contains_key("kova_taut_mark_list_records_shared"));
        assert!(decls.contains_key("taut_rc_inc"));
    }

    #[test]
    fn kir_bridge_zero_overlap_with_c_and_all_helpers_compile_in_kova() {
        // 1. Assert ZERO duplicate symbol definitions between `KOVA_TAUT_RT_BRIDGE_EXT_C` and `kir_bridge`.
        for &name in ALL_KIR_BRIDGE_HELPERS {
            let def_needle = format!("{}(", name);
            assert!(
                !KOVA_TAUT_RT_BRIDGE_EXT_C.contains(&def_needle),
                "symbol `{}` is defined in BOTH C bridge and pure-KIR bridge!",
                name
            );
        }

        // 2. Materialize ALL migrated pure-KIR helpers into one module and verify KBC + Kova native compile!
        let mut decls: BTreeMap<String, String> = BTreeMap::new();
        for &name in ALL_KIR_BRIDGE_HELPERS {
            decls.insert(name.to_string(), format!("extern fn @{}() -> () cc(c)", name));
        }
        let mut body = String::new();
        emit_needed_kir_bridge_helpers(&mut decls, &mut body);
        // DEF-75: kir_bridge must NEVER emit unprefixed libc symbol declarations (`free`, `malloc`,
        // `calloc`, etc.) that could collide with user `extern "C" fn` signatures!
        for libc_sym in [
            "free", "malloc", "calloc", "realloc", "memcpy", "memmove", "memset", "memcmp",
            "strlen", "abort", "exit", "puts", "printf",
        ] {
            assert!(
                !decls.contains_key(libc_sym),
                "DEF-75: kir_bridge emitted unprefixed libc extern `@{}` (must use `kova_taut_*`/`taut_*` prefix)!",
                libc_sym
            );
        }
        for &name in ALL_KIR_BRIDGE_HELPERS {
            assert!(
                !decls.contains_key(name),
                "migrated helper `{}` remained in extern_decls!",
                name
            );
            assert!(
                body.contains(&format!("fn @{}(", name)),
                "migrated helper `{}` was not emitted into KIR!",
                name
            );
        }

        let mut kir = String::from("module \"all_kir_bridge\"\n");
        for d in decls.values() {
            kir.push_str(d);
            kir.push('\n');
        }
        kir.push_str(&body);

        let kbc = encode_kir_text_to_kbc(&kir).expect("all pure-KIR bridge helpers must encode to KBC");
        if let Ok(kova_bin) = find_kova_binary() {
            let wire = unique_temp_path("all_kir_bridge", "kbc");
            let obj = unique_temp_path("all_kir_bridge", "o");
            fs::write(&wire, &kbc).expect("write kbc");
            let target = map_target_to_kova(None, Path::new("all_kir_bridge")).expect("target");
            let res = match try_compile_file_ex_in_process(
                Some(&kova_bin),
                &wire,
                target.kova_name,
                "O2",
                false,
                None,
                &obj,
            ) {
                Some(r) => r.map(|_| ()),
                None => {
                    let out = Command::new(&kova_bin)
                        .args(["compile", wire.to_str().unwrap(), target.kova_name, obj.to_str().unwrap(), "-O2"])
                        .output()
                        .expect("run kova");
                    if out.status.success() {
                        Ok(())
                    } else {
                        Err(format!(
                            "{}\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        ))
                    }
                }
            };
            let _ = fs::remove_file(&wire);
            let _ = fs::remove_file(&obj);
            res.expect("Kova must verify and compile ALL 130+ pure-KIR bridge helpers cleanly!");
        }
    }
}
