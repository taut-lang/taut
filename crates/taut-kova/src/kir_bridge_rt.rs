//! On-Demand Pure-KIR Container, Closure, Dyn-Box & `taut_*` Thunk Bridge (`Wave 6C De-C`).
//! Split from `kir_bridge.rs` (`H15`) to keep each module focused and concise.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::kir_bridge::decl;

pub(crate) fn emit_one_rt_bridge_helper(
    name: &str,
    extern_decls: &mut BTreeMap<String, String>,
    out: &mut String,
) {
    match name {
        // =========================================================================
        // Group D: Container, Closure, Dyn Box, RC, Wave-5 Guards & Thin Thunks
        // =========================================================================
        "kova_taut_box_dyn" => {
            decl(
                extern_decls,
                "taut_rc_alloc",
                "extern fn @taut_rc_alloc(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_box_dyn(i64, i64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %data, i64 %vtid, i64 %is_rc):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %c7 = const.i64 7\n\
                     %c2 = const.i64 2\n\
                     %h = call.i64 @taut_rc_alloc(%c7, %c2)\n\
                     store %b, %h, align 8\n\
                     %o = load.ptr<as0> %b, align 8\n\
                     %z = const.i64 0\n\
                     %nz = icmp.ne.i1 %is_rc, %z\n\
                     br %nz, set_mask(), set_fields()\n\
                 set_mask():\n\
                     %c32 = const.i64 32\n\
                     %mp = ptr_add.ptr<as0> %o, %c32\n\
                     %c1 = const.i64 1\n\
                     store %mp, %c1, align 8\n\
                     jmp set_fields()\n\
                 set_fields():\n\
                     %c40 = const.i64 40\n\
                     %f0 = ptr_add.ptr<as0> %o, %c40\n\
                     store %f0, %data, align 8\n\
                     %c48 = const.i64 48\n\
                     %f1 = ptr_add.ptr<as0> %o, %c48\n\
                     store %f1, %vtid, align 8\n\
                     ret %o\n\
                 }\n",
            );
        }
        "kova_taut_closure_alloc" => {
            decl(
                extern_decls,
                "taut_rc_alloc",
                "extern fn @taut_rc_alloc(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_closure_alloc(i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %nw):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %c1 = const.i64 1\n\
                     %lt1 = icmp.slt.i1 %nw, %c1\n\
                     %n = select.i64 %lt1, %c1, %nw\n\
                     %c11 = const.i64 11\n\
                     %h = call.i64 @taut_rc_alloc(%c11, %n)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_closure_alloc_tagged" => {
            decl(
                extern_decls,
                "taut_rc_register_drop",
                "extern fn @taut_rc_register_drop(i64, i64, i64) -> () cc(c)",
            );
            decl(
                extern_decls,
                "taut_rc_alloc",
                "extern fn @taut_rc_alloc(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_closure_alloc_tagged(i64, i64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %tag, i64 %nw, i64 %drop_fn):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %z = const.i64 0\n\
                     call.void @taut_rc_register_drop(%tag, %drop_fn, %z)\n\
                     %c1 = const.i64 1\n\
                     %lt1 = icmp.slt.i1 %nw, %c1\n\
                     %n = select.i64 %lt1, %c1, %nw\n\
                     %h = call.i64 @taut_rc_alloc(%tag, %n)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     %c32 = const.i64 32\n\
                     %mp = ptr_add.ptr<as0> %p, %c32\n\
                     store %mp, %z, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_cell_alloc_tagged" => {
            decl(
                extern_decls,
                "taut_rc_register_drop",
                "extern fn @taut_rc_register_drop(i64, i64, i64) -> () cc(c)",
            );
            decl(
                extern_decls,
                "taut_rc_alloc",
                "extern fn @taut_rc_alloc(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_cell_alloc_tagged(i64, i64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %tag, i64 %drop_fn, i64 %init):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %z = const.i64 0\n\
                     call.void @taut_rc_register_drop(%tag, %drop_fn, %z)\n\
                     %c1 = const.i64 1\n\
                     %h = call.i64 @taut_rc_alloc(%tag, %c1)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     %c32 = const.i64 32\n\
                     %mp = ptr_add.ptr<as0> %p, %c32\n\
                     store %mp, %z, align 8\n\
                     %c40 = const.i64 40\n\
                     %fp = ptr_add.ptr<as0> %p, %c40\n\
                     store %fp, %init, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_cell_alloc" => {
            decl(
                extern_decls,
                "taut_rc_alloc",
                "extern fn @taut_rc_alloc(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_cell_alloc(i64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %is_rc, i64 %init):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %c24 = const.i64 24\n\
                     %c1 = const.i64 1\n\
                     %h = call.i64 @taut_rc_alloc(%c24, %c1)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     %c32 = const.i64 32\n\
                     %mp = ptr_add.ptr<as0> %p, %c32\n\
                     %z = const.i64 0\n\
                     %nz = icmp.ne.i1 %is_rc, %z\n\
                     %mask = select.i64 %nz, %c1, %z\n\
                     store %mp, %mask, align 8\n\
                     %c40 = const.i64 40\n\
                     %fp = ptr_add.ptr<as0> %p, %c40\n\
                     store %fp, %init, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_cell_set_val" => {
            decl(
                extern_decls,
                "taut_rc_dec",
                "extern fn @taut_rc_dec(i64) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_cell_set_val(ptr<as0>, i64) -> () cc(c) {\n\
                 entry(ptr<as0> %p, i64 %val):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), go()\n\
                 go():\n\
                     %c32 = const.i64 32\n\
                     %mp = ptr_add.ptr<as0> %p, %c32\n\
                     %m = load.i64 %mp, align 8\n\
                     %c40 = const.i64 40\n\
                     %fp = ptr_add.ptr<as0> %p, %c40\n\
                     %old = load.i64 %fp, align 8\n\
                     store %fp, %val, align 8\n\
                     %isrc = icmp.ne.i1 %m, %z\n\
                     br %isrc, chk_old(), done()\n\
                 chk_old():\n\
                     %nz = icmp.ne.i1 %old, %z\n\
                     br %nz, do_dec(), done()\n\
                 do_dec():\n\
                     call.void @taut_rc_dec(%old)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_closure_set" => {
            out.push_str(
                "\nfn @kova_taut_closure_set(ptr<as0>, i64, i64) -> () cc(c) {\n\
                 entry(ptr<as0> %p, i64 %idx, i64 %val):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, done(), chk()\n\
                 chk():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %len = load.i64 %lp, align 8\n\
                     %inb = icmp.ult.i1 %idx, %len\n\
                     br %inb, do_st(), done()\n\
                 do_st():\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %p, %c40\n\
                     %c3 = const.i64 3\n\
                     %off = shl.i64 %idx, %c3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     store %ep, %val, align 8\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_closure_get" => {
            out.push_str(
                "\nfn @kova_taut_closure_get(ptr<as0>, i64) -> (i64) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %idx):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, ret0(), chk()\n\
                 ret0():\n\
                     ret %z\n\
                 chk():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %len = load.i64 %lp, align 8\n\
                     %inb = icmp.ult.i1 %idx, %len\n\
                     br %inb, do_ld(), ret0()\n\
                 do_ld():\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %p, %c40\n\
                     %c3 = const.i64 3\n\
                     %off = shl.i64 %idx, %c3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %v = load.i64 %ep, align 8\n\
                     ret %v\n\
                 }\n",
            );
        }
        "kova_taut_chan_bounded" => {
            decl(
                extern_decls,
                "taut_chan_bounded",
                "extern fn @taut_chan_bounded(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_chan_bounded(i64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %cap, i64 %_rc):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %z = const.i64 0\n\
                     %h = call.i64 @taut_chan_bounded(%cap, %z)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_chan_new" => {
            decl(
                extern_decls,
                "taut_chan_new",
                "extern fn @taut_chan_new(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_chan_new(i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %_rc):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %z = const.i64 0\n\
                     %h = call.i64 @taut_chan_new(%z)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_list_new" => {
            decl(
                extern_decls,
                "taut_rc_alloc",
                "extern fn @taut_rc_alloc(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_list_new(i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %_cap):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %c4 = const.i64 4\n\
                     %z = const.i64 0\n\
                     %h = call.i64 @taut_rc_alloc(%c4, %z)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_list_new_rc" => {
            decl(
                extern_decls,
                "taut_rc_alloc",
                "extern fn @taut_rc_alloc(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_list_new_rc(i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %_cap):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %c4 = const.i64 4\n\
                     %z = const.i64 0\n\
                     %h = call.i64 @taut_rc_alloc(%c4, %z)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     %c32 = const.i64 32\n\
                     %mp = ptr_add.ptr<as0> %p, %c32\n\
                     %m1 = const.i64 -1\n\
                     store %mp, %m1, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_ensure_unique" => {
            decl(
                extern_decls,
                "taut_rc_ensure_unique",
                "extern fn @taut_rc_ensure_unique(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_ensure_unique(ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, ret_orig(), chk()\n\
                 chk():\n\
                     %rc = load.i64 %p, align 8\n\
                     %cu = const.i64 4294967297\n\
                     %c1 = const.i64 1\n\
                     %e1 = icmp.eq.i1 %rc, %cu\n\
                     %e2 = icmp.eq.i1 %rc, %c1\n\
                     %ok = or.i1 %e1, %e2\n\
                     br %ok, ret_orig(), slow()\n\
                 ret_orig():\n\
                     ret %p\n\
                 slow():\n\
                     %r = call.i64 @taut_rc_ensure_unique(%pi)\n\
                     store %b, %r, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_len" => {
            out.push_str(
                "\nfn @kova_taut_len(ptr<as0>) -> (i64) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, ret0(), ld()\n\
                 ret0():\n\
                     ret %z\n\
                 ld():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %ln = load.i64 %lp, align 8\n\
                     ret %ln\n\
                 }\n",
            );
        }
        "kova_taut_list_last_i64" => {
            out.push_str(
                "\nfn @kova_taut_list_last_i64(ptr<as0>) -> (i64) cc(c) {\n\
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
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %ln = load.i64 %lp, align 8\n\
                     %pos = icmp.sgt.i1 %ln, %z\n\
                     br %pos, ld(), ret0()\n\
                 ld():\n\
                     %c1 = const.i64 1\n\
                     %idx = sub.wrap.i64 %ln, %c1\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %p, %c40\n\
                     %c3 = const.i64 3\n\
                     %off = shl.i64 %idx, %c3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %v = load.i64 %ep, align 8\n\
                     ret %v\n\
                 }\n",
            );
        }
        "kova_taut_bytes_data_ptr" | "kova_taut_list_data_ptr" => {
            let _ = write!(
                out,
                "\nfn @{}(ptr<as0>) -> (ptr<as0>) cc(c) {{\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, retn(), retd()\n\
                 retn():\n\
                     ret %p\n\
                 retd():\n\
                     %c40 = const.i64 40\n\
                     %dp = ptr_add.ptr<as0> %p, %c40\n\
                     ret %dp\n\
                 }}\n",
                name
            );
        }
        "kova_taut_rc_inc" => {
            decl(
                extern_decls,
                "taut_rc_inc",
                "extern fn @taut_rc_inc(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_rc_inc(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %nz = icmp.ne.i1 %pi, %z\n\
                     br %nz, do_inc(), done()\n\
                 do_inc():\n\
                     %_ = call.i64 @taut_rc_inc(%pi)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rc_dec" => {
            decl(
                extern_decls,
                "taut_rc_dec",
                "extern fn @taut_rc_dec(i64) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_rc_dec(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %nz = icmp.ne.i1 %pi, %z\n\
                     br %nz, do_dec(), done()\n\
                 do_dec():\n\
                     call.void @taut_rc_dec(%pi)\n\
                     jmp done()\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_rc_freeze_immortal" => {
            decl(
                extern_decls,
                "taut_rc_freeze_immortal",
                "extern fn @taut_rc_freeze_immortal(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_rc_freeze_immortal(ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, retn(), do_fr()\n\
                 retn():\n\
                     ret %p\n\
                 do_fr():\n\
                     %r = call.i64 @taut_rc_freeze_immortal(%pi)\n\
                     store %b, %r, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_rc_is_immortal" => {
            decl(
                extern_decls,
                "taut_rc_is_immortal",
                "extern fn @taut_rc_is_immortal(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_rc_is_immortal(ptr<as0>) -> (i64) cc(c) {\n\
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
                     %r = call.i64 @taut_rc_is_immortal(%pi)\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_no_cow_enter" => {
            decl(
                extern_decls,
                "taut_no_cow_enter",
                "extern fn @taut_no_cow_enter(i64) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_no_cow_enter(ptr<as0>) -> () cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     call.void @taut_no_cow_enter(%pi)\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_no_cow_exit" => {
            decl(
                extern_decls,
                "taut_no_cow_exit",
                "extern fn @taut_no_cow_exit() -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_no_cow_exit() -> () cc(c) {\n\
                 entry():\n\
                     call.void @taut_no_cow_exit()\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_arena_enter" => {
            decl(
                extern_decls,
                "taut_arena_enter",
                "extern fn @taut_arena_enter() -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_arena_enter() -> (i64) cc(c) {\n\
                 entry():\n\
                     %r = call.i64 @taut_arena_enter()\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_arena_exit" => {
            decl(
                extern_decls,
                "taut_arena_exit",
                "extern fn @taut_arena_exit(i64) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_arena_exit(i64) -> () cc(c) {\n\
                 entry(i64 %m):\n\
                     call.void @taut_arena_exit(%m)\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_bytes_new" => {
            decl(
                extern_decls,
                "taut_bytes_new",
                "extern fn @taut_bytes_new(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_bytes_new() -> (ptr<as0>) cc(c) {\n\
                 entry():\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %z = const.i64 0\n\
                     %h = call.i64 @taut_bytes_new(%z)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_bytes_new_cap" | "kova_taut_flat_u8_list_new" => {
            emit_i64_to_ptr_thunk(out, extern_decls, name, "taut_bytes_new");
        }
        "kova_taut_int_to_text" => {
            emit_i64_to_ptr_thunk(out, extern_decls, name, "taut_int_to_text");
        }
        "kova_taut_bytes_filled" => {
            emit_2i64_to_ptr_thunk(out, extern_decls, name, "taut_bytes_filled");
        }
        "kova_taut_flat_u8_filled" => {
            decl(
                extern_decls,
                "taut_bytes_filled",
                "extern fn @taut_bytes_filled(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_flat_u8_filled(i64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %n, i64 %v):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %m = const.i64 255\n\
                     %vm = and.i64 %v, %m\n\
                     %h = call.i64 @taut_bytes_filled(%n, %vm)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_flat_u8_push" => {
            decl(
                extern_decls,
                "taut_bytes_push",
                "extern fn @taut_bytes_push(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_flat_u8_push(ptr<as0>, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %v):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %m = const.i64 255\n\
                     %vm = and.i64 %v, %m\n\
                     %h = call.i64 @taut_bytes_push(%pi, %vm)\n\
                     store %b, %h, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_bytes_clear" => {
            decl(
                extern_decls,
                "taut_bytes_clear",
                "extern fn @taut_bytes_clear(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_bytes_clear(ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, slow(), chk()\n\
                 chk():\n\
                     %rc = load.i64 %p, align 8\n\
                     %pos = icmp.sgt.i1 %rc, %z\n\
                     %m32 = const.i64 4294967295\n\
                     %low = and.i64 %rc, %m32\n\
                     %c1 = const.i64 1\n\
                     %is1 = icmp.eq.i1 %low, %c1\n\
                     %u = and.i1 %pos, %is1\n\
                     br %u, fast(), slow()\n\
                 fast():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     store %lp, %z, align 8\n\
                     ret %p\n\
                 slow():\n\
                     %h = call.i64 @taut_bytes_clear(%pi)\n\
                     store %b, %h, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_list_clear" => {
            decl(
                extern_decls,
                "kova_taut_bytes_clear",
                "extern fn @kova_taut_bytes_clear(ptr<as0>) -> (ptr<as0>) cc(c)",
            );
            decl(
                extern_decls,
                "taut_list_clear",
                "extern fn @taut_list_clear(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_list_clear(ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, ret_orig(), chk()\n\
                 ret_orig():\n\
                     ret %p\n\
                 chk():\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %p, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c10 = const.i64 10\n\
                     %isb = icmp.eq.i1 %tag, %c10\n\
                     br %isb, as_bytes(), as_list()\n\
                 as_bytes():\n\
                     %rb = call.ptr<as0> @kova_taut_bytes_clear(%p)\n\
                     ret %rb\n\
                 as_list():\n\
                     %h = call.i64 @taut_list_clear(%pi)\n\
                     store %b, %h, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_list_pop_shrink" => {
            decl(
                extern_decls,
                "taut_rc_ensure_unique",
                "extern fn @taut_rc_ensure_unique(i64) -> (i64) cc(c)",
            );
            decl(
                extern_decls,
                "taut_list_pop_shrink",
                "extern fn @taut_list_pop_shrink(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_list_pop_shrink(ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, retn(), chk()\n\
                 retn():\n\
                     ret %p\n\
                 chk():\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %p, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c10 = const.i64 10\n\
                     %isb = icmp.eq.i1 %tag, %c10\n\
                     br %isb, as_bytes(), as_list()\n\
                 as_bytes():\n\
                     %u = call.i64 @taut_rc_ensure_unique(%pi)\n\
                     store %b, %u, align 8\n\
                     %up = load.ptr<as0> %b, align 8\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %up, %c16\n\
                     %ln = load.i64 %lp, align 8\n\
                     %pos = icmp.sgt.i1 %ln, %z\n\
                     br %pos, dec_len(), ret_up()\n\
                 dec_len():\n\
                     %c1 = const.i64 1\n\
                     %nln = sub.wrap.i64 %ln, %c1\n\
                     store %lp, %nln, align 8\n\
                     jmp ret_up()\n\
                 ret_up():\n\
                     ret %up\n\
                 as_list():\n\
                     %h = call.i64 @taut_list_pop_shrink(%pi)\n\
                     store %b, %h, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_bytes_push_u16_le" => {
            emit_ptr_i64_to_ptr_thunk(out, extern_decls, name, "taut_bytes_push_u16_le");
        }
        "kova_taut_bytes_push_u32_le" => {
            emit_ptr_i64_to_ptr_thunk(out, extern_decls, name, "taut_bytes_push_u32_le");
        }
        "kova_taut_bytes_push_u64_le" => {
            emit_ptr_i64_to_ptr_thunk(out, extern_decls, name, "taut_bytes_push_u64_le");
        }
        "kova_taut_bytes_write_u16_le" => {
            emit_ptr_2i64_to_ptr_thunk(out, extern_decls, name, "taut_bytes_write_u16_le");
        }
        "kova_taut_bytes_write_u32_le" => {
            emit_ptr_2i64_to_ptr_thunk(out, extern_decls, name, "taut_bytes_write_u32_le");
        }
        "kova_taut_bytes_write_u64_le" => {
            emit_ptr_2i64_to_ptr_thunk(out, extern_decls, name, "taut_bytes_write_u64_le");
        }
        "kova_taut_bytes_read_u16_le" => {
            emit_ptr_i64_to_i64_thunk(out, extern_decls, name, "taut_bytes_read_u16_le");
        }
        "kova_taut_bytes_read_u32_le" => {
            out.push_str(
                "\nfn @kova_taut_bytes_read_u32_le(ptr<as0>, i64) -> (i64) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %off):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, ret0(), chk()\n\
                 ret0():\n\
                     ret %z\n\
                 chk():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %len = load.i64 %lp, align 8\n\
                     %neg = icmp.slt.i1 %off, %z\n\
                     %c4 = const.i64 4\n\
                     %end = add.wrap.i64 %off, %c4\n\
                     %over = icmp.ugt.i1 %end, %len\n\
                     %bad = or.i1 %neg, %over\n\
                     br %bad, ret0(), ld()\n\
                 ld():\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %p, %c40\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %raw = load.i32 %ep, align 1\n\
                     %r = zext.i64 %raw\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_bytes_read_u64_le" => {
            emit_ptr_i64_to_i64_thunk(out, extern_decls, name, "taut_bytes_read_u64_le");
        }
        "kova_taut_text_new" => {
            emit_ptr_i64_to_ptr_thunk(out, extern_decls, name, "taut_text_new");
        }
        "kova_taut_text_concat" => {
            emit_2ptr_to_ptr_thunk(out, extern_decls, name, "taut_str_concat");
        }
        "kova_taut_bytes_to_text" => {
            decl(
                extern_decls,
                "taut_text_new",
                "extern fn @taut_text_new(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_bytes_to_text(ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, empty(), nonnull()\n\
                 empty():\n\
                     %he = call.i64 @taut_text_new(%z, %z)\n\
                     store %b, %he, align 8\n\
                     %pe = load.ptr<as0> %b, align 8\n\
                     ret %pe\n\
                 nonnull():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %ln = load.i64 %lp, align 8\n\
                     %c40 = const.i64 40\n\
                     %dp = ptr_add.ptr<as0> %p, %c40\n\
                     store %b, %dp, align 8\n\
                     %di = load.i64 %b, align 8\n\
                     %h = call.i64 @taut_text_new(%di, %ln)\n\
                     store %b, %h, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_byte_to_text" => {
            decl(
                extern_decls,
                "taut_text_new",
                "extern fn @taut_text_new(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_byte_to_text(i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %ch):\n\
                     %cbuf = stack_slot.ptr<as0> 8, align 8\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %c8 = trunc.i8 %ch\n\
                     store %cbuf, %c8, align 1\n\
                     store %b, %cbuf, align 8\n\
                     %ci = load.i64 %b, align 8\n\
                     %c1 = const.i64 1\n\
                     %h = call.i64 @taut_text_new(%ci, %c1)\n\
                     store %b, %h, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_ptr_eq" => {
            decl(
                extern_decls,
                "taut_text_eq",
                "extern fn @taut_text_eq(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_ptr_eq(ptr<as0>, ptr<as0>) -> (i64) cc(c) {\n\
                 entry(ptr<as0> %a, ptr<as0> %b):\n\
                     %s = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %s, %a, align 8\n\
                     %ua = load.i64 %s, align 8\n\
                     store %s, %b, align 8\n\
                     %ub = load.i64 %s, align 8\n\
                     %same = icmp.eq.i1 %ua, %ub\n\
                     br %same, ret1(), chk_ptr()\n\
                 ret1():\n\
                     %c1 = const.i64 1\n\
                     ret %c1\n\
                 ret0():\n\
                     %z = const.i64 0\n\
                     ret %z\n\
                 chk_ptr():\n\
                     %minp = const.i64 65536\n\
                     %la = icmp.ult.i1 %ua, %minp\n\
                     %lb = icmp.ult.i1 %ub, %minp\n\
                     %uo = or.i64 %ua, %ub\n\
                     %c7 = const.i64 7\n\
                     %al = and.i64 %uo, %c7\n\
                     %z0 = const.i64 0\n\
                     %unal = icmp.ne.i1 %al, %z0\n\
                     %b1 = or.i1 %la, %lb\n\
                     %bad = or.i1 %b1, %unal\n\
                     br %bad, ret0(), chk_tags()\n\
                 chk_tags():\n\
                     %c8 = const.i64 8\n\
                     %ta_p = ptr_add.ptr<as0> %a, %c8\n\
                     %tb_p = ptr_add.ptr<as0> %b, %c8\n\
                     %ta = load.i64 %ta_p, align 8\n\
                     %tb = load.i64 %tb_p, align 8\n\
                     %c5 = const.i64 5\n\
                     %e5a = icmp.eq.i1 %ta, %c5\n\
                     %e5b = icmp.eq.i1 %tb, %c5\n\
                     %both5 = and.i1 %e5a, %e5b\n\
                     br %both5, cmp_txt(), ret0()\n\
                 cmp_txt():\n\
                     %r = call.i64 @taut_text_eq(%ua, %ub)\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_text_cmp" => {
            decl(
                extern_decls,
                "taut_text_cmp",
                "extern fn @taut_text_cmp(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_text_cmp(ptr<as0>, ptr<as0>) -> (i64) cc(c) {\n\
                 entry(ptr<as0> %a, ptr<as0> %b):\n\
                     %s = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %s, %a, align 8\n\
                     %ua = load.i64 %s, align 8\n\
                     store %s, %b, align 8\n\
                     %ub = load.i64 %s, align 8\n\
                     %r = call.i64 @taut_text_cmp(%ua, %ub)\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_ptr_cmp" => {
            decl(
                extern_decls,
                "taut_text_cmp",
                "extern fn @taut_text_cmp(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_ptr_cmp(ptr<as0>, ptr<as0>) -> (i64) cc(c) {\n\
                 entry(ptr<as0> %a, ptr<as0> %b):\n\
                     %s = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %s, %a, align 8\n\
                     %ua = load.i64 %s, align 8\n\
                     store %s, %b, align 8\n\
                     %ub = load.i64 %s, align 8\n\
                     %same = icmp.eq.i1 %ua, %ub\n\
                     br %same, ret0(), chk_ptr()\n\
                 ret0():\n\
                     %z = const.i64 0\n\
                     ret %z\n\
                 retm1():\n\
                     %m1 = const.i64 -1\n\
                     ret %m1\n\
                 ret1():\n\
                     %p1 = const.i64 1\n\
                     ret %p1\n\
                 cmp_addr():\n\
                     %lt = icmp.slt.i1 %ua, %ub\n\
                     br %lt, retm1(), ret1()\n\
                 chk_ptr():\n\
                     %minp = const.i64 65536\n\
                     %la = icmp.ult.i1 %ua, %minp\n\
                     %lb = icmp.ult.i1 %ub, %minp\n\
                     %uo = or.i64 %ua, %ub\n\
                     %c7 = const.i64 7\n\
                     %al = and.i64 %uo, %c7\n\
                     %z0 = const.i64 0\n\
                     %unal = icmp.ne.i1 %al, %z0\n\
                     %b1 = or.i1 %la, %lb\n\
                     %bad = or.i1 %b1, %unal\n\
                     br %bad, cmp_addr(), chk_tags()\n\
                 chk_tags():\n\
                     %c8 = const.i64 8\n\
                     %ta_p = ptr_add.ptr<as0> %a, %c8\n\
                     %tb_p = ptr_add.ptr<as0> %b, %c8\n\
                     %ta = load.i64 %ta_p, align 8\n\
                     %tb = load.i64 %tb_p, align 8\n\
                     %c5 = const.i64 5\n\
                     %e5a = icmp.eq.i1 %ta, %c5\n\
                     %e5b = icmp.eq.i1 %tb, %c5\n\
                     %both5 = and.i1 %e5a, %e5b\n\
                     br %both5, cmp_txt(), cmp_addr()\n\
                 cmp_txt():\n\
                     %r = call.i64 @taut_text_cmp(%ua, %ub)\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_list_filled_i64" => {
            decl(
                extern_decls,
                "taut_list_filled",
                "extern fn @taut_list_filled(i64, i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_list_filled_i64(i64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %len, i64 %val):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %z = const.i64 0\n\
                     %h = call.i64 @taut_list_filled(%len, %val, %z)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_list_filled_ptr" => {
            decl(
                extern_decls,
                "taut_list_filled",
                "extern fn @taut_list_filled(i64, i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_list_filled_ptr(i64, ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %len, ptr<as0> %val):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %val, align 8\n\
                     %vi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %h = call.i64 @taut_list_filled(%len, %vi, %z)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_list_filled_ptr_rc" => {
            decl(
                extern_decls,
                "taut_list_filled",
                "extern fn @taut_list_filled(i64, i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_list_filled_ptr_rc(i64, ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %len, ptr<as0> %val):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %val, align 8\n\
                     %vi = load.i64 %b, align 8\n\
                     %c1 = const.i64 1\n\
                     %h = call.i64 @taut_list_filled(%len, %vi, %c1)\n\
                     store %b, %h, align 8\n\
                     %p = load.ptr<as0> %b, align 8\n\
                     ret %p\n\
                 }\n",
            );
        }
        "kova_taut_rc_inc_n" => {
            decl(
                extern_decls,
                "taut_rc_inc",
                "extern fn @taut_rc_inc(i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_rc_inc_n(ptr<as0>, i64) -> () cc(c) {\n\
                 entry(ptr<as0> %p, i64 %n):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %c1 = const.i64 1\n\
                     %nn = icmp.ne.i1 %pi, %z\n\
                     br %nn, loop(%z), done()\n\
                 loop(i64 %i):\n\
                     %lt = icmp.slt.i1 %i, %n\n\
                     br %lt, body(), done()\n\
                 body():\n\
                     %_ = call.i64 @taut_rc_inc(%pi)\n\
                     %ni = add.nsw.i64 %i, %c1\n\
                     jmp loop(%ni)\n\
                 done():\n\
                     ret\n\
                 }\n",
            );
        }
        "kova_taut_push_i64" => {
            decl(
                extern_decls,
                "taut_bytes_push",
                "extern fn @taut_bytes_push(i64, i64) -> (i64) cc(c)",
            );
            decl(
                extern_decls,
                "taut_list_push",
                "extern fn @taut_list_push(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %v):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, as_list(), chk()\n\
                 chk():\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %p, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c10 = const.i64 10\n\
                     %isb = icmp.eq.i1 %tag, %c10\n\
                     br %isb, as_bytes(), as_list()\n\
                 as_bytes():\n\
                     %hb = call.i64 @taut_bytes_push(%pi, %v)\n\
                     store %b, %hb, align 8\n\
                     %pb = load.ptr<as0> %b, align 8\n\
                     ret %pb\n\
                 as_list():\n\
                     %hl = call.i64 @taut_list_push(%pi, %v)\n\
                     store %b, %hl, align 8\n\
                     %pl = load.ptr<as0> %b, align 8\n\
                     ret %pl\n\
                 }\n",
            );
        }
        "kova_taut_push_ptr" => {
            emit_2ptr_to_ptr_thunk(out, extern_decls, name, "taut_list_push");
        }
        "kova_taut_push_f64" => {
            decl(
                extern_decls,
                "taut_list_push",
                "extern fn @taut_list_push(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_push_f64(ptr<as0>, f64) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p, f64 %v):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %bits = bitcast.i64 %v\n\
                     %h = call.i64 @taut_list_push(%pi, %bits)\n\
                     store %b, %h, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_flat_i32_list_new" => emit_flat_scalar_list_new(out, extern_decls, name, 4),
        "kova_taut_flat_i16_list_new" => emit_flat_scalar_list_new(out, extern_decls, name, 2),
        "kova_taut_flat_i32_filled" => emit_flat_scalar_filled(out, extern_decls, name, 4, "i32"),
        "kova_taut_flat_i16_filled" => emit_flat_scalar_filled(out, extern_decls, name, 2, "i16"),
        "kova_taut_flat_i32_push" => emit_flat_scalar_push(out, extern_decls, name, 4, "i32"),
        "kova_taut_flat_i16_push" => emit_flat_scalar_push(out, extern_decls, name, 2, "i16"),
        "kova_taut_flat_i32_set" => emit_flat_scalar_set(out, extern_decls, name, 2, "i32", 4),
        "kova_taut_flat_i16_set" => emit_flat_scalar_set(out, extern_decls, name, 1, "i16", 2),
        "kova_taut_flat_u8_set" => emit_flat_scalar_set(out, extern_decls, name, 0, "i8", 1),
        "kova_taut_flat_pod_list_new" => {
            decl(
                extern_decls,
                "taut_rc_alloc_raw_abi",
                "extern fn @taut_rc_alloc_raw_abi(i64, i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_flat_pod_list_new(i64) -> (ptr<as0>) cc(c) {\n\
                 entry(i64 %nw):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %c1 = const.i64 1\n\
                     %lt1 = icmp.slt.i1 %nw, %c1\n\
                     %n = select.i64 %lt1, %c1, %nw\n\
                     %c3 = const.i64 3\n\
                     %eb = shl.i64 %n, %c3\n\
                     %tag = const.i64 21\n\
                     %z = const.i64 0\n\
                     %h = call.i64 @taut_rc_alloc_raw_abi(%tag, %z, %z)\n\
                     store %b, %h, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     %c40 = const.i64 40\n\
                     %sp = ptr_add.ptr<as0> %rp, %c40\n\
                     store %sp, %eb, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_flat_pod_push" => {
            decl(
                extern_decls,
                "taut_flat_pod_list_push",
                "extern fn @taut_flat_pod_list_push(i64, i64, ptr<as0>) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_flat_pod_push(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %eb, ptr<as0> %vp):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %h = call.i64 @taut_flat_pod_list_push(%pi, %eb, %vp)\n\
                     store %b, %h, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_index_get_i64" => {
            decl(
                extern_decls,
                "taut_bytes_get",
                "extern fn @taut_bytes_get(i64, i64) -> (i64) cc(c)",
            );
            decl(
                extern_decls,
                "taut_byte_at",
                "extern fn @taut_byte_at(i64, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_index_get_i64(ptr<as0>, i64) -> (i64) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %idx):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, ret0(), chk_tag()\n\
                 ret0():\n\
                     ret %z\n\
                 chk_tag():\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %p, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c10 = const.i64 10\n\
                     %is10 = icmp.eq.i1 %tag, %c10\n\
                     br %is10, as_bytes(), chk_txt()\n\
                 as_bytes():\n\
                     %rb = call.i64 @taut_bytes_get(%pi, %idx)\n\
                     ret %rb\n\
                 chk_txt():\n\
                     %c5 = const.i64 5\n\
                     %is5 = icmp.eq.i1 %tag, %c5\n\
                     br %is5, as_txt(), chk_oob()\n\
                 as_txt():\n\
                     %rt = call.i64 @taut_byte_at(%pi, %idx)\n\
                     ret %rt\n\
                 chk_oob():\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %p, %c16\n\
                     %len = load.i64 %lp, align 8\n\
                     %oob = icmp.uge.i1 %idx, %len\n\
                     br.cold %oob, do_trap(), do_ld()\n\
                 do_trap():\n\
                     trap 2\n\
                 do_ld():\n\
                     %c40 = const.i64 40\n\
                     %data = ptr_add.ptr<as0> %p, %c40\n\
                     %c3 = const.i64 3\n\
                     %off = shl.i64 %idx, %c3\n\
                     %ep = ptr_add.ptr<as0> %data, %off\n\
                     %v = load.i64 %ep, align 8\n\
                     ret %v\n\
                 }\n",
            );
        }
        "kova_taut_index_get_ptr" => {
            decl(
                extern_decls,
                "kova_taut_index_get_i64",
                "extern fn @kova_taut_index_get_i64(ptr<as0>, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_index_get_ptr(ptr<as0>, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %idx):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     %r = call.i64 @kova_taut_index_get_i64(%p, %idx)\n\
                     store %b, %r, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }\n",
            );
        }
        "kova_taut_index_get_f64" => {
            decl(
                extern_decls,
                "kova_taut_index_get_i64",
                "extern fn @kova_taut_index_get_i64(ptr<as0>, i64) -> (i64) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_index_get_f64(ptr<as0>, i64) -> (f64) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %idx):\n\
                     %r = call.i64 @kova_taut_index_get_i64(%p, %idx)\n\
                     %d = bitcast.f64 %r\n\
                     ret %d\n\
                 }\n",
            );
        }
        "kova_taut_index_set_i64" => {
            decl(
                extern_decls,
                "taut_bytes_set",
                "extern fn @taut_bytes_set(i64, i64, i64) -> (i64) cc(c)",
            );
            decl(
                extern_decls,
                "taut_rc_ensure_unique",
                "extern fn @taut_rc_ensure_unique(i64) -> (i64) cc(c)",
            );
            decl(
                extern_decls,
                "taut_rc_set_field",
                "extern fn @taut_rc_set_field(i64, i64, i64) -> () cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %idx, i64 %val):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %p, align 8\n\
                     %pi = load.i64 %b, align 8\n\
                     %z = const.i64 0\n\
                     %isn = icmp.eq.i1 %pi, %z\n\
                     br %isn, ret_orig(), chk_tag()\n\
                 ret_orig():\n\
                     ret %p\n\
                 chk_tag():\n\
                     %c8 = const.i64 8\n\
                     %tp = ptr_add.ptr<as0> %p, %c8\n\
                     %tag = load.i64 %tp, align 8\n\
                     %c10 = const.i64 10\n\
                     %is10 = icmp.eq.i1 %tag, %c10\n\
                     br %is10, as_bytes(), as_list()\n\
                 as_bytes():\n\
                     %hb = call.i64 @taut_bytes_set(%pi, %idx, %val)\n\
                     store %b, %hb, align 8\n\
                     %pb = load.ptr<as0> %b, align 8\n\
                     ret %pb\n\
                 as_list():\n\
                     %u = call.i64 @taut_rc_ensure_unique(%pi)\n\
                     store %b, %u, align 8\n\
                     %up = load.ptr<as0> %b, align 8\n\
                     %c16 = const.i64 16\n\
                     %lp = ptr_add.ptr<as0> %up, %c16\n\
                     %len = load.i64 %lp, align 8\n\
                     %oob = icmp.uge.i1 %idx, %len\n\
                     br.cold %oob, do_trap(), do_st()\n\
                 do_trap():\n\
                     trap 2\n\
                 do_st():\n\
                     call.void @taut_rc_set_field(%u, %idx, %val)\n\
                     ret %up\n\
                 }\n",
            );
        }
        "kova_taut_index_set_ptr" => {
            decl(
                extern_decls,
                "kova_taut_index_set_i64",
                "extern fn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_index_set_ptr(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %idx, ptr<as0> %val):\n\
                     %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
                     store %b, %val, align 8\n\
                     %vi = load.i64 %b, align 8\n\
                     %r = call.ptr<as0> @kova_taut_index_set_i64(%p, %idx, %vi)\n\
                     ret %r\n\
                 }\n",
            );
        }
        "kova_taut_index_set_f64" => {
            decl(
                extern_decls,
                "kova_taut_index_set_i64",
                "extern fn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)",
            );
            out.push_str(
                "\nfn @kova_taut_index_set_f64(ptr<as0>, i64, f64) -> (ptr<as0>) cc(c) {\n\
                 entry(ptr<as0> %p, i64 %idx, f64 %val):\n\
                     %bits = bitcast.i64 %val\n\
                     %r = call.ptr<as0> @kova_taut_index_set_i64(%p, %idx, %bits)\n\
                     ret %r\n\
                 }\n",
            );
        }
        _ => {}
    }
}

// =========================================================================
// Parameterized Emitter Helpers
// =========================================================================
// =========================================================================

fn emit_i64_to_ptr_thunk(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    c_sym: &str,
) {
    decl(
        extern_decls,
        c_sym,
        &format!("extern fn @{}(i64) -> (i64) cc(c)", c_sym),
    );
    let _ = write!(
        out,
        "\nfn @{}(i64) -> (ptr<as0>) cc(c) {{\n\
         entry(i64 %a0):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             %h = call.i64 @{}(%a0)\n\
             store %b, %h, align 8\n\
             %p = load.ptr<as0> %b, align 8\n\
             ret %p\n\
         }}\n",
        name, c_sym
    );
}

fn emit_2i64_to_ptr_thunk(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    c_sym: &str,
) {
    decl(
        extern_decls,
        c_sym,
        &format!("extern fn @{}(i64, i64) -> (i64) cc(c)", c_sym),
    );
    let _ = write!(
        out,
        "\nfn @{}(i64, i64) -> (ptr<as0>) cc(c) {{\n\
         entry(i64 %a0, i64 %a1):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             %h = call.i64 @{}(%a0, %a1)\n\
             store %b, %h, align 8\n\
             %p = load.ptr<as0> %b, align 8\n\
             ret %p\n\
         }}\n",
        name, c_sym
    );
}

fn emit_ptr_i64_to_ptr_thunk(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    c_sym: &str,
) {
    decl(
        extern_decls,
        c_sym,
        &format!("extern fn @{}(i64, i64) -> (i64) cc(c)", c_sym),
    );
    let _ = write!(
        out,
        "\nfn @{}(ptr<as0>, i64) -> (ptr<as0>) cc(c) {{\n\
         entry(ptr<as0> %p, i64 %a1):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             store %b, %p, align 8\n\
             %pi = load.i64 %b, align 8\n\
             %h = call.i64 @{}(%pi, %a1)\n\
             store %b, %h, align 8\n\
             %rp = load.ptr<as0> %b, align 8\n\
             ret %rp\n\
         }}\n",
        name, c_sym
    );
}

fn emit_ptr_i64_to_i64_thunk(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    c_sym: &str,
) {
    decl(
        extern_decls,
        c_sym,
        &format!("extern fn @{}(i64, i64) -> (i64) cc(c)", c_sym),
    );
    let _ = write!(
        out,
        "\nfn @{}(ptr<as0>, i64) -> (i64) cc(c) {{\n\
         entry(ptr<as0> %p, i64 %a1):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             store %b, %p, align 8\n\
             %pi = load.i64 %b, align 8\n\
             %r = call.i64 @{}(%pi, %a1)\n\
             ret %r\n\
         }}\n",
        name, c_sym
    );
}

fn emit_ptr_2i64_to_ptr_thunk(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    c_sym: &str,
) {
    decl(
        extern_decls,
        c_sym,
        &format!("extern fn @{}(i64, i64, i64) -> (i64) cc(c)", c_sym),
    );
    let _ = write!(
        out,
        "\nfn @{}(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c) {{\n\
         entry(ptr<as0> %p, i64 %a1, i64 %a2):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             store %b, %p, align 8\n\
             %pi = load.i64 %b, align 8\n\
             %h = call.i64 @{}(%pi, %a1, %a2)\n\
             store %b, %h, align 8\n\
             %rp = load.ptr<as0> %b, align 8\n\
             ret %rp\n\
         }}\n",
        name, c_sym
    );
}

fn emit_2ptr_to_ptr_thunk(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    c_sym: &str,
) {
    decl(
        extern_decls,
        c_sym,
        &format!("extern fn @{}(i64, i64) -> (i64) cc(c)", c_sym),
    );
    let _ = write!(
        out,
        "\nfn @{}(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c) {{\n\
         entry(ptr<as0> %p0, ptr<as0> %p1):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             store %b, %p0, align 8\n\
             %i0 = load.i64 %b, align 8\n\
             store %b, %p1, align 8\n\
             %i1 = load.i64 %b, align 8\n\
             %h = call.i64 @{}(%i0, %i1)\n\
             store %b, %h, align 8\n\
             %rp = load.ptr<as0> %b, align 8\n\
             ret %rp\n\
         }}\n",
        name, c_sym
    );
}

fn emit_flat_scalar_list_new(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    elem_bytes: usize,
) {
    let tag: i64 = match elem_bytes {
        2 => 20,
        4 => 19,
        16 => 17,
        _ => 18,
    };
    decl(
        extern_decls,
        "taut_rc_alloc_raw_abi",
        "extern fn @taut_rc_alloc_raw_abi(i64, i64, i64) -> (i64) cc(c)",
    );
    let _ = write!(
        out,
        "\nfn @{}(i64) -> (ptr<as0>) cc(c) {{\n\
         entry(i64 %_cap):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             %tag = const.i64 {}\n\
             %z = const.i64 0\n\
             %h = call.i64 @taut_rc_alloc_raw_abi(%tag, %z, %z)\n\
             store %b, %h, align 8\n\
             %rp = load.ptr<as0> %b, align 8\n\
             ret %rp\n\
         }}\n",
        name, tag
    );
}

fn emit_flat_scalar_filled(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    elem_bytes: usize,
    narrow_ty: &str,
) {
    decl(
        extern_decls,
        "taut_flat_list_filled",
        "extern fn @taut_flat_list_filled(i64, i64, ptr<as0>) -> (i64) cc(c)",
    );
    let _ = write!(
        out,
        "\nfn @{}(i64, i64) -> (ptr<as0>) cc(c) {{\n\
         entry(i64 %len, i64 %val):\n\
             %vslot = stack_slot.ptr<as0> 8, align 8\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             %nv = trunc.{} %val\n\
             store %vslot, %nv, align {}\n\
             %eb = const.i64 {}\n\
             %h = call.i64 @taut_flat_list_filled(%len, %eb, %vslot)\n\
             store %b, %h, align 8\n\
             %rp = load.ptr<as0> %b, align 8\n\
             ret %rp\n\
         }}\n",
        name, narrow_ty, elem_bytes, elem_bytes
    );
}

fn emit_flat_scalar_push(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    elem_bytes: usize,
    narrow_ty: &str,
) {
    decl(
        extern_decls,
        "taut_flat_list_push",
        "extern fn @taut_flat_list_push(i64, i64, ptr<as0>) -> (i64) cc(c)",
    );
    let _ = write!(
        out,
        "\nfn @{}(ptr<as0>, i64) -> (ptr<as0>) cc(c) {{\n\
         entry(ptr<as0> %p, i64 %val):\n\
             %vslot = stack_slot.ptr<as0> 8, align 8\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             store %b, %p, align 8\n\
             %pi = load.i64 %b, align 8\n\
             %nv = trunc.{} %val\n\
             store %vslot, %nv, align {}\n\
             %eb = const.i64 {}\n\
             %h = call.i64 @taut_flat_list_push(%pi, %eb, %vslot)\n\
             store %b, %h, align 8\n\
             %rp = load.ptr<as0> %b, align 8\n\
             ret %rp\n\
         }}\n",
        name, narrow_ty, elem_bytes, elem_bytes
    );
}

fn emit_flat_scalar_set(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    idx_shift: usize,
    narrow_ty: &str,
    align: usize,
) {
    decl(
        extern_decls,
        "taut_rc_ensure_unique",
        "extern fn @taut_rc_ensure_unique(i64) -> (i64) cc(c)",
    );
    let _ = write!(
        out,
        "\nfn @{}(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c) {{\n\
         entry(ptr<as0> %p, i64 %idx, i64 %val):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             store %b, %p, align 8\n\
             %pi = load.i64 %b, align 8\n\
             %z = const.i64 0\n\
             %isn = icmp.eq.i1 %pi, %z\n\
             br %isn, ret_orig(), do_uniq()\n\
         ret_orig():\n\
             ret %p\n\
         do_uniq():\n\
             %u = call.i64 @taut_rc_ensure_unique(%pi)\n\
             store %b, %u, align 8\n\
             %up = load.ptr<as0> %b, align 8\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %up, %c16\n\
             %len = load.i64 %lp, align 8\n\
             %oob = icmp.uge.i1 %idx, %len\n\
             br.cold %oob, do_trap(), do_st()\n\
         do_trap():\n\
             trap 2\n\
         do_st():\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %up, %c40\n",
        name
    );
    if idx_shift > 0 {
        let _ = writeln!(out, "    %sh = const.i64 {}", idx_shift);
        out.push_str("    %off = shl.i64 %idx, %sh\n");
        out.push_str("    %ep = ptr_add.ptr<as0> %data, %off\n");
    } else {
        out.push_str("    %ep = ptr_add.ptr<as0> %data, %idx\n");
    }
    let _ = write!(
        out,
        "    %nv = trunc.{} %val\n\
             store %ep, %nv, align {}\n\
             ret %up\n\
         }}\n",
        narrow_ty, align
    );
}

