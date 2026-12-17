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
    if let Some(spec) = THUNK_SPECS.iter().find(|s| s.name == name) {
        emit_c_thunk(out, extern_decls, spec);
        return;
    }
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
            emit_null_guarded_ptr_thunk(out, extern_decls, name, "taut_rc_inc", NullGuardRet::VoidIgnoreI64);
        }
        "kova_taut_rc_dec" => {
            emit_null_guarded_ptr_thunk(out, extern_decls, name, "taut_rc_dec", NullGuardRet::VoidCall);
        }
        "kova_taut_rc_freeze_immortal" => {
            emit_null_guarded_ptr_thunk(out, extern_decls, name, "taut_rc_freeze_immortal", NullGuardRet::I64ToPtrOrOrig);
        }
        "kova_taut_rc_is_immortal" => {
            emit_null_guarded_ptr_thunk(out, extern_decls, name, "taut_rc_is_immortal", NullGuardRet::I64OrZero);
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
        _ => {}
    }
}

// =========================================================================
// Table-Driven Thin KIR -> C Runtime Thunk Emitter
// =========================================================================

#[derive(Clone, Copy)]
enum ThunkParam {
    I64,
    Ptr,
    F64,
}

impl ThunkParam {
    const fn kir_ty(self) -> &'static str {
        match self {
            Self::I64 => "i64",
            Self::Ptr => "ptr<as0>",
            Self::F64 => "f64",
        }
    }
}

#[derive(Clone, Copy)]
enum CallArg {
    Param(usize),
    PtrToI64(usize),
    F64ToI64(usize),
    ParamMaskU8(usize),
    ConstI64(i64),
}

#[derive(Clone, Copy)]
enum ThunkRet {
    Void,
    I64,
    I64ToPtr,
    I64ToF64,
    Ptr,
}

struct ThunkSpec {
    name: &'static str,
    params: &'static [ThunkParam],
    c_sym: &'static str,
    c_args: &'static [CallArg],
    ret: ThunkRet,
}

const THUNK_SPECS: &[ThunkSpec] = &[
    // Channels & lists
    ThunkSpec { name: "kova_taut_chan_bounded", params: &[ThunkParam::I64, ThunkParam::I64], c_sym: "taut_chan_bounded", c_args: &[CallArg::Param(0), CallArg::ConstI64(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_chan_new", params: &[ThunkParam::I64], c_sym: "taut_chan_new", c_args: &[CallArg::ConstI64(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_list_new", params: &[ThunkParam::I64], c_sym: "taut_rc_alloc", c_args: &[CallArg::ConstI64(4), CallArg::ConstI64(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_list_filled_i64", params: &[ThunkParam::I64, ThunkParam::I64], c_sym: "taut_list_filled", c_args: &[CallArg::Param(0), CallArg::Param(1), CallArg::ConstI64(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_list_filled_ptr", params: &[ThunkParam::I64, ThunkParam::Ptr], c_sym: "taut_list_filled", c_args: &[CallArg::Param(0), CallArg::PtrToI64(1), CallArg::ConstI64(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_list_filled_ptr_rc", params: &[ThunkParam::I64, ThunkParam::Ptr], c_sym: "taut_list_filled", c_args: &[CallArg::Param(0), CallArg::PtrToI64(1), CallArg::ConstI64(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_push_ptr", params: &[ThunkParam::Ptr, ThunkParam::Ptr], c_sym: "taut_list_push", c_args: &[CallArg::PtrToI64(0), CallArg::PtrToI64(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_push_f64", params: &[ThunkParam::Ptr, ThunkParam::F64], c_sym: "taut_list_push", c_args: &[CallArg::PtrToI64(0), CallArg::F64ToI64(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_flat_i32_list_new", params: &[ThunkParam::I64], c_sym: "taut_rc_alloc_raw_abi", c_args: &[CallArg::ConstI64(19), CallArg::ConstI64(0), CallArg::ConstI64(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_flat_i16_list_new", params: &[ThunkParam::I64], c_sym: "taut_rc_alloc_raw_abi", c_args: &[CallArg::ConstI64(20), CallArg::ConstI64(0), CallArg::ConstI64(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_flat_pod_push", params: &[ThunkParam::Ptr, ThunkParam::I64, ThunkParam::Ptr], c_sym: "taut_flat_pod_list_push", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1), CallArg::Param(2)], ret: ThunkRet::I64ToPtr },
    // Guards & arenas
    ThunkSpec { name: "kova_taut_no_cow_enter", params: &[ThunkParam::Ptr], c_sym: "taut_no_cow_enter", c_args: &[CallArg::PtrToI64(0)], ret: ThunkRet::Void },
    ThunkSpec { name: "kova_taut_no_cow_exit", params: &[], c_sym: "taut_no_cow_exit", c_args: &[], ret: ThunkRet::Void },
    ThunkSpec { name: "kova_taut_arena_enter", params: &[], c_sym: "taut_arena_enter", c_args: &[], ret: ThunkRet::I64 },
    ThunkSpec { name: "kova_taut_arena_exit", params: &[ThunkParam::I64], c_sym: "taut_arena_exit", c_args: &[CallArg::Param(0)], ret: ThunkRet::Void },
    // Bytes & text
    ThunkSpec { name: "kova_taut_bytes_new", params: &[], c_sym: "taut_bytes_new", c_args: &[CallArg::ConstI64(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_bytes_new_cap", params: &[ThunkParam::I64], c_sym: "taut_bytes_new", c_args: &[CallArg::Param(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_flat_u8_list_new", params: &[ThunkParam::I64], c_sym: "taut_bytes_new", c_args: &[CallArg::Param(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_int_to_text", params: &[ThunkParam::I64], c_sym: "taut_int_to_text", c_args: &[CallArg::Param(0)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_bytes_filled", params: &[ThunkParam::I64, ThunkParam::I64], c_sym: "taut_bytes_filled", c_args: &[CallArg::Param(0), CallArg::Param(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_flat_u8_filled", params: &[ThunkParam::I64, ThunkParam::I64], c_sym: "taut_bytes_filled", c_args: &[CallArg::Param(0), CallArg::ParamMaskU8(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_flat_u8_push", params: &[ThunkParam::Ptr, ThunkParam::I64], c_sym: "taut_bytes_push", c_args: &[CallArg::PtrToI64(0), CallArg::ParamMaskU8(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_bytes_push_u16_le", params: &[ThunkParam::Ptr, ThunkParam::I64], c_sym: "taut_bytes_push_u16_le", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_bytes_push_u32_le", params: &[ThunkParam::Ptr, ThunkParam::I64], c_sym: "taut_bytes_push_u32_le", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_bytes_push_u64_le", params: &[ThunkParam::Ptr, ThunkParam::I64], c_sym: "taut_bytes_push_u64_le", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_bytes_write_u16_le", params: &[ThunkParam::Ptr, ThunkParam::I64, ThunkParam::I64], c_sym: "taut_bytes_write_u16_le", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1), CallArg::Param(2)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_bytes_write_u32_le", params: &[ThunkParam::Ptr, ThunkParam::I64, ThunkParam::I64], c_sym: "taut_bytes_write_u32_le", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1), CallArg::Param(2)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_bytes_write_u64_le", params: &[ThunkParam::Ptr, ThunkParam::I64, ThunkParam::I64], c_sym: "taut_bytes_write_u64_le", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1), CallArg::Param(2)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_bytes_read_u16_le", params: &[ThunkParam::Ptr, ThunkParam::I64], c_sym: "taut_bytes_read_u16_le", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1)], ret: ThunkRet::I64 },
    ThunkSpec { name: "kova_taut_bytes_read_u64_le", params: &[ThunkParam::Ptr, ThunkParam::I64], c_sym: "taut_bytes_read_u64_le", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1)], ret: ThunkRet::I64 },
    ThunkSpec { name: "kova_taut_text_new", params: &[ThunkParam::Ptr, ThunkParam::I64], c_sym: "taut_text_new", c_args: &[CallArg::PtrToI64(0), CallArg::Param(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_text_concat", params: &[ThunkParam::Ptr, ThunkParam::Ptr], c_sym: "taut_str_concat", c_args: &[CallArg::PtrToI64(0), CallArg::PtrToI64(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_text_cmp", params: &[ThunkParam::Ptr, ThunkParam::Ptr], c_sym: "taut_text_cmp", c_args: &[CallArg::PtrToI64(0), CallArg::PtrToI64(1)], ret: ThunkRet::I64 },
    // Index accessors
    ThunkSpec { name: "kova_taut_index_get_ptr", params: &[ThunkParam::Ptr, ThunkParam::I64], c_sym: "kova_taut_index_get_i64", c_args: &[CallArg::Param(0), CallArg::Param(1)], ret: ThunkRet::I64ToPtr },
    ThunkSpec { name: "kova_taut_index_get_f64", params: &[ThunkParam::Ptr, ThunkParam::I64], c_sym: "kova_taut_index_get_i64", c_args: &[CallArg::Param(0), CallArg::Param(1)], ret: ThunkRet::I64ToF64 },
    ThunkSpec { name: "kova_taut_index_set_ptr", params: &[ThunkParam::Ptr, ThunkParam::I64, ThunkParam::Ptr], c_sym: "kova_taut_index_set_i64", c_args: &[CallArg::Param(0), CallArg::Param(1), CallArg::PtrToI64(2)], ret: ThunkRet::Ptr },
    ThunkSpec { name: "kova_taut_index_set_f64", params: &[ThunkParam::Ptr, ThunkParam::I64, ThunkParam::F64], c_sym: "kova_taut_index_set_i64", c_args: &[CallArg::Param(0), CallArg::Param(1), CallArg::F64ToI64(2)], ret: ThunkRet::Ptr },
];

fn emit_c_thunk(out: &mut String, extern_decls: &mut BTreeMap<String, String>, spec: &ThunkSpec) {
    let ext_params: Vec<&'static str> = spec
        .c_args
        .iter()
        .map(|arg| match *arg {
            CallArg::Param(i) => spec.params[i].kir_ty(),
            CallArg::PtrToI64(_)
            | CallArg::F64ToI64(_)
            | CallArg::ParamMaskU8(_)
            | CallArg::ConstI64(_) => "i64",
        })
        .collect();
    let ext_ret = match spec.ret {
        ThunkRet::Void => "",
        ThunkRet::I64 | ThunkRet::I64ToPtr | ThunkRet::I64ToF64 => "i64",
        ThunkRet::Ptr => "ptr<as0>",
    };
    decl(
        extern_decls,
        spec.c_sym,
        &format!(
            "extern fn @{}({}) -> ({}) cc(c)",
            spec.c_sym,
            ext_params.join(", "),
            ext_ret
        ),
    );

    let fn_params: Vec<&'static str> = spec.params.iter().map(|p| p.kir_ty()).collect();
    let entry_params: Vec<String> = spec
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{} %a{}", p.kir_ty(), i))
        .collect();
    let fn_ret = match spec.ret {
        ThunkRet::Void => "",
        ThunkRet::I64 => "i64",
        ThunkRet::I64ToPtr | ThunkRet::Ptr => "ptr<as0>",
        ThunkRet::I64ToF64 => "f64",
    };
    let _ = writeln!(
        out,
        "\nfn @{}({}) -> ({}) cc(c) {{",
        spec.name,
        fn_params.join(", "),
        fn_ret
    );
    let _ = writeln!(out, "entry({}):", entry_params.join(", "));

    let needs_slot = matches!(spec.ret, ThunkRet::I64ToPtr)
        || spec.c_args.iter().any(|a| matches!(a, CallArg::PtrToI64(_)));
    if needs_slot {
        out.push_str("    %b = stack_slot.noescape.ptr<as0> 8, align 8\n");
    }

    let mut const_regs: BTreeMap<i64, String> = BTreeMap::new();
    let mut call_regs: Vec<String> = Vec::with_capacity(spec.c_args.len());
    for (idx, arg) in spec.c_args.iter().enumerate() {
        match *arg {
            CallArg::Param(i) => call_regs.push(format!("%a{}", i)),
            CallArg::PtrToI64(i) => {
                let r = format!("%i{}", idx);
                let _ = writeln!(out, "    store %b, %a{}, align 8", i);
                let _ = writeln!(out, "    {} = load.i64 %b, align 8", r);
                call_regs.push(r);
            }
            CallArg::F64ToI64(i) => {
                let r = format!("%bits{}", idx);
                let _ = writeln!(out, "    {} = bitcast.i64 %a{}", r, i);
                call_regs.push(r);
            }
            CallArg::ParamMaskU8(i) => {
                let m = const_regs
                    .entry(255)
                    .or_insert_with(|| {
                        out.push_str("    %m255 = const.i64 255\n");
                        "%m255".to_string()
                    })
                    .clone();
                let r = format!("%vm{}", idx);
                let _ = writeln!(out, "    {} = and.i64 %a{}, {}", r, i, m);
                call_regs.push(r);
            }
            CallArg::ConstI64(v) => {
                let c = const_regs
                    .entry(v)
                    .or_insert_with(|| {
                        let name = format!("%c{}", idx);
                        let _ = writeln!(out, "    {} = const.i64 {}", name, v);
                        name
                    })
                    .clone();
                call_regs.push(c);
            }
        }
    }

    let arg_list = call_regs.join(", ");
    match spec.ret {
        ThunkRet::Void => {
            let _ = writeln!(out, "    call.void @{}({})", spec.c_sym, arg_list);
            out.push_str("    ret\n}\n");
        }
        ThunkRet::I64 => {
            let _ = writeln!(out, "    %r = call.i64 @{}({})", spec.c_sym, arg_list);
            out.push_str("    ret %r\n}\n");
        }
        ThunkRet::Ptr => {
            let _ = writeln!(out, "    %r = call.ptr<as0> @{}({})", spec.c_sym, arg_list);
            out.push_str("    ret %r\n}\n");
        }
        ThunkRet::I64ToPtr => {
            let _ = writeln!(out, "    %h = call.i64 @{}({})", spec.c_sym, arg_list);
            out.push_str("    store %b, %h, align 8\n");
            out.push_str("    %rp = load.ptr<as0> %b, align 8\n");
            out.push_str("    ret %rp\n}\n");
        }
        ThunkRet::I64ToF64 => {
            let _ = writeln!(out, "    %r = call.i64 @{}({})", spec.c_sym, arg_list);
            out.push_str("    %d = bitcast.f64 %r\n");
            out.push_str("    ret %d\n}\n");
        }
    }
}

#[derive(Clone, Copy)]
enum NullGuardRet {
    VoidIgnoreI64,
    VoidCall,
    I64ToPtrOrOrig,
    I64OrZero,
}

fn emit_null_guarded_ptr_thunk(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    name: &str,
    c_sym: &str,
    ret: NullGuardRet,
) {
    let (ext_ret, fn_ret) = match ret {
        NullGuardRet::VoidIgnoreI64 => ("i64", ""),
        NullGuardRet::VoidCall => ("", ""),
        NullGuardRet::I64ToPtrOrOrig => ("i64", "ptr<as0>"),
        NullGuardRet::I64OrZero => ("i64", "i64"),
    };
    decl(
        extern_decls,
        c_sym,
        &format!("extern fn @{}(i64) -> ({}) cc(c)", c_sym, ext_ret),
    );
    let _ = write!(
        out,
        "\nfn @{}(ptr<as0>) -> ({}) cc(c) {{\n\
         entry(ptr<as0> %p):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             store %b, %p, align 8\n\
             %pi = load.i64 %b, align 8\n\
             %z = const.i64 0\n\
             %isn = icmp.eq.i1 %pi, %z\n\
             br %isn, on_null(), on_nonnull()\n\
         on_null():\n",
        name, fn_ret
    );
    match ret {
        NullGuardRet::VoidIgnoreI64 => {
            let _ = write!(
                out,
                "    ret\n\
                 on_nonnull():\n\
                     %_ = call.i64 @{}(%pi)\n\
                     ret\n\
                 }}\n",
                c_sym
            );
        }
        NullGuardRet::VoidCall => {
            let _ = write!(
                out,
                "    ret\n\
                 on_nonnull():\n\
                     call.void @{}(%pi)\n\
                     ret\n\
                 }}\n",
                c_sym
            );
        }
        NullGuardRet::I64ToPtrOrOrig => {
            let _ = write!(
                out,
                "    ret %p\n\
                 on_nonnull():\n\
                     %r = call.i64 @{}(%pi)\n\
                     store %b, %r, align 8\n\
                     %rp = load.ptr<as0> %b, align 8\n\
                     ret %rp\n\
                 }}\n",
                c_sym
            );
        }
        NullGuardRet::I64OrZero => {
            let _ = write!(
                out,
                "    ret %z\n\
                 on_nonnull():\n\
                     %r = call.i64 @{}(%pi)\n\
                     ret %r\n\
                 }}\n",
                c_sym
            );
        }
    }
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

