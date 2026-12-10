//! Merged Pure-KIR Runtime Microkernel Helpers for Kova Backend.
//!
//! Emits compact, language-neutral KIR `cc(fast)` runtime fast-path functions directly inside
//! the compiled KIR module so Kova's single-module inliner, `mem_opt`, and `licm` can inline
//! straight through `List` / `Bytes` / `Flat-POD` container operations (ThinLTO parity) without
//! crossing an opaque C ABI call boundary on the hot path:
//!
//! - `TautObj` header ABI (`taut_perceus_core.c` / `packages/taut-rt/core/`):
//!     `+0`: `rc` (`i64`, `(owner_tid << 32) | count` under `TAUT_THREAD_SAFE`, so main-thread
//!           uniquely owned objects have `rc == 0x00000001_00000001 == 4294967297`)
//!     `+8`: `tag` (`i64`, `4`=List, `5`=Text, `10`=Bytes, `21`=FlatPodList)
//!     `+16`: `len` (`i64`, element count)
//!     `+24`: `cap` (`i64`, capacity in 8-byte words)
//!     `+32`: `rc_mask` (`i64`)
//!     `+40`: `fields[0..]` (8B elements for `TAG_LIST`; 1B elements for `TAG_BYTES`/`TAG_TEXT`)
//!     `+64`: `flat_pod_data[0..]` (contiguous `W * 8` byte structs for `TAG_LIST_FLAT_POD`)

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Tracks which merged KIR microkernel functions were referenced by user code in this module.
#[derive(Debug, Default)]
pub(crate) struct MicrokernelSet {
    pub(crate) needed: BTreeSet<String>,
}

impl MicrokernelSet {
    pub(crate) fn require(&mut self, name: &str) -> String {
        self.needed.insert(name.to_string());
        name.to_string()
    }

    /// Emit KIR definitions for all requested microkernel functions, registering any
    /// slow-path `extern fn` C runtime hooks they invoke into `extern_decls` and any
    /// static `.rodata` tables (e.g. De Bruijn CTZ table) into `data_blobs`.
    pub(crate) fn emit_definitions(
        &self,
        extern_decls: &mut BTreeMap<String, String>,
        out: &mut String,
    ) {
        let mut emitted_slow_pod: BTreeSet<usize> = BTreeSet::new();
        for name in &self.needed {
            match name.as_str() {
                "__kova_mk_len" => {
                    out.push_str(
                        "\nfn @__kova_mk_len(ptr<as0>) -> (i64) cc(fast) {\n\
                         entry(ptr<as0> %p):\n\
                             %c16 = const.i64 16\n\
                             %lp = ptr_add.ptr<as0> %p, %c16\n\
                             %lv = load.i64 %lp, align 8\n\
                             ret %lv\n\
                         }\n",
                    );
                }
                "__kova_mk_len_inv" => {
                    out.push_str(
                        "\nfn @__kova_mk_len_inv(ptr<as0>) -> (i64) cc(fast) {\n\
                         entry(ptr<as0> %p):\n\
                             %c16 = const.i64 16\n\
                             %lp = ptr_add.ptr<as0> %p, %c16\n\
                             %lv = load.invariant.i64 %lp, align 8\n\
                             ret %lv\n\
                         }\n",
                    );
                }
                "__kova_mk_list_get_i64_fast" => emit_list_get(out, name, "i64", false),
                "__kova_mk_list_get_ptr_fast" => emit_list_get(out, name, "ptr<as0>", false),
                "__kova_mk_list_get_f64_fast" => emit_list_get(out, name, "f64", false),
                "__kova_mk_list_get_i64_chk" => emit_list_get(out, name, "i64", true),
                "__kova_mk_list_get_ptr_chk" => emit_list_get(out, name, "ptr<as0>", true),
                "__kova_mk_list_get_f64_chk" => emit_list_get(out, name, "f64", true),
                "__kova_mk_bytes_get_fast" => emit_bytes_get(out, name, false),
                "__kova_mk_bytes_get_chk" => emit_bytes_get(out, name, true),
                "__kova_mk_simd_cmpeq_mask16" => emit_simd_cmpeq_mask16(out, name, false),
                "__kova_mk_simd_cmpeq_mask16_inv" => emit_simd_cmpeq_mask16(out, name, true),
                "__kova_mk_bytes_set" => {
                    extern_decls.insert(
                        "kova_taut_index_set_i64".to_string(),
                        "extern fn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_bytes_set(out, name);
                }
                "__kova_mk_list_pop_shrink" => {
                    extern_decls.insert(
                        "kova_taut_list_pop_shrink".to_string(),
                        "extern fn @kova_taut_list_pop_shrink(ptr<as0>) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_pop_shrink(out, name);
                }
                "__kova_mk_flat_i32_push" => {
                    extern_decls.insert(
                        "kova_taut_flat_i32_push".to_string(),
                        "extern fn @kova_taut_flat_i32_push(ptr<as0>, i64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_flat_i32_push(out, name, false);
                }
                "__kova_mk_flat_i32_push_uniq" => {
                    extern_decls.insert(
                        "kova_taut_flat_i32_push".to_string(),
                        "extern fn @kova_taut_flat_i32_push(ptr<as0>, i64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_flat_i32_push(out, name, true);
                }
                "__kova_mk_list_set_i64_fast" => {
                    extern_decls.insert(
                        "kova_taut_index_set_i64".to_string(),
                        "extern fn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_set(out, name, "i64", "kova_taut_index_set_i64", false);
                }
                "__kova_mk_list_set_ptr_fast" => {
                    extern_decls.insert(
                        "kova_taut_index_set_ptr".to_string(),
                        "extern fn @kova_taut_index_set_ptr(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_set(out, name, "ptr<as0>", "kova_taut_index_set_ptr", false);
                }
                "__kova_mk_list_set_f64_fast" => {
                    extern_decls.insert(
                        "kova_taut_index_set_f64".to_string(),
                        "extern fn @kova_taut_index_set_f64(ptr<as0>, i64, f64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_set(out, name, "f64", "kova_taut_index_set_f64", false);
                }
                "__kova_mk_list_set_i64_chk" => {
                    extern_decls.insert(
                        "kova_taut_index_set_i64".to_string(),
                        "extern fn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_set(out, name, "i64", "kova_taut_index_set_i64", true);
                }
                "__kova_mk_list_set_ptr_chk" => {
                    extern_decls.insert(
                        "kova_taut_index_set_ptr".to_string(),
                        "extern fn @kova_taut_index_set_ptr(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_set(out, name, "ptr<as0>", "kova_taut_index_set_ptr", true);
                }
                "__kova_mk_list_set_f64_chk" => {
                    extern_decls.insert(
                        "kova_taut_index_set_f64".to_string(),
                        "extern fn @kova_taut_index_set_f64(ptr<as0>, i64, f64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_set(out, name, "f64", "kova_taut_index_set_f64", true);
                }
                "__kova_mk_list_push_i64" => {
                    extern_decls.insert(
                        "kova_taut_push_i64".to_string(),
                        "extern fn @kova_taut_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_push(out, name, "i64", "kova_taut_push_i64", false);
                }
                "__kova_mk_list_push_i64_uniq" => {
                    extern_decls.insert(
                        "kova_taut_push_i64".to_string(),
                        "extern fn @kova_taut_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_push(out, name, "i64", "kova_taut_push_i64", true);
                }
                "__kova_mk_list_push_ptr" => {
                    extern_decls.insert(
                        "kova_taut_push_ptr".to_string(),
                        "extern fn @kova_taut_push_ptr(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_push(out, name, "ptr<as0>", "kova_taut_push_ptr", false);
                }
                "__kova_mk_list_push_ptr_uniq" => {
                    extern_decls.insert(
                        "kova_taut_push_ptr".to_string(),
                        "extern fn @kova_taut_push_ptr(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_push(out, name, "ptr<as0>", "kova_taut_push_ptr", true);
                }
                "__kova_mk_list_push_f64" => {
                    extern_decls.insert(
                        "kova_taut_push_f64".to_string(),
                        "extern fn @kova_taut_push_f64(ptr<as0>, f64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_push(out, name, "f64", "kova_taut_push_f64", false);
                }
                "__kova_mk_list_push_f64_uniq" => {
                    extern_decls.insert(
                        "kova_taut_push_f64".to_string(),
                        "extern fn @kova_taut_push_f64(ptr<as0>, f64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    emit_list_push(out, name, "f64", "kova_taut_push_f64", true);
                }
                _ => {
                    if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_push_vals_uniq_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        extern_decls.insert(
                            "kova_taut_flat_pod_push".to_string(),
                            "extern fn @kova_taut_flat_pod_push(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                                .to_string(),
                        );
                        emit_flat_pod_push_vals(out, name, nwords, true, &mut emitted_slow_pod);
                    } else if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_push_vals_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        extern_decls.insert(
                            "kova_taut_flat_pod_push".to_string(),
                            "extern fn @kova_taut_flat_pod_push(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                                .to_string(),
                        );
                        emit_flat_pod_push_vals(out, name, nwords, false, &mut emitted_slow_pod);
                    } else if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_push_uniq_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        extern_decls.insert(
                            "kova_taut_flat_pod_push".to_string(),
                            "extern fn @kova_taut_flat_pod_push(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                                .to_string(),
                        );
                        emit_flat_pod_push(out, name, nwords, true);
                    } else if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_push_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        extern_decls.insert(
                            "kova_taut_flat_pod_push".to_string(),
                            "extern fn @kova_taut_flat_pod_push(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                                .to_string(),
                        );
                        emit_flat_pod_push(out, name, nwords, false);
                    } else if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_set_chk_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        extern_decls.insert(
                            "kova_taut_flat_pod_set".to_string(),
                            "extern fn @kova_taut_flat_pod_set(ptr<as0>, i64, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                                .to_string(),
                        );
                        emit_flat_pod_set(out, name, nwords, true);
                    } else if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_set_fast_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        extern_decls.insert(
                            "kova_taut_flat_pod_set".to_string(),
                            "extern fn @kova_taut_flat_pod_set(ptr<as0>, i64, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                                .to_string(),
                        );
                        emit_flat_pod_set(out, name, nwords, false);
                    }
                }
            }
        }
    }
}

fn emit_list_get(out: &mut String, name: &str, ty: &str, checked: bool) {
    let _ = writeln!(out, "\nfn @{}(ptr<as0>, i64) -> ({}) cc(fast) {{", name, ty);
    out.push_str("entry(ptr<as0> %p, i64 %idx):\n");
    if checked {
        out.push_str(
            "    %c16 = const.i64 16\n\
                 %lp = ptr_add.ptr<as0> %p, %c16\n\
                 %ln = load.i64 %lp, align 8\n\
                 %ok = icmp.ult.i1 %idx, %ln\n\
                 br %ok, ok_bb(), oob_bb()\n\
             oob_bb():\n\
                 trap 2\n\
             ok_bb():\n",
        );
    }
    let _ = writeln!(
        out,
        "    %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %c3 = const.i64 3\n\
             %sh = shl.i64 %idx, %c3\n\
             %ep = ptr_add.ptr<as0> %data, %sh\n\
             %v = load.{} %ep, align 8\n\
             ret %v\n\
         }}",
        ty
    );
}

fn emit_bytes_get(out: &mut String, name: &str, checked: bool) {
    let _ = writeln!(out, "\nfn @{}(ptr<as0>, i64) -> (i64) cc(fast) {{", name);
    out.push_str("entry(ptr<as0> %p, i64 %idx):\n");
    if checked {
        out.push_str(
            "    %c16 = const.i64 16\n\
                 %lp = ptr_add.ptr<as0> %p, %c16\n\
                 %ln = load.i64 %lp, align 8\n\
                 %ok = icmp.ult.i1 %idx, %ln\n\
                 br %ok, ok_bb(), oob_bb()\n\
             oob_bb():\n\
                 trap 2\n\
             ok_bb():\n",
        );
    }
    out.push_str(
        "    %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %ep = ptr_add.ptr<as0> %data, %idx\n\
             %b = load.i8 %ep, align 1\n\
             %v = zext.i64 %b\n\
             ret %v\n\
         }\n",
    );
}

fn emit_list_set(out: &mut String, name: &str, ty: &str, slow_sym: &str, checked: bool) {
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, i64, {}) -> (ptr<as0>) cc(fast) {{",
        name, ty
    );
    let _ = writeln!(out, "entry(ptr<as0> %p, i64 %idx, {} %val):", ty);
    out.push_str(
        "    %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %u1 = icmp.eq.i1 %rc, %c_uniq\n",
    );
    if checked {
        out.push_str(
            "    br %u1, chk_oob(), slow()\n\
             chk_oob():\n\
                 %c16 = const.i64 16\n\
                 %lp = ptr_add.ptr<as0> %p, %c16\n\
                 %ln = load.i64 %lp, align 8\n\
                 %ok = icmp.ult.i1 %idx, %ln\n\
                 br %ok, fast(), slow()\n",
        );
    } else {
        out.push_str("    br %u1, fast(), slow()\n");
    }
    let _ = writeln!(
        out,
        "fast():\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %c3 = const.i64 3\n\
             %sh = shl.i64 %idx, %c3\n\
             %ep = ptr_add.ptr<as0> %data, %sh\n\
             store %ep, %val, align 8\n\
             ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @{}(%p, %idx, %val)\n\
             ret %r\n\
         }}",
        slow_sym
    );
}

fn emit_list_push(out: &mut String, name: &str, ty: &str, slow_sym: &str, skip_rc_check: bool) {
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, {}) -> (ptr<as0>) cc(fast) {{",
        name, ty
    );
    let _ = writeln!(out, "entry(ptr<as0> %p, {} %val):", ty);
    if !skip_rc_check {
        out.push_str(
            "    %rc = load.i64 %p, align 8\n\
                 %c_uniq = const.i64 4294967297\n\
                 %u1 = icmp.eq.i1 %rc, %c_uniq\n\
                 br %u1, chk_cap(), slow()\n\
             chk_cap():\n",
        );
    }
    out.push_str(
        "    %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %c24 = const.i64 24\n\
             %cp = ptr_add.ptr<as0> %p, %c24\n\
             %cap = load.i64 %cp, align 8\n\
             %room = icmp.slt.i1 %ln, %cap\n\
             br %room, fast(%ln, %lp), slow()\n\
         fast(i64 %ln2, ptr<as0> %lp2):\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %c3 = const.i64 3\n\
             %sh = shl.i64 %ln2, %c3\n\
             %ep = ptr_add.ptr<as0> %data, %sh\n\
             store %ep, %val, align 8\n\
             %c1 = const.i64 1\n\
             %nln = add.nsw.i64 %ln2, %c1\n\
             store %lp2, %nln, align 8\n\
             ret %p\n",
    );
    let _ = writeln!(
        out,
        "slow():\n\
             %r = call.ptr<as0> @{}(%p, %val)\n\
             ret %r\n\
         }}",
        slow_sym
    );
}

fn emit_flat_pod_push(out: &mut String, name: &str, nwords: usize, skip_rc_check: bool) {
    let elem_bytes = nwords * 8;
    let mul_cap_ir = if nwords.is_power_of_two() {
        format!(
            "    %sh_w = const.i64 {}\n    %need = shl.i64 %nln, %sh_w",
            nwords.trailing_zeros()
        )
    } else {
        format!(
            "    %nw = const.i64 {}\n    %need = mul.nsw.i64 %nln, %nw",
            nwords
        )
    };
    let mul_off_ir = if elem_bytes.is_power_of_two() {
        format!(
            "    %sh_b = const.i64 {}\n    %boff = shl.i64 %ln2, %sh_b",
            elem_bytes.trailing_zeros()
        )
    } else {
        format!(
            "    %eb = const.i64 {}\n    %boff = mul.nsw.i64 %ln2, %eb",
            elem_bytes
        )
    };
    let rc_hdr = if skip_rc_check {
        ""
    } else {
        "    %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %u1 = icmp.eq.i1 %rc, %c_uniq\n\
             br %u1, chk_cap(), slow()\n\
         chk_cap():\n"
    };
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p, ptr<as0> %src):\n\
         {}    %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %c24 = const.i64 24\n\
             %cp = ptr_add.ptr<as0> %p, %c24\n\
             %cap = load.i64 %cp, align 8\n\
             %c1 = const.i64 1\n\
             %nln = add.nsw.i64 %ln, %c1\n\
         {}\n\
             %room = icmp.sle.i1 %need, %cap\n\
             br %room, fast(%ln, %nln, %lp), slow()\n\
         fast(i64 %ln2, i64 %nln2, ptr<as0> %lp2):\n\
             %c64 = const.i64 64\n\
             %data = ptr_add.ptr<as0> %p, %c64\n\
         {}\n\
             %dst = ptr_add.ptr<as0> %data, %boff",
        name, rc_hdr, mul_cap_ir, mul_off_ir
    );
    for w in 0..nwords {
        if w == 0 {
            out.push_str(
                "    %v0 = load.i64 %src, align 8\n\
                 store %dst, %v0, align 8\n",
            );
        } else {
            let _ = writeln!(
                out,
                "    %wo_{w} = const.i64 {off}\n\
                     %sp_{w} = ptr_add.ptr<as0> %src, %wo_{w}\n\
                     %dp_{w} = ptr_add.ptr<as0> %dst, %wo_{w}\n\
                     %v_{w} = load.i64 %sp_{w}, align 8\n\
                     store %dp_{w}, %v_{w}, align 8",
                w = w,
                off = w * 8
            );
        }
    }
    let _ = writeln!(
        out,
        "    store %lp2, %nln2, align 8\n\
             ret %p\n\
         slow():\n\
             %eb_s = const.i64 {}\n\
             %r = call.ptr<as0> @kova_taut_flat_pod_push(%p, %eb_s, %src)\n\
             ret %r\n\
         }}",
        elem_bytes
    );
}

fn emit_flat_pod_set(out: &mut String, name: &str, nwords: usize, checked: bool) {
    let elem_bytes = nwords * 8;
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p, i64 %idx, ptr<as0> %src):\n\
             %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %u1 = icmp.eq.i1 %rc, %c_uniq",
        name
    );
    if checked {
        out.push_str(
            "    br %u1, chk_oob(), slow()\n\
             chk_oob():\n\
                 %c16 = const.i64 16\n\
                 %lp = ptr_add.ptr<as0> %p, %c16\n\
                 %ln = load.i64 %lp, align 8\n\
                 %ok = icmp.ult.i1 %idx, %ln\n\
                 br %ok, fast(), slow()\n",
        );
    } else {
        out.push_str("    br %u1, fast(), slow()\n");
    }
    let _ = writeln!(
        out,
        "fast():\n\
             %c64 = const.i64 64\n\
             %data = ptr_add.ptr<as0> %p, %c64\n\
             %eb = const.i64 {}\n\
             %boff = mul.nsw.i64 %idx, %eb\n\
             %dst = ptr_add.ptr<as0> %data, %boff",
        elem_bytes
    );
    for w in 0..nwords {
        if w == 0 {
            out.push_str(
                "    %v0 = load.i64 %src, align 8\n\
                 store %dst, %v0, align 8\n",
            );
        } else {
            let _ = writeln!(
                out,
                "    %wo_{w} = const.i64 {off}\n\
                     %sp_{w} = ptr_add.ptr<as0> %src, %wo_{w}\n\
                     %dp_{w} = ptr_add.ptr<as0> %dst, %wo_{w}\n\
                     %v_{w} = load.i64 %sp_{w}, align 8\n\
                     store %dp_{w}, %v_{w}, align 8",
                w = w,
                off = w * 8
            );
        }
    }
    let _ = writeln!(
        out,
        "    ret %p\n\
         slow():\n\
             %eb_s = const.i64 {}\n\
             %r = call.ptr<as0> @kova_taut_flat_pod_set(%p, %idx, %eb_s, %src)\n\
             ret %r\n\
         }}",
        elem_bytes
    );
}

fn emit_bytes_set(out: &mut String, name: &str) {
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, i64, i64) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p, i64 %idx, i64 %val):\n\
             %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %u1 = icmp.eq.i1 %rc, %c_uniq\n\
             br %u1, chk_oob(), slow()\n\
         chk_oob():\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %ok = icmp.ult.i1 %idx, %ln\n\
             br %ok, fast(), slow()\n\
         fast():\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %ep = ptr_add.ptr<as0> %data, %idx\n\
             %b = trunc.i8 %val\n\
             store %ep, %b, align 1\n\
             ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @kova_taut_index_set_i64(%p, %idx, %val)\n\
             ret %r\n\
         }}",
        name
    );
}

/// Register-passing flat-POD push microkernel (`__kova_mk_flat_pod_push_vals_<N>`):
/// takes `N` word values directly in CPU registers so the hot fast-path writes straight into
/// `xs.data[len]` with ZERO temporary stack slot, ZERO stack writes, and ZERO stack reloads.
/// The cold capacity-growth slow path delegates to a tiny helper containing the stack buffer
/// so the fast-path function stays `stack_slot`-free and 100% inlineable by Kova!
fn emit_flat_pod_push_vals(
    out: &mut String,
    name: &str,
    nwords: usize,
    skip_rc_check: bool,
    emitted_slow_pod: &mut BTreeSet<usize>,
) {
    let elem_bytes = nwords * 8;
    let slow_name = format!("__kova_mk_flat_pod_push_slow_{}", nwords);
    let mut param_tys = vec!["ptr<as0>".to_string()];
    let mut entry_params = vec!["ptr<as0> %p".to_string()];
    let mut call_args = vec!["%p".to_string()];
    for w in 0..nwords {
        param_tys.push("i64".to_string());
        entry_params.push(format!("i64 %f{}", w));
        call_args.push(format!("%f{}", w));
    }

    // 1. Cold growth helper (emit once per nwords; intentionally `cc(c)` with `stack_slot`)
    if emitted_slow_pod.insert(nwords) {
        let _ = writeln!(
            out,
            "\nfn @{}({}) -> (ptr<as0>) cc(c) {{\n\
             entry({}):\n\
                 %buf = stack_slot.ptr<as0> {}, align 8",
            slow_name,
            param_tys.join(", "),
            entry_params.join(", "),
            elem_bytes
        );
        for w in 0..nwords {
            if w == 0 {
                out.push_str("    store %buf, %f0, align 8\n");
            } else {
                let _ = writeln!(
                    out,
                    "    %so_{w} = const.i64 {off}\n\
                         %sp_{w} = ptr_add.ptr<as0> %buf, %so_{w}\n\
                         store %sp_{w}, %f{w}, align 8",
                    w = w,
                    off = w * 8
                );
            }
        }
        let _ = writeln!(
            out,
            "    %eb_s = const.i64 {}\n\
                 %r = call.ptr<as0> @kova_taut_flat_pod_push(%p, %eb_s, %buf)\n\
                 ret %r\n\
             }}",
            elem_bytes
        );
    }

    // 2. Stack-slot-free `cc(fast)` fast-path microkernel (inlined straight into caller loop!)
    let mul_cap_ir = if nwords.is_power_of_two() {
        format!(
            "    %sh_w = const.i64 {}\n    %need = shl.i64 %nln, %sh_w",
            nwords.trailing_zeros()
        )
    } else {
        format!(
            "    %nw = const.i64 {}\n    %need = mul.nsw.i64 %nln, %nw",
            nwords
        )
    };
    let mul_off_ir = if elem_bytes.is_power_of_two() {
        format!(
            "    %sh_b = const.i64 {}\n    %boff = shl.i64 %ln2, %sh_b",
            elem_bytes.trailing_zeros()
        )
    } else {
        format!(
            "    %eb = const.i64 {}\n    %boff = mul.nsw.i64 %ln2, %eb",
            elem_bytes
        )
    };
    let rc_hdr = if skip_rc_check {
        ""
    } else {
        "    %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %u1 = icmp.eq.i1 %rc, %c_uniq\n\
             br %u1, chk_cap(), slow()\n\
         chk_cap():\n"
    };
    let _ = writeln!(
        out,
        "\nfn @{}({}) -> (ptr<as0>) cc(fast) {{\n\
         entry({}):\n\
         {}    %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %c24 = const.i64 24\n\
             %cp = ptr_add.ptr<as0> %p, %c24\n\
             %cap = load.i64 %cp, align 8\n\
             %c1 = const.i64 1\n\
             %nln = add.nsw.i64 %ln, %c1\n\
         {}\n\
             %room = icmp.sle.i1 %need, %cap\n\
             br %room, fast(%ln, %nln, %lp), slow()\n\
         fast(i64 %ln2, i64 %nln2, ptr<as0> %lp2):\n\
             %c64 = const.i64 64\n\
             %data = ptr_add.ptr<as0> %p, %c64\n\
         {}\n\
             %dst = ptr_add.ptr<as0> %data, %boff",
        name,
        param_tys.join(", "),
        entry_params.join(", "),
        rc_hdr,
        mul_cap_ir,
        mul_off_ir
    );
    for w in 0..nwords {
        if w == 0 {
            out.push_str("    store %dst, %f0, align 8\n");
        } else {
            let _ = writeln!(
                out,
                "    %wo_{w} = const.i64 {off}\n\
                     %dp_{w} = ptr_add.ptr<as0> %dst, %wo_{w}\n\
                     store %dp_{w}, %f{w}, align 8",
                w = w,
                off = w * 8
            );
        }
    }
    let _ = writeln!(
        out,
        "    store %lp2, %nln2, align 8\n\
             ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @{}({})\n\
             ret %r\n\
         }}",
        slow_name,
        call_args.join(", ")
    );
}

fn emit_simd_cmpeq_mask16(out: &mut String, name: &str, is_inv: bool) {
    let ld_op = if is_inv { "load.invariant.i64" } else { "load.i64" };
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, i64, i64) -> (i64) cc(fast) {{\n\
         entry(ptr<as0> %p, i64 %off, i64 %needle):\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = {} %lp, align 8\n\
             %ok1 = icmp.ule.i1 %off, %ln\n\
             br %ok1, chk2(%ln), oob()\n\
         chk2(i64 %ln2):\n\
             %rem = sub.wrap.i64 %ln2, %off\n\
             %c16b = const.i64 16\n\
             %ok2 = icmp.sge.i1 %rem, %c16b\n\
             br %ok2, fast(), oob()\n\
         fast():\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %raw = ptr_add.ptr<as0> %data, %off\n\
             %mask = intrin.v128_cmpeq_mask16.i64 %raw, %needle\n\
             ret %mask\n\
         oob():\n\
             %z = const.i64 0\n\
             ret %z\n\
         }}",
        name, ld_op
    );
}

fn emit_list_pop_shrink(out: &mut String, name: &str) {
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p):\n\
             %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %u1 = icmp.eq.i1 %rc, %c_uniq\n\
             br %u1, chk_mask(), slow()\n\
         chk_mask():\n\
             %c32 = const.i64 32\n\
             %mp = ptr_add.ptr<as0> %p, %c32\n\
             %rm = load.i64 %mp, align 8\n\
             %z0 = const.i64 0\n\
             %no_rc = icmp.eq.i1 %rm, %z0\n\
             br %no_rc, chk_len(), slow()\n\
         chk_len():\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %z1 = const.i64 0\n\
             %pos = icmp.sgt.i1 %ln, %z1\n\
             br %pos, fast(%ln, %lp), done()\n\
         fast(i64 %ln2, ptr<as0> %lp2):\n\
             %c1 = const.i64 1\n\
             %nln = sub.nsw.i64 %ln2, %c1\n\
             store %lp2, %nln, align 8\n\
             ret %p\n\
         done():\n\
             ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @kova_taut_list_pop_shrink(%p)\n\
             ret %r\n\
         }}",
        name
    );
}

fn emit_flat_i32_push(out: &mut String, name: &str, skip_rc_check: bool) {
    let rc_hdr = if skip_rc_check {
        ""
    } else {
        "    %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %u1 = icmp.eq.i1 %rc, %c_uniq\n\
             br %u1, chk_cap(), slow()\n\
         chk_cap():\n"
    };
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, i64) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p, i64 %val):\n\
         {}    %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %c24 = const.i64 24\n\
             %cp = ptr_add.ptr<as0> %p, %c24\n\
             %capw = load.i64 %cp, align 8\n\
             %c1 = const.i64 1\n\
             %cape = shl.i64 %capw, %c1\n\
             %room = icmp.slt.i1 %ln, %cape\n\
             br %room, fast(%ln, %lp), slow()\n\
         fast(i64 %ln2, ptr<as0> %lp2):\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %c2 = const.i64 2\n\
             %sh = shl.i64 %ln2, %c2\n\
             %ep = ptr_add.ptr<as0> %data, %sh\n\
             %v32 = trunc.i32 %val\n\
             store %ep, %v32, align 4\n\
             %c1b = const.i64 1\n\
             %nln = add.nsw.i64 %ln2, %c1b\n\
             store %lp2, %nln, align 8\n\
             ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @kova_taut_flat_i32_push(%p, %val)\n\
             ret %r\n\
         }}",
        name, rc_hdr
    );
}
