//! Merged Pure-KIR Runtime Microkernel Helpers for Kova Backend.
//!
//! Emits compact, language-neutral KIR `cc(fast)` runtime fast-path functions directly inside
//! the compiled KIR module so Kova's single-module inliner, `mem_opt`, and `licm` can inline
//! straight through `List` / `Bytes` / `Flat-Scalar` / `Flat-POD` container operations (ThinLTO
//! parity) without crossing an opaque C ABI call boundary on the hot path.
//!
//! All cold slow-path/growth/CoW transitions use `br.cold` to call internal `cc(c) preserve(most)`
//! trampolines wrapping the C runtime slow paths, eliminating caller-saved GPR spills in hot loops
//! while keeping full C ABI soundness with clang/gcc/MSVC compiled runtime objects.
//!
//! - `TautObj` header ABI (`taut_perceus_core.c` / `packages/taut-rt/core/`):
//!     `+0`: `rc` (`i64`, `(owner_tid << 32) | count` under `TAUT_THREAD_SAFE`, so main-thread
//!           uniquely owned objects have `rc == 0x00000001_00000001 == 4294967297`)
//!     `+8`: `tag` (`i64`, `4`=List, `5`=Text, `10`=Bytes/Flat1B, `19`=Flat4B, `20`=Flat2B, `21`=FlatPodList)
//!     `+16`: `len` (`i64`, element count)
//!     `+24`: `cap` (`i64`, capacity in 8-byte words)
//!     `+32`: `rc_mask` (`i64`)
//!     `+40`: `fields[0..]` (8B elements for `TAG_LIST`; 1B/2B/4B elements for `TAG_BYTES`/flat scalars)
//!     `+64`: `flat_pod_data[0..]` (contiguous `W * 8` byte structs for `TAG_LIST_FLAT_POD`)

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Tracks which merged KIR microkernel & `preserve(most)` cold trampoline functions were
/// referenced by user code in this module.
#[derive(Debug, Default)]
pub(crate) struct MicrokernelSet {
    pub(crate) needed: BTreeSet<String>,
}

impl MicrokernelSet {
    pub(crate) fn require(&mut self, name: &str) -> String {
        self.needed.insert(name.to_string());
        name.to_string()
    }

    /// Emit KIR definitions for all requested microkernel & cold-trampoline functions,
    /// registering any slow-path `extern fn` C runtime hooks they invoke into `extern_decls`.
    pub(crate) fn emit_definitions(
        &self,
        extern_decls: &mut BTreeMap<String, String>,
        out: &mut String,
    ) {
        let mut emitted_cold: BTreeSet<String> = BTreeSet::new();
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
                "__kova_mk_bytes_read_u16_le" => emit_bytes_read_le(out, name, 2, "i16"),
                "__kova_mk_bytes_read_u32_le" => emit_bytes_read_le(out, name, 4, "i32"),
                "__kova_mk_bytes_read_u64_le" => emit_bytes_read_le(out, name, 8, "i64"),
                "__kova_mk_bytes_write_u16_le" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_bytes_write_u16_le",
                        "kova_taut_bytes_write_u16_le",
                        &["ptr<as0>", "i64", "i64"],
                        "ptr<as0>",
                    );
                    emit_bytes_write_le(out, name, 2, "i16", &cold);
                }
                "__kova_mk_bytes_write_u32_le" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_bytes_write_u32_le",
                        "kova_taut_bytes_write_u32_le",
                        &["ptr<as0>", "i64", "i64"],
                        "ptr<as0>",
                    );
                    emit_bytes_write_le(out, name, 4, "i32", &cold);
                }
                "__kova_mk_bytes_write_u64_le" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_bytes_write_u64_le",
                        "kova_taut_bytes_write_u64_le",
                        &["ptr<as0>", "i64", "i64"],
                        "ptr<as0>",
                    );
                    emit_bytes_write_le(out, name, 8, "i64", &cold);
                }
                "__kova_mk_simd_cmpeq_mask16" => emit_simd_cmpeq_mask16(out, name, false),
                "__kova_mk_simd_cmpeq_mask16_inv" => emit_simd_cmpeq_mask16(out, name, true),
                "__kova_mk_bytes_set" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_index_set_i64",
                        "kova_taut_index_set_i64",
                        &["ptr<as0>", "i64", "i64"],
                        "ptr<as0>",
                    );
                    emit_bytes_set(out, name, &cold);
                }
                "__kova_mk_list_pop_shrink" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_list_pop_shrink",
                        "kova_taut_list_pop_shrink",
                        &["ptr<as0>"],
                        "ptr<as0>",
                    );
                    emit_list_pop_shrink(out, name, &cold);
                }
                "__kova_mk_bytes_clear" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_bytes_clear",
                        "kova_taut_bytes_clear",
                        &["ptr<as0>"],
                        "ptr<as0>",
                    );
                    emit_bytes_clear(out, name, &cold);
                }
                "__kova_mk_flat_i32_push" | "__kova_mk_flat_i32_push_uniq" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_flat_i32_push",
                        "kova_taut_flat_i32_push",
                        &["ptr<as0>", "i64"],
                        "ptr<as0>",
                    );
                    emit_flat_scalar_push(
                        out,
                        name,
                        1,
                        2,
                        "i32",
                        4,
                        &cold,
                        name.ends_with("_uniq"),
                    );
                }
                "__kova_mk_flat_i16_push" | "__kova_mk_flat_i16_push_uniq" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_flat_i16_push",
                        "kova_taut_flat_i16_push",
                        &["ptr<as0>", "i64"],
                        "ptr<as0>",
                    );
                    emit_flat_scalar_push(
                        out,
                        name,
                        2,
                        1,
                        "i16",
                        2,
                        &cold,
                        name.ends_with("_uniq"),
                    );
                }
                "__kova_mk_flat_u8_push" | "__kova_mk_flat_u8_push_uniq" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_flat_u8_push",
                        "kova_taut_flat_u8_push",
                        &["ptr<as0>", "i64"],
                        "ptr<as0>",
                    );
                    emit_flat_scalar_push(
                        out,
                        name,
                        3,
                        0,
                        "i8",
                        1,
                        &cold,
                        name.ends_with("_uniq"),
                    );
                }
                "__kova_mk_list_set_i64_fast" | "__kova_mk_list_set_i64_chk" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_index_set_i64",
                        "kova_taut_index_set_i64",
                        &["ptr<as0>", "i64", "i64"],
                        "ptr<as0>",
                    );
                    emit_list_set(out, name, "i64", &cold, name.ends_with("_chk"));
                }
                "__kova_mk_list_set_ptr_fast" | "__kova_mk_list_set_ptr_chk" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_index_set_ptr",
                        "kova_taut_index_set_ptr",
                        &["ptr<as0>", "i64", "ptr<as0>"],
                        "ptr<as0>",
                    );
                    emit_list_set(out, name, "ptr<as0>", &cold, name.ends_with("_chk"));
                }
                "__kova_mk_list_set_f64_fast" | "__kova_mk_list_set_f64_chk" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_index_set_f64",
                        "kova_taut_index_set_f64",
                        &["ptr<as0>", "i64", "f64"],
                        "ptr<as0>",
                    );
                    emit_list_set(out, name, "f64", &cold, name.ends_with("_chk"));
                }
                "__kova_mk_list_push_i64" | "__kova_mk_list_push_i64_uniq" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_push_i64",
                        "kova_taut_push_i64",
                        &["ptr<as0>", "i64"],
                        "ptr<as0>",
                    );
                    emit_list_push(out, name, "i64", &cold, name.ends_with("_uniq"));
                }
                "__kova_mk_list_push_ptr" | "__kova_mk_list_push_ptr_uniq" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_push_ptr",
                        "kova_taut_push_ptr",
                        &["ptr<as0>", "ptr<as0>"],
                        "ptr<as0>",
                    );
                    emit_list_push(out, name, "ptr<as0>", &cold, name.ends_with("_uniq"));
                }
                "__kova_mk_list_push_f64" | "__kova_mk_list_push_f64_uniq" => {
                    let cold = emit_cold_trampoline(
                        out,
                        extern_decls,
                        &mut emitted_cold,
                        "__kova_cold_push_f64",
                        "kova_taut_push_f64",
                        &["ptr<as0>", "f64"],
                        "ptr<as0>",
                    );
                    emit_list_push(out, name, "f64", &cold, name.ends_with("_uniq"));
                }
                // Direct `preserve(most)` cold trampolines usable from inline container/loop lowering
                "__kova_cold_push_i64" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_push_i64", &["ptr<as0>", "i64"], "ptr<as0>");
                }
                "__kova_cold_push_ptr" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_push_ptr", &["ptr<as0>", "ptr<as0>"], "ptr<as0>");
                }
                "__kova_cold_push_f64" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_push_f64", &["ptr<as0>", "f64"], "ptr<as0>");
                }
                "__kova_cold_flat_i32_push" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_flat_i32_push", &["ptr<as0>", "i64"], "ptr<as0>");
                }
                "__kova_cold_flat_i16_push" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_flat_i16_push", &["ptr<as0>", "i64"], "ptr<as0>");
                }
                "__kova_cold_flat_u8_push" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_flat_u8_push", &["ptr<as0>", "i64"], "ptr<as0>");
                }
                "__kova_cold_flat_i32_set" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_flat_i32_set", &["ptr<as0>", "i64", "i64"], "ptr<as0>");
                }
                "__kova_cold_flat_i16_set" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_flat_i16_set", &["ptr<as0>", "i64", "i64"], "ptr<as0>");
                }
                "__kova_cold_flat_u8_set" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_flat_u8_set", &["ptr<as0>", "i64", "i64"], "ptr<as0>");
                }
                "__kova_cold_index_set_i64" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_index_set_i64", &["ptr<as0>", "i64", "i64"], "ptr<as0>");
                }
                "__kova_cold_index_set_ptr" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_index_set_ptr", &["ptr<as0>", "i64", "ptr<as0>"], "ptr<as0>");
                }
                "__kova_cold_index_set_f64" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_index_set_f64", &["ptr<as0>", "i64", "f64"], "ptr<as0>");
                }
                "__kova_cold_flat_pod_push" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_flat_pod_push", &["ptr<as0>", "i64", "ptr<as0>"], "ptr<as0>");
                }
                "__kova_cold_flat_pod_set" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_flat_pod_set", &["ptr<as0>", "i64", "i64", "ptr<as0>"], "ptr<as0>");
                }
                "__kova_cold_ensure_unique" => {
                    emit_cold_trampoline(out, extern_decls, &mut emitted_cold, name, "kova_taut_ensure_unique", &["ptr<as0>"], "ptr<as0>");
                }
                _ => {
                    if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_push_slow_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        extern_decls.insert(
                            "kova_taut_flat_pod_push".to_string(),
                            "extern fn @kova_taut_flat_pod_push(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                                .to_string(),
                        );
                        emit_flat_pod_push_slow_helper(out, nwords, &mut emitted_slow_pod);
                    } else if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_push_vals_uniq_")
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
                        let cold = emit_cold_trampoline(
                            out,
                            extern_decls,
                            &mut emitted_cold,
                            "__kova_cold_flat_pod_push",
                            "kova_taut_flat_pod_push",
                            &["ptr<as0>", "i64", "ptr<as0>"],
                            "ptr<as0>",
                        );
                        emit_flat_pod_push(out, name, nwords, true, &cold);
                    } else if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_push_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        let cold = emit_cold_trampoline(
                            out,
                            extern_decls,
                            &mut emitted_cold,
                            "__kova_cold_flat_pod_push",
                            "kova_taut_flat_pod_push",
                            &["ptr<as0>", "i64", "ptr<as0>"],
                            "ptr<as0>",
                        );
                        emit_flat_pod_push(out, name, nwords, false, &cold);
                    } else if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_set_chk_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        let cold = emit_cold_trampoline(
                            out,
                            extern_decls,
                            &mut emitted_cold,
                            "__kova_cold_flat_pod_set",
                            "kova_taut_flat_pod_set",
                            &["ptr<as0>", "i64", "i64", "ptr<as0>"],
                            "ptr<as0>",
                        );
                        emit_flat_pod_set(out, name, nwords, true, &cold);
                    } else if let Some(rest) = name.strip_prefix("__kova_mk_flat_pod_set_fast_")
                        && let Ok(nwords) = rest.parse::<usize>()
                    {
                        let cold = emit_cold_trampoline(
                            out,
                            extern_decls,
                            &mut emitted_cold,
                            "__kova_cold_flat_pod_set",
                            "kova_taut_flat_pod_set",
                            &["ptr<as0>", "i64", "i64", "ptr<as0>"],
                            "ptr<as0>",
                        );
                        emit_flat_pod_set(out, name, nwords, false, &cold);
                    }
                }
            }
        }
    }
}

/// Emit an internal `cc(c) preserve(most)` cold trampoline wrapping a C runtime slow-path function.
/// Kova's register allocator saves/restores caller-saved GPRs in the trampoline's prologue/epilogue,
/// so hot callers never spill live loop variables across rare grow/CoW paths while preserving C ABI.
fn emit_cold_trampoline(
    out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_cold: &mut BTreeSet<String>,
    trampoline_name: &str,
    c_sym: &str,
    param_tys: &[&str],
    ret_ty: &str,
) -> String {
    extern_decls.insert(
        c_sym.to_string(),
        format!(
            "extern fn @{}({}) -> ({}) cc(c)",
            c_sym,
            param_tys.join(", "),
            ret_ty
        ),
    );
    if emitted_cold.insert(trampoline_name.to_string()) {
        let entry_params: Vec<String> = param_tys
            .iter()
            .enumerate()
            .map(|(i, ty)| format!("{} %a{}", ty, i))
            .collect();
        let call_args: Vec<String> = (0..param_tys.len()).map(|i| format!("%a{}", i)).collect();
        let _ = writeln!(
            out,
            "\nfn @{}({}) -> ({}) cc(c) preserve(most) {{\n\
             entry({}):\n\
                 %r = call.{} @{}({})\n\
                 ret %r\n\
             }}",
            trampoline_name,
            param_tys.join(", "),
            ret_ty,
            entry_params.join(", "),
            ret_ty,
            c_sym,
            call_args.join(", ")
        );
    }
    trampoline_name.to_string()
}

fn emit_list_get(out: &mut String, name: &str, ty: &str, checked: bool) {
    let _ = writeln!(out, "\nfn @{}(ptr<as0>, i64) -> ({}) cc(fast) {{", name, ty);
    out.push_str("entry(ptr<as0> %p, i64 %idx):\n");
    if checked {
        out.push_str(
            "    %c16 = const.i64 16\n\
                 %lp = ptr_add.ptr<as0> %p, %c16\n\
                 %ln = load.i64 %lp, align 8\n\
                 %oob = icmp.uge.i1 %idx, %ln\n\
                 br.cold %oob, oob_bb(), ok_bb()\n\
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
                 %oob = icmp.uge.i1 %idx, %ln\n\
                 br.cold %oob, oob_bb(), ok_bb()\n\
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

fn emit_bytes_read_le(out: &mut String, name: &str, width_bytes: u64, load_ty: &str) {
    let _ = writeln!(out, "\nfn @{}(ptr<as0>, i64) -> (i64) cc(fast) {{", name);
    let _ = writeln!(
        out,
        "entry(ptr<as0> %p, i64 %off):\n\
             %c0 = const.i64 0\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %cw = const.i64 {}\n\
             %neg = icmp.slt.i1 %off, %c0\n\
             %end = add.wrap.i64 %off, %cw\n\
             %over = icmp.ugt.i1 %end, %ln\n\
             %oob = or.i1 %neg, %over\n\
             br.cold %oob, oob(), ok()\n\
         oob():\n\
             ret %c0\n\
         ok():\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %ep = ptr_add.ptr<as0> %data, %off\n\
             %raw = load.{} %ep, align 1",
        width_bytes, load_ty
    );
    if load_ty == "i64" {
        out.push_str("    ret %raw\n}\n");
    } else {
        out.push_str("    %v = zext.i64 %raw\n    ret %v\n}\n");
    }
}

fn emit_bytes_write_le(
    out: &mut String,
    name: &str,
    width_bytes: u64,
    store_ty: &str,
    cold_sym: &str,
) {
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, i64, i64) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p, i64 %off, i64 %val):\n\
             %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %not_u = icmp.ne.i1 %rc, %c_uniq\n\
             br.cold %not_u, slow(), chk_oob()\n\
         chk_oob():\n\
             %c0 = const.i64 0\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %cw = const.i64 {}\n\
             %neg = icmp.slt.i1 %off, %c0\n\
             %end = add.wrap.i64 %off, %cw\n\
             %over = icmp.ugt.i1 %end, %ln\n\
             %oob = or.i1 %neg, %over\n\
             br.cold %oob, slow(), fast()\n\
         fast():\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %ep = ptr_add.ptr<as0> %data, %off",
        name, width_bytes
    );
    if store_ty == "i64" {
        out.push_str("    store %ep, %val, align 1\n");
    } else {
        let _ = writeln!(out, "    %w = trunc.{} %val\n    store %ep, %w, align 1", store_ty);
    }
    let _ = writeln!(
        out,
        "    ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @{}(%p, %off, %val)\n\
             ret %r\n\
         }}",
        cold_sym
    );
}

fn emit_list_set(out: &mut String, name: &str, ty: &str, cold_sym: &str, checked: bool) {
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, i64, {}) -> (ptr<as0>) cc(fast) {{",
        name, ty
    );
    let _ = writeln!(out, "entry(ptr<as0> %p, i64 %idx, {} %val):", ty);
    out.push_str(
        "    %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %not_u = icmp.ne.i1 %rc, %c_uniq\n",
    );
    if checked {
        out.push_str(
            "    br.cold %not_u, slow(), chk_oob()\n\
             chk_oob():\n\
                 %c16 = const.i64 16\n\
                 %lp = ptr_add.ptr<as0> %p, %c16\n\
                 %ln = load.i64 %lp, align 8\n\
                 %oob = icmp.uge.i1 %idx, %ln\n\
                 br.cold %oob, slow(), fast()\n",
        );
    } else {
        out.push_str("    br.cold %not_u, slow(), fast()\n");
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
        cold_sym
    );
}

fn emit_list_push(out: &mut String, name: &str, ty: &str, cold_sym: &str, skip_rc_check: bool) {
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
                 %not_u = icmp.ne.i1 %rc, %c_uniq\n\
                 br.cold %not_u, slow(), chk_cap()\n\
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
             %full = icmp.sge.i1 %ln, %cap\n\
             br.cold %full, slow(), fast(%ln, %lp)\n\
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
        cold_sym
    );
}

fn emit_flat_pod_push(
    out: &mut String,
    name: &str,
    nwords: usize,
    skip_rc_check: bool,
    cold_sym: &str,
) {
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
             %not_u = icmp.ne.i1 %rc, %c_uniq\n\
             br.cold %not_u, slow(), chk_cap()\n\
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
             %full = icmp.sgt.i1 %need, %cap\n\
             br.cold %full, slow(), fast(%ln, %nln, %lp)\n\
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
             %r = call.ptr<as0> @{}(%p, %eb_s, %src)\n\
             ret %r\n\
         }}",
        elem_bytes, cold_sym
    );
}

fn emit_flat_pod_set(out: &mut String, name: &str, nwords: usize, checked: bool, cold_sym: &str) {
    let elem_bytes = nwords * 8;
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p, i64 %idx, ptr<as0> %src):\n\
             %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %not_u = icmp.ne.i1 %rc, %c_uniq",
        name
    );
    if checked {
        out.push_str(
            "    br.cold %not_u, slow(), chk_oob()\n\
             chk_oob():\n\
                 %c16 = const.i64 16\n\
                 %lp = ptr_add.ptr<as0> %p, %c16\n\
                 %ln = load.i64 %lp, align 8\n\
                 %oob = icmp.uge.i1 %idx, %ln\n\
                 br.cold %oob, slow(), fast()\n",
        );
    } else {
        out.push_str("    br.cold %not_u, slow(), fast()\n");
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
             %r = call.ptr<as0> @{}(%p, %idx, %eb_s, %src)\n\
             ret %r\n\
         }}",
        elem_bytes, cold_sym
    );
}

fn emit_bytes_set(out: &mut String, name: &str, cold_sym: &str) {
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>, i64, i64) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p, i64 %idx, i64 %val):\n\
             %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %not_u = icmp.ne.i1 %rc, %c_uniq\n\
             br.cold %not_u, slow(), chk_oob()\n\
         chk_oob():\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %oob = icmp.uge.i1 %idx, %ln\n\
             br.cold %oob, slow(), fast()\n\
         fast():\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
             %ep = ptr_add.ptr<as0> %data, %idx\n\
             %b = trunc.i8 %val\n\
             store %ep, %b, align 1\n\
             ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @{}(%p, %idx, %val)\n\
             ret %r\n\
         }}",
        name, cold_sym
    );
}

fn emit_flat_pod_push_slow_helper(
    out: &mut String,
    nwords: usize,
    emitted_slow_pod: &mut BTreeSet<usize>,
) -> String {
    let elem_bytes = nwords * 8;
    let slow_name = format!("__kova_mk_flat_pod_push_slow_{}", nwords);
    if emitted_slow_pod.insert(nwords) {
        let mut param_tys = vec!["ptr<as0>".to_string()];
        let mut entry_params = vec!["ptr<as0> %p".to_string()];
        for w in 0..nwords {
            param_tys.push("i64".to_string());
            entry_params.push(format!("i64 %f{}", w));
        }
        let _ = writeln!(
            out,
            "\nfn @{}({}) -> (ptr<as0>) cc(c) preserve(most) {{\n\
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
    slow_name
}

/// Register-passing flat-POD push microkernel (`__kova_mk_flat_pod_push_vals_<N>`):
/// takes `N` word values directly in CPU registers so the hot fast-path writes straight into
/// `xs.data[len]` with ZERO temporary stack slot, ZERO stack writes, and ZERO stack reloads.
/// The cold capacity-growth slow path delegates to a `preserve(most)` helper containing the
/// stack buffer so the fast-path function stays `stack_slot`-free and 100% inlineable by Kova!
fn emit_flat_pod_push_vals(
    out: &mut String,
    name: &str,
    nwords: usize,
    skip_rc_check: bool,
    emitted_slow_pod: &mut BTreeSet<usize>,
) {
    let elem_bytes = nwords * 8;
    let slow_name = emit_flat_pod_push_slow_helper(out, nwords, emitted_slow_pod);
    let mut param_tys = vec!["ptr<as0>".to_string()];
    let mut entry_params = vec!["ptr<as0> %p".to_string()];
    let mut call_args = vec!["%p".to_string()];
    for w in 0..nwords {
        param_tys.push("i64".to_string());
        entry_params.push(format!("i64 %f{}", w));
        call_args.push(format!("%f{}", w));
    }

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
             %not_u = icmp.ne.i1 %rc, %c_uniq\n\
             br.cold %not_u, slow(), chk_cap()\n\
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
             %full = icmp.sgt.i1 %need, %cap\n\
             br.cold %full, slow(), fast(%ln, %nln, %lp)\n\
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
             %oob1 = icmp.ugt.i1 %off, %ln\n\
             br.cold %oob1, oob(), chk2(%ln)\n\
         chk2(i64 %ln2):\n\
             %rem = sub.wrap.i64 %ln2, %off\n\
             %c16b = const.i64 16\n\
             %oob2 = icmp.slt.i1 %rem, %c16b\n\
             br.cold %oob2, oob(), fast()\n\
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

fn emit_list_pop_shrink(out: &mut String, name: &str, cold_sym: &str) {
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p):\n\
             %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %not_u = icmp.ne.i1 %rc, %c_uniq\n\
             br.cold %not_u, slow(), chk_mask()\n\
         chk_mask():\n\
             %c32 = const.i64 32\n\
             %mp = ptr_add.ptr<as0> %p, %c32\n\
             %rm = load.i64 %mp, align 8\n\
             %z0 = const.i64 0\n\
             %has_rc = icmp.ne.i1 %rm, %z0\n\
             br.cold %has_rc, slow(), chk_len()\n\
         chk_len():\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             %ln = load.i64 %lp, align 8\n\
             %z1 = const.i64 0\n\
             %empty = icmp.sle.i1 %ln, %z1\n\
             br.cold %empty, done(), fast(%ln, %lp)\n\
         fast(i64 %ln2, ptr<as0> %lp2):\n\
             %c1 = const.i64 1\n\
             %nln = sub.nsw.i64 %ln2, %c1\n\
             store %lp2, %nln, align 8\n\
             ret %p\n\
         done():\n\
             ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @{}(%p)\n\
             ret %r\n\
         }}",
        name, cold_sym
    );
}

#[allow(clippy::too_many_arguments)]
fn emit_flat_scalar_push(
    out: &mut String,
    name: &str,
    cap_shift: u8,
    elem_shift: u8,
    kir_ty: &str,
    align: u8,
    cold_sym: &str,
    skip_rc_check: bool,
) {
    let rc_hdr = if skip_rc_check {
        ""
    } else {
        "    %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %not_u = icmp.ne.i1 %rc, %c_uniq\n\
             br.cold %not_u, slow(), chk_cap()\n\
         chk_cap():\n"
    };
    let addr_ir = if elem_shift == 0 {
        "    %ep = ptr_add.ptr<as0> %data, %ln2\n".to_string()
    } else {
        format!(
            "    %cs = const.i64 {}\n    %sh = shl.i64 %ln2, %cs\n    %ep = ptr_add.ptr<as0> %data, %sh\n",
            elem_shift
        )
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
             %ccsh = const.i64 {}\n\
             %cape = shl.i64 %capw, %ccsh\n\
             %full = icmp.sge.i1 %ln, %cape\n\
             br.cold %full, slow(), fast(%ln, %lp)\n\
         fast(i64 %ln2, ptr<as0> %lp2):\n\
             %c40 = const.i64 40\n\
             %data = ptr_add.ptr<as0> %p, %c40\n\
         {}    %vt = trunc.{} %val\n\
             store %ep, %vt, align {}\n\
             %c1b = const.i64 1\n\
             %nln = add.nsw.i64 %ln2, %c1b\n\
             store %lp2, %nln, align 8\n\
             ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @{}(%p, %val)\n\
             ret %r\n\
         }}",
        name, rc_hdr, cap_shift, addr_ir, kir_ty, align, cold_sym
    );
}

fn emit_bytes_clear(out: &mut String, name: &str, cold_sym: &str) {
    let _ = writeln!(
        out,
        "\nfn @{}(ptr<as0>) -> (ptr<as0>) cc(fast) {{\n\
         entry(ptr<as0> %p):\n\
             %b = stack_slot.noescape.ptr<as0> 8, align 8\n\
             store %b, %p, align 8\n\
             %pi = load.i64 %b, align 8\n\
             %z = const.i64 0\n\
             %isn = icmp.eq.i1 %pi, %z\n\
             br.cold %isn, slow(), chk_rc()\n\
         chk_rc():\n\
             %rc = load.i64 %p, align 8\n\
             %c_uniq = const.i64 4294967297\n\
             %not_u = icmp.ne.i1 %rc, %c_uniq\n\
             br.cold %not_u, slow(), chk_mask()\n\
         chk_mask():\n\
             %c32 = const.i64 32\n\
             %mp = ptr_add.ptr<as0> %p, %c32\n\
             %rm = load.i64 %mp, align 8\n\
             %has_rc = icmp.ne.i1 %rm, %z\n\
             br.cold %has_rc, slow(), fast()\n\
         fast():\n\
             %c16 = const.i64 16\n\
             %lp = ptr_add.ptr<as0> %p, %c16\n\
             store %lp, %z, align 8\n\
             ret %p\n\
         slow():\n\
             %r = call.ptr<as0> @{}(%p)\n\
             ret %r\n\
         }}",
        name, cold_sym
    );
}
