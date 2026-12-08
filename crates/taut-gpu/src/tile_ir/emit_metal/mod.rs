//! Universal Apple Silicon Metal MSL & Executable Host Plan Emitter (`emit_metal.rs`).
//!
//! Translates ANY lowered `CompiledUniversalGraph` into:
//!   1. Directly compilable, zero-warning Apple Metal 3.x MSL kernels:
//!      - Baseline scalar loop (`tile_mma = false`) for exact ablation reference
//!      - Hardware AMX `simdgroup_half8x8` Tiled GEMM (`BM=32/64, BN=32/64, BK=32`) with:
//!        * All 4 transpose modes (`NN`, `NT`, `TN`, `TT`) for Inference + Reverse-Mode AD!
//!        * Coalesced `half4` / `uint4` loads (`layout_prop`) + bank-conflict-free SRAM padding
//!        * Producer/Consumer ping-pong double buffering (`warp_spec`)
//!        * Split-K / Stream-K parallel reduction (`stream_k`)
//!        * Arbitrary in-register Epilogue fusion (`+ bias/residual`, `silu`, `gelu`, `relu`, `scale`, `SwiGLU`)
//!        * Fused Prologue RMSNorm / LayerNorm in threadgroup SRAM (`general_fusion`)
//!        * PGO Auto-Tune candidate variants (`_cfg0`, `_cfg1`, ...) (`pgo_autotune`)
//!      - Memory-bound 128-bit Coalesced SIMD-Group GEMV (`M <= 8`) + OCP MXFP4 (E2M1 + E8M0) register unpack (`mxfp4_quant`)
//!      - Single-pass Tiled Online-Softmax FlashAttention vs Naive $O(S^2)$ Attention (`general_fusion`)
//!      - Compact Ragged-Batch AMX GEMM & Persistent Work-Stealing Block-Sparse AMX GEMM (`ragged_sparse`)
//!   2. A compact, op-agnostic **Execution Plan** consumed directly by `metal_shim.m`'s generic
//!      Graph Executor (`tn_metal_exec_plan`), containing zero hand-coded kernel names or shapes!

use super::fusion::*;
use super::*;

/// Emits BOTH the MSL shader source and the machine-readable Execution Plan lines for `cg`.
pub fn emit_metal_graph_and_plan(cg: &CompiledUniversalGraph) -> (String, String) {
    let mut msl = String::new();
    let mut plan = String::new();

    let r = &cg.roofline;
    msl.push_str(&format!(
        "// =========================================================================\n\
         // Taut Universal Tile-IR Metal Emitter (`@gpu.graph {}` | opts={})\n\
         // FLOPs: {:.3}G -> {:.3}G (E-Graph saved {:.1}%) | Bytes: {:.2}MB -> {:.2}MB (Fusion saved {:.1}%)\n\
         // Arena: {}B vs naive {}B (VRAM saved {:.1}%) | Silicon T_min(M4_Max)={:.4}ms\n\
         // =========================================================================\n",
        cg.graph.fn_name,
        cg.config.summary_tag(),
        r.raw_flops / 1e9,
        r.opt_flops / 1e9,
        r.flops_saved_pct,
        r.naive_bytes / 1e6,
        r.fused_bytes / 1e6,
        r.bytes_saved_pct,
        cg.arena.total_arena_bytes,
        cg.arena.naive_total_bytes,
        cg.arena.vram_saved_pct,
        r.m4_t_min_ms,
    ));

    // Plan header line for this graph
    plan.push_str(&format!(
        "GRAPH|{}|opts={}|arena={}|naive_arena={}|donated={}|zero1_saved={}|single_cb={}|pgo={}|replay={}|overlap={}|flops={:.0}|bytes={:.0}|t_min_ms={:.6}\n",
        cg.graph.fn_name,
        cg.config.summary_tag(),
        cg.arena.total_arena_bytes,
        cg.arena.naive_total_bytes,
        cg.arena.donated_bytes,
        cg.ad_stats.zero1_sharded_opt_bytes,
        if cg.config.arena_async { 1 } else { 0 },
        if cg.config.pgo_autotune { 1 } else { 0 },
        if cg.config.graph_replay { 1 } else { 0 },
        if cg.config.async_overlap { 1 } else { 0 },
        r.opt_flops,
        r.fused_bytes,
        r.m4_t_min_ms,
    ));

    // Emit input descriptors (including automatic load-time repack directives!)
    for (idx, (pname, pdesc)) in cg.graph.params.iter().enumerate() {
        let repack = cg
            .input_repacks
            .iter()
            .find(|(k, _)| k == pname)
            .map(|(_, l)| l.plan_tag())
            .unwrap_or("NONE");
        plan.push_str(&format!(
            "INPUT|{}|{}|{}|{}|{}|{}|{}\n",
            idx,
            pname,
            pdesc.rows(),
            pdesc.cols(),
            pdesc.dtype.msl_ty(),
            pdesc.alloc_bytes(),
            repack,
        ));
    }

    // Facility #10 (`auto_pad`): Emit automatic logical-vs-padded alignment directives (`50257->50304`, `1003->1024`)!
    for pad in &cg.input_pads {
        plan.push_str(&format!(
            "PAD_ALIGN|{}|{}|{}|{}\n",
            pad.name,
            pad.pad_rows,
            pad.pad_cols,
            if pad.is_nk { 1 } else { 0 },
        ));
    }

    // Emit output descriptors
    for (idx, oname) in cg.graph.outputs.iter().enumerate() {
        let odesc = &cg.graph.tensors[oname];
        plan.push_str(&format!(
            "OUTPUT|{}|{}|{}|{}|{}|{}\n",
            idx,
            oname,
            odesc.rows(),
            odesc.cols(),
            odesc.dtype.msl_ty(),
            odesc.alloc_bytes(),
        ));
    }

    // Emit static Arena intermediate bindings
    for (tname, (off, sz)) in &cg.arena.allocations {
        plan.push_str(&format!("ARENA|{}|{}|{}\n", tname, off, sz));
    }

    // Stage 6 Heterogeneous Out-of-Core Streaming Plan Directive (Facilities #14-#17)
    if cg.hetero_plan.active {
        let hp = &cg.hetero_plan;
        plan.push_str(&format!(
            "HETERO_PLAN|mode={}|vram_cap={}|core_vram={}|pinned_ffn={}|lru_slots={}|cpu_offload={}|kv_q8={}|kv_saved={}|nocache={}|prefill_b={}|dma_ring={}|purgeable={}|promoter={}|tp={}|ep={}|nccl={}|marlin={}|cb_slots={}|cow_kv={}|mla_latent={}|paged_blk={}|radix_prefix={}|spec_k={}|tree_w={}|mtp={}|mmproj={}|sb_shx={}|hybrid_2d={}|chunk_pf={}|lora_r={}|anyres={}|mrope={}|fp8_mxfp4={}|fp8_tc={}|q4k_marlin={}|paged_univ={}|moe_grp={}|audio_mel={}|vis_cache={}|moe_mega={}|fp8_k32={}|hetero_lora={}|mm_kv_cow={}|pd_kv={}|moe_mega_v2={}|dev_graph={}|pd_zc={}|kv_mode={}|swa={}|pd_router={}|tp_graph={}|moe_mega_v3={}|pd_layer={}|fd_splits={}|ha_hotswap={}|dec_tok_s={:.2}|pref_tok_s={:.2}\n",
            hp.dispatch_mode.tag(),
            hp.vram_cap_bytes,
            hp.core_vram_bytes,
            hp.pinned_gpu_ffn_layers,
            hp.lru_slots_per_layer,
            hp.cpu_offload_layers,
            if hp.kv_quant_q8 { 1 } else { 0 },
            hp.kv_bytes_saved,
            if hp.use_nocache_nvme { 1 } else { 0 },
            hp.prefill_chunk_tokens,
            hp.dma_ring_slots,
            if hp.purgeable_reclaim { 1 } else { 0 },
            if hp.async_promoter { 1 } else { 0 },
            hp.tp_devices,
            hp.ep_devices,
            if hp.nccl_collectives { 1 } else { 0 },
            if hp.marlin_cp_async { 1 } else { 0 },
            hp.cont_batch_slots,
            if hp.cow_prefix_blocks { 1 } else { 0 },
            hp.mla_latent_dim,
            hp.paged_kv_block_size,
            if hp.radix_prefix_cache { 1 } else { 0 },
            hp.speculative_k,
            hp.tree_spec_width,
            hp.mtp_nextn_layers,
            hp.vision_mmproj_tokens,
            if hp.small_batch_shared_x { 1 } else { 0 },
            if hp.hybrid_2d_tp_ep { 1 } else { 0 },
            hp.chunked_prefill_size,
            hp.lora_max_rank,
            hp.vision_anyres_tiles,
            if hp.vision_mrope_2d { 1 } else { 0 },
            if hp.fp8_mxfp4_native { 1 } else { 0 },
            if hp.fp8_mxfp4_tc_amx { 1 } else { 0 },
            if hp.q4k_q6k_marlin { 1 } else { 0 },
            if hp.paged_cb_tp_mla_spec { 1 } else { 0 },
            if hp.moe_grouped_gemm { 1 } else { 0 },
            hp.audio_mel_tokens,
            if hp.vision_prefix_cache { 1 } else { 0 },
            if hp.moe_gpu_persistent_mega { 1 } else { 0 },
            if hp.fp8_e4m3_m16n8k32_amx_f16 { 1 } else { 0 },
            if hp.hetero_lora_bgmv { 1 } else { 0 },
            if hp.multimodal_kv_cow_cache { 1 } else { 0 },
            if hp.disaggregated_pd_kv { 1 } else { 0 },
            if hp.moe_mega_tc_amx_ragged { 1 } else { 0 },
            if hp.device_graph_capture { 1 } else { 0 },
            if hp.pd_zerocopy_binary_shm_ipc { 1 } else { 0 },
            hp.kv_quant_mode,
            hp.swa_window,
            if hp.pd_router_affinity { 1 } else { 0 },
            if hp.multi_gpu_graph_async_icb { 1 } else { 0 },
            if hp.moe_mega_v3_fp8_amx { 1 } else { 0 },
            if hp.pd_multigpu_ipc_layer_stream { 1 } else { 0 },
            hp.flash_decode_splits,
            if hp.router_ha_cancel_hotswap { 1 } else { 0 },
            hp.projected_decode_tok_s,
            hp.projected_prefill_tok_s,
        ));
        msl.push_str(&format!(
            "// [Stage 6 Heterogeneous Streaming] mode={} | tp={} ep={} hybrid_2d={} cb_slots={} cow_kv={} chunk_pf={} mla_latent={} | pinned_ffn={} lru_slots={} | kv_q8={} (saved {:.1}MB) | dma_ring={} (MTLEvent + MTLPurgeableStateEmpty={}) | prefill_chunk={} sb_shx={} spec_k={} tree_w={} mtp={} mmproj={} anyres={} mrope={} lora_r={} fp8_mxfp4={} fp8_tc={} q4k_marlin={} paged_univ={} moe_grp={} audio_mel={} vis_cache={} moe_mega={} fp8_k32={} hetero_lora={} mm_kv_cow={} pd_kv={} moe_mega_v2={} dev_graph={} pd_zc={} kv_mode={} swa={} pd_router={} tp_graph={} moe_mega_v3={} pd_layer={} fd_splits={} ha_hotswap={}\n",
            hp.dispatch_mode.tag(),
            hp.tp_devices,
            hp.ep_devices,
            hp.hybrid_2d_tp_ep,
            hp.cont_batch_slots,
            hp.cow_prefix_blocks,
            hp.chunked_prefill_size,
            hp.mla_latent_dim,
            hp.pinned_gpu_ffn_layers,
            hp.lru_slots_per_layer,
            hp.kv_quant_q8,
            hp.kv_bytes_saved as f64 / 1e6,
            hp.dma_ring_slots,
            hp.purgeable_reclaim,
            hp.prefill_chunk_tokens,
            hp.small_batch_shared_x,
            hp.speculative_k,
            hp.tree_spec_width,
            hp.mtp_nextn_layers,
            hp.vision_mmproj_tokens,
            hp.vision_anyres_tiles,
            hp.vision_mrope_2d,
            hp.lora_max_rank,
            hp.fp8_mxfp4_native,
            hp.fp8_mxfp4_tc_amx,
            hp.q4k_q6k_marlin,
            hp.paged_cb_tp_mla_spec,
            hp.moe_grouped_gemm,
            hp.audio_mel_tokens,
            hp.vision_prefix_cache,
            hp.moe_gpu_persistent_mega,
            hp.fp8_e4m3_m16n8k32_amx_f16,
            hp.hetero_lora_bgmv,
            hp.multimodal_kv_cow_cache,
            hp.disaggregated_pd_kv,
            hp.moe_mega_tc_amx_ragged,
            hp.device_graph_capture,
            hp.pd_zerocopy_binary_shm_ipc,
            hp.kv_quant_mode,
            hp.swa_window,
            hp.pd_router_affinity,
            hp.multi_gpu_graph_async_icb,
            hp.moe_mega_v3_fp8_amx,
            hp.pd_multigpu_ipc_layer_stream,
            hp.flash_decode_splits,
            hp.router_ha_cancel_hotswap,
        ));
    }

    // Emit each TileStage -> MSL kernel(s) + Plan dispatch directive(s)
    for st in &cg.stages {
        if let Some(g) = super::fusion::DenseGated::from_stage(st, cg) {
            msl.push_str(&g.shader(crate::tensor_graph::dense::Target::Metal));
            plan.push_str(&format!("DISPATCH|{}|tg={},{},1|th=128,1,1|smem={}|args={},{},{},{},{}\n",
                g.name, g.cols.div_ceil(128), g.rows, (g.features * 4).next_multiple_of(16), g.x, g.norm, g.gate, g.up, g.output));
            continue;
        }
        match st {
            TileStage::Contraction {
                stage_id,
                name,
                a,
                b,
                trans_a,
                trans_b,
                m,
                k,
                n,
                padded_k,
                padded_n,
                act_dtype,
                weight_dtype,
                weight_layout,
                prologue,
                dual_b,
                dual_swiglu,
                extra_siblings,
                epilogue,
                out,
                schedule,
                pgo_candidates,
                split_k_scratch,
            } => {
                // If fused Prologue Norm is present for compute-bound M >= 16, emit fused norm-into-temp or inline in GEMV!
                // For M <= 8, prologue RMSNorm is fused IN-KERNEL inside the GEMV threadgroup!
                // For M >= 16, emit a vectorized single-pass SRAM RMSNorm stage before AMX MMA (or inline if M == 1).
                let mut eff_a = a.clone();
                if let Some(prol) = prologue {
                    if *m > 8 || !schedule.use_mma {
                        let norm_tmp = format!("__prol_norm_{}", stage_id);
                        let norm_kname = format!("{}_prol_norm", name);
                        emit_msl_row_reduce(
                            &mut msl,
                            &norm_kname,
                            prol.kind,
                            *m,
                            *k,
                            *act_dtype,
                            &[],
                            schedule.use_mma,
                        );
                        let tgx = *m;
                        let tx = if schedule.use_mma { 128 } else { 64 };
                        // Allocate small scratch for prologue output in plan
                        let nb = ((*m * *k * act_dtype.bytes_f64() as usize) + 255) & !255;
                        plan.push_str(&format!("SCRATCH|{}|{}\n", norm_tmp, nb));
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},{},1|th={},{},1|smem=0|args={},{},{}\n",
                            norm_kname, tgx, 1, tx, 1, prol.x, prol.weight, norm_tmp
                        ));
                        eff_a = norm_tmp;
                    }
                }

                // Emit primary contraction (+ PGO candidates!)
                let mut cand_specs = Vec::new();
                let cands = if pgo_candidates.is_empty() { vec![*schedule] } else { pgo_candidates.clone() };

                for (ci, cand) in cands.iter().enumerate() {
                    let kname = if ci == 0 {
                        name.clone()
                    } else {
                        format!("{}_cfg{}", name, ci)
                    };

                    if !cand.use_mma {
                        // Baseline naive scalar loop (`tile_mma = false`)
                        emit_msl_contraction_scalar(
                            &mut msl,
                            &kname,
                            *m,
                            *k,
                            *n,
                            *trans_a,
                            *trans_b,
                            *act_dtype,
                            *weight_dtype,
                            *weight_layout,
                            dual_b.is_some(),
                            *dual_swiglu,
                            epilogue,
                        );
                        let (tgx, tgy, tx, ty) = ((*n + 15) / 16, (*m + 15) / 16, 16, 16);
                        let args = build_contraction_args(&eff_a, b, dual_b.as_deref(), epilogue, out, None);
                        cand_specs.push((kname, tgx, tgy, 1usize, tx, ty, 1usize, 0usize, args, None));
                    } else if *m <= 8 {
                        // Memory-bound 128-bit Coalesced SIMD-Group GEMV (+ inline Prologue RMSNorm + MXFP4 + Epilogue!)
                        let inline_prol = prologue.as_ref();
                        emit_msl_gemv_vectorized(
                            &mut msl,
                            &kname,
                            *m,
                            *k,
                            *n,
                            *act_dtype,
                            *weight_dtype,
                            *weight_layout,
                            inline_prol,
                            dual_b.is_some(),
                            *dual_swiglu,
                            epilogue,
                            *cand,
                        );
                        let rows_per_tg = cand.num_sgs * cand.rows_per_sg.max(1);
                        let tgx = (*n + rows_per_tg - 1) / rows_per_tg;
                        let tgy = *m;
                        let tgz = cand.split_k;
                        let tx = cand.num_sgs * 32;
                        let dst_buf = if cand.split_k > 1 {
                            split_k_scratch.clone().unwrap_or_else(|| out.clone())
                        } else {
                            out.clone()
                        };
                        let args = build_contraction_args_gemv(
                            &eff_a,
                            b,
                            inline_prol.map(|p| p.weight.as_str()),
                            dual_b.as_deref(),
                            if cand.split_k > 1 { &[] } else { epilogue.as_slice() },
                            &dst_buf,
                        );
                        let red_spec = if cand.split_k > 1 {
                            let rkname = format!("{}_sk_red", kname);
                            emit_msl_splitk_reduce(&mut msl, &rkname, *m, *n, cand.split_k, *act_dtype, epilogue);
                            let mut rargs = vec![dst_buf.clone()];
                            push_epilogue_arg_names(epilogue, &mut rargs);
                            rargs.push(out.clone());
                            Some((rkname, (*m * *n + 255) / 256, 1usize, 256usize, rargs))
                        } else {
                            None
                        };
                        cand_specs.push((kname, tgx, tgy, tgz, tx, 1, 1, 0, args, red_spec));
                    } else if *padded_k > *k || *padded_n > *n {
                        // Facility #10 (`auto_pad`): Zero-branch 128-bit `uint4` double-buffered AMX over aligned `[m, padded_k] @ [padded_n, padded_k]^T`!
                        emit_msl_amx_gemm_padded(
                            &mut msl,
                            &kname,
                            *m,
                            *padded_k,
                            *padded_n,
                            *n,
                            *act_dtype,
                            *cand,
                        );
                        let tgx = (*padded_n + cand.bn - 1) / cand.bn;
                        let tgy = (*m + cand.bm - 1) / cand.bm;
                        let tx = cand.num_sgs * 32;
                        let args = vec![eff_a.clone(), b.clone(), out.clone()];
                        cand_specs.push((kname, tgx, tgy, 1usize, tx, 1, 1, 0, args, None));
                    } else {
                        // Compute-bound Hardware AMX `simdgroup_half8x8` Tiled MMA!
                        emit_msl_amx_gemm(
                            &mut msl,
                            &kname,
                            *m,
                            *k,
                            *n,
                            *trans_a,
                            *trans_b,
                            *act_dtype,
                            *weight_layout,
                            dual_b.is_some(),
                            *dual_swiglu,
                            if cand.split_k > 1 { &[] } else { epilogue.as_slice() },
                            *cand,
                        );
                        let tgx = (*n + cand.bn - 1) / cand.bn;
                        let tgy = (*m + cand.bm - 1) / cand.bm;
                        let tgz = cand.split_k;
                        let tx = cand.num_sgs * 32;
                        let dst_buf = if cand.split_k > 1 {
                            split_k_scratch.clone().unwrap_or_else(|| out.clone())
                        } else {
                            out.clone()
                        };
                        let args = build_contraction_args(
                            &eff_a,
                            b,
                            dual_b.as_deref(),
                            if cand.split_k > 1 { &[] } else { epilogue.as_slice() },
                            &dst_buf,
                            None,
                        );
                        let red_spec = if cand.split_k > 1 {
                            let rkname = format!("{}_sk_red", kname);
                            emit_msl_splitk_reduce(&mut msl, &rkname, *m, *n, cand.split_k, *act_dtype, epilogue);
                            let mut rargs = vec![dst_buf.clone()];
                            push_epilogue_arg_names(epilogue, &mut rargs);
                            rargs.push(out.clone());
                            Some((rkname, (*m * *n + 255) / 256, 1usize, 256usize, rargs))
                        } else {
                            None
                        };
                        cand_specs.push((kname, tgx, tgy, tgz, tx, 1, 1, 0, args, red_spec));
                    }
                }

                // Emit primary dispatch + optional PGO_GROUP if multiple candidates exist!
                if cand_specs.len() > 1 && cg.config.pgo_autotune {
                    // Only include candidates without split_k mismatch in PGO group (all valid!)
                    plan.push_str(&format!("PGO_BEGIN|{}|{}\n", name, cand_specs.len()));
                    for (kn, tgx, tgy, tgz, tx, ty, tz, smem, args, red) in &cand_specs {
                        plan.push_str(&format!(
                            "PGO_CAND|{}|tg={},{},{}|th={},{},{}|smem={}|args={}\n",
                            kn, tgx, tgy, tgz, tx, ty, tz, smem, args.join(",")
                        ));
                        if let Some((rk, rtgx, rtgy, rtx, rargs)) = red {
                            plan.push_str(&format!(
                                "PGO_POST|{}|tg={},{},1|th={},1,1|smem=0|args={}\n",
                                rk, rtgx, rtgy, rtx, rargs.join(",")
                            ));
                        }
                    }
                    plan.push_str("PGO_END\n");
                } else {
                    let (kn, tgx, tgy, tgz, tx, ty, tz, smem, args, red) = &cand_specs[0];
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},{}|th={},{},{}|smem={}|args={}\n",
                        kn, tgx, tgy, tgz, tx, ty, tz, smem, args.join(",")
                    ));
                    if let Some((rk, rtgx, rtgy, rtx, rargs)) = red {
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},{},1|th={},1,1|smem=0|args={}\n",
                            rk, rtgx, rtgy, rtx, rargs.join(",")
                        ));
                    }
                }

                // Emit any extra horizontal sibling outputs (e.g. K, V from 3-way QKV fusion) sharing `eff_a`!
                for (si, (wsib, osib, nsib)) in extra_siblings.iter().enumerate() {
                    let skname = format!("{}_sib{}", name, si);
                    let mut sib_sched = *schedule;
                    sib_sched.split_k = 1;
                    sib_sched.rows_per_sg = 1;
                    if !sib_sched.use_mma {
                        emit_msl_contraction_scalar(
                            &mut msl, &skname, *m, *k, *nsib, false, false,
                            *act_dtype, *weight_dtype, *weight_layout, false, false, &[],
                        );
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},{},1|th=16,16,1|smem=0|args={},{},{}\n",
                            skname, (*nsib + 15) / 16, (*m + 15) / 16, eff_a, wsib, osib
                        ));
                    } else if *m <= 8 {
                        emit_msl_gemv_vectorized(
                            &mut msl, &skname, *m, *k, *nsib, *act_dtype, *weight_dtype,
                            *weight_layout, prologue.as_ref(), false, false, &[], sib_sched,
                        );
                        let args = build_contraction_args_gemv(
                            &eff_a, wsib, prologue.as_ref().map(|p| p.weight.as_str()), None, &[], osib,
                        );
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},{},1|th={},1,1|smem=0|args={}\n",
                            skname, (*nsib + sib_sched.num_sgs - 1) / sib_sched.num_sgs, *m,
                            sib_sched.num_sgs * 32, args.join(",")
                        ));
                    } else {
                        emit_msl_amx_gemm(
                            &mut msl, &skname, *m, *k, *nsib, false, false,
                            *act_dtype, *weight_layout, false, false, &[], sib_sched,
                        );
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},{},1|th={},1,1|smem=0|args={},{},{}\n",
                            skname, (*nsib + sib_sched.bn - 1) / sib_sched.bn,
                            (*m + sib_sched.bm - 1) / sib_sched.bm,
                            sib_sched.num_sgs * 32, eff_a, wsib, osib
                        ));
                    }
                }
            }
            TileStage::RowReduce { name, op, x, weight, rows, cols, dtype, epilogue, out, vectorized, .. } => {
                emit_msl_row_reduce(&mut msl, name, *op, *rows, *cols, *dtype, epilogue, *vectorized);
                let mut args = vec![x.clone()];
                if let Some(w) = weight { args.push(w.clone()); }
                push_epilogue_arg_names(epilogue, &mut args);
                args.push(out.clone());
                let tx = if *vectorized { 128 } else { 64 };
                plan.push_str(&format!(
                    "DISPATCH|{}|tg={},1,1|th={},1,1|smem=0|args={}\n",
                    name, rows, tx, args.join(",")
                ));
            }
            TileStage::Elementwise { name, inputs, ops, numel, dtype, out, vectorized, streaming_cache, .. } => {
                let use_stream_burst = *streaming_cache
                    && *vectorized
                    && *numel % 16 == 0
                    && matches!(*dtype, IrDType::F32 | IrDType::F16);
                if use_stream_burst {
                    emit_msl_elementwise_streaming(&mut msl, name, inputs.len(), ops, *numel, *dtype);
                } else {
                    emit_msl_elementwise(&mut msl, name, inputs.len(), ops, *numel, *dtype, *vectorized);
                }
                let mut args = inputs.clone();
                args.push(out.clone());
                let elems_per_thr = if use_stream_burst {
                    16
                } else if *vectorized && *numel % 4 == 0 {
                    4
                } else {
                    1
                };
                let n_thrs = (*numel + elems_per_thr - 1) / elems_per_thr;
                let tgx = (n_thrs + 255) / 256;
                plan.push_str(&format!(
                    "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={}\n",
                    name, tgx, args.join(",")
                ));
            }
            TileStage::Rotary { name, x, rows, cols, dtype, out } => {
                use crate::tensor_graph::dense::{rope_shader, Target};
                msl.push_str(&rope_shader(Target::Metal, name, *rows, *cols, dtype.msl_ty()));
                plan.push_str(&format!("DISPATCH|{name}|tg={},1,1|th=256,1,1|smem=0|args={x},{out}\n", (rows * cols).div_ceil(256)));
            }
            TileStage::AttentionStage { name, q, k, v, seq, q_dim, kv_dim, dtype, causal, online_tiled, use_mma, out, naive_scores_scratch, fused_rope, .. } => {
                use crate::tensor_graph::dense::{head_width, Attention, Target};
                let head_dim = head_width(*kv_dim);
                // The 64-wide tiled path loads K/V as eight binary16 words per uint4.
                if *fused_rope || head_dim != 64 || *dtype != IrDType::F16 {
                    msl.push_str(&Attention { name, seq: *seq, query: *q_dim, kv: *kv_dim,
                        ty: dtype.msl_ty(), rope: *fused_rope, causal: *causal }.shader(Target::Metal, false));
                    plan.push_str(&format!("DISPATCH|{name}|tg={seq},{},1|th=32,1,1|smem=0|args={q},{k},{v},{out}\n", q_dim / head_dim));
                    continue;
                }
                let n_heads = (*q_dim / head_dim).max(1);
                let n_kv = (*kv_dim / head_dim).max(1);
                let can_mma_fa = *online_tiled
                    && *use_mma
                    && *dtype == IrDType::F16
                    && (head_dim == 64 || head_dim == 128)
                    && *q_dim % 8 == 0
                    && *kv_dim % 8 == 0;
                if can_mma_fa {
                    // Hardware AMX `simdgroup_half8x8` FlashAttention-2 (Br=32, Bc=32, 4 SGs, 15.4 KB < 16 KB -> 2 TGs/core,
                    // ZERO register spill, 2 barriers/iter, exp2 SFU, float4/half4 Softmax, simd_any rescale skip!)
                    emit_msl_flash_attention_mma(&mut msl, name, *seq, n_heads, n_kv, head_dim, *dtype, *causal);
                    let tgx = (*seq + 31) / 32;
                    let tgy = n_heads;
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=128,1,1|smem=0|args={},{},{},{}\n",
                        name, tgx, tgy, q, k, v, out
                    ));
                } else if *online_tiled {
                    emit_msl_flash_attention(&mut msl, name, *seq, n_heads, n_kv, head_dim, *dtype, *causal);
                    // 8 simdgroups (256 threads) cooperatively load K/V once for 8 query rows -> 2x-4x less K/V bandwidth!
                    let tgx = (*seq + 7) / 8;
                    let tgy = n_heads;
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=256,1,1|smem=0|args={},{},{},{}\n",
                        name, tgx, tgy, q, k, v, out
                    ));
                } else {
                    let sc_buf = naive_scores_scratch.clone().unwrap_or_else(|| format!("__scores_{}", name));
                    let k1 = format!("{}_qk_soft", name);
                    let k2 = format!("{}_pv", name);
                    emit_msl_naive_attention(&mut msl, &k1, &k2, *seq, n_heads, n_kv, head_dim, *dtype, *causal);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=128,1,1|smem=0|args={},{},{}\n",
                        k1, *seq, n_heads, q, k, sc_buf
                    ));
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=64,1,1|smem=0|args={},{},{}\n",
                        k2, *seq, n_heads, sc_buf, v, out
                    ));
                }
            }
            TileStage::RaggedContraction { name, a, b, m_padded, m_valid, k, n, dtype, weight_layout, compact_enabled, schedule, out, .. } => {
                let eff_m = if *compact_enabled { *m_valid } else { *m_padded };
                let mut sc = *schedule;
                sc.split_k = 1;
                if sc.use_mma && eff_m >= 16 {
                    emit_msl_amx_gemm(&mut msl, name, eff_m, *k, *n, false, false, *dtype, *weight_layout, false, false, &[], sc);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th={},1,1|smem=0|args={},{},{}\n",
                        name, (*n + sc.bn - 1) / sc.bn, (eff_m + sc.bm - 1) / sc.bm, sc.num_sgs * 32, a, b, out
                    ));
                } else {
                    emit_msl_contraction_scalar(&mut msl, name, eff_m, *k, *n, false, false, *dtype, *dtype, *weight_layout, false, false, &[]);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=16,16,1|smem=0|args={},{},{}\n",
                        name, (*n + 15) / 16, (eff_m + 15) / 16, a, b, out
                    ));
                }
            }
            TileStage::BlockSparseContraction { name, a, b, m, k, n, block_size, density_pct, dtype, weight_layout, sparse_enabled, schedule, out, .. } => {
                let mut sc = *schedule;
                sc.split_k = 1;
                if *sparse_enabled && sc.use_mma {
                    emit_msl_block_sparse_amx(&mut msl, name, *m, *k, *n, *block_size, *density_pct, *dtype, *weight_layout, sc);
                    let use_bsr64 = *weight_layout == LayoutTag::Bsr32NK && *dtype == IrDType::F16 && *m % 64 == 0 && *n % 32 == 0 && *k % 32 == 0;
                    let tiles_m = if use_bsr64 { *m / 64 } else { (*m + 31) / 32 };
                    let tiles_n = (*n + 31) / 32;
                    // Persistent work-stealing grid saturating all 40 cores!
                    let n_work = tiles_m * tiles_n;
                    let persistent_tgs = n_work.min(160);
                    let ctr_buf = format!("__sp_ctr_{}", name);
                    plan.push_str(&format!("ZERO_SCRATCH|{}|64\n", ctr_buf));
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},1,1|th=128,1,1|smem=0|args={},{},{},{}\n",
                        name, persistent_tgs, a, b, ctr_buf, out
                    ));
                } else if sc.use_mma {
                    emit_msl_amx_gemm(&mut msl, name, *m, *k, *n, false, false, *dtype, *weight_layout, false, false, &[], sc);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th={},1,1|smem=0|args={},{},{}\n",
                        name, (*n + sc.bn - 1) / sc.bn, (*m + sc.bm - 1) / sc.bm, sc.num_sgs * 32, a, b, out
                    ));
                } else {
                    emit_msl_contraction_scalar(&mut msl, name, *m, *k, *n, false, false, *dtype, *dtype, *weight_layout, false, false, &[]);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=16,16,1|smem=0|args={},{},{}\n",
                        name, (*n + 15) / 16, (*m + 15) / 16, a, b, out
                    ));
                }
            }
            TileStage::TransposeStage { name, x, rows, cols, dtype, out, .. } => {
                let mt = dtype.msl_ty();
                msl.push_str(&format!(
                    "kernel void {name}(device const {mt}* x [[buffer(0)]], device {mt}* out [[buffer(1)]], uint2 gid [[thread_position_in_grid]]) {{\n\
                     \tif (gid.y < {rows}u && gid.x < {cols}u) out[gid.x * {rows}u + gid.y] = x[gid.y * {cols}u + gid.x];\n\
                     }}\n\n"
                ));
                plan.push_str(&format!(
                    "DISPATCH|{}|tg={},{},1|th=16,16,1|smem=0|args={},{}\n",
                    name, (*cols + 15) / 16, (*rows + 15) / 16, x, out
                ));
            }
            TileStage::CollectiveStage { name, kind, x, numel, dtype, devices, out, .. } => {
                // Single-host Metal simulation for SPMD Collectives (AllReduce / ZeRO-1 ReduceScatter / AllGather)
                let mt = dtype.msl_ty();
                let is_zero1_ag = matches!(kind, CollectiveKind::AllGather) && *devices > 1 && x.ends_with("_zero1_shard");
                if is_zero1_ag {
                    // When ZeRO-1 AdamW donated `param`, `out` already aliases `param` (1-thread sync on single host!)
                    msl.push_str(&format!(
                        "kernel void {name}(device const {mt}* x [[buffer(0)]], device {mt}* out [[buffer(1)]], uint gid [[thread_position_in_grid]]) {{\n\
                         \tif (gid == 0u) {{ (void)x; (void)out; }}\n\
                         }}\n\n"
                    ));
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg=1,1,1|th=32,1,1|smem=0|args={},{}\n",
                        name, x, out
                    ));
                } else {
                    let eff_n = if matches!(kind, CollectiveKind::ReduceScatter) && *devices > 1 {
                        (*numel / *devices).max(1)
                    } else {
                        *numel
                    };
                    if eff_n % 4 == 0 && (*dtype == IrDType::F32 || *dtype == IrDType::F16) {
                        let vt = if *dtype == IrDType::F32 { "float4" } else { "half4" };
                        let n4 = eff_n / 4;
                        msl.push_str(&format!(
                            "kernel void {name}(device const {vt}* x [[buffer(0)]], device {vt}* out [[buffer(1)]], uint gid [[thread_position_in_grid]]) {{\n\
                             \tif (gid < {n4}u) out[gid] = x[gid];\n\
                             }}\n\n"
                        ));
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{}\n",
                            name, (n4 + 255) / 256, x, out
                        ));
                    } else {
                        msl.push_str(&format!(
                            "kernel void {name}(device const {mt}* x [[buffer(0)]], device {mt}* out [[buffer(1)]], uint gid [[thread_position_in_grid]]) {{\n\
                             \tif (gid < {eff_n}u) out[gid] = x[gid];\n\
                             }}\n\n"
                        ));
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{}\n",
                            name, (eff_n + 255) / 256, x, out
                        ));
                    }
                }
            }
            TileStage::ConcatContraction { stage_id, name, a, weights, m, k, n_per, total_n, dtype, packed_enabled, schedule, out } => {
                let mut sc = *schedule;
                sc.split_k = 1;
                if *packed_enabled {
                    // Facility #2: Pack `[W0 || W1 || W2]` into ONE contiguous `[total_n, k]` buffer at load time -> 1 wide 64x64 AMX GEMM!
                    let packed_w = format!("__hpack_{}", stage_id);
                    plan.push_str(&format!(
                        "CONCAT_NK|{}|{}|{}|{}\n",
                        packed_w, k, n_per, weights.join(",")
                    ));
                    emit_msl_amx_gemm(&mut msl, name, *m, *k, *total_n, false, false, *dtype, LayoutTag::ColMajorNK, false, false, &[], sc);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th={},1,1|smem=0|args={},{},{}\n",
                        name, (*total_n + sc.bn - 1) / sc.bn, (*m + sc.bm - 1) / sc.bm, sc.num_sgs * 32, a, packed_w, out
                    ));
                } else {
                    // Unpacked baseline: N separate GEMMs writing strided column slices of `out[m, total_n]`!
                    for (wi, wname) in weights.iter().enumerate() {
                        let kslice = format!("{}_w{}", name, wi);
                        let col_off = wi * (*n_per);
                        emit_msl_amx_gemm_col_slice(&mut msl, &kslice, *m, *k, *n_per, *total_n, col_off, *dtype, sc);
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},{},1|th={},1,1|smem=0|args={},{},{}\n",
                            kslice, (*n_per + sc.bn - 1) / sc.bn, (*m + sc.bm - 1) / sc.bm, sc.num_sgs * 32, a, wname, out
                        ));
                    }
                }
            }
            TileStage::InPlaceAdamW { stage_id, name, param, grad, m, v, numel, dtype, donate_enabled, stochastic_round, streaming_cache: _, zero1_shards, out } => {
                let eff_numel = (*numel / (*zero1_shards).max(1)).max(1);
                // Keep 1x 128-bit `float4`/`half4` per thread on Apple Silicon Metal (hits 489 GB/s = 100% DRAM
                // without 4x-unroll register pressure; CUDA lowers `streaming_cache` to `__ldcs`/`__stcs`!).
                let use_burst = false;
                emit_msl_adamw(&mut msl, name, eff_numel, *dtype, *donate_enabled, *stochastic_round, use_burst);
                let elems_per_thr = if use_burst { 16 } else { 4 };
                let n_thrs = (eff_numel + elems_per_thr - 1) / elems_per_thr;
                let tgx = (n_thrs + 255) / 256;
                let sr_suffix = if *stochastic_round { ",__sr_seed" } else { "" };
                if *donate_enabled {
                    // Facility #3/#11/#13: Zero-Copy Buffer Donation (`out` aliases `param`, `m`/`v` updated in-place -> 0 B extra VRAM!)
                    plan.push_str("DONATE|0|0\n");
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{},{},{}{}\n",
                        name, tgx, param, grad, m, v, sr_suffix
                    ));
                } else {
                    let elem_b = dtype.bytes_f64() as usize;
                    let sz = ((eff_numel * elem_b) + 255) & !255;
                    let nm = format!("__adamw_nm_{}", stage_id);
                    let nv = format!("__adamw_nv_{}", stage_id);
                    plan.push_str(&format!("SCRATCH|{}|{}\nSCRATCH|{}|{}\n", nm, sz, nv, sz));
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{},{},{},{},{},{}{}\n",
                        name, tgx, param, grad, m, v, out, nm, nv, sr_suffix
                    ));
                }
            }
            TileStage::CrossEntropyStage { name, logits, targets, rows, vocab, padded_vocab, dtype, online_fused, donate_enabled, streaming_cache, scratch_probs, out, .. } => {
                if *online_fused {
                    // Facility #5/#10/#12: Single-Pass Online Monoid Cross-Entropy + Auto-Padded 128-bit (`50257->50304`)!
                    emit_msl_online_cross_entropy(&mut msl, name, *rows, *vocab, *padded_vocab, *dtype, *streaming_cache);
                    if *donate_enabled && *padded_vocab == *vocab {
                        plan.push_str("DONATE|0|0\n");
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{},{}\n",
                            name, rows, logits, targets, logits
                        ));
                    } else {
                        plan.push_str(&format!(
                            "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{},{}\n",
                            name, rows, logits, targets, out
                        ));
                    }
                } else {
                    let pb = scratch_probs.clone().unwrap_or_else(|| format!("__ce_probs_{}", name));
                    let k1 = format!("{}_probs", name);
                    let k2 = format!("{}_dlogits", name);
                    emit_msl_naive_cross_entropy(&mut msl, &k1, &k2, *rows, *vocab, *dtype);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{}\n",
                        k1, rows, logits, pb
                    ));
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{},{}\n",
                        k2, rows, pb, targets, out
                    ));
                }
            }
            TileStage::AmpQuantContraction { stage_id, name, x, nw, w, m, k, n, dtype, quant_enabled, weight_layout, schedule, out } => {
                let norm_tmp = format!("__amp_norm_{}", stage_id);
                let norm_k = format!("{}_norm", name);
                emit_msl_row_reduce(&mut msl, &norm_k, ReduceOp::RmsNorm, *m, *k, *dtype, &[], true);
                let nb = ((*m * *k * (dtype.bytes_f64() as usize)) + 255) & !255;
                plan.push_str(&format!("SCRATCH|{}|{}\n", norm_tmp, nb));
                plan.push_str(&format!(
                    "DISPATCH|{}|tg={},1,1|th=128,1,1|smem=0|args={},{},{}\n",
                    norm_k, m, x, nw, norm_tmp
                ));
                let mut sc = *schedule;
                sc.split_k = 1;
                if *quant_enabled && *weight_layout == LayoutTag::Int8RowScaleNK && *dtype == IrDType::F16 {
                    // Facility #6: W8A8/W8A16 INT8-Weight AMX Contraction (-50% weight DRAM + per-row dynamic scale epilogue!)
                    let (bm_w8, bn_w8) = if *m < 64 { (32usize, 32usize) } else { (64usize, 64usize) };
                    emit_msl_amx_w8_gemm(&mut msl, name, *m, *k, *n, bm_w8, bn_w8, sc);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=128,1,1|smem=0|args={},{},{}\n",
                        name, (*n + bn_w8 - 1) / bn_w8, (*m + bm_w8 - 1) / bm_w8, norm_tmp, w, out
                    ));
                } else {
                    emit_msl_amx_gemm(&mut msl, name, *m, *k, *n, false, false, *dtype, *weight_layout, false, false, &[], sc);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th={},1,1|smem=0|args={},{},{}\n",
                        name, (*n + sc.bn - 1) / sc.bn, (*m + sc.bm - 1) / sc.bm, sc.num_sgs * 32, norm_tmp, w, out
                    ));
                }
            }
            TileStage::DynBucketContraction { stage_id, name, a, b, max_m, k, n, dtype, weight_layout, bucket_enabled, tile_swizzle, out } => {
                let ctrl = format!("__dyn_ctrl_{}", stage_id);
                plan.push_str(&format!("DYN_CTRL|{}|{}\n", ctrl, max_m));
                if *bucket_enabled {
                    // Facility #7: 3-Bucket O(1) Multi-Version Dynamic Dispatch (ZERO padding, ZERO JIT recompile!)
                    let kb0 = format!("{}_b0_gemv", name);
                    let kb1 = format!("{}_b1_amx32", name);
                    let kb2 = format!("{}_b2_amx64", name);
                    emit_msl_dyn_gemv(&mut msl, &kb0, *k, *n, *dtype);
                    emit_msl_dyn_amx(&mut msl, &kb1, 32, 32, 32, *k, *n, *dtype, false);
                    emit_msl_dyn_amx(&mut msl, &kb2, 64, 64, 16, *k, *n, *dtype, *tile_swizzle);
                    plan.push_str(&format!(
                        "DYN_BUCKET|1|8|{}|tgx={}|tgy_mode=DYN_M|th=128,1,1|args={},{},{},{}\n",
                        kb0, (*n + 3) / 4, a, b, ctrl, out
                    ));
                    plan.push_str(&format!(
                        "DYN_BUCKET|9|64|{}|tgx={}|tgy_mode=CEIL32|th=128,1,1|args={},{},{},{}\n",
                        kb1, (*n + 31) / 32, a, b, ctrl, out
                    ));
                    plan.push_str(&format!(
                        "DYN_BUCKET|65|{}|{}|tgx={}|tgy_mode=CEIL64|th=128,1,1|args={},{},{},{}\n",
                        max_m, kb2, (*n + 63) / 64, a, b, ctrl, out
                    ));
                } else {
                    // Static padded baseline: ALWAYS launches full `max_m` rows!
                    let sc = TileSchedule {
                        bm: 64, bn: 64, bk: 16, num_sgs: 4, rows_per_sg: 1, split_k: 1,
                        double_buf: true, swizzle_pad: 8, use_mma: true, stream_k: false,
                        warp_specialized: true, tile_swizzle: *tile_swizzle,
                    };
                    emit_msl_amx_gemm(&mut msl, name, *max_m, *k, *n, false, false, *dtype, *weight_layout, false, false, &[], sc);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=128,1,1|smem=0|args={},{},{}\n",
                        name, (*n + 63) / 64, (*max_m + 63) / 64, a, b, out
                    ));
                }
            }
            TileStage::Conv2dStage { name, x, w, in_h, in_w, c_in, c_out, kh, kw, dtype, weight_layout, implicit_enabled, im2col_scratch, out, .. } => {
                let m = (*in_h) * (*in_w);
                let k_eff = (*c_in) * (*kh) * (*kw);
                if *implicit_enabled {
                    // Facility #8A: Zero-`im2col` Implicit GEMM 3x3 Conv2d AMX Kernel (0 KB im2col VRAM!)
                    emit_msl_implicit_conv2d_3x3(&mut msl, name, *in_h, *in_w, *c_in, *c_out, *dtype);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=128,1,1|smem=0|args={},{},{}\n",
                        name, (*c_out + 63) / 64, (m + 63) / 64, x, w, out
                    ));
                } else {
                    let sc_buf = im2col_scratch.clone().unwrap_or_else(|| format!("__im2col_{}", name));
                    let k_i2c = format!("{}_im2col", name);
                    let k_mm = format!("{}_gemm", name);
                    emit_msl_explicit_im2col_3x3(&mut msl, &k_i2c, *in_h, *in_w, *c_in, *dtype);
                    let sc = TileSchedule {
                        bm: 64, bn: 64, bk: 16, num_sgs: 4, rows_per_sg: 1, split_k: 1,
                        double_buf: true, swizzle_pad: 8, use_mma: true, stream_k: false,
                        warp_specialized: true, tile_swizzle: false,
                    };
                    emit_msl_amx_gemm(&mut msl, &k_mm, m, k_eff, *c_out, false, false, *dtype, *weight_layout, false, false, &[], sc);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{}\n",
                        k_i2c, (m * k_eff + 255) / 256, x, sc_buf
                    ));
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},{},1|th=128,1,1|smem=0|args={},{},{}\n",
                        k_mm, (*c_out + 63) / 64, (m + 63) / 64, sc_buf, w, out
                    ));
                }
            }
            TileStage::ParallelScanStage { name, a, b, batch, seq_len, dtype, parallel_enabled, out, .. } => {
                if *parallel_enabled {
                    // Facility #8B: 2-Level SIMD+TG Associative Parallel Prefix Scan (`O(log L)` depth, 128-bit float4!)
                    emit_msl_parallel_scan(&mut msl, name, *batch, *seq_len, *dtype);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},1,1|th=256,1,1|smem=0|args={},{},{}\n",
                        name, batch, a, b, out
                    ));
                } else {
                    // Sequential O(L) baseline
                    emit_msl_sequential_scan(&mut msl, name, *batch, *seq_len, *dtype);
                    plan.push_str(&format!(
                        "DISPATCH|{}|tg={},1,1|th=64,1,1|smem=0|args={},{},{}\n",
                        name, (*batch + 63) / 64, a, b, out
                    ));
                }
            }
        }
    }
    plan.push_str("END_GRAPH\n");
    (msl, plan)
}


mod attention_ops;
mod contraction;
mod decode_moe_bwd;
mod tile_kernels;

use attention_ops::*;
use contraction::*;

pub use decode_moe_bwd::{
    TileFlashAttnBwdConfig, TileGqaDecodeConfig, TileMoeSwigluConfig,
    emit_tile_flash_attn_bwd_objc_header, emit_tile_gqa_decode_objc_header,
    emit_tile_moe_swiglu_objc_header,
};
pub use tile_kernels::{
    TileFlashAttnConfig, TileGemmF16Config, TileQ4GemvConfig, emit_tile_dynamic_rmsnorm_msl,
    emit_tile_flash_attn_kernel_body, emit_tile_flash_attn_msl, emit_tile_flash_attn_objc_header,
    emit_tile_gemm_f16_msl, emit_tile_gemm_f16_objc_header, emit_tile_q4_0_gemv_msl,
    emit_tile_q4_0_gemv_objc_header, emit_tile_rmsnorm_objc_header,
};
