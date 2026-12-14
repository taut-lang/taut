use super::*;
use std::fmt::Write as _;

pub fn emit_llvm_ir(program: &Program) -> Result<String, String> {
    emit_llvm_ir_with_build_options(program, &BuildOptions::default())
}

pub fn emit_llvm_ir_with_options(program: &Program, debug_info: bool) -> Result<String, String> {
    let mut opts = BuildOptions::default();
    opts.debug_info = debug_info;
    emit_llvm_ir_with_build_options(program, &opts)
}

pub fn emit_llvm_ir_with_build_options(
    program: &Program,
    opts: &BuildOptions,
) -> Result<String, String> {
    let (ir, _prepared, _stats) = emit_llvm_ir_and_prepared_with_stats(program, opts)?;
    Ok(ir)
}

pub fn emit_llvm_ir_with_mir_stats(
    program: &Program,
    opts: &BuildOptions,
) -> Result<(String, MirLlvmLoweringStats), String> {
    let (ir, _prepared, stats) = emit_llvm_ir_and_prepared_with_stats(program, opts)?;
    Ok((ir, stats))
}

pub(crate) fn emit_llvm_ir_and_prepared(
    program: &Program,
    opts: &BuildOptions,
) -> Result<(String, crate::lower_interfaces::PreparedProgram), String> {
    let (ir, prepared, _stats) = emit_llvm_ir_and_prepared_with_stats(program, opts)?;
    Ok((ir, prepared))
}

fn emit_llvm_ir_and_prepared_with_stats(
    program: &Program,
    opts: &BuildOptions,
) -> Result<
    (
        String,
        crate::lower_interfaces::PreparedProgram,
        MirLlvmLoweringStats,
    ),
    String,
> {
    let (mut units, prepared, stats) = emit_llvm_ir_units_inner(program, opts, false)?;
    Ok((
        units.pop().map(|(_, ir)| ir).unwrap_or_default(),
        prepared,
        stats,
    ))
}

pub fn emit_llvm_ir_units_with_build_options(
    program: &Program,
    opts: &BuildOptions,
    split_by_package: bool,
) -> Result<Vec<(u32, String)>, String> {
    let (units, _prepared, _stats) = emit_llvm_ir_units_inner(program, opts, split_by_package)?;
    Ok(units)
}

fn emit_llvm_ir_units_inner(
    program: &Program,
    opts: &BuildOptions,
    split_by_package: bool,
) -> Result<
    (
        Vec<(u32, String)>,
        crate::lower_interfaces::PreparedProgram,
        MirLlvmLoweringStats,
    ),
    String,
> {
    let debug_info = opts.debug_info;
    let proved_safe_indices = &opts.proved_safe_indices;
    let proved_no_overflow = &opts.proved_no_overflow;
    let proved_nonzero_divs = &opts.proved_nonzero_divs;
    let non_escaping_vars = &opts.non_escaping_vars;
    let stack_promotable_vars = &opts.stack_promotable_vars;
    let last_use_move_nodes = &opts.last_use_move_nodes;
    let checked_overflow = opts.checked_overflow;
    let target_triple = opts
        .target_triple
        .as_deref()
        .or_else(|| opts.resolved_target.as_ref().map(|t| t.llvm_target.as_str()));
    let fallback_rep = if opts.verified_mir.is_none() {
        Some(taut_verify::check_program(program))
    } else {
        None
    };
    let effective_mir = opts
        .verified_mir
        .as_ref()
        .or_else(|| fallback_rep.as_ref().map(|r| &r.mir));
    let gpu_analysis = effective_mir.map(|m| m.gpu_analysis()).unwrap_or_default();
    let prepared = crate::lower_interfaces::prepare_program_for_codegen_with_hir(
        program,
        effective_mir.map(|m| &m.infallible_casts),
        effective_mir.map(|m| &m.hir),
        |p| crate::gpu_shader::inline_embedded_gpu_shaders_with_analysis(p, &gpu_analysis),
    )?;
    let program = &prepared.program;
    let layouts = LayoutTable::compute(&prepared);
    let text_cmp_nodes: &BTreeSet<NodeId> = effective_mir
        .map(|m| &m.hir.text_cmp_nodes)
        .unwrap_or(&EMPTY_TEXT_CMP_NODES);
    let prepared_ssa_mir: Option<taut_mir::MirProgram> = if opts.use_mir_llvm_lowering {
        let hints = taut_mir::MirProofHints {
            proved_safe_indices: proved_safe_indices.clone(),
            proved_no_overflow: proved_no_overflow.clone(),
            proved_nonzero_divs: proved_nonzero_divs.clone(),
            stack_promotable_vars: stack_promotable_vars.clone(),
            arena_verified_fns: BTreeSet::new(),
            fip_verified_fns: BTreeSet::new(),
            text_cmp_nodes: text_cmp_nodes.clone(),
        };
        Some(taut_mir::lower_program_to_ssa_mir(program, &hints))
    } else {
        None
    };
    let effective_last_use_move_nodes = if last_use_move_nodes.is_empty() {
        prepared_ssa_mir
            .as_ref()
            .map(taut_mir::collect_last_use_move_nodes)
            .unwrap_or_default()
    } else {
        last_use_move_nodes.clone()
    };
    let ownership = OwnershipPlan::from_parts(
        non_escaping_vars.clone(),
        stack_promotable_vars.clone(),
        effective_last_use_move_nodes,
        &layouts,
    );
    let non_escaping_vars = &ownership.non_escaping_vars;
    let stack_promotable_vars = &ownership.stack_promotable_vars;
    let last_use_move_nodes = &ownership.last_use_move_nodes;
    let LayoutTable {
        layout_engine,
        alias_preds: _,
        alias_bases,
        record_names,
        enum_names,
        records,
        field_to_idx,
        enum_tags,
        enum_variants,
        extern_fns,
    } = layouts;
    let vtable_ifaces: BTreeMap<String, String> = prepared
        .vtables
        .iter()
        .map(|v| (v.sym_name.clone(), v.interface.clone()))
        .collect();
    let mut static_global_sections: BTreeMap<String, String> = BTreeMap::new();
    let mut static_global_cstrs: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut llvm_used_syms: Vec<String> = Vec::new();
    let mut const_str_lits: BTreeMap<String, String> = BTreeMap::new();
    let mut rodata_arrays: BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec> =
        BTreeMap::new();
    let static_globals: BTreeMap<String, (String, TypeExpr, StaticStorage, i64)> = {
        let mut m = BTreeMap::new();
        for item in &program.items {
            if let Item::Const(c) = item {
                if c.is_mutable_static() {
                    let sym = format!("taut_static_{}", sanitize(&c.name));
                    if let Some(sec) = taut_syntax::codegen_link_section_attr(&c.attrs) {
                        static_global_sections.insert(sym.clone(), sec.to_string());
                    }
                    if taut_syntax::has_codegen_used_attr(&c.attrs) {
                        llvm_used_syms.push(format!("@{}", sym));
                    }
                    if let Some(cbytes) = c.value.as_static_cstr_bytes() {
                        static_global_cstrs.insert(sym.clone(), cbytes.to_vec());
                    }
                    m.insert(
                        c.name.clone(),
                        (sym, c.ty.clone(), c.storage, c.value.eval_static_init_bits()),
                    );
                } else if let Some(s) = taut_syntax::ast_helpers::expr_as_str_lit(&c.value) {
                    const_str_lits.insert(c.name.clone(), s.to_string());
                } else if let Some(spec) = taut_syntax::ast_helpers::extract_rodata_array_spec(c) {
                    rodata_arrays.insert(c.name.clone(), spec);
                }
            }
        }
        m
    };
    let dyn_interfaces = &prepared.dyn_interfaces;

    let mut sync_fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Fn(f) if !f.is_async && f.type_params.is_empty() => Some(f),
            _ => None,
        })
        .collect();
    let mut async_fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Fn(f) if f.is_async && f.type_params.is_empty() => Some(f),
            _ => None,
        })
        .collect();

    // B1: Reachable-function dead-code pruning BEFORE LLVM IR emission for executable builds.
    // Eliminates ~85-95% of unused imported stdlib functions before interproc analysis & clang!
    let is_freestanding = opts
        .resolved_target
        .as_ref()
        .is_some_and(|t| t.freestanding)
        || opts.target_triple.as_deref().is_some_and(|t| {
            t.contains("-none-")
                || t.ends_with("-none")
                || t.contains("freestanding")
                || t.contains("baremetal")
        });
    let is_wasm_target = opts
        .target_triple
        .as_deref()
        .is_some_and(|t| t.starts_with("wasm"))
        || opts
            .resolved_target
            .as_ref()
            .is_some_and(|t| t.arch.starts_with("wasm"));
    let has_entry_root = !opts.test_harness_fns.is_empty()
        || sync_fns.iter().any(|f| f.name == "main")
        || async_fns.iter().any(|f| f.name == "main");
    let prune_no_runtime_obj_std = opts.output_kind == OutputKind::Object
        && opts.no_runtime
        && !program.source_files.is_empty();
    let prune_dead_fns = (opts.output_kind == OutputKind::Executable
        && !is_freestanding
        && !is_wasm_target
        && has_entry_root)
        || prune_no_runtime_obj_std;
    let mut reachable_vtables: Option<BTreeSet<String>> = None;
    if prune_dead_fns {
        let is_std_file = |file_id: u32| -> bool {
            program.source_files.get(file_id as usize).is_some_and(|sf| {
                sf.starts_with("<std:")
                    || sf.starts_with("std/")
                    || sf.starts_with("std\\")
                    || sf.contains("/std/")
                    || sf.contains("\\std\\")
            })
        };
        let mut roots: BTreeSet<String> = BTreeSet::new();
        roots.insert("main".to_string());
        for t in &opts.test_harness_fns {
            roots.insert(t.clone());
        }
        if !prune_no_runtime_obj_std {
            for ds in &prepared.drop_impls {
                roots.insert(ds.fn_name.clone());
            }
        }
        for cb in &prepared.c_callbacks {
            roots.insert(cb.clone());
        }
        let has_explicit_obj_roots = prune_no_runtime_obj_std
            && sync_fns.iter().chain(async_fns.iter()).any(|f| {
                f.name == "main"
                    || extract_export_name(&f.attrs, &f.name).is_some()
                    || taut_syntax::has_codegen_used_attr(&f.attrs)
            });
        for f in sync_fns.iter().chain(async_fns.iter()) {
            let is_synth_hosted_derive = f.name.starts_with("__m__")
                && (f.name.ends_with("__from_tag") || f.name.ends_with("__name"));
            if extract_export_name(&f.attrs, &f.name).is_some()
                || taut_syntax::has_codegen_used_attr(&f.attrs)
                || (prune_no_runtime_obj_std
                    && !has_explicit_obj_roots
                    && !is_std_file(f.span.file_id)
                    && !is_synth_hosted_derive)
            {
                roots.insert(f.name.clone());
            }
        }
        let vtable_by_sym: BTreeMap<&str, &[String]> = prepared
            .vtables
            .iter()
            .map(|vt| (vt.sym_name.as_str(), vt.fn_names.as_slice()))
            .collect();
        let (reachable, used_vts) =
            compute_reachable_fn_names(&sync_fns, &async_fns, &records, &vtable_by_sym, roots);
        sync_fns.retain(|f| reachable.contains(&f.name));
        async_fns.retain(|f| reachable.contains(&f.name));
        reachable_vtables = Some(used_vts);
    }

    let mut fn_metas: BTreeMap<String, LlvmFnMeta> = BTreeMap::new();
    let mut syscall_map: BTreeMap<String, &'static str> = BTreeMap::new();
    for spec in CORE_SYSCALLS {
        if !spec.c_symbol.is_empty() {
            syscall_map.insert(spec.taut_name.to_string(), spec.c_symbol);
        }
        fn_metas.insert(
            spec.taut_name.to_string(),
            LlvmFnMeta {
                params_inout: vec![false; spec.arity],
                param_tys: vec![named_ty("Any"); spec.arity],
                ret_ty: Some(parse_syscall_ret_ty(spec.ret_ty)),
                returns_rc: spec.returns_rc,
            },
        );
    }
    let target_is_macho = if let Some(rt) = &opts.resolved_target {
        rt.is_apple()
    } else if let Some(triple) = target_triple {
        triple.contains("-apple-") || triple.contains("darwin") || triple.contains("macos")
    } else {
        cfg!(target_os = "macos")
    };
    let c_abi_arch = CAbiArch::from_triple(target_triple);
    // Match Clang / Rust's baseline Apple Silicon Darwin ABI CPU (`apple-m1`) on macOS/iOS arm64
    // so Apple `ld64` ThinLTO post-link passes preserve Apple Silicon interleaving & vector tuning
    // instead of degrading raw `.ll` functions to `generic` arm64.
    let fn_target_cpu: Option<&'static str> = if let Some(rt) = &opts.resolved_target {
        if rt.is_apple() && (rt.arch == "arm64" || rt.arch == "aarch64") {
            Some("apple-m1")
        } else {
            None
        }
    } else if let Some(triple) = target_triple {
        if triple.contains("-apple-")
            && (triple.starts_with("arm64") || triple.starts_with("aarch64"))
        {
            Some("apple-m1")
        } else {
            None
        }
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Some("apple-m1")
    } else {
        None
    };
    // DEF-77: Attach `"no-builtins"` on freestanding targets and `--lib obj --no-runtime` builds so
    // LLVM `LoopIdiomRecognize` / `MemCpyOpt` never rewrite zero-init or copy loops into external
    // `@memset`/`@memcpy`/`@memmove`/`@strlen` libcalls (while keeping hosted `SharedLib` <->
    // `StaticLib --no-runtime` CGU object cache keys identical).
    let no_builtins_attr =
        is_freestanding || (opts.no_runtime && opts.output_kind == OutputKind::Object);
    let has_fn_attr_group = fn_target_cpu.is_some() || no_builtins_attr;
    for f in &sync_fns {
        if let Some(ef) = extern_fns.get(&f.name) {
            let f_rc = f
                .ret_ty
                .as_ref()
                .is_some_and(|t| is_rc_type_expr(t, &alias_bases, &record_names, &enum_names));
            let ef_rc = ef
                .ret_ty
                .as_ref()
                .is_some_and(|rt| c_struct_layout_of_ty(rt, &alias_bases, &records).is_some());
            if f_rc != ef_rc {
                return Err(format!(
                    "FAIL-CLOSED: Perceus RC ownership collision between `extern \"C\" fn {}` (rc={}) and Taut `fn {}` (rc={}); isolate them in separate packages or rename one declaration",
                    ef.name, ef_rc, f.name, f_rc
                ));
            }
        }
        // User-defined Taut functions always shadow CORE_SYSCALLS intrinsics (`DEF-65`).
        syscall_map.remove(&f.name);
        fn_metas.insert(
            f.name.clone(),
            LlvmFnMeta {
                params_inout: f.params.iter().map(|p| p.is_inout).collect(),
                param_tys: f.params.iter().map(|p| p.ty.clone()).collect(),
                ret_ty: f.ret_ty.clone(),
                returns_rc: f.ret_ty.as_ref().is_some_and(|t| {
                    is_rc_type_expr(t, &alias_bases, &record_names, &enum_names)
                }),
            },
        );
    }
    for f in &async_fns {
        // User-defined Taut functions always shadow CORE_SYSCALLS intrinsics (`DEF-65`).
        syscall_map.remove(&f.name);
        fn_metas.insert(
            f.name.clone(),
            LlvmFnMeta {
                params_inout: vec![false; f.params.len()],
                param_tys: f.params.iter().map(|p| p.ty.clone()).collect(),
                ret_ty: f.ret_ty.clone(),
                returns_rc: true,
            },
        );
    }
    for (ename, ef) in &extern_fns {
        let ret_is_cstruct = ef
            .ret_ty
            .as_ref()
            .is_some_and(|rt| c_struct_layout_of_ty(rt, &alias_bases, &records).is_some());
        // User-defined `extern "C"` declarations also shadow CORE_SYSCALLS intrinsics (`DEF-65`).
        syscall_map.remove(ename);
        fn_metas.insert(
            ename.clone(),
            LlvmFnMeta {
                params_inout: vec![false; ef.params.len()],
                param_tys: ef.params.iter().map(|p| p.ty.clone()).collect(),
                ret_ty: ef.ret_ty.clone(),
                returns_rc: ret_is_cstruct,
            },
        );
    }
    for (rname, layout) in &records {
        if !layout.fields.is_empty() && layout.c_layout.is_none() {
            fn_metas.insert(
                format!("{}__parse", rname),
                LlvmFnMeta {
                    params_inout: vec![false; layout.fields.len()],
                    param_tys: layout.fields.iter().map(|f| f.ty.clone()).collect(),
                    ret_ty: Some(generic_ty("Result", vec![named_ty(rname), named_ty("Int")])),
                    returns_rc: true,
                },
            );
        }
    }

    let mut string_globals: Vec<(String, String)> = Vec::new();
    let mut string_intern: BTreeMap<String, String> = BTreeMap::new();
    let mut unit_enum_tags: BTreeSet<i64> = BTreeSet::new();
    let mut fn_defs = String::new();

    // DWARF debug info metadata builder (allocated IDs >= 100 so TBAA !0..!10 stay untouched!)
    let mut next_md_id: u32 = 110;
    let mut dbg_files: Vec<(u32, String, String)> = Vec::new();
    if debug_info {
        let files = if program.source_files.is_empty() {
            vec!["main.taut".to_string()]
        } else {
            program.source_files.clone()
        };
        for fpath in files {
            let p = Path::new(&fpath);
            let fname = p
                .file_name()
                .map(|s| s.to_string_lossy().to_string())
                .unwrap_or_else(|| fpath.clone());
            let dir = p
                .parent()
                .map(|d| d.to_string_lossy().to_string())
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| ".".to_string());
            let fid = next_md_id;
            next_md_id += 1;
            dbg_files.push((fid, fname, dir));
        }
    }
    let dbg_unit_md_start = next_md_id;

    let mut drop_registrations: Vec<(i64, String, bool)> = Vec::new();
    let mut drop_tags: BTreeSet<i64> = BTreeSet::new();
    for ds in &prepared.drop_impls {
        if !fn_metas.contains_key(&ds.fn_name) {
            continue;
        }
        if let Some(rl) = records.get(&ds.target_type) {
            if rl.c_layout.is_none() {
                drop_tags.insert(rl.tag);
                drop_registrations.push((rl.tag, ds.fn_name.clone(), ds.is_inout_self));
            }
        }
        for (vname, vl) in &enum_variants {
            if !vname.contains('.') && vl.enum_name == ds.target_type {
                if let Some(&vtag) = enum_tags.get(vname) {
                    drop_tags.insert(vtag);
                    drop_registrations.push((vtag, ds.fn_name.clone(), ds.is_inout_self));
                }
            }
        }
    }

    // Module-level value-layout analysis:
    // 1. `non_escaping_pod_params`: `(fn_name, param_idx)` where a POD record param is ONLY read via `.field`.
    // 2. `sret_pod_fns`: functions returning a small POD record (1..=8 scalar fields) eligible for zero-alloc `__sret`.
    // 3. `opt_unboxed_fns`: functions returning `Option[Scalar]` eligible for zero-alloc `{ i1, i64 }` `__opt_unboxed`.
    // 4. `opt_unboxed_methods`: resolved `Option[Scalar]` functions whose AST body is proven equivalent to
    //    `is_some`, `is_none`, or `unwrap_or` (never matched by symbol name alone).
    let mut non_escaping_pod_params: BTreeSet<(String, usize)> = BTreeSet::new();
    let mut sret_pod_fns: BTreeMap<String, LlvmRecordLayout> = BTreeMap::new();
    let mut opt_unboxed_fns: BTreeSet<String> = BTreeSet::new();
    let mut opt_unboxed_methods: BTreeMap<String, OptUnboxedMethodKind> = BTreeMap::new();
    for f in &sync_fns {
        for (pidx, p) in f.params.iter().enumerate() {
            if !p.is_inout
                && pod_record_layout_of_ty(&p.ty, &alias_bases, &records).is_some()
                && param_only_used_for_field_reads(&p.name, &f.body)
            {
                non_escaping_pod_params.insert((f.name.clone(), pidx));
            }
        }
        if f.name != "main"
            && f.type_params.is_empty()
            && extract_export_name(&f.attrs, &f.name).is_none()
            && !f.attrs.iter().any(|a| a.name == "mem.arena")
        {
            if let Some(rt) = &f.ret_ty {
                if let Some(lay) = pod_record_layout_of_ty(rt, &alias_bases, &records) {
                    sret_pod_fns.insert(f.name.clone(), lay);
                } else if option_scalar_elem_ty(rt, &alias_bases, &record_names, &enum_names).is_some()
                {
                    opt_unboxed_fns.insert(f.name.clone());
                }
            }
        }
        if let Some(kind) =
            classify_opt_unboxed_method(f, &alias_bases, &record_names, &enum_names)
        {
            opt_unboxed_methods.insert(f.name.clone(), kind);
        }
    }

    let interproc_uniqueness = compute_interproc_uniqueness(&sync_fns, &records, &alias_bases);

    // Also allow zero-alloc `__sret` for `fresh_unique_fns` returning small records WITH RC fields
    // (e.g., `Deque.new`, `MinHeap.new`, `Map.new`, `OrderedMap.new`, `CyclicGraph.new`) so callers
    // holding a provably non-escaping local container can stack-promote the outer header record into
    // CPU registers via LLVM SROA while still Perceus-freeing all RC fields on scope exit!
    loop {
        let mut added = false;
    for f in &sync_fns {
            if f.name == "main"
                || !f.type_params.is_empty()
                || sret_pod_fns.contains_key(&f.name)
                || !interproc_uniqueness.fresh_unique_fns.contains(&f.name)
                || extract_export_name(&f.attrs, &f.name).is_some()
                || f.attrs.iter().any(|a| a.name == "mem.arena")
            {
                continue;
            }
            let Some(rt) = &f.ret_ty else {
                continue;
            };
            let rt_base = resolve_alias_ty(rt, &alias_bases);
            let TypeExpr::Named { name: rname, .. } = &rt_base else {
                continue;
            };
            let Some(lay) = records.get(rname) else {
                continue;
            };
            if lay.c_layout.is_some()
                || lay.has_drop
                || lay.fields.is_empty()
                || lay.fields.len() > 8
                || lay.rc_mask == (RC_MASK_ALL as i64)
            {
                continue;
            }
            if fn_returns_only_record_lit_or_sret(f, lay.tag, lay.fields.len(), &sret_pod_fns) {
                sret_pod_fns.insert(f.name.clone(), lay.clone());
                added = true;
            }
        }
        if !added {
            break;
        }
    }

    struct IrUnitAcc {
        fn_defs: String,
        string_globals: Vec<(String, String)>,
        string_intern: BTreeMap<String, String>,
        unit_enum_tags: BTreeSet<i64>,
        rcmask_globals: Vec<(String, Vec<u64>)>,
        const_obj_globals: Vec<(String, i64, i64, i64, Vec<u8>)>,
        dbg_subprograms: Vec<(u32, String, String, u32, u32)>,
        dbg_locs: Vec<(u32, u32, u32, u32)>,
        next_md_id: u32,
    }

    let (sync_uids, async_uids, multi_unit, root_pkg_id) =
        super::rt_parallel::assign_fn_cgu_uids(&sync_fns, &async_fns, program, split_by_package);
    let mut unit_used_fns: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    for (f, &uid) in sync_fns.iter().zip(sync_uids.iter()).chain(async_fns.iter().zip(async_uids.iter())) {
        if taut_syntax::has_codegen_used_attr(&f.attrs) {
            unit_used_fns
                .entry(uid)
                .or_default()
                .push(format!("@taut_fn_{}", sanitize(&f.name)));
        }
    }
    let mut units: BTreeMap<u32, IrUnitAcc> = BTreeMap::new();
    fn get_unit<'a>(
        units: &'a mut BTreeMap<u32, IrUnitAcc>,
        pkg_id: u32,
        md_start: u32,
    ) -> &'a mut IrUnitAcc {
        units.entry(pkg_id).or_insert_with(|| IrUnitAcc {
            fn_defs: String::new(),
            string_globals: Vec::new(),
            string_intern: BTreeMap::new(),
            unit_enum_tags: BTreeSet::new(),
            rcmask_globals: Vec::new(),
            const_obj_globals: Vec::new(),
            dbg_subprograms: Vec::new(),
            dbg_locs: Vec::new(),
            next_md_id: md_start,
        })
    }
    let _ = get_unit(&mut units, root_pkg_id, dbg_unit_md_start);
    // Keep unused single-unit scratch vars eliminated cleanly
    let _ = (&mut fn_defs, &mut string_globals, &mut string_intern, &mut unit_enum_tags);

    let is_bare_target = opts.output_kind == OutputKind::Object
        || opts
            .resolved_target
            .as_ref()
            .is_some_and(|t| t.freestanding || t.is_wasm());
    let enable_trace_flag = !is_bare_target
        && !opts.optimize_size
        && !matches!(opts.opt_level.as_str(), "O3" | "-O3" | "Os" | "-Os" | "Oz" | "-Oz")
        || (!is_bare_target && debug_info);

    let mir_fn_map: BTreeMap<&str, &taut_mir::MirFunction> = prepared_ssa_mir
        .as_ref()
        .map(|mp| mp.functions.iter().map(|mf| (mf.name.as_str(), mf)).collect())
        .unwrap_or_default();

    let emit_sync_fn_into_unit = |f: &FnDecl,
                                  uid: u32,
                                  acc: &mut IrUnitAcc,
                                  lowered_mir: &mut Vec<String>,
                                  fallback_ast: &mut Vec<String>|
     -> Result<(), String> {
        let spfx = if multi_unit {
            format!(".u{}.str.", uid)
        } else {
            ".str.".to_string()
        };
        let sp_id = if debug_info {
            let id = acc.next_md_id;
            acc.next_md_id += 1;
            let file_md = dbg_files
                .get(f.span.file_id as usize)
                .or_else(|| dbg_files.first())
                .map(|(id, _, _)| *id)
                .unwrap_or(110);
            let line = f.span.line.max(1) as u32;
            acc.dbg_subprograms.push((
                id,
                f.name.clone(),
                format!("taut_fn_{}", sanitize(&f.name)),
                file_md,
                line,
            ));
            Some(id)
        } else {
            None
        };
        let mut cg = LlvmFnGen::new(
            &alias_bases,
            &records,
            &record_names,
            &enum_names,
            &field_to_idx,
            &enum_tags,
            &enum_variants,
            &fn_metas,
            &syscall_map,
            &layout_engine,
            &extern_fns,
            dyn_interfaces,
            &vtable_ifaces,
            proved_safe_indices,
            proved_no_overflow,
            non_escaping_vars,
            stack_promotable_vars,
            last_use_move_nodes,
            &non_escaping_pod_params,
            &sret_pod_fns,
            &opt_unboxed_fns,
            &opt_unboxed_methods,
            checked_overflow,
            &mut acc.string_globals,
            &mut acc.string_intern,
            &mut acc.unit_enum_tags,
            &mut acc.rcmask_globals,
            &mut acc.const_obj_globals,
            sp_id,
            &mut acc.dbg_locs,
            &mut acc.next_md_id,
        );
        cg.source_files = &program.source_files;
        cg.static_globals = &static_globals;
        cg.const_str_lits = &const_str_lits;
        cg.text_cmp_nodes = text_cmp_nodes;
        cg.proved_nonzero_divs = proved_nonzero_divs;
        cg.rodata_arrays = &rodata_arrays;
        cg.drop_tags = &drop_tags;
        cg.has_drops = !drop_registrations.is_empty();
        cg.c_abi_arch = c_abi_arch;
        cg.cross_unit_linkage = multi_unit;
        cg.lib_export_mode = matches!(opts.output_kind, OutputKind::StaticLib | OutputKind::SharedLib);
        cg.string_prefix = spfx.clone();
        cg.enable_trace = enable_trace_flag;
        cg.no_runtime = opts.no_runtime || is_freestanding;
        cg.target_cpu_attr = has_fn_attr_group;
        cg.target_is_macho = target_is_macho;
        cg.interproc_uniqueness = &interproc_uniqueness;
        let is_user_pub_method = !is_wasm_target
            && opts.output_kind != OutputKind::SharedLib
            && f.is_pub
            && f.name.starts_with("__m__")
            && (f.span.file_id == 0
                || program.file_packages.get(f.span.file_id as usize).copied() == Some(1)
                || program
                    .source_files
                    .get(f.span.file_id as usize)
                    .is_some_and(|p| {
                        !p.contains("/std/")
                            && !p.starts_with("std/")
                            && !p.contains("/packages/taut-")
                            && !p.starts_with("packages/taut-")
                    }));
        let mutable_static_names: BTreeSet<String> = static_globals.keys().cloned().collect();
        let mir_emitted = if !taut_mir::block_uses_raw_atomic_or_static(
            &f.body,
            &mutable_static_names,
        ) && let Some(mfn) = mir_fn_map.get(f.name.as_str())
        {
            mir_lower::try_emit_sync_fn_from_mir(f, mfn, is_user_pub_method, &mut cg)?
        } else {
            None
        };
        let fn_ir = match mir_emitted {
            Some(ir_txt) => {
                lowered_mir.push(f.name.clone());
                ir_txt
            }
            None => {
                fallback_ast.push(f.name.clone());
                cg.emit_sync_fn(f, is_user_pub_method)?
            }
        };
        acc.fn_defs.push_str(&fn_ir);
        acc.fn_defs.push('\n');
        if let Some(sret_lay) = sret_pod_fns.get(&f.name).cloned() {
            let mut cg_sret = LlvmFnGen::new(
                &alias_bases,
                &records,
                &record_names,
                &enum_names,
                &field_to_idx,
                &enum_tags,
                &enum_variants,
                &fn_metas,
                &syscall_map,
                &layout_engine,
                &extern_fns,
                dyn_interfaces,
                &vtable_ifaces,
                proved_safe_indices,
                proved_no_overflow,
                non_escaping_vars,
                stack_promotable_vars,
                last_use_move_nodes,
                &non_escaping_pod_params,
                &sret_pod_fns,
                &opt_unboxed_fns,
                &opt_unboxed_methods,
                checked_overflow,
                &mut acc.string_globals,
                &mut acc.string_intern,
                &mut acc.unit_enum_tags,
                &mut acc.rcmask_globals,
                &mut acc.const_obj_globals,
                None,
                &mut acc.dbg_locs,
                &mut acc.next_md_id,
            );
            cg_sret.static_globals = &static_globals;
            cg_sret.const_str_lits = &const_str_lits;
            cg_sret.text_cmp_nodes = text_cmp_nodes;
            cg_sret.proved_nonzero_divs = proved_nonzero_divs;
            cg_sret.drop_tags = &drop_tags;
            cg_sret.c_abi_arch = c_abi_arch;
            cg_sret.cross_unit_linkage = multi_unit;
            cg_sret.string_prefix = spfx.clone();
            cg_sret.target_cpu_attr = has_fn_attr_group;
            cg_sret.no_runtime = opts.no_runtime || is_freestanding;
            cg_sret.interproc_uniqueness = &interproc_uniqueness;
            acc.fn_defs.push_str(&cg_sret.emit_sret_pod_fn(f, &sret_lay)?);
            acc.fn_defs.push('\n');
        }
        if opt_unboxed_fns.contains(&f.name) {
            let mut cg_opt = LlvmFnGen::new(
                &alias_bases,
                &records,
                &record_names,
                &enum_names,
                &field_to_idx,
                &enum_tags,
                &enum_variants,
                &fn_metas,
                &syscall_map,
                &layout_engine,
                &extern_fns,
                dyn_interfaces,
                &vtable_ifaces,
                proved_safe_indices,
                proved_no_overflow,
                non_escaping_vars,
                stack_promotable_vars,
                last_use_move_nodes,
                &non_escaping_pod_params,
                &sret_pod_fns,
                &opt_unboxed_fns,
                &opt_unboxed_methods,
                checked_overflow,
                &mut acc.string_globals,
                &mut acc.string_intern,
                &mut acc.unit_enum_tags,
                &mut acc.rcmask_globals,
                &mut acc.const_obj_globals,
                None,
                &mut acc.dbg_locs,
                &mut acc.next_md_id,
            );
            cg_opt.static_globals = &static_globals;
            cg_opt.const_str_lits = &const_str_lits;
            cg_opt.text_cmp_nodes = text_cmp_nodes;
            cg_opt.proved_nonzero_divs = proved_nonzero_divs;
            cg_opt.drop_tags = &drop_tags;
            cg_opt.c_abi_arch = c_abi_arch;
            cg_opt.cross_unit_linkage = multi_unit;
            cg_opt.string_prefix = spfx.clone();
            cg_opt.target_cpu_attr = has_fn_attr_group;
            cg_opt.no_runtime = opts.no_runtime || is_freestanding;
            cg_opt.interproc_uniqueness = &interproc_uniqueness;
            acc.fn_defs.push_str(&cg_opt.emit_opt_unboxed_fn(f)?);
            acc.fn_defs.push('\n');
        }
        if let Some(cname) = extract_export_name(&f.attrs, &f.name) {
            let export_is_windows = target_triple.is_some_and(|t| {
                t.contains("windows") || t.contains("msvc") || t.contains("mingw")
            }) || (target_triple.is_none() && cfg!(target_os = "windows"));
            let export_link = if opts.output_kind == OutputKind::SharedLib && export_is_windows {
                "dllexport "
            } else {
                ""
            };
            acc.fn_defs.push_str(&emit_c_abi_wrapper(
                f,
                &cname,
                export_link,
                c_abi_arch,
                &alias_bases,
                &records,
                !drop_registrations.is_empty(),
                has_fn_attr_group,
            ));
            acc.fn_defs.push('\n');
        }
        if prepared.c_callbacks.contains(&f.name) {
            let ccb_sym = format!("__taut_ccb_{}", sanitize(&f.name));
            let ccb_link = if multi_unit { "hidden " } else { "internal " };
            acc.fn_defs.push_str(&emit_c_abi_wrapper(
                f,
                &ccb_sym,
                ccb_link,
                c_abi_arch,
                &alias_bases,
                &records,
                false,
                has_fn_attr_group,
            ));
            acc.fn_defs.push('\n');
        }
        Ok(())
    };

    let mut mir_stats = MirLlvmLoweringStats::default();
    if multi_unit && sync_fns.len() >= 16 {
        let mut by_uid: BTreeMap<u32, Vec<&FnDecl>> = BTreeMap::new();
        for (&f, &uid) in sync_fns.iter().zip(sync_uids.iter()) {
            by_uid.entry(uid).or_default().push(f);
        }
        let mut work_items: Vec<(u32, Vec<&FnDecl>)> = by_uid.into_iter().collect();
        // LPT ordering: emit largest packages first so straggler packages never stall tail latency.
        work_items.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
        let n_threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .clamp(1, 8)
            .min(work_items.len());
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let out_slots: Vec<std::sync::Mutex<Option<Result<(u32, IrUnitAcc, Vec<String>, Vec<String>), String>>>> =
            (0..work_items.len()).map(|_| std::sync::Mutex::new(None)).collect();
        let emit_ref = &emit_sync_fn_into_unit;
        let work_ref = &work_items;
        let slots_ref = &out_slots;
        std::thread::scope(|s| {
            for _ in 0..n_threads {
                let next_ref = &next_idx;
                s.spawn(move || loop {
                    let wi = next_ref.fetch_add(1, Ordering::Relaxed);
                    if wi >= work_ref.len() {
                        break;
                    }
                    let (uid, ref fns) = work_ref[wi];
                    let mut acc = IrUnitAcc {
                        fn_defs: String::with_capacity(fns.len() * 1024),
                        string_globals: Vec::new(),
                        string_intern: BTreeMap::new(),
                        unit_enum_tags: BTreeSet::new(),
                        rcmask_globals: Vec::new(),
                        const_obj_globals: Vec::new(),
                        dbg_subprograms: Vec::new(),
                        dbg_locs: Vec::new(),
                        next_md_id: dbg_unit_md_start,
                    };
                    let mut lowered_mir = Vec::new();
                    let mut fallback_ast = Vec::new();
                    let mut res = Ok(());
                    for &f in fns {
                        if let Err(e) = emit_ref(f, uid, &mut acc, &mut lowered_mir, &mut fallback_ast) {
                            res = Err(e);
                            break;
                        }
                    }
                    *slots_ref[wi].lock().unwrap() =
                        Some(res.map(|()| (uid, acc, lowered_mir, fallback_ast)));
                });
            }
        });
        let mut by_uid_out: BTreeMap<u32, (IrUnitAcc, Vec<String>, Vec<String>)> = BTreeMap::new();
        for slot in out_slots {
            if let Some(res) = slot.into_inner().unwrap() {
                let (uid, acc, lm, fa) = res?;
                by_uid_out.insert(uid, (acc, lm, fa));
            }
        }
        for (uid, (acc, lm, fa)) in by_uid_out {
            units.insert(uid, acc);
            mir_stats.lowered_from_mir.extend(lm);
            mir_stats.fallback_to_ast.extend(fa);
        }
    } else {
        for (f, &uid) in sync_fns.iter().zip(sync_uids.iter()) {
            let acc = get_unit(&mut units, uid, dbg_unit_md_start);
            emit_sync_fn_into_unit(
                f,
                uid,
                acc,
                &mut mir_stats.lowered_from_mir,
                &mut mir_stats.fallback_to_ast,
            )?;
        }
    }

    for (f, &uid) in async_fns.iter().zip(async_uids.iter()) {
        let spfx = if multi_unit {
            format!(".u{}.str.", uid)
        } else {
            ".str.".to_string()
        };
        let acc = get_unit(&mut units, uid, dbg_unit_md_start);
        let mut cg = LlvmFnGen::new(
            &alias_bases,
            &records,
            &record_names,
            &enum_names,
            &field_to_idx,
            &enum_tags,
            &enum_variants,
            &fn_metas,
            &syscall_map,
            &layout_engine,
            &extern_fns,
            dyn_interfaces,
            &vtable_ifaces,
            proved_safe_indices,
            proved_no_overflow,
            non_escaping_vars,
            stack_promotable_vars,
            last_use_move_nodes,
            &non_escaping_pod_params,
            &sret_pod_fns,
            &opt_unboxed_fns,
            &opt_unboxed_methods,
            checked_overflow,
            &mut acc.string_globals,
            &mut acc.string_intern,
            &mut acc.unit_enum_tags,
            &mut acc.rcmask_globals,
            &mut acc.const_obj_globals,
            None,
            &mut acc.dbg_locs,
            &mut acc.next_md_id,
        );
        cg.static_globals = &static_globals;
        cg.const_str_lits = &const_str_lits;
        cg.text_cmp_nodes = text_cmp_nodes;
        cg.proved_nonzero_divs = proved_nonzero_divs;
        cg.rodata_arrays = &rodata_arrays;
        cg.drop_tags = &drop_tags;
        cg.has_drops = !drop_registrations.is_empty();
        cg.c_abi_arch = c_abi_arch;
        cg.cross_unit_linkage = multi_unit;
        cg.string_prefix = spfx;
        cg.no_runtime = opts.no_runtime || is_freestanding;
        cg.target_cpu_attr = has_fn_attr_group;
        acc.fn_defs.push_str(&cg.emit_async_fn(f)?);
        acc.fn_defs.push('\n');
    }

    // Emit `Record__parse` helpers only on demand when pruning executable builds (or always for libs).
    // Collect all referenced `@...__parse` symbols in a single O(|IR|) pass instead of O(R * |IR|).
    let needed_record_parsers: Option<std::collections::HashSet<String>> = if prune_dead_fns {
        let mut set = std::collections::HashSet::new();
        for u in units.values() {
            let mut refs = std::collections::HashSet::new();
            collect_referenced_at_syms(&u.fn_defs, &mut refs);
            for sym in refs {
                if sym.ends_with("__parse") {
                    set.insert(sym.to_string());
                }
            }
        }
        Some(set)
    } else {
        None
    };
    for (rname, layout) in &records {
        if layout.fields.is_empty() || layout.c_layout.is_some() {
            continue;
        }
        if let Some(ref needed_parsers) = needed_record_parsers {
            let needle = format!("@taut_fn_{}__parse", sanitize(rname));
            if !needed_parsers.contains(&needle) {
                continue;
            }
        }
        let acc = get_unit(&mut units, root_pkg_id, dbg_unit_md_start);
        let spfx = if multi_unit {
            format!(".u{}.str.", root_pkg_id)
        } else {
            ".str.".to_string()
        };
        let mut cg = LlvmFnGen::new(
            &alias_bases,
            &records,
            &record_names,
            &enum_names,
            &field_to_idx,
            &enum_tags,
            &enum_variants,
            &fn_metas,
            &syscall_map,
            &layout_engine,
            &extern_fns,
            dyn_interfaces,
            &vtable_ifaces,
            proved_safe_indices,
            proved_no_overflow,
            non_escaping_vars,
            stack_promotable_vars,
            last_use_move_nodes,
            &non_escaping_pod_params,
            &sret_pod_fns,
            &opt_unboxed_fns,
            &opt_unboxed_methods,
            checked_overflow,
            &mut acc.string_globals,
            &mut acc.string_intern,
            &mut acc.unit_enum_tags,
            &mut acc.rcmask_globals,
            &mut acc.const_obj_globals,
            None,
            &mut acc.dbg_locs,
            &mut acc.next_md_id,
        );
        cg.drop_tags = &drop_tags;
        cg.text_cmp_nodes = text_cmp_nodes;
        cg.proved_nonzero_divs = proved_nonzero_divs;
        cg.rodata_arrays = &rodata_arrays;
        cg.c_abi_arch = c_abi_arch;
        cg.cross_unit_linkage = multi_unit;
        cg.string_prefix = spfx;
        cg.no_runtime = opts.no_runtime || is_freestanding;
        cg.target_cpu_attr = has_fn_attr_group;
        acc.fn_defs.push_str(&cg.emit_record_parser(rname, layout)?);
        acc.fn_defs.push('\n');
    }

    let uses_sync = units.values().any(|u| ir_uses_sync_runtime(&u.fn_defs))
        || matches!(opts.output_kind, OutputKind::StaticLib | OutputKind::SharedLib);

    let mut root_extra_defs = String::new();
    let mut emitted_any_vtable = false;
    for vt in &prepared.vtables {
        if let Some(ref used_vts) = reachable_vtables
            && !used_vts.contains(&vt.sym_name)
        {
            continue;
        }
        emitted_any_vtable = true;
        let entries: Vec<String> = vt
            .fn_names
            .iter()
            .map(|fn_name| format!("ptr @taut_fn_{}", sanitize(fn_name)))
            .collect();
        let vt_link = if multi_unit { "hidden" } else { "private" };
        root_extra_defs.push_str(&format!(
            "@{} = {} constant [{} x ptr] [{}]\n",
            sanitize(&vt.sym_name),
            vt_link,
            entries.len(),
            entries.join(", ")
        ));
    }
    if emitted_any_vtable {
        root_extra_defs.push('\n');
    }
    if !drop_registrations.is_empty() {
        let drop_link = if multi_unit { "hidden" } else { "internal" };
        let drop_attr = if has_fn_attr_group { " #0" } else { "" };
        root_extra_defs.push_str(&format!("define {} void @__taut_init_drops(){} {{\nentry:\n", drop_link, drop_attr));
        for (i, (tag, fn_name, is_inout)) in drop_registrations.iter().enumerate() {
            let ptmp = format!("%dp{}", i);
            root_extra_defs.push_str(&format!(
                "  {} = ptrtoint ptr @taut_fn_{} to i64\n",
                ptmp,
                sanitize(fn_name)
            ));
            root_extra_defs.push_str(&format!(
                "  call void @taut_rc_register_drop(i64 {}, i64 {}, i64 {})\n",
                tag,
                ptmp,
                if *is_inout { 1 } else { 0 }
            ));
        }
        root_extra_defs.push_str("  ret void\n}\n\n");
    }

    let mut all_sym_decls: BTreeMap<String, String> = BTreeMap::new();
    let mut unit_defined_syms: BTreeMap<u32, BTreeSet<String>> = BTreeMap::new();
    if multi_unit {
        for (&uid, acc) in &units {
            let mut defs = BTreeSet::new();
            for (sym, decl) in extract_sym_decls_from_ir(&acc.fn_defs) {
                defs.insert(sym.clone());
                all_sym_decls.entry(sym).or_insert(decl);
            }
            if uid == root_pkg_id {
                for (sym, decl) in extract_sym_decls_from_ir(&root_extra_defs) {
                    defs.insert(sym.clone());
                    all_sym_decls.entry(sym).or_insert(decl);
                }
            }
            unit_defined_syms.insert(uid, defs);
        }
    }

    let optional_intrinsics: &[(&str, &str)] = &[
        ("@llvm.ctlz.i64", "declare i64 @llvm.ctlz.i64(i64, i1)\n"),
        ("@llvm.cttz.i64", "declare i64 @llvm.cttz.i64(i64, i1)\n"),
        ("@llvm.ctpop.i64", "declare i64 @llvm.ctpop.i64(i64)\n"),
        ("@llvm.bswap.i16", "declare i16 @llvm.bswap.i16(i16)\n"),
        ("@llvm.bswap.i32", "declare i32 @llvm.bswap.i32(i32)\n"),
        ("@llvm.bswap.i64", "declare i64 @llvm.bswap.i64(i64)\n"),
        ("@llvm.fshl.i64", "declare i64 @llvm.fshl.i64(i64, i64, i64)\n"),
        ("@llvm.fshr.i64", "declare i64 @llvm.fshr.i64(i64, i64, i64)\n"),
        ("@llvm.sadd.sat.i8", "declare i8 @llvm.sadd.sat.i8(i8, i8)\n"),
        ("@llvm.uadd.sat.i8", "declare i8 @llvm.uadd.sat.i8(i8, i8)\n"),
        ("@llvm.ssub.sat.i8", "declare i8 @llvm.ssub.sat.i8(i8, i8)\n"),
        ("@llvm.usub.sat.i8", "declare i8 @llvm.usub.sat.i8(i8, i8)\n"),
        ("@llvm.sadd.sat.i16", "declare i16 @llvm.sadd.sat.i16(i16, i16)\n"),
        ("@llvm.uadd.sat.i16", "declare i16 @llvm.uadd.sat.i16(i16, i16)\n"),
        ("@llvm.ssub.sat.i16", "declare i16 @llvm.ssub.sat.i16(i16, i16)\n"),
        ("@llvm.usub.sat.i16", "declare i16 @llvm.usub.sat.i16(i16, i16)\n"),
        ("@llvm.sadd.sat.i32", "declare i32 @llvm.sadd.sat.i32(i32, i32)\n"),
        ("@llvm.uadd.sat.i32", "declare i32 @llvm.uadd.sat.i32(i32, i32)\n"),
        ("@llvm.ssub.sat.i32", "declare i32 @llvm.ssub.sat.i32(i32, i32)\n"),
        ("@llvm.usub.sat.i32", "declare i32 @llvm.usub.sat.i32(i32, i32)\n"),
        ("@llvm.sadd.sat.i64", "declare i64 @llvm.sadd.sat.i64(i64, i64)\n"),
        ("@llvm.uadd.sat.i64", "declare i64 @llvm.uadd.sat.i64(i64, i64)\n"),
        ("@llvm.ssub.sat.i64", "declare i64 @llvm.ssub.sat.i64(i64, i64)\n"),
        ("@llvm.usub.sat.i64", "declare i64 @llvm.usub.sat.i64(i64, i64)\n"),
        ("@llvm.fma.v4f32", "declare <4 x float> @llvm.fma.v4f32(<4 x float>, <4 x float>, <4 x float>)\n"),
        ("@llvm.sqrt.f64", "declare double @llvm.sqrt.f64(double)\n"),
        ("@llvm.sqrt.f32", "declare float @llvm.sqrt.f32(float)\n"),
        ("@llvm.fma.v8f32", "declare <8 x float> @llvm.fma.v8f32(<8 x float>, <8 x float>, <8 x float>)\n"),
        ("@llvm.fma.v4f64", "declare <4 x double> @llvm.fma.v4f64(<4 x double>, <4 x double>, <4 x double>)\n"),
        ("@llvm.minnum.v4f32", "declare <4 x float> @llvm.minnum.v4f32(<4 x float>, <4 x float>)\n"),
        ("@llvm.maxnum.v4f32", "declare <4 x float> @llvm.maxnum.v4f32(<4 x float>, <4 x float>)\n"),
        ("@llvm.minnum.v8f32", "declare <8 x float> @llvm.minnum.v8f32(<8 x float>, <8 x float>)\n"),
        ("@llvm.maxnum.v8f32", "declare <8 x float> @llvm.maxnum.v8f32(<8 x float>, <8 x float>)\n"),
        ("@llvm.minnum.v4f64", "declare <4 x double> @llvm.minnum.v4f64(<4 x double>, <4 x double>)\n"),
        ("@llvm.maxnum.v4f64", "declare <4 x double> @llvm.maxnum.v4f64(<4 x double>, <4 x double>)\n"),
        ("@llvm.vector.reduce.fadd.v4f32", "declare float @llvm.vector.reduce.fadd.v4f32(float, <4 x float>)\n"),
        ("@llvm.vector.reduce.fadd.v8f32", "declare float @llvm.vector.reduce.fadd.v8f32(float, <8 x float>)\n"),
        ("@llvm.fma.v2f64", "declare <2 x double> @llvm.fma.v2f64(<2 x double>, <2 x double>, <2 x double>)\n"),
        ("@llvm.vector.reduce.fadd.v4f64", "declare double @llvm.vector.reduce.fadd.v4f64(double, <4 x double>)\n"),
        ("@llvm.vector.reduce.add.v4i32", "declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>)\n"),
        ("@llvm.vector.reduce.add.v4i64", "declare i64 @llvm.vector.reduce.add.v4i64(<4 x i64>)\n"),
        ("@llvm.sadd.with.overflow.i64", "declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)\n"),
        ("@llvm.ssub.with.overflow.i64", "declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)\n"),
        ("@llvm.smul.with.overflow.i64", "declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)\n"),
        ("@llvm.uadd.with.overflow.i64", "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)\n"),
        ("@llvm.usub.with.overflow.i64", "declare { i64, i1 } @llvm.usub.with.overflow.i64(i64, i64)\n"),
        ("@llvm.umul.with.overflow.i64", "declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64)\n"),
        ("@llvm.vector.reduce.add.v16i8", "declare i8 @llvm.vector.reduce.add.v16i8(<16 x i8>)\n"),
    ];

    // Precompute extern "C" declaration lines once (skipping symbols already declared in the
    // standard IR preamble or defined via `@ffi.export` in this compilation unit).
    let predeclared_runtime_syms: std::collections::HashSet<&str> = [
        "memcmp",
        "taut_rt_assert_fail",
        "taut_rt_overflow_trap",
        "taut_rt_panic",
        "taut_trace_push",
        "taut_trace_pop",
        "taut_rt_print_int",
        "taut_rt_print_float",
        "taut_rt_print_bool",
        "taut_rt_print_text",
        "taut_rt_print_int_part",
        "taut_rt_print_float_part",
        "taut_rt_print_bool_part",
        "taut_rt_print_text_part",
        "taut_rc_alloc",
        "taut_rc_alloc_overflow",
        "taut_rc_set_rc_mask",
        "taut_rc_inc",
        "taut_rc_dec",
        "taut_rc_free_obj",
        "taut_rc_ensure_unique",
        "taut_rc_get_field",
        "taut_rc_set_field",
        "taut_rc_set_field_raw",
        "taut_rc_get_tag",
        "taut_rc_get_len",
        "taut_rc_register_drop",
        "taut_text_new",
        "taut_text_eq",
        "taut_text_cmp",
        "taut_list_push",
        "taut_list_filled",
        "taut_flat_list_filled",
        "taut_flat_list_push",
        "taut_flat_pod_list_filled",
        "taut_flat_pod_list_push",
        "taut_arena_enter",
        "taut_arena_exit",
        "taut_rc_freeze_immortal",
        "taut_rc_is_immortal",
        "taut_rc_immortal_count",
        "taut_rc_take_slot",
        "taut_rc_is_unique_abi",
        "taut_no_cow_enter",
        "taut_no_cow_exit",
        "taut_cow_count",
        "taut_reset_cow_count",
        "taut_list_pop_shrink",
        "taut_async_frame_alloc",
        "taut_async_frame_alloc_overflow",
        "taut_async_yield_create",
        "taut_async_poll_frame",
        "taut_async_block_on",
        "taut_async_take_result",
        "taut_async_wait_hint",
        "taut_cstruct_alloc",
        "taut_cstruct_alloc_aligned",
        "taut_cstruct_data_ptr",
        "taut_sched_preempt_point",
        "taut_async_should_preempt",
        "taut_sched_spawn_owned",
    ]
    .into_iter()
    .collect();
    let exported_c_defs: std::collections::HashSet<String> = sync_fns
        .iter()
        .chain(async_fns.iter())
        .filter_map(|f| extract_export_name(&f.attrs, &f.name))
        .collect();
    let mut extern_decl_block = String::new();
    let mut emitted_extern_c_syms: std::collections::HashSet<String> = std::collections::HashSet::new();
    for ef in extern_fns.values() {
        let c_sym = ef.link_symbol();
        if predeclared_runtime_syms.contains(c_sym)
            || exported_c_defs.contains(c_sym)
            || !emitted_extern_c_syms.insert(c_sym.to_string())
        {
            continue;
        }
        let (ret_llvm, ptypes) = llvm_c_decl_sig(
            &ef.params,
            ef.ret_ty.as_ref(),
            ef.is_variadic,
            c_abi_arch,
            &alias_bases,
            &records,
        );
        extern_decl_block.push_str(&format!(
            "declare {} @{}({})\n",
            ret_llvm,
            c_sym,
            ptypes.join(", ")
        ));
    }
    let syscall_decls: Vec<(String, String)> = CORE_SYSCALLS
        .iter()
        .filter(|s| {
            !s.c_symbol.is_empty()
                && !predeclared_runtime_syms.contains(s.c_symbol)
                && !exported_c_defs.contains(s.c_symbol)
                && !emitted_extern_c_syms.contains(s.c_symbol)
                && !extern_fns.contains_key(s.c_symbol)
        })
        .map(|s| {
            let params = vec!["i64"; s.arity].join(", ");
            (
                format!("@{}", s.c_symbol),
                format!("declare i64 @{}({})\n", s.c_symbol, params),
            )
        })
        .collect();

    let target_ptr_bits = opts
        .resolved_target
        .as_ref()
        .map(|t| t.pointer_bits)
        .unwrap_or_else(|| c_abi_arch.pointer_bits());
    let size_t_ty = if target_ptr_bits == 32 { "i32" } else { "i64" };
    let memcpy_decl = if target_ptr_bits == 32 {
        "declare void @llvm.memcpy.p0.p0.i32(ptr, ptr, i32, i1)\n"
    } else {
        "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\n"
    };

    let assemble_unit = |uid: u32, acc: &IrUnitAcc| -> (u32, String) {
        let mut ir = String::with_capacity(acc.fn_defs.len() + 8192);
        ir.push_str("; Generated by Taut LLVM 22 AOT Release Backend\n");
        if let Some(triple) = target_triple {
            ir.push_str(&format!("target triple = \"{}\"\n", triple));
        }
        ir.push('\n');
        ir.push_str("declare void @llvm.assume(i1)\n");
        ir.push_str(memcpy_decl);
        ir.push_str(&format!("declare i32 @memcmp(ptr, ptr, {})\n", size_t_ty));

        // Compute on-demand inline helper IR (`@__tn_*`) first, then collect EVERY `@symbol`
        // referenced in `acc.fn_defs`, `needed_helpers`, and `unit_extra` in ONE O(|IR|) scan!
        let unit_extra = if uid == root_pkg_id {
            root_extra_defs.as_str()
        } else {
            ""
        };
        let needed_helpers =
            collect_needed_inline_helpers(uses_sync, target_ptr_bits, &acc.fn_defs, unit_extra);
        let mut unit_refs: std::collections::HashSet<&str> = std::collections::HashSet::with_capacity(512);
        collect_referenced_at_syms(&acc.fn_defs, &mut unit_refs);
        collect_referenced_at_syms(&needed_helpers, &mut unit_refs);
        if !unit_extra.is_empty() {
            collect_referenced_at_syms(unit_extra, &mut unit_refs);
        }

        for (needle, decl) in optional_intrinsics {
            if unit_refs.contains(*needle) {
                ir.push_str(decl);
            }
        }
        ir.push_str("declare void @taut_rt_assert_fail(i64) cold noreturn\n");
        if opts.output_kind == OutputKind::Object {
            ir.push_str("declare void @llvm.trap() cold noreturn\n");
            ir.push_str("define linkonce_odr void @taut_rt_overflow_trap(i64 %0) cold noreturn {\n  call void @llvm.trap()\n  unreachable\n}\n");
        } else {
            ir.push_str("declare void @taut_rt_overflow_trap(i64) cold noreturn\n");
        }
        ir.push_str("declare i64 @taut_rt_panic(i64, i64, i64) cold noreturn\n");
        ir.push_str("declare void @taut_trace_push(i64, i64, i64)\n");
        ir.push_str("declare void @taut_trace_pop()\n");
        for (sym, decl) in [
            ("taut_rt_print_int", "declare i64 @taut_rt_print_int(i64)\n"),
            ("taut_rt_print_float", "declare i64 @taut_rt_print_float(i64)\n"),
            ("taut_rt_print_bool", "declare i64 @taut_rt_print_bool(i64)\n"),
            ("taut_rt_print_text", "declare i64 @taut_rt_print_text(i64)\n"),
            ("taut_rt_print_int_part", "declare i64 @taut_rt_print_int_part(i64)\n"),
            ("taut_rt_print_float_part", "declare i64 @taut_rt_print_float_part(i64)\n"),
            ("taut_rt_print_bool_part", "declare i64 @taut_rt_print_bool_part(i64)\n"),
            ("taut_rt_print_text_part", "declare i64 @taut_rt_print_text_part(i64)\n"),
            ("taut_rc_alloc", "declare i64 @taut_rc_alloc(i64, i64)\n"),
            ("taut_rc_alloc_overflow", "declare i64 @taut_rc_alloc_overflow(i64, i64, i64)\n"),
            ("taut_rc_set_rc_mask", "declare void @taut_rc_set_rc_mask(i64, i64)\n"),
            ("taut_rc_inc", "declare i64 @taut_rc_inc(i64)\n"),
            ("taut_rc_dec", "declare void @taut_rc_dec(i64)\n"),
            ("taut_rc_free_obj", "declare void @taut_rc_free_obj(i64) cold\n"),
            ("taut_rc_ensure_unique", "declare i64 @taut_rc_ensure_unique(i64) cold\n"),
            ("taut_rc_get_field", "declare i64 @taut_rc_get_field(i64, i64)\n"),
            ("taut_rc_set_field", "declare void @taut_rc_set_field(i64, i64, i64)\n"),
            ("taut_rc_set_field_raw", "declare void @taut_rc_set_field_raw(i64, i64, i64)\n"),
            ("taut_rc_get_tag", "declare i64 @taut_rc_get_tag(i64)\n"),
            ("taut_rc_get_len", "declare i64 @taut_rc_get_len(i64)\n"),
            ("taut_rc_register_drop", "declare void @taut_rc_register_drop(i64, i64, i64)\n"),
            ("taut_text_new", "declare i64 @taut_text_new(i64, i64)\n"),
            ("taut_text_eq", "declare i64 @taut_text_eq(i64, i64)\n"),
            ("taut_text_cmp", "declare i64 @taut_text_cmp(i64, i64)\n"),
            ("taut_list_push", "declare i64 @taut_list_push(i64, i64) cold\n"),
            ("taut_list_filled", "declare i64 @taut_list_filled(i64, i64, i64)\n"),
            ("taut_flat_list_filled", "declare i64 @taut_flat_list_filled(i64, i64, ptr)\n"),
            ("taut_flat_list_push", "declare i64 @taut_flat_list_push(i64, i64, ptr) cold\n"),
            ("taut_flat_pod_list_filled", "declare i64 @taut_flat_pod_list_filled(i64, i64, ptr) nounwind\n"),
            ("taut_flat_pod_list_push", "declare i64 @taut_flat_pod_list_push(i64, i64, ptr) cold nounwind\n"),
            ("taut_arena_enter", "declare i64 @taut_arena_enter()\n"),
            ("taut_arena_exit", "declare void @taut_arena_exit(i64)\n"),
            ("taut_list_pop_shrink", "declare i64 @taut_list_pop_shrink(i64) cold\n"),
            ("taut_async_frame_alloc", "declare i64 @taut_async_frame_alloc(i64, i64)\n"),
            ("taut_async_frame_alloc_overflow", "declare i64 @taut_async_frame_alloc_overflow(i64, i64, i64)\n"),
            ("taut_async_yield_create", "declare i64 @taut_async_yield_create(i64)\n"),
            ("taut_async_poll_frame", "declare i64 @taut_async_poll_frame(i64)\n"),
            ("taut_async_block_on", "declare i64 @taut_async_block_on(i64)\n"),
            ("taut_async_take_result", "declare i64 @taut_async_take_result(i64)\n"),
            ("taut_async_wait_hint", "declare i64 @taut_async_wait_hint(i64)\n"),
            ("taut_cstruct_alloc", "declare i64 @taut_cstruct_alloc(i64)\n"),
            ("taut_cstruct_data_ptr", "declare i64 @taut_cstruct_data_ptr(i64)\n"),
        ] {
            if !exported_c_defs.contains(sym) {
                ir.push_str(decl);
            }
        }

        if unit_refs.contains("@taut_preempt_flag") {
            ir.push_str("@taut_preempt_flag = external global i32\n");
        }
        if unit_refs.contains("@taut_sched_preempt_point") {
            ir.push_str("declare void @taut_sched_preempt_point() cold\n");
        }
        if unit_refs.contains("@taut_async_should_preempt") {
            ir.push_str("declare i64 @taut_async_should_preempt() cold\n");
        }
        if unit_refs.contains("@taut_sched_spawn_owned") {
            ir.push_str("declare i64 @taut_sched_spawn_owned(i64)\n");
        }
        for (sym, at_sym, decl) in [
            ("taut_rc_freeze_immortal", "@taut_rc_freeze_immortal", "declare i64 @taut_rc_freeze_immortal(i64)\n"),
            ("taut_rc_is_immortal", "@taut_rc_is_immortal", "declare i64 @taut_rc_is_immortal(i64)\n"),
            ("taut_rc_immortal_count", "@taut_rc_immortal_count", "declare i64 @taut_rc_immortal_count()\n"),
            ("taut_rc_take_slot", "@taut_rc_take_slot", "declare i64 @taut_rc_take_slot(i64, i64, i64)\n"),
            ("taut_rc_is_unique_abi", "@taut_rc_is_unique_abi", "declare i64 @taut_rc_is_unique_abi(i64)\n"),
            ("taut_no_cow_enter", "@taut_no_cow_enter", "declare void @taut_no_cow_enter(i64)\n"),
            ("taut_no_cow_exit", "@taut_no_cow_exit", "declare void @taut_no_cow_exit()\n"),
            ("taut_cow_count", "@taut_cow_count", "declare i64 @taut_cow_count()\n"),
            ("taut_reset_cow_count", "@taut_reset_cow_count", "declare void @taut_reset_cow_count()\n"),
            ("taut_cstruct_alloc_aligned", "@taut_cstruct_alloc_aligned", "declare i64 @taut_cstruct_alloc_aligned(i64, i64)\n"),
        ] {
            if unit_refs.contains(at_sym) && !exported_c_defs.contains(sym) {
                ir.push_str(decl);
            }
        }
        for (at_sym, decl_line) in &syscall_decls {
            if unit_refs.contains(at_sym.as_str()) {
                ir.push_str(decl_line);
            }
        }
        ir.push_str(&extern_decl_block);
        for (gsym, _, storage, init_bits) in static_globals.values() {
            let tls = if matches!(storage, StaticStorage::ThreadLocal) {
                "thread_local "
            } else {
                ""
            };
            let sec = static_global_sections
                .get(gsym)
                .map(|s| {
                    let norm = normalize_llvm_link_section(s, target_is_macho, true);
                    format!(", section \"{}\"", norm)
                })
                .unwrap_or_default();
            let at_sym = format!("@{}", gsym);
            if uid == root_pkg_id {
                let link = if multi_unit { "hidden " } else { "internal " };
                if let Some(cbytes) = static_global_cstrs.get(gsym) {
                    let cs_sym = format!(".scstr.{}", gsym);
                    let escaped = escape_llvm_bytes(cbytes);
                    ir.push_str(&format!(
                        "@{} = private unnamed_addr constant [{} x i8] c\"{}\", align 1\n",
                        cs_sym,
                        cbytes.len(),
                        escaped
                    ));
                    ir.push_str(&format!(
                        "@{} = {}{}global i64 ptrtoint (ptr @{} to i64){}, align 8\n",
                        gsym, link, tls, cs_sym, sec
                    ));
                } else {
                    ir.push_str(&format!(
                        "@{} = {}{}global i64 {}{}, align 8\n",
                        gsym, link, tls, init_bits, sec
                    ));
                }
            } else if unit_refs.contains(at_sym.as_str()) {
                ir.push_str(&format!(
                    "@{} = external hidden {}global i64, align 8\n",
                    gsym, tls
                ));
            }
        }
        for spec in rodata_arrays.values() {
            let gsym = format!("__taut_rodata_arr_{}", spec.sanitized_symbol());
            let at_sym = format!("@{}", gsym);
            if !unit_refs.contains(at_sym.as_str()) {
                continue;
            }
            let (ety, align) = match spec.elem_bytes {
                1 => ("i8", 1),
                2 => ("i16", 2),
                4 => ("i32", 4),
                _ => ("i64", 8),
            };
            let _ = write!(
                ir,
                "@{} = private unnamed_addr constant [{} x {}] [",
                gsym, spec.len, ety
            );
            for idx in 0..spec.len {
                if idx > 0 {
                    ir.push_str(", ");
                }
                let off = idx * (spec.elem_bytes as usize);
                let val: i64 = match spec.elem_bytes {
                    1 => spec.raw_bytes[off] as i8 as i64,
                    2 => i16::from_le_bytes([spec.raw_bytes[off], spec.raw_bytes[off + 1]]) as i64,
                    4 => i32::from_le_bytes([
                        spec.raw_bytes[off],
                        spec.raw_bytes[off + 1],
                        spec.raw_bytes[off + 2],
                        spec.raw_bytes[off + 3],
                    ]) as i64,
                    _ => i64::from_le_bytes([
                        spec.raw_bytes[off],
                        spec.raw_bytes[off + 1],
                        spec.raw_bytes[off + 2],
                        spec.raw_bytes[off + 3],
                        spec.raw_bytes[off + 4],
                        spec.raw_bytes[off + 5],
                        spec.raw_bytes[off + 6],
                        spec.raw_bytes[off + 7],
                    ]),
                };
                let _ = write!(ir, "{} {}", ety, val);
            }
            let _ = writeln!(ir, "], align {}", align);
        }
        if multi_unit {
            let defined = unit_defined_syms.get(&uid);
            for (sym, decl_line) in &all_sym_decls {
                if !defined.is_some_and(|d| d.contains(sym)) && unit_refs.contains(sym.as_str()) {
                    ir.push_str(decl_line);
                }
            }
        }
        ir.push_str(&needed_helpers);
        ir.push('\n');

        for (gname, text) in &acc.string_globals {
            let blen = text.len();
            let words = ((blen + 8) / 8).max(1);
            if blen == 0 {
                ir.push_str(&format!(
                    "@{} = private unnamed_addr constant {{ i64, i64, i64, i64, i64, [1 x i8] }} {{ i64 -1, i64 5, i64 0, i64 1, i64 0, [1 x i8] zeroinitializer }}, align 8\n",
                    gname
                ));
            } else {
                let escaped = escape_llvm_bytes(text.as_bytes());
                ir.push_str(&format!(
                    "@{} = private unnamed_addr constant {{ i64, i64, i64, i64, i64, [{} x i8] }} {{ i64 -1, i64 5, i64 {}, i64 {}, i64 0, [{} x i8] c\"{}\\00\" }}, align 8\n",
                    gname,
                    blen + 1,
                    blen,
                    words,
                    blen + 1,
                    escaped
                ));
            }
        }
        if !acc.string_globals.is_empty() {
            ir.push('\n');
        }

        for &tag in &acc.unit_enum_tags {
            ir.push_str(&format!(
                "@.unit_enum.{} = private unnamed_addr constant {{ i64, i64, i64, i64, i64, i64 }} {{ i64 -1, i64 {}, i64 0, i64 1, i64 0, i64 0 }}, align 8\n",
                tag, tag
            ));
        }
        if !acc.unit_enum_tags.is_empty() {
            ir.push('\n');
        }

        for (gname, words) in &acc.rcmask_globals {
            let elems: Vec<String> = words.iter().map(|w| format!("i64 {}", *w as i64)).collect();
            ir.push_str(&format!(
                "@{} = private unnamed_addr constant [{} x i64] [{}], align 8\n",
                gname,
                words.len(),
                elems.join(", ")
            ));
        }
        if !acc.rcmask_globals.is_empty() {
            ir.push('\n');
        }

        for (gname, tag, len, cap, raw_bytes) in &acc.const_obj_globals {
            let escaped = escape_llvm_bytes(raw_bytes);
            if *tag == -99 {
                ir.push_str(&format!(
                    "@{} = private unnamed_addr constant [{} x i8] c\"{}\", align 1\n",
                    gname,
                    raw_bytes.len(),
                    escaped
                ));
            } else {
                ir.push_str(&format!(
                    "@{} = private unnamed_addr constant {{ i64, i64, i64, i64, i64, [{} x i8] }} {{ i64 -1, i64 {}, i64 {}, i64 {}, i64 0, [{} x i8] c\"{}\" }}, align 8\n",
                    gname,
                    raw_bytes.len(),
                    tag,
                    len,
                    cap,
                    raw_bytes.len(),
                    escaped
                ));
            }
        }
        if !acc.const_obj_globals.is_empty() {
            ir.push('\n');
        }

        if uid == root_pkg_id {
            ir.push_str(&root_extra_defs);
        }
        let mut unit_used = if uid == root_pkg_id {
            llvm_used_syms.clone()
        } else {
            Vec::new()
        };
        if let Some(fns) = unit_used_fns.get(&uid) {
            unit_used.extend(fns.iter().cloned());
        }
        if !unit_used.is_empty() {
            let ptr_elems: Vec<String> = unit_used
                .iter()
                .map(|s| format!("ptr {}", s))
                .collect();
            ir.push_str(&format!(
                "@llvm.used = appending global [{} x ptr] [{}], section \"llvm.metadata\"\n\n",
                ptr_elems.len(),
                ptr_elems.join(", ")
            ));
        }

        ir.push_str(&acc.fn_defs);
        if has_fn_attr_group {
            let mut attrs = Vec::new();
            if no_builtins_attr {
                attrs.push("\"no-builtins\"".to_string());
            }
            if let Some(cpu) = fn_target_cpu {
                attrs.push(format!("\"target-cpu\"=\"{}\"", cpu));
            }
            ir.push_str(&format!("\nattributes #0 = {{ {} }}\n", attrs.join(" ")));
        }
        ir.push_str(TAUT_TBAA_METADATA);

        if debug_info {
            let primary_file_id = dbg_files.first().map(|(id, _, _)| *id).unwrap_or(110);
            ir.push_str("\n!llvm.dbg.cu = !{!100}\n");
            ir.push_str("!llvm.module.flags = !{!101, !102}\n");
            ir.push_str(&format!(
                "!100 = distinct !DICompileUnit(language: DW_LANG_C99, file: !{}, producer: \"Taut LLVM 22 AOT\", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug)\n",
                primary_file_id
            ));
            ir.push_str("!101 = !{i32 7, !\"Dwarf Version\", i32 4}\n");
            ir.push_str("!102 = !{i32 2, !\"Debug Info Version\", i32 3}\n");
            ir.push_str("!103 = !DISubroutineType(types: !104)\n");
            ir.push_str("!104 = !{null}\n");
            for (fid, fname, dir) in &dbg_files {
                ir.push_str(&format!(
                    "!{} = !DIFile(filename: \"{}\", directory: \"{}\")\n",
                    fid,
                    fname.replace('\\', "\\\\").replace('"', "\\\""),
                    dir.replace('\\', "\\\\").replace('"', "\\\"")
                ));
            }
            for (sp_id, name, linkage, file_id, line) in &acc.dbg_subprograms {
                ir.push_str(&format!(
                    "!{} = distinct !DISubprogram(name: \"{}\", linkageName: \"{}\", scope: !{}, file: !{}, line: {}, type: !103, scopeLine: {}, spFlags: DISPFlagDefinition, unit: !100)\n",
                    sp_id, name, linkage, file_id, file_id, line, line
                ));
            }
            for (loc_id, line, col, scope_id) in &acc.dbg_locs {
                ir.push_str(&format!(
                    "!{} = !DILocation(line: {}, column: {}, scope: !{})\n",
                    loc_id, line, col, scope_id
                ));
            }
        }
        (uid, ir)
    };

    let units_vec: Vec<(u32, IrUnitAcc)> = units.into_iter().collect();
    let out_units: Vec<(u32, String)> = if multi_unit && units_vec.len() >= 2 {
        let n_threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .clamp(1, 8)
            .min(units_vec.len());
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let out_slots: Vec<std::sync::Mutex<Option<(u32, String)>>> =
            (0..units_vec.len()).map(|_| std::sync::Mutex::new(None)).collect();
        let units_ref = &units_vec;
        let slots_ref = &out_slots;
        let asm_ref = &assemble_unit;
        std::thread::scope(|s| {
            for _ in 0..n_threads {
                let next_ref = &next_idx;
                s.spawn(move || loop {
                    let wi = next_ref.fetch_add(1, Ordering::Relaxed);
                    if wi >= units_ref.len() {
                        break;
                    }
                    let (uid, ref acc) = units_ref[wi];
                    *slots_ref[wi].lock().unwrap() = Some(asm_ref(uid, acc));
                });
            }
        });
        out_slots
            .into_iter()
            .map(|m| m.into_inner().unwrap().unwrap())
            .collect()
    } else {
        units_vec
            .iter()
            .map(|(uid, acc)| assemble_unit(*uid, acc))
            .collect()
    };

    if cfg!(any(debug_assertions, test))
        || std::env::var("TAUT_VERIFY_LLVM_TBAA").ok().as_deref() == Some("1")
    {
        for (_, unit_ir) in &out_units {
            crate::tbaa_verify::verify_emitted_llvm_tbaa_soundness(unit_ir)?;
        }
    }
    if cfg!(any(debug_assertions, test))
        || std::env::var("TAUT_VERIFY_LLVM_RC").ok().as_deref() == Some("1")
    {
        for (_, unit_ir) in &out_units {
            crate::rc_verify::verify_emitted_llvm_rc_balance(unit_ir)?;
        }
    }

    Ok((out_units, prepared, mir_stats))
}

pub(super) fn escape_llvm_bytes(bytes: &[u8]) -> String {
    let mut out = String::new();
    for &b in bytes {
        if (0x20..=0x7E).contains(&b) && b != b'"' && b != b'\\' {
            out.push(b as char);
        } else {
            out.push_str(&format!("\\{:02X}", b));
        }
    }
    out
}

struct ParsedHelperIr {
    globals: Vec<String>,
    /// Ordered `(helper_name, full_ir_block, called_tn_helper_names)`.
    defs: Vec<(String, String, Vec<String>)>,
}

fn scan_tn_helper_refs(text: &str, out: &mut BTreeSet<String>) {
    let mut rest = text;
    while let Some(pos) = rest.find("@__tn_") {
        let after = &rest[pos + 1..];
        let end = after
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(after.len());
        if end > 5 {
            out.insert(after[..end].to_string());
        }
        rest = &after[end..];
    }
}

fn parse_helper_ir(rc_helpers: &str, inline_helpers: &str) -> ParsedHelperIr {
    let mut globals = Vec::new();
    let mut defs = Vec::new();
    for src in [rc_helpers, inline_helpers] {
        let mut cur_name: Option<String> = None;
        let mut cur_buf = String::new();
        for line in src.lines() {
            if cur_name.is_none() {
                if line.starts_with("define ") {
                    if let Some(at) = line.find("@__tn_") {
                        let after = &line[at + 1..];
                        let end = after
                            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                            .unwrap_or(after.len());
                        cur_name = Some(after[..end].to_string());
                        cur_buf.clear();
                        cur_buf.push_str(line);
                        cur_buf.push('\n');
                    }
                } else if line.starts_with('@') {
                    globals.push(format!("{}\n", line));
                }
            } else {
                cur_buf.push_str(line);
                cur_buf.push('\n');
                if line == "}" {
                    let name = cur_name.take().unwrap();
                    let mut deps_set = BTreeSet::new();
                    scan_tn_helper_refs(&cur_buf, &mut deps_set);
                    deps_set.remove(&name);
                    defs.push((name, std::mem::take(&mut cur_buf), deps_set.into_iter().collect()));
                }
            }
        }
    }
    ParsedHelperIr { globals, defs }
}

fn collect_needed_inline_helpers(
    uses_sync: bool,
    target_ptr_bits: u32,
    fn_defs: &str,
    extra_defs: &str,
) -> String {
    static NONATOMIC: std::sync::OnceLock<ParsedHelperIr> = std::sync::OnceLock::new();
    static ATOMIC: std::sync::OnceLock<ParsedHelperIr> = std::sync::OnceLock::new();
    let parsed = if uses_sync {
        ATOMIC.get_or_init(|| parse_helper_ir(TAUT_ATOMIC_RC_IR_HELPERS, TAUT_INLINE_IR_HELPERS))
    } else {
        NONATOMIC
            .get_or_init(|| parse_helper_ir(TAUT_NONATOMIC_RC_IR_HELPERS, TAUT_INLINE_IR_HELPERS))
    };

    let mut needed: BTreeSet<String> = BTreeSet::new();
    scan_tn_helper_refs(fn_defs, &mut needed);
    if !extra_defs.is_empty() {
        scan_tn_helper_refs(extra_defs, &mut needed);
    }
    if needed.is_empty() {
        return String::new();
    }

    // Transitive closure over helper -> helper `@__tn_*` calls.
    let mut worklist: Vec<String> = needed.iter().cloned().collect();
    while let Some(name) = worklist.pop() {
        if let Some((_, _, deps)) = parsed.defs.iter().find(|(n, _, _)| n == &name) {
            for dep in deps {
                if needed.insert(dep.clone()) {
                    worklist.push(dep.clone());
                }
            }
        }
    }

    let mut out = String::new();
    let mut emitted_blocks = String::new();
    for (name, block, _) in &parsed.defs {
        if needed.contains(name) {
            if target_ptr_bits == 32 {
                let adapted = block
                    .replace(
                        "%mc = call i32 @memcmp(ptr %ba, ptr %bb, i64 %la)",
                        "%la32 = trunc i64 %la to i32\n  %mc = call i32 @memcmp(ptr %ba, ptr %bb, i32 %la32)",
                    )
                    .replace(
                        "call void @llvm.memcpy.p0.p0.i64(ptr %dst, ptr %src, i64 %n, i1 false)",
                        "%n32 = trunc i64 %n to i32\n  call void @llvm.memcpy.p0.p0.i32(ptr %dst, ptr %src, i32 %n32, i1 false)",
                    );
                emitted_blocks.push_str(&adapted);
            } else {
                emitted_blocks.push_str(block);
            }
            emitted_blocks.push('\n');
        }
    }
    for g in &parsed.globals {
        if let Some(sym) = g.split_whitespace().next() {
            if emitted_blocks.contains(sym) {
                out.push_str(g);
            }
        }
    }
    out.push_str(&emitted_blocks);
    out
}

fn compute_reachable_fn_names(
    sync_fns: &[&FnDecl],
    async_fns: &[&FnDecl],
    records: &BTreeMap<String, LlvmRecordLayout>,
    vtable_by_sym: &BTreeMap<&str, &[String]>,
    roots: BTreeSet<String>,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut by_name: BTreeMap<&str, &FnDecl> = BTreeMap::new();
    for f in sync_fns.iter().chain(async_fns.iter()) {
        by_name.insert(f.name.as_str(), *f);
    }

    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut visited_records: BTreeSet<String> = BTreeSet::new();
    let mut used_vtables: BTreeSet<String> = BTreeSet::new();
    let mut queue: Vec<String> = Vec::new();
    for r in roots {
        if by_name.contains_key(r.as_str()) && visited.insert(r.clone()) {
            queue.push(r);
        }
    }

    fn walk_block(
        b: &Block,
        by_name: &BTreeMap<&str, &FnDecl>,
        records: &BTreeMap<String, LlvmRecordLayout>,
        vtable_by_sym: &BTreeMap<&str, &[String]>,
        visited: &mut BTreeSet<String>,
        visited_records: &mut BTreeSet<String>,
        used_vtables: &mut BTreeSet<String>,
        queue: &mut Vec<String>,
    ) {
        for s in &b.stmts {
            walk_stmt(s, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
        }
        if let Some(tail) = &b.tail {
            walk_expr(tail, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
        }
    }

    fn walk_stmt(
        s: &Stmt,
        by_name: &BTreeMap<&str, &FnDecl>,
        records: &BTreeMap<String, LlvmRecordLayout>,
        vtable_by_sym: &BTreeMap<&str, &[String]>,
        visited: &mut BTreeSet<String>,
        visited_records: &mut BTreeSet<String>,
        used_vtables: &mut BTreeSet<String>,
        queue: &mut Vec<String>,
    ) {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                walk_expr(value, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            Stmt::Assign { target, value, .. } => {
                walk_expr(target, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                walk_expr(value, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    walk_expr(v, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                }
            }
            Stmt::Assert { cond, .. } => {
                walk_expr(cond, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                walk_block(body, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            Stmt::While { cond, body, .. } => {
                walk_expr(cond, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                walk_block(body, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            Stmt::For {
                iter, step, body, ..
            } => {
                walk_expr(iter, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                if let Some(st) = step {
                    walk_expr(st, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                }
                walk_block(body, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    walk_expr(v, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                }
            }
            Stmt::Continue { .. } | Stmt::Ghost { .. } => {}
            Stmt::Expr { expr, .. } => {
                walk_expr(expr, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
        }
    }

    fn walk_expr(
        e: &Expr,
        by_name: &BTreeMap<&str, &FnDecl>,
        records: &BTreeMap<String, LlvmRecordLayout>,
        vtable_by_sym: &BTreeMap<&str, &[String]>,
        visited: &mut BTreeSet<String>,
        visited_records: &mut BTreeSet<String>,
        used_vtables: &mut BTreeSet<String>,
        queue: &mut Vec<String>,
    ) {
        match &e.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::UnitValue { .. }
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
            ExprKind::Str(s) => {
                if by_name.contains_key(s.as_str()) && visited.insert(s.clone()) {
                    queue.push(s.clone());
                }
                if let Some(&fns) = vtable_by_sym.get(s.as_str()) {
                    if used_vtables.insert(s.clone()) {
                        for fn_name in fns {
                            if by_name.contains_key(fn_name.as_str())
                                && visited.insert(fn_name.clone())
                            {
                                queue.push(fn_name.clone());
                            }
                        }
                    }
                }
            }
            ExprKind::Ident(name) => {
                if by_name.contains_key(name.as_str()) && visited.insert(name.clone()) {
                    queue.push(name.clone());
                }
            }
            ExprKind::Binary { left, right, .. } => {
                walk_expr(left, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                walk_expr(right, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            ExprKind::Unary { expr, .. }
            | ExprKind::TupleIndex { target: expr, .. }
            | ExprKind::Try(expr)
            | ExprKind::ArrayRepeat { value: expr, .. }
            | ExprKind::Cast { expr, .. }
            | ExprKind::TryCast { expr, .. }
            | ExprKind::Await(expr)
            | ExprKind::Old(expr)
            | ExprKind::GenericInst { expr, .. } => {
                walk_expr(expr, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            ExprKind::Call { callee, args } => {
                walk_expr(callee, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                for a in args {
                    walk_expr(&a.value, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                }
            }
            ExprKind::Field { target, field } => {
                walk_expr(target, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                if field == "parse" {
                    if let ExprKind::Ident(rname) = &target.kind {
                        if visited_records.insert(rname.clone()) {
                            if let Some(lay) = records.get(rname) {
                                for inv in &lay.where_clauses {
                                    walk_expr(inv, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                                }
                                for fld in &lay.fields {
                                    for wc in &fld.preds {
                                        walk_expr(wc, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::Index { target, index } => {
                walk_expr(target, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                walk_expr(index, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            ExprKind::Range { start, end } => {
                walk_expr(start, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                walk_expr(end, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            ExprKind::Lambda { body, .. } => {
                walk_expr(body, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, fe) in fields {
                    walk_expr(fe, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                walk_expr(base, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                for (_, fe) in fields {
                    walk_expr(fe, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                }
            }
            ExprKind::Tuple(elems) | ExprKind::List(elems) | ExprKind::MacroCall { args: elems, .. } => {
                for el in elems {
                    walk_expr(el, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                }
            }
            ExprKind::Unsafe(b)
            | ExprKind::Wrapping(b)
            | ExprKind::Comptime(b)
            | ExprKind::QuoteExpr(b)
            | ExprKind::Block(b) => {
                walk_block(b, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            ExprKind::ComptimeIf {
                cond,
                then_block,
                else_branch,
            }
            | ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                walk_expr(cond, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                walk_block(then_block, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                if let Some(eb) = else_branch {
                    walk_expr(eb, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                }
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                walk_expr(iter, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                walk_block(body, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
            ExprKind::Match { scrutinee, arms } => {
                walk_expr(scrutinee, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        walk_expr(g, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                    }
                    walk_expr(&arm.body, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                }
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                walk_expr(lo, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                walk_expr(hi, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
                walk_expr(body, by_name, records, vtable_by_sym, visited, visited_records, used_vtables, queue);
            }
        }
    }

    while let Some(fname) = queue.pop() {
        if let Some(f) = by_name.get(fname.as_str()) {
            walk_block(
                &f.body,
                &by_name,
                records,
                vtable_by_sym,
                &mut visited,
                &mut visited_records,
                &mut used_vtables,
                &mut queue,
            );
        }
    }
    (visited, used_vtables)
}

