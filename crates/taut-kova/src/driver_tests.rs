use super::*;

#[test]
fn shared_export_spec_covers_macos_unix_and_windows_pe_coff() {
    let syms = vec!["PyInit_fast_buf".to_string(), "taut_add".to_string()];

    assert!(
        build_shared_export_spec(SharedExportPlatform::WindowsMsvc, &[], Path::new("empty.def"))
            .is_none()
    );
    assert!(
        build_shared_export_spec(SharedExportPlatform::MacOs, &[], Path::new("empty.txt"))
            .is_none()
    );
    assert!(
        build_shared_export_spec(SharedExportPlatform::UnixElf, &[], Path::new("empty.ver"))
            .is_none()
    );

    let mac_path = Path::new("/tmp/mod.exports.txt");
    let (mac_body, mac_args) =
        build_shared_export_spec(SharedExportPlatform::MacOs, &syms, mac_path)
            .expect("macos spec");
    assert_eq!(SharedExportPlatform::MacOs.file_ext(), "exports.txt");
    assert_eq!(mac_body, "_PyInit_fast_buf\n_taut_add\n");
    assert_eq!(
        mac_args,
        vec!["-Wl,-exported_symbols_list,/tmp/mod.exports.txt"]
    );

    let elf_path = Path::new("/tmp/mod.exports.ver");
    let (elf_body, elf_args) =
        build_shared_export_spec(SharedExportPlatform::UnixElf, &syms, elf_path)
            .expect("unix elf spec");
    assert_eq!(SharedExportPlatform::UnixElf.file_ext(), "exports.ver");
    assert_eq!(
        elf_body,
        "{\n  global:\n    PyInit_fast_buf;\n    taut_add;\n  local:\n    *;\n};\n"
    );
    assert_eq!(
        elf_args,
        vec!["-Wl,--version-script,/tmp/mod.exports.ver"]
    );

    let win_path = Path::new(r"C:\Users\runner, admin\AppData\Local\Temp\fast_buf.exports.def");
    let (win_body, win_args) =
        build_shared_export_spec(SharedExportPlatform::WindowsMsvc, &syms, win_path)
            .expect("windows pe-coff spec");
    assert_eq!(SharedExportPlatform::WindowsMsvc.file_ext(), "exports.def");
    assert!(!win_body.contains("LIBRARY"));
    assert_eq!(win_body, "EXPORTS\n    PyInit_fast_buf\n    taut_add\n");
    assert_eq!(
        win_args,
        vec![
            "-Xlinker",
            r"/DEF:C:\Users\runner, admin\AppData\Local\Temp\fast_buf.exports.def",
        ]
    );
}

#[cfg(windows)]
#[test]
fn windows_shared_pyd_exports_def_symbols_with_clang() {
    use std::ffi::CString;

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn LoadLibraryA(lp_lib_file_name: *const std::ffi::c_char) -> *mut std::ffi::c_void;
        fn GetProcAddress(
            h_module: *mut std::ffi::c_void,
            lp_proc_name: *const std::ffi::c_char,
        ) -> *const std::ffi::c_void;
        fn FreeLibrary(h_module: *mut std::ffi::c_void) -> i32;
    }

    let c_path = unique_temp_path("win_export_test", "c");
    let obj_path = unique_temp_path("win_export_test", "obj");
    let def_path =
        unique_temp_path("win_export_test", SharedExportPlatform::WindowsMsvc.file_ext());
    let pyd_path = unique_temp_path("win_export_test", "pyd");

    // No `__declspec(dllexport)` — mirrors PE-COFF `.obj` emitted by Kova KIR.
    let c_src = "long long PyInit_fast_buf(void) { return 42; }\n\
                 long long internal_hidden_fn(void) { return 7; }\n";
    fs::write(&c_path, c_src).expect("write test C file");

    let comp = Command::new(host_c_compiler())
        .args(["-c", "-O2"])
        .arg(&c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .expect("compile test C object with clang");
    assert!(
        comp.status.success(),
        "clang -c failed: {}",
        String::from_utf8_lossy(&comp.stderr)
    );

    let syms = vec!["PyInit_fast_buf".to_string()];
    let (def_body, linker_args) =
        build_shared_export_spec(SharedExportPlatform::WindowsMsvc, &syms, &def_path)
            .expect("windows def spec");
    fs::write(&def_path, &def_body).expect("write .def file");

    let mut link_cmd = Command::new(host_c_compiler());
    link_cmd.arg("-shared");
    for arg in &linker_args {
        link_cmd.arg(arg);
    }
    let link = link_cmd
        .arg(&obj_path)
        .arg("-o")
        .arg(&pyd_path)
        .output()
        .expect("link test .pyd with clang");
    assert!(
        link.status.success(),
        "clang -shared failed: {}",
        String::from_utf8_lossy(&link.stderr)
    );

    let pyd_cstr = CString::new(pyd_path.to_str().expect("utf8 pyd path")).expect("cstr");
    let exp_name = CString::new("PyInit_fast_buf").expect("cstr");
    let hid_name = CString::new("internal_hidden_fn").expect("cstr");

    unsafe {
        let hmod = LoadLibraryA(pyd_cstr.as_ptr());
        assert!(!hmod.is_null(), "LoadLibraryA failed for {}", pyd_path.display());
        let exp_ptr = GetProcAddress(hmod, exp_name.as_ptr());
        assert!(
            !exp_ptr.is_null(),
            "GetProcAddress failed to find exported symbol PyInit_fast_buf"
        );
        let f: extern "C" fn() -> i64 =
            std::mem::transmute::<*const std::ffi::c_void, extern "C" fn() -> i64>(exp_ptr);
        assert_eq!(f(), 42);
        let hid_ptr = GetProcAddress(hmod, hid_name.as_ptr());
        assert!(
            hid_ptr.is_null(),
            "internal_hidden_fn must remain hidden from PE-COFF export table"
        );
        assert_ne!(FreeLibrary(hmod), 0);
    }

    let _ = fs::remove_file(&c_path);
    let _ = fs::remove_file(&obj_path);
    let _ = fs::remove_file(&def_path);
    let _ = fs::remove_file(&pyd_path);
    let _ = fs::remove_file(pyd_path.with_extension("lib"));
    let _ = fs::remove_file(pyd_path.with_extension("exp"));
}

#[test]
fn giant_unit_threshold_kbc_mem_budget_and_worker_bounds() {
    assert!(!is_giant_kova_split_unit(100_000, 20_000));
    assert!(is_giant_kova_split_unit(GIANT_KOVA_SPLIT_KIR_BYTES, 10_000));
    assert!(is_giant_kova_split_unit(500_000, GIANT_KOVA_SPLIT_KBC_BYTES));

    // In-memory KBC retention budget (`DEF-147`): small units stay zero-temp-file in RAM until
    // cumulative budget is reached; giant units always spill to temp `.kbc` immediately.
    assert!(should_keep_kbc_in_memory(100_000, 32_000, 0));
    assert!(should_keep_kbc_in_memory(
        100_000,
        32_000,
        MAX_INMEM_KBC_BUDGET_BYTES - 32_000
    ));
    assert!(!should_keep_kbc_in_memory(
        100_000,
        32_000,
        MAX_INMEM_KBC_BUDGET_BYTES - 31_999
    ));
    assert!(!should_keep_kbc_in_memory(
        GIANT_KOVA_SPLIT_KIR_BYTES,
        32_000,
        0
    ));
    assert!(!should_keep_kbc_in_memory(
        100_000,
        GIANT_KOVA_SPLIT_KBC_BYTES,
        0
    ));

    // Default static libkova runs sequentially (`1` worker) for minimal peak RSS & zero
    // allocator contention; subprocess mode defaults to `2` workers on multi-core hosts.
    assert_eq!(resolve_kova_split_workers_with_override(true, false, 30, None, 16), 1);
    assert_eq!(resolve_kova_split_workers_with_override(false, true, 30, None, 16), 2);
    assert_eq!(resolve_kova_split_workers_with_override(false, true, 30, None, 32), 2);
    // Explicit `TAUT_KOVA_JOBS` override is respected for static libkova and subprocesses.
    assert_eq!(resolve_kova_split_workers_with_override(true, false, 30, Some(4), 16), 4);
    assert_eq!(resolve_kova_split_workers_with_override(false, true, 30, Some(3), 16), 3);
    // Dynamic `dlopen` legacy `libkova` is always serialized for thread safety.
    assert_eq!(resolve_kova_split_workers_with_override(false, false, 30, Some(4), 16), 1);
    assert_eq!(resolve_kova_split_workers_with_override(true, false, 1, Some(4), 16), 1);
}

#[test]
fn fpd009_reentrant_vs_legacy_concurrency_invariants() {
    // 1. Fail-closed invariant: non-reentrant dynamic `libkova` MUST clamp concurrency to 1
    //    regardless of CPU count or explicit `TAUT_KOVA_JOBS` override!
    for cpus in [1usize, 4, 8, 16, 64] {
        for ov in [None, Some(1), Some(2), Some(8), Some(32)] {
            assert_eq!(
                resolve_kova_split_workers_for_mode(
                    KovaSplitExecMode::InProcDynamicLegacy,
                    36,
                    ov,
                    cpus
                ),
                1,
                "InProcDynamicLegacy must fail closed to 1 worker (cpus={cpus}, ov={ov:?})"
            );
        }
    }

    // 2. Reentrant `libkova` (`kova_compile_kbc_mem_reentrant`) unlocks bounded parallel workers
    //    (`min(cpus, 8)` by default) and ALWAYS respects explicit `TAUT_KOVA_JOBS=N`.
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcReentrant, 36, None, 1),
        1
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcReentrant, 36, None, 4),
        4
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcReentrant, 36, None, 16),
        8
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcReentrant, 5, None, 16),
        5
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcReentrant, 36, Some(1), 16),
        1
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcReentrant, 36, Some(4), 16),
        4
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcReentrant, 36, Some(12), 16),
        12
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcReentrant, 6, Some(12), 16),
        6
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcReentrant, 1, Some(8), 16),
        1
    );

    // 3. Static legacy and subprocess modes preserve backward-compatible defaults & overrides.
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcStaticLegacy, 36, None, 16),
        1
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::InProcStaticLegacy, 36, Some(6), 16),
        6
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::IsolatedSubproc, 36, None, 16),
        2
    );
    assert_eq!(
        resolve_kova_split_workers_for_mode(KovaSplitExecMode::IsolatedSubproc, 36, Some(6), 16),
        6
    );
}

#[test]
fn fpd009_reentrant_parallel_split_produces_byte_identical_objects_vs_serial() {
    let kova_bin = find_kova_binary().ok();
    if !can_use_kbc_mem_reentrant_in_process(kova_bin.as_deref()) {
        return;
    }

    let host_target = map_target_to_kova(None, Path::new("det_test")).expect("host target");
    if host_target.is_wasm {
        return;
    }

    // Build an 8-package multi-unit KIR module with distinct functions and shared rodata.
    let mut kir = String::from("module \"fpd009_det\"\n");
    let mut fn_to_pkg = BTreeMap::new();
    let mut buckets = BTreeMap::new();
    for p in 1..=8u32 {
        kir.push_str(&format!("data @str_{p} = \"pkg_{p}_payload\\00\", align 8\n"));
        buckets.insert(p, format!("det_pkg_{p}"));
    }
    for p in 1..=8u32 {
        for k in 0..4u32 {
            let fname = format!("taut_fn_p{p}_f{k}");
            fn_to_pkg.insert(fname.clone(), p);
            let next_p = if p == 8 { 1 } else { p + 1 };
            let callee = format!("taut_fn_p{next_p}_f0");
            kir.push_str(&format!(
                "\nfn @{fname}(i64, i64) -> (i64) cc(c) {{\n\
entry(i64 %a, i64 %b):\n\
    %s = sym_addr.ptr<as0> @str_{p}\n\
    %c = const.i64 {val}\n\
    %t1 = add.nsw.i64 %a, %b\n\
    %t2 = mul.nsw.i64 %t1, %c\n\
    %t3 = xor.i64 %t2, %a\n\
    ret %t3\n\
}}\n",
                val = (p * 17 + k * 3 + 1)
            ));
            let _ = callee;
        }
    }

    let plan = plan_split_kir_units(&kir, "fpd009_det", &fn_to_pkg, &buckets, 16)
        .expect("8-package KIR must split into 8 units");
    assert_eq!(plan.unit_count(), 8);

    // 1. Serial (`jobs = 1`) reference compilation through `kova_compile_kbc_mem_reentrant`.
    let mut serial_objs: Vec<Vec<u8>> = Vec::with_capacity(plan.unit_count());
    for i in 0..plan.unit_count() {
        let u = plan.assemble_unit(i);
        let kbc = encode_kir_text_to_kbc(&u.kir_text).expect("encode kbc");
        let obj = try_compile_kbc_mem_reentrant_in_process(
            kova_bin.as_deref(),
            &kbc,
            host_target.kova_name,
            "O3",
            false,
            None,
        )
        .expect("reentrant hook active")
        .expect("serial reentrant compile must succeed");
        assert!(obj.len() >= 64, "expected valid object bytes");
        serial_objs.push(obj);
    }

    // 2. Concurrent (`jobs = 8`) compilation across 8 OS threads.
    let par_slots: Vec<std::sync::Mutex<Option<Vec<u8>>>> =
        (0..plan.unit_count()).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|s| {
        let plan_ref = &plan;
        let slots_ref = &par_slots;
        let bin_ref = kova_bin.as_deref();
        let target_name = host_target.kova_name;
        for i in 0..plan.unit_count() {
            s.spawn(move || {
                let u = plan_ref.assemble_unit(i);
                let kbc = encode_kir_text_to_kbc(&u.kir_text).expect("encode kbc");
                let obj = try_compile_kbc_mem_reentrant_in_process(
                    bin_ref,
                    &kbc,
                    target_name,
                    "O3",
                    false,
                    None,
                )
                .expect("reentrant hook active")
                .expect("parallel reentrant compile must succeed");
                *slots_ref[i].lock().unwrap() = Some(obj);
            });
        }
    });

    for (i, slot) in par_slots.into_iter().enumerate() {
        let par_obj = slot.into_inner().unwrap().expect("parallel obj produced");
        assert_eq!(
            par_obj, serial_objs[i],
            "unit {i} object bytes diverged between TAUT_KOVA_JOBS=1 and 8 concurrent threads!"
        );
    }
}

#[test]
fn compute_exact_dominators_chk_matches_naive_reference() {
    use taut_mir::{BasicBlock, BlockId, MirFunction, MirTerminator, MirType, MirVal};

    fn naive_dominators_reference(
        f: &MirFunction,
        reachable: &BTreeSet<BlockId>,
    ) -> BTreeMap<BlockId, BTreeSet<BlockId>> {
        let mut doms: BTreeMap<BlockId, BTreeSet<BlockId>> = BTreeMap::new();
        let Some(entry_bb) = f.blocks.first().map(|b| b.id) else {
            return doms;
        };
        let mut raw_preds: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) {
                continue;
            }
            match &bb.term {
                MirTerminator::Jump { target, .. } => {
                    raw_preds.entry(*target).or_default().push(bb.id);
                }
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    raw_preds.entry(*then_bb).or_default().push(bb.id);
                    raw_preds.entry(*else_bb).or_default().push(bb.id);
                }
                _ => {}
            }
        }
        for &b in reachable {
            if b == entry_bb {
                let mut s = BTreeSet::new();
                s.insert(entry_bb);
                doms.insert(b, s);
            } else {
                doms.insert(b, reachable.clone());
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &b in reachable {
                if b == entry_bb {
                    continue;
                }
                let Some(ps) = raw_preds.get(&b) else {
                    continue;
                };
                let mut new_dom: Option<BTreeSet<BlockId>> = None;
                for p in ps {
                    if let Some(pd) = doms.get(p) {
                        new_dom = Some(match new_dom {
                            None => pd.clone(),
                            Some(cur) => cur.intersection(pd).copied().collect(),
                        });
                    }
                }
                if let Some(mut nd) = new_dom {
                    nd.insert(b);
                    if doms.get(&b) != Some(&nd) {
                        doms.insert(b, nd);
                        changed = true;
                    }
                }
            }
        }
        doms
    }

    fn make_cfg(edges: &[(u32, MirTerminator)]) -> MirFunction {
        let blocks = edges
            .iter()
            .map(|(id, term)| BasicBlock {
                id: BlockId(*id),
                label: format!("bb{id}"),
                params: Vec::new(),
                insts: Vec::new(),
                term: term.clone(),
            })
            .collect();
        MirFunction {
            name: "dom_test".to_string(),
            params: Vec::new(),
            param_types: Vec::new(),
            inout_params: Vec::new(),
            call_inout_writebacks: BTreeMap::new(),
            inout_move_out_loads: BTreeMap::new(),
            ret_ty: "Int".to_string(),
            ret_mir_ty: MirType::Int,
            is_arena: false,
            is_no_cow: false,
            is_fip: false,
            is_no_heap_alloc: false,
            is_checkfree: false,
            link_section: None,
            is_naked: false,
            is_used: false,
            blocks,
            loops: Vec::new(),
            val_types: BTreeMap::new(),
            val_int_widths: BTreeMap::new(),
            val_lines: BTreeMap::new(),
            val_spans: BTreeMap::new(),
            inst_spans: BTreeMap::new(),
            term_spans: BTreeMap::new(),
            val_origins: BTreeMap::new(),
            proved_no_overflow_vals: BTreeSet::new(),
            text_cmp_vals: BTreeSet::new(),
            unit_enum_eq_vals: BTreeSet::new(),
            local_types: BTreeMap::new(),
            local_type_names: BTreeMap::new(),
            val_type_names: BTreeMap::new(),
            local_stack_arrays: BTreeMap::new(),
            val_stack_arrays: BTreeMap::new(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: BTreeSet::new(),
            fbip_reuse_pairs: BTreeMap::new(),
            async_frame_vars: BTreeSet::new(),
            folded_constants: 0,
            dce_removed: 0,
        }
    }

    let j = |t: u32| MirTerminator::Jump {
        target: BlockId(t),
        args: Vec::new(),
    };
    let br = |t: u32, e: u32| MirTerminator::Branch {
        cond: MirVal(0),
        then_bb: BlockId(t),
        then_args: Vec::new(),
        else_bb: BlockId(e),
        else_args: Vec::new(),
    };
    let ret = || MirTerminator::Return(None);

    // 1. Irreducible multi-entry loop + self-loop + disconnected cycle in `reachable`.
    let irr = make_cfg(&[
        (0, br(1, 2)),
        (1, br(2, 3)),
        (2, br(1, 3)),
        (3, br(3, 4)),
        (4, ret()),
        (5, j(6)),
        (6, j(5)),
    ]);
    let all_ids: BTreeSet<BlockId> = (0..=6).map(BlockId).collect();
    assert_eq!(
        crate::borrow_release::compute_exact_dominators(&irr, &all_ids),
        naive_dominators_reference(&irr, &all_ids)
    );
    let reach_only: BTreeSet<BlockId> = (0..=4).map(BlockId).collect();
    assert_eq!(
        crate::borrow_release::compute_exact_dominators(&irr, &reach_only),
        naive_dominators_reference(&irr, &reach_only)
    );

    // 2. Deterministic seeded 40..110-block cyclic & irreducible CFG stress tests.
    let mut state: u64 = 0xDEAD_BEEF_CAFE_BABEu64;
    let mut next_u32 = || -> u32 {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 32) as u32
    };
    for trial in 0..8 {
        let n = 40 + (trial as u32) * 10;
        let mut edges = Vec::with_capacity(n as usize);
        for b in 0..n {
            let term = if b + 1 == n {
                ret()
            } else {
                match next_u32() % 5 {
                    0 => j((b + 1).min(n - 1)),
                    1 => br((b + 1).min(n - 1), next_u32() % n),
                    2 => br(next_u32() % n, (b + 1).min(n - 1)),
                    3 => br(next_u32() % n, next_u32() % n),
                    _ => ret(),
                }
            };
            edges.push((b, term));
        }
        let f = make_cfg(&edges);
        let reach: BTreeSet<BlockId> = (0..n).map(BlockId).collect();
        assert_eq!(
            crate::borrow_release::compute_exact_dominators(&f, &reach),
            naive_dominators_reference(&f, &reach),
            "CHK dominators diverged on random CFG trial {trial}"
        );
    }
}

#[test]
fn fpd009_concurrent_in_process_builds_allocate_unique_cache_tmp_obj_paths() {
    let shared_dir = std::env::temp_dir().join(format!(
        "taut_fpd009_tmp_unique_{}",
        std::process::id()
    ));
    let n_threads = 8usize;
    let per_thread = 64usize;
    let all_paths: std::sync::Mutex<Vec<PathBuf>> =
        std::sync::Mutex::new(Vec::with_capacity(n_threads * per_thread));

    std::thread::scope(|s| {
        let dir_ref = shared_dir.as_path();
        let out_ref = &all_paths;
        for _ in 0..n_threads {
            s.spawn(move || {
                let mut local = Vec::with_capacity(per_thread);
                for _ in 0..per_thread {
                    // Identical `(unit_tag, unit_idx, obj_ext)` across concurrent in-process builds
                    // sharing the same cache directory MUST produce strictly distinct temp `.o` paths.
                    local.push(unique_cache_tmp_obj_path(Some(dir_ref), "u1234abcd", 0, "o"));
                }
                out_ref.lock().unwrap().extend(local);
            });
        }
    });

    let paths = all_paths.into_inner().unwrap();
    let expected = n_threads * per_thread;
    assert_eq!(paths.len(), expected);
    let unique: std::collections::HashSet<PathBuf> = paths.iter().cloned().collect();
    assert_eq!(
        unique.len(),
        expected,
        "concurrent in-process builds MUST NOT collide on cache temp object filenames"
    );
    for p in &paths {
        assert_eq!(p.parent(), Some(shared_dir.as_path()));
        assert_eq!(p.extension().and_then(|e| e.to_str()), Some("o"));
    }
}
