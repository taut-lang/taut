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
    // Dynamic `dlopen` `libkova` is always serialized for thread safety.
    assert_eq!(resolve_kova_split_workers_with_override(false, false, 30, Some(4), 16), 1);
    assert_eq!(resolve_kova_split_workers_with_override(true, false, 1, Some(4), 16), 1);
}
