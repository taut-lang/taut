#[cfg(test)]
mod registry_parity_tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::Path;

    #[test]
    fn builtin_registry_cross_backend_parity() {
        let sigs: BTreeMap<&str, &taut_verify::BuiltinSig> = taut_verify::BUILTIN_SIGS
            .iter()
            .map(|s| (s.name, s))
            .collect();

        let jit_src = concat!(include_str!("mod.rs"), "\n", include_str!("fn_lower.rs"));
        let rt_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../taut-llvm/runtime/c");
        let rt_c_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../taut-rt-src/c");
        let perceus_c = std::fs::read_to_string(rt_c_dir.join("taut_perceus_core.c")).unwrap();
        let portable_c = std::fs::read_to_string(rt_c_dir.join("taut_portable_core.c")).unwrap();
        let systems_c = std::fs::read_to_string(rt_c_dir.join("taut_systems_core.c")).unwrap();
        let os_c = std::fs::read_to_string(rt_c_dir.join("taut_os.c")).unwrap();
        let net_c = std::fs::read_to_string(rt_c_dir.join("taut_net.c")).unwrap();
        let sync_c = std::fs::read_to_string(rt_c_dir.join("taut_sync.c")).unwrap();
        let http_c = std::fs::read_to_string(rt_c_dir.join("taut_http.c")).unwrap();
        let simd_c = std::fs::read_to_string(rt_c_dir.join("taut_simd_rt.c")).unwrap();
        let aot_core_c = std::fs::read_to_string(rt_c_dir.join("taut_aot_core.c")).unwrap();
        let mut all_aot_c = format!(
            "{perceus_c}\n{portable_c}\n{systems_c}\n{os_c}\n{net_c}\n{sync_c}\n{http_c}\n{simd_c}\n{aot_core_c}\n"
        );
        for entry in std::fs::read_dir(&rt_dir).expect("read taut-llvm/runtime/c") {
            let p = entry.unwrap().path();
            if p.extension().and_then(|e| e.to_str()) == Some("c")
                && p.file_name().and_then(|n| n.to_str()) != Some("taut_wasm32_rt.c")
                && p.file_name().and_then(|n| n.to_str()) != Some("taut_freestanding_rt.c")
            {
                all_aot_c.push_str(&std::fs::read_to_string(&p).unwrap());
                all_aot_c.push('\n');
            }
        }
        let wasm_shell_c = std::fs::read_to_string(rt_dir.join("taut_wasm32_rt.c")).unwrap();
        let wasm_c = format!("{perceus_c}\n{portable_c}\n{wasm_shell_c}");

        // Anti-duplication guard: portable C functions defined in `taut_portable_core.c` must
        // NEVER be copy-pasted back into `taut_aot_core.c`, `taut_wasm32_rt.c`, or `taut_freestanding_rt.c`,
        // and unified single-source C11 runtime symbols (`taut_systems_core.c`, `taut_os.c`, `taut_net.c`)
        // must NEVER be duplicated back into `crates/taut-rt/src/{syscalls,systems}.rs`.
        let collect_c_defs = |src: &str| -> BTreeSet<String> {
            let mut defs = BTreeSet::new();
            for line in src.lines() {
                let trimmed = line.trim();
                if trimmed.starts_with("int64_t taut_") && trimmed.ends_with('{') {
                    if let Some(name) = trimmed
                        .strip_prefix("int64_t ")
                        .and_then(|s| s.split('(').next())
                    {
                        defs.insert(name.to_string());
                    }
                }
            }
            defs
        };
        let portable_defs = collect_c_defs(&portable_c);
        for (shell_name, shell_path) in [
            ("taut_aot_core.c", rt_c_dir.join("taut_aot_core.c")),
            ("taut_wasm32_rt.c", rt_dir.join("taut_wasm32_rt.c")),
            ("taut_freestanding_rt.c", rt_dir.join("taut_freestanding_rt.c")),
        ] {
            let shell_src = std::fs::read_to_string(&shell_path).unwrap();
            for def in &portable_defs {
                let sig = format!("int64_t {def}(");
                assert!(
                    !shell_src.contains(&sig),
                    "Duplicate portable runtime definition `{def}` found in {shell_name} (already defined in crates/taut-rt-src/c/taut_portable_core.c)!"
                );
            }
        }
        let rt_src_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../taut-rt/src");
        let rust_rt_src = format!(
            "{}\n{}",
            std::fs::read_to_string(rt_src_dir.join("syscalls.rs")).unwrap(),
            std::fs::read_to_string(rt_src_dir.join("systems.rs")).unwrap(),
        );
        for (c_name, c_src) in [
            ("taut_portable_core.c", &portable_c),
            ("taut_systems_core.c", &systems_c),
            ("taut_os.c", &os_c),
            ("taut_net.c", &net_c),
            ("taut_sync.c", &sync_c),
            ("taut_http.c", &http_c),
            ("taut_simd_rt.c", &simd_c),
        ] {
            for def in collect_c_defs(c_src) {
                let rust_def = format!("pub extern \"C\" fn {def}(");
                assert!(
                    !rust_rt_src.contains(&rust_def),
                    "Duplicate Rust runtime definition `{def}` found in crates/taut-rt/src/{{syscalls,systems}}.rs (already defined in crates/taut-rt-src/c/{c_name})!"
                );
            }
        }

        // 1. Declarative BuiltinId / TargetSupport registry invariants (zero C symbols in root AST crate!)
        let builtins_rs = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../taut-syntax/src/builtins.rs"),
        )
        .unwrap();
        assert!(
            !builtins_rs.contains("\"taut_"),
            "root AST crate `taut-syntax/src/builtins.rs` must NOT contain backend C symbol names!"
        );
        let mut mir_src = String::new();
        for entry in std::fs::read_dir(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../taut-mir/src"),
        )
        .unwrap()
        {
            let path = entry.unwrap().path();
            if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                mir_src.push('\n');
                mir_src.push_str(&std::fs::read_to_string(&path).unwrap());
            }
        }
        let mut gpu_src = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../taut-syntax/src/gpu_ir.rs"),
        )
        .unwrap();
        for entry in std::fs::read_dir(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../taut-gpu/src/gpu_shader"),
        )
        .unwrap()
        {
            let path = entry.unwrap().path();
            if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                gpu_src.push('\n');
                gpu_src.push_str(&std::fs::read_to_string(&path).unwrap());
            }
        }
        let mut seen_decl_names = BTreeSet::new();
        for (idx, decl) in taut_syntax::BUILTIN_DECLS.iter().enumerate() {
            assert_eq!(
                decl.id.0 as usize, idx,
                "BuiltinId dense index mismatch for `{}`",
                decl.name
            );
            assert!(
                seen_decl_names.insert(decl.name),
                "duplicate BuiltinDecl `{}`",
                decl.name
            );
            let quoted_name = format!("\"{}\"", decl.name);
            if decl.targets.contains(taut_syntax::TargetSupport::MIR_EVAL) {
                assert!(
                    mir_src.contains(&quoted_name),
                    "Builtin `{}` declares TargetSupport::MIR_EVAL but is missing from taut-mir",
                    decl.name
                );
            }
            if decl.targets.contains(taut_syntax::TargetSupport::GPU) {
                assert!(
                    gpu_src.contains(&quoted_name),
                    "Builtin `{}` declares TargetSupport::GPU but is missing from taut-gpu / gpu_ir",
                    decl.name
                );
            }
        }

        // 2. Backend C-ABI syscall mappings must match declarative BuiltinDecl signatures & target support!
        let mut seen_names = BTreeSet::new();
        for spec in taut_lower::common::CORE_SYSCALLS {
            assert!(
                seen_names.insert(spec.taut_name),
                "duplicate CORE_SYSCALLS entry `{}`",
                spec.taut_name
            );
            let decl_opt = if !spec.taut_name.starts_with("__cell_") {
                let Some(bsig) = sigs.get(spec.taut_name) else {
                    panic!(
                        "CORE_SYSCALLS builtin `{}` is missing from taut_syntax::BUILTIN_DECLS",
                        spec.taut_name
                    );
                };
                assert!(
                    spec.builtin_decl().is_some(),
                    "CoreSyscallSpec::builtin_decl() failed for `{}`",
                    spec.taut_name
                );
                assert!(
                    bsig.targets.contains(taut_syntax::TargetSupport::HOST_JIT)
                        && bsig.targets.contains(taut_syntax::TargetSupport::LLVM_AOT),
                    "CORE_SYSCALLS builtin `{}` must declare HOST_JIT | LLVM_AOT support",
                    spec.taut_name
                );
                // `mutex_new` / `chan_new` / `chan_bounded` append a compiler-synthesized `is_rc` flag in C ABI.
                let expected_c_arity = if matches!(spec.taut_name, "mutex_new" | "chan_new" | "chan_bounded") {
                    bsig.arity + 1
                } else {
                    bsig.arity
                };
                assert_eq!(
                    spec.arity, expected_c_arity,
                    "arity drift for builtin `{}`: lower={} vs expected_c={}",
                    spec.taut_name, spec.arity, expected_c_arity
                );
                Some(*bsig)
            } else {
                None
            };
            if !spec.c_symbol.is_empty() {
                let quoted = format!("\"{}\"", spec.c_symbol);
                assert!(
                    jit_src.contains(&quoted),
                    "CORE_SYSCALLS symbol `{}` ({}) is missing from JIT symbol registration in compile.rs",
                    spec.c_symbol,
                    spec.taut_name
                );
                assert!(
                    spec.taut_name.starts_with("simd_") || all_aot_c.contains(spec.c_symbol),
                    "CORE_SYSCALLS symbol `{}` ({}) is missing from crates/taut-llvm/runtime/c/*.c",
                    spec.c_symbol,
                    spec.taut_name
                );
                if let Some(decl) = decl_opt {
                    if decl.targets.contains(taut_syntax::TargetSupport::WASM32)
                        && !spec.taut_name.starts_with("simd_")
                    {
                        assert!(
                            wasm_c.contains(spec.c_symbol),
                            "Builtin `{}` ({}) declares TargetSupport::WASM32 but is missing from taut_wasm32_rt.c!",
                            spec.c_symbol,
                            spec.taut_name
                        );
                    }
                }
            }
        }
    }
}
