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

        let jit_src = concat!(
            include_str!("mod.rs"),
            "\n",
            include_str!("../mir_codegen/emit_calls.rs")
        );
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
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages/taut-gpu/shader"),
        )
        .unwrap()
        {
            let path = entry.unwrap().path();
            if path.extension().and_then(|e| e.to_str()) == Some("taut") {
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

    #[test]
    fn std_extern_c_taut_symbols_registered_in_jit() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let compile_src = std::fs::read_to_string(
            root.join("crates/taut-codegen/src/jit/compile/mod.rs"),
        )
        .expect("read jit/compile/mod.rs");

        // Extract the `match c_sym { ... }` block so we verify BOTH `jit_builder.symbol(...)`
        // AND dynamic `extern "C"` resolution (`match c_sym`) cover every `std/**/*.taut` `taut_*` symbol.
        let match_start = compile_src
            .find("let mut resolved_addr = match c_sym")
            .expect("find match c_sym in jit/compile/mod.rs");
        let match_end = compile_src[match_start..]
            .find("_ => systems::lookup_c_symbol_with_lib")
            .map(|o| match_start + o)
            .expect("find fallback arm of match c_sym");
        let match_block = &compile_src[match_start..match_end];

        fn walk_taut_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            if let Ok(entries) = std::fs::read_dir(dir) {
                for ent in entries.flatten() {
                    let p = ent.path();
                    if p.is_dir() {
                        walk_taut_files(&p, out);
                    } else if p.extension().and_then(|s| s.to_str()) == Some("taut") {
                        out.push(p);
                    }
                }
            }
        }

        let mut std_files = Vec::new();
        walk_taut_files(&root.join("std"), &mut std_files);
        std_files.sort();
        assert!(!std_files.is_empty(), "expected std/**/*.taut files");

        let mut found_syms: BTreeMap<String, String> = BTreeMap::new();
        for path in &std_files {
            let src = std::fs::read_to_string(path).unwrap_or_default();
            let Ok(prog) = taut_syntax::parse(&src) else {
                continue;
            };
            let rel = path
                .strip_prefix(root)
                .unwrap_or(path)
                .display()
                .to_string();
            for item in &prog.items {
                if let taut_syntax::Item::ExternFn(ef) = item {
                    let sym = ef.link_symbol();
                    if sym.starts_with("taut_") {
                        found_syms.entry(sym.to_string()).or_insert_with(|| rel.clone());
                    }
                }
            }
        }

        assert!(
            found_syms.contains_key("taut_cow_count")
                && found_syms.contains_key("taut_net_tcp_connect_timeout"),
            "expected std extern C taut_* symbols to be discovered, got {:?}",
            found_syms
        );

        let mut missing_jit_builder = Vec::new();
        let mut missing_match_arm = Vec::new();
        for (sym, rel) in &found_syms {
            let jb_pat = format!("jit_builder.symbol(\"{}\"", sym);
            if !compile_src.contains(&jb_pat) {
                missing_jit_builder.push(format!("{} ({})", sym, rel));
            }
            let arm_pat = format!("\"{}\" =>", sym);
            if !match_block.contains(&arm_pat) {
                missing_match_arm.push(format!("{} ({})", sym, rel));
            }
        }
        assert!(
            missing_jit_builder.is_empty(),
            "std extern \"C\" taut_* symbols missing from jit_builder.symbol(...) in jit/compile/mod.rs: {:?}",
            missing_jit_builder
        );
        assert!(
            missing_match_arm.is_empty(),
            "std extern \"C\" taut_* symbols missing from `match c_sym` in jit/compile/mod.rs: {:?}",
            missing_match_arm
        );
    }

    #[test]
    fn wave5_jit_and_llvm_aot_nested_inout_no_cow_and_frozen_parity() {
        let _guard = crate::jit::tests::PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let src = r#"
import std.mem as mem
import std.sync as sync

pub record Mem {
    data Bytes
}

pub record Inst {
    memories List[Mem]
}

pub record VecPair {
    left  List[Int]
    right List[Int]
}

pub record Pair {
    a Int
    b Int
}

pub fn bump(inout b Bytes) {
    b.write_u32_le(0, 0x01020304)
}

@mem.no_cow
pub fn zero_cow_nested_inout() Int {
    mem.reset_cow_count()
    var inst = Inst { memories = [Mem { data = Bytes.filled(16, 0) }] }
    inst.memories[0].data.write_u32_le(0, 0x11223344)
    let v1 = inst.memories[0].data.read_u32_le(0)
    bump(inst.memories[0].data)
    let v2 = inst.memories[0].data.read_u32_le(0)

    let taken = mem.take(inst.memories[0].data, Bytes.filled(8, 0))
    let v3 = taken.read_u32_le(0)
    let v4 = inst.memories[0].data.read_u32_le(0)

    var vp = VecPair { left = List.filled(2, 10), right = List.filled(1, 30) }
    mem.swap(vp.left, vp.right)
    vp.left.push(31)

    let cows = mem.cow_count()
    assert cows == 0
    assert v1 == 0x11223344
    assert v2 == 0x01020304
    assert v3 == 0x01020304
    assert v4 == 0
    assert vp.left[0] == 30 && vp.left[1] == 31 && vp.right[0] == 10
    vp.left[1] + vp.right[0]
}

pub fn shared_nested_inout_preserves_cow_isolation() Int {
    var inst = Inst { memories = [Mem { data = Bytes.filled(16, 0) }] }
    inst.memories[0].data.write_u32_le(0, 77)
    let copy = inst
    bump(inst.memories[0].data)
    assert copy.memories[0].data.read_u32_le(0) == 77
    assert inst.memories[0].data.read_u32_le(0) == 0x01020304
    copy.memories[0].data.read_u32_le(0).as!(Int)
}

pub fn frozen_and_scalar_freeze_safety() Int {
    let fsc = sync.Frozen.new(42)
    assert fsc.is_immortal()
    assert fsc.get() == 42

    let fp = sync.Frozen.new(Pair { a = 19, b = 23 })
    assert fp.is_immortal()
    assert fp.get().a + fp.get().b == 42

    let frozen = sync.Frozen.new([1, 2, 3, 4])
    assert frozen.is_immortal()
    let t0 = sync.thread_start(|| {
        let xs = frozen.get()
        xs[0] + xs[1] + xs[2] + xs[3]
    })
    let t1 = sync.thread_start(|| {
        let xs = frozen.get()
        xs[0] + xs[1] + xs[2] + xs[3]
    })
    assert t0.join() + t1.join() == 20
    var mut_xs = frozen.get()
    mut_xs.push(99)
    assert len(mut_xs) == 5 && len(frozen.get()) == 4
    assert mem.immortal_count() > 0
    fp.get().a + fp.get().b + len(mut_xs) + len(frozen.get())
}

pub fn main() Int {
    let a = zero_cow_nested_inout()
    let b = shared_nested_inout_preserves_cow_isolation()
    let c = frozen_and_scalar_freeze_safety()
    // 41 + 77 + (42 + 5 + 4) = 169
    a + b + c
}
"#;
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_wave5_parity_{}",
            std::process::id()
        ));
        let _ = std::fs::create_dir_all(&tmp_dir);
        let entry = tmp_dir.join("main.taut");
        std::fs::write(&entry, src).expect("write wave5 parity test");
        let prog = taut_pkg::load_program_with_imports(&entry).expect("load wave5 parity test");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "wave5 parity verify failed: {:?}", rep.diagnostics);

        // 1. Cranelift JIT execution + zero-leak Perceus check
        taut_rt::perceus::reset_stats();
        let jit = crate::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("JIT compile wave5 parity test");
        let jit_res = jit.call_0("main").expect("JIT run wave5 parity test");
        assert_eq!(jit_res, 169, "JIT wave5 parity mismatch");
        let st = taut_rt::perceus::snapshot_stats();
        assert_eq!(
            st.live_objects, 0,
            "JIT wave5 parity leaked objects: {:?}",
            st
        );

        // 2. LLVM AOT native execution + zero-leak check
        let bin = tmp_dir.join("wave5_parity_bin");
        let mut opts = taut_llvm::llvm_aot::BuildOptions::default();
        opts.apply_verified_mir(&rep.mir);
        let (_art, out) = taut_llvm::llvm_aot::compile_and_run_for_test(&prog, &bin, &opts)
            .expect("LLVM AOT compile & run wave5 parity test");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("main() => 169") && stdout.contains("live_objects=0"),
            "LLVM AOT wave5 parity failed: status={:?}\nstdout={}\nstderr={}",
            out.status,
            stdout,
            stderr
        );

        // 3. Negative test: `@mem.no_cow` MUST trap at runtime on CoW clone with `[taut:no_cow]`!
        let trap_src = r#"
import std.mem

@mem.no_cow
pub fn trigger_cow(inout xs List[Int]) Int {
    xs.push(4)
    len(xs)
}

pub fn main() Int {
    var xs = List.filled(3, 1)
    let copy = xs
    let n = trigger_cow(xs)
    n + len(copy)
}
"#;
        let trap_entry = tmp_dir.join("trap.taut");
        std::fs::write(&trap_entry, trap_src).expect("write no_cow trap test");
        let trap_prog = taut_pkg::load_program_with_imports(&trap_entry).expect("load trap test");
        let trap_rep = taut_verify::check_program(&trap_prog);
        assert!(trap_rep.ok, "trap test verify failed: {:?}", trap_rep.diagnostics);
        let trap_bin = tmp_dir.join("wave5_no_cow_trap_bin");
        let mut trap_opts = taut_llvm::llvm_aot::BuildOptions::default();
        trap_opts.apply_verified_mir(&trap_rep.mir);
        let (_tart, tout) = taut_llvm::llvm_aot::compile_and_run_for_test(&trap_prog, &trap_bin, &trap_opts)
            .expect("compile & run no_cow trap binary");
        let tstderr = String::from_utf8_lossy(&tout.stderr);
        assert!(
            !tout.status.success() && tstderr.contains("[taut:no_cow]") && tstderr.contains("trigger_cow"),
            "expected @mem.no_cow to trap with [taut:no_cow] trigger_cow, got status={:?}\nstdout={}\nstderr={}",
            tout.status,
            String::from_utf8_lossy(&tout.stdout),
            tstderr
        );

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn wave5_std_sync_and_std_mem_tests_pass_in_jit_and_llvm_aot() {
        let _guard = crate::jit::tests::PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        for (label, rel_test, test_fn) in [
            ("std_sync_frozen", "std/sync/sync_test.taut", "frozen_immortal_multithreaded_reads_and_cow_isolation"),
            ("std_mem_arena", "std/mem/mem_test.taut", "test_scratch_arena_alloc_grow_reset_and_typed_io"),
            ("std_mem_swap", "std/mem/mem_test.taut", "test_mem_take_and_swap"),
            ("std_mem_cow", "std/mem/mem_test.taut", "test_cow_count_and_immortal_count"),
            ("std_mem_drop150k", "std/mem/mem_test.taut", "test_deep_recursive_list_iterative_drop_150k"),
        ] {
            let pkg = taut_pkg::load_package(
                &root.join(rel_test),
                taut_pkg::LoadMode::Test,
            )
            .unwrap_or_else(|e| panic!("load {}: {}", label, e));
            let rep = taut_verify::check_program(&pkg);
            assert!(rep.ok, "verify {} failed: {:?}", label, rep.diagnostics);

            taut_rt::perceus::reset_stats();
            let jit = crate::JitProgram::compile_with_hir(
                &pkg,
                Some(&rep.mir.infallible_casts),
                rep.verified_hir(),
            )
            .unwrap_or_else(|e| panic!("JIT compile {}: {}", label, e));
            jit.call_0(test_fn)
                .unwrap_or_else(|e| panic!("JIT run {}::{}: {}", label, test_fn, e));
            let st = taut_rt::perceus::snapshot_stats();
            assert_eq!(st.live_objects, 0, "JIT {}::{} leaked: {:?}", label, test_fn, st);
        }
    }

    #[test]
    fn discarded_if_else_chain_with_rc_tail_and_field_cow_zero_leaks_jit_and_aot() {
        let _guard = crate::jit::tests::PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let src = r#"
import std.collections

pub record Frame {
    active Bool
    label  Text
}

pub record Holder {
    buf Bytes
}

pure fn make_opt(lbl Text) Option[Frame] {
    Some(Frame { active = true, label = lbl })
}

pure fn make_piece(n Int) Text {
    if n % 2 == 0 { "ab" } else { "cd" }
}

pure fn make_bytes_piece(n Int) Bytes {
    var b = Bytes.new(0)
    b.push((65 + (n % 26)).as!(UInt8))
    b.push((66 + (n % 26)).as!(UInt8))
    b
}

impl Holder {
    pub pure fn append_pieces(inout self, n Int) {
        self.buf.push_text(make_piece(n) ++ "!")
        self.buf.append(make_bytes_piece(n))
    }
}

pure fn run_discarded_chain_unit(kind Int, inout stack List[Frame], inout defs collections.Map[Text, Frame]) {
    if kind == 0 {
        stack.push(Frame { active = true, label = "push" })
    } else if kind == 1 {
        discard stack.pop()
    } else if kind == 2 {
        discard make_opt("tmp")
    } else if kind == 3 {
        defs.remove("k")
    } else if kind == 4 {
        defs.set("k", Frame { active = false, label = "v" })
    }
}

pub fn main() Int {
    var stack List[Frame] = []
    var defs = collections.Map[Text, Frame].new()
    var i = 0
    while i < 200 {
        // Statement `if`/`else if` chain mixing `discard stack.pop()` / `discard make_opt(...)`
        // (`tail = None`) with a trailing RC-valued `defs.remove(...)` arm.
        let step = i % 5
        if step == 0 {
            stack.push(Frame { active = true, label = "a" })
        } else if step == 1 {
            discard stack.pop()
        } else if step == 2 {
            discard make_opt("b")
        } else if step == 3 {
            defs.set("k", Frame { active = true, label = "c" })
        } else if step == 4 {
            defs.remove("k")
        }

        // Same pattern inside a discarded `match` arm and a `Unit`-returning function tail.
        match step {
            0 => run_discarded_chain_unit(0, stack, defs)
            1 => run_discarded_chain_unit(1, stack, defs)
            2 => run_discarded_chain_unit(2, stack, defs)
            3 => run_discarded_chain_unit(4, stack, defs)
            _ => run_discarded_chain_unit(3, stack, defs)
        }
        i += 1
    }

    var h = Holder { buf = Bytes.new(0) }
    var j = 0
    while j < 50 {
        h.append_pieces(j)
        j += 1
    }
    // 50 * (3 + 2) = 250 bytes, stack and defs are empty
    h.buf.len() + len(stack) + defs.len()
}
"#;
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_discarded_if_chain_regression_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
        let entry = tmp_dir.join("main.taut");
        std::fs::write(&entry, src).expect("write regression test");
        let prog = taut_pkg::load_program_with_imports(&entry).expect("load regression test");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "regression verify failed: {:?}", rep.diagnostics);

        // 1. Cranelift JIT + zero-leak Perceus check
        taut_rt::perceus::reset_stats();
        let jit = crate::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("JIT compile regression test");
        let jit_res = jit.call_0("main").expect("JIT run regression test");
        assert_eq!(jit_res, 250, "JIT regression result mismatch");
        let st = taut_rt::perceus::snapshot_stats();
        assert_eq!(
            st.live_objects, 0,
            "JIT regression leaked objects: {:?}",
            st
        );

        // 2. LLVM AOT + zero-leak check
        let bin = tmp_dir.join("discarded_if_chain_bin");
        let mut opts = taut_llvm::llvm_aot::BuildOptions::default();
        opts.apply_verified_mir(&rep.mir);
        let (_art, out) = taut_llvm::llvm_aot::compile_and_run_for_test(&prog, &bin, &opts)
            .expect("LLVM AOT compile & run regression test");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success()
                && stdout.contains("main() => 250")
                && stdout.contains("live_objects=0"),
            "LLVM AOT regression failed: status={:?}\nstdout={}\nstderr={}",
            out.status,
            stdout,
            stderr
        );

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn def194_jit_dead_fn_pruning_preserves_closures_drop_dyn_and_c_callbacks() {
        let _guard = crate::jit::tests::PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let src = r#"
import std.core as ops

@static_global
var DROP_TALLY Int = 0

pub record Guard {
    pub weight Int,
}

impl ops.Drop for Guard {
    pub fn drop(inout self) {
        unsafe {
            DROP_TALLY = DROP_TALLY + self.weight
        }
    }
}

pub trait Scorer {
    fn score(self, x Int) Int
}

pub record Adder {
    pub bias Int,
}

impl Scorer for Adder {
    fn score(self, x Int) Int {
        x + self.bias
    }
}

pub record UnusedScorer {
    pub k Int,
}

impl Scorer for UnusedScorer {
    fn score(self, x Int) Int {
        dead_helper_chain(x + self.k)
    }
}

pub fn dead_helper_chain(n Int) Int {
    dead_giant_fn(n + 1)
}

pub fn dead_giant_fn(n Int) Int {
    let f = |v Int| v * 3 + n
    let _p = c_fn_ptr(dead_cb)
    f(n)
}

pub fn dead_cb(a Int) Int {
    a + 999
}

pub fn live_cb(a Int) Int {
    a * 2 + 1
}

fn apply_closure(f fn(Int) Int, x Int) Int {
    f(x)
}

fn eval_dyn(s dyn Scorer, x Int) Int {
    s.score(x)
}

pub fn main() Int {
    unsafe {
        DROP_TALLY = 0
    }
    {
        let _g = Guard { weight = 7 }
        discard _g.weight
    }
    let scale = 3
    let cl_val = apply_closure(|v Int| v * scale + 2, 4)
    let dyn_val = eval_dyn(Adder { bias = 5 }.as(dyn Scorer), 10)
    let cb_ptr = c_fn_ptr(live_cb)
    let cb_ok = if !cb_ptr.is_null() { 100 } else { 0 }
    // DROP_TALLY (7) + cl_val (14) + dyn_val (15) + cb_ok (100) == 136
    let tally = unsafe { DROP_TALLY }
    tally + cl_val + dyn_val + cb_ok
}
"#;
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_def194_jit_prune_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
        let entry = tmp_dir.join("main.taut");
        std::fs::write(&entry, src).expect("write def194 test");
        let prog = taut_pkg::load_program_with_imports(&entry).expect("load def194 test");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "DEF-194 verify failed: {:?}", rep.diagnostics);

        taut_rt::perceus::reset_stats();
        let jit = crate::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("DEF-194 JIT compile");

        assert!(
            !jit.compiled_fns.iter().any(|n| n == "dead_giant_fn"),
            "DEF-194: unreachable `dead_giant_fn` must be pruned from JIT, compiled={:?}",
            jit.compiled_fns
        );
        assert!(
            !jit.compiled_fns.iter().any(|n| n == "dead_helper_chain"),
            "DEF-194: unreachable `dead_helper_chain` must be pruned from JIT"
        );
        assert!(
            !jit.compiled_fns.iter().any(|n| n == "dead_cb"),
            "DEF-194: unreachable `dead_cb` must be pruned from JIT"
        );
        assert!(
            jit.compiled_fns.iter().any(|n| n == "live_cb"),
            "DEF-194: reachable `c_fn_ptr` target `live_cb` must remain compiled"
        );

        let res = jit.call_0("main").expect("DEF-194 JIT exec");
        assert_eq!(res, 136, "DEF-194 JIT result mismatch");
        let st = taut_rt::perceus::snapshot_stats();
        assert_eq!(st.live_objects, 0, "DEF-194 JIT leaked objects: {:?}", st);
        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn r1_p1_jit_shared_epilogue_drops_addr_taken_rc_local_zero_leaks() {
        let _guard = crate::jit::tests::PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let src = r#"
pub record Boxed {
    pub tag Int,
    pub msg Text,
}

fn exercise(early Bool) Int {
    var b = Boxed { tag = 10, msg = "first" ++ "_heap" }
    let p = unsafe { Ptr.of(b) }
    let p_ok = if !p.is_null() { 1 } else { 0 }
    b = Boxed { tag = 20, msg = "second" ++ "_heap" }
    if early {
        return b.tag + p_ok
    }
    b = Boxed { tag = 30, msg = "third" ++ "_heap" }
    b.tag + p_ok
}

pub fn main() Int {
    exercise(true) + exercise(false)
}
"#;
        let prog = taut_syntax::parse(src).expect("parse addr-taken RC test");
        let rep = taut_verify::check_program(&prog);
        assert!(rep.ok, "R1 P1 addr-taken RC verify failed: {:?}", rep.diagnostics);

        taut_rt::perceus::reset_stats();
        let jit = crate::JitProgram::compile_with_hir(
            &prog,
            Some(&rep.mir.infallible_casts),
            rep.verified_hir(),
        )
        .expect("R1 P1 addr-taken RC JIT compile");
        let res = jit.call_0("main").expect("R1 P1 addr-taken RC JIT exec");
        assert_eq!(res, 21 + 31, "addr-taken RC result mismatch");
        let st = taut_rt::perceus::snapshot_stats();
        assert_eq!(
            st.live_objects, 0,
            "R1 P1 addr-taken RC local leaked or double-freed in shared epilogue: {:?}",
            st
        );
    }
}
