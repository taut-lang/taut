use super::*;

unsafe extern "C" {
    fn taut_alloc_scope_prepare(cap_bytes: i64) -> i64;
    fn taut_alloc_scope_commit();
    fn taut_alloc_scope_enter(cap_bytes: i64) -> i64;
    fn taut_alloc_scope_exit(mark: i64);
    fn taut_alloc_scope_used() -> i64;
    fn taut_alloc_scope_active() -> i64;
}

impl JitProgram {
    pub fn compile(program: &Program) -> Result<Self, String> {
        Self::compile_with_hir(program, None, None)
    }

    pub fn compile_with_hir(
        program: &Program,
        infallible_casts: Option<&ProofSet>,
        hir: Option<&VerifiedHir>,
    ) -> Result<Self, String> {
        let checked_overflow = std::env::var("TAUT_UNCHECKED_OVERFLOW").as_deref() != Ok("1");
        Self::compile_with_options(program, infallible_casts, hir, None, checked_overflow)
    }

    pub fn compile_with_options(
        program: &Program,
        infallible_casts: Option<&ProofSet>,
        hir: Option<&VerifiedHir>,
        proved_no_overflow: Option<&ProofSet>,
        checked_overflow: bool,
    ) -> Result<Self, String> {
        Self::compile_with_proofs(
            program,
            infallible_casts,
            hir,
            proved_no_overflow,
            None,
            checked_overflow,
        )
    }

    pub fn compile_with_proofs(
        program: &Program,
        infallible_casts: Option<&ProofSet>,
        hir: Option<&VerifiedHir>,
        proved_no_overflow: Option<&ProofSet>,
        proved_nonzero_divs: Option<&ProofSet>,
        checked_overflow: bool,
    ) -> Result<Self, String> {
        Self::compile_with_proofs_and_roots(
            program,
            infallible_casts,
            hir,
            proved_no_overflow,
            proved_nonzero_divs,
            checked_overflow,
            None,
        )
    }

    pub fn compile_with_proofs_and_roots(
        program: &Program,
        infallible_casts: Option<&ProofSet>,
        hir: Option<&VerifiedHir>,
        proved_no_overflow: Option<&ProofSet>,
        proved_nonzero_divs: Option<&ProofSet>,
        checked_overflow: bool,
        entry_roots: Option<&[String]>,
    ) -> Result<Self, String> {
        let mut prepared =
            prepare_program_for_codegen_with_hir(program, infallible_casts, hir, |_| Ok(()))?;
        let layouts = LayoutTable::compute(&prepared);
        taut_lower::mir_prep::preprocess_program_for_mir_llvm(&mut prepared.program, &layouts);
        // Lower single-source SSA MIR before erasing `@layout.niche` Option signatures and
        // before declaring Cranelift functions, vtables, and C callback trampolines so
        // dead-function pruning (`DEF-194`) skips unreachable imported functions and ABI/RC
        // metadata sees erased scalar signatures automatically.
        let text_cmp_nodes = hir.map(|h| &h.text_cmp_nodes);
        let wrapping_arith_nodes = hir.map(|h| &h.wrapping_arith_nodes);
        let const_if_conds = hir.map(|h| &h.const_if_conds);
        let comptime_type_props = hir.map(|h| &h.comptime_type_props);
        let prepared_ssa_mir = {
            let hints = taut_mir::MirProofHints {
                proved_no_overflow: proved_no_overflow.cloned().unwrap_or_default(),
                proved_nonzero_divs: proved_nonzero_divs.cloned().unwrap_or_default(),
                infallible_casts: infallible_casts.cloned().unwrap_or_default(),
                wrapping_arith_nodes: wrapping_arith_nodes.cloned().unwrap_or_default(),
                const_if_conds: const_if_conds.cloned().unwrap_or_default(),
                try_error_conversions: hir.map(|h| h.try_error_conversions.clone()).unwrap_or_default(),
                cast_conversions: hir.map(|h| h.cast_conversions.clone()).unwrap_or_default(),
                comptime_type_props: comptime_type_props.cloned().unwrap_or_default(),
                type_pool: hir.map(|h| h.type_pool.clone()).unwrap_or_default(),
                expr_type_ids: hir.map(|h| h.expr_type_ids.clone()).unwrap_or_default(),
                niche_types: hir.map(|h| h.niche_types.clone()).unwrap_or_default(),
                unchecked_overflow: !checked_overflow,
                text_cmp_nodes: text_cmp_nodes.cloned().unwrap_or_default(),
                ..Default::default()
            };
            taut_mir::lower_program_to_ssa_mir(&prepared.program, &hints)
        };
        taut_lower::layout::erase_niche_option_sigs(&mut prepared.program, &layouts.layout_engine);
        let program = &prepared.program;
        let check_host_errors = program_calls_builtin(program, "tg_host_unsupported")
            || program_calls_builtin(program, "panic");
        let dyn_interfaces = &prepared.dyn_interfaces;
        let vtable_ifaces: BTreeMap<String, String> = prepared
            .vtables
            .iter()
            .map(|v| (v.sym_name.clone(), v.interface.clone()))
            .collect();

        let mut flag_builder = settings::builder();
        flag_builder
            .set("use_colocated_libcalls", "false")
            .map_err(|e| e.to_string())?;
        flag_builder
            .set("is_pic", "false")
            .map_err(|e| e.to_string())?;
        let isa_builder = cranelift_native::builder().map_err(|e| e.to_string())?;
        let isa = isa_builder
            .finish(settings::Flags::new(flag_builder))
            .map_err(|e| e.to_string())?;

        let mut jit_builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        // On AArch64 (especially macOS ARM64 with ASLR/libmalloc zones), `SystemMemoryProvider`
        // allocates each JIT function via a separate `alloc::alloc`, which can place two colocated
        // `Linkage::Export` functions > 128 MiB apart and trip Cranelift's `Reloc::Arm64Call`
        // distance assertion. Reserve a single contiguous arena (< 128 MiB) so every intra-module
        // `BL` relocation is mathematically guaranteed in range!
        #[cfg(target_os = "windows")]
        let arena_bytes: usize = 16 * 1024 * 1024;
        #[cfg(not(target_os = "windows"))]
        let arena_bytes: usize = 64 * 1024 * 1024;
        if let Ok(arena) = cranelift_jit::ArenaMemoryProvider::new_with_size(arena_bytes) {
            jit_builder.memory_provider(Box::new(arena));
        }
        jit_builder.symbol("taut_rt_assert_fail", taut_rt_assert_fail as *const u8);
        jit_builder.symbol("taut_rt_panic", perceus::taut_rt_panic as *const u8);
        jit_builder.symbol("taut_rt_overflow_trap", perceus::taut_rt_overflow_trap as *const u8);
        jit_builder.symbol("taut_trace_push", perceus::taut_trace_push as *const u8);
        jit_builder.symbol("taut_trace_pop", perceus::taut_trace_pop as *const u8);
        jit_builder.symbol("taut_rt_has_host_error", perceus::taut_rt_has_host_error as *const u8);
        jit_builder.symbol("taut_rt_print_int", taut_rt_print_int as *const u8);
        jit_builder.symbol("taut_rt_print_float", taut_rt_print_float as *const u8);
        jit_builder.symbol("taut_rt_print_bool", taut_rt_print_bool as *const u8);
        jit_builder.symbol("taut_rt_print_text", taut_rt_print_text as *const u8);
        jit_builder.symbol("taut_rt_print_int_part", taut_rt_print_int_part as *const u8);
        jit_builder.symbol("taut_rt_print_float_part", taut_rt_print_float_part as *const u8);
        jit_builder.symbol("taut_rt_print_bool_part", taut_rt_print_bool_part as *const u8);
        jit_builder.symbol("taut_rt_print_text_part", taut_rt_print_text_part as *const u8);
        jit_builder.symbol("taut_rc_alloc", taut_rc_alloc as *const u8);
        jit_builder.symbol("taut_rc_alloc_overflow", taut_rc_alloc_overflow as *const u8);
        jit_builder.symbol("taut_rc_set_rc_mask", taut_rc_set_rc_mask as *const u8);
        jit_builder.symbol("taut_rc_inc", taut_rc_inc as *const u8);
        jit_builder.symbol("taut_rc_dec", taut_rc_dec as *const u8);
        jit_builder.symbol("taut_rc_ensure_unique", taut_rc_ensure_unique as *const u8);
        jit_builder.symbol("taut_rc_get_field", taut_rc_get_field as *const u8);
        jit_builder.symbol("taut_rc_set_field", taut_rc_set_field as *const u8);
        jit_builder.symbol("taut_rc_set_field_raw", taut_rc_set_field_raw as *const u8);
        jit_builder.symbol("taut_rc_get_tag", taut_rc_get_tag as *const u8);
        jit_builder.symbol("taut_rc_get_len", taut_rc_get_len as *const u8);
        jit_builder.symbol("taut_text_new", taut_text_new as *const u8);
        jit_builder.symbol("taut_text_eq", taut_text_eq as *const u8);
        jit_builder.symbol("taut_text_cmp", taut_text_cmp as *const u8);
        jit_builder.symbol("taut_list_push", taut_list_push as *const u8);
        jit_builder.symbol("taut_list_filled", taut_list_filled as *const u8);
        jit_builder.symbol("taut_list_pop_shrink", taut_list_pop_shrink as *const u8);
        jit_builder.symbol("taut_list_clear", taut_list_clear as *const u8);
        jit_builder.symbol("taut_list_extend", taut_list_extend as *const u8);
        jit_builder.symbol("taut_list_slice", taut_list_slice as *const u8);
        jit_builder.symbol("taut_async_frame_alloc", taut_async_frame_alloc as *const u8);
        jit_builder.symbol(
            "taut_async_frame_alloc_overflow",
            taut_async_frame_alloc_overflow as *const u8,
        );
        jit_builder.symbol("taut_async_yield_create", taut_async_yield_create as *const u8);
        jit_builder.symbol("taut_async_poll_frame", taut_async_poll_frame as *const u8);
        jit_builder.symbol("taut_async_block_on", taut_async_block_on as *const u8);
        jit_builder.symbol("taut_async_take_result", taut_async_take_result as *const u8);
        jit_builder.symbol("taut_async_wait_hint", taut_async_wait_hint as *const u8);
        jit_builder.symbol(
            "taut_async_should_preempt",
            taut_rt::systems::taut_async_should_preempt as *const u8,
        );

        jit_builder.symbol("taut_byte_at", syscalls::taut_byte_at as *const u8);
        jit_builder.symbol("taut_str_slice", syscalls::taut_str_slice as *const u8);
        jit_builder.symbol("taut_byte_to_text", syscalls::taut_byte_to_text as *const u8);
        jit_builder.symbol("taut_str_concat", syscalls::taut_str_concat as *const u8);
        jit_builder.symbol("taut_buf_new", syscalls::taut_buf_new as *const u8);
        jit_builder.symbol("taut_buf_push_str", syscalls::taut_buf_push_str as *const u8);
        jit_builder.symbol("taut_buf_push_slice", syscalls::taut_buf_push_slice as *const u8);
        jit_builder.symbol("taut_buf_push_bytes_range", syscalls::taut_buf_push_bytes_range as *const u8);
        jit_builder.symbol("taut_buf_push_byte", syscalls::taut_buf_push_byte as *const u8);
        jit_builder.symbol("taut_buf_push_int", syscalls::taut_buf_push_int as *const u8);
        jit_builder.symbol("taut_buf_finish", syscalls::taut_buf_finish as *const u8);
        jit_builder.symbol("taut_int_to_float", syscalls::taut_int_to_float as *const u8);
        jit_builder.symbol("taut_float_to_int", syscalls::taut_float_to_int as *const u8);
        jit_builder.symbol("taut_int_to_text", syscalls::taut_int_to_text as *const u8);
        jit_builder.symbol("taut_int_fmt_radix", syscalls::taut_int_fmt_radix as *const u8);
        jit_builder.symbol("taut_float_to_text", syscalls::taut_float_to_text as *const u8);
        jit_builder.symbol("taut_float_fmt_fixed", syscalls::taut_float_fmt_fixed as *const u8);
        jit_builder.symbol("taut_parse_float", syscalls::taut_parse_float as *const u8);
        jit_builder.symbol("taut_float_is_nan", syscalls::taut_float_is_nan as *const u8);
        jit_builder.symbol("taut_float_is_finite", syscalls::taut_float_is_finite as *const u8);
        jit_builder.symbol("taut_float_bits", syscalls::taut_float_bits as *const u8);
        jit_builder.symbol("taut_sys_write_stdout", syscalls::taut_sys_write_stdout as *const u8);
        jit_builder.symbol("taut_sys_write_stderr", syscalls::taut_sys_write_stderr as *const u8);
        jit_builder.symbol("taut_sys_read_line", syscalls::taut_sys_read_line as *const u8);
        jit_builder.symbol("taut_sys_is_eof", syscalls::taut_sys_is_eof as *const u8);
        jit_builder.symbol("taut_sys_env", syscalls::taut_sys_env as *const u8);
        jit_builder.symbol("taut_sys_set_env", syscalls::taut_sys_set_env as *const u8);
        jit_builder.symbol("taut_sys_cwd", syscalls::taut_sys_cwd as *const u8);
        jit_builder.symbol("taut_sys_args", syscalls::taut_sys_args as *const u8);
        jit_builder.symbol("taut_sys_random_bytes", syscalls::taut_sys_random_bytes as *const u8);
        jit_builder.symbol("taut_ct_barrier_int", syscalls::taut_ct_barrier_int as *const u8);
        jit_builder.symbol("taut_sys_install_shutdown_signals", syscalls::taut_sys_install_shutdown_signals as *const u8);
        jit_builder.symbol("taut_sys_shutdown_requested", syscalls::taut_sys_shutdown_requested as *const u8);
        jit_builder.symbol("taut_sys_reset_shutdown_flag", syscalls::taut_sys_reset_shutdown_flag as *const u8);
        jit_builder.symbol("taut_sys_read_file", syscalls::taut_sys_read_file as *const u8);
        jit_builder.symbol("taut_sys_file_ok", syscalls::taut_sys_file_ok as *const u8);
        jit_builder.symbol("taut_sys_write_file", syscalls::taut_sys_write_file as *const u8);
        jit_builder.symbol("taut_sys_exec", syscalls::taut_sys_exec as *const u8);
        jit_builder.symbol("taut_sys_exec_args", syscalls::taut_sys_exec_args as *const u8);
        jit_builder.symbol("taut_sys_exec_stderr", syscalls::taut_sys_exec_stderr as *const u8);
        jit_builder.symbol("taut_sys_exec_exit_code", syscalls::taut_sys_exec_exit_code as *const u8);
        jit_builder.symbol("taut_sys_fs_open", syscalls::taut_sys_fs_open as *const u8);
        jit_builder.symbol("taut_sys_fs_read_bytes", syscalls::taut_sys_fs_read_bytes as *const u8);
        jit_builder.symbol("taut_sys_fs_write_bytes", syscalls::taut_sys_fs_write_bytes as *const u8);
        jit_builder.symbol("taut_sys_fs_read_ptr", syscalls::taut_sys_fs_read_ptr as *const u8);
        jit_builder.symbol("taut_sys_fs_write_ptr", syscalls::taut_sys_fs_write_ptr as *const u8);
        jit_builder.symbol("taut_sys_fs_seek", syscalls::taut_sys_fs_seek as *const u8);
        jit_builder.symbol("taut_sys_fs_flush", syscalls::taut_sys_fs_flush as *const u8);
        jit_builder.symbol("taut_sys_fs_close", syscalls::taut_sys_fs_close as *const u8);
        jit_builder.symbol("taut_sys_fs_read_file_bytes", syscalls::taut_sys_fs_read_file_bytes as *const u8);
        jit_builder.symbol("taut_sys_fs_write_file_bytes", syscalls::taut_sys_fs_write_file_bytes as *const u8);
        jit_builder.symbol("taut_sys_fs_exists", syscalls::taut_sys_fs_exists as *const u8);
        jit_builder.symbol("taut_sys_fs_is_dir", syscalls::taut_sys_fs_is_dir as *const u8);
        jit_builder.symbol("taut_sys_fs_is_file", syscalls::taut_sys_fs_is_file as *const u8);
        jit_builder.symbol("taut_sys_fs_file_size", syscalls::taut_sys_fs_file_size as *const u8);
        jit_builder.symbol("taut_sys_fs_mtime_ms", syscalls::taut_sys_fs_mtime_ms as *const u8);
        jit_builder.symbol("taut_sys_fs_mkdir_all", syscalls::taut_sys_fs_mkdir_all as *const u8);
        jit_builder.symbol("taut_sys_fs_remove_file", syscalls::taut_sys_fs_remove_file as *const u8);
        jit_builder.symbol("taut_sys_fs_remove_dir_all", syscalls::taut_sys_fs_remove_dir_all as *const u8);
        jit_builder.symbol("taut_sys_fs_rename", syscalls::taut_sys_fs_rename as *const u8);
        jit_builder.symbol("taut_sys_fs_read_dir", syscalls::taut_sys_fs_read_dir as *const u8);
        jit_builder.symbol("taut_sys_fs_last_errno", syscalls::taut_sys_fs_last_errno as *const u8);
        jit_builder.symbol("taut_sys_fs_errno_kind", syscalls::taut_sys_fs_errno_kind as *const u8);
        jit_builder.symbol("taut_sys_fs_openat", syscalls::taut_sys_fs_openat as *const u8);
        jit_builder.symbol("taut_sys_fs_close_fd", syscalls::taut_sys_fs_close_fd as *const u8);
        jit_builder.symbol("taut_sys_fs_read_fd", syscalls::taut_sys_fs_read_fd as *const u8);
        jit_builder.symbol("taut_sys_fs_write_fd", syscalls::taut_sys_fs_write_fd as *const u8);
        jit_builder.symbol("taut_sys_fs_lseek_fd", syscalls::taut_sys_fs_lseek_fd as *const u8);
        jit_builder.symbol("taut_sys_fs_fstatat_raw", syscalls::taut_sys_fs_fstatat_raw as *const u8);
        jit_builder.symbol("taut_sys_fs_fstat_raw", syscalls::taut_sys_fs_fstat_raw as *const u8);
        jit_builder.symbol("taut_sys_fs_symlinkat", syscalls::taut_sys_fs_symlinkat as *const u8);
        jit_builder.symbol("taut_sys_fs_readlinkat", syscalls::taut_sys_fs_readlinkat as *const u8);
        jit_builder.symbol("taut_sys_fs_linkat", syscalls::taut_sys_fs_linkat as *const u8);
        jit_builder.symbol("taut_sys_fs_unlinkat", syscalls::taut_sys_fs_unlinkat as *const u8);
        jit_builder.symbol("taut_sys_fs_mkdirat", syscalls::taut_sys_fs_mkdirat as *const u8);
        jit_builder.symbol("taut_sys_fs_renameat", syscalls::taut_sys_fs_renameat as *const u8);
        jit_builder.symbol("taut_sys_fs_utimensat", syscalls::taut_sys_fs_utimensat as *const u8);
        jit_builder.symbol("taut_sys_fs_ftruncate", syscalls::taut_sys_fs_ftruncate as *const u8);
        jit_builder.symbol("taut_sys_fs_readdir_fd", syscalls::taut_sys_fs_readdir_fd as *const u8);
        jit_builder.symbol("taut_sys_http_open", syscalls::taut_sys_http_open as *const u8);
        jit_builder.symbol("taut_sys_http_sse_open", syscalls::taut_sys_http_sse_open as *const u8);
        jit_builder.symbol("taut_sys_http_sse_next_line", syscalls::taut_sys_http_sse_next_line as *const u8);
        jit_builder.symbol("taut_sys_http_sse_eof", syscalls::taut_sys_http_sse_eof as *const u8);
        jit_builder.symbol("taut_sys_http_sse_error", syscalls::taut_sys_http_sse_error as *const u8);
        jit_builder.symbol("taut_sys_http_sse_close", syscalls::taut_sys_http_sse_close as *const u8);

        // Systems programming runtime symbols (S1 + S2 + S3)
        jit_builder.symbol("taut_clz", systems::taut_clz as *const u8);
        jit_builder.symbol("taut_ctz", systems::taut_ctz as *const u8);
        jit_builder.symbol("taut_popcnt", systems::taut_popcnt as *const u8);
        jit_builder.symbol("taut_bswap16", systems::taut_bswap16 as *const u8);
        jit_builder.symbol("taut_bswap32", systems::taut_bswap32 as *const u8);
        jit_builder.symbol("taut_bswap64", systems::taut_bswap64 as *const u8);
        jit_builder.symbol("taut_rotl64", systems::taut_rotl64 as *const u8);
        jit_builder.symbol("taut_rotr64", systems::taut_rotr64 as *const u8);
        jit_builder.symbol("taut_f32_to_text", systems::taut_f32_to_text as *const u8);
        jit_builder.symbol("taut_parse_f32", systems::taut_parse_f32 as *const u8);
        jit_builder.symbol("taut_bytes_new", systems::taut_bytes_new as *const u8);
        jit_builder.symbol("taut_bytes_filled", systems::taut_bytes_filled as *const u8);
        jit_builder.symbol("taut_bytes_len", systems::taut_bytes_len as *const u8);
        jit_builder.symbol("taut_bytes_get", systems::taut_bytes_get as *const u8);
        jit_builder.symbol("taut_bytes_set", systems::taut_bytes_set as *const u8);
        jit_builder.symbol("taut_bytes_push", systems::taut_bytes_push as *const u8);
        jit_builder.symbol("taut_bytes_read_u16_le", systems::taut_bytes_read_u16_le as *const u8);
        jit_builder.symbol("taut_bytes_read_u16_be", systems::taut_bytes_read_u16_be as *const u8);
        jit_builder.symbol("taut_bytes_read_u32_le", systems::taut_bytes_read_u32_le as *const u8);
        jit_builder.symbol("taut_bytes_read_u32_be", systems::taut_bytes_read_u32_be as *const u8);
        jit_builder.symbol("taut_bytes_read_u64_le", systems::taut_bytes_read_u64_le as *const u8);
        jit_builder.symbol("taut_bytes_read_u64_be", systems::taut_bytes_read_u64_be as *const u8);
        jit_builder.symbol("taut_bytes_write_u16_le", systems::taut_bytes_write_u16_le as *const u8);
        jit_builder.symbol("taut_bytes_write_u16_be", systems::taut_bytes_write_u16_be as *const u8);
        jit_builder.symbol("taut_bytes_write_u32_le", systems::taut_bytes_write_u32_le as *const u8);
        jit_builder.symbol("taut_bytes_write_u32_be", systems::taut_bytes_write_u32_be as *const u8);
        jit_builder.symbol("taut_bytes_write_u64_le", systems::taut_bytes_write_u64_le as *const u8);
        jit_builder.symbol("taut_bytes_write_u64_be", systems::taut_bytes_write_u64_be as *const u8);
        jit_builder.symbol("taut_bytes_push_u16_le", systems::taut_bytes_push_u16_le as *const u8);
        jit_builder.symbol("taut_bytes_push_u16_be", systems::taut_bytes_push_u16_be as *const u8);
        jit_builder.symbol("taut_bytes_push_u32_le", systems::taut_bytes_push_u32_le as *const u8);
        jit_builder.symbol("taut_bytes_push_u32_be", systems::taut_bytes_push_u32_be as *const u8);
        jit_builder.symbol("taut_bytes_push_u64_le", systems::taut_bytes_push_u64_le as *const u8);
        jit_builder.symbol("taut_bytes_push_u64_be", systems::taut_bytes_push_u64_be as *const u8);
        jit_builder.symbol("taut_bytes_slice", systems::taut_bytes_slice as *const u8);
        jit_builder.symbol("taut_slice_len", systems::taut_slice_len as *const u8);
        jit_builder.symbol("taut_slice_get", systems::taut_slice_get as *const u8);
        jit_builder.symbol("taut_bytes_to_text", systems::taut_bytes_to_text as *const u8);
        jit_builder.symbol("taut_bytes_slice_to_text", systems::taut_bytes_slice_to_text as *const u8);
        jit_builder.symbol("taut_bytes_eq_range", systems::taut_bytes_eq_range as *const u8);
        jit_builder.symbol("taut_bytes_eq_text_range", systems::taut_bytes_eq_text_range as *const u8);
        jit_builder.symbol("taut_bytes_copy_range", systems::taut_bytes_copy_range as *const u8);
        jit_builder.symbol("taut_bytes_append", systems::taut_bytes_append as *const u8);
        jit_builder.symbol("taut_bytes_push_text", systems::taut_bytes_push_text as *const u8);
        jit_builder.symbol("taut_bytes_append_range", systems::taut_bytes_append_range as *const u8);
        jit_builder.symbol("taut_bytes_clear", systems::taut_bytes_clear as *const u8);
        jit_builder.symbol("taut_text_to_bytes", systems::taut_text_to_bytes as *const u8);
        jit_builder.symbol("taut_bytes_ptr", systems::taut_bytes_ptr as *const u8);
        jit_builder.symbol("taut_list_data_ptr", systems::taut_list_data_ptr as *const u8);
        jit_builder.symbol("taut_list_elem_stride", systems::taut_list_elem_stride as *const u8);
        jit_builder.symbol("taut_gpu_gid_x", systems::taut_gpu_gid_x as *const u8);
        jit_builder.symbol("taut_gpu_gid_y", systems::taut_gpu_gid_y as *const u8);
        jit_builder.symbol("taut_gpu_gid_z", systems::taut_gpu_gid_z as *const u8);
        jit_builder.symbol("taut_gpu_lid_x", systems::taut_gpu_lid_x as *const u8);
        jit_builder.symbol("taut_gpu_lid_y", systems::taut_gpu_lid_y as *const u8);
        jit_builder.symbol("taut_gpu_lid_z", systems::taut_gpu_lid_z as *const u8);
        jit_builder.symbol("taut_gpu_wgid_x", systems::taut_gpu_wgid_x as *const u8);
        jit_builder.symbol("taut_gpu_wgid_y", systems::taut_gpu_wgid_y as *const u8);
        jit_builder.symbol("taut_gpu_wgid_z", systems::taut_gpu_wgid_z as *const u8);
        jit_builder.symbol("taut_gpu_lane_id", systems::taut_gpu_lane_id as *const u8);
        jit_builder.symbol("taut_gpu_sg_id", systems::taut_gpu_sg_id as *const u8);
        jit_builder.symbol("taut_gpu_simd_sum", systems::taut_gpu_simd_sum as *const u8);
        jit_builder.symbol("taut_gpu_simd_max", systems::taut_gpu_simd_max as *const u8);
        jit_builder.symbol("taut_gpu_u16_bits_to_f32", systems::taut_gpu_u16_bits_to_f32 as *const u8);
        jit_builder.symbol("taut_gpu_u16_bits_to_f16", systems::taut_gpu_u16_bits_to_f16 as *const u8);
        jit_builder.symbol("taut_gpu_u8_to_i8_f32", systems::taut_gpu_u8_to_i8_f32 as *const u8);
        jit_builder.symbol("taut_gpu_fma", systems::taut_gpu_fma as *const u8);
        jit_builder.symbol("taut_gpu_mma_zero", systems::taut_gpu_mma_zero as *const u8);
        jit_builder.symbol("taut_gpu_mma_load_a", systems::taut_gpu_mma_load_a as *const u8);
        jit_builder.symbol("taut_gpu_mma_load_b", systems::taut_gpu_mma_load_b as *const u8);
        jit_builder.symbol("taut_gpu_mma_load_c", systems::taut_gpu_mma_load_c as *const u8);
        jit_builder.symbol("taut_gpu_mma_mad", systems::taut_gpu_mma_mad as *const u8);
        jit_builder.symbol("taut_gpu_mma_store_sh", systems::taut_gpu_mma_store_sh as *const u8);
        jit_builder.symbol("taut_gpu_barrier", systems::taut_gpu_barrier as *const u8);
        jit_builder.symbol("taut_gpu_simd_barrier", systems::taut_gpu_simd_barrier as *const u8);
        jit_builder.symbol("taut_gpu_shared_f32", systems::taut_gpu_shared_f32 as *const u8);
        jit_builder.symbol("taut_gpu_shared_f16", systems::taut_gpu_shared_f16 as *const u8);
        jit_builder.symbol("taut_gpu_shared_i32", systems::taut_gpu_shared_i32 as *const u8);
        jit_builder.symbol("taut_gpu_shared_u32", systems::taut_gpu_shared_u32 as *const u8);
        jit_builder.symbol("taut_gpu_target_has_subgroups", systems::taut_gpu_target_has_subgroups as *const u8);
        jit_builder.symbol("taut_gpu_target_has_f16", systems::taut_gpu_target_has_f16 as *const u8);
        jit_builder.symbol("taut_gpu_target_is_wgsl", systems::taut_gpu_target_is_wgsl as *const u8);
        jit_builder.symbol("taut_tg_host_unsupported", perceus::taut_tg_host_unsupported as *const u8);
        jit_builder.symbol("taut_gpu_exp", systems::taut_gpu_exp as *const u8);
        jit_builder.symbol("taut_gpu_sqrt", systems::taut_gpu_sqrt as *const u8);
        jit_builder.symbol("taut_gpu_rsqrt", systems::taut_gpu_rsqrt as *const u8);
        jit_builder.symbol("taut_gpu_cos", systems::taut_gpu_cos as *const u8);
        jit_builder.symbol("taut_gpu_sin", systems::taut_gpu_sin as *const u8);
        jit_builder.symbol("taut_gpu_pow", systems::taut_gpu_pow as *const u8);
        jit_builder.symbol("taut_gpu_tanh", systems::taut_gpu_tanh as *const u8);
        jit_builder.symbol("taut_math_sqrt", systems::taut_math_sqrt as *const u8);
        jit_builder.symbol("taut_math_exp", systems::taut_math_exp as *const u8);
        jit_builder.symbol("taut_math_log", systems::taut_math_log as *const u8);
        jit_builder.symbol("taut_math_sin", systems::taut_math_sin as *const u8);
        jit_builder.symbol("taut_math_cos", systems::taut_math_cos as *const u8);
        jit_builder.symbol("taut_math_tanh", systems::taut_math_tanh as *const u8);
        jit_builder.symbol("taut_math_pow", systems::taut_math_pow as *const u8);
        jit_builder.symbol("taut_math_fma", systems::taut_math_fma as *const u8);
        jit_builder.symbol("taut_text_cstr_ptr", systems::taut_text_cstr_ptr as *const u8);
        jit_builder.symbol("taut_cstr_to_text", systems::taut_cstr_to_text as *const u8);
        jit_builder.symbol("taut_cstruct_alloc", systems::taut_cstruct_alloc as *const u8);
        jit_builder.symbol("taut_cstruct_alloc_aligned", systems::taut_cstruct_alloc_aligned as *const u8);
        jit_builder.symbol("taut_cstruct_data_ptr", systems::taut_cstruct_data_ptr as *const u8);
        jit_builder.symbol("taut_raw_alloc", systems::taut_raw_alloc as *const u8);
        jit_builder.symbol("taut_raw_free", systems::taut_raw_free as *const u8);
        jit_builder.symbol("taut_raw_memcpy", systems::taut_raw_memcpy as *const u8);
        jit_builder.symbol("taut_raw_memset", systems::taut_raw_memset as *const u8);
        jit_builder.symbol("taut_raw_memcmp", systems::taut_raw_memcmp as *const u8);
        jit_builder.symbol("taut_volatile_read", systems::taut_volatile_read as *const u8);
        jit_builder.symbol("taut_volatile_write", systems::taut_volatile_write as *const u8);
        jit_builder.symbol("taut_raw_atomic_load", systems::taut_raw_atomic_load as *const u8);
        jit_builder.symbol("taut_raw_atomic_store", systems::taut_raw_atomic_store as *const u8);
        jit_builder.symbol("taut_raw_atomic_xchg", systems::taut_raw_atomic_xchg as *const u8);
        jit_builder.symbol("taut_raw_atomic_fetch_add", systems::taut_raw_atomic_fetch_add as *const u8);
        jit_builder.symbol("taut_raw_atomic_fetch_sub", systems::taut_raw_atomic_fetch_sub as *const u8);
        jit_builder.symbol("taut_raw_atomic_cas", systems::taut_raw_atomic_cas as *const u8);
        jit_builder.symbol("taut_raw_atomic_cas_val", systems::taut_raw_atomic_cas_val as *const u8);
        jit_builder.symbol("taut_raw_atomic_fence", systems::taut_raw_atomic_fence as *const u8);
        jit_builder.symbol("taut_jit_tls_slot_addr", systems::taut_jit_tls_slot_addr as *const u8);
        jit_builder.symbol("taut_f64_to_f16", systems::taut_f64_to_f16 as *const u8);
        jit_builder.symbol("taut_f16_to_f64", systems::taut_f16_to_f64 as *const u8);
        jit_builder.symbol("taut_f64_to_bf16", systems::taut_f64_to_bf16 as *const u8);
        jit_builder.symbol("taut_bf16_to_f64", systems::taut_bf16_to_f64 as *const u8);
        jit_builder.symbol("taut_thread_spawn", systems::taut_thread_spawn as *const u8);
        jit_builder.symbol("taut_thread_join", systems::taut_thread_join as *const u8);
        jit_builder.symbol("taut_thread_sleep_ms", systems::taut_thread_sleep_ms as *const u8);
        jit_builder.symbol("taut_thread_hw_concurrency", systems::taut_thread_hw_concurrency as *const u8);
        jit_builder.symbol("taut_sched_spawn", systems::taut_sched_spawn as *const u8);
        jit_builder.symbol("taut_sched_join", systems::taut_sched_join as *const u8);
        jit_builder.symbol("taut_sched_yield", systems::taut_sched_yield as *const u8);
        jit_builder.symbol("taut_sched_workers", systems::taut_sched_workers as *const u8);
        jit_builder.symbol("taut_sched_preemptions", systems::taut_sched_preemptions as *const u8);
        jit_builder.symbol("taut_sched_steals", systems::taut_sched_steals as *const u8);
        jit_builder.symbol("taut_sched_tasks_completed", systems::taut_sched_tasks_completed as *const u8);
        jit_builder.symbol("taut_sched_spawn_async", systems::taut_sched_spawn_async as *const u8);
        jit_builder.symbol("taut_sched_detaches", systems::taut_sched_detaches as *const u8);
        jit_builder.symbol("taut_sched_should_preempt", systems::taut_sched_should_preempt as *const u8);
        jit_builder.symbol("taut_sched_enter_blocking_ret", systems::taut_sched_enter_blocking_ret as *const u8);
        jit_builder.symbol("taut_sched_exit_blocking_ret", systems::taut_sched_exit_blocking_ret as *const u8);
        jit_builder.symbol("taut_blocking_spawn_closure", systems::taut_blocking_spawn_closure as *const u8);
        jit_builder.symbol("taut_sched_blocking_is_done", systems::taut_sched_blocking_is_done as *const u8);
        jit_builder.symbol("taut_sched_blocking_take", systems::taut_sched_blocking_take as *const u8);
        jit_builder.symbol("taut_atomic_new", systems::taut_atomic_new as *const u8);
        jit_builder.symbol("taut_atomic_load", systems::taut_atomic_load as *const u8);
        jit_builder.symbol("taut_atomic_store", systems::taut_atomic_store as *const u8);
        jit_builder.symbol("taut_atomic_fetch_add", systems::taut_atomic_fetch_add as *const u8);
        jit_builder.symbol("taut_atomic_fetch_sub", systems::taut_atomic_fetch_sub as *const u8);
        jit_builder.symbol("taut_atomic_cas", systems::taut_atomic_cas as *const u8);
        jit_builder.symbol("taut_atomic_swap", systems::taut_atomic_swap as *const u8);
        jit_builder.symbol("taut_mutex_new", systems::taut_mutex_new as *const u8);
        jit_builder.symbol("taut_mutex_lock", systems::taut_mutex_lock as *const u8);
        jit_builder.symbol("taut_mutex_unlock", systems::taut_mutex_unlock as *const u8);
        jit_builder.symbol("taut_mutex_get", systems::taut_mutex_get as *const u8);
        jit_builder.symbol("taut_mutex_set", systems::taut_mutex_set as *const u8);
        jit_builder.symbol("taut_cell_new", perceus::taut_cell_new as *const u8);
        jit_builder.symbol("taut_cell_get", perceus::taut_cell_get as *const u8);
        jit_builder.symbol("taut_cell_set", perceus::taut_cell_set as *const u8);
        jit_builder.symbol("taut_rc_register_drop", perceus::taut_rc_register_drop as *const u8);
        jit_builder.symbol("taut_weak_new", perceus::taut_weak_new as *const u8);
        jit_builder.symbol("taut_weak_upgrade", perceus::taut_weak_upgrade as *const u8);
        jit_builder.symbol("taut_weak_is_alive", perceus::taut_weak_is_alive as *const u8);
        jit_builder.symbol("taut_rc_freeze_immortal", perceus::taut_rc_freeze_immortal as *const u8);
        jit_builder.symbol("taut_rc_is_immortal", perceus::taut_rc_is_immortal as *const u8);
        jit_builder.symbol("taut_rc_immortal_count", perceus::taut_rc_immortal_count as *const u8);
        jit_builder.symbol("taut_rc_take_slot", perceus::taut_rc_take_slot as *const u8);
        jit_builder.symbol("taut_rc_is_unique_abi", perceus::taut_rc_is_unique_abi as *const u8);
        jit_builder.symbol("taut_cow_record_abi", perceus::taut_cow_record_abi as *const u8);
        jit_builder.symbol("taut_no_cow_enter", perceus::taut_no_cow_enter as *const u8);
        jit_builder.symbol("taut_no_cow_exit", perceus::taut_no_cow_exit as *const u8);
        jit_builder.symbol("taut_cow_count", perceus::taut_cow_count as *const u8);
        jit_builder.symbol("taut_reset_cow_count", perceus::taut_reset_cow_count as *const u8);
        jit_builder.symbol("taut_cov_hit", taut_rt::cov::taut_cov_hit as *const u8);
        jit_builder.symbol("taut_chan_new", systems::taut_chan_new as *const u8);
        jit_builder.symbol("taut_chan_bounded", systems::taut_chan_bounded as *const u8);
        jit_builder.symbol("taut_chan_send", systems::taut_chan_send as *const u8);
        jit_builder.symbol("taut_chan_try_send", systems::taut_chan_try_send as *const u8);
        jit_builder.symbol("taut_chan_recv", systems::taut_chan_recv as *const u8);
        jit_builder.symbol("taut_chan_try_recv", systems::taut_chan_try_recv as *const u8);
        jit_builder.symbol("taut_chan_close", systems::taut_chan_close as *const u8);
        jit_builder.symbol("taut_condvar_new", systems::taut_condvar_new as *const u8);
        jit_builder.symbol("taut_condvar_free", systems::taut_condvar_free as *const u8);
        jit_builder.symbol("taut_condvar_wait", systems::taut_condvar_wait as *const u8);
        jit_builder.symbol("taut_condvar_wait_timeout_ns", systems::taut_condvar_wait_timeout_ns as *const u8);
        jit_builder.symbol("taut_condvar_notify_one", systems::taut_condvar_notify_one as *const u8);
        jit_builder.symbol("taut_condvar_notify_all", systems::taut_condvar_notify_all as *const u8);
        jit_builder.symbol("taut_atomic_wait32", systems::taut_atomic_wait32 as *const u8);
        jit_builder.symbol("taut_atomic_wait64", systems::taut_atomic_wait64 as *const u8);
        jit_builder.symbol("taut_atomic_notify", systems::taut_atomic_notify as *const u8);
        jit_builder.symbol("taut_atomic_mem_load", systems::taut_atomic_mem_load as *const u8);
        jit_builder.symbol("taut_atomic_mem_store", systems::taut_atomic_mem_store as *const u8);
        jit_builder.symbol("taut_atomic_mem_rmw", systems::taut_atomic_mem_rmw as *const u8);
        jit_builder.symbol("taut_atomic_mem_cas", systems::taut_atomic_mem_cas as *const u8);
        jit_builder.symbol("taut_atomic_mem_fence", systems::taut_atomic_mem_fence as *const u8);
        jit_builder.symbol("taut_net_tcp_listen", systems::taut_net_tcp_listen as *const u8);
        jit_builder.symbol("taut_net_tcp_local_port", systems::taut_net_tcp_local_port as *const u8);
        jit_builder.symbol("taut_net_tcp_accept", systems::taut_net_tcp_accept as *const u8);
        jit_builder.symbol("taut_net_tcp_connect", systems::taut_net_tcp_connect as *const u8);
        jit_builder.symbol("taut_net_set_nonblocking", systems::taut_net_set_nonblocking as *const u8);
        jit_builder.symbol("taut_net_set_timeout", systems::taut_net_set_timeout as *const u8);
        jit_builder.symbol("taut_net_set_reuseport", systems::taut_net_set_reuseport as *const u8);
        jit_builder.symbol("taut_net_ignore_sigpipe", systems::taut_net_ignore_sigpipe as *const u8);
        jit_builder.symbol("taut_net_poll_readable", systems::taut_net_poll_readable as *const u8);
        jit_builder.symbol("taut_net_tcp_connect_timeout", systems::taut_net_tcp_connect_timeout as *const u8);
        jit_builder.symbol("taut_net_set_nodelay", systems::taut_net_set_nodelay as *const u8);
        jit_builder.symbol("taut_net_last_would_block", systems::taut_net_last_would_block as *const u8);
        jit_builder.symbol("taut_net_has_reuseport_lb", systems::taut_net_has_reuseport_lb as *const u8);
        jit_builder.symbol("taut_net_read", systems::taut_net_read as *const u8);
        jit_builder.symbol("taut_net_read_text", systems::taut_net_read_text as *const u8);
        jit_builder.symbol("taut_net_write", systems::taut_net_write as *const u8);
        jit_builder.symbol("taut_net_write_text", systems::taut_net_write_text as *const u8);
        jit_builder.symbol("taut_net_read_ptr", systems::taut_net_read_ptr as *const u8);
        jit_builder.symbol("taut_net_write_ptr", systems::taut_net_write_ptr as *const u8);
        jit_builder.symbol("taut_net_close", systems::taut_net_close as *const u8);
        jit_builder.symbol("taut_net_udp_bind", systems::taut_net_udp_bind as *const u8);
        jit_builder.symbol("taut_net_udp_local_port", systems::taut_net_udp_local_port as *const u8);
        jit_builder.symbol("taut_net_udp_send_to", systems::taut_net_udp_send_to as *const u8);
        jit_builder.symbol("taut_net_udp_recv_from", systems::taut_net_udp_recv_from as *const u8);
        jit_builder.symbol("taut_net_udp_last_peer", systems::taut_net_udp_last_peer as *const u8);
        jit_builder.symbol("taut_net_dns_lookup", systems::taut_net_dns_lookup as *const u8);
        jit_builder.symbol("taut_net_dns_async_start", systems::taut_net_dns_async_start as *const u8);
        jit_builder.symbol("taut_net_dns_async_take", systems::taut_net_dns_async_take as *const u8);
        jit_builder.symbol("taut_net_tcp_connect_nb", systems::taut_net_tcp_connect_nb as *const u8);
        jit_builder.symbol("taut_net_socket_error", systems::taut_net_socket_error as *const u8);
        jit_builder.symbol("taut_net_unix_listen", systems::taut_net_unix_listen as *const u8);
        jit_builder.symbol("taut_net_unix_accept", systems::taut_net_unix_accept as *const u8);
        jit_builder.symbol("taut_net_unix_connect", systems::taut_net_unix_connect as *const u8);
        jit_builder.symbol("taut_reactor_new", systems::taut_reactor_new as *const u8);
        jit_builder.symbol("taut_reactor_add", systems::taut_reactor_add as *const u8);
        jit_builder.symbol("taut_reactor_del", systems::taut_reactor_del as *const u8);
        jit_builder.symbol("taut_reactor_wait", systems::taut_reactor_wait as *const u8);
        jit_builder.symbol("taut_reactor_close", systems::taut_reactor_close as *const u8);
        jit_builder.symbol("taut_time_now_ms", systems::taut_time_now_ms as *const u8);
        jit_builder.symbol("taut_time_now_ns", systems::taut_time_now_ns as *const u8);
        jit_builder.symbol("taut_time_unix_secs", systems::taut_time_unix_secs as *const u8);
        jit_builder.symbol("taut_time_local_offset_secs", systems::taut_time_local_offset_secs as *const u8);
        jit_builder.symbol("taut_simd_f32x4_new", systems::taut_simd_f32x4_new as *const u8);
        jit_builder.symbol("taut_simd_f32x4_splat", systems::taut_simd_f32x4_splat as *const u8);
        jit_builder.symbol("taut_simd_f32x4_lane", systems::taut_simd_f32x4_lane as *const u8);
        jit_builder.symbol("taut_simd_f32x4_binop", systems::taut_simd_f32x4_binop as *const u8);
        jit_builder.symbol("taut_simd_f32x4_fma", systems::taut_simd_f32x4_fma as *const u8);
        jit_builder.symbol("taut_simd_f32x4_reduce_sum", systems::taut_simd_f32x4_reduce_sum as *const u8);
        jit_builder.symbol("taut_simd_f32x4_dot", systems::taut_simd_f32x4_dot as *const u8);
        jit_builder.symbol("taut_simd_f64x4_new", systems::taut_simd_f64x4_new as *const u8);
        jit_builder.symbol("taut_simd_f64x4_splat", systems::taut_simd_f64x4_splat as *const u8);
        jit_builder.symbol("taut_simd_f64x4_lane", systems::taut_simd_f64x4_lane as *const u8);
        jit_builder.symbol("taut_simd_f64x4_binop", systems::taut_simd_f64x4_binop as *const u8);
        jit_builder.symbol("taut_simd_f64x4_fma", systems::taut_simd_f64x4_fma as *const u8);
        jit_builder.symbol("taut_simd_f64x4_reduce_sum", systems::taut_simd_f64x4_reduce_sum as *const u8);
        jit_builder.symbol("taut_simd_f64x4_dot", systems::taut_simd_f64x4_dot as *const u8);
        jit_builder.symbol("taut_simd_i32x4_new", systems::taut_simd_i32x4_new as *const u8);
        jit_builder.symbol("taut_simd_i32x4_splat", systems::taut_simd_i32x4_splat as *const u8);
        jit_builder.symbol("taut_simd_i32x4_lane", systems::taut_simd_i32x4_lane as *const u8);
        jit_builder.symbol("taut_simd_i32x4_binop", systems::taut_simd_i32x4_binop as *const u8);
        jit_builder.symbol("taut_simd_i32x4_reduce_sum", systems::taut_simd_i32x4_reduce_sum as *const u8);
        jit_builder.symbol("taut_simd_i64x4_new", systems::taut_simd_i64x4_new as *const u8);
        jit_builder.symbol("taut_simd_i64x4_splat", systems::taut_simd_i64x4_splat as *const u8);
        jit_builder.symbol("taut_simd_i64x4_lane", systems::taut_simd_i64x4_lane as *const u8);
        jit_builder.symbol("taut_simd_i64x4_binop", systems::taut_simd_i64x4_binop as *const u8);
        jit_builder.symbol("taut_simd_i64x4_reduce_sum", systems::taut_simd_i64x4_reduce_sum as *const u8);
        jit_builder.symbol("taut_simd_u8x16_splat", systems::taut_simd_u8x16_splat as *const u8);
        jit_builder.symbol("taut_simd_u8x16_lane", systems::taut_simd_u8x16_lane as *const u8);
        jit_builder.symbol("taut_simd_u8x16_set_lane", systems::taut_simd_u8x16_set_lane as *const u8);
        jit_builder.symbol("taut_simd_u8x16_binop", systems::taut_simd_u8x16_binop as *const u8);
        jit_builder.symbol("taut_simd_u8x16_reduce_sum", systems::taut_simd_u8x16_reduce_sum as *const u8);
        jit_builder.symbol("taut_simd_bytes_cmpeq_mask16", systems::taut_simd_bytes_cmpeq_mask16 as *const u8);
        jit_builder.symbol("taut_simd_bytes_cmplt_mask16", systems::taut_simd_bytes_cmplt_mask16 as *const u8);
        jit_builder.symbol("taut_simd_bytes_cmpgt_mask16", systems::taut_simd_bytes_cmpgt_mask16 as *const u8);
        jit_builder.symbol("taut_simd_u8x16_load_bytes", systems::taut_simd_u8x16_load_bytes as *const u8);
        jit_builder.symbol("taut_simd_u8x16_cmpeq_mask", systems::taut_simd_u8x16_cmpeq_mask as *const u8);
        jit_builder.symbol("taut_simd_u8x16_cmpeq_vec_mask", systems::taut_simd_u8x16_cmpeq_vec_mask as *const u8);
        jit_builder.symbol("taut_simd_u8x16_cmplt_mask", systems::taut_simd_u8x16_cmplt_mask as *const u8);
        jit_builder.symbol("taut_simd_u8x16_shuffle", systems::taut_simd_u8x16_shuffle as *const u8);
        jit_builder.symbol("taut_simd_f32x4_load", systems::taut_simd_f32x4_load as *const u8);
        jit_builder.symbol("taut_simd_f64x4_load", systems::taut_simd_f64x4_load as *const u8);
        jit_builder.symbol("taut_simd_f32x4_select", systems::taut_simd_f32x4_select as *const u8);
        jit_builder.symbol("taut_simd_f64x4_select", systems::taut_simd_f64x4_select as *const u8);
        jit_builder.symbol("taut_simd_f32x8_splat", systems::taut_simd_f32x8_splat as *const u8);
        jit_builder.symbol("taut_simd_f32x8_from_halves", systems::taut_simd_f32x8_from_halves as *const u8);
        jit_builder.symbol("taut_simd_f32x8_load", systems::taut_simd_f32x8_load as *const u8);
        jit_builder.symbol("taut_simd_f32x8_lane", systems::taut_simd_f32x8_lane as *const u8);
        jit_builder.symbol("taut_simd_f32x8_binop", systems::taut_simd_f32x8_binop as *const u8);
        jit_builder.symbol("taut_simd_f32x8_fma", systems::taut_simd_f32x8_fma as *const u8);
        jit_builder.symbol("taut_simd_f32x8_reduce_sum", systems::taut_simd_f32x8_reduce_sum as *const u8);
        jit_builder.symbol("taut_simd_f32x8_dot", systems::taut_simd_f32x8_dot as *const u8);
        jit_builder.symbol("taut_simd_f32x8_select", systems::taut_simd_f32x8_select as *const u8);
        jit_builder.symbol("taut_alloc_scope_prepare", taut_alloc_scope_prepare as *const u8);
        jit_builder.symbol("taut_alloc_scope_commit", taut_alloc_scope_commit as *const u8);
        jit_builder.symbol("taut_alloc_scope_enter", taut_alloc_scope_enter as *const u8);
        jit_builder.symbol("taut_alloc_scope_exit", taut_alloc_scope_exit as *const u8);
        jit_builder.symbol("taut_alloc_scope_used", taut_alloc_scope_used as *const u8);
        jit_builder.symbol("taut_alloc_scope_active", taut_alloc_scope_active as *const u8);

        // Register dynamic C `extern "C"` symbols via dlsym / lazy `@ffi.link` dlopen!
        let mut extern_fns: BTreeMap<String, ExternFnDecl> = BTreeMap::new();
        let mut resolved_externs: BTreeSet<String> = BTreeSet::new();
        for item in &program.items {
            if let Item::ExternFn(ef) = item {
                extern_fns.insert(ef.name.clone(), ef.clone());
                let c_sym = ef.link_symbol();
                let mut resolved_addr = match c_sym {
                    "tn_linear_backend_status" => Some(systems::tn_linear_backend_status as *const u8),
                    "tn_linear_graph_run" => Some(systems::tn_linear_graph_run as *const u8),
                    "tn_linear_relu_last" => Some(systems::tn_linear_relu_last as *const u8),
                    "tn_linear_relu_record" => Some(systems::tn_linear_relu_record as *const u8),
                    "tn_linear_relu_metal_status" => Some(systems::tn_linear_relu_metal_status as *const u8),
                    "tn_linear_relu_metal_run" => Some(systems::tn_linear_relu_metal_run as *const u8),
                    "taut_net_tcp_connect_timeout" => Some(systems::taut_net_tcp_connect_timeout as *const u8),
                    "taut_net_poll_readable" => Some(systems::taut_net_poll_readable as *const u8),
                    "taut_net_ignore_sigpipe" => Some(systems::taut_net_ignore_sigpipe as *const u8),
                    "taut_net_set_timeout" => Some(systems::taut_net_set_timeout as *const u8),
                    "taut_net_set_reuseport" => Some(systems::taut_net_set_reuseport as *const u8),
                    "taut_net_read_ptr" => Some(systems::taut_net_read_ptr as *const u8),
                    "taut_net_write_ptr" => Some(systems::taut_net_write_ptr as *const u8),
                    "taut_sys_fs_read_ptr" => Some(syscalls::taut_sys_fs_read_ptr as *const u8),
                    "taut_sys_fs_write_ptr" => Some(syscalls::taut_sys_fs_write_ptr as *const u8),
                    "taut_sys_install_shutdown_signals" => Some(syscalls::taut_sys_install_shutdown_signals as *const u8),
                    "taut_sys_shutdown_requested" => Some(syscalls::taut_sys_shutdown_requested as *const u8),
                    "taut_sys_reset_shutdown_flag" => Some(syscalls::taut_sys_reset_shutdown_flag as *const u8),
                    "taut_rc_alloc" => Some(perceus::taut_rc_alloc as *const u8),
                    "taut_rc_inc" => Some(perceus::taut_rc_inc as *const u8),
                    "taut_rc_dec" => Some(perceus::taut_rc_dec as *const u8),
                    "taut_rc_get_field" => Some(perceus::taut_rc_get_field as *const u8),
                    "taut_rc_set_field_raw" => Some(perceus::taut_rc_set_field_raw as *const u8),
                    "taut_rc_register_drop" => Some(perceus::taut_rc_register_drop as *const u8),
                    "taut_rc_freeze_immortal" => Some(perceus::taut_rc_freeze_immortal as *const u8),
                    "taut_rc_is_immortal" => Some(perceus::taut_rc_is_immortal as *const u8),
                    "taut_rc_immortal_count" => Some(perceus::taut_rc_immortal_count as *const u8),
                    "taut_rc_take_slot" => Some(perceus::taut_rc_take_slot as *const u8),
                    "taut_rc_is_unique_abi" => Some(perceus::taut_rc_is_unique_abi as *const u8),
                    "taut_cow_record_abi" => Some(perceus::taut_cow_record_abi as *const u8),
                    "taut_no_cow_enter" => Some(perceus::taut_no_cow_enter as *const u8),
                    "taut_no_cow_exit" => Some(perceus::taut_no_cow_exit as *const u8),
                    "taut_cow_count" => Some(perceus::taut_cow_count as *const u8),
                    "taut_reset_cow_count" => Some(perceus::taut_reset_cow_count as *const u8),
                    "taut_text_cmp" => Some(perceus::taut_text_cmp as *const u8),
                    "taut_alloc_scope_prepare" => Some(taut_alloc_scope_prepare as *const u8),
                    "taut_alloc_scope_commit" => Some(taut_alloc_scope_commit as *const u8),
                    "taut_alloc_scope_enter" => Some(taut_alloc_scope_enter as *const u8),
                    "taut_alloc_scope_exit" => Some(taut_alloc_scope_exit as *const u8),
                    "taut_alloc_scope_used" => Some(taut_alloc_scope_used as *const u8),
                    "taut_alloc_scope_active" => Some(taut_alloc_scope_active as *const u8),
                    "taut_cov_hit" => Some(taut_rt::cov::taut_cov_hit as *const u8),
                    _ => systems::lookup_c_symbol_with_lib(c_sym, ef.link_lib.as_deref()),
                };
                if resolved_addr.is_none() {
                    for lib in taut_syntax::layout::extract_link_libs(&ef.attrs) {
                        if let Some(addr) =
                            systems::lookup_c_symbol_with_lib(c_sym, Some(lib.as_str()))
                        {
                            resolved_addr = Some(addr);
                            break;
                        }
                    }
                }
                if let Some(addr) = resolved_addr {
                    jit_builder.symbol(&ef.name, addr);
                    resolved_externs.insert(ef.name.clone());
                }
            }
        }

        let mut module = JITModule::new(jit_builder);

        let rt = declare_runtime_funcs(&mut module)?;
        let print_int_id = declare_sig(&mut module, "taut_rt_print_int", 1, true)?;
        let print_float_id = declare_sig(&mut module, "taut_rt_print_float", 1, true)?;
        let print_bool_id = declare_sig(&mut module, "taut_rt_print_bool", 1, true)?;
        let print_text_id = declare_sig(&mut module, "taut_rt_print_text", 1, true)?;
        let print_int_part_id = declare_sig(&mut module, "taut_rt_print_int_part", 1, true)?;
        let print_float_part_id = declare_sig(&mut module, "taut_rt_print_float_part", 1, true)?;
        let print_bool_part_id = declare_sig(&mut module, "taut_rt_print_bool_part", 1, true)?;
        let print_text_part_id = declare_sig(&mut module, "taut_rt_print_text_part", 1, true)?;

        // Unified canonical layouts, tags, C byte layouts & overflow RC bitmaps from `taut-lower`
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
            extern_fns: _,
        } = layouts;
        let mut overflow_rc_masks: Vec<Box<[u64]>> = Vec::new();

        // After `preprocess_program_for_mir_llvm`, every sync fn, async `(ctor, poll)`, and
        // derived `<Record>__parse` is a plain synchronous `Item::Fn` with `type_params.is_empty()`.
        let mut fns: Vec<&FnDecl> = program
            .items
            .iter()
            .filter_map(|i| match i {
                Item::Fn(f) if f.type_params.is_empty() => Some(f),
                _ => None,
            })
            .collect();

        let has_entry_root = entry_roots.is_some()
            || fns.iter().any(|f| f.name == "main" || f.is_test);
        let jit_reach = if has_entry_root {
            let mut roots: BTreeSet<String> = BTreeSet::new();
            if let Some(er) = entry_roots {
                for r in er {
                    roots.insert(r.clone());
                }
            } else {
                for f in &fns {
                    if f.name == "main" || f.is_test {
                        roots.insert(f.name.clone());
                    }
                }
            }
            for f in &fns {
                let is_root_pkg = program
                    .file_packages
                    .get(f.span.file_id as usize)
                    .copied()
                    .unwrap_or(1)
                    <= 1;
                let keep_export = entry_roots.is_none()
                    && is_root_pkg
                    && taut_syntax::layout::extract_export_name(&f.attrs, &f.name).is_some();
                if keep_export || taut_syntax::has_codegen_used_attr(&f.attrs) {
                    roots.insert(f.name.clone());
                }
            }
            for ds in &prepared.drop_impls {
                roots.insert(ds.fn_name.clone());
            }
            let vtable_by_sym: BTreeMap<&str, &[String]> = prepared
                .vtables
                .iter()
                .map(|vt| (vt.sym_name.as_str(), vt.fn_names.as_slice()))
                .collect();
            let dyn_interface_names: BTreeSet<String> =
                prepared.dyn_interfaces.keys().cloned().collect();
            let reach = taut_mir::compute_reachable_mir_fns(
                &prepared_ssa_mir,
                &taut_mir::MirReachabilityOptions {
                    roots,
                    vtable_by_sym,
                    dyn_interface_names,
                    all_c_callbacks: prepared.c_callbacks.clone(),
                    keep_non_mir_roots: false,
                    conservative_method_suffix: false,
                },
            );
            fns.retain(|f| reach.reachable_fns.contains(&f.name));
            Some(reach)
        } else {
            None
        };

        let mut func_ids = BTreeMap::new();
        let mut fn_metas: BTreeMap<String, FnMeta> = BTreeMap::new();
        func_ids.insert("__print_int".into(), print_int_id);
        func_ids.insert("__print_float".into(), print_float_id);
        func_ids.insert("__print_bool".into(), print_bool_id);
        func_ids.insert("__print_text".into(), print_text_id);
        func_ids.insert("__print_int_part".into(), print_int_part_id);
        func_ids.insert("__print_float_part".into(), print_float_part_id);
        func_ids.insert("__print_bool_part".into(), print_bool_part_id);
        func_ids.insert("__print_text_part".into(), print_text_part_id);
        for (pname, pty) in [
            ("__print_int", "Int"),
            ("__print_float", "Float"),
            ("__print_bool", "Bool"),
            ("__print_text", "Text"),
            ("__print_int_part", "Int"),
            ("__print_float_part", "Float"),
            ("__print_bool_part", "Bool"),
            ("__print_text_part", "Text"),
        ] {
            fn_metas.insert(
                pname.to_string(),
                FnMeta {
                    params_inout: vec![false],
                    param_tys: vec![named_ty(pty)],
                    ret_ty: Some(named_ty("Unit")),
                    returns_rc: false,
                    is_defined_taut_fn: false,
                },
            );
        }
        declare_core_syscalls(&mut module, rt.str_concat, rt.raw_memcpy, &mut func_ids, &mut fn_metas)?;

        // Declare resolved `extern "C"` functions with exact C ABI Cranelift signatures
        // (including by-value `@ffi.repr(C)` structs: AAPCS64 HFA/16B/sret, SysV x86_64 eightbyte pairs/byval/sret, Win64)!
        let mut extern_func_ids: BTreeMap<String, FuncId> = BTreeMap::new();
        for (ename, ef) in &extern_fns {
            let ret_cstruct = ef.ret_ty.as_ref().and_then(|rt| {
                jit_c_struct_layout_of_ty(rt, &alias_bases, &layout_engine)
            });
            if resolved_externs.contains(ename) {
                let mut sig = module.make_signature();
                if let Some(ref rlay) = ret_cstruct {
                    match jit_classify_c_struct_abi(rlay, &alias_bases, &layout_engine) {
                        JitCStructAbi::Direct(ref rtys) => {
                            for &t in rtys {
                                sig.returns.push(AbiParam::new(t));
                            }
                        }
                        JitCStructAbi::Indirect { .. } => {
                            sig.params.push(AbiParam::special(types::I64, ArgumentPurpose::StructReturn));
                        }
                    }
                } else if let Some(rt_ty) = &ef.ret_ty {
                    let rb = resolve_alias_ty(rt_ty, &alias_bases);
                    if !matches!(&rb, TypeExpr::Named { name, .. } if name == "CVoid") {
                        sig.returns.push(AbiParam::new(c_abi_clif_type(&rb, &alias_bases)));
                    }
                }
                for p in &ef.params {
                    if let Some(play) = jit_c_struct_layout_of_ty(&p.ty, &alias_bases, &layout_engine) {
                        match jit_classify_c_struct_abi(&play, &alias_bases, &layout_engine) {
                            JitCStructAbi::Direct(ref ptys) => {
                                for &t in ptys {
                                    sig.params.push(AbiParam::new(t));
                                }
                            }
                            JitCStructAbi::Indirect { size, use_byval, .. } => {
                                if use_byval {
                                    let aligned = ((size + 7) & !7).max(8) as u32;
                                    sig.params.push(AbiParam::special(
                                        types::I64,
                                        ArgumentPurpose::StructArgument(aligned),
                                    ));
                                } else {
                                    sig.params.push(AbiParam::new(types::I64));
                                }
                            }
                        }
                    } else {
                        sig.params.push(AbiParam::new(c_abi_clif_type(&p.ty, &alias_bases)));
                    }
                }
                let fid = module
                    .declare_function(ename, Linkage::Import, &sig)
                    .map_err(|e| e.to_string())?;
                extern_func_ids.insert(ename.clone(), fid);
            }
            fn_metas.insert(
                ename.clone(),
                FnMeta {
                    params_inout: vec![false; ef.params.len()],
                    param_tys: ef.params.iter().map(|p| p.ty.clone()).collect(),
                    ret_ty: ef.ret_ty.clone(),
                    returns_rc: ret_cstruct.is_some(),
                    is_defined_taut_fn: false,
                },
            );
        }

        let mut derived_parsers = Vec::new();
        for f in &fns {
            let mut sig = module.make_signature();
            let mut params_inout = Vec::new();
            for p in &f.params {
                sig.params.push(AbiParam::new(types::I64));
                params_inout.push(p.is_inout);
            }
            sig.returns.push(AbiParam::new(types::I64));
            let id = module
                .declare_function(&f.name, Linkage::Export, &sig)
                .map_err(|e| e.to_string())?;
            func_ids.insert(f.name.clone(), id);
            if !extern_fns.contains_key(&f.name) {
                let is_async_ctor = f.attrs.iter().any(|a| a.name == "__taut_async_ctor");
                fn_metas.insert(
                    f.name.clone(),
                    FnMeta {
                        params_inout,
                        param_tys: f.params.iter().map(|p| p.ty.clone()).collect(),
                        ret_ty: f.ret_ty.clone(),
                        returns_rc: is_async_ctor
                            || f.ret_ty.as_ref().is_some_and(|t| {
                                is_rc_type_expr(t, &alias_bases, &record_names, &enum_names)
                            }),
                        is_defined_taut_fn: true,
                    },
                );
            }
            if let Some(rname) = f.name.strip_suffix("__parse")
                && records.contains_key(rname)
            {
                derived_parsers.push(f.name.clone());
            }
        }

        // Build static read-only Cranelift data objects for every reachable `dyn` vtable!
        let mut vtable_data_ids: BTreeMap<String, DataId> = BTreeMap::new();
        for vt in &prepared.vtables {
            if let Some(ref reach) = jit_reach
                && !reach.used_vtables.contains(&vt.sym_name)
            {
                continue;
            }
            let did = module
                .declare_data(&vt.sym_name, Linkage::Local, false, false)
                .map_err(|e| e.to_string())?;
            let mut dd = DataDescription::new();
            dd.define_zeroinit(vt.fn_names.len() * 8);
            for (slot, fn_name) in vt.fn_names.iter().enumerate() {
                let fid = *func_ids
                    .get(fn_name)
                    .ok_or_else(|| format!("vtable `{}` missing function `{}`", vt.sym_name, fn_name))?;
                let fref = module.declare_func_in_data(fid, &mut dd);
                dd.write_function_addr((slot * 8) as u32, fref);
            }
            module.define_data(did, &dd).map_err(|e| e.to_string())?;
            vtable_data_ids.insert(vt.sym_name.clone(), did);
        }

        // Build static immortal read-only Cranelift data objects (`rc = -1`, zero heap alloc!)
        // for `None` and every unit enum variant tag that does not have a custom `Drop` impl.
        let mut drop_enum_tags: BTreeSet<i64> = BTreeSet::new();
        for ds in &prepared.drop_impls {
            for (vname, vl) in &enum_variants {
                if !vname.contains('.') && vl.enum_name == ds.target_type {
                    if let Some(&vtag) = enum_tags.get(vname) {
                        drop_enum_tags.insert(vtag);
                    }
                }
            }
        }
        let mut unit_enum_data_ids: BTreeMap<i64, DataId> = BTreeMap::new();
        let mut all_unit_tags: BTreeSet<i64> = BTreeSet::new();
        all_unit_tags.insert(TAG_NONE);
        for (vname, &tag) in &enum_tags {
            let has_payload = enum_variants
                .get(vname)
                .is_some_and(|vl| !vl.payload_tys.is_empty());
            if !has_payload && !drop_enum_tags.contains(&tag) {
                all_unit_tags.insert(tag);
            }
        }
        for tag in all_unit_tags {
            let sym = format!("__tn_jit_unit_enum_{}", tag);
            let did = module
                .declare_data(&sym, Linkage::Local, true, false)
                .map_err(|e| e.to_string())?;
            let mut dd = DataDescription::new();
            let mut bytes = [0u8; 48];
            bytes[0..8].copy_from_slice(&(-1i64).to_le_bytes()); // immortal rc = -1
            bytes[8..16].copy_from_slice(&tag.to_le_bytes());
            bytes[16..24].copy_from_slice(&0i64.to_le_bytes()); // len = 0
            bytes[24..32].copy_from_slice(&1i64.to_le_bytes()); // cap = 1
            bytes[32..40].copy_from_slice(&0i64.to_le_bytes()); // rc_mask = 0
            bytes[40..48].copy_from_slice(&0i64.to_le_bytes()); // pad = 0
            dd.set_align(8);
            dd.define(bytes.to_vec().into_boxed_slice());
            module.define_data(did, &dd).map_err(|e| e.to_string())?;
            unit_enum_data_ids.insert(tag, did);
        }

        let mut interned_strings: Vec<Box<[u8]>> = Vec::new();
        let mut ctx = module.make_context();
        let mut fb_ctx = FunctionBuilderContext::new();
        let mut compiled_fns = Vec::new();

        // Synthesize C-ABI callback trampolines (`__taut_ccb_<fn>`) for every reachable `c_fn_ptr(fn)` target!
        let mut c_callback_ids: BTreeMap<String, FuncId> = BTreeMap::new();
        for cb_name in &prepared.c_callbacks {
            if let Some(ref reach) = jit_reach
                && !reach.used_c_callbacks.contains(cb_name)
            {
                continue;
            }
            let Some(fdecl) = fns.iter().find(|f| &f.name == cb_name) else {
                continue;
            };
            let Some(&target_fid) = func_ids.get(cb_name) else {
                continue;
            };
            let mut csig = module.make_signature();
            for p in &fdecl.params {
                let pb = resolve_alias_ty(&p.ty, &alias_bases);
                let cty = match scalar_kind_of_ty(&pb, &alias_bases) {
                    Some(ScalarKind::I8 | ScalarKind::U8) => types::I8,
                    Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => types::I16,
                    Some(ScalarKind::I32 | ScalarKind::U32) => types::I32,
                    Some(ScalarKind::F32) => types::F32,
                    Some(ScalarKind::F64) => types::F64,
                    _ if matches!(&pb, TypeExpr::Named { name, .. } if name == "Bool") => types::I8,
                    _ => types::I64,
                };
                csig.params.push(AbiParam::new(cty));
            }
            if let Some(rt) = &fdecl.ret_ty {
                let rb = resolve_alias_ty(rt, &alias_bases);
                if !matches!(&rb, TypeExpr::Named { name, .. } if name == "CVoid") {
                    let cty = match scalar_kind_of_ty(&rb, &alias_bases) {
                        Some(ScalarKind::I8 | ScalarKind::U8) => types::I8,
                        Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => types::I16,
                        Some(ScalarKind::I32 | ScalarKind::U32) => types::I32,
                        Some(ScalarKind::F32) => types::F32,
                        Some(ScalarKind::F64) => types::F64,
                        _ if matches!(&rb, TypeExpr::Named { name, .. } if name == "Bool") => types::I8,
                        _ => types::I64,
                    };
                    csig.returns.push(AbiParam::new(cty));
                }
            }
            let ccb_sym = format!("__taut_ccb_{}", cb_name);
            let ccb_fid = module
                .declare_function(&ccb_sym, Linkage::Local, &csig)
                .map_err(|e| e.to_string())?;
            ctx.func.signature = csig;
            {
                let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
                let entry_block = builder.create_block();
                builder.append_block_params_for_function_params(entry_block);
                builder.switch_to_block(entry_block);
                builder.seal_block(entry_block);
                let raw_params: Vec<Value> = builder.block_params(entry_block).to_vec();
                let mut tn_args = Vec::with_capacity(fdecl.params.len());
                for (p, &pv) in fdecl.params.iter().zip(raw_params.iter()) {
                    let pb = resolve_alias_ty(&p.ty, &alias_bases);
                    let v64 = match scalar_kind_of_ty(&pb, &alias_bases) {
                        Some(ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32) => {
                            builder.ins().sextend(types::I64, pv)
                        }
                        Some(ScalarKind::U8 | ScalarKind::U16 | ScalarKind::U32 | ScalarKind::F16 | ScalarKind::BF16) => {
                            builder.ins().uextend(types::I64, pv)
                        }
                        Some(ScalarKind::F32) => {
                            let i32v = builder.ins().bitcast(types::I32, MemFlags::new(), pv);
                            builder.ins().uextend(types::I64, i32v)
                        }
                        Some(ScalarKind::F64) => builder.ins().bitcast(types::I64, MemFlags::new(), pv),
                        _ if matches!(&pb, TypeExpr::Named { name, .. } if name == "Bool") => {
                            builder.ins().uextend(types::I64, pv)
                        }
                        _ => pv,
                    };
                    tn_args.push(v64);
                }
                let local_target = module.declare_func_in_func(target_fid, builder.func);
                let call = builder.ins().call(local_target, &tn_args);
                let raw_ret = builder.inst_results(call)[0];
                if let Some(rt) = &fdecl.ret_ty {
                    let rb = resolve_alias_ty(rt, &alias_bases);
                    if matches!(&rb, TypeExpr::Named { name, .. } if name == "CVoid") {
                        builder.ins().return_(&[]);
                    } else {
                        let cret = match scalar_kind_of_ty(&rb, &alias_bases) {
                            Some(ScalarKind::I8 | ScalarKind::U8) => builder.ins().ireduce(types::I8, raw_ret),
                            Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => builder.ins().ireduce(types::I16, raw_ret),
                            Some(ScalarKind::I32 | ScalarKind::U32) => builder.ins().ireduce(types::I32, raw_ret),
                            Some(ScalarKind::F32) => {
                                let i32v = builder.ins().ireduce(types::I32, raw_ret);
                                builder.ins().bitcast(types::F32, MemFlags::new(), i32v)
                            }
                            Some(ScalarKind::F64) => builder.ins().bitcast(types::F64, MemFlags::new(), raw_ret),
                            _ if matches!(&rb, TypeExpr::Named { name, .. } if name == "Bool") => {
                                builder.ins().ireduce(types::I8, raw_ret)
                            }
                            _ => raw_ret,
                        };
                        builder.ins().return_(&[cret]);
                    }
                } else {
                    builder.ins().return_(&[]);
                }
                builder.finalize();
            }
            module
                .define_function(ccb_fid, &mut ctx)
                .map_err(|e| format!("Cranelift C callback trampoline failed for `{}`: {}", cb_name, e))?;
            module.clear_context(&mut ctx);
            c_callback_ids.insert(cb_name.clone(), ccb_fid);
        }

        let mut static_global_cells: Vec<Box<i64>> = Vec::new();
        let mut static_bindings: BTreeMap<String, JitStaticBinding> = BTreeMap::new();
        let mut rodata_array_ptrs: BTreeMap<String, (i64, taut_syntax::ast_helpers::RodataArraySpec)> =
            BTreeMap::new();
        for item in &program.items {
            if let Item::Const(c) = item
                && let Some(spec) = taut_syntax::ast_helpers::extract_rodata_array_spec(c)
            {
                let words = spec.raw_bytes.len().div_ceil(8).max(1);
                let mut buf = vec![0u64; words];
                unsafe {
                    std::ptr::copy_nonoverlapping(
                        spec.raw_bytes.as_ptr(),
                        buf.as_mut_ptr() as *mut u8,
                        spec.raw_bytes.len(),
                    );
                }
                let boxed: Box<[u64]> = buf.into_boxed_slice();
                let ptr = boxed.as_ptr() as usize as i64;
                overflow_rc_masks.push(boxed);
                rodata_array_ptrs.insert(c.name.clone(), (ptr, spec));
            }
        }
        {
            static JIT_TLS_GEN: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(1);
            let tls_gen = JIT_TLS_GEN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let mut next_tls_slot: i64 = 0;
            for item in &program.items {
                if let Item::Const(c) = item
                    && c.is_mutable_static()
                {
                    let init_bits = if let Some(cbytes) = c.value.as_static_cstr_bytes() {
                        let boxed: Box<[u8]> = cbytes.to_vec().into_boxed_slice();
                        let ptr = boxed.as_ptr() as usize as i64;
                        interned_strings.push(boxed);
                        ptr
                    } else {
                        c.value.eval_static_init_bits()
                    };
                    if matches!(c.storage, StaticStorage::ThreadLocal) {
                        let slot = next_tls_slot & 255;
                        next_tls_slot += 1;
                        let slot_and_gen = (tls_gen << 8) | slot;
                        static_bindings.insert(
                            c.name.clone(),
                            JitStaticBinding::ThreadLocal {
                                slot_and_gen,
                                init_bits,
                                ty: c.ty.clone(),
                            },
                        );
                    } else {
                        let cell = Box::new(init_bits);
                        let ptr = (&*cell as *const i64) as usize as i64;
                        static_global_cells.push(cell);
                        static_bindings.insert(
                            c.name.clone(),
                            JitStaticBinding::Global {
                                ptr,
                                ty: c.ty.clone(),
                            },
                        );
                    }
                }
            }
        }
        let mir_fn_map: BTreeMap<&str, &taut_mir::MirFunction> = prepared_ssa_mir
            .functions
            .iter()
            .map(|mf| (mf.name.as_str(), mf))
            .collect();
        let mut mir_lowered_fns: Vec<String> = Vec::with_capacity(fns.len());
        let ast_fallback_fns: Vec<String> = Vec::new();

        for f in &fns {
            let id = func_ids[&f.name];
            ctx.func.signature = module
                .declarations()
                .get_function_decl(id)
                .signature
                .clone();

            let mfn = mir_fn_map.get(f.name.as_str()).copied().ok_or_else(|| {
                format!(
                    "single-source MIR missing lowered function `{}` for Cranelift JIT",
                    f.name
                )
            })?;
            let mut env = mir_codegen::MirJitEnv {
                module: &mut module,
                rt,
                func_ids: &func_ids,
                fn_metas: &fn_metas,
                alias_bases: &alias_bases,
                records: &records,
                record_names: &record_names,
                enum_names: &enum_names,
                field_to_idx: &field_to_idx,
                enum_tags: &enum_tags,
                enum_variants: &enum_variants,
                dyn_interfaces,
                vtable_data_ids: &vtable_data_ids,
                unit_enum_data_ids: &unit_enum_data_ids,
                vtable_ifaces: &vtable_ifaces,
                layout_engine: &layout_engine,
                extern_fns: &extern_fns,
                extern_func_ids: &extern_func_ids,
                c_callback_ids: &c_callback_ids,
                static_bindings: &static_bindings,
                rodata_array_ptrs: &rodata_array_ptrs,
                interned_strings: &mut interned_strings,
                overflow_rc_masks: &mut overflow_rc_masks,
                source_files: &program.source_files,
                check_host_errors,
                checked_overflow,
            };
            mir_codegen::compile_fn_from_mir(f, mfn, &mut ctx.func, &mut fb_ctx, &mut env)?;
            module
                .define_function(id, &mut ctx)
                .map_err(|e| format!("Cranelift codegen failed for `{}`: {}", f.name, e))?;
            module.clear_context(&mut ctx);
            mir_lowered_fns.push(f.name.clone());
            compiled_fns.push(f.name.clone());
        }

        module.finalize_definitions().map_err(|e| e.to_string())?;
        let mut func_ptrs = BTreeMap::new();
        for name in &compiled_fns {
            if let Some(fid) = func_ids.get(name) {
                func_ptrs.insert(name.clone(), module.get_finalized_function(*fid) as usize);
            }
        }
        let mut drop_registrations = Vec::new();
        for ds in &prepared.drop_impls {
            let Some(&fn_addr) = func_ptrs.get(&ds.fn_name) else {
                continue;
            };
            if let Some(rl) = records.get(&ds.target_type) {
                if rl.c_layout.is_none() {
                    drop_registrations.push((rl.tag, fn_addr, ds.is_inout_self));
                }
            }
            for (vname, vl) in &enum_variants {
                if !vname.contains('.') && vl.enum_name == ds.target_type {
                    if let Some(&vtag) = enum_tags.get(vname) {
                        drop_registrations.push((vtag, fn_addr, ds.is_inout_self));
                    }
                }
            }
        }
        let record_runtime_fields: BTreeMap<String, Vec<String>> = records
            .iter()
            .map(|(name, rl)| {
                (
                    name.clone(),
                    rl.fields.iter().map(|f| f.name.clone()).collect(),
                )
            })
            .collect();
        let arena = std::sync::Arc::new(JitModuleArena {
            module: Some(module),
            _interned_strings: interned_strings,
            _overflow_rc_masks: overflow_rc_masks,
            _static_global_cells: static_global_cells,
        });
        Ok(Self {
            arena,
            func_ptrs,
            drop_registrations,
            compiled_fns,
            mir_lowered_fns,
            ast_fallback_fns,
            derived_parsers,
            record_runtime_fields,
        })
    }

    pub fn runtime_record_fields(&self, name: &str) -> Option<&[String]> {
        self.record_runtime_fields.get(name).map(|v| v.as_slice())
    }

    /// Waits briefly for any spawned OS worker threads / background tasks sharing `exec_state`
    /// (`strong_count > 2`: local `exec_state` + TLS `_exec_guard`) to complete their abort
    /// unwind and `taut_rc_dec(closure)` before returning `Err` to the caller.
    fn drain_exec_workers(exec_state: &perceus::JitExecToken) {
        if std::sync::Arc::strong_count(exec_state) <= 2 {
            return;
        }
        let deadline = std::time::Instant::now() + std::time::Duration::from_millis(500);
        for spin in 0u32.. {
            if std::sync::Arc::strong_count(exec_state) <= 2
                || std::time::Instant::now() >= deadline
            {
                break;
            }
            if spin < 64 {
                std::thread::yield_now();
            } else {
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
        }
    }

    pub fn call_0(&self, name: &str) -> Result<i64, String> {
        perceus::clear_assert_failed();
        perceus::clear_runtime_error();
        let addr = *self
            .func_ptrs
            .get(name)
            .ok_or_else(|| format!("function `{}` not compiled", name))?;
        let _jit_guard = systems::enter_jit_owner(self.arena.clone());
        let exec_state = perceus::new_jit_exec();
        for &(tag, fn_addr, is_inout) in &self.drop_registrations {
            exec_state.register_drop(tag, fn_addr as i64, is_inout);
        }
        let _exec_guard = perceus::enter_jit_exec(exec_state.clone());
        let f: extern "C" fn() -> i64 = unsafe { std::mem::transmute(addr) };
        let res = f();
        let err = exec_state.take_error().or_else(perceus::last_runtime_error);
        let failed = perceus::last_assert_failed();
        if err.is_some() || failed != 0 {
            Self::drain_exec_workers(&exec_state);
        }
        if let Some(err) = err {
            return Err(err);
        }
        if failed != 0 {
            return Err(format!("assertion failed at line {}", failed));
        }
        Ok(res)
    }

    pub fn call_2(&self, name: &str, a: i64, b: i64) -> Result<i64, String> {
        perceus::clear_assert_failed();
        perceus::clear_runtime_error();
        let addr = *self
            .func_ptrs
            .get(name)
            .ok_or_else(|| format!("function `{}` not compiled", name))?;
        let _jit_guard = systems::enter_jit_owner(self.arena.clone());
        let exec_state = perceus::new_jit_exec();
        for &(tag, fn_addr, is_inout) in &self.drop_registrations {
            exec_state.register_drop(tag, fn_addr as i64, is_inout);
        }
        let _exec_guard = perceus::enter_jit_exec(exec_state.clone());
        let f: extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(addr) };
        let res = f(a, b);
        let err = exec_state.take_error().or_else(perceus::last_runtime_error);
        let failed = perceus::last_assert_failed();
        if err.is_some() || failed != 0 {
            Self::drain_exec_workers(&exec_state);
        }
        if let Some(err) = err {
            return Err(err);
        }
        if failed != 0 {
            return Err(format!("assertion failed at line {}", failed));
        }
        Ok(res)
    }

    pub fn last_printed() -> i64 {
        perceus::last_printed()
    }
}

pub(super) fn declare_sig(
    module: &mut JITModule,
    name: &str,
    n_params: usize,
    has_ret: bool,
) -> Result<FuncId, String> {
    let mut sig = module.make_signature();
    for _ in 0..n_params {
        sig.params.push(AbiParam::new(types::I64));
    }
    if has_ret {
        sig.returns.push(AbiParam::new(types::I64));
    }
    module
        .declare_function(name, Linkage::Import, &sig)
        .map_err(|e| e.to_string())
}

pub(super) fn declare_runtime_funcs(module: &mut JITModule) -> Result<RtFuncs, String> {
    Ok(RtFuncs {
        assert_fail: declare_sig(module, "taut_rt_assert_fail", 1, false)?,
        overflow_trap: declare_sig(module, "taut_rt_overflow_trap", 1, false)?,
        rt_panic: declare_sig(module, "taut_rt_panic", 3, true)?,
        trace_push: declare_sig(module, "taut_trace_push", 3, false)?,
        trace_pop: declare_sig(module, "taut_trace_pop", 0, false)?,
        has_host_error: declare_sig(module, "taut_rt_has_host_error", 0, true)?,
        rc_alloc: declare_sig(module, "taut_rc_alloc", 2, true)?,
        rc_alloc_overflow: declare_sig(module, "taut_rc_alloc_overflow", 3, true)?,
        rc_set_rc_mask: declare_sig(module, "taut_rc_set_rc_mask", 2, false)?,
        rc_inc: declare_sig(module, "taut_rc_inc", 1, true)?,
        rc_dec: declare_sig(module, "taut_rc_dec", 1, false)?,
        rc_ensure_unique: declare_sig(module, "taut_rc_ensure_unique", 1, true)?,
        rc_is_unique_abi: declare_sig(module, "taut_rc_is_unique_abi", 1, true)?,
        rc_freeze_immortal: declare_sig(module, "taut_rc_freeze_immortal", 1, true)?,
        rc_is_immortal: declare_sig(module, "taut_rc_is_immortal", 1, true)?,
        rc_take_slot: declare_sig(module, "taut_rc_take_slot", 3, true)?,
        no_cow_enter: declare_sig(module, "taut_no_cow_enter", 1, false)?,
        no_cow_exit: declare_sig(module, "taut_no_cow_exit", 0, false)?,
        rc_get_field: declare_sig(module, "taut_rc_get_field", 2, true)?,
        rc_set_field: declare_sig(module, "taut_rc_set_field", 3, false)?,
        rc_set_field_raw: declare_sig(module, "taut_rc_set_field_raw", 3, false)?,
        rc_get_tag: declare_sig(module, "taut_rc_get_tag", 1, true)?,
        rc_get_len: declare_sig(module, "taut_rc_get_len", 1, true)?,
        text_eq: declare_sig(module, "taut_text_eq", 2, true)?,
        text_cmp: declare_sig(module, "taut_text_cmp", 2, true)?,
        str_concat: declare_sig(module, "taut_str_concat", 2, true)?,
        list_push: declare_sig(module, "taut_list_push", 2, true)?,
        list_filled: declare_sig(module, "taut_list_filled", 3, true)?,
        list_pop_shrink: declare_sig(module, "taut_list_pop_shrink", 1, true)?,
        async_frame_alloc: declare_sig(module, "taut_async_frame_alloc", 2, true)?,
        async_frame_alloc_overflow: declare_sig(module, "taut_async_frame_alloc_overflow", 3, true)?,
        async_yield_create: declare_sig(module, "taut_async_yield_create", 1, true)?,
        async_poll_frame: declare_sig(module, "taut_async_poll_frame", 1, true)?,
        async_block_on: declare_sig(module, "taut_async_block_on", 1, true)?,
        async_take_result: declare_sig(module, "taut_async_take_result", 1, true)?,
        async_wait_hint: declare_sig(module, "taut_async_wait_hint", 1, true)?,
        async_should_preempt: declare_sig(module, "taut_async_should_preempt", 0, true)?,
        cstruct_alloc: declare_sig(module, "taut_cstruct_alloc", 1, true)?,
        cstruct_alloc_aligned: declare_sig(module, "taut_cstruct_alloc_aligned", 2, true)?,
        cstruct_data_ptr: declare_sig(module, "taut_cstruct_data_ptr", 1, true)?,
        raw_memcpy: declare_sig(module, "taut_raw_memcpy", 3, true)?,
        volatile_read: declare_sig(module, "taut_volatile_read", 2, true)?,
        volatile_write: declare_sig(module, "taut_volatile_write", 3, true)?,
        raw_atomic_load: declare_sig(module, "taut_raw_atomic_load", 2, true)?,
        raw_atomic_store: declare_sig(module, "taut_raw_atomic_store", 3, true)?,
        raw_atomic_xchg: declare_sig(module, "taut_raw_atomic_xchg", 3, true)?,
        raw_atomic_fetch_add: declare_sig(module, "taut_raw_atomic_fetch_add", 3, true)?,
        raw_atomic_fetch_sub: declare_sig(module, "taut_raw_atomic_fetch_sub", 3, true)?,
        raw_atomic_cas: declare_sig(module, "taut_raw_atomic_cas", 5, true)?,
        raw_atomic_cas_val: declare_sig(module, "taut_raw_atomic_cas_val", 5, true)?,
        raw_atomic_fence: declare_sig(module, "taut_raw_atomic_fence", 1, true)?,
        jit_tls_slot_addr: declare_sig(module, "taut_jit_tls_slot_addr", 2, true)?,
        f64_to_f16: declare_sig(module, "taut_f64_to_f16", 1, true)?,
        f16_to_f64: declare_sig(module, "taut_f16_to_f64", 1, true)?,
        f64_to_bf16: declare_sig(module, "taut_f64_to_bf16", 1, true)?,
        bf16_to_f64: declare_sig(module, "taut_bf16_to_f64", 1, true)?,
    })
}

pub(super) fn c_abi_clif_type(ty: &TypeExpr, aliases: &BTreeMap<String, TypeExpr>) -> Type {
    match resolve_alias_ty(ty, aliases) {
        TypeExpr::Named { name, .. } => match ScalarKind::from_name(&name) {
            Some(ScalarKind::I8 | ScalarKind::U8) => types::I8,
            Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => types::I16,
            Some(ScalarKind::I32 | ScalarKind::U32) => types::I32,
            Some(ScalarKind::F32) => types::F32,
            Some(ScalarKind::F64) => types::F64,
            _ if name == "Bool" => types::I8,
            _ => types::I64,
        },
        _ => types::I64,
    }
}

#[derive(Debug, Clone)]
pub(in crate::jit) enum JitCStructAbi {
    Direct(Vec<Type>),
    Indirect { size: usize, use_byval: bool },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::jit) enum JitCAbiLeafKind {
    Int,
    F32,
    F64,
}

pub(in crate::jit) fn jit_c_struct_layout_of_ty(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeExpr>,
    layout_engine: &LayoutEngine,
) -> Option<StructByteLayout> {
    match resolve_alias_ty(ty, aliases) {
        TypeExpr::Named { name, args, .. } if args.is_empty() => {
            layout_engine.struct_layout(&name)
        }
        _ => None,
    }
}

pub(super) fn jit_collect_c_abi_leaves(
    ty: &TypeExpr,
    base_off: usize,
    aliases: &BTreeMap<String, TypeExpr>,
    layout_engine: &LayoutEngine,
    out: &mut Vec<(usize, usize, JitCAbiLeafKind)>,
) {
    match resolve_alias_ty(ty, aliases) {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                if let Some(sub) = layout_engine.struct_layout(&name) {
                    for f in &sub.fields {
                        jit_collect_c_abi_leaves(&f.ty, base_off + f.byte_offset, aliases, layout_engine, out);
                    }
                    return;
                }
            }
            match ScalarKind::from_name(&name) {
                Some(ScalarKind::F32) => out.push((base_off, 4, JitCAbiLeafKind::F32)),
                Some(ScalarKind::F64) => out.push((base_off, 8, JitCAbiLeafKind::F64)),
                Some(sk) => out.push((base_off, sk.byte_size(), JitCAbiLeafKind::Int)),
                None => {
                    let sz = if name == "Bool" { 1 } else { 8 };
                    out.push((base_off, sz, JitCAbiLeafKind::Int));
                }
            }
        }
        TypeExpr::Array { elem, len, .. } => {
            let esz = layout_engine.size_and_align(&elem).0.max(1);
            for i in 0..len {
                jit_collect_c_abi_leaves(&elem, base_off + i * esz, aliases, layout_engine, out);
            }
        }
        _ => out.push((base_off, 8, JitCAbiLeafKind::Int)),
    }
}

pub(in crate::jit) fn jit_classify_c_struct_abi(
    lay: &StructByteLayout,
    aliases: &BTreeMap<String, TypeExpr>,
    layout_engine: &LayoutEngine,
) -> JitCStructAbi {
    let sz = lay.size.max(1);
    let mut leaves = Vec::new();
    for f in &lay.fields {
        jit_collect_c_abi_leaves(&f.ty, f.byte_offset, aliases, layout_engine, &mut leaves);
    }
    if cfg!(target_arch = "aarch64") {
        if !lay.is_packed && !lay.is_union && !leaves.is_empty() && leaves.len() <= 4 {
            if leaves.iter().all(|&(_, _, k)| k == JitCAbiLeafKind::F32) && sz == leaves.len() * 4 {
                return JitCStructAbi::Direct(vec![types::F32; leaves.len()]);
            }
            if leaves.iter().all(|&(_, _, k)| k == JitCAbiLeafKind::F64) && sz == leaves.len() * 8 {
                return JitCStructAbi::Direct(vec![types::F64; leaves.len()]);
            }
        }
        if sz <= 1 {
            JitCStructAbi::Direct(vec![types::I8])
        } else if sz <= 2 {
            JitCStructAbi::Direct(vec![types::I16])
        } else if sz <= 4 {
            JitCStructAbi::Direct(vec![types::I32])
        } else if sz <= 8 {
            JitCStructAbi::Direct(vec![types::I64])
        } else if sz <= 16 {
            JitCStructAbi::Direct(vec![types::I64, types::I64])
        } else {
            JitCStructAbi::Indirect { size: sz, use_byval: false }
        }
    } else if cfg!(target_os = "windows") {
        match sz {
            1 => JitCStructAbi::Direct(vec![types::I8]),
            2 => JitCStructAbi::Direct(vec![types::I16]),
            4 => JitCStructAbi::Direct(vec![types::I32]),
            8 => JitCStructAbi::Direct(vec![types::I64]),
            _ => JitCStructAbi::Indirect { size: sz, use_byval: false },
        }
    } else {
        // SysV x86_64
        if sz > 16 || lay.is_packed {
            return JitCStructAbi::Indirect { size: sz, use_byval: true };
        }
        let classify_eb = |eb_idx: usize| -> Type {
            let start = eb_idx * 8;
            let end = sz.min(start + 8);
            let mut any_int = false;
            let mut f32_cnt = 0usize;
            let mut f64_cnt = 0usize;
            let mut max_end = start;
            for &(off, lsz, kind) in &leaves {
                let lend = off + lsz;
                if lend > start && off < end {
                    if lend.min(end) > max_end {
                        max_end = lend.min(end);
                    }
                    match kind {
                        JitCAbiLeafKind::Int => any_int = true,
                        JitCAbiLeafKind::F32 => f32_cnt += 1,
                        JitCAbiLeafKind::F64 => f64_cnt += 1,
                    }
                }
            }
            if !any_int && (f32_cnt > 0 || f64_cnt > 0) {
                if f64_cnt > 0 || f32_cnt >= 2 {
                    types::F64
                } else {
                    types::F32
                }
            } else {
                let span = max_end.saturating_sub(start).max(1);
                if span <= 1 {
                    types::I8
                } else if span <= 2 {
                    types::I16
                } else if span <= 4 {
                    types::I32
                } else {
                    types::I64
                }
            }
        };
        let eb0 = classify_eb(0);
        if sz <= 8 {
            JitCStructAbi::Direct(vec![eb0])
        } else {
            let eb1 = classify_eb(1);
            JitCStructAbi::Direct(vec![eb0, eb1])
        }
    }
}

pub(super) fn declare_core_syscalls(
    module: &mut JITModule,
    str_concat_id: FuncId,
    raw_memcpy_id: FuncId,
    func_ids: &mut BTreeMap<String, FuncId>,
    fn_metas: &mut BTreeMap<String, FnMeta>,
) -> Result<(), String> {
    for spec in CORE_SYSCALLS {
        fn_metas.insert(
            spec.taut_name.to_string(),
            FnMeta {
                params_inout: vec![false; spec.arity],
                param_tys: vec![named_ty("Any"); spec.arity],
                ret_ty: Some(parse_syscall_ret_ty(spec.ret_ty)),
                returns_rc: spec.returns_rc,
                is_defined_taut_fn: false,
            },
        );
        if spec.c_symbol.is_empty() {
            continue;
        }
        let fid = if spec.c_symbol == "taut_str_concat" {
            str_concat_id
        } else if spec.c_symbol == "taut_raw_memcpy" {
            raw_memcpy_id
        } else {
            declare_sig(module, spec.c_symbol, spec.arity, true)?
        };
        func_ids.insert(spec.taut_name.to_string(), fid);
    }
    Ok(())
}



#[cfg(test)]
mod tests;
