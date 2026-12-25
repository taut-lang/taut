#!/usr/bin/env python3
"""Deterministic Generator for Pure-Taut Cross-OS Runtime PAL (D-36a).

Single Source of Truth: `packages/taut-rt/*.taut`
  1. Verifies `packages/taut-rt/rt_pal.taut` across all 3 OS targets
     (`macos-arm64`, `linux-x86_64`, `windows-x86_64`) via `taut check --target <t>`.
  2. Compiles `packages/taut-rt/rt_pal.taut` via `taut build --target <t> --opt O2 --lib obj --emit-llvm`
     for each OS and emits clean, target-triple-stripped, self-contained LLVM IR on demand
     (into `--emit-dir <dir>`; zero checked-in `.ll` blobs per D-74/H17):
       - `taut_rt_pal_darwin.ll`
       - `taut_rt_pal_linux.ll`
       - `taut_rt_pal_windows.ll`
  3. Enforces fail-closed runtime invariants:
       - All 44 exported runtime C-ABI symbols are defined on every OS.
       - `@taut_fn_pal_time_now_ns` contains ZERO heap/RC calls on all 3 OSes.
       - Zero `linkonce_odr` overflow trap redefinitions or unused runtime declarations.

Usage:
  python3 scripts/gen_rt_pal.py [--taut-bin PATH] [--check]
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RT_PAL_DIR = ROOT / "packages" / "taut-rt"
RT_PAL_ENTRY = RT_PAL_DIR / "rt_pal.taut"
RT_CORE_ABI_DIR = RT_PAL_DIR / "core"
RT_CORE_ABI_ENTRY = RT_CORE_ABI_DIR / "rt_core_abi.taut"
RT_SYNC_ABI_DIR = RT_PAL_DIR / "sync"
RT_SYNC_ABI_ENTRY = RT_SYNC_ABI_DIR / "rt_sync_abi.taut"
OUT_CORE_ABI_LL_NAME = "taut_rt_core_abi.ll"
OUT_SYNC_ABI_LL_NAME = "taut_rt_sync_abi.ll"

REQUIRED_SYNC_ABI_EXPORTS = [
    # Mutex + Bounded/Unbounded MPMC Channel + Fair 2-Way & N-Way Select (16 exports, D-44 Phase 8a)
    "taut_drop_mutex_handle",
    "taut_mutex_new",
    "taut_mutex_lock",
    "taut_mutex_unlock",
    "taut_mutex_get",
    "taut_mutex_set",
    "taut_drop_channel_handle",
    "taut_chan_new",
    "taut_chan_bounded",
    "taut_chan_send",
    "taut_chan_try_send",
    "taut_chan_recv",
    "taut_chan_try_recv",
    "taut_chan_close",
    "taut_chan_select2_timeout",
    "taut_chan_select_n_timeout",
    # Condvar (ns timeout) + 64-Bucket Sharded Futex wait32/wait64/notify (9 exports, D-44 Phase 8a)
    "taut_condvar_new",
    "taut_condvar_free",
    "taut_condvar_wait",
    "taut_condvar_wait_timeout_ns",
    "taut_condvar_notify_one",
    "taut_condvar_notify_all",
    "taut_atomic_wait32",
    "taut_atomic_wait64",
    "taut_atomic_notify",
    # Lazy AsyncBlockingPool worker queue, closure offload & coroutine parking (5 exports, D-44 Phase 8a / Phase 10)
    "taut_sched_submit_blocking",
    "taut_sched_blocking_is_done",
    "taut_sched_blocking_take",
    "taut_sched_blocking_park_abi",
    "taut_blocking_spawn_closure",
    # Width-parameterized cross-thread atomic memory ops (4 exports, Phase 10)
    "taut_atomic_mem_load",
    "taut_atomic_mem_store",
    "taut_atomic_mem_rmw",
    "taut_atomic_mem_cas",
    # Target-neutral M:N scheduler wrappers (6 exports, Phase 10)
    "taut_sched_enter_blocking_ret",
    "taut_sched_exit_blocking_ret",
    "taut_sched_spawn",
    "taut_sched_spawn_async",
    "taut_sched_block_on_pending_async",
    "taut_sched_yield",
    # Phase 12 (Wave 6B): M:N Work-Stealing Deque, Task Slab Pool, P/M 5-State CAS & Spawn/Join/Stats (22 exports)
    "taut_sched_task_release_abi",
    "taut_sched_deque_push_owner_abi",
    "taut_sched_deque_pop_owner_abi",
    "taut_sched_deque_steal_batch_abi",
    "taut_sched_any_work_abi",
    "taut_sched_find_work_abi",
    "taut_sched_wake_one_sleeper_abi",
    "taut_sched_wake_async_task_abi",
    "taut_sched_enter_blocking",
    "taut_sched_exit_blocking",
    "taut_sched_consume_poll_budget",
    "taut_async_should_preempt",
    "taut_sched_should_preempt",
    "taut_sched_preempt_point",
    "taut_sched_spawn_owned",
    "taut_sched_spawn_async_owned",
    "taut_sched_join",
    "taut_sched_workers",
    "taut_sched_preemptions",
    "taut_sched_detaches",
    "taut_sched_steals",
    "taut_sched_tasks_completed",
    "taut_sched_run_task_abi",
    "taut_sched_try_claim_idle_p_abi",
    "taut_async_block_on",
    "taut_thread_spawn",
    "taut_thread_join",
    "taut_thread_sleep_ms",
    # D-74 Wave 4B: Pure-Taut Async DNS Offload (2 exports; M:N worker/sysmon/poller init is internal)
    "taut_net_dns_async_start",
    "taut_net_dns_async_take",
]

TARGETS = [
    ("macos-arm64", "taut_rt_pal_darwin.ll", "darwin"),
    ("linux-x86_64", "taut_rt_pal_linux.ll", "linux"),
    ("windows-x86_64", "taut_rt_pal_windows.ll", "windows"),
]

REQUIRED_CORE_ABI_EXPORTS = [
    # 100% of AtomicInt runtime + atomic_mem_fence (8 exports)
    "taut_atomic_new",
    "taut_atomic_load",
    "taut_atomic_store",
    "taut_atomic_fetch_add",
    "taut_atomic_fetch_sub",
    "taut_atomic_cas",
    "taut_atomic_swap",
    "taut_atomic_mem_fence",
    # Perceus TautObj, rc_alloc, Text, CStruct, Cell & ListDataPtr (18 exports)
    "taut_rc_alloc",
    "taut_rc_alloc_overflow",
    "taut_rc_set_rc_mask",
    "taut_rc_get_field",
    "taut_rc_set_field",
    "taut_rc_set_field_raw",
    "taut_rc_get_tag",
    "taut_rc_get_len",
    "taut_text_new",
    "taut_text_byte_len",
    "taut_text_eq",
    "taut_text_cmp",
    "taut_cstruct_alloc",
    "taut_cstruct_alloc_aligned",
    "taut_cstruct_data_ptr",
    "taut_cell_new",
    "taut_cell_get",
    "taut_cell_set",
    "taut_list_data_ptr",
    # 100% of Text slice/concat + Bytes + BytesSlice (43 exports)
    "taut_byte_at",
    "taut_str_slice",
    "taut_byte_to_text",
    "taut_str_concat",
    "taut_text_cstr_ptr",
    "taut_bytes_new",
    "taut_bytes_filled",
    "taut_bytes_len",
    "taut_bytes_get",
    "taut_bytes_set",
    "taut_bytes_push",
    "taut_bytes_append",
    "taut_bytes_push_text",
    "taut_bytes_append_range",
    "taut_bytes_clear",
    "taut_bytes_read_u16_le",
    "taut_bytes_read_u16_be",
    "taut_bytes_read_u32_le",
    "taut_bytes_read_u32_be",
    "taut_bytes_read_u64_le",
    "taut_bytes_read_u64_be",
    "taut_bytes_write_u16_le",
    "taut_bytes_write_u16_be",
    "taut_bytes_write_u32_le",
    "taut_bytes_write_u32_be",
    "taut_bytes_write_u64_le",
    "taut_bytes_write_u64_be",
    "taut_bytes_push_u16_le",
    "taut_bytes_push_u16_be",
    "taut_bytes_push_u32_le",
    "taut_bytes_push_u32_be",
    "taut_bytes_push_u64_le",
    "taut_bytes_push_u64_be",
    "taut_bytes_slice",
    "taut_slice_len",
    "taut_slice_get",
    "taut_bytes_to_text",
    "taut_bytes_slice_to_text",
    "taut_bytes_eq_range",
    "taut_bytes_eq_text_range",
    "taut_bytes_copy_range",
    "taut_text_to_bytes",
    "taut_bytes_ptr",
    # 100% of Bitops + List element stride (9 exports, D-36c)
    "taut_clz",
    "taut_ctz",
    "taut_popcnt",
    "taut_bswap16",
    "taut_bswap32",
    "taut_bswap64",
    "taut_rotl64",
    "taut_rotr64",
    "taut_list_elem_stride",
    # IEEE-754 scalar conversions, float parsing & int/radix/fixed formatting (10 exports, D-36c/D-43)
    "taut_int_to_float",
    "taut_float_to_int",
    "taut_float_is_nan",
    "taut_float_is_finite",
    "taut_float_bits",
    "taut_int_to_text",
    "taut_int_fmt_radix",
    "taut_float_fmt_fixed",
    "taut_parse_float",
    "taut_parse_f32",
    # 100% of O(n) TautBuf byte buffer with TLS SSO recycling (7 exports, D-36c)
    "taut_buf_new",
    "taut_buf_finish",
    "taut_buf_push_str",
    "taut_buf_push_slice",
    "taut_buf_push_bytes_range",
    "taut_buf_push_byte",
    "taut_buf_push_int",
    # 100% of Perceus List, Flat-List & Flat-POD-List runtime (11 exports, D-36c)
    "taut_list_push",
    "taut_list_f32_filled",
    "taut_list_filled",
    "taut_flat_list_filled",
    "taut_flat_list_push",
    "taut_flat_pod_list_filled",
    "taut_flat_pod_list_push",
    "taut_list_pop_shrink",
    "taut_list_clear",
    "taut_list_extend",
    "taut_list_slice",
    # Perceus FIP drop_reuse, ensure_unique & raw pointer helpers (4 exports, D-40 Phase 5)
    "taut_text_data_ptr",
    "taut_obj_fields_ptr",
    "taut_rc_ensure_unique",
    "taut_rc_drop_reuse",
    # Stackless AsyncFrame core runtime (5 exports, D-40 Phase 5)
    "taut_async_frame_alloc",
    "taut_async_frame_alloc_overflow",
    "taut_async_yield_create",
    "taut_async_take_result",
    "taut_async_wait_hint",
    # 100% of GPU host fallback stubs & branchless F16/FMA helpers (26 exports, D-40 Phase 5)
    "taut_gpu_gid_x",
    "taut_gpu_gid_y",
    "taut_gpu_gid_z",
    "taut_gpu_lid_x",
    "taut_gpu_lid_y",
    "taut_gpu_lid_z",
    "taut_gpu_wgid_x",
    "taut_gpu_wgid_y",
    "taut_gpu_wgid_z",
    "taut_gpu_lane_id",
    "taut_gpu_sg_id",
    "taut_gpu_simd_sum",
    "taut_gpu_simd_max",
    "taut_gpu_mma_zero",
    "taut_gpu_mma_load_a",
    "taut_gpu_mma_load_b",
    "taut_gpu_mma_load_c",
    "taut_gpu_mma_mad",
    "taut_gpu_mma_store_sh",
    "taut_gpu_simd_barrier",
    "taut_gpu_u16_bits_to_f32",
    "taut_gpu_u16_bits_to_f16",
    "taut_gpu_u8_to_i8_f32",
    "taut_gpu_fma",
    "taut_gpu_barrier",
    "taut_gpu_shared_f32",
    "taut_gpu_shared_f16",
    "taut_gpu_shared_i32",
    "taut_gpu_shared_u32",
    "taut_gpu_target_has_subgroups",
    "taut_gpu_target_has_f16",
    "taut_gpu_target_is_wgsl",
    # Exact IEEE-754 Float16/BFloat16 & 50 SIMD Vector Runtime Primitives (54 exports, D-43 Phase 6)
    "taut_f64_to_f16",
    "taut_f16_to_f64",
    "taut_f64_to_bf16",
    "taut_bf16_to_f64",
    "taut_simd_f32x4_new",
    "taut_simd_f32x4_splat",
    "taut_simd_f32x4_lane",
    "taut_simd_f32x4_binop",
    "taut_simd_f32x4_fma",
    "taut_simd_f32x4_reduce_sum",
    "taut_simd_f32x4_dot",
    "taut_simd_f32x4_load",
    "taut_simd_f32x4_select",
    "taut_simd_f64x4_new",
    "taut_simd_f64x4_splat",
    "taut_simd_f64x4_lane",
    "taut_simd_f64x4_binop",
    "taut_simd_f64x4_fma",
    "taut_simd_f64x4_reduce_sum",
    "taut_simd_f64x4_dot",
    "taut_simd_f64x4_load",
    "taut_simd_f64x4_select",
    "taut_simd_i32x4_new",
    "taut_simd_i32x4_splat",
    "taut_simd_i32x4_lane",
    "taut_simd_i32x4_binop",
    "taut_simd_i32x4_reduce_sum",
    "taut_simd_i64x4_new",
    "taut_simd_i64x4_splat",
    "taut_simd_i64x4_lane",
    "taut_simd_i64x4_binop",
    "taut_simd_i64x4_reduce_sum",
    "taut_simd_u8x16_splat",
    "taut_simd_u8x16_lane",
    "taut_simd_u8x16_set_lane",
    "taut_simd_u8x16_binop",
    "taut_simd_u8x16_reduce_sum",
    "taut_simd_bytes_cmpeq_mask16",
    "taut_simd_bytes_cmplt_mask16",
    "taut_simd_bytes_cmpgt_mask16",
    "taut_simd_u8x16_load_bytes",
    "taut_simd_u8x16_cmpeq_mask",
    "taut_simd_u8x16_cmpeq_vec_mask",
    "taut_simd_u8x16_cmplt_mask",
    "taut_simd_u8x16_shuffle",
    "taut_simd_f32x8_splat",
    "taut_simd_f32x8_from_halves",
    "taut_simd_f32x8_load",
    "taut_simd_f32x8_lane",
    "taut_simd_f32x8_binop",
    "taut_simd_f32x8_fma",
    "taut_simd_f32x8_reduce_sum",
    "taut_simd_f32x8_dot",
    "taut_simd_f32x8_select",
    # Zero-heap scalar int/bool print core (4 exports, D-43 Phase 6)
    "taut_rt_print_int",
    "taut_rt_print_bool",
    "taut_rt_print_int_part",
    "taut_rt_print_bool_part",
    # Phase 7 (D-44): Zero-libc Float/F32 decimal formatters, Weak Registry, CoW-Clone, Drop-Registry, Make-Shared & Async Poll (15 exports)
    "taut_float_to_text",
    "taut_f32_to_text",
    "taut_weak_invalidate_target",
    "taut_weak_release_cb",
    "taut_weak_retain_cb",
    "taut_weak_new",
    "taut_weak_upgrade",
    "taut_weak_is_alive",
    "taut_rc_cow_clone_slow_abi",
    "taut_rc_register_drop",
    "taut_rc_lookup_drop_abi",
    "taut_rc_make_shared_children_abi",
    "taut_async_yield_poll",
    "taut_async_yield_poll_ptr_abi",
    "taut_async_poll_frame",
    # Phase 9: Remaining AOT Print, Float Print & Trap/Panic Exports (8 exports, zero taut_aot_core.c print/trap glue)
    "taut_rt_print_text",
    "taut_rt_print_text_part",
    "taut_rt_print_float",
    "taut_rt_print_float_part",
    "taut_tg_host_unsupported",
    "taut_rt_panic",
    "taut_rt_assert_fail",
    "taut_rt_overflow_trap",
    # Phase 12 (Wave 6B): Perceus Immortal Freeze, Move-Out Slot, @mem.no_cow, TAUT_TRACE_COW, Arena & Shared Promotion (20 exports)
    "taut_no_cow_enter",
    "taut_no_cow_exit",
    "taut_cow_count",
    "taut_reset_cow_count",
    "taut_cow_record_abi",
    "taut_rc_stat_cow_abi",
    "taut_rc_stat_reuse_abi",
    "taut_rc_can_realloc_abi",
    "taut_rc_freeze_immortal",
    "taut_rc_is_immortal",
    "taut_rc_immortal_count",
    "taut_rc_take_slot",
    "taut_rc_make_shared",
    "taut_rc_mark_shared",
    "taut_arena_enter",
    "taut_arena_exit",
    "taut_alloc_scope_prepare",
    "taut_alloc_scope_commit",
    "taut_alloc_scope_enter",
    "taut_alloc_scope_exit",
    "taut_alloc_scope_used",
    "taut_alloc_scope_active",
    "taut_drop_wl_push_slow_abi",
    "taut_rt_abort_abi",
    "taut_rc_inc_n_abi",
    "taut_async_on_suspend_abi",
    "taut_async_suspends_count",
    # D-74 Wave 4B: Pure-Taut Bump Arena Slab Alloc & Host CLI argv Capture (4 exports)
    "taut_arena_alloc_obj_abi",
    "taut_rt_set_args",
    "taut_rt_saved_argc_abi",
    "taut_rt_saved_argv_abi",
]

CORE_ABI_RENAME_EXPORTS = {
    "__pure_taut_rt_panic": "taut_rt_panic",
    "__pure_taut_rt_assert_fail": "taut_rt_assert_fail",
    "__pure_taut_rt_overflow_trap": "taut_rt_overflow_trap",
}

SYNC_ABI_RENAME_EXPORTS = {
    "__pure_taut_async_should_preempt": "taut_async_should_preempt",
    "__pure_taut_sched_preempt_point": "taut_sched_preempt_point",
    "__pure_taut_sched_spawn_owned": "taut_sched_spawn_owned",
    "__pure_taut_async_block_on": "taut_async_block_on",
}

REQUIRED_EXPORTS = [
    # 100% of taut_systems_core.c (29 runtime C-ABI symbols)
    "taut_raw_alloc",
    "taut_raw_free",
    "taut_raw_memcpy",
    "taut_raw_memset",
    "taut_raw_memcmp",
    "taut_cstr_to_text",
    "taut_math_sqrt",
    "taut_math_exp",
    "taut_math_log",
    "taut_math_sin",
    "taut_math_cos",
    "taut_math_tanh",
    "taut_math_pow",
    "taut_math_fma",
    "taut_gpu_exp",
    "taut_gpu_sqrt",
    "taut_gpu_rsqrt",
    "taut_gpu_cos",
    "taut_gpu_sin",
    "taut_gpu_pow",
    "taut_gpu_tanh",
    "taut_raw_atomic_load",
    "taut_raw_atomic_store",
    "taut_raw_atomic_xchg",
    "taut_raw_atomic_fetch_add",
    "taut_raw_atomic_fetch_sub",
    "taut_raw_atomic_cas",
    "taut_raw_atomic_cas_val",
    "taut_raw_atomic_fence",
    # Monotonic clock & net capability PAL (3 symbols)
    "taut_time_now_ns",
    "taut_time_now_ms",
    "taut_net_has_reuseport_lb",
    # Direct OS I/O, Env, CWD & Lock-Free Filesystem PAL (20 symbols)
    "taut_sys_write_stdout",
    "taut_sys_write_stderr",
    "taut_sys_env",
    "taut_sys_set_env",
    "taut_sys_cwd",
    "taut_sys_file_ok",
    "taut_sys_read_file",
    "taut_sys_write_file",
    "taut_sys_fs_read_file_bytes",
    "taut_sys_fs_write_file_bytes",
    "taut_sys_fs_open",
    "taut_sys_fs_read_bytes",
    "taut_sys_fs_write_bytes",
    "taut_sys_fs_seek",
    "taut_sys_fs_flush",
    "taut_sys_fs_close",
    "taut_sys_fs_exists",
    "taut_sys_fs_remove_file",
    "taut_sys_fs_rename",
    "taut_sys_fs_mkdir_all",
    # Wall clock, portable errno kind & stdin line reader PAL (4 exports, D-43 Phase 6)
    "taut_time_unix_secs",
    "taut_sys_fs_errno_kind",
    "taut_sys_read_line",
    "taut_sys_is_eof",
    # Direct OS fd & POSIX *at capability PAL (14 exports, D-44 Phase 8b)
    "taut_sys_fs_last_errno",
    "taut_sys_fs_set_errno_abi",
    "taut_sys_fs_close_fd",
    "taut_sys_fs_read_fd",
    "taut_sys_fs_write_fd",
    "taut_sys_fs_lseek_fd",
    "taut_sys_fs_symlinkat",
    "taut_sys_fs_readlinkat",
    "taut_sys_fs_linkat",
    "taut_sys_fs_unlinkat",
    "taut_sys_fs_mkdirat",
    "taut_sys_fs_renameat",
    "taut_sys_fs_utimensat",
    "taut_sys_fs_ftruncate",
    # Phase 9: Direct Cross-OS Core Socket PAL (19 exports: TCP, UDP, Unix Domain Sockets)
    "taut_net_last_would_block",
    "taut_net_set_would_block_abi",
    "taut_net_close",
    "taut_net_set_nodelay",
    "taut_net_socket_error",
    "taut_net_tcp_local_port",
    "taut_net_udp_local_port",
    "taut_net_tcp_listen",
    "taut_net_tcp_accept",
    "taut_net_tcp_connect",
    "taut_net_read",
    "taut_net_read_text",
    "taut_net_write",
    "taut_net_write_text",
    "taut_net_udp_bind",
    "taut_net_udp_send_to",
    "taut_net_unix_listen",
    "taut_net_unix_accept",
    "taut_net_unix_connect",
    # Phase 10: Shell exec, local timezone offset, UDP recvfrom/last_peer & DNS lookup (7 exports)
    "taut_sys_exec",
    "taut_sys_exec_exit_code",
    "taut_sys_exec_set_exit_code_abi",
    "taut_time_local_offset_secs",
    "taut_net_udp_recv_from",
    "taut_net_udp_last_peer",
    "taut_net_dns_lookup",
    # Phase 11 (Wave 3): Non-blocking fcntl/ioctlsocket, socket timeouts, reuseport, SIGPIPE, poll_readable, NB & timeout connect (7 exports)
    "taut_net_set_nonblocking",
    "taut_net_set_timeout",
    "taut_net_set_reuseport",
    "taut_net_ignore_sigpipe",
    "taut_net_poll_readable",
    "taut_net_tcp_connect_nb",
    "taut_net_tcp_connect_timeout",
    # Phase 12 (Wave 6B): FS stat queries, heapsort read_dir/readdir_fd, recursive remove_dir_all & Cross-OS Event Reactor (12 exports)
    "taut_sys_fs_is_dir",
    "taut_sys_fs_is_file",
    "taut_sys_fs_file_size",
    "taut_sys_fs_mtime_ms",
    "taut_sys_fs_read_dir",
    "taut_sys_fs_readdir_fd",
    "taut_sys_fs_remove_dir_all",
    "taut_sys_fs_openat",
    "taut_sys_fs_fstatat_raw",
    "taut_sys_fs_fstat_raw",
    "taut_sys_exec_stderr",
    "taut_sys_exec_set_stderr_abi",
    "taut_reactor_new",
    "taut_reactor_add",
    "taut_reactor_del",
    "taut_reactor_wait",
    "taut_reactor_close",
    # Wave 8D: Zero-Allocation Span[UInt8]/MutSpan[UInt8] FS & Net I/O + Pure-Taut HTTP/SSE PAL (10 exports)
    "taut_sys_fs_read_ptr",
    "taut_sys_fs_write_ptr",
    "taut_net_read_ptr",
    "taut_net_write_ptr",
    "taut_sys_http_open",
    "taut_sys_http_sse_open",
    "taut_sys_http_sse_next_line",
    "taut_sys_http_sse_eof",
    "taut_sys_http_sse_error",
    "taut_sys_http_sse_close",
    # D-74 Wave 3: Direct OS CSPRNG (Linux raw `SYS_getrandom`) & Safe Host CLI `argv` (2 exports)
    "taut_sys_random_bytes",
    "taut_sys_args",
    # D-74 Wave 4B: Pure-Taut Cross-OS Sync Primitives, Raw Reactor Poll & Process Exec (21 exports)
    "taut_os_mu_alloc",
    "taut_os_mu_free",
    "taut_os_mu_lock",
    "taut_os_mu_trylock",
    "taut_os_mu_unlock",
    "taut_os_cv_alloc",
    "taut_os_cv_free",
    "taut_os_cv_signal",
    "taut_os_cv_broadcast",
    "taut_os_cv_wait",
    "taut_os_cv_timedwait_ns",
    "taut_os_deadline_now_plus_ms",
    "taut_os_cv_timedwait_dl_ms",
    "taut_os_spawn_detached_abi",
    "taut_os_thread_spawn_joinable_abi",
    "taut_os_thread_join_abi",
    "taut_os_yield_abi",
    "taut_os_sleep_ms_abi",
    "taut_thread_hw_concurrency",
    "taut_reactor_wait_raw_abi",
    "taut_sys_exec_args",
]

ZERO_COPY_NO_MALLOC_PAL_EXPORTS = (
    "taut_sys_env",
    "taut_sys_set_env",
    "taut_sys_fs_open",
    "taut_sys_fs_exists",
    "taut_sys_fs_remove_file",
    "taut_sys_fs_rename",
    "taut_sys_fs_symlinkat",
    "taut_sys_fs_linkat",
    "taut_sys_fs_unlinkat",
    "taut_sys_fs_mkdirat",
    "taut_sys_fs_renameat",
    "taut_sys_fs_utimensat",
    "taut_net_write",
    "taut_net_write_text",
    "taut_net_unix_listen",
    "taut_net_unix_connect",
    "taut_net_udp_last_peer",
    "taut_net_dns_lookup",
    "taut_time_local_offset_secs",
    "taut_net_set_nonblocking",
    "taut_net_set_timeout",
    "taut_net_set_reuseport",
    "taut_net_ignore_sigpipe",
    "taut_net_poll_readable",
    "taut_net_tcp_connect_nb",
    "taut_net_tcp_connect_timeout",
    "taut_sys_fs_read_ptr",
    "taut_sys_fs_write_ptr",
    "taut_net_read_ptr",
    "taut_net_write_ptr",
    "taut_sys_http_sse_eof",
    "taut_sys_http_sse_error",
    "taut_sys_http_sse_close",
    "taut_sys_random_bytes",
)

FORBIDDEN_CLOCK_CALLS = (
    "@malloc",
    "@calloc",
    "@realloc",
    "@free",
    "@taut_rc_alloc",
    "@taut_rc_inc",
    "@taut_rc_dec",
    "@taut_cstruct_alloc",
)


def compute_dir_sha256(d: Path) -> str:
    h = hashlib.sha256()
    for p in sorted(d.glob("*.taut")):
        h.update(p.name.encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()


def find_taut_bin(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit).resolve()
    env_bin = os.environ.get("TAUT_BIN")
    if env_bin:
        return Path(env_bin).resolve()
    exe = "taut.exe" if os.name == "nt" else "taut"
    if os.environ.get("CARGO_TARGET_DIR"):
        td = Path(os.environ["CARGO_TARGET_DIR"])
        for prof in ("release", "debug"):
            cand = td / prof / exe
            if cand.is_file():
                return cand
    for prof in ("release", "debug"):
        cand = ROOT / "target" / prof / exe
        if cand.is_file():
            return cand
    return Path("taut")


def sanitize_ir_module(
    raw_ll: str,
    tag: str,
    src_sha256: str,
    required_exports: list[str],
    src_label: str,
    check_clock_no_heap: bool = False,
    rename_exports: dict[str, str] | None = None,
    check_pal_zero_copy: bool = False,
) -> str:
    """Extracts a clean, target-triple-neutral, conflict-free LLVM IR module."""
    lines = raw_ll.splitlines()
    decl_lines: list[str] = []
    global_lines: list[str] = []
    attr_lines: list[str] = []
    meta_map: dict[str, str] = {}
    fn_blocks: list[tuple[str, list[str]]] = []

    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("target triple =") or ln.startswith("target datalayout ="):
            i += 1
            continue
        if ln.startswith("declare "):
            decl_lines.append(ln)
            i += 1
            continue
        if ln.startswith("@taut_static_") or ln.startswith("@taut_str_") or ln.startswith("@.str."):
            global_lines.append(ln)
            i += 1
            continue
        if ln.startswith("attributes #"):
            i += 1
            continue
        m_meta = re.match(r"^!(\d+)\s*=", ln)
        if m_meta:
            meta_map[m_meta.group(1)] = ln
            i += 1
            continue
        m_def = re.match(r"^define\s+.*@([A-Za-z0-9_.$]+)\(", ln)
        if m_def:
            sym = m_def.group(1)
            # Strip host-specific `#0` attribute group refs so IR stays portable across CPUs,
            # and mark pure-Taut C-ABI runtime functions `nounwind` (zero C++ EH `.eh_frame` bloat).
            # Cold error/trap/diagnostic/overflow helpers also get `cold minsize optsize` so they
            # stay compact and never push hot functions across 16 KiB iTLB page boundaries.
            _is_cold_diag = any(
                k in sym
                for k in (
                    "rt_err_",
                    "rt_trap_",
                    "rt_panic_",
                    "rt_pure_panic",
                    "rt_pure_assert_fail",
                    "rt_pure_overflow_trap",
                    "rt_tg_host_unsupported",
                    "rt_cow_",
                    "rt_trace_cow_",
                    "rt_drop_wl_push_slow",
                    "rt_rc_register_drop",
                    "rt_rc_freeze_immortal",
                    "rt_immortal_",
                    "rt_freeze_wl_",
                    "taut_cow_record_abi",
                    "taut_drop_wl_push_slow_abi",
                    "taut_rc_register_drop",
                )
            )
            _fn_attrs = "cold minsize optsize nounwind" if _is_cold_diag else "nounwind"
            clean_def = re.sub(r"\s+#\d+\s*\{$", f" {_fn_attrs} {{", ln)
            if clean_def == ln and ln.endswith(" {"):
                clean_def = ln[:-2] + f" {_fn_attrs} {{"
            block = [clean_def]
            i += 1
            while i < len(lines):
                block.append(lines[i])
                if lines[i].strip() == "}":
                    break
                i += 1
            # Never duplicate compiler-emitted `linkonce_odr` `taut_rt_overflow_trap`
            if sym == "taut_rt_overflow_trap":
                i += 1
                continue
            if rename_exports and sym in rename_exports:
                new_sym = rename_exports[sym]
                block[0] = re.sub(rf"@{re.escape(sym)}\b", f"@{new_sym}", block[0])
                sym = new_sym
            if rename_exports:
                for old_s, new_s in rename_exports.items():
                    pat = rf"@{re.escape(old_s)}\b"
                    block = [re.sub(pat, f"@{new_s}", b_ln) for b_ln in block]
            fn_blocks.append((sym, block))
        i += 1

    # Keep only `define` blocks reachable from required_exports (drops unused std/mem/ffi helpers)
    by_sym = {sym: blk for sym, blk in fn_blocks}
    missing = [s for s in required_exports if s not in by_sym]
    if missing:
        raise RuntimeError(f"[{tag}] missing required runtime exports: {missing}")

    kept: set[str] = set()
    work = list(required_exports)
    while work:
        cur = work.pop()
        if cur in kept or cur not in by_sym:
            continue
        kept.add(cur)
        txt = "\n".join(by_sym[cur])
        for ref in re.findall(r"@([A-Za-z0-9_.$]+)", txt):
            if ref in by_sym and ref not in kept:
                work.append(ref)

    kept_blocks = [by_sym[sym] for sym, _ in fn_blocks if sym in kept]
    body_text = "\n\n".join("\n".join(b) for b in kept_blocks)

    # Verify zero-heap invariant on `pal_time_now_ns`
    if check_clock_no_heap:
        clock_blk = "\n".join(by_sym.get("taut_fn_pal_time_now_ns", []))
        for bad in FORBIDDEN_CLOCK_CALLS:
            if bad in clock_blk:
                raise RuntimeError(
                    f"[{tag}] FAIL-CLOSED: `pal_time_now_ns` must be zero-heap, found `{bad}`:\n{clock_blk}"
                )

    # Verify zero-heap stack promotion on `taut_int_to_text` & `taut_rt_print_float`
    for fname in ("taut_int_to_text", "taut_rt_print_float", "taut_rt_print_float_part"):
        if fname in by_sym:
            fblk = "\n".join(by_sym[fname])
            if "taut_cstruct_alloc" in fblk or "taut_rc_alloc" in fblk:
                raise RuntimeError(
                    f"[{tag}] FAIL-CLOSED: `{fname}` must stack-promote scratch without heap alloc:\n{fblk}"
                )

    # FPD-012: verify `taut_rc_lookup_drop_abi` (and transitive callees) is strictly wait-free & no-alloc
    if "taut_rc_lookup_drop_abi" in by_sym:
        wf_seen: set[str] = set()
        wf_work = ["taut_rc_lookup_drop_abi"]
        wf_forbidden = (
            "@taut_drops_lock_abi",
            "@taut_drops_unlock_abi",
            "@pthread_mutex_lock",
            "@malloc",
            "@calloc",
            "@realloc",
            "@free",
            "@taut_rc_alloc",
        )
        while wf_work:
            cur_fn = wf_work.pop()
            if cur_fn in wf_seen or cur_fn not in by_sym:
                continue
            wf_seen.add(cur_fn)
            fblk = "\n".join(by_sym[cur_fn])
            for bad in wf_forbidden:
                if bad in fblk:
                    raise RuntimeError(
                        f"[{tag}] FAIL-CLOSED FPD-012: wait-free `{cur_fn}` must NOT call `{bad}`:\n{fblk}"
                    )
            for ref in re.findall(r"@([A-Za-z0-9_.$]+)", fblk):
                if ref in by_sym and ref not in wf_seen:
                    wf_work.append(ref)

    # Verify zero-copy C-string & stack-buffer invariants on PAL IR
    if check_pal_zero_copy:
        if "@taut_cstruct_alloc" in body_text:
            raise RuntimeError(
                f"[{tag}] FAIL-CLOSED: PAL IR must stack-promote all @ffi.repr(C) buffers (found @taut_cstruct_alloc)"
            )
        for zfn in ZERO_COPY_NO_MALLOC_PAL_EXPORTS:
            zblk = "\n".join(by_sym.get(zfn, []))
            if "@malloc" in zblk:
                raise RuntimeError(
                    f"[{tag}] FAIL-CLOSED: zero-copy PAL export `{zfn}` must NOT call @malloc:\n{zblk}"
                )

    # DEF-124 strict isolation: force `internal` linkage and prefix `@__taut_rt_priv_<unit_tag>__`
    # on EVERY kept non-export function and EVERY runtime global!
    required_set = set(required_exports)
    unit_slug = re.sub(r"[^a-z0-9_]", "_", tag.lower())
    priv_prefix = f"__taut_rt_priv_{unit_slug}__"
    priv_renames: dict[str, str] = {}
    for sym, _ in fn_blocks:
        if sym in kept and sym not in required_set:
            priv_renames[sym] = f"{priv_prefix}{sym}"

    referenced_syms_raw = set(re.findall(r"@([A-Za-z0-9_.$]+)", body_text))
    raw_used_globals = [
        g for g in global_lines
        if re.match(r"^@([A-Za-z0-9_.$]+)\s*=", g)
        and re.match(r"^@([A-Za-z0-9_.$]+)\s*=", g).group(1) in referenced_syms_raw
    ]
    for g in raw_used_globals:
        gm = re.match(r"^@([A-Za-z0-9_.$]+)\s*=", g)
        if gm and gm.group(1) not in required_set:
            priv_renames[gm.group(1)] = f"{priv_prefix}{gm.group(1)}"

    def _apply_priv_renames(txt: str) -> str:
        if not priv_renames:
            return txt
        return re.sub(
            r"@([A-Za-z0-9_.$]+)",
            lambda m: "@" + priv_renames.get(m.group(1), m.group(1)),
            txt,
        )

    isolated_blocks: list[str] = []
    for sym, blk in fn_blocks:
        if sym not in kept:
            continue
        joined = _apply_priv_renames("\n".join(blk))
        if sym not in required_set:
            blines = joined.splitlines()
            first = blines[0]
            if not first.startswith("define internal "):
                first = re.sub(r"^define\s+(?:hidden\s+|linkonce_odr\s+|dso_local\s+)?", "define internal ", first)
            blines[0] = first
            joined = "\n".join(blines)
        isolated_blocks.append(joined)
    body_text = "\n\n".join(isolated_blocks)

    # Fail-closed DEF-124 check: ZERO non-export external definitions!
    for ln in body_text.splitlines():
        md = re.match(r"^define\s+.*@([A-Za-z0-9_.$]+)\(", ln)
        if md:
            dsym = md.group(1)
            if ln.startswith("define internal "):
                if not dsym.startswith(priv_prefix):
                    raise RuntimeError(f"[{tag}] FAIL-CLOSED DEF-124: internal helper @{dsym} missing prefix")
            elif dsym not in required_set:
                raise RuntimeError(f"[{tag}] FAIL-CLOSED DEF-124: leaked non-export external symbol @{dsym}")

    used_globals: list[str] = []
    for g in raw_used_globals:
        rg = _apply_priv_renames(g)
        if "= private " not in rg and "= internal " not in rg:
            rg = rg.replace(" = ", " = internal ", 1)
        used_globals.append(rg)

    referenced_syms = set(re.findall(r"@([A-Za-z0-9_.$]+)", body_text))
    for g in used_globals:
        referenced_syms.update(re.findall(r"@([A-Za-z0-9_.$]+)", g))
    defined_final = {priv_renames.get(s, s) for s in kept}
    seen_decls: set[str] = set()
    used_decls: list[str] = []
    for d in decl_lines:
        md = re.search(r"@([A-Za-z0-9_.$]+)\(", d)
        if not md:
            continue
        sym = md.group(1)
        if sym in referenced_syms and sym not in defined_final and sym not in seen_decls:
            seen_decls.add(sym)
            used_decls.append(d)
    if (
        "taut_rt_overflow_trap" in referenced_syms
        and "taut_rt_overflow_trap" not in seen_decls
        and "taut_rt_overflow_trap" not in defined_final
    ):
        used_decls.append("declare void @taut_rt_overflow_trap(i64) cold noreturn")
        seen_decls.add("taut_rt_overflow_trap")

    used_global_syms: set[str] = set()
    for g in used_globals:
        gm = re.match(r"^@([A-Za-z0-9_.$]+)\s*=", g)
        if gm:
            used_global_syms.add(gm.group(1))
    code_refs: set[str] = set()
    for ln in body_text.splitlines():
        code_ln = re.sub(r'"[^"]*"', '""', ln.split(";", 1)[0])
        code_refs.update(re.findall(r"@([A-Za-z0-9_.$]+)", code_ln))
    unresolved = sorted(code_refs - defined_final - seen_decls - used_global_syms)
    if unresolved:
        raise RuntimeError(
            f"[{tag}] FAIL-CLOSED: sanitized IR references undefined globals/symbols: {unresolved} "
            f"(freestanding PAL IR forbids uncaptured .rodata globals such as `c\"...\"` literals)"
        )

    used_attr_ids = set(re.findall(r"\s#(\d+)\s*\{", body_text))
    used_attrs = [
        a for a in attr_lines
        if re.match(r"^attributes #(\d+)\s*=", a)
        and re.match(r"^attributes #(\d+)\s*=", a).group(1) in used_attr_ids
    ]

    used_meta_ids: set[str] = set()
    meta_work = re.findall(r"!(\d+)\b", body_text)
    while meta_work:
        mid = meta_work.pop()
        if mid in used_meta_ids or mid not in meta_map:
            continue
        used_meta_ids.add(mid)
        for sub in re.findall(r"!(\d+)\b", meta_map[mid].split("=", 1)[1]):
            if sub not in used_meta_ids:
                meta_work.append(sub)
    used_metas = [meta_map[mid] for mid in sorted(used_meta_ids, key=int)]

    out: list[str] = [
        f"; AUTO-GENERATED by scripts/gen_rt_pal.py from {src_label} ({tag}) — DO NOT EDIT.",
        f"; source-sha256: {src_sha256}",
        f"; Verified by: taut check ({len(required_exports)} exported pure-Taut runtime C-ABI symbols)",
        "; Pure-Taut runtime LLVM IR (zero intermediate C11 glue).",
        "",
    ]
    if used_decls:
        out.extend(used_decls)
        out.append("")
    if used_globals:
        out.extend(used_globals)
        out.append("")
    out.append(body_text)
    if used_attrs:
        out.append("")
        out.extend(used_attrs)
    if used_metas:
        out.append("")
        out.extend(used_metas)
    return "\n".join(out) + "\n"


def find_kova_bin(taut_bin: Path) -> str | None:
    if os.environ.get("KOVA_BIN"):
        p = Path(os.environ["KOVA_BIN"])
        if p.is_file():
            return str(p.resolve())
    found = shutil.which("kova")
    if found:
        return found
    for cand in (taut_bin.parent / "kova", Path.home() / ".local" / "bin" / "kova"):
        if cand.is_file():
            return str(cand.resolve())
    return None


def run_a09_rt_coloring_gate(taut: Path, td: Path, env: dict[str, str]) -> tuple[bool, str]:
    """Emit live -O0 and -O2 Kova KIR for all 5 packages/taut-rt units and run the Pure-Taut A-09 gate."""
    kir_dir = td / "a09_kir"
    kir_dir.mkdir(parents=True, exist_ok=True)
    kova_bin = find_kova_bin(taut)
    units = [
        ("core", RT_CORE_ABI_ENTRY),
        ("sync", RT_SYNC_ABI_ENTRY),
        ("alloc", RT_PAL_DIR / "alloc" / "perceus_heap.taut"),
        ("sync_native", RT_PAL_DIR / "sync" / "native" / "task_sched.taut"),
        ("zero_c", RT_PAL_DIR / "zero_c" / "trace_and_entry.taut"),
    ]
    for name, entry in units:
        o0_path = kir_dir / f"{name}_o0.kir"
        obj_path = kir_dir / f"{name}.o"
        bld = subprocess.run(
            [
                str(taut), "build", str(entry),
                "--backend", "kova", "--opt", "O0", "--unchecked-overflow", "--lib", "obj",
                "--emit-kir", str(o0_path), "-o", str(obj_path),
            ],
            cwd=ROOT, env=env, text=True, capture_output=True,
        )
        if bld.returncode != 0:
            return (
                False,
                f"FAIL: A-09 KIR emit for `{name}` ({entry}):\n{bld.stdout}\n{bld.stderr}",
            )
        if kova_bin is not None:
            o2_path = kir_dir / f"{name}_o2.kir"
            opt = subprocess.run(
                [kova_bin, "opt", str(o0_path), "-O2"],
                cwd=ROOT, env=env, text=True, capture_output=True,
            )
            if opt.returncode != 0:
                return (
                    False,
                    f"FAIL: A-09 `kova opt -O2` for `{name}`:\n{opt.stdout}\n{opt.stderr}",
                )
            o2_path.write_text(opt.stdout, encoding="utf-8")

    audit_env = env.copy()
    audit_env["TAUT_RT_KIR_DIR"] = str(kir_dir)
    if kova_bin is None:
        audit_env["TAUT_RT_KIR_O0_ONLY"] = "1"
    test_entry = RT_PAL_DIR / "proofs" / "rt_coloring_audit_test.taut"
    res = subprocess.run(
        [str(taut), "test", "--backend", "kova", str(test_entry)],
        cwd=ROOT, env=audit_env, text=True, capture_output=True,
    )
    if res.returncode != 0:
        return (
            False,
            f"FAIL: A-09 5-Color & Universal CFG Lock-Held Audit:\n{res.stdout}\n{res.stderr}",
        )
    summary_lines = [ln.strip() for ln in res.stdout.splitlines() if "A-09 [" in ln]
    mode = "O0+O2" if kova_bin is not None else "O0-only (kova not on PATH)"
    return (True, f"A-09 KIR Gate PASS ({mode}): " + " | ".join(summary_lines))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--taut-bin", default=None)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--emit-dir", default=None, help="Optional directory to emit live-compiled clean .ll files")
    args = ap.parse_args()

    taut = find_taut_bin(args.taut_bin)
    pal_sha256 = compute_dir_sha256(RT_PAL_DIR)
    core_sha256 = compute_dir_sha256(RT_CORE_ABI_DIR)
    sync_sha256 = compute_dir_sha256(RT_SYNC_ABI_DIR)

    # Fail-closed formal verification & unsafe minimization invariants on packages/taut-rt/
    vm_src = (RT_CORE_ABI_DIR / "verified_math.taut").read_text(encoding="utf-8")
    if "unsafe {" in vm_src or "unsafe{" in vm_src:
        print("FAIL-CLOSED: packages/taut-rt/core/verified_math.taut must contain ZERO unsafe blocks", file=sys.stderr)
        return 1
    contract_clauses = 0
    for tf in RT_PAL_DIR.rglob("*.taut"):
        for ln in tf.read_text(encoding="utf-8").splitlines():
            s = ln.strip()
            if s.startswith(("requires ", "ensures ", "invariant ")):
                contract_clauses += 1
    if contract_clauses < 100:
        print(
            f"FAIL-CLOSED: packages/taut-rt/ formal contract ratchet requires >= 100 clauses, found {contract_clauses}",
            file=sys.stderr,
        )
        return 1
    env = os.environ.copy()
    env["TAUT_NO_CACHE"] = "1"
    env["TAUT_NO_DISK_CACHE"] = "1"
    env.pop("TAUT_SANITIZE", None)

    emit_dir = Path(args.emit_dir) if args.emit_dir else None
    if emit_dir is not None:
        emit_dir.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="taut_gen_pal_") as td:
        for tgt, out_ll, os_tag in TARGETS:
            chk = subprocess.run(
                [str(taut), "check", "--target", tgt, str(RT_PAL_ENTRY)],
                cwd=ROOT, env=env, text=True, capture_output=True,
            )
            if chk.returncode != 0:
                print(f"FAIL: taut check --target {tgt} packages/taut-rt/rt_pal.taut:\n{chk.stdout}\n{chk.stderr}", file=sys.stderr)
                return 1
            raw_ll_path = Path(td) / f"pal_{os_tag}.ll"
            tmp_o_path = Path(td) / f"pal_{os_tag}.o"
            bld = subprocess.run(
                [
                    str(taut), "build", str(RT_PAL_ENTRY),
                    "--target", tgt, "--opt", "O2", "--unchecked-overflow", "--lib", "obj",
                    "--emit-llvm", str(raw_ll_path), "-o", str(tmp_o_path),
                ],
                cwd=ROOT, env=env, text=True, capture_output=True,
            )
            if bld.returncode != 0:
                print(f"FAIL: taut build --target {tgt} packages/taut-rt/rt_pal.taut:\n{bld.stdout}\n{bld.stderr}", file=sys.stderr)
                return 1
            clean_ir = sanitize_ir_module(
                raw_ll_path.read_text(encoding="utf-8"),
                f"pal_{os_tag}",
                pal_sha256,
                REQUIRED_EXPORTS,
                "packages/taut-rt/",
                check_clock_no_heap=True,
                check_pal_zero_copy=True,
            )
            if emit_dir is not None:
                (emit_dir / out_ll).write_text(clean_ir, encoding="utf-8")

        # Verify target-neutral Pure-Taut Core ABI IR (Perceus TautObj/Text/CStruct/Cell + Bytes + AtomicInt)
        chk_core = subprocess.run(
            [str(taut), "check", "--target", "linux-x86_64", str(RT_CORE_ABI_ENTRY)],
            cwd=ROOT, env=env, text=True, capture_output=True,
        )
        if chk_core.returncode != 0:
            print(f"FAIL: taut check packages/taut-rt/core/rt_core_abi.taut:\n{chk_core.stdout}\n{chk_core.stderr}", file=sys.stderr)
            return 1
        raw_core_ll = Path(td) / "core_abi.ll"
        tmp_core_o = Path(td) / "core_abi.o"
        bld_core = subprocess.run(
            [
                str(taut), "build", str(RT_CORE_ABI_ENTRY),
                "--target", "linux-x86_64", "--opt", "O2", "--unchecked-overflow", "--lib", "obj",
                "--emit-llvm", str(raw_core_ll), "-o", str(tmp_core_o),
            ],
            cwd=ROOT, env=env, text=True, capture_output=True,
        )
        if bld_core.returncode != 0:
            print(f"FAIL: taut build packages/taut-rt/core/rt_core_abi.taut:\n{bld_core.stdout}\n{bld_core.stderr}", file=sys.stderr)
            return 1
        clean_core_ir = sanitize_ir_module(
            raw_core_ll.read_text(encoding="utf-8"),
            "core_abi",
            core_sha256,
            REQUIRED_CORE_ABI_EXPORTS,
            "packages/taut-rt/core/",
            check_clock_no_heap=False,
            rename_exports=CORE_ABI_RENAME_EXPORTS,
        )
        if emit_dir is not None:
            (emit_dir / OUT_CORE_ABI_LL_NAME).write_text(clean_core_ir, encoding="utf-8")

        # Verify target-neutral Pure-Taut Sync ABI IR (Mutex + Channel + Select + Condvar + Futex + AsyncBlockingPool)
        chk_sync = subprocess.run(
            [str(taut), "check", "--target", "linux-x86_64", str(RT_SYNC_ABI_ENTRY)],
            cwd=ROOT, env=env, text=True, capture_output=True,
        )
        if chk_sync.returncode != 0:
            print(f"FAIL: taut check packages/taut-rt/sync/rt_sync_abi.taut:\n{chk_sync.stdout}\n{chk_sync.stderr}", file=sys.stderr)
            return 1
        raw_sync_ll = Path(td) / "sync_abi.ll"
        tmp_sync_o = Path(td) / "sync_abi.o"
        bld_sync = subprocess.run(
            [
                str(taut), "build", str(RT_SYNC_ABI_ENTRY),
                "--target", "linux-x86_64", "--opt", "O2", "--unchecked-overflow", "--lib", "obj",
                "--emit-llvm", str(raw_sync_ll), "-o", str(tmp_sync_o),
            ],
            cwd=ROOT, env=env, text=True, capture_output=True,
        )
        if bld_sync.returncode != 0:
            print(f"FAIL: taut build packages/taut-rt/sync/rt_sync_abi.taut:\n{bld_sync.stdout}\n{bld_sync.stderr}", file=sys.stderr)
            return 1
        clean_sync_ir = sanitize_ir_module(
            raw_sync_ll.read_text(encoding="utf-8"),
            "sync_abi",
            sync_sha256,
            REQUIRED_SYNC_ABI_EXPORTS,
            "packages/taut-rt/sync/",
            check_clock_no_heap=False,
            rename_exports=SYNC_ABI_RENAME_EXPORTS,
        )
        if emit_dir is not None:
            (emit_dir / OUT_SYNC_ABI_LL_NAME).write_text(clean_sync_ir, encoding="utf-8")

        a09_ok, a09_msg = run_a09_rt_coloring_gate(taut, Path(td), env)
        if not a09_ok:
            print(a09_msg, file=sys.stderr)
            return 1

    print(
        f"Pure-Taut Runtime Live Verification PASS: 3 OS PAL x {len(REQUIRED_EXPORTS)} exports + "
        f"Core ABI x {len(REQUIRED_CORE_ABI_EXPORTS)} exports + "
        f"Sync ABI x {len(REQUIRED_SYNC_ABI_EXPORTS)} exports | DEF-124 isolated | contracts={contract_clauses} "
        f"(pal={pal_sha256[:12]}, core={core_sha256[:12]}, sync={sync_sha256[:12]})"
    )
    print(a09_msg)
    return 0


if __name__ == "__main__":
    sys.exit(main())
