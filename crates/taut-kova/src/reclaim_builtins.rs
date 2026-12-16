//! Read-only non-escaping builtin argument tables for Kova Perceus reclamation (`reclaim.rs`).

use super::types::{is_readonly_builtin_name, is_readonly_method_name};

/// True if builtin `callee` neither mutates nor escapes argument `arg_idx` (read-only borrow,
/// e.g. `src` in `bytes_append_range(dst, src, start, count)` or `bytes_push_text(dst, s)`).
pub(crate) fn builtin_arg_is_non_escaping_ro(callee: &str, arg_idx: usize) -> bool {
    if is_readonly_builtin_name(callee) {
        return true;
    }
    match callee {
        "bytes_append_range"
        | "bytes_append"
        | "bytes_push_text"
        | "bytes_write_text"
        | "list_extend"
        | "buf_push"
        | "buf_push_str"
        | "buf_push_text"
        | "buf_push_slice"
        | "buf_push_bytes_range"
        | "sys_fs_openat"
        | "sys_fs_write_fd"
        | "sys_fs_fstatat_raw"
        | "sys_fs_readlinkat"
        | "sys_fs_unlinkat"
        | "sys_fs_mkdirat"
        | "sys_fs_utimensat"
        | "net_write"
        | "net_write_text"
        | "raw_memcpy"
        | "raw_memmove"
        | "sys_condvar_wait"
        | "sys_condvar_wait_timeout_ns" => arg_idx == 1,
        "bytes_copy_range" => arg_idx == 2,
        "sys_fs_symlinkat" => arg_idx == 0 || arg_idx == 2,
        "sys_fs_linkat" | "sys_fs_renameat" => arg_idx == 1 || arg_idx == 3,
        "net_udp_send_to" => arg_idx == 1 || arg_idx == 2,
        "str_concat"
        | "text_concat"
        | "__mir_str_concat"
        | "bytes_eq_range"
        | "str_eq"
        | "str_cmp"
        | "bytes_eq"
        | "str_starts_with"
        | "str_ends_with"
        | "str_contains"
        | "__taut_assert_eq_str"
        | "__taut_assert_eq_text"
        | "str_index_of"
        | "str_last_index_of"
        | "str_split"
        | "text_split"
        | "sys_set_env"
        | "sys_write_file"
        | "sys_exec_args"
        | "sys_fs_open"
        | "sys_fs_write_bytes"
        | "sys_fs_write_file_bytes"
        | "sys_fs_rename"
        | "raw_memcmp" => arg_idx <= 1,
        "str_replace_all" | "text_replace_all" | "sys_http_sse_open" => arg_idx <= 2,
        "sys_http_open" => arg_idx <= 3,
        "__mir_slice"
        | "bytes_from_text"
        | "text_to_bytes"
        | "text_from_bytes"
        | "bytes_to_text"
        | "bytes_to_hex"
        | "bytes_copy_slice"
        | "bytes_slice"
        | "bytes_slice_to_text"
        | "str_slice"
        | "text_slice"
        | "str_trim"
        | "str_to_lower"
        | "str_to_upper"
        | "list_slice"
        | "list_clone"
        | "bytes_clone"
        | "text_clone"
        | "cstr_to_text"
        | "print"
        | "println"
        | "__print_text"
        | "__print_text_part"
        | "Console.print"
        | "Console.println"
        | "Console.eprint"
        | "Console.eprintln"
        | "sys_write_stdout"
        | "sys_write_stderr"
        | "sys_read_file"
        | "sys_fs_read_bytes"
        | "sys_fs_read_file_bytes"
        | "sys_fs_stat"
        | "sys_fs_exists"
        | "sys_fs_is_dir"
        | "sys_fs_is_file"
        | "sys_fs_file_size"
        | "sys_fs_mtime_ms"
        | "sys_fs_mkdir"
        | "sys_fs_mkdir_all"
        | "sys_fs_remove"
        | "sys_fs_remove_file"
        | "sys_fs_remove_dir_all"
        | "sys_fs_read_dir"
        | "sys_exec"
        | "sys_exec_stderr"
        | "sys_env"
        | "net_tcp_listen"
        | "net_tcp_connect"
        | "net_tcp_connect_nb"
        | "net_udp_bind"
        | "net_dns_lookup"
        | "net_dns_async_start"
        | "net_unix_listen"
        | "net_unix_connect"
        | "tg_host_unsupported"
        | "simd_u8x16_load_bytes"
        | "simd_f32x4_load"
        | "simd_f64x4_load"
        | "simd_f32x8_load"
        | "mutex_get"
        | "mutex_set"
        | "mutex_lock"
        | "mutex_unlock"
        | "taut_mutex_get"
        | "taut_mutex_set"
        | "atomic_load"
        | "atomic_store"
        | "atomic_add"
        | "atomic_sub"
        | "atomic_cas"
        | "atomic_cas_val"
        | "atomic_xchg"
        | "atomic_swap"
        | "atomic_fetch_add"
        | "atomic_fetch_sub"
        | "taut_atomic_load"
        | "taut_atomic_store"
        | "taut_atomic_add"
        | "taut_atomic_cas"
        | "taut_atomic_fetch_add"
        | "taut_atomic_fetch_sub"
        | "taut_atomic_swap"
        | "chan_send"
        | "chan_try_send"
        | "chan_recv"
        | "chan_try_recv"
        | "chan_close"
        | "chan_is_closed"
        | "chan_len"
        | "weak_new"
        | "weak_upgrade"
        | "weak_is_alive"
        | "taut_weak_new"
        | "taut_weak_upgrade"
        | "taut_weak_is_alive"
        | "__call_closure"
        | "__cell_get"
        | "cell_get"
        | "thread_spawn"
        | "taut_thread_spawn"
        | "blocking_spawn"
        | "taut_blocking_spawn_closure"
        | "__mir_format_str" => arg_idx == 0,
        _ => false,
    }
}

/// True if builtin container method `method` (when no user `FnSig` exists) borrows parameter
/// `arg_idx` read-only without consuming or escaping it (`arg_idx == 0` is the receiver,
/// `arg_idx == 1 + i` is `args[i]`).
pub(crate) fn builtin_method_arg_is_non_escaping_ro(method: &str, arg_idx: usize) -> bool {
    if is_readonly_method_name(method) {
        return true;
    }
    match method {
        "to_bytes" | "to_text" | "to_hex" | "trim" | "to_lower" | "to_upper" | "slice"
        | "copy_slice" | "clone" | "as_cstr_ptr" => arg_idx == 0,
        "split" => arg_idx <= 1,
        "replace_all" => arg_idx <= 2,
        "append" | "append_range" | "push_text" | "write_text" | "extend" => arg_idx == 1,
        _ => false,
    }
}
