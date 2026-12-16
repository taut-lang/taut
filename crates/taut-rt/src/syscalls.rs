//! Minimal Taut Core Byte, Buffer & OS/HTTP Syscall FFI Bindings.
//!
//! 100% single-source C11 runtime living in `crates/taut-rt-src/c/`:
//! - `taut_portable_core.c`: Text, Float64 & O(n) TautBuf
//! - `taut_os.c`: Cross-OS I/O, filesystem & process syscalls
//! - `taut_http.c`: Cross-OS HTTP/SSE line-stream transport (shared bit-for-bit with LLVM AOT)
//!
//! Zero Rust runtime logic duplication lives here.

// =========================================================================
// 1. Unified Portable Core (Text, Float64 & O(n) TautBuf)
// =========================================================================

unsafe extern "C" {
    pub safe fn taut_buf_new() -> i64;
    pub safe fn taut_buf_push_str(handle: i64, s: i64) -> i64;
    pub safe fn taut_buf_push_slice(handle: i64, s: i64, start: i64, end: i64) -> i64;
    pub safe fn taut_buf_push_bytes_range(handle: i64, bytes_obj: i64, start: i64, end: i64) -> i64;
    pub safe fn taut_buf_push_byte(handle: i64, b: i64) -> i64;
    pub safe fn taut_buf_push_int(handle: i64, v: i64) -> i64;
    pub safe fn taut_buf_finish(handle: i64) -> i64;

    pub safe fn taut_byte_at(s: i64, idx: i64) -> i64;
    pub safe fn taut_str_slice(s: i64, start: i64, end: i64) -> i64;
    pub safe fn taut_byte_to_text(b: i64) -> i64;
    pub safe fn taut_str_concat(a: i64, b: i64) -> i64;
    pub safe fn taut_int_to_float(v: i64) -> i64;
    pub safe fn taut_float_to_int(bits: i64) -> i64;
    pub safe fn taut_int_to_text(v: i64) -> i64;
    pub safe fn taut_float_to_text(bits: i64) -> i64;
    pub safe fn taut_float_fmt_fixed(bits: i64, prec: i64) -> i64;
    pub safe fn taut_int_fmt_radix(v: i64, radix: i64, uppercase: i64, min_width: i64) -> i64;
    pub safe fn taut_parse_float(s: i64) -> i64;
    pub safe fn taut_float_is_nan(bits: i64) -> i64;
    pub safe fn taut_float_is_finite(bits: i64) -> i64;
    pub safe fn taut_float_bits(bits: i64) -> i64;
}

// =========================================================================
// 2. Unified Cross-OS I/O, Filesystem & Process Syscalls (`taut_os.c`)
// =========================================================================

unsafe extern "C" {
    pub safe fn taut_sys_write_stdout(s: i64) -> i64;
    pub safe fn taut_sys_write_stderr(s: i64) -> i64;
    pub safe fn taut_sys_set_env(key: i64, val: i64) -> i64;
    pub safe fn taut_sys_read_line() -> i64;
    pub safe fn taut_sys_is_eof() -> i64;
    pub safe fn taut_sys_env(key: i64) -> i64;
    pub safe fn taut_sys_cwd() -> i64;
    pub safe fn taut_sys_args() -> i64;
    pub safe fn taut_sys_random_bytes(n: i64) -> i64;
    pub safe fn taut_ct_barrier_int(x: i64) -> i64;
    pub safe fn taut_sys_install_shutdown_signals() -> i64;
    pub safe fn taut_sys_shutdown_requested() -> i64;
    pub safe fn taut_sys_reset_shutdown_flag() -> i64;
    pub fn taut_rt_set_args(argc: std::ffi::c_int, argv: *mut *mut std::ffi::c_char);
    pub safe fn taut_sys_read_file(path: i64) -> i64;
    pub safe fn taut_sys_file_ok() -> i64;
    pub safe fn taut_sys_write_file(path: i64, content: i64) -> i64;
    pub safe fn taut_sys_exec(cmd: i64) -> i64;
    pub safe fn taut_sys_exec_exit_code() -> i64;
    pub safe fn taut_sys_exec_stderr() -> i64;
    pub safe fn taut_sys_exec_args(prog: i64, args_list: i64) -> i64;
    pub safe fn taut_sys_fs_open(path: i64, mode: i64) -> i64;
    pub safe fn taut_sys_fs_read_bytes(fd: i64, max_bytes: i64) -> i64;
    pub safe fn taut_sys_fs_write_bytes(fd: i64, data_obj: i64) -> i64;
    pub safe fn taut_sys_fs_read_ptr(fd: i64, dst_ptr: *mut u8, max_bytes: i64) -> i64;
    pub safe fn taut_sys_fs_write_ptr(fd: i64, src_ptr: *const u8, len: i64) -> i64;
    pub safe fn taut_sys_fs_seek(fd: i64, offset: i64, whence: i64) -> i64;
    pub safe fn taut_sys_fs_flush(fd: i64) -> i64;
    pub safe fn taut_sys_fs_close(fd: i64) -> i64;
    pub safe fn taut_sys_fs_read_file_bytes(path: i64) -> i64;
    pub safe fn taut_sys_fs_write_file_bytes(path: i64, data_obj: i64) -> i64;
    pub safe fn taut_sys_fs_exists(path: i64) -> i64;
    pub safe fn taut_sys_fs_is_dir(path: i64) -> i64;
    pub safe fn taut_sys_fs_is_file(path: i64) -> i64;
    pub safe fn taut_sys_fs_file_size(path: i64) -> i64;
    pub safe fn taut_sys_fs_mtime_ms(path: i64) -> i64;
    pub safe fn taut_sys_fs_mkdir_all(path: i64) -> i64;
    pub safe fn taut_sys_fs_remove_file(path: i64) -> i64;
    pub safe fn taut_sys_fs_remove_dir_all(path: i64) -> i64;
    pub safe fn taut_sys_fs_rename(src: i64, dst: i64) -> i64;
    pub safe fn taut_sys_fs_read_dir(path: i64) -> i64;
    pub safe fn taut_sys_fs_last_errno() -> i64;
    pub safe fn taut_sys_fs_errno_kind(err: i64) -> i64;
    pub safe fn taut_sys_fs_openat(dir_fd: i64, path: i64, flags: i64, mode: i64) -> i64;
    pub safe fn taut_sys_fs_close_fd(fd: i64) -> i64;
    pub safe fn taut_sys_fs_read_fd(fd: i64, max_bytes: i64) -> i64;
    pub safe fn taut_sys_fs_write_fd(fd: i64, data_obj: i64) -> i64;
    pub safe fn taut_sys_fs_lseek_fd(fd: i64, offset: i64, whence: i64) -> i64;
    pub safe fn taut_sys_fs_fstatat_raw(dir_fd: i64, path: i64, flags: i64) -> i64;
    pub safe fn taut_sys_fs_fstat_raw(fd: i64) -> i64;
    pub safe fn taut_sys_fs_symlinkat(target: i64, dir_fd: i64, linkpath: i64) -> i64;
    pub safe fn taut_sys_fs_readlinkat(dir_fd: i64, path: i64) -> i64;
    pub safe fn taut_sys_fs_linkat(old_dir_fd: i64, old_path: i64, new_dir_fd: i64, new_path: i64, flags: i64) -> i64;
    pub safe fn taut_sys_fs_unlinkat(dir_fd: i64, path: i64, flags: i64) -> i64;
    pub safe fn taut_sys_fs_mkdirat(dir_fd: i64, path: i64, mode: i64) -> i64;
    pub safe fn taut_sys_fs_renameat(old_dir_fd: i64, old_path: i64, new_dir_fd: i64, new_path: i64) -> i64;
    pub safe fn taut_sys_fs_utimensat(dir_fd: i64, path: i64, atime_ns: i64, mtime_ns: i64, flags: i64) -> i64;
    pub safe fn taut_sys_fs_ftruncate(fd: i64, size: i64) -> i64;
    pub safe fn taut_sys_fs_readdir_fd(dir_fd: i64) -> i64;
}

// =========================================================================
// 3. Unified Cross-OS HTTP/SSE Line-Stream Transport (`taut_http.c`)
// =========================================================================

unsafe extern "C" {
    pub safe fn taut_sys_http_open(method: i64, url: i64, headers: i64, body: i64) -> i64;
    pub safe fn taut_sys_http_sse_open(url: i64, bearer: i64, body: i64) -> i64;
    pub safe fn taut_sys_http_sse_next_line(handle: i64) -> i64;
    pub safe fn taut_sys_http_sse_eof(handle: i64) -> i64;
    pub safe fn taut_sys_http_sse_error(handle: i64) -> i64;
    pub safe fn taut_sys_http_sse_close(handle: i64) -> i64;
}
