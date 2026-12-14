//! Zero-dependency Systems Programming Runtime Host Adapter (S1 + S2 + S3):
//! - Dynamic `dlsym` lookup for Cranelift JIT `extern "C"` interop
//! - `ActiveJitGuard` + C11 JIT context propagation hooks (`taut_jit_{capture,enter,leave,drop}_ctx`)
//! - Thin `extern "C"` bindings to the single-source C11 runtime in `crates/taut-rt-src/c/`:
//!   - `taut_portable_core.c` (Bitops, Float32, Bytes, BytesSlice, CStruct, GPU stubs)
//!   - `taut_systems_core.c` (raw heap ops, CStr import, libm math)
//!   - `taut_net.c` (cross-OS TCP/UDP/Unix sockets, kqueue/epoll/WSAPoll reactor, clocks)
//!   - `taut_sync.c` (cross-OS threads, atomics, Mutex, MPMC Channel, select, M:N scheduler)
//!   - `taut_simd_rt.c` (volatile memory ops, IEEE-754 Float16/BFloat16, 50 SIMD vector ops)

#[cfg(unix)]
use std::collections::BTreeMap;
#[cfg(unix)]
use std::ffi::{CString, c_char, c_void};
#[cfg(unix)]
use std::sync::{Mutex, OnceLock};

pub use crate::perceus::{
    taut_cow_count, taut_cow_record_abi, taut_no_cow_enter, taut_no_cow_exit,
    taut_rc_freeze_immortal, taut_rc_immortal_count, taut_rc_is_immortal, taut_rc_take_slot,
    taut_reset_cow_count,
};

// =========================================================================
// 0. Dynamic C Symbol Lookup (for Cranelift JIT `extern "C"` interop)
// =========================================================================

#[cfg(unix)]
unsafe extern "C" {
    fn dlopen(filename: *const c_char, flags: std::ffi::c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

#[cfg(unix)]
static DLOPEN_CACHE: OnceLock<Mutex<BTreeMap<String, usize>>> = OnceLock::new();

#[cfg(unix)]
fn dlopen_cached(lib_name: &str) -> Option<*mut c_void> {
    let cache = DLOPEN_CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(&addr) = guard.get(lib_name) {
            return if addr == 0 { None } else { Some(addr as *mut c_void) };
        }
    }
    let mut candidates: Vec<String> = Vec::new();
    if lib_name.contains('/') || lib_name.contains(".so") || lib_name.contains(".dylib") {
        candidates.push(lib_name.to_string());
    } else {
        #[cfg(target_os = "macos")]
        {
            candidates.push(format!("lib{}.dylib", lib_name));
            candidates.push(format!("/usr/lib/lib{}.dylib", lib_name));
            candidates.push(format!("/opt/homebrew/lib/lib{}.dylib", lib_name));
            candidates.push(format!("/usr/local/lib/lib{}.dylib", lib_name));
        }
        #[cfg(not(target_os = "macos"))]
        {
            candidates.push(format!("lib{}.so", lib_name));
            candidates.push(format!("lib{}.so.0", lib_name));
            candidates.push(format!("lib{}.so.1", lib_name));
            candidates.push(format!("lib{}.so.3", lib_name));
            candidates.push(format!("lib{}.so.4", lib_name));
            candidates.push(format!("lib{}.so.1.1", lib_name));
            candidates.push(format!("lib{}.so.6", lib_name));
        }
    }
    // RTLD_LAZY = 1 on both Linux and macOS; RTLD_LOCAL = 0 on Linux, 4 on macOS.
    #[cfg(target_os = "macos")]
    let flags: std::ffi::c_int = 0x1 | 0x4;
    #[cfg(not(target_os = "macos"))]
    let flags: std::ffi::c_int = 0x1;

    let mut opened: *mut c_void = std::ptr::null_mut();
    for cand in &candidates {
        if let Ok(cpath) = CString::new(cand.as_str()) {
            let h = unsafe { dlopen(cpath.as_ptr(), flags) };
            if !h.is_null() {
                opened = h;
                break;
            }
        }
    }
    if let Ok(mut guard) = cache.lock() {
        guard.insert(lib_name.to_string(), opened as usize);
    }
    if opened.is_null() {
        None
    } else {
        Some(opened)
    }
}

/// Resolve a C ABI symbol from the current process / loaded dynamic libraries (libc, libm, etc.).
pub fn lookup_c_symbol(name: &str) -> Option<*const u8> {
    lookup_c_symbol_with_lib(name, None)
}

/// Resolve a C ABI symbol, lazily `dlopen`-ing `@ffi.link("<lib>")` shared libraries when the symbol
/// is not already linked into the host executable (e.g. `libsqlite3.so.0` on Linux CI).
pub fn lookup_c_symbol_with_lib(name: &str, link_lib: Option<&str>) -> Option<*const u8> {
    #[cfg(unix)]
    {
        let cstr = CString::new(name).ok()?;
        #[cfg(target_os = "macos")]
        let rtld_default = (-2isize) as *mut c_void;
        #[cfg(not(target_os = "macos"))]
        let rtld_default = std::ptr::null_mut();
        let ptr = unsafe { dlsym(rtld_default, cstr.as_ptr()) };
        if !ptr.is_null() {
            return Some(ptr as *const u8);
        }
        let inferred = if link_lib.is_none() && name.starts_with("sqlite3_") {
            Some("sqlite3")
        } else {
            link_lib
        };
        if let Some(lib) = inferred {
            if let Some(handle) = dlopen_cached(lib) {
                let p2 = unsafe { dlsym(handle, cstr.as_ptr()) };
                if !p2.is_null() {
                    return Some(p2 as *const u8);
                }
            }
        }
        None
    }
    #[cfg(not(unix))]
    {
        let _ = (name, link_lib);
        None
    }
}

// =========================================================================
// 1. JIT Executable Arena Lifetime & Context Propagation Hooks
//    Invoked by `crates/taut-rt-src/c/taut_sync.c` under `-DTAUT_JIT_RUNTIME`.
// =========================================================================

type JitOwnerToken = std::sync::Arc<dyn std::any::Any + Send + Sync>;

thread_local! {
    static ACTIVE_JIT_OWNER: std::cell::RefCell<Option<JitOwnerToken>> =
        const { std::cell::RefCell::new(None) };
}

/// RAII guard binding the currently executing Cranelift JIT module's lifetime token
/// to the active thread so any background thread or M:N scheduler task spawned while
/// JIT code is running retains the module's executable arena until the task exits.
///
/// `!Send` and `!Sync` so the guard cannot be moved to another thread (dropping it
/// MUST restore the originating thread's TLS slot):
///
/// ```compile_fail
/// fn assert_send<T: Send>() {}
/// assert_send::<taut_rt::systems::ActiveJitGuard>();
/// ```
pub struct ActiveJitGuard {
    prev: Option<JitOwnerToken>,
    _not_send_sync: std::marker::PhantomData<*const ()>,
}

impl Drop for ActiveJitGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        ACTIVE_JIT_OWNER.with(|slot| {
            *slot.borrow_mut() = prev;
        });
    }
}

pub fn enter_jit_owner(owner: JitOwnerToken) -> ActiveJitGuard {
    let prev = ACTIVE_JIT_OWNER.with(|slot| slot.borrow_mut().replace(owner));
    ActiveJitGuard {
        prev,
        _not_send_sync: std::marker::PhantomData,
    }
}

fn current_jit_owner() -> Option<JitOwnerToken> {
    ACTIVE_JIT_OWNER.with(|slot| slot.borrow().clone())
}

struct JitThreadCtx {
    owner: Option<JitOwnerToken>,
    exec: Option<crate::perceus::JitExecToken>,
}

struct JitActiveGuards {
    _exec_guard: Option<crate::perceus::ActiveJitExecGuard>,
    _owner_guard: Option<ActiveJitGuard>,
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_jit_capture_ctx() -> *mut std::ffi::c_void {
    let owner = current_jit_owner();
    let exec = crate::perceus::current_jit_exec();
    if owner.is_none() && exec.is_none() {
        return std::ptr::null_mut();
    }
    Box::into_raw(Box::new(JitThreadCtx { owner, exec })) as *mut std::ffi::c_void
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_jit_enter_ctx(ctx: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    if ctx.is_null() {
        return std::ptr::null_mut();
    }
    let boxed = unsafe { Box::from_raw(ctx as *mut JitThreadCtx) };
    let owner_guard = boxed.owner.map(enter_jit_owner);
    let exec_guard = boxed.exec.map(crate::perceus::enter_jit_exec);
    Box::into_raw(Box::new(JitActiveGuards {
        _exec_guard: exec_guard,
        _owner_guard: owner_guard,
    })) as *mut std::ffi::c_void
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_jit_leave_ctx(guard: *mut std::ffi::c_void) {
    if !guard.is_null() {
        unsafe {
            drop(Box::from_raw(guard as *mut JitActiveGuards));
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_jit_drop_ctx(ctx: *mut std::ffi::c_void) {
    if !ctx.is_null() {
        unsafe {
            drop(Box::from_raw(ctx as *mut JitThreadCtx));
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_overflow_trap(line: i64) {
    crate::perceus::taut_rt_overflow_trap(line);
}

// =========================================================================
// 2. Single-Source C11 Runtime FFI Declarations (`crates/taut-rt-src/c/`)
// =========================================================================

unsafe extern "C" {
    // Portable Core (`taut_portable_core.c`)
    pub safe fn taut_clz(x: i64) -> i64;
    pub safe fn taut_ctz(x: i64) -> i64;
    pub safe fn taut_popcnt(x: i64) -> i64;
    pub safe fn taut_bswap16(x: i64) -> i64;
    pub safe fn taut_bswap32(x: i64) -> i64;
    pub safe fn taut_bswap64(x: i64) -> i64;
    pub safe fn taut_rotl64(x: i64, n: i64) -> i64;
    pub safe fn taut_rotr64(x: i64, n: i64) -> i64;
    pub safe fn taut_f32_to_text(bits: i64) -> i64;
    pub safe fn taut_parse_f32(s: i64) -> i64;

    pub safe fn taut_bytes_new(cap_bytes: i64) -> i64;
    pub safe fn taut_bytes_filled(len_bytes: i64, fill_byte: i64) -> i64;
    pub safe fn taut_bytes_len(b: i64) -> i64;
    pub safe fn taut_bytes_get(b: i64, idx: i64) -> i64;
    pub safe fn taut_bytes_set(b: i64, idx: i64, byte_val: i64) -> i64;
    pub safe fn taut_bytes_push(b: i64, byte_val: i64) -> i64;
    pub safe fn taut_bytes_read_u16_le(b: i64, off: i64) -> i64;
    pub safe fn taut_bytes_read_u16_be(b: i64, off: i64) -> i64;
    pub safe fn taut_bytes_read_u32_le(b: i64, off: i64) -> i64;
    pub safe fn taut_bytes_read_u32_be(b: i64, off: i64) -> i64;
    pub safe fn taut_bytes_read_u64_le(b: i64, off: i64) -> i64;
    pub safe fn taut_bytes_read_u64_be(b: i64, off: i64) -> i64;
    pub safe fn taut_bytes_write_u16_le(b: i64, off: i64, val: i64) -> i64;
    pub safe fn taut_bytes_write_u16_be(b: i64, off: i64, val: i64) -> i64;
    pub safe fn taut_bytes_write_u32_le(b: i64, off: i64, val: i64) -> i64;
    pub safe fn taut_bytes_write_u32_be(b: i64, off: i64, val: i64) -> i64;
    pub safe fn taut_bytes_write_u64_le(b: i64, off: i64, val: i64) -> i64;
    pub safe fn taut_bytes_write_u64_be(b: i64, off: i64, val: i64) -> i64;
    pub safe fn taut_bytes_push_u16_le(b: i64, val: i64) -> i64;
    pub safe fn taut_bytes_push_u16_be(b: i64, val: i64) -> i64;
    pub safe fn taut_bytes_push_u32_le(b: i64, val: i64) -> i64;
    pub safe fn taut_bytes_push_u32_be(b: i64, val: i64) -> i64;
    pub safe fn taut_bytes_push_u64_le(b: i64, val: i64) -> i64;
    pub safe fn taut_bytes_push_u64_be(b: i64, val: i64) -> i64;
    pub safe fn taut_bytes_slice(owner: i64, start: i64, end: i64) -> i64;
    pub safe fn taut_slice_len(sl: i64) -> i64;
    pub safe fn taut_slice_get(sl: i64, idx: i64) -> i64;
    pub safe fn taut_bytes_to_text(b: i64) -> i64;
    pub safe fn taut_bytes_slice_to_text(b: i64, start: i64, end: i64) -> i64;
    pub safe fn taut_bytes_eq_range(a: i64, a_off: i64, b: i64, b_off: i64, n: i64) -> i64;
    pub safe fn taut_bytes_eq_text_range(b: i64, off: i64, n: i64, s: i64) -> i64;
    pub safe fn taut_bytes_copy_range(dst: i64, dst_off: i64, src: i64, src_off: i64, n: i64) -> i64;
    pub safe fn taut_bytes_append(b: i64, other: i64) -> i64;
    pub safe fn taut_bytes_push_text(b: i64, s: i64) -> i64;
    pub safe fn taut_bytes_append_range(dst: i64, src: i64, start: i64, count: i64) -> i64;
    pub safe fn taut_bytes_clear(b: i64) -> i64;
    pub safe fn taut_text_to_bytes(s: i64) -> i64;
    pub safe fn taut_bytes_ptr(b: i64) -> i64;
    pub safe fn taut_list_data_ptr(xs: i64) -> i64;
    pub safe fn taut_list_elem_stride(xs: i64) -> i64;
    pub safe fn taut_text_cstr_ptr(s: i64) -> i64;
    pub safe fn taut_cstruct_alloc(byte_size: i64) -> i64;
    pub safe fn taut_cstruct_alloc_aligned(byte_size: i64, align: i64) -> i64;
    pub safe fn taut_cstruct_data_ptr(obj: i64) -> i64;

    pub safe fn taut_gpu_gid_x() -> i64;
    pub safe fn taut_gpu_gid_y() -> i64;
    pub safe fn taut_gpu_gid_z() -> i64;
    pub safe fn taut_gpu_lid_x() -> i64;
    pub safe fn taut_gpu_lid_y() -> i64;
    pub safe fn taut_gpu_lid_z() -> i64;
    pub safe fn taut_gpu_wgid_x() -> i64;
    pub safe fn taut_gpu_wgid_y() -> i64;
    pub safe fn taut_gpu_wgid_z() -> i64;
    pub safe fn taut_gpu_lane_id() -> i64;
    pub safe fn taut_gpu_sg_id() -> i64;
    pub safe fn taut_gpu_simd_sum(bits: i64) -> i64;
    pub safe fn taut_gpu_simd_max(bits: i64) -> i64;
    pub safe fn taut_gpu_mma_zero(slot: i64) -> i64;
    pub safe fn taut_gpu_mma_load_a(r: i64, b: i64, o: i64, st: i64, tr: i64) -> i64;
    pub safe fn taut_gpu_mma_load_b(r: i64, b: i64, o: i64, st: i64, tr: i64) -> i64;
    pub safe fn taut_gpu_mma_load_c(c: i64, b: i64, o: i64, st: i64) -> i64;
    pub safe fn taut_gpu_mma_mad(c: i64, a: i64, b: i64) -> i64;
    pub safe fn taut_gpu_mma_store_sh(c: i64, b: i64, o: i64, st: i64) -> i64;
    pub safe fn taut_gpu_simd_barrier() -> i64;
    pub safe fn taut_gpu_barrier() -> i64;
    pub safe fn taut_gpu_shared_f32(n: i64) -> i64;
    pub safe fn taut_gpu_shared_f16(n: i64) -> i64;
    pub safe fn taut_gpu_shared_i32(n: i64) -> i64;
    pub safe fn taut_gpu_shared_u32(n: i64) -> i64;
    pub safe fn taut_gpu_target_has_subgroups() -> i64;
    pub safe fn taut_gpu_target_has_f16() -> i64;
    pub safe fn taut_gpu_target_is_wgsl() -> i64;
    pub safe fn taut_gpu_u16_bits_to_f16(u: i64) -> i64;
    pub safe fn taut_gpu_u16_bits_to_f32(u: i64) -> i64;
    pub safe fn taut_gpu_u8_to_i8_f32(b: i64) -> i64;
    pub safe fn taut_gpu_fma(a: i64, b: i64, c: i64) -> i64;

    // Host Systems Core (`taut_systems_core.c`)
    pub safe fn taut_gpu_exp(bits: i64) -> i64;
    pub safe fn taut_gpu_sqrt(bits: i64) -> i64;
    pub safe fn taut_gpu_rsqrt(bits: i64) -> i64;
    pub safe fn taut_gpu_cos(bits: i64) -> i64;
    pub safe fn taut_gpu_sin(bits: i64) -> i64;
    pub safe fn taut_gpu_pow(a_bits: i64, b_bits: i64) -> i64;
    pub safe fn taut_gpu_tanh(bits: i64) -> i64;
    pub safe fn taut_math_sqrt(bits: i64) -> i64;
    pub safe fn taut_math_exp(bits: i64) -> i64;
    pub safe fn taut_math_log(bits: i64) -> i64;
    pub safe fn taut_math_sin(bits: i64) -> i64;
    pub safe fn taut_math_cos(bits: i64) -> i64;
    pub safe fn taut_math_tanh(bits: i64) -> i64;
    pub safe fn taut_math_pow(a_bits: i64, b_bits: i64) -> i64;
    pub safe fn taut_math_fma(a_bits: i64, b_bits: i64, c_bits: i64) -> i64;
    pub safe fn taut_cstr_to_text(ptr: i64) -> i64;
    pub safe fn taut_raw_alloc(byte_size: i64) -> i64;
    pub safe fn taut_raw_free(ptr: i64, byte_size: i64) -> i64;
    pub safe fn taut_raw_memcpy(dst: i64, src: i64, n: i64) -> i64;
    pub safe fn taut_raw_memset(dst: i64, val: i64, n: i64) -> i64;
    pub safe fn taut_raw_memcmp(a: i64, b: i64, n: i64) -> i64;

    // Sync, Threads, Atomics, Mutex, Channel & M:N Work-Stealing Scheduler (`taut_sync.c`)
    pub safe fn taut_thread_spawn(closure_ptr: i64) -> i64;
    pub safe fn taut_thread_join(handle: i64) -> i64;
    pub safe fn taut_thread_sleep_ms(ms: i64) -> i64;
    pub safe fn taut_thread_hw_concurrency() -> i64;
    pub safe fn taut_sched_spawn_owned(closure_ptr: i64) -> i64;
    pub safe fn taut_sched_spawn(closure_ptr: i64) -> i64;
    pub safe fn taut_sched_join(handle: i64) -> i64;
    pub safe fn taut_sched_yield() -> i64;
    pub safe fn taut_sched_workers() -> i64;
    pub safe fn taut_sched_preemptions() -> i64;
    pub safe fn taut_sched_steals() -> i64;
    pub safe fn taut_sched_tasks_completed() -> i64;
    pub safe fn taut_sched_spawn_async(frame_ptr: i64) -> i64;
    pub safe fn taut_sched_detaches() -> i64;
    pub safe fn taut_sched_should_preempt() -> i64;
    pub safe fn taut_async_should_preempt() -> i64;
    pub static taut_preempt_flag: std::sync::atomic::AtomicU32;
    pub safe fn taut_sched_enter_blocking_ret() -> i64;
    pub safe fn taut_sched_exit_blocking_ret() -> i64;
    pub safe fn taut_blocking_spawn_closure(closure_ptr: i64) -> i64;
    pub safe fn taut_sched_blocking_is_done(req_ptr: i64) -> i64;
    pub safe fn taut_sched_blocking_take(req_ptr: i64) -> i64;
    pub safe fn taut_atomic_new(init_val: i64) -> i64;
    pub safe fn taut_atomic_load(a: i64, ord: i64) -> i64;
    pub safe fn taut_atomic_store(a: i64, val: i64, ord: i64) -> i64;
    pub safe fn taut_atomic_fetch_add(a: i64, delta: i64, ord: i64) -> i64;
    pub safe fn taut_atomic_fetch_sub(a: i64, delta: i64, ord: i64) -> i64;
    pub safe fn taut_atomic_cas(a: i64, expected: i64, desired: i64, ord: i64) -> i64;
    pub safe fn taut_atomic_swap(a: i64, val: i64, ord: i64) -> i64;
    pub safe fn taut_mutex_new(init_val: i64, elem_is_rc: i64) -> i64;
    pub safe fn taut_mutex_lock(m: i64) -> i64;
    pub safe fn taut_mutex_unlock(m: i64) -> i64;
    pub safe fn taut_mutex_get(m: i64) -> i64;
    pub safe fn taut_mutex_set(m: i64, val: i64) -> i64;
    pub safe fn taut_chan_new(elem_is_rc: i64) -> i64;
    pub safe fn taut_chan_bounded(cap: i64, elem_is_rc: i64) -> i64;
    pub safe fn taut_chan_send(ch: i64, val: i64) -> i64;
    pub safe fn taut_chan_try_send(ch: i64, val: i64) -> i64;
    pub safe fn taut_chan_recv(ch: i64) -> i64;
    pub safe fn taut_chan_try_recv(ch: i64) -> i64;
    pub safe fn taut_chan_close(ch: i64) -> i64;
    pub safe fn taut_condvar_new() -> i64;
    pub safe fn taut_condvar_free(handle: i64) -> i64;
    pub safe fn taut_condvar_wait(handle: i64, mutex_obj: i64) -> i64;
    pub safe fn taut_condvar_wait_timeout_ns(handle: i64, mutex_obj: i64, timeout_ns: i64) -> i64;
    pub safe fn taut_condvar_notify_one(handle: i64) -> i64;
    pub safe fn taut_condvar_notify_all(handle: i64) -> i64;
    pub safe fn taut_atomic_wait32(addr: i64, expected: i64, timeout_ns: i64) -> i64;
    pub safe fn taut_atomic_wait64(addr: i64, expected: i64, timeout_ns: i64) -> i64;
    pub safe fn taut_atomic_notify(addr: i64, max_count: i64) -> i64;
    pub safe fn taut_atomic_mem_load(addr: i64, width: i64) -> i64;
    pub safe fn taut_atomic_mem_store(addr: i64, width: i64, val: i64) -> i64;
    pub safe fn taut_atomic_mem_rmw(addr: i64, width: i64, op: i64, rhs: i64) -> i64;
    pub safe fn taut_atomic_mem_cas(addr: i64, width: i64, expected: i64, desired: i64) -> i64;
    pub safe fn taut_atomic_mem_fence(ord: i64) -> i64;

    // Cross-OS Non-Blocking Sockets, Event Reactor & Clocks (`taut_net.c`)
    pub safe fn taut_net_tcp_listen(addr_text: i64) -> i64;
    pub safe fn taut_net_tcp_local_port(handle: i64) -> i64;
    pub safe fn taut_net_tcp_accept(listener_handle: i64) -> i64;
    pub safe fn taut_net_tcp_connect(addr_text: i64) -> i64;
    pub safe fn taut_net_set_nonblocking(handle: i64, nonblocking: i64) -> i64;
    pub safe fn taut_net_set_timeout(handle: i64, recv_ms: i64, send_ms: i64) -> i64;
    pub safe fn taut_net_set_reuseport(handle: i64, on: i64) -> i64;
    pub safe fn taut_net_ignore_sigpipe() -> i64;
    pub safe fn taut_net_poll_readable(handle: i64, timeout_ms: i64) -> i64;
    pub safe fn taut_net_tcp_connect_timeout(host_ptr: *const u8, host_len: i64, port: i64, timeout_ms: i64) -> i64;
    pub safe fn taut_net_set_nodelay(handle: i64, nodelay: i64) -> i64;
    pub safe fn taut_net_last_would_block() -> i64;
    pub safe fn taut_net_has_reuseport_lb() -> i64;
    pub safe fn taut_net_read(stream_handle: i64, max_bytes: i64) -> i64;
    pub safe fn taut_net_read_text(stream_handle: i64, max_bytes: i64) -> i64;
    pub safe fn taut_net_write(stream_handle: i64, bytes_obj: i64) -> i64;
    pub safe fn taut_net_write_text(stream_handle: i64, text_obj: i64) -> i64;
    pub safe fn taut_net_read_ptr(stream_handle: i64, dst_ptr: *mut u8, max_bytes: i64) -> i64;
    pub safe fn taut_net_write_ptr(stream_handle: i64, src_ptr: *const u8, len: i64) -> i64;
    pub safe fn taut_net_close(handle: i64) -> i64;
    pub safe fn taut_net_udp_bind(addr_text: i64) -> i64;
    pub safe fn taut_net_udp_local_port(handle: i64) -> i64;
    pub safe fn taut_net_udp_send_to(handle: i64, bytes_obj: i64, addr_text: i64) -> i64;
    pub safe fn taut_net_udp_recv_from(handle: i64, max_bytes: i64) -> i64;
    pub safe fn taut_net_udp_last_peer() -> i64;
    pub safe fn taut_net_dns_lookup(host_text: i64) -> i64;
    pub safe fn taut_net_dns_async_start(host_text: i64) -> i64;
    pub safe fn taut_net_dns_async_take(req_ptr: i64) -> i64;
    pub safe fn taut_net_tcp_connect_nb(ip_text: i64, port: i64) -> i64;
    pub safe fn taut_net_socket_error(fd: i64) -> i64;
    pub safe fn taut_net_unix_listen(path_text: i64) -> i64;
    pub safe fn taut_net_unix_accept(listener_handle: i64) -> i64;
    pub safe fn taut_net_unix_connect(path_text: i64) -> i64;
    pub safe fn taut_time_now_ns() -> i64;
    pub safe fn taut_time_now_ms() -> i64;
    pub safe fn taut_time_unix_secs() -> i64;
    pub safe fn taut_time_local_offset_secs() -> i64;
    pub safe fn taut_reactor_new() -> i64;
    pub safe fn taut_reactor_add(rfd: i64, handle: i64, mask: i64, token: i64) -> i64;
    pub safe fn taut_reactor_del(rfd: i64, handle: i64) -> i64;
    pub safe fn taut_reactor_wait(rfd: i64, timeout_ms: i64, max_events: i64) -> i64;
    pub safe fn taut_reactor_close(rfd: i64) -> i64;

    // Volatile Memory, IEEE-754 Float16/BFloat16 & SIMD Vector Primitives (`taut_simd_rt.c`)
    pub safe fn taut_volatile_read(ptr: i64, width_signed: i64) -> i64;
    pub safe fn taut_volatile_write(ptr: i64, val: i64, width: i64) -> i64;
    pub safe fn taut_raw_atomic_load(ptr: i64, ord: i64) -> i64;
    pub safe fn taut_raw_atomic_store(ptr: i64, val: i64, ord: i64) -> i64;
    pub safe fn taut_raw_atomic_xchg(ptr: i64, val: i64, ord: i64) -> i64;
    pub safe fn taut_raw_atomic_fetch_add(ptr: i64, delta: i64, ord: i64) -> i64;
    pub safe fn taut_raw_atomic_fetch_sub(ptr: i64, delta: i64, ord: i64) -> i64;
    pub safe fn taut_raw_atomic_cas(ptr: i64, expected: i64, desired: i64, s_ord: i64, f_ord: i64) -> i64;
    pub safe fn taut_raw_atomic_cas_val(ptr: i64, expected: i64, desired: i64, s_ord: i64, f_ord: i64) -> i64;
    pub safe fn taut_raw_atomic_fence(ord: i64) -> i64;
    pub safe fn taut_jit_tls_slot_addr(slot_and_gen: i64, init_val: i64) -> i64;
    pub safe fn taut_f64_to_f16(bits: i64) -> i64;
    pub safe fn taut_f16_to_f64(bits: i64) -> i64;
    pub safe fn taut_f64_to_bf16(bits: i64) -> i64;
    pub safe fn taut_bf16_to_f64(bits: i64) -> i64;
    pub safe fn taut_simd_f32x4_new(a: i64, b: i64, c: i64, d: i64) -> i64;
    pub safe fn taut_simd_f32x4_splat(v: i64) -> i64;
    pub safe fn taut_simd_f32x4_lane(vec: i64, idx: i64) -> i64;
    pub safe fn taut_simd_f32x4_binop(a: i64, b: i64, op: i64) -> i64;
    pub safe fn taut_simd_f32x4_fma(a: i64, b: i64, c: i64) -> i64;
    pub safe fn taut_simd_f32x4_reduce_sum(v: i64) -> i64;
    pub safe fn taut_simd_f32x4_dot(a: i64, b: i64) -> i64;
    pub safe fn taut_simd_f64x4_new(a: i64, b: i64, c: i64, d: i64) -> i64;
    pub safe fn taut_simd_f64x4_splat(v: i64) -> i64;
    pub safe fn taut_simd_f64x4_lane(vec: i64, idx: i64) -> i64;
    pub safe fn taut_simd_f64x4_binop(a: i64, b: i64, op: i64) -> i64;
    pub safe fn taut_simd_f64x4_fma(a: i64, b: i64, c: i64) -> i64;
    pub safe fn taut_simd_f64x4_reduce_sum(v: i64) -> i64;
    pub safe fn taut_simd_f64x4_dot(a: i64, b: i64) -> i64;
    pub safe fn taut_simd_i32x4_new(a: i64, b: i64, c: i64, d: i64) -> i64;
    pub safe fn taut_simd_i32x4_splat(v: i64) -> i64;
    pub safe fn taut_simd_i32x4_lane(vec: i64, idx: i64) -> i64;
    pub safe fn taut_simd_i32x4_binop(a: i64, b: i64, op: i64) -> i64;
    pub safe fn taut_simd_i32x4_reduce_sum(v: i64) -> i64;
    pub safe fn taut_simd_i64x4_new(a: i64, b: i64, c: i64, d: i64) -> i64;
    pub safe fn taut_simd_i64x4_splat(v: i64) -> i64;
    pub safe fn taut_simd_i64x4_lane(vec: i64, idx: i64) -> i64;
    pub safe fn taut_simd_i64x4_binop(a: i64, b: i64, op: i64) -> i64;
    pub safe fn taut_simd_i64x4_reduce_sum(v: i64) -> i64;
    pub safe fn taut_simd_u8x16_splat(v: i64) -> i64;
    pub safe fn taut_simd_u8x16_lane(vec: i64, idx: i64) -> i64;
    pub safe fn taut_simd_u8x16_set_lane(vec: i64, idx: i64, val: i64) -> i64;
    pub safe fn taut_simd_u8x16_binop(a: i64, b: i64, op: i64) -> i64;
    pub safe fn taut_simd_u8x16_reduce_sum(v: i64) -> i64;
    pub safe fn taut_simd_bytes_cmpeq_mask16(buf: i64, off: i64, target: i64) -> i64;
    pub safe fn taut_simd_bytes_cmplt_mask16(buf: i64, off: i64, bound: i64) -> i64;
    pub safe fn taut_simd_bytes_cmpgt_mask16(buf: i64, off: i64, bound: i64) -> i64;
    pub safe fn taut_simd_u8x16_load_bytes(buf: i64, off: i64) -> i64;
    pub safe fn taut_simd_u8x16_cmpeq_mask(v: i64, target: i64) -> i64;
    pub safe fn taut_simd_u8x16_cmpeq_vec_mask(a: i64, b: i64) -> i64;
    pub safe fn taut_simd_u8x16_cmplt_mask(v: i64, bound: i64) -> i64;
    pub safe fn taut_simd_u8x16_shuffle(table: i64, indices: i64) -> i64;
    pub safe fn taut_simd_f32x4_load(xs: i64, off: i64) -> i64;
    pub safe fn taut_simd_f64x4_load(xs: i64, off: i64) -> i64;
    pub safe fn taut_simd_f32x4_select(mask: i64, a: i64, b: i64) -> i64;
    pub safe fn taut_simd_f64x4_select(mask: i64, a: i64, b: i64) -> i64;
    pub safe fn taut_simd_f32x8_splat(v: i64) -> i64;
    pub safe fn taut_simd_f32x8_from_halves(lo: i64, hi: i64) -> i64;
    pub safe fn taut_simd_f32x8_load(xs: i64, off: i64) -> i64;
    pub safe fn taut_simd_f32x8_lane(vec: i64, idx: i64) -> i64;
    pub safe fn taut_simd_f32x8_binop(a: i64, b: i64, op: i64) -> i64;
    pub safe fn taut_simd_f32x8_fma(a: i64, b: i64, c: i64) -> i64;
    pub safe fn taut_simd_f32x8_reduce_sum(v: i64) -> i64;
    pub safe fn taut_simd_f32x8_dot(a: i64, b: i64) -> i64;
    pub safe fn taut_simd_f32x8_select(mask: i64, a: i64, b: i64) -> i64;
}

// Shared with native AOT executables via the std/gpu/runtime.taut companion source.
unsafe extern "C" {
    pub fn tn_linear_backend_status() -> i64;
    pub fn tn_linear_graph_run(
        a: *const f64,
        w: *const f64,
        b: *const f64,
        w2: *const f64,
        b2: *const f64,
        out: *mut f64,
        shape: *const i64,
    ) -> i64;
    pub fn tn_linear_relu_last() -> i64;
    pub fn tn_linear_relu_record(value: i64) -> i64;
    pub fn tn_linear_relu_metal_status() -> i64;
    pub fn tn_linear_relu_metal_run(
        a: *const f64,
        b: *const f64,
        bias: *const f64,
        out: *mut f64,
        m: i64,
        k: i64,
        n: i64,
    ) -> i64;
}

#[cfg(all(test, any(target_os = "macos", target_os = "linux")))]
mod reactor_tests {
    use super::*;
    use crate::perceus::{ObjHeader, fields_ptr, make_text, taut_rc_dec};
    use std::net::TcpStream;

    #[test]
    fn reactor_wait_delivers_ready_tcp_listener_event() {
        // Hold shared `PERCEUS_TEST_LOCK` because `make_text` / `taut_reactor_wait` allocate
        // Perceus objects that affect global `live_objects()` inspected by `perceus::wave5_tests` (`DEF-82`).
        let _guard = crate::perceus::PERCEUS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let addr_txt = make_text("127.0.0.1:0");
        let lhandle = taut_net_tcp_listen(addr_txt);
        taut_rc_dec(addr_txt);
        assert!(lhandle > 0, "expected valid tcp listener handle");
        assert_eq!(taut_net_set_nonblocking(lhandle, 1), 1);

        let port = taut_net_tcp_local_port(lhandle);
        assert!(port > 0, "expected ephemeral port > 0");

        let rfd = taut_reactor_new();
        assert!(rfd >= 0, "expected valid reactor fd");
        assert_eq!(taut_reactor_add(rfd, lhandle, 1, 77), 1);
        // Re-registering same handle should succeed cleanly (epoll EPOLL_CTL_MOD / kqueue EV_ADD).
        assert_eq!(taut_reactor_add(rfd, lhandle, 1, 77), 1);

        let _client = TcpStream::connect(("127.0.0.1", port as u16))
            .expect("loopback client connect must succeed");

        let evs = taut_reactor_wait(rfd, 500, 16);
        assert!(evs != 0, "expected non-null event list");
        let hdr = unsafe { &*(evs as *const ObjHeader) };
        assert!(
            hdr.len >= 1,
            "expected at least 1 readable event on listening socket, got 0"
        );
        let first_ev = unsafe { *fields_ptr(evs as *mut ObjHeader) };
        let tok = first_ev >> 8;
        let rev = first_ev & 0xff;
        assert_eq!(tok, 77, "expected reactor token 77, got {}", tok);
        assert_ne!(rev & 1, 0, "expected EVENT_READ bit set, got rev={}", rev);
        taut_rc_dec(evs);

        let ahandle = taut_net_tcp_accept(lhandle);
        assert!(ahandle > 0, "expected accepted peer handle > 0");

        let _ = taut_reactor_del(rfd, lhandle);
        let _ = taut_reactor_close(rfd);
        let _ = taut_net_close(ahandle);
        let _ = taut_net_close(lhandle);
    }

    #[test]
    fn active_jit_guard_restores_tls_and_releases_owner_on_drop() {
        let tok1: JitOwnerToken = std::sync::Arc::new(1u64);
        let tok2: JitOwnerToken = std::sync::Arc::new(2u64);
        assert_eq!(std::sync::Arc::strong_count(&tok1), 1);
        assert_eq!(std::sync::Arc::strong_count(&tok2), 1);
        {
            let _g1 = enter_jit_owner(tok1.clone());
            assert_eq!(std::sync::Arc::strong_count(&tok1), 2);
            {
                let _g2 = enter_jit_owner(tok2.clone());
                assert_eq!(std::sync::Arc::strong_count(&tok2), 2);
                // `tok1` is stashed in `_g2.prev`, still held once more until `_g2` drops.
                assert_eq!(std::sync::Arc::strong_count(&tok1), 2);
            }
            // `_g2` dropped -> `tok2` released, `tok1` restored to TLS.
            assert_eq!(std::sync::Arc::strong_count(&tok2), 1);
            assert_eq!(std::sync::Arc::strong_count(&tok1), 2);
        }
        // `_g1` dropped -> TLS cleared, `tok1` released.
        assert_eq!(std::sync::Arc::strong_count(&tok1), 1);
        assert!(current_jit_owner().is_none());
    }
}
