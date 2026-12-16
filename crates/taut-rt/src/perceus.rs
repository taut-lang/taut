use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicPtr, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

pub use taut_rt_src::abi::*;

static LAST_ASSERT_FAILED: AtomicI64 = AtomicI64::new(0);
static LAST_PRINTED: AtomicI64 = AtomicI64::new(0);
static ABORT_ON_HOST_ERROR: AtomicBool = AtomicBool::new(false);

#[repr(C)]
struct JitDropNode {
    tag: i64,
    fn_ptr: i64,
    is_inout: bool,
    next: *mut JitDropNode,
}

/// Wait-free immutable prepend-only drop registry with 64-bit Bloom filter (`FPD-012`).
/// Readers (`lookup`) perform zero locks and zero heap allocations; writers (`register`)
/// serialize under `write_mu`, initialize an immutable node, set the Bloom bit with
/// `Release`, and publish `head` with `Release`.
struct WaitFreeDropRegistry {
    head: AtomicPtr<JitDropNode>,
    bloom: AtomicU64,
    write_mu: Mutex<()>,
}

// SAFETY: `JitDropNode` instances are immutable once published via Release-store on `head`,
// and only freed in `Drop::drop(&mut self)` after exclusive ownership is guaranteed.
unsafe impl Sync for WaitFreeDropRegistry {}

impl WaitFreeDropRegistry {
    const fn new() -> Self {
        Self {
            head: AtomicPtr::new(std::ptr::null_mut()),
            bloom: AtomicU64::new(0),
            write_mu: Mutex::new(()),
        }
    }

    #[inline]
    fn bloom_bit(tag: i64) -> u64 {
        let u = tag as u64;
        1u64 << ((u ^ (u >> 6) ^ (u >> 12)) & 63)
    }

    #[inline]
    fn lookup(&self, tag: i64) -> Option<(i64, bool)> {
        let mut cur = self.head.load(Ordering::Acquire);
        if cur.is_null() {
            return None;
        }
        if (self.bloom.load(Ordering::Acquire) & Self::bloom_bit(tag)) == 0 {
            return None;
        }
        while !cur.is_null() {
            let node = unsafe { &*cur };
            if node.tag == tag {
                return Some((node.fn_ptr, node.is_inout));
            }
            cur = node.next;
        }
        None
    }

    fn register(&self, tag: i64, fn_ptr: i64, is_inout: bool) {
        if fn_ptr == 0 {
            return;
        }
        if self.lookup(tag) == Some((fn_ptr, is_inout)) {
            return;
        }
        let _guard = self.write_mu.lock().unwrap_or_else(|e| e.into_inner());
        let old_head = self.head.load(Ordering::Acquire);
        let mut cur = old_head;
        while !cur.is_null() {
            let node = unsafe { &*cur };
            if node.tag == tag {
                if node.fn_ptr == fn_ptr && node.is_inout == is_inout {
                    return;
                }
                break;
            }
            cur = node.next;
        }
        let node = Box::into_raw(Box::new(JitDropNode {
            tag,
            fn_ptr,
            is_inout,
            next: old_head,
        }));
        let bit = Self::bloom_bit(tag);
        let old_bloom = self.bloom.load(Ordering::Relaxed);
        self.bloom.store(old_bloom | bit, Ordering::Release);
        self.head.store(node, Ordering::Release);
    }
}

impl Drop for WaitFreeDropRegistry {
    fn drop(&mut self) {
        let mut cur = *self.head.get_mut();
        while !cur.is_null() {
            let boxed = unsafe { Box::from_raw(cur) };
            cur = boxed.next;
        }
    }
}

/// Invocation-scoped host runtime error and Drop destructor state shared across
/// the root JIT thread and every `thread_spawn` / `task_spawn` worker spawned from it.
pub struct JitExecState {
    has_error: AtomicBool,
    message: Mutex<Option<String>>,
    drops: WaitFreeDropRegistry,
}

impl JitExecState {
    pub fn new() -> Arc<Self> {
        Arc::new(Self {
            has_error: AtomicBool::new(false),
            message: Mutex::new(None),
            drops: WaitFreeDropRegistry::new(),
        })
    }

    pub fn set_error(&self, msg: String) {
        if let Ok(mut guard) = self.message.lock() {
            if guard.is_none() {
                *guard = Some(msg);
            }
        }
        self.has_error.store(true, Ordering::Release);
    }

    pub fn has_error(&self) -> bool {
        self.has_error.load(Ordering::Acquire)
    }

    pub fn take_error(&self) -> Option<String> {
        self.message.lock().ok().and_then(|g| g.clone())
    }

    pub fn register_drop(&self, tag: i64, fn_ptr: i64, is_inout: bool) {
        self.drops.register(tag, fn_ptr, is_inout);
    }

    pub fn lookup_drop(&self, tag: i64) -> Option<(i64, bool)> {
        self.drops.lookup(tag)
    }
}

static GLOBAL_DROPS: WaitFreeDropRegistry = WaitFreeDropRegistry::new();

fn lookup_active_drop(tag: i64) -> Option<(i64, bool)> {
    let from_exec = ACTIVE_JIT_EXEC.with(|slot| {
        slot.borrow()
            .as_ref()
            .and_then(|st| st.lookup_drop(tag))
    });
    if from_exec.is_some() {
        return from_exec;
    }
    GLOBAL_DROPS.lookup(tag)
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rc_register_drop(tag: i64, fn_ptr: i64, is_inout: i64) {
    if fn_ptr == 0 {
        return;
    }
    let inout = is_inout != 0;
    let handled = ACTIVE_JIT_EXEC.with(|slot| {
        if let Some(st) = slot.borrow().as_ref() {
            st.register_drop(tag, fn_ptr, inout);
            true
        } else {
            false
        }
    });
    if !handled {
        GLOBAL_DROPS.register(tag, fn_ptr, inout);
    }
}


/// JIT callback invoked by `crates/taut-rt-src/c/taut_perceus_core.c` during `taut_rc_free_slow`.
#[unsafe(no_mangle)]
pub extern "C" fn taut_jit_lookup_drop(tag: i64, out_is_inout: *mut i64) -> i64 {
    if let Some((fn_ptr, is_inout)) = lookup_active_drop(tag) {
        if !out_is_inout.is_null() {
            unsafe {
                *out_is_inout = if is_inout { 1 } else { 0 };
            }
        }
        fn_ptr
    } else {
        0
    }
}

// Core Perceus RC, Weak, Text, List, Cell, and AsyncFrame ABI implemented once in
// `crates/taut-rt/c/taut_perceus_core.c` (shared bit-for-bit with LLVM AOT).
unsafe extern "C" {
    pub safe fn taut_rc_alloc(tag: i64, len: i64) -> i64;
    pub safe fn taut_rc_alloc_overflow(tag: i64, len: i64, bitmap_ptr: i64) -> i64;
    pub safe fn taut_rc_set_rc_mask(ptr: i64, mask: i64);
    pub safe fn taut_rc_inc(ptr: i64) -> i64;
    pub safe fn taut_rc_dec(ptr: i64);
    pub safe fn taut_rc_mark_shared(ptr: i64);
    pub safe fn taut_rc_is_unique_abi(ptr: i64) -> i64;
    pub safe fn taut_rc_ensure_unique(ptr: i64) -> i64;
    pub safe fn taut_rc_drop_reuse(ptr: i64, tag: i64, len: i64, rc_mask: i64) -> i64;
    pub safe fn taut_rc_get_field(ptr: i64, idx: i64) -> i64;
    pub safe fn taut_rc_set_field(ptr: i64, idx: i64, val: i64);
    pub safe fn taut_rc_set_field_raw(ptr: i64, idx: i64, val: i64);
    pub safe fn taut_rc_get_tag(ptr: i64) -> i64;
    pub safe fn taut_rc_get_len(ptr: i64) -> i64;
    pub safe fn taut_rc_freeze_immortal(ptr: i64) -> i64;
    pub safe fn taut_rc_is_immortal(ptr: i64) -> i64;
    pub safe fn taut_rc_immortal_count() -> i64;
    pub safe fn taut_rc_take_slot(parent: i64, idx: i64, ancestors_unique: i64) -> i64;
    pub safe fn taut_cow_record_abi(tag: i64, len: i64, bytes: i64);
    pub safe fn taut_no_cow_enter(fn_name_cstr: i64);
    pub safe fn taut_no_cow_exit();
    pub safe fn taut_cow_count() -> i64;
    pub safe fn taut_reset_cow_count();
    pub safe fn taut_weak_new(target: i64) -> i64;
    pub safe fn taut_weak_upgrade(weak_obj: i64) -> i64;
    pub safe fn taut_weak_is_alive(weak_obj: i64) -> i64;
    pub safe fn taut_text_new(data_ptr: i64, byte_len: i64) -> i64;
    pub safe fn taut_text_eq(a: i64, b: i64) -> i64;
    pub safe fn taut_text_cmp(a: i64, b: i64) -> i64;
    pub safe fn taut_list_push(ptr: i64, val: i64) -> i64;
    pub safe fn taut_list_filled(len: i64, init_val: i64, elem_is_rc: i64) -> i64;
    pub safe fn taut_list_pop_shrink(ptr: i64) -> i64;
    pub safe fn taut_list_clear(ptr: i64) -> i64;
    pub safe fn taut_list_extend(dst: i64, src: i64) -> i64;
    pub safe fn taut_list_slice(ptr: i64, start: i64, end: i64) -> i64;
    pub safe fn taut_cell_new(init_val: i64, elem_is_rc: i64) -> i64;
    pub safe fn taut_cell_get(cell: i64) -> i64;
    pub safe fn taut_cell_set(cell: i64, val: i64) -> i64;
    pub safe fn taut_async_frame_alloc(total_slots: i64, poll_fn_ptr: i64) -> i64;
    pub safe fn taut_async_frame_alloc_overflow(
        total_slots: i64,
        poll_fn_ptr: i64,
        bitmap_ptr: i64,
    ) -> i64;
    pub safe fn taut_async_yield_create(val: i64) -> i64;
    pub safe fn taut_async_poll_frame(frame: i64) -> i64;
    pub safe fn taut_async_block_on(frame: i64) -> i64;
    pub safe fn taut_async_take_result(frame: i64) -> i64;
    pub safe fn taut_async_wait_hint(frame: i64) -> i64;
    fn taut_perceus_reset_stats();
    fn taut_perceus_snapshot_stats(out: *mut i64);
}

pub type JitExecToken = Arc<JitExecState>;

#[derive(Clone, Copy)]
struct TraceFrame {
    fn_name: *const std::ffi::c_char,
    file: *const std::ffi::c_char,
    line: i64,
}

struct TraceStack {
    frames: [TraceFrame; 256],
    depth: usize,
}

impl TraceStack {
    const fn new() -> Self {
        Self {
            frames: [TraceFrame {
                fn_name: std::ptr::null(),
                file: std::ptr::null(),
                line: 0,
            }; 256],
            depth: 0,
        }
    }
}

thread_local! {
    static LAST_RUNTIME_ERROR: RefCell<Option<String>> = const { RefCell::new(None) };
    static LAST_BACKTRACE: RefCell<Option<String>> = const { RefCell::new(None) };
    static ACTIVE_JIT_EXEC: RefCell<Option<JitExecToken>> = const { RefCell::new(None) };
    static TRACE_STACK: RefCell<TraceStack> = const { RefCell::new(TraceStack::new()) };
}

pub struct ActiveJitExecGuard {
    prev: Option<JitExecToken>,
}

impl Drop for ActiveJitExecGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        ACTIVE_JIT_EXEC.with(|slot| {
            *slot.borrow_mut() = prev;
        });
        reset_trace_stack();
    }
}

pub fn reset_trace_stack() {
    TRACE_STACK.with(|st| {
        st.borrow_mut().depth = 0;
    });
}

pub fn clear_backtrace() {
    LAST_BACKTRACE.with(|b| {
        *b.borrow_mut() = None;
    });
}

pub fn last_backtrace() -> Option<String> {
    LAST_BACKTRACE.with(|b| b.borrow().clone())
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_trace_push(fn_name_ptr: i64, file_ptr: i64, line: i64) {
    TRACE_STACK.with(|st| {
        let mut s = st.borrow_mut();
        if s.depth < 256 {
            let idx = s.depth;
            s.frames[idx] = TraceFrame {
                fn_name: fn_name_ptr as usize as *const std::ffi::c_char,
                file: file_ptr as usize as *const std::ffi::c_char,
                line,
            };
        }
        s.depth += 1;
    });
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_trace_pop() {
    TRACE_STACK.with(|st| {
        let mut s = st.borrow_mut();
        if s.depth > 0 {
            s.depth -= 1;
        }
    });
}

fn cstr_ptr_to_str<'a>(p: *const std::ffi::c_char) -> &'a str {
    if p.is_null() {
        "<unknown>"
    } else {
        unsafe { std::ffi::CStr::from_ptr(p) }
            .to_str()
            .unwrap_or("<invalid-utf8>")
    }
}

pub fn format_trace_stack() -> String {
    TRACE_STACK.with(|st| {
        let s = st.borrow();
        let n = s.depth.min(256);
        let mut out = String::new();
        if n > 0 {
            out.push_str("stack backtrace:\n");
            for (idx, frame_idx) in (0..n).rev().enumerate() {
                let fr = s.frames[frame_idx];
                let fname = cstr_ptr_to_str(fr.fn_name);
                let ffile = cstr_ptr_to_str(fr.file);
                out.push_str(&format!("  {:2}: {} ({}:{})\n", idx, fname, ffile, fr.line));
            }
        }
        out
    })
}

fn record_host_error(msg: String, exit_code: i32) {
    LAST_BACKTRACE.with(|b| {
        *b.borrow_mut() = Some(msg.clone());
    });
    if ABORT_ON_HOST_ERROR.load(Ordering::SeqCst) {
        eprintln!("{}", msg);
        std::process::exit(exit_code);
    }
    let recorded_in_exec = ACTIVE_JIT_EXEC.with(|slot| {
        if let Some(st) = slot.borrow().as_ref() {
            st.set_error(msg.clone());
            true
        } else {
            false
        }
    });
    if !recorded_in_exec {
        LAST_RUNTIME_ERROR.with(|slot| {
            let mut guard = slot.borrow_mut();
            if guard.is_none() {
                *guard = Some(msg);
            }
        });
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_panic(msg_obj: i64, file_ptr: i64, line: i64) -> i64 {
    let msg = read_text(msg_obj);
    let file = cstr_ptr_to_str(file_ptr as usize as *const std::ffi::c_char);
    let bt = format_trace_stack();
    let full = if bt.is_empty() {
        format!("TAUT PANIC: {} at {}:{}", msg, file, line)
    } else {
        format!("TAUT PANIC: {} at {}:{}\n{}", msg, file, line, bt)
    };
    record_host_error(full, 101);
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_overflow_trap(line: i64) {
    LAST_ASSERT_FAILED.store(line, Ordering::SeqCst);
    let bt = format_trace_stack();
    let full = if bt.is_empty() {
        format!("TAUT INTEGER OVERFLOW TRAP at line {}", line)
    } else {
        format!("TAUT INTEGER OVERFLOW TRAP at line {}\n{}", line, bt)
    };
    record_host_error(full, 1);
}

pub fn new_jit_exec() -> JitExecToken {
    JitExecState::new()
}

pub fn enter_jit_exec(state: JitExecToken) -> ActiveJitExecGuard {
    let prev = ACTIVE_JIT_EXEC.with(|slot| slot.borrow_mut().replace(state));
    ActiveJitExecGuard { prev }
}

pub fn current_jit_exec() -> Option<JitExecToken> {
    ACTIVE_JIT_EXEC.with(|slot| slot.borrow().clone())
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PerceusStats {
    pub live_objects: usize,
    pub total_allocs: usize,
    pub reuse_hits: usize,
    pub cow_clones: usize,
    pub async_polls: usize,
    pub async_suspends: usize,
}

pub fn reset_stats() {
    unsafe {
        taut_perceus_reset_stats();
    }
}

pub fn snapshot_stats() -> PerceusStats {
    let mut raw = [0i64; 6];
    unsafe {
        taut_perceus_snapshot_stats(raw.as_mut_ptr());
    }
    PerceusStats {
        live_objects: raw[0].max(0) as usize,
        total_allocs: raw[1].max(0) as usize,
        reuse_hits: raw[2].max(0) as usize,
        cow_clones: raw[3].max(0) as usize,
        async_polls: raw[4].max(0) as usize,
        async_suspends: raw[5].max(0) as usize,
    }
}

pub fn clear_assert_failed() {
    LAST_ASSERT_FAILED.store(0, Ordering::SeqCst);
}

pub fn last_assert_failed() -> i64 {
    LAST_ASSERT_FAILED.load(Ordering::SeqCst)
}

pub fn last_printed() -> i64 {
    LAST_PRINTED.load(Ordering::SeqCst)
}

pub fn set_abort_on_host_error(abort: bool) {
    ABORT_ON_HOST_ERROR.store(abort, Ordering::SeqCst);
}

pub fn clear_runtime_error() {
    LAST_RUNTIME_ERROR.with(|slot| {
        *slot.borrow_mut() = None;
    });
}

pub fn last_runtime_error() -> Option<String> {
    LAST_RUNTIME_ERROR.with(|slot| slot.borrow().clone())
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_has_host_error() -> i64 {
    let active_err = ACTIVE_JIT_EXEC.with(|slot| {
        slot.borrow()
            .as_ref()
            .is_some_and(|st| st.has_error())
    });
    if active_err {
        return 1;
    }
    let tls_err = LAST_RUNTIME_ERROR.with(|slot| slot.borrow().is_some());
    if tls_err { 1 } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_tg_host_unsupported(op_name: i64) -> i64 {
    let name = read_text(op_name);
    let msg = if name.is_empty() {
        "GPU tensor primitive has no equivalent CPU host implementation (execute on GPU via shader export/dispatch, not host fallback)".to_string()
    } else {
        format!(
            "GPU tensor primitive `{}` has no equivalent CPU host implementation (execute on GPU via shader export/dispatch, not host fallback)",
            name
        )
    };
    if ABORT_ON_HOST_ERROR.load(Ordering::SeqCst) {
        eprintln!("TAUT RUNTIME ERROR: {}", msg);
        std::process::exit(1);
    }
    let recorded_in_exec = ACTIVE_JIT_EXEC.with(|slot| {
        if let Some(st) = slot.borrow().as_ref() {
            st.set_error(msg.clone());
            true
        } else {
            false
        }
    });
    if !recorded_in_exec {
        LAST_RUNTIME_ERROR.with(|slot| {
            let mut guard = slot.borrow_mut();
            if guard.is_none() {
                *guard = Some(msg);
            }
        });
    }
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_assert_fail(line: i64) {
    LAST_ASSERT_FAILED.store(line, Ordering::SeqCst);
    let bt = format_trace_stack();
    let full = if bt.is_empty() {
        format!("TAUT ASSERTION FAILED at line {}", line)
    } else {
        format!("TAUT ASSERTION FAILED at line {}\n{}", line, bt)
    };
    LAST_BACKTRACE.with(|b| {
        *b.borrow_mut() = Some(full.clone());
    });
    if ABORT_ON_HOST_ERROR.load(Ordering::SeqCst) {
        eprintln!("{}", full);
        std::process::exit(1);
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_print_int(val: i64) -> i64 {
    LAST_PRINTED.store(val, Ordering::SeqCst);
    println!("{}", val);
    val
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_print_float(bits: i64) -> i64 {
    let v = f64::from_bits(bits as u64);
    let clean = if v == 0.0 { 0.0 } else { v };
    println!("{}", clean);
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_print_bool(val: i64) -> i64 {
    println!("{}", if val != 0 { "true" } else { "false" });
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_print_text(ptr: i64) -> i64 {
    use std::io::Write;
    let bytes = read_text_bytes(ptr);
    let mut stdout = std::io::stdout().lock();
    let _ = stdout.write_all(bytes);
    let _ = stdout.write_all(b"\n");
    let _ = stdout.flush();
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_print_int_part(val: i64) -> i64 {
    use std::io::Write;
    LAST_PRINTED.store(val, Ordering::SeqCst);
    let mut stdout = std::io::stdout().lock();
    let _ = write!(stdout, "{} ", val);
    val
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_print_float_part(bits: i64) -> i64 {
    use std::io::Write;
    let v = f64::from_bits(bits as u64);
    let clean = if v == 0.0 { 0.0 } else { v };
    let mut stdout = std::io::stdout().lock();
    let _ = write!(stdout, "{} ", clean);
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_print_bool_part(val: i64) -> i64 {
    use std::io::Write;
    let mut stdout = std::io::stdout().lock();
    let _ = write!(stdout, "{} ", if val != 0 { "true" } else { "false" });
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn taut_rt_print_text_part(ptr: i64) -> i64 {
    use std::io::Write;
    let bytes = read_text_bytes(ptr);
    let mut stdout = std::io::stdout().lock();
    let _ = stdout.write_all(bytes);
    let _ = stdout.write_all(b" ");
    0
}

#[repr(C)]
pub(crate) struct ObjHeader {
    pub(crate) rc: AtomicI64,
    pub(crate) tag: i64,
    pub(crate) len: i64,
    pub(crate) cap: i64,
    pub(crate) rc_mask: u64,
}

const _: () = {
    assert!(std::mem::size_of::<ObjHeader>() == 40);
    assert!(std::mem::offset_of!(ObjHeader, rc) == 0);
    assert!(std::mem::offset_of!(ObjHeader, tag) == 8);
    assert!(std::mem::offset_of!(ObjHeader, len) == 16);
    assert!(std::mem::offset_of!(ObjHeader, cap) == 24);
    assert!(std::mem::offset_of!(ObjHeader, rc_mask) == 32);
};

pub(crate) unsafe fn fields_ptr(hdr: *mut ObjHeader) -> *mut i64 {
    unsafe { (hdr as *mut u8).add(std::mem::size_of::<ObjHeader>()) as *mut i64 }
}

pub fn read_text_bytes<'a>(ptr: i64) -> &'a [u8] {
    if ptr == 0 {
        return &[];
    }
    unsafe {
        let hdr = ptr as *mut ObjHeader;
        let blen = (*hdr).len.max(0) as usize;
        std::slice::from_raw_parts(fields_ptr(hdr) as *const u8, blen)
    }
}

pub fn read_text(ptr: i64) -> String {
    String::from_utf8_lossy(read_text_bytes(ptr)).to_string()
}

pub fn make_text_bytes(bytes: &[u8]) -> i64 {
    taut_text_new(bytes.as_ptr() as usize as i64, bytes.len() as i64)
}

pub fn make_text(s: &str) -> i64 {
    make_text_bytes(s.as_bytes())
}

#[cfg(test)]
pub(crate) static PERCEUS_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(test)]
mod wave5_tests {
    use super::*;

    #[test]
    fn iterative_drop_150k_deep_chain_no_stack_overflow() {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        reset_stats();
        let mut cur = 0i64;
        for i in 0..150_000i64 {
            let node = taut_rc_alloc(TAG_RECORD_BASE + 1, 2);
            taut_rc_set_rc_mask(node, 0b10); // slot 1 is RC child pointer
            taut_rc_set_field_raw(node, 0, i);
            taut_rc_set_field_raw(node, 1, cur);
            cur = node;
        }
        assert_eq!(snapshot_stats().live_objects, 150_000);
        taut_rc_dec(cur);
        assert_eq!(snapshot_stats().live_objects, 0);
    }

    #[test]
    fn freeze_immortal_dag_and_cow_semantics() {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        reset_stats();
        let before_imm = taut_rc_immortal_count();
        let leaf = make_text("immortal-leaf");
        let mid = taut_rc_alloc(TAG_RECORD_BASE + 2, 1);
        taut_rc_set_rc_mask(mid, 0b1);
        taut_rc_set_field_raw(mid, 0, leaf);
        let root = taut_rc_alloc(TAG_RECORD_BASE + 3, 2);
        taut_rc_set_rc_mask(root, 0b11);
        taut_rc_set_field_raw(root, 0, mid);
        taut_rc_set_field_raw(root, 1, taut_rc_inc(mid)); // DAG shared child!

        assert_eq!(snapshot_stats().live_objects, 3);
        let frozen = taut_rc_freeze_immortal(root);
        assert_eq!(frozen, root);
        assert_eq!(taut_rc_is_immortal(root), 1);
        assert_eq!(taut_rc_is_immortal(mid), 1);
        assert_eq!(taut_rc_is_immortal(leaf), 1);
        assert_eq!(snapshot_stats().live_objects, 0);
        assert_eq!(taut_rc_immortal_count(), before_imm + 3);

        // Idempotent re-freeze does not double-count
        assert_eq!(taut_rc_freeze_immortal(root), root);
        assert_eq!(taut_rc_immortal_count(), before_imm + 3);

        // Inc/dec on immortal objects are no-ops
        taut_rc_inc(root);
        taut_rc_dec(root);
        taut_rc_dec(root);
        assert_eq!(taut_rc_is_immortal(root), 1);

        // Mutation attempt (`ensure_unique`) triggers CoW clone cleanly without altering immortal root
        taut_reset_cow_count();
        let cloned = taut_rc_ensure_unique(root);
        assert_ne!(cloned, root);
        assert_eq!(taut_rc_is_immortal(cloned), 0);
        assert_eq!(taut_cow_count(), 1);
        taut_rc_dec(cloned);
        assert_eq!(snapshot_stats().live_objects, 0);
    }

    #[test]
    fn take_slot_unique_moves_out_and_shared_increments() {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        reset_stats();
        taut_reset_cow_count();

        let child = make_text("payload");
        let parent = taut_rc_alloc(TAG_RECORD_BASE + 4, 2);
        taut_rc_set_rc_mask(parent, 0b01); // slot 0 is RC, slot 1 is scalar
        taut_rc_set_field_raw(parent, 0, child);
        taut_rc_set_field_raw(parent, 1, 777);

        // Scalar slot returns value directly without clearing
        assert_eq!(taut_rc_take_slot(parent, 1, 1), 777);
        assert_eq!(taut_rc_get_field(parent, 1), 777);

        // Unique move-out (`ancestors_unique=1` and parent rc==1): clears slot, zero rc_inc, stays unique!
        let moved = taut_rc_take_slot(parent, 0, 1);
        assert_eq!(moved, child);
        assert_eq!(taut_rc_get_field(parent, 0), 0);
        assert_eq!(taut_rc_ensure_unique(moved), child); // still rc==1, zero CoW!
        assert_eq!(taut_cow_count(), 0);

        // Put back and share parent -> `take_slot` must inc instead of moving out
        taut_rc_set_field_raw(parent, 0, moved);
        let parent_alias = taut_rc_inc(parent);
        let borrowed = taut_rc_take_slot(parent, 0, 1);
        assert_eq!(borrowed, child);
        assert_eq!(taut_rc_get_field(parent, 0), child);
        let cloned_child = taut_rc_ensure_unique(borrowed);
        assert_ne!(cloned_child, child);
        assert_eq!(taut_cow_count(), 1);

        taut_rc_dec(cloned_child);
        taut_rc_dec(parent_alias);
        taut_rc_dec(parent);
        assert_eq!(snapshot_stats().live_objects, 0);
    }

    #[test]
    fn no_cow_guard_enter_exit_balanced_without_cow() {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        reset_stats();
        taut_reset_cow_count();
        let name = b"hot_fn\0";
        taut_no_cow_enter(name.as_ptr() as usize as i64);
        let xs = taut_list_filled(4, 1, 0);
        let xs2 = taut_list_push(xs, 2); // unique push -> 0 CoW!
        assert_eq!(taut_cow_count(), 0);
        taut_no_cow_exit();
        taut_rc_dec(xs2);
        assert_eq!(snapshot_stats().live_objects, 0);
    }

    #[test]
    fn flat_pod_list_small_cap_cow_clone_pop_and_clear() {
        unsafe extern "C" {
            safe fn taut_rc_alloc_raw_abi(tag: i64, len: i64, cap: i64) -> i64;
            fn taut_flat_pod_list_push(ptr: i64, elem_bytes: i64, val_ptr: *const u8) -> i64;
        }
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        reset_stats();
        taut_reset_cow_count();

        // Helper to access `TautObj::fields[0]` (offset +40 bytes = flat-POD stride slot) even when `len == 0`.
        let rd_stride = |p: i64| -> i64 { unsafe { *((p as *const i64).add(5)) } };
        let wr_stride = |p: i64, s: i64| unsafe { *((p as *mut i64).add(5)) = s };

        // 1. Zero-cap empty TAG_LIST_FLAT_POD (tag=21) with 3-byte POD stride -> shared CoW clone
        let empty = taut_rc_alloc_raw_abi(21, 0, 0);
        wr_stride(empty, 3);
        let empty_alias = taut_rc_inc(empty);
        let empty_uniq = taut_rc_ensure_unique(empty);
        assert_ne!(empty_uniq, empty_alias);
        assert_eq!(taut_rc_get_tag(empty_uniq), 21);
        assert_eq!(taut_rc_get_len(empty_uniq), 0);
        assert_eq!(rd_stride(empty_uniq), 3);
        taut_rc_dec(empty_alias);

        // 2. Push 3-byte POD records, then test shared & unique pop_shrink and clear
        let p0: [u8; 3] = [10, 20, 30];
        let p1: [u8; 3] = [40, 50, 60];
        let p2: [u8; 3] = [70, 80, 90];
        let mut list = unsafe { taut_flat_pod_list_push(empty_uniq, 3, p0.as_ptr()) };
        list = unsafe { taut_flat_pod_list_push(list, 3, p1.as_ptr()) };
        list = unsafe { taut_flat_pod_list_push(list, 3, p2.as_ptr()) };
        assert_eq!(taut_rc_get_len(list), 3);

        // Shared pop_shrink triggers CoW clone without over-read and preserves original
        let orig = taut_rc_inc(list);
        let popped = taut_list_pop_shrink(list);
        assert_ne!(popped, orig);
        assert_eq!(taut_rc_get_len(orig), 3);
        assert_eq!(taut_rc_get_len(popped), 2);
        assert_eq!(rd_stride(popped), 3);

        // Unique pop_shrink decrements in place
        let popped2 = taut_list_pop_shrink(popped);
        assert_eq!(popped2, popped);
        assert_eq!(taut_rc_get_len(popped2), 1);

        // Shared clear preserves TAG_LIST_FLAT_POD stride on the new empty list
        let orig_alias = taut_rc_inc(orig);
        let cleared = taut_list_clear(orig);
        assert_ne!(cleared, orig_alias);
        assert_eq!(taut_rc_get_tag(cleared), 21);
        assert_eq!(taut_rc_get_len(cleared), 0);
        assert_eq!(rd_stride(cleared), 3);
        assert_eq!(taut_rc_get_len(orig_alias), 3);

        // Push onto cleared flat-POD list still works with preserved stride
        let regrown = unsafe { taut_flat_pod_list_push(cleared, 3, p0.as_ptr()) };
        assert_eq!(taut_rc_get_len(regrown), 1);
        // Unique clear resets len to 0 in place
        let regrown_cleared = taut_list_clear(regrown);
        assert_eq!(regrown_cleared, regrown);
        assert_eq!(taut_rc_get_len(regrown_cleared), 0);

        taut_rc_dec(popped2);
        taut_rc_dec(orig_alias);
        taut_rc_dec(regrown_cleared);
        assert_eq!(snapshot_stats().live_objects, 0);
    }

    #[test]
    fn bytes_and_flat_struct_tag_ge_22_pop_and_clear_never_deref_payload() {
        unsafe extern "C" {
            safe fn taut_rc_alloc_raw_abi(tag: i64, len: i64, cap: i64) -> i64;
        }
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        reset_stats();

        // 1. TAG_BYTES (10): pop_shrink and clear must treat payload as flat bytes, never 8-byte slots
        let mut b = crate::systems::taut_bytes_new(4);
        b = crate::systems::taut_bytes_push(b, 0xAA);
        b = crate::systems::taut_bytes_push(b, 0xBB);
        b = crate::systems::taut_bytes_push(b, 0xCC);
        assert_eq!(taut_rc_get_len(b), 3);
        let b_alias = taut_rc_inc(b);
        let b_pop = taut_list_pop_shrink(b);
        assert_ne!(b_pop, b_alias);
        assert_eq!(taut_rc_get_len(b_pop), 2);
        assert_eq!(taut_rc_get_len(b_alias), 3);
        let b_clr = taut_list_clear(b_pop);
        assert_eq!(taut_rc_get_len(b_clr), 0);
        taut_rc_dec(b_clr);
        taut_rc_dec(b_alias);

        // 2. Synthetic flat-struct tag >= 22 with sentinel non-pointer payload and RC_MASK_ALL:
        //    pop_shrink and clear must NEVER call taut_rc_dec on inline payload bytes.
        let flat22 = taut_rc_alloc_raw_abi(22, 2, 4);
        taut_rc_set_rc_mask(flat22, -1);
        let bogus_bits = 0xDEAD_BEEF_1234_5678u64 as i64;
        taut_rc_set_field_raw(flat22, 0, bogus_bits);
        taut_rc_set_field_raw(flat22, 1, bogus_bits);
        let flat22_pop = taut_list_pop_shrink(flat22);
        assert_eq!(flat22_pop, flat22);
        assert_eq!(taut_rc_get_len(flat22_pop), 1);
        let flat22_clr = taut_list_clear(flat22_pop);
        assert_eq!(flat22_clr, flat22_pop);
        assert_eq!(taut_rc_get_len(flat22_clr), 0);
        taut_rc_set_rc_mask(flat22_clr, 0);
        taut_rc_dec(flat22_clr);

        assert_eq!(snapshot_stats().live_objects, 0);
    }

    #[test]
    fn text_cmp_lexicographical_unsigned_utf8_and_embedded_nul() {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        reset_stats();

        let empty = make_text("");
        let a = make_text("a");
        let ab = make_text("ab");
        let init_go = make_text("init_order.go");
        let main_go = make_text("main.go");
        let z = make_text("z");
        let utf8_hi = make_text("\u{00E9}"); // 0xC3 0xA9 (> 0x7A 'z' in unsigned byte order)
        let nul_a = make_text_bytes(b"a\0a");
        let nul_b = make_text_bytes(b"a\0b");

        assert_eq!(taut_text_cmp(empty, empty), 0);
        assert_eq!(taut_text_cmp(empty, a), -1);
        assert_eq!(taut_text_cmp(a, empty), 1);
        assert_eq!(taut_text_cmp(a, ab), -1);
        assert_eq!(taut_text_cmp(ab, a), 1);
        assert_eq!(taut_text_cmp(init_go, main_go), -1);
        assert_eq!(taut_text_cmp(main_go, init_go), 1);
        assert_eq!(taut_text_cmp(z, utf8_hi), -1);
        assert_eq!(taut_text_cmp(utf8_hi, z), 1);
        assert_eq!(taut_text_cmp(nul_a, nul_b), -1);
        assert_eq!(taut_text_cmp(nul_b, nul_a), 1);
        assert_eq!(taut_text_cmp(0, 0), 0);
        assert_eq!(taut_text_cmp(0, empty), -1);
        assert_eq!(taut_text_cmp(empty, 0), 1);

        for p in [empty, a, ab, init_go, main_go, z, utf8_hi, nul_a, nul_b] {
            taut_rc_dec(p);
        }
        assert_eq!(snapshot_stats().live_objects, 0);
    }

    #[test]
    fn waitfree_drop_registry_concurrent_lookup_register_and_override_zero_torn_reads() {
        use std::sync::Barrier;

        let reg = Arc::new(WaitFreeDropRegistry::new());
        // Pre-register base drop entries (including negative & high record tags)
        reg.register(10_001, 0x1001, false);
        reg.register(10_002, 0x2002, true);
        reg.register(-7, 0x3003, true);
        // Idempotent re-registration must not duplicate or change results
        reg.register(10_001, 0x1001, false);
        assert_eq!(reg.lookup(10_001), Some((0x1001, false)));
        assert_eq!(reg.lookup(10_002), Some((0x2002, true)));
        assert_eq!(reg.lookup(-7), Some((0x3003, true)));
        assert_eq!(reg.lookup(TAG_LIST), None);
        assert_eq!(reg.lookup(TAG_TEXT), None);

        let barrier = Arc::new(Barrier::new(9));
        let mut handles = Vec::new();
        // 1 writer thread concurrently registering new tags + overriding tag 10_001
        // strictly between (0x1001, false) and (0x9001, true)
        {
            let r = Arc::clone(&reg);
            let b = Arc::clone(&barrier);
            handles.push(std::thread::spawn(move || {
                b.wait();
                for round in 0..500i64 {
                    if round % 2 == 0 {
                        r.register(10_001, 0x9001, true);
                    } else {
                        r.register(10_001, 0x1001, false);
                    }
                    r.register(20_000 + (round % 32), 0x4000 + (round % 32), (round & 1) == 0);
                }
                // Final deterministic override state
                r.register(10_001, 0x9001, true);
            }));
        }
        // 8 reader threads hammering both non-Drop misses and active/overridden Drop tags
        for tid in 0..8i64 {
            let r = Arc::clone(&reg);
            let b = Arc::clone(&barrier);
            handles.push(std::thread::spawn(move || {
                b.wait();
                for iter in 0..100_000i64 {
                    // Non-Drop tags must ALWAYS miss cleanly
                    assert_eq!(r.lookup(TAG_LIST), None);
                    assert_eq!(r.lookup(TAG_TEXT), None);
                    assert_eq!(r.lookup(TAG_BYTES), None);
                    assert_eq!(r.lookup(30_000 + tid), None);
                    // Overridden tag 10_001 must NEVER yield a torn (fn_ptr, is_inout) pair!
                    match r.lookup(10_001) {
                        Some((0x1001, false)) | Some((0x9001, true)) => {}
                        other => panic!("torn read on overridden drop tag 10_001: {:?}", other),
                    }
                    if (iter & 15) == 0 {
                        assert_eq!(r.lookup(10_002), Some((0x2002, true)));
                        assert_eq!(r.lookup(-7), Some((0x3003, true)));
                    }
                }
            }));
        }
        for h in handles {
            h.join().expect("worker thread panicked");
        }
        assert_eq!(reg.lookup(10_001), Some((0x9001, true)));
    }

    #[test]
    fn fpd016_mt_jit_cache_8_threads_biased_rc_cross_thread_drop_exact_stats() {
        use std::sync::{Barrier, mpsc};

        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        reset_stats();
        taut_reset_cow_count();

        // Verify biased RC owner_tid is active (non-zero, non-sentinel) on freshly allocated objects
        // and cleared to 0 across the whole RC subgraph by `taut_rc_mark_shared`.
        let probe_child = make_text("probe-child");
        let probe_parent = taut_rc_alloc(TAG_RECORD_BASE + 9, 1);
        taut_rc_set_rc_mask(probe_parent, 0b1);
        taut_rc_set_field_raw(probe_parent, 0, probe_child);
        let parent_rc_before = unsafe { (*(probe_parent as *const ObjHeader)).rc.load(Ordering::Relaxed) };
        let child_rc_before = unsafe { (*(probe_child as *const ObjHeader)).rc.load(Ordering::Relaxed) };
        let parent_tid = ((parent_rc_before as u64) >> 32) as u32;
        let child_tid = ((child_rc_before as u64) >> 32) as u32;
        assert!(parent_tid >= 1 && parent_tid < 0x7FFF_FFFF, "expected active biased tid, got {parent_tid:#x}");
        assert_eq!(parent_tid, child_tid);
        assert_eq!(parent_rc_before as u32, 1);
        taut_rc_mark_shared(probe_parent);
        let parent_rc_after = unsafe { (*(probe_parent as *const ObjHeader)).rc.load(Ordering::Acquire) };
        let child_rc_after = unsafe { (*(probe_child as *const ObjHeader)).rc.load(Ordering::Acquire) };
        assert_eq!(parent_rc_after, 1, "mark_shared must clear owner_tid to 0 while keeping rc==1");
        assert_eq!(child_rc_after, 1, "mark_shared must transitively clear RC child owner_tid to 0");
        taut_rc_dec(probe_parent);
        assert_eq!(snapshot_stats().live_objects, 0);

        reset_stats();
        taut_reset_cow_count();

        const THREADS: usize = 8;
        const LOCAL_ITERS: usize = 20_000;
        const SHARED_GRAPHS: usize = 256;

        let mut txs = Vec::with_capacity(THREADS);
        let mut rxs = Vec::with_capacity(THREADS);
        for _ in 0..THREADS {
            let (tx, rx) = mpsc::channel::<Vec<i64>>();
            txs.push(tx);
            rxs.push(rx);
        }

        let start_barrier = Arc::new(Barrier::new(THREADS));
        let cow_barrier = Arc::new(Barrier::new(THREADS));
        let mut handles = Vec::with_capacity(THREADS);

        for tid in 0..THREADS {
            let tx = txs[(tid + 1) % THREADS].clone();
            let rx = rxs.remove(0);
            let b_start = Arc::clone(&start_barrier);
            let b_cow = Arc::clone(&cow_barrier);
            handles.push(std::thread::spawn(move || {
                b_start.wait();
                // 1. Thread-local hot loop: exercises TautMtCache freelist + biased inc/dec + unique reuse
                for i in 0..LOCAL_ITERS {
                    let obj = taut_rc_alloc(TAG_RECORD_BASE + 10, 2);
                    taut_rc_set_field_raw(obj, 0, i as i64);
                    taut_rc_set_field_raw(obj, 1, tid as i64);
                    let alias = taut_rc_inc(obj);
                    taut_rc_dec(alias);
                    let uniq = taut_rc_ensure_unique(obj);
                    assert_eq!(uniq, obj);
                    taut_rc_dec(uniq);
                }

                // 2. Build shared RC graphs, mark_shared, retain rc=2 across threads,
                //    force cross-thread CoW clone on receiver, then drop on both sides.
                let mut sent = Vec::with_capacity(SHARED_GRAPHS);
                for g in 0..SHARED_GRAPHS {
                    let txt = make_text("fpd016-shared");
                    let lst = taut_list_filled(4, (tid * 1000 + g) as i64, 0);
                    let parent = taut_rc_alloc(TAG_RECORD_BASE + 11, 2);
                    taut_rc_set_rc_mask(parent, 0b11);
                    taut_rc_set_field_raw(parent, 0, txt);
                    taut_rc_set_field_raw(parent, 1, lst);
                    taut_rc_mark_shared(parent);
                    taut_rc_inc(parent); // sender retains a ref while receiver clones
                    sent.push(parent);
                }
                tx.send(sent.clone()).expect("send shared batch");

                let received = rx.recv().expect("recv shared batch");
                assert_eq!(received.len(), SHARED_GRAPHS);
                let mut cloned_batch = Vec::with_capacity(SHARED_GRAPHS);
                for p in received {
                    // rc == 2 across two threads -> ensure_unique MUST CoW-clone cleanly
                    let cloned = taut_rc_ensure_unique(p);
                    assert_ne!(cloned, p);
                    cloned_batch.push(cloned);
                }
                // Wait until every receiver has completed CoW before senders release their refs
                b_cow.wait();
                for c in cloned_batch {
                    taut_rc_dec(c);
                }
                for p in sent {
                    taut_rc_dec(p);
                }
            }));
        }
        drop(txs);

        for h in handles {
            h.join().expect("worker panicked");
        }

        let st = snapshot_stats();
        let expected_allocs = THREADS * (LOCAL_ITERS + SHARED_GRAPHS * 3 + SHARED_GRAPHS);
        let expected_reuse = THREADS * LOCAL_ITERS;
        let expected_cow = THREADS * SHARED_GRAPHS;
        assert_eq!(st.live_objects, 0, "8-thread cross-thread drop leaked objects: {st:?}");
        assert_eq!(st.total_allocs, expected_allocs, "8-thread exact alloc count mismatch: {st:?}");
        assert_eq!(st.reuse_hits, expected_reuse, "8-thread exact reuse count mismatch: {st:?}");
        assert_eq!(st.cow_clones, expected_cow, "8-thread exact cow count mismatch: {st:?}");
        assert_eq!(taut_cow_count(), expected_cow as i64);
    }

    #[test]
    fn fpd016_mt_jit_cache_300_sequential_threads_zero_drift() {
        let _guard = PERCEUS_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        reset_stats();
        taut_reset_cow_count();

        const SEQ_THREADS: usize = 300;
        const ALLOCS_PER_THREAD: usize = 10;
        let mut handed_off = Vec::with_capacity(SEQ_THREADS);

        for i in 0..SEQ_THREADS {
            let ptr = std::thread::spawn(move || {
                for j in 0..(ALLOCS_PER_THREAD - 1) {
                    let tmp = taut_rc_alloc(TAG_RECORD_BASE + 12, 2);
                    taut_rc_set_field_raw(tmp, 0, j as i64);
                    taut_rc_dec(tmp);
                }
                let keep = taut_rc_alloc(TAG_RECORD_BASE + 13, 1);
                taut_rc_set_field_raw(keep, 0, i as i64);
                taut_rc_mark_shared(keep);
                keep
            })
            .join()
            .expect("sequential thread panicked");
            handed_off.push(ptr);
        }

        let mid = snapshot_stats();
        assert_eq!(mid.live_objects, SEQ_THREADS, "live count drifted after {SEQ_THREADS} sequential threads: {mid:?}");
        assert_eq!(mid.total_allocs, SEQ_THREADS * ALLOCS_PER_THREAD, "alloc count drifted: {mid:?}");

        for p in handed_off {
            taut_rc_dec(p);
        }
        let end = snapshot_stats();
        assert_eq!(end.live_objects, 0, "cross-thread drop after 300 sequential threads leaked: {end:?}");
        assert_eq!(end.total_allocs, SEQ_THREADS * ALLOCS_PER_THREAD);

        // Verify reset_stats zeroes globals AND all active TLS caches cleanly
        reset_stats();
        let after_reset = snapshot_stats();
        assert_eq!(after_reset, PerceusStats::default());
    }
}

