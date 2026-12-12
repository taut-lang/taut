//! Lightweight opt-in RSS & physical memory footprint profiler (`TAUT_PROFILE_RSS=1`).
//! Zero overhead when `TAUT_PROFILE_RSS` is unset (cached once via `OnceLock`).

use std::sync::OnceLock;

#[inline]
pub fn enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("TAUT_PROFILE_RSS").is_some())
}

/// Returns `(resident_bytes, phys_footprint_bytes, maxrss_bytes)` on macOS,
/// or `(0, 0, 0)` on other platforms.
#[cfg(target_os = "macos")]
pub fn current_mem_bytes() -> (u64, u64, u64) {
    unsafe extern "C" {
        static mach_task_self_: u32;
        fn task_info(
            target_task: u32,
            flavor: i32,
            task_info_out: *mut u32,
            task_info_out_cnt: *mut u32,
        ) -> i32;
        fn getrusage(who: i32, usage: *mut u64) -> i32;
    }
    const TASK_VM_INFO: i32 = 22;
    const TASK_VM_INFO_COUNT: u32 = 93;
    let mut vm_info = [0u32; 93];
    let mut count = TASK_VM_INFO_COUNT;
    let (mut resident, mut footprint) = (0u64, 0u64);
    unsafe {
        if task_info(mach_task_self_, TASK_VM_INFO, vm_info.as_mut_ptr(), &mut count) == 0 {
            let ptr = vm_info.as_ptr() as *const u8;
            resident = std::ptr::read_unaligned(ptr.add(16) as *const u64);
            footprint = std::ptr::read_unaligned(ptr.add(144) as *const u64);
        }
    }
    let mut ru = [0u64; 18];
    let mut maxrss = 0u64;
    unsafe {
        if getrusage(0, ru.as_mut_ptr()) == 0 {
            maxrss = ru[4];
        }
    }
    (resident, footprint, maxrss)
}

#[cfg(not(target_os = "macos"))]
pub fn current_mem_bytes() -> (u64, u64, u64) {
    (0, 0, 0)
}

/// Hints the platform allocator to return idle freed pages back to the OS immediately
/// between major verification phases / per-package streaming waves.
#[cfg(target_os = "macos")]
pub fn release_allocator_memory() {
    unsafe extern "C" {
        fn malloc_zone_pressure_relief(zone: *mut std::ffi::c_void, goal: usize) -> usize;
    }
    unsafe {
        let _ = malloc_zone_pressure_relief(std::ptr::null_mut(), 0);
    }
}

#[cfg(not(target_os = "macos"))]
pub fn release_allocator_memory() {}

pub fn checkpoint(label: &str) {
    if !enabled() {
        return;
    }
    let (res, foot, maxrss) = current_mem_bytes();
    eprintln!(
        "[rss] {:<42} res={:6.1} MB  foot={:6.1} MB  maxrss={:6.1} MB",
        label,
        res as f64 / (1024.0 * 1024.0),
        foot as f64 / (1024.0 * 1024.0),
        maxrss as f64 / (1024.0 * 1024.0),
    );
}
