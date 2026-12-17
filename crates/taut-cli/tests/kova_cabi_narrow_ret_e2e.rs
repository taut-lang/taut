//! E2E regression test for `DEF-28`: C-ABI narrow-integer (`Int8`/`UInt8`/`Int16`/`UInt16`/
//! `Int32`/`UInt32`/`Bool` + libc `memcmp`) return sign/zero-extension across `--backend kova`
//! (`O0` and `O3`) and `--backend aot` (LLVM), deliberately poisoning upper register bits from C!

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("taut_cabi_narrow_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn cabi_narrow_extern_returns_with_dirty_upper_bits_parity_kova_and_llvm() {
    let dir = temp_dir("dirty_upper");
    let c_path = dir.join("dirty_abi.c");
    let taut_path = dir.join("main.taut");

    // Return `uint64_t` with deliberately poisoned upper 32/48/56 bits so any caller reading
    // full 64-bit `rax`/`x0`/`a0` without explicit narrow `trunc` + `sext`/`zext` (DEF-28)
    // fails immediately with flipped signs or corrupt values!
    let c_src = r#"
#include <stdint.h>

uint64_t dirty_ret_i32_pos(void) { return 0xFFFFFFFF00000007ULL; } /* low 32 = +7 */
uint64_t dirty_ret_i32_neg(void) { return 0x00000000FFFFFFF9ULL; } /* low 32 = -7 */
uint64_t dirty_ret_u32(void)     { return 0xDEADBEEF80000005ULL; } /* low 32 = 2147483653 */
uint64_t dirty_ret_i16_pos(void) { return 0xFFFFFFFFFFFF002AULL; } /* low 16 = +42 */
uint64_t dirty_ret_i16_neg(void) { return 0x000000000000FFD6ULL; } /* low 16 = -42 */
uint64_t dirty_ret_u16(void)     { return 0xCAFEBABE1234F00DULL; } /* low 16 = 61453 */
uint64_t dirty_ret_i8_pos(void)  { return 0xFFFFFFFFFFFFFF05ULL; } /* low 8 = +5 */
uint64_t dirty_ret_i8_neg(void)  { return 0x00000000000000FBULL; } /* low 8 = -5 */
uint64_t dirty_ret_u8(void)      { return 0x123456789ABCDEE5ULL; } /* low 8 = 229 */
uint64_t dirty_ret_bool_false(void) { return 0xFFFFFFFFFFFFFF00ULL; } /* low 8 = 0 */
uint64_t dirty_ret_bool_true(void)  { return 0xFFFFFFFFFFFF0101ULL; } /* low 8 = 1 */
"#;
    fs::write(&c_path, c_src).expect("write dirty_abi.c");

    let taut_src = r#"
import std.ffi
import std.os.io

alias MyI16 = Int16

@ffi.c_src("dirty_abi.c")
extern "C" fn dirty_ret_i32_pos() Int32
extern "C" fn dirty_ret_i32_neg() Int32
extern "C" fn dirty_ret_u32() UInt32
extern "C" fn dirty_ret_i16_pos() MyI16
extern "C" fn dirty_ret_i16_neg() Int16
extern "C" fn dirty_ret_u16() UInt16
extern "C" fn dirty_ret_i8_pos() Int8
extern "C" fn dirty_ret_i8_neg() Int8
extern "C" fn dirty_ret_u8() UInt8
extern "C" fn dirty_ret_bool_false() Bool
extern "C" fn dirty_ret_bool_true() Bool
extern "C" fn memcmp(a Ptr[UInt8], b Ptr[UInt8], n Int) Int32

pub fn main() Int {
    var fail = 0
    unsafe {
        let i32p = dirty_ret_i32_pos()
        if !(i32p > 0i32 && (i32p.as!(Int)) == 7) { fail += 1 }

        let i32n = dirty_ret_i32_neg()
        if !(i32n < 0i32 && (i32n.as!(Int)) == -7) { fail += 2 }

        let u32v = dirty_ret_u32()
        if (u32v.as!(Int)) != 2147483653 { fail += 4 }

        let i16p = dirty_ret_i16_pos()
        if !(i16p > 0i16 && (i16p.as!(Int)) == 42) { fail += 8 }

        let i16n = dirty_ret_i16_neg()
        if !(i16n < 0i16 && (i16n.as!(Int)) == -42) { fail += 16 }

        let u16v = dirty_ret_u16()
        if (u16v.as!(Int)) != 61453 { fail += 32 }

        let i8p = dirty_ret_i8_pos()
        if !(i8p > 0i8 && (i8p.as!(Int)) == 5) { fail += 64 }

        let i8n = dirty_ret_i8_neg()
        if !(i8n < 0i8 && (i8n.as!(Int)) == -5) { fail += 128 }

        let u8v = dirty_ret_u8()
        if (u8v.as!(Int)) != 229 { fail += 256 }

        if dirty_ret_bool_false() { fail += 512 }
        if !dirty_ret_bool_true() { fail += 1024 }
    }

    // Real libc `memcmp` sign check matching the exact Plumb PR #4 `DEF-28` reproducer!
    let a = "mid"
    let b = "alpha"
    let c = "mid"
    let cmp_gt = ffi.with_text_cstr(a, |pa, _la| ffi.with_text_cstr(b, |pb, _lb| unsafe { memcmp(pa, pb, 3) }))
    let cmp_lt = ffi.with_text_cstr(b, |pb, _lb| ffi.with_text_cstr(a, |pa, _la| unsafe { memcmp(pb, pa, 3) }))
    let cmp_eq = ffi.with_text_cstr(a, |pa, _la| ffi.with_text_cstr(c, |pc, _lc| unsafe { memcmp(pa, pc, 3) }))
    if !(cmp_gt > 0i32) { fail += 2048 }
    if !(cmp_lt < 0i32) { fail += 4096 }
    if cmp_eq != 0i32 { fail += 8192 }

    io.println(f"fail={fail}")
    fail
}
"#;
    fs::write(&taut_path, taut_src).expect("write main.taut");

    let mut targets: Vec<(&str, &str)> = vec![("llvm", "O2")];
    if taut_kova::find_kova_binary().is_ok() {
        targets.push(("kova", "O0"));
        targets.push(("kova", "O3"));
    }

    for (backend, opt) in targets {
        let exe_path = dir.join(format!("bin_{}_{}", backend, opt));
        let build = Command::new(taut_bin())
            .env("TAUT_NO_CACHE", "1")
            .env("TAUT_NO_DISK_CACHE", "1")
            .args([
                "build",
                taut_path.to_str().unwrap(),
                "--backend",
                backend,
                "--opt",
                opt,
                "-o",
                exe_path.to_str().unwrap(),
            ])
            .output()
            .expect("invoke taut build");
        assert!(
            build.status.success(),
            "taut build --backend {} --opt {} failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            opt,
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&exe_path).output().expect("run compiled binary");
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success() && stdout.contains("fail=0"),
            "backend={} opt={} FAILED (code={:?}):\nstdout:\n{}\nstderr:\n{}",
            backend,
            opt,
            run.status.code(),
            stdout,
            stderr
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
