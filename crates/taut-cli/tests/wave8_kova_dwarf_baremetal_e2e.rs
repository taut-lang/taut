//! Wave 8B End-to-End Verification Suite:
//! 1. `--backend kova -g` DWARF v5 `dbg.var` (`--lib obj` at `-O0`/`-O2` + executable `.dSYM`),
//!    verified live with `xcrun llvm-dwarfdump --verify` (`No errors.`) and `--debug-info`
//!    (`DW_TAG_formal_parameter` + `DW_TAG_variable` + `DW_AT_location` `DW_OP_reg*` / `DW_OP_fbreg`).
//! 2. Bare-metal `@codegen.link_section`, `@codegen.naked`, `@codegen.used`, `asm_memory_barrier()`,
//!    and `raw_asm("nop")` / `raw_asm(".inst 0x...")` via `--backend kova --lib obj`, verified live
//!    with `xcrun otool -l` (`__text_boot` + `NO_DEAD_STRIP`) and `xcrun llvm-objdump -d`
//!    (0 prologue/epilogue on naked function).
//! 3. Safe `@ffi.repr(C)` opaque pointer boundary (`MutPtr[OpaqueHandle]`) + tight parse-loop
//!    user-defined non-POD enum reclamation (`TAUT_CHECK_LEAKS=1`, `live=0`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("taut_wave8b_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

#[test]
fn wave8b_kova_dwarf_v5_obj_and_exe_dwarfdump_verify() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping wave8b_kova_dwarf_v5_obj_and_exe_dwarfdump_verify: kova unavailable");
        return;
    }

    let src = r#"
pub fn typed_debug_kernel(count Int, scale Float, bias Int32) Int {
    var acc Int = count * 3
    let scaled Int = (scale.as!(Int)) + (bias.as!(Int))
    var i Int = 0
    while i < count {
        acc = acc + scaled + i
        i = i + 1
    }
    acc
}

pub fn main() Int {
    let res = typed_debug_kernel(5, 2.0, 4.as(Int32))
    if res == 55 {
        0
    } else {
        1
    }
}
"#;
    let dir = unique_tmp("dwarf_v5");
    let src_path = dir.join("dbg_kernel.taut");
    fs::write(&src_path, src).expect("write dbg_kernel.taut");

    // 1. `--backend kova -g --lib obj --opt O0` + `--emit-kir`
    let obj_o0 = dir.join("dbg_kernel_o0.o");
    let kir_o0 = dir.join("dbg_kernel_o0.kir");
    let out_o0 = Command::new(taut_bin())
        .args([
            "build",
            "--backend",
            "kova",
            "-g",
            "--opt",
            "O0",
            "--lib",
            "obj",
            "--emit-kir",
            kir_o0.to_str().unwrap(),
            src_path.to_str().unwrap(),
            "-o",
            obj_o0.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --backend kova -g --lib obj --opt O0");
    assert!(
        out_o0.status.success(),
        "kova -g --lib obj --opt O0 failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_o0.stdout),
        String::from_utf8_lossy(&out_o0.stderr)
    );
    let kir_txt = fs::read_to_string(&kir_o0).expect("read emitted KIR");
    assert!(
        kir_txt.contains("dbg.var \"count\" i64")
            && kir_txt.contains("dbg.var \"scale\" f64")
            && kir_txt.contains("dbg.var \"bias\" i32")
            && kir_txt.contains("dbg.var \"acc\" i64")
            && kir_txt.contains("dbg.var \"scaled\" i64"),
        "expected dbg.var param & local directives in KIR:\n{}",
        kir_txt
    );

    // 2. `--backend kova -g --lib obj --opt O2`
    let obj_o2 = dir.join("dbg_kernel_o2.o");
    let out_o2 = Command::new(taut_bin())
        .args([
            "build",
            "--backend",
            "kova",
            "-g",
            "--opt",
            "O2",
            "--lib",
            "obj",
            src_path.to_str().unwrap(),
            "-o",
            obj_o2.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --backend kova -g --lib obj --opt O2");
    assert!(
        out_o2.status.success(),
        "kova -g --lib obj --opt O2 failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_o2.stdout),
        String::from_utf8_lossy(&out_o2.stderr)
    );

    // 3. `--backend kova -g` executable build + execution
    let exe_p = dir.join("dbg_kernel_exe");
    let out_exe = Command::new(taut_bin())
        .args([
            "build",
            "--backend",
            "kova",
            "-g",
            "--opt",
            "O0",
            src_path.to_str().unwrap(),
            "-o",
            exe_p.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --backend kova -g exe");
    assert!(
        out_exe.status.success(),
        "kova -g exe failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_exe.stdout),
        String::from_utf8_lossy(&out_exe.stderr)
    );
    let run_out = Command::new(&exe_p).output().expect("run dbg_kernel_exe");
    assert!(
        run_out.status.success(),
        "dbg_kernel_exe failed: exit={:?}\nstdout={}\nstderr={}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );

    // 4. Live `xcrun llvm-dwarfdump --verify` & `--debug-info` inspection on macOS!
    #[cfg(target_os = "macos")]
    {
        for (label, target_path) in [("O0 .o", &obj_o0), ("O2 .o", &obj_o2)] {
            let ver = Command::new("xcrun")
                .args(["llvm-dwarfdump", "--verify", target_path.to_str().unwrap()])
                .output()
                .expect("run xcrun llvm-dwarfdump --verify");
            let ver_out = format!(
                "{}{}",
                String::from_utf8_lossy(&ver.stdout),
                String::from_utf8_lossy(&ver.stderr)
            );
            assert!(
                ver.status.success() && ver_out.contains("No errors."),
                "llvm-dwarfdump --verify failed on {}:\n{}",
                label,
                ver_out
            );

            let info = Command::new("xcrun")
                .args(["llvm-dwarfdump", "--debug-info", target_path.to_str().unwrap()])
                .output()
                .expect("run xcrun llvm-dwarfdump --debug-info");
            assert!(info.status.success(), "llvm-dwarfdump --debug-info failed on {}", label);
            let dump = String::from_utf8_lossy(&info.stdout);
            assert!(
                dump.contains("DW_TAG_formal_parameter")
                    && dump.contains("DW_TAG_variable")
                    && dump.contains("DW_AT_location")
                    && dump.contains("DW_OP_fbreg")
                    && (dump.contains("DW_OP_reg") || dump.contains("DW_OP_regx"))
                    && dump.contains("\"count\"")
                    && dump.contains("\"scale\"")
                    && dump.contains("\"acc\""),
                "expected DWARF v5 formal_parameter + variable DIEs with reg/fbreg locations on {}:\n{}",
                label,
                dump
            );
        }

        let dsym_path = dir.join("dbg_kernel_exe.dSYM");
        if dsym_path.exists() {
            let ver_dsym = Command::new("xcrun")
                .args(["llvm-dwarfdump", "--verify", dsym_path.to_str().unwrap()])
                .output()
                .expect("run xcrun llvm-dwarfdump --verify on .dSYM");
            let ver_out = format!(
                "{}{}",
                String::from_utf8_lossy(&ver_dsym.stdout),
                String::from_utf8_lossy(&ver_dsym.stderr)
            );
            assert!(
                ver_dsym.status.success() && ver_out.contains("No errors."),
                "llvm-dwarfdump --verify failed on .dSYM:\n{}",
                ver_out
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave8b_kova_baremetal_section_used_naked_and_inline_asm() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping wave8b_kova_baremetal_section_used_naked_and_inline_asm: kova unavailable");
        return;
    }

    let src = r#"
import std.ffi

@ffi.export("boot_stub")
@codegen.link_section(".text.boot")
@codegen.naked
@codegen.used
pub fn boot_stub() {
    unsafe {
        asm_memory_barrier()
        raw_asm("nop")
    }
}

@ffi.export("boot_fence_fn")
@codegen.link_section(".text.boot")
@codegen.used
pub fn boot_fence_fn() Int {
    unsafe {
        asm_memory_barrier()
        raw_asm("nop")
    }
    42
}
"#;
    let dir = unique_tmp("baremetal");
    let src_path = dir.join("boot.taut");
    let obj_path = dir.join("boot.o");
    let kir_path = dir.join("boot.kir");
    fs::write(&src_path, src).expect("write boot.taut");

    let build = Command::new(taut_bin())
        .args([
            "build",
            "--backend",
            "kova",
            "--lib",
            "obj",
            "--opt",
            "O2",
            "--emit-kir",
            kir_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
            "-o",
            obj_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --backend kova --lib obj for baremetal");
    assert!(
        build.status.success(),
        "kova baremetal build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    let kir_txt = fs::read_to_string(&kir_path).expect("read boot.kir");
    assert!(
        kir_txt.contains("fn.naked.used section \".text.boot\" @boot_stub() -> () cc(c) {")
            && kir_txt.contains("fn.used section \".text.boot\" @boot_fence_fn() -> (i64) cc(c) {")
            && kir_txt.contains("intrin.asm_barrier")
            && kir_txt.contains("intrin.asm_nop"),
        "expected native Kova PR #8 bare-metal KIR:\n{}",
        kir_txt
    );

    #[cfg(target_os = "macos")]
    {
        let otool = Command::new("xcrun")
            .args(["otool", "-lv", obj_path.to_str().unwrap()])
            .output()
            .expect("run xcrun otool -lv");
        assert!(otool.status.success(), "otool -lv failed");
        let otool_txt = String::from_utf8_lossy(&otool.stdout);
        assert!(
            otool_txt.contains("sectname __text_boot") && otool_txt.contains("NO_DEAD_STRIP"),
            "expected Mach-O custom section __text_boot and NO_DEAD_STRIP:\n{}",
            otool_txt
        );

        let objdump = Command::new("xcrun")
            .args(["llvm-objdump", "-d", obj_path.to_str().unwrap()])
            .output()
            .expect("run xcrun llvm-objdump -d");
        assert!(objdump.status.success(), "llvm-objdump -d failed");
        let dis = String::from_utf8_lossy(&objdump.stdout);
        let stub_start = dis
            .find("<_boot_stub>:")
            .unwrap_or_else(|| panic!("missing <_boot_stub> in disassembly:\n{}", dis));
        let rest = &dis[stub_start..];
        let stub_dis = match rest[12..].find("\n\n") {
            Some(end) => &rest[..12 + end],
            None => rest,
        };
        assert!(
            stub_dis.contains("nop")
                && stub_dis.contains("ret")
                && !stub_dis.contains("stp")
                && !stub_dis.contains("ldp")
                && !stub_dis.contains("sub\tsp")
                && !stub_dis.contains("push")
                && !stub_dis.contains("pop"),
            "naked <_boot_stub> must have 0 prologue/epilogue (nop; ret only):\n{}",
            stub_dis
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave8b_kova_opaque_repr_c_ptr_and_user_enum_parse_loop_reclaim() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping wave8b_kova_opaque_repr_c_ptr_and_user_enum_parse_loop_reclaim: kova unavailable");
        return;
    }

    let dir = unique_tmp("opaque_and_enum");
    let c_path = dir.join("opaque_helper.c");
    fs::write(
        &c_path,
        r#"
#include <stdlib.h>
#include <stdint.h>
typedef struct OpaqueHandle { int64_t val; } OpaqueHandle;
OpaqueHandle *w8_oh_new(int64_t v) {
    OpaqueHandle *h = (OpaqueHandle *)malloc(sizeof(OpaqueHandle));
    if (h) h->val = v;
    return h;
}
int64_t w8_oh_get(const OpaqueHandle *h) {
    return h ? h->val : -1;
}
void w8_oh_free(OpaqueHandle *h) {
    free(h);
}
"#,
    )
    .expect("write opaque_helper.c");

    let src = r#"
import std.ffi

@ffi.repr(C)
pub record OpaqueHandle {
    _opaque UInt8
}

@ffi.c_src("opaque_helper.c")
extern "C" fn w8_oh_new(v Int) MutPtr[OpaqueHandle]
extern "C" fn w8_oh_get(h Ptr[OpaqueHandle]) Int
extern "C" fn w8_oh_free(h MutPtr[OpaqueHandle])

enum ParseTok {
    Num(Int)
    Word(Text)
    End
}

fn next_tok(i Int) ParseTok {
    var out ParseTok = ParseTok.End
    if (i & 1) == 0 {
        out = ParseTok.Num(i)
    } else {
        out = ParseTok.Word("ab")
    }
    return out
}

pub fn main() Int {
    let h = unsafe { w8_oh_new(42) }
    let hv = unsafe { w8_oh_get(h.as(Ptr[OpaqueHandle])) }
    unsafe { w8_oh_free(h) }

    var total Int = hv
    var i Int = 0
    while i < 10000 {
        let tok = next_tok(i)
        match tok {
            ParseTok.Num(v) => { total = total + v }
            ParseTok.Word(s) => { total = total + s.len() }
            ParseTok.End => {}
        }
        i = i + 1
    }
    // hv=42 + sum(even 0..10000 = 24995000) + 5000*2 (10000) = 25005042
    if total == 25005042 {
        0
    } else {
        1
    }
}
"#;
    let src_path = dir.join("opaque_enum.taut");
    let bin_path = dir.join("opaque_enum_bin");
    fs::write(&src_path, src).expect("write opaque_enum.taut");

    let build = Command::new(taut_bin())
        .args([
            "build",
            "--backend",
            "kova",
            "--opt",
            "O2",
            src_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --backend kova for opaque_enum");
    assert!(
        build.status.success(),
        "kova opaque_enum build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&bin_path)
        .env("TAUT_CHECK_LEAKS", "1")
        .output()
        .expect("run opaque_enum_bin");
    assert!(
        run.status.success(),
        "opaque_enum_bin failed or leaked:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave8_kova_stack_array_ptr_of_and_mut_span_zero_smash() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping wave8_kova_stack_array_ptr_of_and_mut_span_zero_smash: kova unavailable");
        return;
    }

    let src = r#"
import std.mem as mem

pub fn main() Int {
    // 1. 64-byte stack array written through `MutPtr.of(buf)` + `MutSpan[UInt8]` (> 8 bytes)
    var guard_a Int = 1122334455
    var buf [UInt8; 64] = [0.as(UInt8); 64]
    var guard_b Int = 6677889900
    let p = unsafe { MutPtr.of(buf).as(MutPtr[UInt8]) }
    var sp = unsafe { mem.MutSpan[UInt8].from_raw(p, 64) }
    var i Int = 0
    while i < 64 {
        let ep = (sp.as_mut_ptr().as!(Int) + i).as(MutPtr[UInt8])
        unsafe { ep.write(((i * 7 + 13) & 255).as!(UInt8)) }
        i = i + 1
    }
    if guard_a != 1122334455 || guard_b != 6677889900 {
        return 10
    }
    let ro = unsafe { mem.Span[UInt8].from_raw(Ptr.of(buf).as(Ptr[UInt8]), 64) }
    if ro.len != 64 || sp.len != 64 {
        return 11
    }
    var j Int = 0
    while j < 64 {
        let want = ((j * 7 + 13) & 255).as!(UInt8)
        if buf[j] != want || ro.get_byte(j) != want || sp.get_byte(j) != want {
            return 12
        }
        j = j + 1
    }

    // 2. 128-byte `[Int; 16]` stack array written through `MutPtr.of(ints)`
    var guard_c Int = 99887766
    var ints [Int; 16] = [0; 16]
    var guard_d Int = 55443322
    let ip = unsafe { MutPtr.of(ints).as(MutPtr[Int]) }
    var k Int = 0
    while k < 16 {
        let ep = (ip.as!(Int) + k * 8).as(MutPtr[Int])
        unsafe { ep.write(k * 1000 + 7) }
        k = k + 1
    }
    if guard_c != 99887766 || guard_d != 55443322 {
        return 20
    }
    var m Int = 0
    while m < 16 {
        if ints[m] != m * 1000 + 7 {
            return 21
        }
        m = m + 1
    }

    // 3. 4 KiB stack I/O buffer `[UInt8; 4096]` written at head, middle, and tail via `MutPtr.of`
    var big [UInt8; 4096] = [0.as(UInt8); 4096]
    let bp = unsafe { MutPtr.of(big).as(MutPtr[UInt8]) }
    unsafe {
        bp.write(0xAA.as(UInt8))
        ((bp.as!(Int) + 2048).as(MutPtr[UInt8])).write(0xBB.as(UInt8))
        ((bp.as!(Int) + 4095).as(MutPtr[UInt8])).write(0xCC.as(UInt8))
    }
    if big[0] != 0xAA.as(UInt8) || big[2048] != 0xBB.as(UInt8) || big[4095] != 0xCC.as(UInt8) {
        return 30
    }
    0
}
"#;
    let dir = unique_tmp("stack_arr_ptr_of");
    let src_path = dir.join("stack_arr_ptr.taut");
    fs::write(&src_path, src).expect("write stack_arr_ptr.taut");

    for opt in ["O0", "O2"] {
        let bin_path = dir.join(format!("stack_arr_ptr_{opt}"));
        let kir_path = dir.join(format!("stack_arr_ptr_{opt}.kir"));
        let build = Command::new(taut_bin())
            .args([
                "build",
                "--backend",
                "kova",
                "--opt",
                opt,
                "--emit-kir",
                kir_path.to_str().unwrap(),
                src_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("build stack_arr_ptr with kova");
        assert!(
            build.status.success(),
            "kova {opt} stack_arr_ptr build failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let kir = fs::read_to_string(&kir_path).expect("read kir");
        assert!(
            kir.contains("= stack_slot.ptr<as0> 64, align 8")
                && kir.contains("= stack_slot.ptr<as0> 128, align 8")
                && kir.contains("= stack_slot.ptr<as0> 4096, align 8"),
            "expected contiguous non-.noescape stack_slots (64/128/4096B) in {opt} KIR"
        );
        let run = Command::new(&bin_path)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .expect("run stack_arr_ptr");
        assert!(
            run.status.success(),
            "stack_arr_ptr_{opt} failed (exit={:?}):\nstdout={}\nstderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave8_kova_multi_inout_methods_dyn_and_free_fns() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping wave8_kova_multi_inout_methods_dyn_and_free_fns: kova unavailable");
        return;
    }

    let src = r#"
import std.mem as mem

record Wallet {
    bal Int
    id Int
}

impl Wallet {
    pub fn transfer(inout self, inout dst Wallet, amt Int) Int {
        self.bal = self.bal - amt
        dst.bal = dst.bal + amt
        self.bal + dst.bal
    }

    pub fn bump_prim(inout self, inout acc Int) Int {
        self.bal = self.bal + 1
        acc = acc + self.bal
        acc
    }

    pub fn fill_span(inout self, inout dst mem.MutSpan[UInt8], byte UInt8) Int {
        self.bal = self.bal + 1
        let n = dst.len()
        let p = dst.as_mut_ptr()
        var i Int = 0
        while i < n {
            unsafe { ((p.as!(Int) + i).as(MutPtr[UInt8])).write(byte) }
            i = i + 1
        }
        n
    }
}

record Pair {
    left Wallet
    right Wallet
}

trait Transferable {
    fn move_into(inout self, inout dst Wallet, amt Int) Int
    fn fill_into(inout self, inout dst mem.MutSpan[UInt8], byte UInt8) Int
    fn add_to(inout self, inout acc Int) Int
}

impl Transferable for Wallet {
    fn move_into(inout self, inout dst Wallet, amt Int) Int {
        self.bal = self.bal - amt
        dst.bal = dst.bal + amt
        dst.bal
    }

    fn fill_into(inout self, inout dst mem.MutSpan[UInt8], byte UInt8) Int {
        self.bal = self.bal + 10
        let n = dst.len()
        if n > 0 {
            unsafe { dst.as_mut_ptr().write(byte) }
        }
        n
    }

    fn add_to(inout self, inout acc Int) Int {
        self.bal = self.bal + 5
        acc = acc + self.bal
        acc
    }
}

fn free_swap_int(inout a Int, inout b Int) {
    let t = a
    a = b
    b = t
}

fn free_swap_wallet(inout a Wallet, inout b Wallet) {
    let t = a
    a = b
    b = t
}

pub fn main() Int {
    // 1. Concrete impl methods: plain locals + aliased MVS CoW + primitive inout
    var a = Wallet { bal = 100, id = 1 }
    var b = Wallet { bal = 20, id = 2 }
    let s1 = a.transfer(b, 30)
    if s1 != 120 || a.bal != 70 || a.id != 1 || b.bal != 50 || b.id != 2 {
        return 1
    }
    let a_snap = a
    let b_snap = b
    let s2 = a.transfer(b, 10)
    if s2 != 120 || a.bal != 60 || b.bal != 60 || a_snap.bal != 70 || b_snap.bal != 50 {
        return 2
    }
    var acc Int = 5
    let r_acc = a.bump_prim(acc)
    if r_acc != 66 || acc != 66 || a.bal != 61 {
        return 3
    }

    // 2. Nested field projections (`pair.left.transfer(pair.right, ...)`)
    var pair = Pair {
        left = Wallet { bal = 50, id = 10 },
        right = Wallet { bal = 15, id = 20 },
    }
    let s3 = pair.left.transfer(pair.right, 12)
    if s3 != 65 || pair.left.bal != 38 || pair.left.id != 10 || pair.right.bal != 27 || pair.right.id != 20 {
        return 4
    }

    // 3. Concrete impl method taking `(inout self, inout dst MutSpan[UInt8])` backed by stack array
    var raw [UInt8; 32] = [0.as(UInt8); 32]
    var sp = unsafe { mem.MutSpan[UInt8].from_raw(MutPtr.of(raw).as(MutPtr[UInt8]), 32) }
    let wrote = a.fill_span(sp, 0x5A.as(UInt8))
    if wrote != 32 || sp.len != 32 || a.bal != 62 || raw[0] != 0x5A.as(UInt8) || raw[31] != 0x5A.as(UInt8) {
        return 5
    }

    // 4. `dyn Interface` methods with multiple `inout` params (record, MutSpan, primitive)
    var dt dyn Transferable = Wallet { bal = 200, id = 99 }
    var target = Wallet { bal = 40, id = 77 }
    let d1 = dt.move_into(target, 25)
    if d1 != 65 || target.bal != 65 || target.id != 77 {
        return 6
    }
    let d2 = dt.fill_into(sp, 0xA5.as(UInt8))
    if d2 != 32 || sp.len != 32 || raw[0] != 0xA5.as(UInt8) {
        return 7
    }
    // dt.bal is now 200 - 25 + 10 = 185; add_to adds 5 -> 190
    var dacc Int = 10
    let d3 = dt.add_to(dacc)
    if d3 != 200 || dacc != 200 {
        return 8
    }

    // 5. Free functions with multiple `inout` params
    var x Int = 11
    var y Int = 22
    free_swap_int(x, y)
    if x != 22 || y != 11 {
        return 9
    }
    free_swap_wallet(a, b)
    if a.id != 2 || a.bal != 60 || b.id != 1 || b.bal != 62 {
        return 10
    }
    0
}
"#;
    let dir = unique_tmp("multi_inout");
    let src_path = dir.join("multi_inout.taut");
    fs::write(&src_path, src).expect("write multi_inout.taut");

    for opt in ["O0", "O2"] {
        let bin_path = dir.join(format!("multi_inout_{opt}"));
        let build = Command::new(taut_bin())
            .args([
                "build",
                "--backend",
                "kova",
                "--opt",
                opt,
                src_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("build multi_inout with kova");
        assert!(
            build.status.success(),
            "kova {opt} multi_inout build failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&bin_path)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .expect("run multi_inout");
        assert!(
            run.status.success(),
            "multi_inout_{opt} failed (exit={:?}):\nstdout={}\nstderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave8_repr_int_enum_none_variant_does_not_hijack_option_none() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping wave8_repr_int_enum_none_variant_does_not_hijack_option_none: kova unavailable");
        return;
    }

    let src = r#"
import std.ffi
import std.text

@ffi.repr(UInt8)
pub enum ShiftKind {
    None = 0
    Lsl = 1
    Lsr = 2
}

@ffi.repr(UInt8)
pub enum Arch {
    Arm64 = 0
    Amd64 = 1
}

enum OtherTag {
    Empty
    Lsl(Int)
}

fn infer_arch_from_path(path Text) Arch {
    if path.contains("amd64") || path.contains("x86_64") {
        Arch.Amd64
    } else {
        Arch.Arm64
    }
}

fn find_none_or_some(flag Bool) Option[Int] {
    if flag { Some(41) } else { None }
}

fn make_other(v Int) OtherTag {
    if v > 0 { OtherTag.Lsl(v) } else { OtherTag.Empty }
}

pub fn main() Int {
    // 1. Exact p9ir reproducer: `Text.contains` returns `false` via `Text.find_from -> None`
    if infer_arch_from_path("testdata/add_arm64.s") != Arch.Arm64 {
        return 1
    }
    if infer_arch_from_path("testdata/add_amd64.s") != Arch.Amd64 {
        return 2
    }
    if infer_arch_from_path("foo_x86_64.s") != Arch.Amd64 {
        return 3
    }

    // 2. Qualified `@ffi.repr(UInt8)` enum variants still lower to their exact integer discriminants
    let sk = ShiftKind.None
    let sk_code = match sk {
        ShiftKind.None => 100
        ShiftKind.Lsl => 200
        ShiftKind.Lsr => 300
    }
    if sk_code != 100 || (ShiftKind.Lsl.as!(Int)) != 1 {
        return 4
    }

    // 3. Prelude `Option` (`None`, `Option.None`, `Some`) AND colliding non-repr `OtherTag.Lsl(Int)`
    //    stay intact and are NOT hijacked by `ShiftKind.None = 0` or `ShiftKind.Lsl = 1`.
    let o0 = find_none_or_some(false)
    let o1 = find_none_or_some(true)
    if o0.is_some() || !o1.is_some() {
        return 5
    }
    let v1 = match o1 {
        Some(x) => x + 1
        None => 0
    }
    if v1 != 42 {
        return 6
    }
    let v0 = match o0 {
        Option.Some(x) => x
        Option.None => 99
    }
    if v0 != 99 {
        return 7
    }
    let ot = match make_other(77) {
        OtherTag.Lsl(n) => n
        OtherTag.Empty => 0
    }
    if ot != 77 {
        return 8
    }
    0
}
"#;
    let dir = unique_tmp("repr_enum_none_hijack");
    let src_path = dir.join("repr_none.taut");
    fs::write(&src_path, src).expect("write repr_none.taut");

    for backend in ["kova", "llvm"] {
        let bin_path = dir.join(format!("repr_none_{backend}"));
        let build = Command::new(taut_bin())
            .args([
                "build",
                "--backend",
                backend,
                "--opt",
                "O2",
                src_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("build repr_none");
        assert!(
            build.status.success(),
            "{backend} repr_none build failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&bin_path)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .expect("run repr_none");
        assert!(
            run.status.success(),
            "{backend} repr_none failed (exit={:?}):\nstdout={}\nstderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
