//! Wave 7A Systems Language & Compiler Core End-to-End Verification Suite:
//! 1. True Zero-Heap Stack `[T; N]` (`[UInt8; 64]`, `[Int32; 8]`, `inout`, value-copy,
//!    embedded C-layout record fields, `@mem.align(64)`, `@mem.packed`, L0Fast bounds elision)
//!    across Verifier, Cranelift JIT, LLVM AOT, and Kova KIR (0 heap allocs, `live_objects == 0`).
//! 2. Bare-Metal Hardware Attributes (`@codegen.link_section`, `@codegen.naked`, `@codegen.used`)
//!    & D-01-compliant `raw_asm("...")` / `asm_memory_barrier()` (positive IR + negative controls).
//! 3. Single-Rule MVS Thread-Boundary Safety (`@mem.thread_local` + `Channel[T]` Send check).
//! 4. Binary/Compact `.tautmeta` Interface Summary (`taut check --emit-meta <file>`) roundtrip,
//!    private-body invariance, and fail-closed SHA-256 tamper rejection.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_wave7a_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

#[test]
fn wave7a_zero_heap_stack_arrays_and_mem_layout_across_jit_llvm_and_kova() {
    let src = r#"
import std.mem
import std.ffi

@ffi.repr(C)
@mem.align(64)
pub record CacheLine {
    tag UInt64
    payload [UInt8; 56]
}

@mem.packed
pub record PackedHdr {
    kind UInt8
    len  UInt32
    flag UInt8
}

@mem.no_heap
pub fn fill_buf(inout buf [UInt8; 64], base UInt8) {
    buf[0] = base
    buf[1] = (base.as!(Int) + 1).as!(UInt8)
    buf[63] = (base.as!(Int) + 7).as!(UInt8)
}

@mem.no_heap
pub fn stack_array_kernel(x Int) Int
    requires x >= 0 && x <= 100
{
    var buf [UInt8; 64] = [0.as(UInt8); 64]
    fill_buf(buf, (x + 10).as!(UInt8))
    // Value copy must preserve independent MVS semantics on the stack (zero heap alloc!)
    var copy [UInt8; 64] = buf
    copy[0] = 99.as(UInt8)

    var nums [Int32; 8] = [1.as(Int32), 2.as(Int32), 3.as(Int32), 4.as(Int32), 5.as(Int32), 6.as(Int32), 7.as(Int32), 8.as(Int32)]
    nums[3] = 40.as(Int32)

    var cl = CacheLine { tag = 7.as(UInt64), payload = [3.as(UInt8); 56] }
    cl.payload[55] = 12.as(UInt8)

    let sz_cl = size_of[CacheLine]().as!(Int)
    let al_cl = align_of[CacheLine]().as!(Int)
    let sz_pk = size_of[PackedHdr]().as!(Int)
    let al_pk = align_of[PackedHdr]().as!(Int)

    // Expected when x = 5:
    // buf[0]=15, buf[63]=22, copy[0]=99, nums[3]=40, nums[7]=8,
    // cl.payload[0]=3, cl.payload[55]=12, sz_cl=64, al_cl=64, sz_pk=6, al_pk=1
    (buf[0].as!(Int)) + (buf[63].as!(Int)) + (copy[0].as!(Int)) + (nums[3].as!(Int)) + (nums[7].as!(Int))
        + (cl.payload[0].as!(Int)) + (cl.payload[55].as!(Int)) + sz_cl + al_cl + sz_pk + al_pk
}

pub fn main() Int {
    stack_array_kernel(5)
}
"#;
    let expected: i64 = 15 + 22 + 99 + 40 + 8 + 3 + 12 + 64 + 64 + 6 + 1;
    assert_eq!(expected, 334);

    let dir = unique_tmp("stack_arr");
    let file = dir.join("stack_arr.taut");
    fs::write(&file, src).expect("write stack_arr.taut");

    let prog = taut_pkg::load_program_with_imports(&file).expect("load stack_arr.taut");
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok,
        "stack_array_kernel inside @mem.no_heap must verify cleanly, got: {:?}",
        rep.diagnostics
    );
    // L0Fast must statically discharge constant bounds on `buf[0]`, `nums[3]`, `cl.payload[55]`.
    assert!(
        rep.proofs
            .iter()
            .any(|p| p.tier == taut_verify::ProofTier::L0Fast && p.obligation.contains("bounds")),
        "expected L0Fast bounds proof for fixed stack array indexing"
    );

    // 1. Cranelift JIT execution + zero-leak RC check
    let jit = taut_codegen::JitProgram::compile_with_hir(
        &prog,
        Some(&rep.proved_safe_indices),
        rep.verified_hir(),
    )
    .expect("JIT compile stack_arr");
    taut_codegen::perceus::reset_stats();
    let jit_res = jit.call_0("main").expect("JIT run main");
    assert_eq!(jit_res, expected, "Cranelift JIT result mismatch");
    let st = taut_codegen::perceus::snapshot_stats();
    assert_eq!(
        st.live_objects, 0,
        "Cranelift JIT stack_array_kernel must have 0 live RC objects, got {}",
        st.live_objects
    );

    // 2. LLVM AOT IR inspection (ZERO heap `taut_cstruct_alloc` inside `stack_array_kernel` & `fill_buf`!)
    let mut llvm_opts = taut_llvm::llvm_aot::BuildOptions::default();
    llvm_opts.proved_safe_indices = rep.proved_safe_indices.clone();
    llvm_opts.proved_no_overflow = rep.mir.proved_no_overflow.clone();
    llvm_opts.verified_mir = Some(rep.mir.clone());
    let llvm_ir = taut_llvm::llvm_aot::emit_llvm_ir_with_build_options(&prog, &llvm_opts)
        .expect("emit LLVM IR for stack_arr");
    let kernel_ir_start = llvm_ir
        .find("@taut_fn_stack_array_kernel(")
        .expect("stack_array_kernel present in LLVM IR");
    let kernel_ir_end = llvm_ir[kernel_ir_start..]
        .find("\n}\n")
        .map(|o| kernel_ir_start + o + 3)
        .unwrap_or(llvm_ir.len());
    let kernel_ir = &llvm_ir[kernel_ir_start..kernel_ir_end];
    assert!(
        kernel_ir.contains("alloca { [5 x i64], [64 x i8] }")
            && kernel_ir.contains("alloca { [5 x i64], [8 x i32] }"),
        "expected typed stack array allocas in LLVM IR:\n{}",
        kernel_ir
    );
    assert!(
        !kernel_ir.contains("@taut_cstruct_alloc("),
        "stack_array_kernel inside @mem.no_heap must NOT call @taut_cstruct_alloc:\n{}",
        kernel_ir
    );
    assert!(
        !kernel_ir.contains("@taut_rt_panic("),
        "L0Fast-proved constant stack array indices must elide runtime OOB traps:\n{}",
        kernel_ir
    );

    // Build & run real LLVM AOT native binary via `taut build --backend llvm`
    let bin_llvm = dir.join("stack_arr_llvm");
    let b_out = Command::new(taut_bin())
        .args([
            "build",
            "--backend",
            "llvm",
            file.to_str().unwrap(),
            "-o",
            bin_llvm.to_str().unwrap(),
        ])
        .output()
        .expect("run taut build --backend llvm");
    assert!(
        b_out.status.success(),
        "LLVM AOT build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&b_out.stdout),
        String::from_utf8_lossy(&b_out.stderr)
    );
    let r_out = Command::new(&bin_llvm)
        .env("TAUT_CHECK_LEAKS", "1")
        .output()
        .expect("run stack_arr_llvm");
    assert!(
        r_out.status.success(),
        "LLVM AOT binary failed or leaked:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&r_out.stdout),
        String::from_utf8_lossy(&r_out.stderr)
    );

    // 3. Kova KIR lowering verification (`stack_slot.noescape.ptr<as0>` for local `[UInt8; 64]` & `[Int32; 8]`)
    let kova_src = r#"
import std.mem

@mem.no_heap
pub fn kova_stack_kernel(x Int) Int
    requires x >= 0 && x <= 50
{
    var buf [UInt8; 64] = [0.as(UInt8); 64]
    buf[0] = (x + 10).as!(UInt8)
    buf[63] = (x + 20).as!(UInt8)
    var copy [UInt8; 64] = buf
    copy[0] = 99.as(UInt8)
    var nums [Int32; 8] = [1.as(Int32), 2.as(Int32), 3.as(Int32), 4.as(Int32), 5.as(Int32), 6.as(Int32), 7.as(Int32), 8.as(Int32)]
    nums[3] = 40.as(Int32)
    (buf[0].as!(Int)) + (buf[63].as!(Int)) + (copy[0].as!(Int)) + (nums[3].as!(Int)) + (nums[7].as!(Int))
}

pub fn main() Int {
    kova_stack_kernel(5)
}
"#;
    let kova_file = dir.join("kova_stack.taut");
    fs::write(&kova_file, kova_src).expect("write kova_stack.taut");
    let kova_prog = taut_pkg::load_program_with_imports(&kova_file).expect("load kova_stack.taut");
    let kova_rep = taut_verify::check_program(&kova_prog);
    assert!(kova_rep.ok, "kova_stack must verify: {:?}", kova_rep.diagnostics);
    let mir_prog = taut_mir::lower_program_to_ssa_mir(&kova_prog, &taut_mir::MirProofHints {
        proved_safe_indices: kova_rep.proved_safe_indices.clone(),
        proved_no_overflow: kova_rep.mir.proved_no_overflow.clone(),
        ..Default::default()
    });
    let kir = taut_kova::emit_kir_from_mir(
        &mir_prog,
        &taut_kova::KirEmitOptions {
            module_name: "wave7_kova_stack".into(),
            root_fns: Some(vec!["main".into()]),
            ..Default::default()
        },
    )
    .expect("Kova KIR lowering for stack arrays");
    assert!(
        kir.kir_text.contains("stack_slot.noescape.ptr<as0> 64, align 8")
            && kir.kir_text.contains("stack_slot.noescape.ptr<as0> 32, align 8"),
        "expected Kova zero-heap stack_slot.noescape for [UInt8; 64] and [Int32; 8]:\n{}",
        kir.kir_text
    );
    if taut_kova::find_kova_binary().is_ok() {
        let kova_run = taut_kova::run_mir_with_kova(&mir_prog, "wave7_kova_stack", true)
            .expect("Kova native execution of stack_slot.noescape arrays");
        assert_eq!(kova_run.exit_code, 0, "kova stdout: {}", kova_run.stdout);
        assert!(
            kova_run.stdout.contains("main() => 187"),
            "expected Kova stack array kernel checksum 187, got stdout:\n{}",
            kova_run.stdout
        );
    }

    // 4. Negative control: non-power-of-two `@mem.align(12)` must fail closed with `E0806`
    let bad_align = taut_syntax::parse(
        r#"
@mem.align(12)
pub record BadAlign {
    x UInt64
}
"#,
    )
    .expect("parse bad_align");
    let bad_rep = taut_verify::check_program(&bad_align);
    assert!(
        !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0806"),
        "expected E0806 for @mem.align(12), got: {:?}",
        bad_rep.diagnostics
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave7a_bare_metal_hardware_attrs_and_contextual_inline_asm() {
    let good_src = r#"
import std.mem

@codegen.link_section(".rodata.boot")
@codegen.used
@static_global
pub var BOOT_MAGIC Int = 3735928559

@codegen.link_section(".text.boot")
@codegen.used
@mem.no_heap
pub fn boot_fence() Int {
    unsafe {
        raw_asm("nop")
        asm_memory_barrier()
    }
    42
}

@codegen.link_section(".text.isr")
@codegen.naked
@codegen.used
pub fn isr_stub() {
    unsafe {
        raw_asm("nop")
    }
}

pub fn main() Int {
    boot_fence()
}
"#;
    let dir = unique_tmp("bare_metal");
    let file = dir.join("bare_metal.taut");
    fs::write(&file, good_src).expect("write bare_metal.taut");
    let prog = taut_pkg::load_program_with_imports(&file).expect("load bare_metal.taut");
    let rep = taut_verify::check_program(&prog);
    assert!(
        rep.ok,
        "valid bare-metal attrs + unsafe raw_asm/asm_memory_barrier must pass: {:?}",
        rep.diagnostics
    );

    // 1. Verify LLVM IR emission: section, naked, @llvm.used, inline asm, compiler memory barrier
    // 1a. Explicit ELF target preserves ELF dotted section names verbatim.
    let mut elf_opts = taut_llvm::llvm_aot::BuildOptions::default();
    elf_opts.target_triple = Some("aarch64-unknown-none-elf".to_string());
    elf_opts.verified_mir = Some(rep.mir.clone());
    let llvm_ir = taut_llvm::llvm_aot::emit_llvm_ir_with_build_options(&prog, &elf_opts)
        .expect("emit ELF LLVM IR for bare_metal");
    assert!(
        llvm_ir.contains("section \".rodata.boot\""),
        "expected @static_global section \".rodata.boot\" in ELF LLVM IR:\n{}",
        llvm_ir
    );
    assert!(
        llvm_ir.contains("section \".text.boot\""),
        "expected fn section \".text.boot\" in ELF LLVM IR"
    );
    assert!(
        llvm_ir.contains("naked") && llvm_ir.contains("section \".text.isr\""),
        "expected naked fn attribute and .text.isr section in ELF LLVM IR"
    );
    assert!(
        llvm_ir.contains("@llvm.used = appending global")
            && llvm_ir.contains("@taut_static_BOOT_MAGIC")
            && llvm_ir.contains("@taut_fn_boot_fence")
            && llvm_ir.contains("@taut_fn_isr_stub"),
        "expected @llvm.used appending global preserving all @codegen.used symbols:\n{}",
        llvm_ir
    );
    assert!(
        llvm_ir.contains("call void asm sideeffect \"nop\", \"~{memory}\"()"),
        "expected LLVM inline asm for raw_asm(\"nop\")"
    );
    assert!(
        llvm_ir.contains("call void asm sideeffect \"\", \"~{memory}\"()"),
        "expected LLVM compiler barrier for asm_memory_barrier()"
    );
    // 1b. Darwin Mach-O target normalizes ELF-style section names to Mach-O `<seg>,<sect>` (DEF-74).
    let mut macho_opts = taut_llvm::llvm_aot::BuildOptions::default();
    macho_opts.target_triple = Some("arm64-apple-macosx14.0.0".to_string());
    macho_opts.verified_mir = Some(rep.mir.clone());
    let macho_ir = taut_llvm::llvm_aot::emit_llvm_ir_with_build_options(&prog, &macho_opts)
        .expect("emit Mach-O LLVM IR for bare_metal");
    assert!(
        macho_ir.contains("section \"__TEXT,__rodata_boot\"")
            && macho_ir.contains("section \"__TEXT,__text_boot\"")
            && macho_ir.contains("section \"__TEXT,__text_isr\""),
        "expected DEF-74 Mach-O normalized sections in Darwin LLVM IR:\n{}",
        macho_ir
    );

    // 2. Verify Kova KIR emission preserves section/used markers + barrier ops
    let kova_src = r#"
@codegen.link_section(".text.boot")
@codegen.used
pub fn kova_boot() Int {
    unsafe {
        raw_asm("nop")
        asm_memory_barrier()
    }
    7
}
"#;
    let kova_prog = taut_syntax::parse(kova_src).expect("parse kova_boot");
    let mir_prog = taut_mir::lower_program_to_ssa_mir(&kova_prog, &taut_mir::MirProofHints::default());
    let kir = taut_kova::emit_kir_from_mir(
        &mir_prog,
        &taut_kova::KirEmitOptions::default(),
    )
    .expect("Kova KIR lowering for bare-metal markers");
    assert!(
        kir.kir_text.contains("fn.used section \".text.boot\" @taut_fn_kova_boot(")
            && kir.kir_text.contains("intrin.asm_nop")
            && kir.kir_text.contains("intrin.asm_barrier"),
        "expected native Kova PR #8 section/used header and asm intrinsics:\n{}",
        kir.kir_text
    );

    // 3. Verify Cranelift JIT safe execution of boot_fence()
    let jit_src = r#"
import std.mem
@mem.no_heap
pub fn main() Int {
    unsafe {
        raw_asm("nop")
        asm_memory_barrier()
    }
    42
}
"#;
    let jit_file = dir.join("jit_asm.taut");
    fs::write(&jit_file, jit_src).expect("write jit_asm.taut");
    let jit_prog = taut_pkg::load_program_with_imports(&jit_file).expect("load jit_asm.taut");
    let jit_rep = taut_verify::check_program(&jit_prog);
    assert!(jit_rep.ok, "jit_asm verify: {:?}", jit_rep.diagnostics);
    let jit = taut_codegen::JitProgram::compile_with_hir(
        &jit_prog,
        Some(&jit_rep.proved_safe_indices),
        jit_rep.verified_hir(),
    )
    .expect("JIT compile jit_asm");
    assert_eq!(jit.call_0("main").expect("JIT run jit_asm"), 42);

    // 4. Negative controls (all must fail closed!)
    for (label, bad_src, expected_code) in [
        (
            "raw_asm outside unsafe",
            "pub fn f() { raw_asm(\"nop\") }\n",
            "E0800",
        ),
        (
            "asm_memory_barrier outside unsafe",
            "pub fn f() { asm_memory_barrier() }\n",
            "E0800",
        ),
        (
            "non-constant raw_asm template",
            "pub fn f(s Text) { unsafe { raw_asm(s) } }\n",
            "E0806",
        ),
        (
            "empty link_section",
            "@codegen.link_section(\"\")\npub fn f() Int { 0 }\n",
            "E0806",
        ),
        (
            "naked async fn",
            "@codegen.naked\npub async fn f() Int { 0 }\n",
            "E0806",
        ),
    ] {
        let p = taut_syntax::parse(bad_src).expect(label);
        let r = taut_verify::check_program(&p);
        assert!(
            !r.ok && r.diagnostics.iter().any(|d| d.code == expected_code),
            "negative control `{}` expected {}, got: {:?}",
            label,
            expected_code,
            r.diagnostics
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave7a_mvs_thread_local_and_channel_send_safety() {
    // 1. Positive control: normal MVS records, List, Bytes, Frozen pass thread_spawn & Channel with ZERO annotations!
    let good = taut_syntax::parse(
        r#"
pub record Packet {
    id Int
    data List[Int]
}

pub fn ok_mvs_concurrency(p Packet) Bool {
    let ch Channel[Packet] = Channel.bounded(4)
    let ok = ch.send(p)
    let _tid = thread_spawn(|| {
        let _x = p.id
        0
    })
    ok
}
"#,
    )
    .expect("parse good MVS concurrency");
    let good_rep = taut_verify::check_program(&good);
    assert!(
        good_rep.ok,
        "normal MVS record across Channel and thread_spawn must pass with zero annotations: {:?}",
        good_rep.diagnostics
    );

    // 2. Negative controls: `@mem.thread_local`, `Ptr`, and `Cell` rejected across thread_spawn & Channel!
    for (label, bad_src, expected_code) in [
        (
            "@mem.thread_local captured by thread_spawn",
            r#"
@mem.thread_local
pub record LocalHandle { fd Int }
pub fn bad(h LocalHandle) Int {
    thread_spawn(|| { h.fd })
}
"#,
            "E0810",
        ),
        (
            "@mem.thread_local in Channel[LocalHandle] declaration",
            r#"
@mem.thread_local
pub record LocalHandle { fd Int }
pub fn bad() {
    let _ch Channel[LocalHandle] = Channel.new()
}
"#,
            "E0810",
        ),
        (
            "@mem.thread_local in Channel[LocalHandle].bounded + send",
            r#"
@mem.thread_local
pub record LocalHandle { fd Int }
pub fn bad(h LocalHandle) Bool {
    let ch = Channel[LocalHandle].bounded(2)
    ch.send(h)
}
"#,
            "E0810",
        ),
        (
            "nested @mem.thread_local inside wrapper record over Channel",
            r#"
@mem.thread_local
pub record LocalHandle { fd Int }
pub record Wrapper { inner LocalHandle }
pub fn bad(w Wrapper) Bool {
    let ch = Channel[Wrapper].bounded(2)
    ch.send(w)
}
"#,
            "E0810",
        ),
        (
            "Channel[Ptr[UInt8]] outside unsafe",
            r#"
pub fn bad() {
    let _ch Channel[Ptr[UInt8]] = Channel.new()
}
"#,
            "E0810",
        ),
        (
            "Channel[Cell[Int]] non-Send Cell",
            r#"
pub fn bad() {
    let _ch Channel[Cell[Int]] = Channel.new()
}
"#,
            "E0611",
        ),
    ] {
        let p = taut_syntax::parse(bad_src).expect(label);
        let r = taut_verify::check_program(&p);
        assert!(
            !r.ok && r.diagnostics.iter().any(|d| d.code == expected_code),
            "negative control `{}` expected {}, got: {:?}",
            label,
            expected_code,
            r.diagnostics
        );
    }

    // 3. Real stdlib `@mem.thread_local` types (`mem.ScratchArena` & `mem.AllocScope`) via full package loader!
    let dir = unique_tmp("stdlib_tls");
    for (idx, (label, bad_src)) in [
        (
            "std.mem.ScratchArena rejected over Channel",
            "import std.mem\npub fn bad() {\n    let _ch Channel[mem.ScratchArena] = Channel.new()\n}\n",
        ),
        (
            "std.mem.ScratchArena rejected across thread_spawn",
            "import std.mem\npub fn bad() Int {\n    let a = mem.ScratchArena.with_capacity(64)\n    thread_spawn(|| { let u = a.used(); a.release(); u })\n}\n",
        ),
        (
            "std.mem.AllocScope rejected over Channel",
            "import std.mem\npub fn bad() {\n    let _ch Channel[mem.AllocScope] = Channel.new()\n}\n",
        ),
    ]
    .iter()
    .enumerate()
    {
        let f = dir.join(format!("tls_neg_{}.taut", idx));
        fs::write(&f, bad_src).expect("write tls neg");
        let p = taut_pkg::load_program_with_imports(&f).expect(label);
        let r = taut_verify::check_program(&p);
        assert!(
            !r.ok && r.diagnostics.iter().any(|d| d.code == "E0810"),
            "stdlib negative control `{}` expected E0810, got: {:?}",
            label,
            r.diagnostics
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave7a_cli_emit_meta_roundtrip_private_invariance_and_tamper_rejection() {
    let dir = unique_tmp("emit_meta");
    let src_v1 = r#"
import std.mem
import std.ffi

@ffi.repr(C)
@mem.align(64)
pub record RingHdr {
    head UInt64
    tail UInt64
    pad  [UInt8; 48]
}

@mem.thread_local
pub record ThreadCtx {
    tid Int
}

fn private_impl_detail(x Int) Int {
    x + 10
}

@codegen.link_section(".text.hot")
@codegen.used
@mem.no_heap
pub fn fast_add(a Int, b Int) Int
    requires a >= 0 && a <= 1000 && b >= 0 && b <= 1000
    ensures result >= 0
{
    a + b
}

pub fn entry_api(x Int) Int
    requires x >= 0 && x <= 100
{
    private_impl_detail(x)
}
"#;
    let file = dir.join("ring_pkg.taut");
    let meta1 = dir.join("ring_pkg_v1.tautmeta");
    let meta2 = dir.join("ring_pkg_v2.tautmeta");
    fs::write(&file, src_v1).expect("write v1");

    let out1 = Command::new(taut_bin())
        .args([
            "check",
            file.to_str().unwrap(),
            "--emit-meta",
            meta1.to_str().unwrap(),
        ])
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .output()
        .expect("run taut check --emit-meta v1");
    assert!(
        out1.status.success(),
        "taut check --emit-meta v1 failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr)
    );

    let m1 = taut_verify::read_pkg_meta_verified(&meta1).expect("read verified v1 .tautmeta");
    assert_eq!(m1.package_name, "ring_pkg");
    let rh = m1.records.iter().find(|r| r.name == "RingHdr").expect("RingHdr in meta");
    assert_eq!(rh.size_bytes, Some(64));
    assert_eq!(rh.align_bytes, Some(64));
    assert!(!rh.is_thread_local);
    let tc = m1.records.iter().find(|r| r.name == "ThreadCtx").expect("ThreadCtx in meta");
    assert!(tc.is_thread_local);
    let fa = m1.fns.iter().find(|f| f.name == "fast_add").expect("fast_add in meta");
    assert!(fa.is_no_heap);
    assert!(fa.is_used);
    assert_eq!(fa.link_section.as_deref(), Some(".text.hot"));
    assert!(
        m1.fns.iter().all(|f| f.name != "private_impl_detail"),
        "private helper must NOT be exported in .tautmeta"
    );

    // Edit ONLY private function body -> `public_interface_digest` MUST stay identical!
    let src_v2 = src_v1.replace("x + 10", "x + 25");
    fs::write(&file, src_v2).expect("write v2");
    let out2 = Command::new(taut_bin())
        .args([
            "check",
            file.to_str().unwrap(),
            "--emit-meta",
            meta2.to_str().unwrap(),
        ])
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .output()
        .expect("run taut check --emit-meta v2");
    assert!(out2.status.success(), "taut check --emit-meta v2 failed");
    let m2 = taut_verify::read_pkg_meta_verified(&meta2).expect("read verified v2 .tautmeta");
    assert_eq!(
        m1.public_interface_digest, m2.public_interface_digest,
        "editing a private function body must NOT change `.tautmeta` public_interface_digest"
    );

    // Tamper 1 byte of `.tautmeta` -> MUST fail closed with SHA-256 mismatch!
    let mut raw = fs::read(&meta1).expect("read raw bytes");
    let last = raw.len() - 1;
    raw[last] ^= 0xFF;
    let tampered = dir.join("tampered.tautmeta");
    fs::write(&tampered, &raw).expect("write tampered");
    let err = taut_verify::read_pkg_meta_verified(&tampered)
        .expect_err("tampered .tautmeta MUST be rejected fail-closed");
    assert!(
        err.contains("SHA-256 mismatch"),
        "expected SHA-256 mismatch error, got: {}",
        err
    );

    let _ = fs::remove_dir_all(&dir);
}
