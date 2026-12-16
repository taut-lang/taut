//! Taut Language Wave 3 (`D-61`) End-to-End Test Suite:
//! 1. `trait`, `impl Trait for T`, supertraits, associated types, generic bounds `T: Trait`,
//!    `dyn Trait` dynamic dispatch, `taut fmt` roundtrip, and `interface` reused as a regular
//!    identifier across MIR, JIT, LLVM AOT, and (when installed) Kova AOT.
//! 2. Negative control: legacy `[pub|pub(pkg)] interface Name { ... }` fails closed with an
//!    actionable parse diagnostic pointing to `trait` and `dyn Trait`.
//! 3. 64-bit freestanding micro-OS targets (`riscv64-freestanding`, `aarch64-freestanding`,
//!    `x86_64-freestanding`): `taut check --target` with `@target(os = "freestanding", arch = ...)`
//!    plus `taut build --lib obj --no-runtime` emitting valid ELF64 relocatable objects
//!    (`EM_RISCV = 243`, `EM_AARCH64 = 183`, `EM_X86_64 = 62`) with `.text.boot` and ZERO
//!    undefined runtime/libc symbols (`_taut_*`, `taut_*`, `malloc`, `free`, `abort`, `printf`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_wave3_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

struct Elf64Summary {
    e_type: u16,
    e_machine: u16,
    sections: Vec<String>,
    defined_syms: Vec<String>,
    undefined_syms: Vec<String>,
}

fn read_cstr(buf: &[u8], off: usize) -> String {
    if off >= buf.len() {
        return String::new();
    }
    let end = buf[off..]
        .iter()
        .position(|&b| b == 0)
        .map(|p| off + p)
        .unwrap_or(buf.len());
    String::from_utf8_lossy(&buf[off..end]).into_owned()
}

fn parse_elf64_object(bytes: &[u8]) -> Elf64Summary {
    assert!(bytes.len() >= 64, "ELF64 file too small: {} bytes", bytes.len());
    assert_eq!(&bytes[0..4], b"\x7fELF", "missing ELF magic");
    assert_eq!(bytes[4], 2, "expected ELFCLASS64 (2), got {}", bytes[4]);
    assert_eq!(bytes[5], 1, "expected ELFDATA2LSB (1), got {}", bytes[5]);

    let e_type = u16::from_le_bytes([bytes[16], bytes[17]]);
    let e_machine = u16::from_le_bytes([bytes[18], bytes[19]]);
    let e_shoff = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize;
    let e_shentsize = u16::from_le_bytes([bytes[58], bytes[59]]) as usize;
    let e_shnum = u16::from_le_bytes([bytes[60], bytes[61]]) as usize;
    let e_shstrndx = u16::from_le_bytes([bytes[62], bytes[63]]) as usize;

    assert!(e_shentsize >= 64, "unexpected e_shentsize={}", e_shentsize);
    assert!(
        e_shoff + e_shentsize * e_shnum <= bytes.len(),
        "ELF section header table out of bounds"
    );

    let sh_slice = |idx: usize| -> &[u8] {
        let start = e_shoff + idx * e_shentsize;
        &bytes[start..start + e_shentsize]
    };

    let mut sections = Vec::new();
    if e_shstrndx < e_shnum {
        let shstr = sh_slice(e_shstrndx);
        let str_off = u64::from_le_bytes(shstr[24..32].try_into().unwrap()) as usize;
        let str_sz = u64::from_le_bytes(shstr[32..40].try_into().unwrap()) as usize;
        let shstr_bytes = &bytes[str_off..str_off + str_sz];
        for i in 0..e_shnum {
            let sh = sh_slice(i);
            let name_off = u32::from_le_bytes(sh[0..4].try_into().unwrap()) as usize;
            let name = read_cstr(shstr_bytes, name_off);
            if !name.is_empty() {
                sections.push(name);
            }
        }
    }

    let mut defined_syms = Vec::new();
    let mut undefined_syms = Vec::new();
    for i in 0..e_shnum {
        let sh = sh_slice(i);
        let sh_type = u32::from_le_bytes(sh[4..8].try_into().unwrap());
        if sh_type != 2 {
            // SHT_SYMTAB == 2
            continue;
        }
        let sym_off = u64::from_le_bytes(sh[24..32].try_into().unwrap()) as usize;
        let sym_sz = u64::from_le_bytes(sh[32..40].try_into().unwrap()) as usize;
        let sh_link = u32::from_le_bytes(sh[40..44].try_into().unwrap()) as usize;
        let sym_entsize = u64::from_le_bytes(sh[56..64].try_into().unwrap()) as usize;
        assert!(sym_entsize >= 24 && sh_link < e_shnum);

        let str_sh = sh_slice(sh_link);
        let str_off = u64::from_le_bytes(str_sh[24..32].try_into().unwrap()) as usize;
        let str_sz = u64::from_le_bytes(str_sh[32..40].try_into().unwrap()) as usize;
        let strtab = &bytes[str_off..str_off + str_sz];

        let count = sym_sz / sym_entsize;
        for si in 0..count {
            let off = sym_off + si * sym_entsize;
            let ent = &bytes[off..off + sym_entsize];
            let st_name = u32::from_le_bytes(ent[0..4].try_into().unwrap()) as usize;
            let st_shndx = u16::from_le_bytes(ent[6..8].try_into().unwrap());
            if st_name == 0 {
                continue;
            }
            let sym_name = read_cstr(strtab, st_name);
            if sym_name.is_empty() {
                continue;
            }
            if st_shndx == 0 {
                undefined_syms.push(sym_name);
            } else {
                defined_syms.push(sym_name);
            }
        }
    }

    Elf64Summary {
        e_type,
        e_machine,
        sections,
        defined_syms,
        undefined_syms,
    }
}

#[test]
fn wave3_trait_impl_generic_bounds_dyn_and_interface_ident_four_backends() {
    let src = r#"pub trait Scaler {
    pure fn scale(self, x Int) Int
        requires x >= 0
        ensures result >= x
}

pub trait TaggedScaler: Scaler {
    pure fn tag_id(self) Int
}

pub trait Combiner {
    type Out
    pure fn combine(self, a Int, b Int) Self.Out
}

pub record Linear {
    bias Int where self >= 0
}

pub record Nic {
    interface Int
}

impl Scaler for Linear {
    pure fn scale(self, x Int) Int
        requires x >= 0
        ensures result >= x
    {
        x + self.bias
    }
}

impl TaggedScaler for Linear {
    pure fn tag_id(self) Int {
        7
    }
}

impl Combiner for Linear {
    type Out = Int
    pure fn combine(self, a Int, b Int) Int {
        a + b + self.bias
    }
}

pub fn apply_generic[T TaggedScaler](s T, v Int) Int
    requires v >= 0
    ensures result >= v
{
    let scaled = s.scale(v)
    if s.tag_id() == 7 {
        scaled
    } else {
        v
    }
}

pub fn apply_dyn(s dyn Scaler, v Int) Int
    requires v >= 0
    ensures result >= v
{
    s.scale(v)
}

pub fn main() Int {
    let interface = 42
    let nic = Nic { interface = interface }
    let lin = Linear { bias = 10 }
    let g = apply_generic(lin, 5)
    let d = apply_dyn(lin, 8)
    let c = lin.combine(1, 2)
    // g=15, d=18, c=13, nic.interface=42 -> 88
    if g == 15 && d == 18 && c == 13 && nic.interface == 42 {
        0
    } else {
        1
    }
}
"#;
    let dir = unique_tmp("trait_4backends");
    let src_path = dir.join("trait_demo.taut");
    fs::write(&src_path, src).expect("write trait_demo.taut");

    // 1. Verify `taut check` passes
    let chk = Command::new(taut_bin())
        .args(["check", src_path.to_str().unwrap()])
        .output()
        .expect("run taut check");
    assert!(
        chk.status.success(),
        "taut check failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. Verify `taut fmt` preserves `trait` / `dyn Scaler` idempotently and parses cleanly
    let fmt1 = taut_syntax::format_taut_source(src);
    let fmt2 = taut_syntax::format_taut_source(&fmt1);
    assert_eq!(fmt1, fmt2, "taut fmt must be idempotent on trait/dyn syntax");
    assert!(
        fmt1.contains("pub trait Scaler") && fmt1.contains("dyn Scaler"),
        "formatted output must preserve trait and dyn syntax:\n{}",
        fmt1
    );
    taut_syntax::parse(&fmt1).expect("formatted trait source must parse cleanly");

    // 3. Execute full `trait` + `dyn Trait` program on JIT and LLVM AOT
    for backend in ["jit", "aot"] {
        let run = Command::new(taut_bin())
            .args([
                "run",
                "--backend",
                backend,
                src_path.to_str().unwrap(),
            ])
            .output()
            .unwrap_or_else(|e| panic!("run --backend {} failed: {}", backend, e));
        assert!(
            run.status.success(),
            "taut run --backend {} failed:\nstdout={}\nstderr={}",
            backend,
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
    }

    // 3b. Execute static `trait` + supertrait + associated types + generic bound + `interface` ident on MIR
    let mir_src = r#"pub trait Scaler {
    pure fn scale(self, x Int) Int
        requires x >= 0
        ensures result >= x
}

pub trait TaggedScaler: Scaler {
    pure fn tag_id(self) Int
}

pub trait Combiner {
    type Out
    pure fn combine(self, a Int, b Int) Self.Out
}

pub record Linear {
    bias Int where self >= 0
}

pub record Nic {
    interface Int
}

impl Scaler for Linear {
    pure fn scale(self, x Int) Int
        requires x >= 0
        ensures result >= x
    {
        x + self.bias
    }
}

impl TaggedScaler for Linear {
    pure fn tag_id(self) Int { 7 }
}

impl Combiner for Linear {
    type Out = Int
    pure fn combine(self, a Int, b Int) Int { a + b + self.bias }
}

pub fn apply_generic[T TaggedScaler](s T, v Int) Int
    requires v >= 0
    ensures result >= v
{
    if s.tag_id() == 7 { s.scale(v) } else { v }
}

pub fn main() Int {
    let interface = 42
    let nic = Nic { interface = interface }
    let lin = Linear { bias = 10 }
    if apply_generic(lin, 5) == 15 && lin.combine(1, 2) == 13 && nic.interface == 42 {
        0
    } else {
        1
    }
}
"#;
    let mir_path = dir.join("trait_static_mir.taut");
    fs::write(&mir_path, mir_src).expect("write trait_static_mir.taut");
    let run_mir = Command::new(taut_bin())
        .args(["run", "--backend", "mir", mir_path.to_str().unwrap()])
        .output()
        .expect("run --backend mir");
    assert!(
        run_mir.status.success(),
        "taut run --backend mir failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&run_mir.stdout),
        String::from_utf8_lossy(&run_mir.stderr)
    );

    // 4. Execute on Kova AOT when installed
    if taut_kova::is_kova_available() {
        let bin_path = dir.join("trait_demo_kova");
        let build = Command::new(taut_bin())
            .args([
                "build",
                "--backend",
                "kova",
                src_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("taut build --backend kova");
        assert!(
            build.status.success(),
            "kova build failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let exec = Command::new(&bin_path)
            .env("TAUT_CHECK_LEAKS", "1")
            .output()
            .expect("exec kova trait binary");
        assert!(
            exec.status.success(),
            "kova trait binary failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&exec.stdout),
            String::from_utf8_lossy(&exec.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave3_legacy_interface_item_fails_closed_with_trait_migration_diagnostic() {
    let cases = [
        ("pub_interface", "pub interface Legacy {\n    fn run(self) Int\n}\n"),
        ("priv_interface", "interface Legacy {\n    fn run(self) Int\n}\n"),
        ("pub_pkg_interface", "pub(pkg) interface Legacy {\n    fn run(self) Int\n}\n"),
    ];
    let dir = unique_tmp("legacy_iface_neg");
    for (tag, src) in cases {
        let p = dir.join(format!("{}.taut", tag));
        fs::write(&p, src).expect("write legacy test");
        let out = Command::new(taut_bin())
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("run taut check on legacy interface");
        assert!(
            !out.status.success(),
            "{}: legacy `interface` item MUST fail closed",
            tag
        );
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            combined.contains("interface") && combined.contains("trait") && combined.contains("dyn Trait"),
            "{}: expected actionable migration diagnostic mentioning 'interface', 'trait', and 'dyn Trait', got:\n{}",
            tag,
            combined
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave3_freestanding_64bit_targets_check_and_elf64_zero_runtime_symbols() {
    let kernel_src = r#"import std.ffi
import std.mem

pub type PhysAddr = UInt64

@ffi.repr(UInt64)
pub record Pte {
    valid UInt64: 1
    read UInt64: 1
    write UInt64: 1
    exec UInt64: 1
    ppn UInt64: 44
    rsv UInt64: 16
}

@target(os = "freestanding", arch = "riscv64")
@mem.no_heap
pub pure fn arch_magic() Int64 {
    243.as(Int64)
}

@target(os = "freestanding", arch = "aarch64")
@mem.no_heap
pub pure fn arch_magic() Int64 {
    183.as(Int64)
}

@target(os = "freestanding", arch = "x86_64")
@mem.no_heap
pub pure fn arch_magic() Int64 {
    62.as(Int64)
}

@ffi.export
@codegen.link_section(".text.boot")
@codegen.used
@mem.no_heap
pub fn keel_boot_init(mmio_addr UInt64, frame_ppn UInt64) Int64 {
    let pa = PhysAddr.from(mmio_addr)
    let banner = c"keel-boot"
    let sig = b"KEEL\x00\x01"
    let pte = Pte {
        valid = 1.as(UInt64),
        read = 1.as(UInt64),
        write = 1.as(UInt64),
        exec = 0.as(UInt64),
        ppn = frame_ppn & (0xFFFFFFFFFFF.as(UInt64)),
        rsv = 0.as(UInt64),
    }
    let pte_bits = pte.raw()
    var acc UInt64 = 0.as(UInt64)
    unsafe {
        if mmio_addr != (0.as(UInt64)) {
            let reg = pa.raw().as(MutPtr[UInt64])
            reg.write_volatile(pte_bits)
            atomic_fence(4)
            acc = reg.read_volatile()
        }
        let b0 = banner.read().as!(UInt64)
        acc = wrapping { acc + b0 }
    }
    let sig_len = sig.len().as!(Int64)
    let sig0 = sig[0].as!(Int64)
    // DEF-77: 512-byte zero-initialized stack array must NEVER cause LLVM `-O2`
    // `LoopIdiomRecognize` to synthesize an undefined external `call @memset`!
    var scratch [UInt8; 512] = [0.as(UInt8); 512]
    scratch[0] = (mmio_addr & (255.as(UInt64))).as!(UInt8)
    let scratch_chk = (scratch[0].as!(Int64)) + (scratch[511].as!(Int64))
    let arch = arch_magic()
    wrapping { (acc.as!(Int64)) + sig_len + sig0 + scratch_chk + arch }
}
"#;
    let dir = unique_tmp("freestanding_64");
    let src_path = dir.join("keel_boot.taut");
    fs::write(&src_path, kernel_src).expect("write keel_boot.taut");

    let targets: &[(&str, u16)] = &[
        ("riscv64-freestanding", 243), // EM_RISCV
        ("aarch64-freestanding", 183), // EM_AARCH64
        ("x86_64-freestanding", 62),   // EM_X86_64
    ];

    let forbidden_prefixes = ["_taut_", "taut_", "kova_rt_", "__kova_"];
    let forbidden_exact = [
        "malloc", "free", "calloc", "realloc", "abort", "printf", "puts", "exit", "memcpy",
        "memset",
    ];

    let assert_clean_elf64 = |backend: &str, target: &str, expected_machine: u16, obj_path: &PathBuf| {
        let bytes = fs::read(obj_path)
            .unwrap_or_else(|e| panic!("read {} {} obj failed: {}", backend, target, e));
        let elf = parse_elf64_object(&bytes);
        assert_eq!(elf.e_type, 1, "{} {}: expected ET_REL (1)", backend, target);
        assert_eq!(
            elf.e_machine, expected_machine,
            "{} {}: unexpected e_machine",
            backend, target
        );
        assert!(
            elf.defined_syms.iter().any(|s| s == "keel_boot_init"),
            "{} {}: expected defined symbol `keel_boot_init`, got {:?}",
            backend,
            target,
            elf.defined_syms
        );
        assert!(
            elf.sections.iter().any(|s| s == ".text.boot"),
            "{} {}: expected `.text.boot` section, got {:?}",
            backend,
            target,
            elf.sections
        );
        for sym in &elf.undefined_syms {
            let bad = forbidden_prefixes.iter().any(|p| sym.starts_with(p))
                || forbidden_exact.contains(&sym.as_str());
            assert!(
                !bad,
                "{} {}: freestanding --no-runtime object has forbidden undefined runtime symbol `{}` (all undef: {:?})",
                backend,
                target,
                sym,
                elf.undefined_syms
            );
        }
        assert!(
            elf.undefined_syms.is_empty(),
            "{} {}: expected ZERO undefined symbols in self-contained freestanding kernel, got {:?}",
            backend,
            target,
            elf.undefined_syms
        );
    };

    let mut llvm_tested = 0usize;
    for &(target, expected_machine) in targets {
        // 1. `taut check --target <target>` MUST succeed cleanly
        let chk = Command::new(taut_bin())
            .args([
                "check",
                src_path.to_str().unwrap(),
                "--target",
                target,
            ])
            .output()
            .unwrap_or_else(|e| panic!("taut check --target {} failed: {}", target, e));
        assert!(
            chk.status.success(),
            "taut check --target {} failed:\nstdout={}\nstderr={}",
            target,
            String::from_utf8_lossy(&chk.stdout),
            String::from_utf8_lossy(&chk.stderr)
        );

        // 2. `--backend kova --lib obj --no-runtime` when Kova is available
        if taut_kova::is_kova_available() {
            let obj_kova = dir.join(format!("keel_kova_{}.o", target));
            let build = Command::new(taut_bin())
                .args([
                    "build",
                    src_path.to_str().unwrap(),
                    "--target",
                    target,
                    "--backend",
                    "kova",
                    "--lib",
                    "obj",
                    "--no-runtime",
                    "-o",
                    obj_kova.to_str().unwrap(),
                ])
                .output()
                .unwrap_or_else(|e| panic!("kova build {} failed: {}", target, e));
            assert!(
                build.status.success(),
                "kova build --target {} --lib obj --no-runtime failed:\nstdout={}\nstderr={}",
                target,
                String::from_utf8_lossy(&build.stdout),
                String::from_utf8_lossy(&build.stderr)
            );
            assert_clean_elf64("kova", target, expected_machine, &obj_kova);
        }

        // 3. `--backend llvm --lib obj --no-runtime --opt O2` (DEF-77: must emit 0 `@memset` / 0 undef at `-O2`;
        //    skip gracefully only if host clang lacks that target backend, e.g. Apple Clang without RISCV)
        let obj_llvm = dir.join(format!("keel_llvm_{}.o", target));
        let build_llvm = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--target",
                target,
                "--backend",
                "llvm",
                "--opt",
                "O2",
                "--lib",
                "obj",
                "--no-runtime",
                "-o",
                obj_llvm.to_str().unwrap(),
            ])
            .output()
            .unwrap_or_else(|e| panic!("llvm build {} failed: {}", target, e));
        if build_llvm.status.success() {
            assert_clean_elf64("llvm", target, expected_machine, &obj_llvm);
            llvm_tested += 1;
        } else {
            let stderr = String::from_utf8_lossy(&build_llvm.stderr);
            let missing_backend = stderr.contains("No available targets are compatible with triple")
                || stderr.contains("unsupported option '-march=rv64gc'")
                || stderr.contains("unknown target triple");
            assert!(
                missing_backend,
                "llvm build --target {} --lib obj --no-runtime failed unexpectedly:\nstdout={}\nstderr={}",
                target,
                String::from_utf8_lossy(&build_llvm.stdout),
                stderr
            );
        }
    }
    assert!(
        llvm_tested >= 2,
        "expected host LLVM/clang to emit ELF64 for at least aarch64-freestanding and x86_64-freestanding (got {})",
        llvm_tested
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn keel_def63_to_def71_freestanding_and_bitfield_regression_gate() {
    let dir = unique_tmp("keel_def63_71");

    // Combines DEF-63 (auto `.tag()` in `@mem.no_heap`), DEF-64 (uncalled `from_tag`/`name`
    // pruned on `--lib obj --no-runtime`), DEF-65 (user `task_spawn` shadows CORE_SYSCALLS),
    // DEF-66 (L1 QF_BV proof on `let pte = Sv39Pte { ... }; pte.raw()`), DEF-67 (cross-target
    // ELF64 `--lib static --no-runtime` non-empty archive), DEF-68 (`riscv64-freestanding`
    // `-mcmodel=medany`), and DEF-71 (`--export-lean4` bitfield `.raw()` alongside `@distinct`).
    let src = r#"import std.ffi
import std.mem

pub type PhysAddr = UInt64

@ffi.repr(UInt8)
pub enum KernelErr {
    Ok = 0,
    Denied = 1,
    DoubleFree = 2,
}

@ffi.repr(UInt64)
pub record Sv39Pte {
    valid UInt64 : 1,
    read UInt64 : 1,
    write UInt64 : 1,
    exec UInt64 : 1,
    ppn UInt64 : 44,
    reserved UInt64 : 16,
}

@mem.no_heap
pub pure fn sv39_pte_record_raw(ppn UInt64, r Bool, w Bool, x Bool) UInt64
    requires !(w && x)
    ensures ((result & (4 as UInt64)) == (0 as UInt64)) || ((result & (8 as UInt64)) == (0 as UInt64))
{
    let rb = if r { 1 as UInt64 } else { 0 as UInt64 }
    let wb = if w { 1 as UInt64 } else { 0 as UInt64 }
    let xb = if x { 1 as UInt64 } else { 0 as UInt64 }
    let pte = Sv39Pte {
        valid = 1 as UInt64,
        read = rb,
        write = wb,
        exec = xb,
        ppn = ppn & (17592186044415 as UInt64),
        reserved = 0 as UInt64,
    }
    pte.raw()
}

@mem.no_heap
pub pure fn phys_raw(pa PhysAddr) UInt64 {
    pa.raw()
}

// DEF-65: user-defined function sharing a CORE_SYSCALLS name (`task_spawn`).
@mem.no_heap
pub fn task_spawn(tid UInt64, prio UInt64) UInt64 {
    wrapping { (tid << (8 as UInt64)) | (prio & (255 as UInt64)) }
}

@ffi.export
@codegen.used
@mem.no_heap
pub fn keel_def_entry(ppn UInt64, tid UInt64) UInt64 {
    let err = KernelErr.DoubleFree
    let t = err.tag() as UInt64
    let pte = sv39_pte_record_raw(ppn, true, false, true)
    let spawned = task_spawn(tid, t)
    let banner = c"KEEL-DEF68"
    let b0 = unsafe { banner.read() as UInt64 }
    wrapping { pte ^ spawned ^ b0 ^ phys_raw(PhysAddr.from(ppn)) }
}
"#;
    let src_path = dir.join("keel_defs.taut");
    fs::write(&src_path, src).expect("write keel_defs.taut");

    // 1. Positive DEF-63 + DEF-66 + DEF-71: `taut check --export-lean4` passes cleanly!
    let lean_dir = dir.join("lean4_out");
    let chk = Command::new(taut_bin())
        .args([
            "check",
            src_path.to_str().unwrap(),
            "--target",
            "riscv64-freestanding",
            "--export-lean4",
            lean_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check --export-lean4");
    assert!(
        chk.status.success(),
        "DEF-63/66/71 positive check failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
    let lean_spec = fs::read_to_string(lean_dir.join("TautSpec.lean")).expect("read TautSpec.lean");
    assert!(
        lean_spec.contains("(pte.raw)"),
        "DEF-71: expected `(pte.raw)` in exported TautSpec.lean:\n{}",
        lean_spec
    );

    // 2. Negative control for DEF-66: dropping `requires !(w && x)` MUST fail closed!
    let bad_src = src.replace("requires !(w && x)", "");
    let bad_path = dir.join("keel_defs_bad.taut");
    fs::write(&bad_path, bad_src).expect("write keel_defs_bad.taut");
    let bad_chk = Command::new(taut_bin())
        .args(["check", bad_path.to_str().unwrap(), "--target", "riscv64-freestanding"])
        .output()
        .expect("run negative DEF-66 check");
    assert!(
        !bad_chk.status.success(),
        "DEF-66 negative control MUST reject unguarded W+X bitfield PTE!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&bad_chk.stdout),
        String::from_utf8_lossy(&bad_chk.stderr)
    );

    // 3. DEF-64 + DEF-65 on LLVM `--target aarch64-freestanding --lib obj --no-runtime`
    let ll_path = dir.join("keel_a64.ll");
    let obj_a64 = dir.join("keel_a64_llvm.o");
    let b_a64 = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--target",
            "aarch64-freestanding",
            "--backend",
            "llvm",
            "--lib",
            "obj",
            "--no-runtime",
            "--emit-llvm",
            ll_path.to_str().unwrap(),
            "-o",
            obj_a64.to_str().unwrap(),
        ])
        .output()
        .expect("llvm build aarch64-freestanding");
    assert!(
        b_a64.status.success(),
        "LLVM aarch64-freestanding build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&b_a64.stdout),
        String::from_utf8_lossy(&b_a64.stderr)
    );
    let ll_text = fs::read_to_string(&ll_path).expect("read emitted .ll");
    assert!(
        !ll_text.contains("@taut_sched_spawn"),
        "DEF-65 violated: user `task_spawn` was hijacked to `@taut_sched_spawn`!"
    );
    let elf_a64 = parse_elf64_object(&fs::read(&obj_a64).expect("read a64 obj"));
    assert_eq!(elf_a64.e_machine, 183);
    assert!(
        elf_a64.undefined_syms.is_empty(),
        "DEF-64/65 violated on LLVM aarch64-freestanding: undef={:?}",
        elf_a64.undefined_syms
    );

    // 4. DEF-68: LLVM `riscv64-freestanding` must use `-mcmodel=medany` (0 `R_RISCV_HI20`)
    let obj_rv64 = dir.join("keel_rv64_llvm.o");
    let b_rv64 = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--target",
            "riscv64-freestanding",
            "--backend",
            "llvm",
            "--lib",
            "obj",
            "--no-runtime",
            "-o",
            obj_rv64.to_str().unwrap(),
        ])
        .output()
        .expect("llvm build riscv64-freestanding");
    if b_rv64.status.success() {
        let bytes = fs::read(&obj_rv64).expect("read rv64 obj");
        let elf_rv64 = parse_elf64_object(&bytes);
        assert_eq!(elf_rv64.e_machine, 243);
        assert!(
            elf_rv64.undefined_syms.is_empty(),
            "DEF-64/65 violated on LLVM riscv64-freestanding: undef={:?}",
            elf_rv64.undefined_syms
        );
        // Inspect ELF64 SHT_RELA (type 4) entries: assert ZERO R_RISCV_HI20 (26)!
        let e_shoff = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize;
        let e_shentsize = u16::from_le_bytes(bytes[58..60].try_into().unwrap()) as usize;
        let e_shnum = u16::from_le_bytes(bytes[60..62].try_into().unwrap()) as usize;
        let mut saw_hi20 = false;
        for i in 0..e_shnum {
            let sh = e_shoff + i * e_shentsize;
            let sh_type = u32::from_le_bytes(bytes[sh + 4..sh + 8].try_into().unwrap());
            if sh_type == 4 {
                let off = u64::from_le_bytes(bytes[sh + 24..sh + 32].try_into().unwrap()) as usize;
                let sz = u64::from_le_bytes(bytes[sh + 32..sh + 40].try_into().unwrap()) as usize;
                let esz = u64::from_le_bytes(bytes[sh + 56..sh + 64].try_into().unwrap()) as usize;
                if esz >= 24 {
                    for r in (0..sz).step_by(esz) {
                        let r_info =
                            u64::from_le_bytes(bytes[off + r + 8..off + r + 16].try_into().unwrap());
                        let r_type = (r_info & 0xFFFF_FFFF) as u32;
                        if r_type == 26 {
                            saw_hi20 = true;
                        }
                    }
                }
            }
        }
        assert!(
            !saw_hi20,
            "DEF-68 violated: riscv64-freestanding LLVM object emitted medlow R_RISCV_HI20 (26)!"
        );
    } else {
        let stderr = String::from_utf8_lossy(&b_rv64.stderr);
        let missing_backend = stderr.contains("No available targets are compatible with triple")
            || stderr.contains("unsupported option '-march=rv64gc'")
            || stderr.contains("unknown target triple");
        assert!(
            missing_backend,
            "DEF-68: llvm build --target riscv64-freestanding failed unexpectedly:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&b_rv64.stdout),
            stderr
        );
    }

    // 4b. DEF-67 on LLVM cross-target ELF64 `--lib static --no-runtime` (runs even when Kova is absent)
    let lib_a64_llvm = dir.join("libkeel_a64_llvm.a");
    let b_a64_static = Command::new(taut_bin())
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--target",
            "aarch64-freestanding",
            "--backend",
            "llvm",
            "--lib",
            "static",
            "--no-runtime",
            "-o",
            lib_a64_llvm.to_str().unwrap(),
        ])
        .output()
        .expect("llvm static build aarch64-freestanding");
    assert!(
        b_a64_static.status.success(),
        "DEF-67: LLVM aarch64-freestanding --lib static --no-runtime failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&b_a64_static.stdout),
        String::from_utf8_lossy(&b_a64_static.stderr)
    );
    let llvm_ar_bytes = fs::read(&lib_a64_llvm).expect("read llvm static archive");
    assert!(
        llvm_ar_bytes.starts_with(b"!<arch>\n") && llvm_ar_bytes.len() > 512,
        "DEF-67 violated: LLVM static archive `{}` is empty/truncated ({} bytes)!",
        lib_a64_llvm.display(),
        llvm_ar_bytes.len()
    );

    // 5. DEF-64 + DEF-67 on Kova (`--lib obj --no-runtime` AND `--lib static --no-runtime`)
    if taut_kova::is_kova_available() {
        let obj_kova = dir.join("keel_rv64_kova.o");
        let bk = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--target",
                "riscv64-freestanding",
                "--backend",
                "kova",
                "--lib",
                "obj",
                "--no-runtime",
                "-o",
                obj_kova.to_str().unwrap(),
            ])
            .output()
            .expect("kova obj build");
        assert!(
            bk.status.success(),
            "Kova riscv64-freestanding --lib obj --no-runtime failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&bk.stdout),
            String::from_utf8_lossy(&bk.stderr)
        );
        let elf_k = parse_elf64_object(&fs::read(&obj_kova).expect("read kova obj"));
        assert_eq!(elf_k.e_machine, 243);
        assert!(
            elf_k.undefined_syms.is_empty(),
            "DEF-64 violated on Kova riscv64-freestanding: undef={:?}",
            elf_k.undefined_syms
        );

        // DEF-67: cross-target ELF64 `--lib static --no-runtime` must produce non-empty `.a`!
        let lib_kova = dir.join("libkeel_rv64_kova.a");
        let bks = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--target",
                "riscv64-freestanding",
                "--backend",
                "kova",
                "--lib",
                "static",
                "--no-runtime",
                "-o",
                lib_kova.to_str().unwrap(),
            ])
            .output()
            .expect("kova static lib build");
        assert!(
            bks.status.success(),
            "DEF-67: Kova riscv64-freestanding --lib static --no-runtime failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&bks.stdout),
            String::from_utf8_lossy(&bks.stderr)
        );
        let ar_bytes = fs::read(&lib_kova).expect("read static archive");
        assert!(
            ar_bytes.starts_with(b"!<arch>\n") && ar_bytes.len() > 512,
            "DEF-67 violated: static archive `{}` is empty/truncated ({} bytes)!",
            lib_kova.display(),
            ar_bytes.len()
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
