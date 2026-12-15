//! End-to-End CLI + Multi-Backend + Freestanding ELF64 + Sandbox + Cache Invalidation Suite for:
//! - A3: `taut check --report-traps` (text + `--json`)
//! - B: Sandboxed `@embed("file.bin")` (`Span[UInt8]`) and `@embed("dir/")` (`EmbedDir`):
//!   - `@mem.no_heap` + `@verify.checkfree` + L0Fast exact bounds elimination
//!   - 4-backend execution parity (`mir`, `jit`, `aot`/LLVM, and `kova` when installed)
//!   - Freestanding ELF64 `--lib obj --no-runtime` (`riscv64-freestanding` & `aarch64-freestanding`)
//!     with ZERO undefined runtime/libc symbols
//!   - Fail-closed sandbox negative controls (`..`, absolute path, escaping symlink, nested dir symlink,
//!     missing file, wrong type, non-`const` `@embed`, initializer `=` on `@embed`)
//!   - Incremental cache & `.tautmeta` invalidation when editing an embedded asset without touching `.taut`

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_vdx_embed_{}_{}",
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
    assert_eq!(bytes[4], 2, "expected ELFCLASS64 (2)");
    assert_eq!(bytes[5], 1, "expected ELFDATA2LSB (1)");

    let e_type = u16::from_le_bytes([bytes[16], bytes[17]]);
    let e_machine = u16::from_le_bytes([bytes[18], bytes[19]]);
    let e_shoff = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize;
    let e_shentsize = u16::from_le_bytes([bytes[58], bytes[59]]) as usize;
    let e_shnum = u16::from_le_bytes([bytes[60], bytes[61]]) as usize;

    let sh_slice = |idx: usize| -> &[u8] {
        let start = e_shoff + idx * e_shentsize;
        &bytes[start..start + e_shentsize]
    };

    let mut defined_syms = Vec::new();
    let mut undefined_syms = Vec::new();
    for i in 0..e_shnum {
        let sh = sh_slice(i);
        let sh_type = u32::from_le_bytes(sh[4..8].try_into().unwrap());
        if sh_type != 2 {
            continue;
        }
        let sym_off = u64::from_le_bytes(sh[24..32].try_into().unwrap()) as usize;
        let sym_sz = u64::from_le_bytes(sh[32..40].try_into().unwrap()) as usize;
        let sh_link = u32::from_le_bytes(sh[40..44].try_into().unwrap()) as usize;
        let sym_entsize = u64::from_le_bytes(sh[56..64].try_into().unwrap()) as usize;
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
            let name = read_cstr(strtab, st_name);
            if name.is_empty() {
                continue;
            }
            if st_shndx == 0 {
                undefined_syms.push(name);
            } else {
                defined_syms.push(name);
            }
        }
    }
    Elf64Summary {
        e_type,
        e_machine,
        defined_syms,
        undefined_syms,
    }
}

fn kova_available() -> bool {
    Command::new("kova")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

#[test]
fn cli_check_report_traps_text_and_json() {
    let dir = unique_tmp("report_traps");
    let src_path = dir.join("traps.taut");
    fs::write(
        &src_path,
        r#"
fn safe_read(xs List[Int], i Int) Int
    requires 0 <= i && i < xs.len()
{
    xs[i]
}

fn unchecked_ops(xs List[Int], i Int, a Int, b Int) Int {
    let v = xs[i]
    let q = a / b
    let s = a + b
    let u = a as UInt8
    v + q + s + (u as Int)
}
"#,
    )
    .expect("write traps.taut");

    // 1. Human-readable text output
    let out_txt = Command::new(taut_bin())
        .args([
            "check",
            src_path.to_str().unwrap(),
            "--report-traps",
            "--strict-overflow",
        ])
        .output()
        .expect("run taut check --report-traps");
    let combined_txt = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out_txt.stdout),
        String::from_utf8_lossy(&out_txt.stderr)
    );
    assert!(
        combined_txt.contains("Residual Runtime-Trap Report")
            && combined_txt.contains("bounds-check")
            && combined_txt.contains("div-by-zero")
            && combined_txt.contains("int-overflow")
            && combined_txt.contains("narrowing-cast"),
        "expected full residual trap report in text output, got:\n{}",
        combined_txt
    );
    assert!(
        !combined_txt.contains("in `safe_read`"),
        "safe_read should have 0 residual traps, got:\n{}",
        combined_txt
    );

    // 2. Machine-readable `--json` output
    let out_json = Command::new(taut_bin())
        .args([
            "check",
            src_path.to_str().unwrap(),
            "--report-traps",
            "--strict-overflow",
            "--json",
        ])
        .output()
        .expect("run taut check --report-traps --json");
    let stdout_json = String::from_utf8_lossy(&out_json.stdout);
    let parsed: serde_json::Value = serde_json::from_str(stdout_json.trim())
        .unwrap_or_else(|e| panic!("invalid JSON from --report-traps --json: {}\n{}", e, stdout_json));
    let tr = parsed
        .get("trap_report")
        .expect("expected `trap_report` key in JSON output");
    assert!(
        tr["summary"]["eliminated_sites"].as_u64().unwrap_or(0) >= 1,
        "expected >=1 eliminated check in trap_report JSON: {}",
        tr
    );
    assert!(
        tr["summary"]["residual_sites"].as_u64().unwrap_or(0) >= 4,
        "expected >=4 residual checks in trap_report JSON: {}",
        tr
    );
    let sites = tr["residual_traps"].as_array().expect("residual_traps array");
    assert!(sites.iter().all(|s| s["function"] != "safe_read"));
    assert!(sites.iter().any(|s| s["kind"] == "bounds_check"));
    assert!(sites.iter().any(|s| s["kind"] == "div_by_zero"));
    assert!(sites.iter().any(|s| s["kind"] == "int_overflow"));
    assert!(sites.iter().any(|s| s["kind"] == "narrowing_cast"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn embed_single_file_and_dir_four_backend_parity() {
    let dir = unique_tmp("embed_parity");
    fs::create_dir_all(dir.join("assets/nested")).expect("mkdir assets/nested");
    // Single binary file containing embedded NUL and high bytes
    fs::write(dir.join("fw.bin"), [0x54u8, 0x00, 0x41, 0xFF, 0x55, 0x7F]).expect("write fw.bin");
    // Directory assets intentionally created out of alphabetical order
    fs::write(dir.join("assets/z.bin"), [10u8, 20, 30]).expect("write z.bin");
    fs::write(dir.join("assets/a.txt"), b"hello").expect("write a.txt");
    fs::write(dir.join("assets/nested/c.bin"), [0x01u8, 0x00, 0xFE]).expect("write c.bin");

    let main_path = dir.join("main.taut");
    fs::write(
        &main_path,
        r#"
import std.mem
import std.verify

@embed("fw.bin")
const FW Span[UInt8]

@embed("assets/")
const ASSETS EmbedDir

@mem.no_heap
@verify.checkfree
pure fn sum_fw() Int {
    var acc = 0
    var i = 0
    while i < FW.len()
        invariant 0 <= i && i <= FW.len()
        decreases FW.len() - i
    {
        acc = wrapping { acc + (FW[i] as Int) }
        i = i + 1
    }
    acc
}

@mem.no_heap
@verify.checkfree
pure fn inspect_assets_no_heap() Int {
    let n = ASSETS.len()
    let empty_flag = if ASSETS.is_empty() { 1 } else { 0 }
    let idx_nested = ASSETS.find_bytes(b"nested/c.bin")
    let idx_miss = ASSETS.find_bytes(b"nope.bin")
    let first_name = ASSETS.name_at(0)
    let nested_data = ASSETS.data_at(1)
    let b0 = if first_name.len() > 0 { first_name[0] as Int } else { 0 }
    let nd2 = if nested_data.len() > 2 { nested_data[2] as Int } else { 0 }
    wrapping { n * 10000 + empty_flag * 1000 + idx_nested * 100 + (idx_miss + 2) * 10 + b0 + nd2 }
}

fn main() Int {
    let fw_len = FW.len()
    let fw_sum = sum_fw()
    let fw_nul = FW[1] as Int
    let no_heap_sig = inspect_assets_no_heap()
    let z_len = match ASSETS.get("z.bin") {
        Some(sp) => sp.len(),
        None => -1,
    }
    let miss_len = match ASSETS.get("missing.bin") {
        Some(sp) => sp.len(),
        None => -9,
    }
    let a_first = match ASSETS.get_bytes(b"a.txt") {
        Some(sp) => if sp.len() > 0 { sp[0] as Int } else { -1 },
        None => -1,
    }
    print(fw_len)
    print(fw_sum)
    print(fw_nul)
    print(no_heap_sig)
    print(z_len)
    print(miss_len)
    print(a_first)
    0
}
"#,
    )
    .expect("write main.taut");

    // 1. Formal verification check (strict overflow too!)
    let chk = Command::new(taut_bin())
        .args(["check", main_path.to_str().unwrap(), "--strict-overflow"])
        .output()
        .expect("taut check @embed");
    assert!(
        chk.status.success(),
        "`taut check` on @embed program failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // Expected stdout:
    // fw_len = 6
    // fw_sum = 0x54 + 0 + 0x41 + 0xFF + 0x55 + 0x7F = 84 + 0 + 65 + 255 + 85 + 127 = 616
    // fw_nul = 0
    // no_heap_sig: n=3, empty=0, idx_nested=1 (sorted: a.txt=0, nested/c.bin=1, z.bin=2),
    //              idx_miss=-1 -> (idx_miss+2)=1, b0='a'=97, nd2=0xFE=254
    //              30000 + 0 + 100 + 10 + 97 + 254 = 30461
    // z_len = 3
    // miss_len = -9
    // a_first = 'h' = 104
    let expected = "6\n616\n0\n30461\n3\n-9\n104\n";
    let strip_cli_banner = |raw: &str| -> String {
        let mut out = String::new();
        for line in raw.lines() {
            if line.starts_with("Verified (")
                || line.starts_with("main() => ")
                || line.starts_with("Perceus/Async stats:")
                || line.starts_with("LLVM AOT Built ")
                || line.starts_with("Kova AOT Built ")
            {
                continue;
            }
            out.push_str(line);
            out.push('\n');
        }
        out
    };

    // 2. Run on MIR, Cranelift JIT, and LLVM AOT
    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", main_path.to_str().unwrap(), "--backend", backend])
            .output()
            .unwrap_or_else(|e| panic!("taut run --backend {} failed: {}", backend, e));
        assert!(
            out.status.success(),
            "`taut run --backend {}` failed:\nstdout={}\nstderr={}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let got = strip_cli_banner(&String::from_utf8_lossy(&out.stdout));
        assert_eq!(
            got, expected,
            "backend `{}` produced mismatched output",
            backend
        );
    }

    // 3. Kova AOT parity when Kova is installed
    if kova_available() {
        let kova_bin = dir.join("embed_kova_out");
        let build = Command::new(taut_bin())
            .args([
                "build",
                main_path.to_str().unwrap(),
                "--backend",
                "kova",
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("taut build --backend kova");
        assert!(
            build.status.success(),
            "`taut build --backend kova` failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("run kova binary");
        assert!(run.status.success(), "kova binary failed");
        assert_eq!(
            strip_cli_banner(&String::from_utf8_lossy(&run.stdout)),
            expected,
            "kova backend produced mismatched output"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn embed_freestanding_elf64_zero_undefined_symbols() {
    let dir = unique_tmp("embed_freestanding");
    fs::create_dir_all(dir.join("rom")).expect("mkdir rom");
    fs::write(dir.join("boot.bin"), [0xDEu8, 0xAD, 0xBE, 0xEF, 0x00, 0x01]).expect("write boot.bin");
    fs::write(dir.join("rom/cfg.bin"), [0x11u8, 0x22, 0x33]).expect("write cfg.bin");
    fs::write(dir.join("rom/lut.bin"), [0x04u8, 0x08]).expect("write lut.bin");

    let src_path = dir.join("mcu_kernel.taut");
    fs::write(
        &src_path,
        r#"
import std.ffi
import std.mem
import std.verify

@embed("boot.bin")
const BOOT_IMG Span[UInt8]

@embed("rom/")
const ROM_ASSETS EmbedDir

@ffi.export("mcu_boot_checksum")
@mem.no_heap
@verify.checkfree
pub fn mcu_boot_checksum() Int64 {
    let b0 = BOOT_IMG[0] as Int64
    let b5 = BOOT_IMG[5] as Int64
    let n = ROM_ASSETS.len() as Int64
    let lut_idx = ROM_ASSETS.find_bytes(b"lut.bin")
    let cfg = ROM_ASSETS.data_at(0)
    let c0 = if cfg.len() > 0 { cfg[0] as Int64 } else { 0 as Int64 }
    wrapping { b0 + b5 + n + (lut_idx as Int64) + c0 + (BOOT_IMG.len() as Int64) }
}
"#,
    )
    .expect("write mcu_kernel.taut");

    let targets: &[(&str, u16)] = &[
        ("riscv64-freestanding", 243), // EM_RISCV
        ("aarch64-freestanding", 183), // EM_AARCH64
    ];

    for &(target, expected_machine) in targets {
        let obj_path = dir.join(format!("mcu_{}.o", target));
        let build = Command::new(taut_bin())
            .args([
                "build",
                src_path.to_str().unwrap(),
                "--target",
                target,
                "--lib",
                "obj",
                "--no-runtime",
                "-o",
                obj_path.to_str().unwrap(),
            ])
            .output()
            .unwrap_or_else(|e| panic!("freestanding build {} failed: {}", target, e));
        if !build.status.success() {
            let stderr = String::from_utf8_lossy(&build.stderr);
            if stderr.contains("unknown target") || stderr.contains("clang not found") {
                continue;
            }
            panic!(
                "freestanding build `{}` failed:\nstdout={}\nstderr={}",
                target,
                String::from_utf8_lossy(&build.stdout),
                stderr
            );
        }
        let bytes = fs::read(&obj_path).expect("read elf64 obj");
        let elf = parse_elf64_object(&bytes);
        assert_eq!(elf.e_type, 1, "{}: expected ET_REL", target);
        assert_eq!(elf.e_machine, expected_machine, "{}: unexpected e_machine", target);
        assert!(
            elf.defined_syms.iter().any(|s| s == "mcu_boot_checksum"),
            "{}: expected defined `mcu_boot_checksum`, got {:?}",
            target,
            elf.defined_syms
        );
        assert!(
            elf.undefined_syms.is_empty(),
            "{}: freestanding `@embed` object MUST have ZERO undefined symbols, got {:?}",
            target,
            elf.undefined_syms
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn embed_sandbox_security_and_validation_negative_controls() {
    let root = unique_tmp("embed_sandbox");
    let pkg = root.join("pkg");
    fs::create_dir_all(pkg.join("assets/sub")).expect("mkdir pkg/assets/sub");
    let outside_secret = root.join("secret.bin");
    fs::write(&outside_secret, b"TOP_SECRET").expect("write outside secret");
    fs::write(pkg.join("ok.bin"), b"OK").expect("write ok.bin");

    let run_check = |file: &Path| -> (bool, String) {
        let out = Command::new(taut_bin())
            .args(["check", file.to_str().unwrap()])
            .output()
            .expect("run taut check");
        let msg = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        (out.status.success(), msg)
    };

    // 1. Parent traversal `..` -> E0870
    let p_dotdot = pkg.join("bad_dotdot.taut");
    fs::write(&p_dotdot, "@embed(\"../secret.bin\")\nconst S Span[UInt8]\nfn main() Int { S.len }\n").unwrap();
    let (ok, msg) = run_check(&p_dotdot);
    assert!(!ok && msg.contains("E0870"), "expected E0870 on `..` traversal, got ok={} msg:\n{}", ok, msg);

    // 2. Absolute path -> E0870
    let p_abs = pkg.join("bad_abs.taut");
    fs::write(&p_abs, "@embed(\"/etc/passwd\")\nconst S Span[UInt8]\nfn main() Int { S.len }\n").unwrap();
    let (ok, msg) = run_check(&p_abs);
    assert!(!ok && msg.contains("E0870"), "expected E0870 on absolute path, got ok={} msg:\n{}", ok, msg);

    // 3. Escaping symlink (file) -> E0870
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let escape_link = pkg.join("escape.bin");
        symlink(&outside_secret, &escape_link).expect("create escaping symlink");
        let p_sym = pkg.join("bad_symlink.taut");
        fs::write(&p_sym, "@embed(\"escape.bin\")\nconst S Span[UInt8]\nfn main() Int { S.len }\n").unwrap();
        let (ok, msg) = run_check(&p_sym);
        assert!(!ok && msg.contains("E0870"), "expected E0870 on escaping symlink, got ok={} msg:\n{}", ok, msg);

        // 4. Escaping symlink inside embedded directory -> E0870
        let dir_escape = pkg.join("assets/sub/leak.bin");
        symlink(&outside_secret, &dir_escape).expect("create nested escaping symlink");
        let p_dir_sym = pkg.join("bad_dir_symlink.taut");
        fs::write(&p_dir_sym, "@embed(\"assets/\")\nconst D EmbedDir\nfn main() Int { D.len() }\n").unwrap();
        let (ok, msg) = run_check(&p_dir_sym);
        assert!(!ok && msg.contains("E0870"), "expected E0870 on escaping dir symlink, got ok={} msg:\n{}", ok, msg);
        let _ = fs::remove_file(&dir_escape);
    }

    // 5. Missing file -> E0871
    let p_missing = pkg.join("bad_missing.taut");
    fs::write(&p_missing, "@embed(\"does_not_exist.bin\")\nconst S Span[UInt8]\nfn main() Int { S.len }\n").unwrap();
    let (ok, msg) = run_check(&p_missing);
    assert!(!ok && msg.contains("E0871"), "expected E0871 on missing file, got ok={} msg:\n{}", ok, msg);

    // 6. Wrong const type (`Text` instead of `Span[UInt8]`) -> E0872
    let p_ty = pkg.join("bad_ty.taut");
    fs::write(&p_ty, "@embed(\"ok.bin\")\nconst S Text\nfn main() Int { 0 }\n").unwrap();
    let (ok, msg) = run_check(&p_ty);
    assert!(!ok && msg.contains("E0872"), "expected E0872 on wrong type, got ok={} msg:\n{}", ok, msg);

    // 7. `@embed` on non-`const` (`fn`) -> E0872
    let p_fn = pkg.join("bad_fn.taut");
    fs::write(&p_fn, "@embed(\"ok.bin\")\nfn main() Int { 0 }\n").unwrap();
    let (ok, msg) = run_check(&p_fn);
    assert!(!ok && msg.contains("E0872"), "expected E0872 on `@embed fn`, got ok={} msg:\n{}", ok, msg);

    // 8. `@embed` with explicit `=` initializer -> parse error
    let p_init = pkg.join("bad_init.taut");
    fs::write(&p_init, "@embed(\"ok.bin\")\nconst S Span[UInt8] = b\"x\"\nfn main() Int { S.len }\n").unwrap();
    let (ok, msg) = run_check(&p_init);
    assert!(!ok, "expected parse error when `@embed` const also specifies `= expr`, got ok=true msg:\n{}", msg);

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn embed_incremental_cache_and_tautmeta_invalidation_on_asset_edit() {
    let dir = unique_tmp("embed_cache_inv");
    fs::write(dir.join("taut.toml"), "[package]\nname = \"embed_inv\"\nversion = \"0.1.0\"\n").unwrap();
    let bin_path = dir.join("magic.bin");
    fs::write(&bin_path, [7u8, 11, 13]).expect("write magic.bin v1");

    let main_path = dir.join("main.taut");
    fs::write(
        &main_path,
        r#"
@embed("magic.bin")
pub const MAGIC Span[UInt8]

pub fn verify_first_byte() Int
    ensures result == 7
{
    MAGIC[0] as Int
}
"#,
    )
    .expect("write main.taut");

    // 1. First `taut check` (populates `.taut-cache` and `.tautmeta`) -> MUST PASS
    let c1 = Command::new(taut_bin())
        .current_dir(&dir)
        .args(["check", main_path.to_str().unwrap()])
        .output()
        .expect("taut check #1");
    assert!(
        c1.status.success(),
        "initial `taut check` must pass:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&c1.stdout),
        String::from_utf8_lossy(&c1.stderr)
    );

    // 2. Warm second `taut check` (unchanged) -> MUST PASS
    let c2 = Command::new(taut_bin())
        .current_dir(&dir)
        .args(["check", main_path.to_str().unwrap()])
        .output()
        .expect("taut check #2");
    assert!(c2.status.success(), "warm `taut check` must pass");

    // 3. Edit ONLY `magic.bin` (first byte 7 -> 99) WITHOUT touching `main.taut`!
    //    Verification cache + `.tautmeta` MUST invalidate and reject `ensures result == 7`!
    fs::write(&bin_path, [99u8, 11, 13]).expect("write magic.bin v2");
    let c3 = Command::new(taut_bin())
        .current_dir(&dir)
        .args(["check", main_path.to_str().unwrap()])
        .output()
        .expect("taut check #3");
    assert!(
        !c3.status.success(),
        "editing `magic.bin` (7 -> 99) MUST invalidate `.taut-cache`/`.tautmeta` and FAIL `ensures result == 7`!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&c3.stdout),
        String::from_utf8_lossy(&c3.stderr)
    );

    // 4. Restore `magic.bin` back to [7, 11, 13] -> MUST PASS again!
    fs::write(&bin_path, [7u8, 11, 13]).expect("restore magic.bin");
    let c4 = Command::new(taut_bin())
        .current_dir(&dir)
        .args(["check", main_path.to_str().unwrap()])
        .output()
        .expect("taut check #4");
    assert!(
        c4.status.success(),
        "restoring `magic.bin` must pass again:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&c4.stdout),
        String::from_utf8_lossy(&c4.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

// =============================================================================
// Codex R2 E2E Regressions (Part 2 R1-02..R1-06 + Part 3 #1 LLVM + #2 Span)
// =============================================================================

#[test]
fn r2_embed_cross_package_tautmeta_invalidation_add_del_rename_edit() {
    let dir = unique_tmp("r2_cross_pkg_tautmeta");
    let cache_dir = dir.join("cache");
    fs::create_dir_all(dir.join("assets_pkg/dir")).expect("mkdir assets_pkg/dir");
    fs::create_dir_all(&cache_dir).expect("mkdir cache");

    fs::write(
        dir.join("taut.toml"),
        "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(dir.join("assets_pkg/dir/a.txt"), b"abc").unwrap();
    fs::write(dir.join("assets_pkg/dir/b.txt"), b"xy").unwrap();
    fs::write(dir.join("assets_pkg/priv.bin"), [42u8, 1, 2]).unwrap();

    fs::write(
        dir.join("assets_pkg/assets.taut"),
        r#"
@embed("dir/")
pub const ASSETS EmbedDir

@embed("priv.bin")
const PRIV Span[UInt8]

pub pure fn priv_head() Int
    ensures result == 42
{
    PRIV[0] as Int
}
"#,
    )
    .unwrap();

    let main_path = dir.join("main.taut");
    fs::write(
        &main_path,
        r#"
import assets_pkg

pub fn check_assets() Int
    ensures result == 44
{
    let n = assets_pkg.ASSETS.len()
    assert n == 2 by {}
    let h = assets_pkg.priv_head()
    n + h
}
"#,
    )
    .unwrap();

    let run_cached = || {
        Command::new(taut_bin())
            .current_dir(&dir)
            .env_remove("TAUT_NO_CACHE")
            .env_remove("TAUT_NO_DISK_CACHE")
            .env("TAUT_CACHE_DIR", &cache_dir)
            .args(["check", main_path.to_str().unwrap()])
            .output()
            .expect("cached taut check")
    };

    // 1. Cold check + warm check -> PASS (populates per-package `.tautmeta`!)
    let o1 = run_cached();
    assert!(
        o1.status.success(),
        "initial cross-package check must pass:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&o1.stdout),
        String::from_utf8_lossy(&o1.stderr)
    );
    let o2 = run_cached();
    assert!(o2.status.success(), "warm cross-package check must pass");

    // 2. File ADDITION in `assets_pkg/dir/` without touching ANY `.taut` file -> MUST FAIL!
    fs::write(dir.join("assets_pkg/dir/c.txt"), b"new").unwrap();
    let o_add = run_cached();
    assert!(
        !o_add.status.success(),
        "P0 Part 2 (R1-02): adding file to exported `@embed(\"dir/\")` MUST invalidate downstream `.tautmeta` and FAIL `ASSETS.len() == 2`!"
    );

    // 3. File DELETION back to 2 files -> PASS again!
    fs::remove_file(dir.join("assets_pkg/dir/c.txt")).unwrap();
    let o_del = run_cached();
    assert!(
        o_del.status.success(),
        "deleting extra file back to 2 files must pass again:\nstderr={}",
        String::from_utf8_lossy(&o_del.stderr)
    );

    // 4. File DELETION down to 1 file -> MUST FAIL!
    fs::remove_file(dir.join("assets_pkg/dir/b.txt")).unwrap();
    let o_del1 = run_cached();
    assert!(
        !o_del1.status.success(),
        "P0 Part 2 (R1-02): deleting file from exported `@embed(\"dir/\")` MUST invalidate downstream `.tautmeta`!"
    );
    fs::write(dir.join("assets_pkg/dir/b.txt"), b"xy").unwrap();
    assert!(run_cached().status.success(), "restored b.txt must pass");

    // 5. File CONTENT REPLACEMENT on private `@embed("priv.bin")` read by `pub pure fn priv_head()` -> MUST FAIL!
    fs::write(dir.join("assets_pkg/priv.bin"), [99u8, 1, 2]).unwrap();
    let o_edit = run_cached();
    assert!(
        !o_edit.status.success(),
        "P0 Part 2 (R1-02): editing private `@embed` read by exported pure fn MUST invalidate `.tautmeta`!"
    );
    fs::write(dir.join("assets_pkg/priv.bin"), [42u8, 1, 2]).unwrap();
    assert!(run_cached().status.success(), "restored priv.bin must pass");

    // 6. File RENAME inside `assets_pkg/dir/` (count stays 2, same byte contents, ONLY name changes!)
    //    Capture exact initial `ASSETS.raw()` handle ID, assert it statically in `consumer`,
    //    warm `.tautmeta`, then rename `a.txt` -> `z.txt` WITHOUT touching ANY `.taut` file -> MUST FAIL!
    let probe_path = dir.join("probe_id.taut");
    fs::write(
        &probe_path,
        "import assets_pkg\nfn main() Int { print(assets_pkg.ASSETS.raw()); 0 }\n",
    )
    .unwrap();
    let probe_out = Command::new(taut_bin())
        .current_dir(&dir)
        .args(["run", probe_path.to_str().unwrap(), "--backend", "mir"])
        .output()
        .expect("probe initial ASSETS.raw()");
    assert!(probe_out.status.success(), "probe_id failed: {}", String::from_utf8_lossy(&probe_out.stderr));
    let initial_id = String::from_utf8_lossy(&probe_out.stdout)
        .lines()
        .find(|l| !l.is_empty() && l.chars().all(|c| c.is_ascii_digit()))
        .expect("numeric initial ASSETS.raw()")
        .to_string();
    let _ = fs::remove_file(&probe_path);

    fs::write(
        &main_path,
        format!(
            r#"
import assets_pkg

pub fn check_renamed() Int
    ensures result == 2
{{
    let n = assets_pkg.ASSETS.len()
    assert n == 2 by {{}}
    assert assets_pkg.ASSETS.raw() == {} by {{}}
    n
}}
"#,
            initial_id
        ),
    )
    .unwrap();
    let o_ren0 = run_cached();
    assert!(
        o_ren0.status.success(),
        "named check before rename must pass:\nstderr={}",
        String::from_utf8_lossy(&o_ren0.stderr)
    );
    let _ = run_cached(); // warm `.tautmeta`
    fs::rename(
        dir.join("assets_pkg/dir/a.txt"),
        dir.join("assets_pkg/dir/z.txt"),
    )
    .unwrap();
    let o_ren1 = run_cached();
    assert!(
        !o_ren1.status.success(),
        "P0 Part 2 (R1-02): renaming `a.txt` -> `z.txt` inside exported `@embed(\"dir/\")` MUST invalidate downstream `.tautmeta`!"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn r2_embed_stable_dir_id_hygiene_placements_and_symlink_loop() {
    let dir = unique_tmp("r2_embed_hygiene");
    fs::create_dir_all(dir.join("assets")).unwrap();
    fs::create_dir_all(dir.join("other")).unwrap();
    fs::write(dir.join("assets/a.bin"), [1u8, 2, 3]).unwrap();
    fs::write(dir.join("other/x.bin"), [9u8]).unwrap();
    fs::write(dir.join("ok.bin"), [5u8]).unwrap();

    // 1. P1 R1-03: Stable directory handle ID independent of earlier unrelated `@embed` declarations!
    let p1 = dir.join("id_single.taut");
    let p2 = dir.join("id_with_earlier.taut");
    fs::write(
        &p1,
        "@embed(\"assets/\")\nconst ASSETS EmbedDir\nfn main() Int { print(ASSETS.raw()); 0 }\n",
    )
    .unwrap();
    fs::write(
        &p2,
        "@embed(\"other/\")\nconst OTHER EmbedDir\n@embed(\"assets/\")\nconst ASSETS EmbedDir\nfn main() Int { print(ASSETS.raw()); 0 }\n",
    )
    .unwrap();
    let extract_first_num = |raw: &str| -> String {
        raw.lines()
            .find(|l| !l.is_empty() && l.chars().all(|c| c.is_ascii_digit() || c == '-'))
            .unwrap_or("")
            .to_string()
    };
    let r1 = Command::new(taut_bin())
        .args(["run", p1.to_str().unwrap(), "--backend", "mir"])
        .output()
        .expect("run id_single");
    let r2 = Command::new(taut_bin())
        .args(["run", p2.to_str().unwrap(), "--backend", "mir"])
        .output()
        .expect("run id_with_earlier");
    assert!(r1.status.success() && r2.status.success());
    let id1 = extract_first_num(&String::from_utf8_lossy(&r1.stdout));
    let id2 = extract_first_num(&String::from_utf8_lossy(&r2.stdout));
    assert!(
        !id1.is_empty() && id1 == id2,
        "P1 R1-03: `ASSETS.raw()` MUST be stable independent of earlier unrelated `@embed` declarations (got {} vs {})",
        id1,
        id2
    );

    let run_check = |file: &Path| -> (bool, String) {
        let out = Command::new(taut_bin())
            .args(["check", file.to_str().unwrap()])
            .output()
            .expect("taut check");
        let msg = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        (out.status.success(), msg)
    };

    // 2. P1 R1-04 & R2-03: Non-const placements rejected with E0872 (including imports, comptime,
    //    fields, impl/trait methods, attr decls, empty extern block, packed bitfield field,
    //    trait assoc type, and impl assoc type binding!)
    let bad_placements: &[(&str, &str)] = &[
        ("bad_import.taut", "@embed(\"ok.bin\")\nimport std.math\nfn main() Int { 0 }\n"),
        ("bad_comptime.taut", "@embed(\"ok.bin\")\ncomptime { let x = 1; discard x }\nfn main() Int { 0 }\n"),
        ("bad_field.taut", "record R {\n    @embed(\"ok.bin\")\n    x Int\n}\nfn main() Int { 0 }\n"),
        ("bad_impl_m.taut", "record R { x Int }\nimpl R {\n    @embed(\"ok.bin\")\n    fn f(self) Int { self.x }\n}\nfn main() Int { 0 }\n"),
        ("bad_trait_m.taut", "trait I {\n    @embed(\"ok.bin\")\n    fn f(self) Int\n}\nfn main() Int { 0 }\n"),
        ("bad_attr.taut", "@embed(\"ok.bin\")\nattr my_attr()\nfn main() Int { 0 }\n"),
        ("bad_extern_empty.taut", "@embed(\"ok.bin\")\nextern \"C\" {}\nfn main() Int { 0 }\n"),
        ("bad_bitfield_f.taut", "@ffi.packed\nrecord Bf {\n    @embed(\"ok.bin\")\n    a UInt8 : 4\n    b UInt8 : 4\n}\nfn main() Int { 0 }\n"),
        ("bad_trait_assoc.taut", "trait T {\n    @embed(\"ok.bin\")\n    type Item\n}\nfn main() Int { 0 }\n"),
        ("bad_impl_assoc.taut", "trait T { type Item }\nrecord R { x Int }\nimpl T for R {\n    @embed(\"ok.bin\")\n    type Item = Int\n}\nfn main() Int { 0 }\n"),
    ];
    for &(fname, src) in bad_placements {
        let fp = dir.join(fname);
        fs::write(&fp, src).unwrap();
        let (ok, msg) = run_check(&fp);
        assert!(
            !ok && msg.contains("E0872"),
            "P1 R1-04: `{}` MUST fail with E0872, got ok={} msg:\n{}",
            fname,
            ok,
            msg
        );
    }

    // 3. P1 R1-05: Hygienic generated symbols & complete EmbedDir namespace collision + sentinel check
    let hyg = dir.join("hygienic_eq.taut");
    fs::write(
        &hyg,
        r#"
fn __taut_embed_span_eq_v1() Int { 42 }

@embed("assets/")
const ASSETS EmbedDir

fn main() Int {
    print(__taut_embed_span_eq_v1() + ASSETS.len())
    0
}
"#,
    )
    .unwrap();
    let hyg_run = Command::new(taut_bin())
        .args(["run", hyg.to_str().unwrap(), "--backend", "mir"])
        .output()
        .expect("run hygienic_eq");
    assert!(
        hyg_run.status.success()
            && extract_first_num(&String::from_utf8_lossy(&hyg_run.stdout)) == "43",
        "P1 R1-05: user fn named `__taut_embed_span_eq_v1` must not collide with `@embed` helper:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&hyg_run.stdout),
        String::from_utf8_lossy(&hyg_run.stderr)
    );

    // 3b. Part 2 R2-04: Enum variant constructor named `__taut_embed_span_eq_v1` must NOT collide!
    let enum_var_hyg = dir.join("hygienic_enum_var.taut");
    fs::write(
        &enum_var_hyg,
        r#"
enum Tag {
    __taut_embed_span_eq_v1
}

@embed("assets/")
const ASSETS EmbedDir

fn main() Int {
    let t = Tag.__taut_embed_span_eq_v1
    let v = match t {
        Tag.__taut_embed_span_eq_v1 => 50,
    }
    print(v + ASSETS.len())
    0
}
"#,
    )
    .unwrap();
    let evh_run = Command::new(taut_bin())
        .args(["run", enum_var_hyg.to_str().unwrap(), "--backend", "mir"])
        .output()
        .expect("run hygienic_enum_var");
    assert!(
        evh_run.status.success()
            && extract_first_num(&String::from_utf8_lossy(&evh_run.stdout)) == "51",
        "Part 2 R2-04: enum variant `__taut_embed_span_eq_v1` must not collide with `@embed` helper:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&evh_run.stdout),
        String::from_utf8_lossy(&evh_run.stderr)
    );

    let enum_col = dir.join("col_enum.taut");
    fs::write(
        &enum_col,
        "enum EmbedDir { A }\n@embed(\"assets/\")\nconst D EmbedDir\nfn main() Int { 0 }\n",
    )
    .unwrap();
    let (ok, msg) = run_check(&enum_col);
    assert!(
        !ok && msg.contains("E0872"),
        "P1 R1-05: `enum EmbedDir` collision MUST emit E0872, got ok={} msg:\n{}",
        ok,
        msg
    );

    let iface_col = dir.join("col_iface.taut");
    fs::write(
        &iface_col,
        "trait EmbedDir { fn f(self) Int }\n@embed(\"assets/\")\nconst D EmbedDir\nfn main() Int { 0 }\n",
    )
    .unwrap();
    let (ok, msg) = run_check(&iface_col);
    assert!(
        !ok && msg.contains("E0872"),
        "P1 R1-05: `interface EmbedDir` collision MUST emit E0872, got ok={} msg:\n{}",
        ok,
        msg
    );

    let plain_sentinel = dir.join("plain_sentinel.taut");
    fs::write(
        &plain_sentinel,
        "const X Int = __taut_unresolved_embed\nfn main() Int { X }\n",
    )
    .unwrap();
    let (ok, msg) = run_check(&plain_sentinel);
    assert!(
        !ok && !msg.contains("E0872"),
        "P1 R1-05: ordinary const referring to `__taut_unresolved_embed` without `@embed` MUST NOT emit E0872, got:\n{}",
        msg
    );

    // 4. P2 R1-06: Intermediate symlink cycle (`loop_a -> loop_b -> loop_a`) MUST emit E0870 (NOT E0871)
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        symlink(dir.join("loop_b"), dir.join("loop_a")).expect("symlink loop_a");
        symlink(dir.join("loop_a"), dir.join("loop_b")).expect("symlink loop_b");
        let cyc = dir.join("bad_cycle.taut");
        fs::write(
            &cyc,
            "@embed(\"loop_a/file.bin\")\nconst S Span[UInt8]\nfn main() Int { S.len }\n",
        )
        .unwrap();
        let (ok, msg) = run_check(&cyc);
        assert!(
            !ok && msg.contains("E0870"),
            "P2 R1-06: intermediate symlink cycle MUST fail with E0870 (sandbox violation), got ok={} msg:\n{}",
            ok,
            msg
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn r2_part3_llvm_escape_alias_chain_mixed_phi_and_span_side_effects() {
    let dir = unique_tmp("r2_part3_llvm_span");
    fs::write(dir.join("rom.bin"), [11u8, 22, 33]).unwrap();

    // 1. Part 3 #1: 12-hop POD record alias chain written into `inout` slot inside an `sret`
    //    function (> 8 iterations!), followed by stack-clobbering call + mixed heap/immortal phi!
    let llvm_src = dir.join("escape_and_phi.taut");
    fs::write(
        &llvm_src,
        r#"
import std.mem.*

@embed("rom.bin")
const ROM Span[UInt8]

record Pod4 {
    a Int
    b Int
    c Int
    d Int
}

fn clobber_stack(n Int) Int {
    let x0 = n + 1
    let x1 = x0 * 3
    let x2 = x1 + 7
    let x3 = x2 * 5
    let x4 = x3 + 11
    let x5 = x4 * 2
    x5
}

fn twelve_hop_escape(inout out_slot Pod4, seed Int) Pod4 {
    let a0 = Pod4 { a = seed, b = seed + 1, c = seed + 2, d = seed + 3 }
    let a1 = a0
    let a2 = a1
    let a3 = a2
    let a4 = a3
    let a5 = a4
    let a6 = a5
    let a7 = a6
    let a8 = a7
    let a9 = a8
    let a10 = a9
    let a11 = a10
    out_slot = a11
    a0
}

fn mixed_phi_span(use_rom Bool, heap_buf Span[UInt8]) Int {
    let chosen = if use_rom { ROM } else { heap_buf }
    chosen.len() + (if chosen.len() > 0 { chosen[0] as Int } else { 0 })
}

fn main() Int {
    var slot = Pod4 { a = 0, b = 0, c = 0, d = 0 }
    let ret = twelve_hop_escape(slot, 100)
    let clob = clobber_stack(999)
    let m1 = mixed_phi_span(true, b"XY")
    let m2 = mixed_phi_span(false, b"XY")
    let sum = slot.a + slot.b + slot.c + slot.d + ret.a + ret.d + m1 + m2 + (clob - clob)
    print(sum)
    0
}
"#,
    )
    .unwrap();

    // Expected: slot = (100+101+102+103)=406, ret.a+ret.d = 203, m1 = 3+11=14, m2 = 2+88=90 -> 713
    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", llvm_src.to_str().unwrap(), "--backend", backend])
            .output()
            .unwrap_or_else(|e| panic!("run escape_and_phi on {}: {}", backend, e));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "Part 3 #1 (`{}`) failed:\nstdout={}\nstderr={}",
            backend,
            stdout,
            stderr
        );
        assert!(
            stdout.lines().any(|l| l.trim() == "713"),
            "Part 3 #1 (`{}`) expected 713, got:\n{}",
            backend,
            stdout
        );
    }

    // 2. Part 3 #2: Side-effecting `Span { ptr = bump(), len = 3 }.len()` preserves side effects,
    //    AND custom user-defined `Span` record with custom `fn len(self)` is NOT bypassed!
    let span_src = dir.join("span_side_effects.taut");
    fs::write(
        &span_src,
        r#"
record Span {
    ptr Int
    len Int
}

impl Span {
    pub fn len(self) Int {
        self.len + 100
    }

    pub fn is_empty(self) Bool {
        self.len == 999
    }
}

fn bump(inout c Int) Int {
    c = c + 1
    c * 10
}

fn main() Int {
    var c = 0
    let s1 = Span { ptr = bump(c), len = 3 }.len()
    let is_e1 = Span { ptr = bump(c), len = 0 }.is_empty()
    let e1 = if is_e1 { 1 } else { 0 }
    print(c)
    print(s1)
    print(e1)
    0
}
"#,
    )
    .unwrap();

    // Expected: c == 2 (both `bump` side effects executed!), s1 == 103 (custom len), e1 == 0 (custom is_empty)
    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", span_src.to_str().unwrap(), "--backend", backend])
            .output()
            .unwrap_or_else(|e| panic!("run span_side_effects on {}: {}", backend, e));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "Part 3 #2 (`{}`) failed:\nstdout={}\nstderr={}",
            backend,
            stdout,
            stderr
        );
        let nums: Vec<&str> = stdout
            .lines()
            .filter(|l| !l.is_empty() && l.chars().all(|ch| ch.is_ascii_digit() || ch == '-'))
            .collect();
        assert_eq!(
            nums,
            vec!["2", "103", "0"],
            "Part 3 #2 (`{}`): side effects and custom Span method must be preserved, got stdout:\n{}",
            backend,
            stdout
        );
    }

    // 3. Part 3 #2b: Intrinsic-shaped `Span` (`fn len(self) { self.len }`, `fn is_empty(self) { self.len == 0 }`)
    //    constructed via `RecordLit` with a side-effecting `ptr` expression!
    //    Directly exercises `is_intrinsic_span_len_method == true` + `is_side_effect_free_lit` guard!
    let intr_span_src = dir.join("intrinsic_span_side_effect.taut");
    fs::write(
        &intr_span_src,
        r#"
record Span {
    ptr Int
    len Int
}

impl Span {
    pub pure fn len(self) Int {
        self.len
    }

    pub pure fn is_empty(self) Bool {
        self.len == 0
    }
}

fn bump_ptr(inout c Int) Int {
    c = c + 1
    c * 4
}

fn main() Int {
    var c = 0
    let n = Span { ptr = bump_ptr(c), len = 5 }.len()
    let is_e = Span { ptr = bump_ptr(c), len = 0 }.is_empty()
    let e = if is_e { 1 } else { 0 }
    print(c)
    print(n)
    print(e)
    0
}
"#,
    )
    .unwrap();
    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", intr_span_src.to_str().unwrap(), "--backend", backend])
            .output()
            .unwrap_or_else(|e| panic!("run intrinsic_span_side_effect on {}: {}", backend, e));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "Part 3 #2b (`{}`) failed:\nstdout={}\nstderr={}",
            backend,
            stdout,
            stderr
        );
        let nums: Vec<&str> = stdout
            .lines()
            .filter(|l| !l.is_empty() && l.chars().all(|ch| ch.is_ascii_digit() || ch == '-'))
            .collect();
        assert_eq!(
            nums,
            vec!["2", "5", "1"],
            "Part 3 #2b (`{}`): intrinsic Span RecordLit `ptr` side effects MUST NOT be dropped, got stdout:\n{}",
            backend,
            stdout
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn r3_part2_private_const_chain_tautmeta_and_part3_trapping_cast_len_shadow_immortal_phi() {
    let dir = unique_tmp("r3_final_e2e");
    let chain_dir = dir.join("p1_chain");
    let cache_dir = dir.join("cache");
    fs::create_dir_all(chain_dir.join("chain_pkg")).unwrap();
    fs::create_dir_all(&cache_dir).unwrap();

    // 1. Part 2 R2-02: Transitive private constant chain `RAW (@embed) -> ALIAS -> pub const DATA`
    //    must invalidate downstream `.tautmeta` on asset-only edit!
    fs::write(
        chain_dir.join("taut.toml"),
        "[package]\nname = \"chain_app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let chain_bin = chain_dir.join("chain_pkg/data.bin");
    fs::write(&chain_bin, [7u8, 8, 9]).unwrap();
    fs::write(
        chain_dir.join("chain_pkg/mod.taut"),
        r#"
@embed("data.bin")
const RAW Span[UInt8]

const ALIAS Span[UInt8] = RAW

pub const DATA Span[UInt8] = ALIAS
"#,
    )
    .unwrap();
    let chain_main = chain_dir.join("main.taut");
    fs::write(
        &chain_main,
        r#"
import chain_pkg

pub fn check_chain() Int
    ensures result == 7
{
    chain_pkg.DATA[0] as Int
}
"#,
    )
    .unwrap();
    let run_chain = || {
        Command::new(taut_bin())
            .current_dir(&chain_dir)
            .env_remove("TAUT_NO_CACHE")
            .env_remove("TAUT_NO_DISK_CACHE")
            .env("TAUT_CACHE_DIR", &cache_dir)
            .args(["check", chain_main.to_str().unwrap()])
            .output()
            .expect("cached chain check")
    };
    let c1 = run_chain();
    assert!(
        c1.status.success(),
        "initial private-const chain check must pass:\nstderr={}",
        String::from_utf8_lossy(&c1.stderr)
    );
    assert!(run_chain().status.success(), "warm chain check must pass");
    fs::write(&chain_bin, [99u8, 8, 9]).unwrap();
    let c_inv = run_chain();
    assert!(
        !c_inv.status.success(),
        "Part 2 R2-02: editing `data.bin` behind `RAW -> ALIAS -> pub const DATA` MUST invalidate downstream `.tautmeta`!"
    );

    // 2. Part 3 P1: Span literal folding MUST NOT discard checked trapping cast `x as SmallByte`!
    let trap_dir = dir.join("p2_trap");
    fs::create_dir_all(&trap_dir).unwrap();
    let trap_cast_src = trap_dir.join("span_trapping_cast.taut");
    fs::write(
        &trap_cast_src,
        r#"
type SmallByte = Int where self >= 0 && self <= 255

record Span {
    ptr SmallByte
    len Int
}

impl Span {
    pub pure fn len(self) Int {
        self.len
    }
}

fn check_oob_cast(x Int) Int {
    Span { ptr = x as SmallByte, len = 3 }.len()
}

fn main() Int {
    let n = check_oob_cast(300)
    print(n)
    0
}
"#,
    )
    .unwrap();
    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", trap_cast_src.to_str().unwrap(), "--backend", backend])
            .output()
            .expect("run span_trapping_cast");
        assert!(
            !out.status.success(),
            "Part 3 P1 (`{}`): `Span {{ ptr = 300 as SmallByte, len = 3 }}.len()` MUST trap on checked refinement cast (not fold away to 3)!\nstdout={}\nstderr={}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 3. Part 3 P1: Shadowing `fn len(s Span)` (MIR/JIT/AOT) AND local closure `let len = |v Span| ...`
    //    (JIT/AOT) MUST NOT be hijacked into `s.len`!
    let shadow_dir = dir.join("p3_shadow");
    fs::create_dir_all(&shadow_dir).unwrap();
    let shadow_len_src = shadow_dir.join("shadow_len.taut");
    fs::write(
        &shadow_len_src,
        r#"
record Span {
    ptr Int
    len Int
}

fn len(s Span) Int {
    s.len + 77
}

fn main() Int {
    let s = Span { ptr = 0, len = 5 }
    print(len(s))
    0
}
"#,
    )
    .unwrap();
    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", shadow_len_src.to_str().unwrap(), "--backend", backend])
            .output()
            .expect("run shadow_len");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.lines().any(|l| l.trim() == "82"),
            "Part 3 P1 (`{}`): shadowing `fn len(s Span)` MUST return 82 (not 5)!\nstdout={}\nstderr={}",
            backend,
            stdout,
            stderr
        );
    }

    let closure_dir = dir.join("p3_shadow_closure");
    fs::create_dir_all(&closure_dir).unwrap();
    let closure_len_src = closure_dir.join("shadow_closure_len.taut");
    fs::write(
        &closure_len_src,
        r#"
record Span {
    ptr Int
    len Int
}

fn main() Int {
    let s = Span { ptr = 0, len = 5 }
    let len = |v Span| v.len + 55
    print(len(s))
    0
}
"#,
    )
    .unwrap();
    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", closure_len_src.to_str().unwrap(), "--backend", backend])
            .output()
            .expect("run shadow_closure_len");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.lines().any(|l| l.trim() == "60"),
            "Part 3 P1 (`{}`): local shadowing closure `let len = |v Span| v.len + 55` MUST return 60 (not 5)!\nstdout={}\nstderr={}",
            backend,
            stdout,
            stderr
        );
    }

    // 4. Part 3 LLVM strengthening: real heap-allocated Text joined with static immortal Text
    //    + 10-stage (> 8-iteration) Immortal SSA phi chain across MIR/JIT/AOT!
    let phi_dir = dir.join("p4_phi");
    fs::create_dir_all(&phi_dir).unwrap();
    let heap_phi_src = phi_dir.join("heap_mixed_and_deep_immortal_phi.taut");
    fs::write(
        &heap_phi_src,
        r#"
fn deep_immortal_phi(k Int) Text {
    let s0 = if k == 0 { "aa" } else { "bb" }
    let s1 = if k == 1 { "cc" } else { s0 }
    let s2 = if k == 2 { "dd" } else { s1 }
    let s3 = if k == 3 { "ee" } else { s2 }
    let s4 = if k == 4 { "ff" } else { s3 }
    let s5 = if k == 5 { "gg" } else { s4 }
    let s6 = if k == 6 { "hh" } else { s5 }
    let s7 = if k == 7 { "ii" } else { s6 }
    let s8 = if k == 8 { "jj" } else { s7 }
    let s9 = if k == 9 { "kk" } else { s8 }
    let s10 = if k == 10 { "ll" } else { s9 }
    s10
}

fn mixed_heap_immortal_phi(use_heap Bool, prefix Text) Text {
    let heap_str = f"{prefix}_dynamic_heap_payload"
    let chosen = if use_heap { heap_str } else { "static_immortal" }
    chosen
}

fn main() Int {
    let a = deep_immortal_phi(0)
    let b = deep_immortal_phi(10)
    let c = mixed_heap_immortal_phi(true, "hi")
    let d = mixed_heap_immortal_phi(false, "hi")
    print(len(a) + len(b) + len(c) + len(d))
    0
}
"#,
    )
    .unwrap();
    // Expected: 2 + 2 + 23 + 15 = 42
    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .args(["run", heap_phi_src.to_str().unwrap(), "--backend", backend])
            .output()
            .expect("run heap_mixed_and_deep_immortal_phi");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.lines().any(|l| l.trim() == "42"),
            "Part 3 LLVM (`{}`): mixed heap/immortal phi + 10-stage immortal phi expected 42!\nstdout={}\nstderr={}",
            backend,
            stdout,
            stderr
        );
    }

    // 5. R4 P1 #1b: Macro-generated `fn __taut_embed_span_eq_v1` via dynamic `unquote_ident`
    //    is cleanly avoided by hygienic helper allocation (`__taut_embed_span_eq_v1_0`) and runs!
    let macro_dir = dir.join("p5_macro_hygiene");
    fs::create_dir_all(macro_dir.join("assets")).unwrap();
    fs::write(macro_dir.join("assets/a.bin"), [1u8, 2]).unwrap();
    let macro_src = macro_dir.join("macro_collide.taut");
    fs::write(
        &macro_src,
        r#"
pub macro gen_collider(suffix) {
    quote items {
        fn unquote_ident("__taut_embed_" ++ suffix)() Int { 99 }
    }
}
gen_collider!("span_eq_v1")

@embed("assets/")
const ASSETS EmbedDir

fn main() Int {
    print(__taut_embed_span_eq_v1() + ASSETS.len())
    0
}
"#,
    )
    .unwrap();
    let mc_out = Command::new(taut_bin())
        .args(["run", macro_src.to_str().unwrap(), "--backend", "mir"])
        .output()
        .expect("run macro_collide");
    let mc_stdout = String::from_utf8_lossy(&mc_out.stdout);
    let mc_stderr = String::from_utf8_lossy(&mc_out.stderr);
    assert!(
        mc_out.status.success() && mc_stdout.lines().any(|l| l.trim() == "100"),
        "R4 P1 #1b: macro-generated `__taut_embed_span_eq_v1` must coexist cleanly with `@embed` helper (99+1=100):\nstdout={}\nstderr={}",
        mc_stdout,
        mc_stderr
    );

    // 6. R4 P1 #4: 1-arg `extern "C" fn len(x Int) Int` MUST NOT be hijacked by builtin `len` in JIT or LLVM AOT!
    let ext_dir = dir.join("p6_extern_len");
    fs::create_dir_all(&ext_dir).unwrap();
    let c_file = ext_dir.join("extlen.c");
    fs::write(
        &c_file,
        "#include <stdint.h>\nint64_t len(int64_t x) { return x + 100; }\n",
    )
    .unwrap();
    let dylib_ext = if cfg!(target_os = "macos") { "dylib" } else { "so" };
    let dylib_path = ext_dir.join(format!("libextlen.{}", dylib_ext));
    let cc = Command::new("clang")
        .args([
            "-shared",
            "-fPIC",
            "-O2",
            c_file.to_str().unwrap(),
            "-o",
            dylib_path.to_str().unwrap(),
        ])
        .output();
    if let Ok(cc_out) = cc
        && cc_out.status.success()
    {
        fs::create_dir_all(ext_dir.join("ffi")).unwrap();
        fs::write(ext_dir.join("ffi/mod.taut"), "pub attr link(lib Text)\n").unwrap();
        let ext_src = ext_dir.join("extern_len.taut");
        fs::write(
            &ext_src,
            format!(
                r#"import ffi

@ffi.link("{dylib}")
extern "C" {{
    fn len(x Int) Int
}}

fn main() Int {{
    let v = unsafe {{ len(5) }}
    print(v)
    0
}}
"#,
                dylib = dylib_path.to_str().unwrap()
            ),
        )
        .unwrap();
        // JIT directly loads `libextlen` via `@ffi.link` and executes `extern "C" fn len(5) == 105`!
        let jit_out = Command::new(taut_bin())
            .args(["run", ext_src.to_str().unwrap(), "--backend", "jit"])
            .output()
            .expect("run extern_len on jit");
        let jit_stdout = String::from_utf8_lossy(&jit_out.stdout);
        let jit_stderr = String::from_utf8_lossy(&jit_out.stderr);
        assert!(
            jit_out.status.success() && jit_stdout.lines().any(|l| l.trim() == "105"),
            "R4 P1 #4 (jit): `extern \"C\" fn len(5)` MUST return 105 (never hijacked by builtin len)!\nstdout={}\nstderr={}",
            jit_stdout,
            jit_stderr
        );

        // LLVM AOT: compile a freestanding ELF64 object calling `extern "C" fn len(5)` and verify
        // its symbol table references external `len` and NEVER `__tn_rc_len`!
        let aot_obj_dir = ext_dir.join("aot_obj");
        fs::create_dir_all(&aot_obj_dir).unwrap();
        let aot_obj_src = aot_obj_dir.join("extern_len_aot.taut");
        fs::write(
            &aot_obj_src,
            r#"extern "C" fn len(x Int) Int

pub fn main() Int {
    unsafe { len(5) }
}
"#,
        )
        .unwrap();
        let aot_obj = ext_dir.join("extern_len_aot.o");
        let b_out = Command::new(taut_bin())
            .args([
                "build",
                aot_obj_src.to_str().unwrap(),
                "--target",
                "riscv64-freestanding",
                "--lib",
                "obj",
                "--no-runtime",
                "-o",
                aot_obj.to_str().unwrap(),
            ])
            .output()
            .expect("build extern_len_aot.o");
        assert!(
            b_out.status.success(),
            "R4 P1 #4 (aot obj) build failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&b_out.stdout),
            String::from_utf8_lossy(&b_out.stderr)
        );
        let elf = parse_elf64_object(&fs::read(&aot_obj).expect("read extern_len_aot.o"));
        assert!(
            elf.undefined_syms.iter().any(|s| s == "len")
                && !elf.undefined_syms.iter().any(|s| s.contains("rc_len")),
            "R4 P1 #4 (aot): LLVM AOT MUST emit call to extern `len` (not `__tn_rc_len`), got undef={:?}",
            elf.undefined_syms
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
