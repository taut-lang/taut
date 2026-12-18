//! Declarative Cross-Compilation Target Specification Engine (inspired by `llgo/targets`).
//!
//! Supports composable JSON target files (`targets/*.json`) with recursive `"inherits"` merging
//! across Desktop/Server (macOS/Linux/Windows x86_64/arm64/riscv64), Mobile (iOS/Android),
//! WebAssembly (wasm32-wasi / freestanding), and Bare-Metal Embedded MCUs (ARM Cortex-M0/M4/M7,
//! RP2040, STM32F4, RISC-V ESP32-C3, AVR).

use serde::Deserialize;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct RawTargetSpec {
    #[serde(default)]
    pub inherits: Vec<String>,
    pub llvm_target: Option<String>,
    pub cpu: Option<String>,
    pub features: Option<String>,
    pub os: Option<String>,
    pub arch: Option<String>,
    pub pointer_bits: Option<u32>,
    pub freestanding: Option<bool>,
    pub linker: Option<String>,
    pub binary_format: Option<String>,
    pub flash_method: Option<String>,
    pub linkerscript: Option<String>,
    #[serde(default)]
    pub build_tags: Vec<String>,
    #[serde(default)]
    pub cflags: Vec<String>,
    #[serde(default)]
    pub ldflags: Vec<String>,
    pub description: Option<String>,
}

#[derive(Debug, Clone)]
pub struct ResolvedTarget {
    pub name: String,
    pub llvm_target: String,
    pub cpu: Option<String>,
    pub features: Option<String>,
    pub os: String,
    pub arch: String,
    pub pointer_bits: u32,
    pub freestanding: bool,
    pub linker: Option<String>,
    pub binary_format: String,
    pub flash_method: Option<String>,
    pub linkerscript: Option<String>,
    pub build_tags: Vec<String>,
    pub cflags: Vec<String>,
    pub ldflags: Vec<String>,
    pub description: String,
}

impl ResolvedTarget {
    pub fn is_wasm(&self) -> bool {
        matches!(self.arch.as_str(), "wasm32" | "wasm64")
            || self.llvm_target.starts_with("wasm32")
            || self.llvm_target.starts_with("wasm64")
    }

    pub fn is_wasm64(&self) -> bool {
        self.arch == "wasm64" || self.llvm_target.starts_with("wasm64")
    }

    pub fn is_apple(&self) -> bool {
        self.llvm_target.contains("apple") || matches!(self.os.as_str(), "macos" | "ios" | "darwin")
    }

    pub fn is_windows(&self) -> bool {
        self.os == "windows" || self.llvm_target.contains("windows")
    }

    pub fn is_host(&self) -> bool {
        let host_os = std::env::consts::OS;
        let host_arch = std::env::consts::ARCH;
        let same_os = (host_os == "macos" && (self.os == "macos" || self.os == "darwin"))
            || (host_os == "linux" && self.os == "linux")
            || (host_os == "windows" && self.os == "windows");
        let same_arch = (host_arch == "aarch64" && (self.arch == "arm64" || self.arch == "aarch64"))
            || (host_arch == "x86_64" && self.arch == "x86_64")
            || (host_arch == "x86" && matches!(self.arch.as_str(), "x86" | "i686" | "i386"))
            || (host_arch == "riscv64" && self.arch == "riscv64");
        same_os && same_arch && !self.freestanding
    }

    /// Clang codegen flags for compiling LLVM IR / C sources to this target.
    pub fn clang_compile_args(&self) -> Vec<String> {
        let mut args = vec![format!("--target={}", self.llvm_target)];
        if let Some(cpu) = &self.cpu {
            if !cpu.is_empty()
                && cpu != "generic"
                && !self.arch.starts_with("riscv")
                && self.arch != "x86_64"
                && self.arch != "x86"
            {
                args.push(format!("-mcpu={}", cpu));
            } else if (self.arch == "x86_64" || self.arch == "x86")
                && !cpu.is_empty()
                && cpu != "generic"
            {
                args.push(format!("-march={}", cpu));
            }
        }
        if self.freestanding {
            args.push("-ffreestanding".into());
            // DEF-77: Prevent LLVM/clang from synthesizing external libc `@memset`/`@memcpy`/
            // `@memmove`/`@strlen` libcalls in bare-metal freestanding builds.
            args.push("-fno-builtin".into());
            args.push("-DTAUT_FREESTANDING=1".into());
            // RISC-V 64 bare-metal kernels load at 0x8000_0000+ (outside signed 32-bit `medlow`),
            // requiring PC-relative `medany` (`R_RISCV_PCREL_HI20`/`LO12_I`) unless overridden (`DEF-68`).
            if self.arch == "riscv64" && !self.cflags.iter().any(|f| f.starts_with("-mcmodel=")) {
                args.push("-mcmodel=medany".into());
            }
        }
        for f in &self.cflags {
            if !args.contains(f) {
                args.push(f.clone());
            }
        }
        args
    }
}

pub struct TargetSummary {
    pub name: String,
    pub llvm_target: String,
    pub category: &'static str,
    pub freestanding: bool,
    pub description: String,
}

const BUILTIN_TARGETS: &[(&str, &'static str, &str)] = &[
    // Desktop / Server
    ("macos-arm64", "desktop", include_str!("../../../targets/macos-arm64.json")),
    ("macos-x86_64", "desktop", include_str!("../../../targets/macos-x86_64.json")),
    ("linux-x86", "desktop", include_str!("../../../targets/linux-x86.json")),
    ("linux-x86_64", "desktop", include_str!("../../../targets/linux-x86_64.json")),
    ("linux-x86_64-cuda", "gpu-server", include_str!("../../../targets/linux-x86_64-cuda.json")),
    ("linux-x86_64-rocm", "gpu-server", include_str!("../../../targets/linux-x86_64-rocm.json")),
    ("linux-x86_64-vulkan", "gpu-server", include_str!("../../../targets/linux-x86_64-vulkan.json")),
    ("linux-arm", "desktop", include_str!("../../../targets/linux-arm.json")),
    ("linux-arm64", "desktop", include_str!("../../../targets/linux-arm64.json")),
    ("linux-riscv64", "desktop", include_str!("../../../targets/linux-riscv64.json")),
    ("windows-x86", "desktop", include_str!("../../../targets/windows-x86.json")),
    ("windows-x86_64", "desktop", include_str!("../../../targets/windows-x86_64.json")),
    ("windows-x86_64-cuda", "gpu-server", include_str!("../../../targets/windows-x86_64-cuda.json")),
    ("windows-x86_64-rocm", "gpu-server", include_str!("../../../targets/windows-x86_64-rocm.json")),
    ("windows-x86_64-vulkan", "gpu-server", include_str!("../../../targets/windows-x86_64-vulkan.json")),
    ("windows-arm64", "desktop", include_str!("../../../targets/windows-arm64.json")),
    // Mobile
    ("ios-arm64", "mobile", include_str!("../../../targets/ios-arm64.json")),
    ("ios-sim-arm64", "mobile", include_str!("../../../targets/ios-sim-arm64.json")),
    ("android-arm64", "mobile", include_str!("../../../targets/android-arm64.json")),
    ("android-x86_64", "mobile", include_str!("../../../targets/android-x86_64.json")),
    // WebAssembly
    ("wasm32-wasi", "wasm", include_str!("../../../targets/wasm32-wasi.json")),
    ("wasm32-freestanding", "wasm", include_str!("../../../targets/wasm32-freestanding.json")),
    ("wasm64-wasi", "wasm", include_str!("../../../targets/wasm64-wasi.json")),
    ("wasm64-freestanding", "wasm", include_str!("../../../targets/wasm64-freestanding.json")),
    // Freestanding 64-bit Bare-Metal / Micro-OS Kernels (`keel`)
    ("riscv64-freestanding", "baremetal", include_str!("../../../targets/riscv64-freestanding.json")),
    ("aarch64-freestanding", "baremetal", include_str!("../../../targets/aarch64-freestanding.json")),
    ("x86_64-freestanding", "baremetal", include_str!("../../../targets/x86_64-freestanding.json")),
    // Embedded / Bare-Metal (inspired by llgo/targets)
    ("cortex-m", "embedded-base", include_str!("../../../targets/cortex-m.json")),
    ("cortex-m0", "embedded", include_str!("../../../targets/cortex-m0.json")),
    ("cortex-m4", "embedded", include_str!("../../../targets/cortex-m4.json")),
    ("cortex-m7", "embedded", include_str!("../../../targets/cortex-m7.json")),
    ("rp2040", "embedded", include_str!("../../../targets/rp2040.json")),
    ("stm32f4", "embedded", include_str!("../../../targets/stm32f4.json")),
    ("riscv32", "embedded", include_str!("../../../targets/riscv32.json")),
    ("esp32c3", "embedded", include_str!("../../../targets/esp32c3.json")),
    ("esp32c6", "embedded", include_str!("../../../targets/esp32c6.json")),
    ("avr-arduino", "embedded", include_str!("../../../targets/avr-arduino.json")),
];

fn load_raw_spec(name_or_path: &str, extra_dir: Option<&Path>) -> Option<RawTargetSpec> {
    // 1. Direct JSON file path
    let p = Path::new(name_or_path);
    if p.extension().and_then(|e| e.to_str()) == Some("json") && p.exists() {
        let text = fs::read_to_string(p).ok()?;
        return serde_json::from_str(&text).ok();
    }
    // 2. Directory lookup (`extra_dir/<name>.json`, `./targets/<name>.json`, `$TAUT_TARGETS_DIR/<name>.json`)
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Some(d) = extra_dir {
        dirs.push(d.to_path_buf());
    }
    if let Ok(env_d) = std::env::var("TAUT_TARGETS_DIR") {
        dirs.push(PathBuf::from(env_d));
    }
    dirs.push(PathBuf::from("targets"));
    for dir in dirs {
        let cand = dir.join(format!("{}.json", name_or_path));
        if cand.exists() {
            if let Ok(text) = fs::read_to_string(&cand) {
                if let Ok(raw) = serde_json::from_str::<RawTargetSpec>(&text) {
                    return Some(raw);
                }
            }
        }
    }
    // 3. Embedded built-in target specs
    for &(bname, _, json_src) in BUILTIN_TARGETS {
        if bname == name_or_path {
            return serde_json::from_str(json_src).ok();
        }
    }
    None
}

fn merge_spec_recursive(
    name: &str,
    extra_dir: Option<&Path>,
    visited: &mut BTreeSet<String>,
) -> Result<RawTargetSpec, String> {
    if !visited.insert(name.to_string()) {
        return Err(format!("cyclic target inheritance involving `{}`", name));
    }
    let child = load_raw_spec(name, extra_dir)
        .ok_or_else(|| format!("unknown target spec `{}`", name))?;
    let mut merged = RawTargetSpec::default();
    for parent_name in &child.inherits {
        let parent = merge_spec_recursive(parent_name, extra_dir, visited)?;
        apply_overlay(&mut merged, parent);
    }
    apply_overlay(&mut merged, child);
    Ok(merged)
}

fn apply_overlay(dst: &mut RawTargetSpec, src: RawTargetSpec) {
    if src.llvm_target.is_some() { dst.llvm_target = src.llvm_target; }
    if src.cpu.is_some() { dst.cpu = src.cpu; }
    if src.features.is_some() { dst.features = src.features; }
    if src.os.is_some() { dst.os = src.os; }
    if src.arch.is_some() { dst.arch = src.arch; }
    if src.pointer_bits.is_some() { dst.pointer_bits = src.pointer_bits; }
    if src.freestanding.is_some() { dst.freestanding = src.freestanding; }
    if src.linker.is_some() { dst.linker = src.linker; }
    if src.binary_format.is_some() { dst.binary_format = src.binary_format; }
    if src.flash_method.is_some() { dst.flash_method = src.flash_method; }
    if src.linkerscript.is_some() { dst.linkerscript = src.linkerscript; }
    if src.description.is_some() { dst.description = src.description; }
    for t in src.build_tags {
        if !dst.build_tags.contains(&t) { dst.build_tags.push(t); }
    }
    for f in src.cflags {
        if !dst.cflags.contains(&f) { dst.cflags.push(f); }
    }
    for f in src.ldflags {
        if !dst.ldflags.contains(&f) { dst.ldflags.push(f); }
    }
}

/// Resolves a target name (e.g. `linux-x86_64`, `esp32c3`, `rp2040`, `ios-arm64`), a `.json` file path,
/// or a raw LLVM target triple (e.g. `aarch64-unknown-linux-musl`).
pub fn resolve_target(spec: &str) -> Result<ResolvedTarget, String> {
    let norm = match spec {
        "wasm32" | "wasi" | "wasm32-wasip2" => "wasm32-wasi",
        "wasm64" => "wasm64-freestanding",
        "x86" | "i686" | "linux-i686" => "linux-x86",
        "amd64" | "linux-amd64" => "linux-x86_64",
        "arm" | "armv7" | "linux-armv7" => "linux-arm",
        "arm64" | "aarch64" | "linux-aarch64" => "linux-arm64",
        "esp32" => "esp32c3",
        "darwin-arm64" => "macos-arm64",
        "darwin-x86_64" => "macos-x86_64",
        "android-aarch64" => "android-arm64",
        "windows-i686" | "win32" | "x86-windows" => "windows-x86",
        "windows-aarch64" => "windows-arm64",
        "arm64-freestanding" | "aarch64-unknown-none-elf" => "aarch64-freestanding",
        "amd64-freestanding" | "x86_64-unknown-none-elf" => "x86_64-freestanding",
        "riscv64-unknown-none-elf" => "riscv64-freestanding",
        other => other,
    };
    let extra_dir = Path::new(norm).parent().filter(|p| !p.as_os_str().is_empty());
    let mut visited = BTreeSet::new();
    if let Ok(raw) = merge_spec_recursive(norm, extra_dir, &mut visited) {
        let llvm_target = raw
            .llvm_target
            .ok_or_else(|| format!("target `{}` missing `llvm-target`", norm))?;
        let os = raw.os.unwrap_or_else(|| infer_os(&llvm_target));
        let arch = raw.arch.unwrap_or_else(|| infer_arch(&llvm_target));
        let freestanding = raw
            .freestanding
            .unwrap_or(os == "none" || os == "baremetal" || os == "freestanding");
        let pointer_bits = raw.pointer_bits.unwrap_or_else(|| infer_ptr_bits(&arch));
        return Ok(ResolvedTarget {
            name: norm.to_string(),
            llvm_target,
            cpu: raw.cpu,
            features: raw.features,
            os,
            arch,
            pointer_bits,
            freestanding,
            linker: raw.linker,
            binary_format: raw.binary_format.unwrap_or_else(|| "native".into()),
            flash_method: raw.flash_method,
            linkerscript: raw.linkerscript,
            build_tags: raw.build_tags,
            cflags: raw.cflags,
            ldflags: raw.ldflags,
            description: raw.description.unwrap_or_default(),
        });
    }

    // Fallback: treat any hyphenated string as a raw LLVM target triple
    if spec.contains('-') {
        let os = infer_os(spec);
        let arch = infer_arch(spec);
        let freestanding = os == "none" || os == "baremetal" || os == "freestanding";
        return Ok(ResolvedTarget {
            name: spec.to_string(),
            llvm_target: spec.to_string(),
            cpu: None,
            features: None,
            os,
            arch: arch.clone(),
            pointer_bits: infer_ptr_bits(&arch),
            freestanding,
            linker: None,
            binary_format: "native".into(),
            flash_method: None,
            linkerscript: None,
            build_tags: Vec::new(),
            cflags: Vec::new(),
            ldflags: Vec::new(),
            description: "Raw LLVM target triple".into(),
        });
    }

    Err(format!(
        "unknown target `{}` (run `taut targets` to list built-in targets or pass a `.json` / LLVM triple)",
        spec
    ))
}

fn infer_os(triple: &str) -> String {
    if triple.contains("ios") { "ios".into() }
    else if triple.contains("darwin") || triple.contains("macos") { "macos".into() }
    else if triple.contains("android") { "android".into() }
    else if triple.contains("linux") { "linux".into() }
    else if triple.contains("windows") { "windows".into() }
    else if triple.contains("wasi") { "wasi".into() }
    else if triple.contains("freestanding") { "freestanding".into() }
    else if triple.contains("none") || triple.contains("eabi") || triple.contains("unknown-unknown") { "baremetal".into() }
    else { "unknown".into() }
}

fn infer_arch(triple: &str) -> String {
    let first = triple.split('-').next().unwrap_or(triple);
    if first.starts_with("thumb")
        || (first.starts_with("arm") && !first.starts_with("arm64"))
        || triple.contains("cortex-m")
    {
        "arm".into()
    }
    else if first == "aarch64" || first == "arm64" { "arm64".into() }
    else if first == "x86_64" || first == "amd64" { "x86_64".into() }
    else if matches!(first, "i386" | "i486" | "i586" | "i686" | "x86") { "x86".into() }
    else if first.starts_with("riscv32") { "riscv32".into() }
    else if first.starts_with("riscv64") { "riscv64".into() }
    else if first.starts_with("xtensa") { "xtensa".into() }
    else if first.starts_with("wasm32") { "wasm32".into() }
    else if first.starts_with("wasm64") { "wasm64".into() }
    else if first.starts_with("avr") { "avr".into() }
    else { first.into() }
}

fn infer_ptr_bits(arch: &str) -> u32 {
    match arch {
        "arm" | "riscv32" | "wasm32" | "x86" | "xtensa" => 32,
        "avr" => 16,
        _ => 64,
    }
}

pub fn list_builtin_targets() -> Vec<TargetSummary> {
    let mut out = Vec::new();
    for &(name, cat, _) in BUILTIN_TARGETS {
        if cat == "embedded-base" {
            continue;
        }
        if let Ok(rt) = resolve_target(name) {
            out.push(TargetSummary {
                name: rt.name,
                llvm_target: rt.llvm_target,
                category: cat,
                freestanding: rt.freestanding,
                description: rt.description,
            });
        }
    }
    out
}

const TAUT_AOT_FREESTANDING_EXT_C: &str = include_str!("../runtime/c/taut_freestanding_rt.c");

/// Zero-OS, zero-libc Freestanding Perceus Runtime for Bare-Metal MCUs
/// (ARM Cortex-M0/M4/M7, RP2040, STM32F4, RISC-V ESP32-C3, AVR), composed from
/// the single canonical Perceus C core (`taut_rt_src::PERCEUS_CORE_C_SRC`) and the
/// unified `TautBuf` section of `taut_rt_src::PORTABLE_CORE_C_SRC`.
pub fn taut_aot_freestanding_rt_c() -> &'static str {
    static COMBINED: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    COMBINED.get_or_init(|| {
        let rt_core_h = taut_rt_src::RT_CORE_GEN_H_SRC;
        let core = taut_rt_src::PERCEUS_CORE_C_SRC;
        let portable = taut_rt_src::PORTABLE_CORE_C_SRC;
        let mut s = String::with_capacity(
            rt_core_h.len() + core.len() + portable.len() + TAUT_AOT_FREESTANDING_EXT_C.len() + 208,
        );
        s.push_str("#define TAUT_TARGET_FREESTANDING 1\n#define TAUT_PERCEUS_CORE_INCLUDED 1\n#define TAUT_PORTABLE_CORE_INCLUDED 1\n");
        s.push_str(rt_core_h);
        s.push('\n');
        s.push_str(core);
        s.push_str("\n#define TAUT_PORTABLE_BUF 1\n");
        s.push_str(portable);
        s.push_str("\n#undef TAUT_PORTABLE_BUF\n");
        s.push_str(TAUT_AOT_FREESTANDING_EXT_C);
        s
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_all_builtin_targets_and_inheritance() {
        let all = list_builtin_targets();
        assert!(all.len() >= 20, "expected >= 20 built-in targets, got {}", all.len());

        let rp = resolve_target("rp2040").expect("resolve rp2040");
        assert_eq!(rp.llvm_target, "thumbv6m-none-eabi");
        assert_eq!(rp.cpu.as_deref(), Some("cortex-m0plus"));
        assert!(rp.freestanding);
        assert!(rp.build_tags.contains(&"cortexm".to_string()));
        assert!(rp.build_tags.contains(&"rp2040".to_string()));

        let esp = resolve_target("esp32c3").expect("resolve esp32c3");
        assert_eq!(esp.llvm_target, "riscv32-unknown-none-elf");
        assert!(esp.freestanding);
        assert!(esp.cflags.iter().any(|f| f.contains("rv32imc")));

        let lnx = resolve_target("linux-x86_64").expect("resolve linux-x86_64");
        assert_eq!(lnx.llvm_target, "x86_64-unknown-linux-gnu");
        assert!(!lnx.freestanding);

        let lnx_cu = resolve_target("linux-x86_64-cuda").expect("resolve linux-x86_64-cuda");
        assert_eq!(lnx_cu.llvm_target, "x86_64-unknown-linux-gnu");
        assert!(!lnx_cu.freestanding);
        assert!(lnx_cu.build_tags.contains(&"cuda".to_string()));
        assert!(lnx_cu.cflags.iter().any(|f| f.contains("TAUT_TARGET_CUDA")));

        // DEF-68: `riscv64-freestanding` must use `-mcmodel=medany` for 0x8000_0000+ kernel linking.
        let rv64_fs = resolve_target("riscv64-freestanding").expect("resolve riscv64-freestanding");
        let rv64_args = rv64_fs.clang_compile_args();
        assert!(
            rv64_args.iter().any(|a| a == "-mcmodel=medany"),
            "expected `-mcmodel=medany` in riscv64-freestanding clang args, got {:?}",
            rv64_args
        );

        for &(tname, os_exp, tag_exp) in &[
            ("windows-x86_64-cuda", "windows", "cuda"),
            ("linux-x86_64-rocm", "linux", "rocm"),
            ("windows-x86_64-rocm", "windows", "rocm"),
            ("linux-x86_64-vulkan", "linux", "vulkan"),
            ("windows-x86_64-vulkan", "windows", "vulkan"),
        ] {
            let t = resolve_target(tname).unwrap_or_else(|e| panic!("resolve {}: {}", tname, e));
            assert_eq!(t.os, os_exp);
            assert!(t.build_tags.contains(&tag_exp.to_string()));
        }

        let raw = resolve_target("aarch64-unknown-linux-musl").expect("resolve raw triple");
        assert_eq!(raw.os, "linux");
        assert_eq!(raw.arch, "arm64");

        // Full cross-architecture coverage: x86, amd64, arm, arm64, wasm32, wasm64, esp32c3/esp32c6
        let x86 = resolve_target("x86").expect("resolve x86");
        assert_eq!(x86.llvm_target, "i686-unknown-linux-gnu");
        assert_eq!(x86.pointer_bits, 32);

        let win_x86 = resolve_target("windows-x86").expect("resolve windows-x86");
        assert_eq!(win_x86.llvm_target, "i686-pc-windows-msvc");
        assert_eq!(win_x86.os, "windows");
        assert_eq!(win_x86.arch, "x86");
        assert_eq!(win_x86.pointer_bits, 32);
        assert!(win_x86.is_windows());
        assert!(!win_x86.freestanding);
        for alias in ["windows-i686", "win32", "x86-windows"] {
            let a = resolve_target(alias).unwrap_or_else(|e| panic!("resolve {}: {}", alias, e));
            assert_eq!(a.llvm_target, "i686-pc-windows-msvc");
            assert_eq!(a.pointer_bits, 32);
        }

        let amd64 = resolve_target("amd64").expect("resolve amd64");
        assert_eq!(amd64.llvm_target, "x86_64-unknown-linux-gnu");
        assert_eq!(amd64.pointer_bits, 64);

        let arm = resolve_target("arm").expect("resolve arm");
        assert_eq!(arm.llvm_target, "armv7-unknown-linux-gnueabihf");
        assert_eq!(arm.pointer_bits, 32);

        let arm64 = resolve_target("arm64").expect("resolve arm64");
        assert_eq!(arm64.llvm_target, "aarch64-unknown-linux-gnu");
        assert_eq!(arm64.pointer_bits, 64);

        let w64 = resolve_target("wasm64").expect("resolve wasm64");
        assert_eq!(w64.llvm_target, "wasm64-unknown-unknown");
        assert_eq!(w64.pointer_bits, 64);
        assert!(w64.is_wasm() && w64.is_wasm64());

        let esp_c6 = resolve_target("esp32c6").expect("resolve esp32c6");
        assert_eq!(esp_c6.llvm_target, "riscv32-unknown-none-elf");
        assert!(esp_c6.freestanding);
        assert_eq!(resolve_target("esp32").expect("resolve esp32").name, "esp32c3");

        for &(tname, triple, arch) in &[
            ("riscv64-freestanding", "riscv64-unknown-none-elf", "riscv64"),
            ("aarch64-freestanding", "aarch64-unknown-none-elf", "aarch64"),
            ("x86_64-freestanding", "x86_64-unknown-none-elf", "x86_64"),
        ] {
            let t = resolve_target(tname).unwrap_or_else(|e| panic!("resolve {}: {}", tname, e));
            assert_eq!(t.llvm_target, triple);
            assert_eq!(t.os, "freestanding");
            assert_eq!(t.arch, arch);
            assert_eq!(t.pointer_bits, 64);
            assert!(t.freestanding);
            assert_eq!(t.binary_format, "elf");
        }
    }
}
