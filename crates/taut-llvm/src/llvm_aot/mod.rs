use crate::llvm_aot_rt::{
    TAUT_AOT_HTTP_C, TAUT_AOT_MAIN_CLI_C, TAUT_AOT_MAIN_RUN_C, TAUT_AOT_MAIN_STATS_C,
    TAUT_AOT_OS_C, TAUT_AOT_TINY_SCALAR_RT_C, TAUT_INLINE_IR_HELPERS,
    TAUT_NONATOMIC_RC_IR_HELPERS, TAUT_TBAA_METADATA, generate_aot_test_harness_c,
    taut_aot_runtime_c, taut_aot_runtime_core_only_c,
};
use crate::llvm_runtime::{
    TAUT_AOT_NET_C, TAUT_AOT_SYNC_C, TAUT_ATOMIC_RC_IR_HELPERS, taut_aot_systems_core_c,
};
pub use crate::llvm_runtime::emit_c_header;
use crate::lower_interfaces::DynInterfaceLayout;
use taut_rt_src::abi::{
    RC_MASK_ALL, TAG_CLOSURE, TAG_DYN, TAG_ERR, TAG_LIST, TAG_NONE, TAG_OK, TAG_SOME, TAG_TUPLE,
};
use crate::targets::{ResolvedTarget, taut_aot_freestanding_rt_c};
use crate::{
    CORE_SYSCALLS, expr_safe_for_consuming_in_place, generic_ty, is_consuming_cow_builtin,
    is_f32_type_expr, is_float_type_expr, is_rc_type_expr, is_text_type_expr, named_ty,
    parse_syscall_ret_ty, resolve_alias_ty, scalar_kind_of_ty,
};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use taut_syntax::*;

static AOT_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BlockMode {
    /// Produce an owned RC value (caller assumes ownership and will `rc_dec`).
    Owned,
    /// Produce a non-RC scalar value (`Int`, `Bool`, `Float`, `Ptr`, ...); RC temps flushed internally.
    Scalar,
    /// Statement/discarded context: propagates through `if`/`else if`/`match`/`block` so
    /// heterogeneous statement arms never upgrade to `Owned`, and always yields `"0"`.
    Discarded,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputKind {
    Executable,
    StaticLib,
    SharedLib,
    Object,
}

#[derive(Debug, Clone)]
pub struct BuildOptions {
    pub opt_level: String,
    pub output_kind: OutputKind,
    pub emit_ll_path: Option<PathBuf>,
    pub emit_header_path: Option<PathBuf>,
    pub debug_info: bool,
    pub link_libs: Vec<String>,
    pub link_dirs: Vec<String>,
    pub extra_c_sources: Vec<PathBuf>,
    /// Exact `(NodeId, inst)` keys of `List`/`Bytes`/`Array` index reads/writes statically proved in-bounds by `taut-verify`.
    pub proved_safe_indices: ProofSet,
    /// Exact `(NodeId, inst)` keys of integer `+`/`-`/`*`/`+=`/`-=`/`*=` statically proved overflow-free by `taut-verify`.
    pub proved_no_overflow: ProofSet,
    /// Exact `(NodeId, inst)` keys of integer `/`/`%`/`/=` statically proved non-zero divisor by `taut-verify`.
    pub proved_nonzero_divs: ProofSet,
    /// Per-function local variables proved non-escaping (Tier-2 escape analysis -> eliminates COW uniqueness checks).
    pub non_escaping_vars: BTreeMap<String, BTreeSet<String>>,
    /// Per-function local immutable scalar-only records proved safe for zero-malloc LLVM stack `alloca` promotion.
    pub stack_promotable_vars: BTreeMap<String, BTreeSet<String>>,
    /// Per-function `NodeId`s of owned RC local reads proved by `taut-mir` liveness to be Last-Use Moves.
    pub last_use_move_nodes: BTreeMap<String, BTreeSet<NodeId>>,
    /// Emit checked signed integer overflow traps for arithmetic NOT statically proved overflow-free.
    pub checked_overflow: bool,
    /// Optional target triple override for cross-compilation (e.g. `x86_64-unknown-linux-gnu`).
    pub target_triple: Option<String>,
    /// Optional resolved declarative target spec (from `targets/*.json` or built-in registry).
    pub resolved_target: Option<ResolvedTarget>,
    /// Optional cross-compilation sysroot directory (`--sysroot`).
    pub sysroot: Option<PathBuf>,
    /// Optional explicit linker override (`-fuse-ld=...`).
    pub linker: Option<String>,
    /// Optional PGO instrumentation output directory (`--pgo-gen <dir>` -> `-fprofile-instr-generate`).
    pub pgo_gen: Option<PathBuf>,
    /// Optional PGO profile data path (`--pgo-use <profdata>` -> `-fprofile-instr-use`).
    pub pgo_use: Option<PathBuf>,
    /// Optional persistent directory for content-addressed incremental `.o` build cache.
    pub build_cache_dir: Option<PathBuf>,
    /// Optimize aggressively for minimal output binary size (`-Oz`, section GC, dead-strip, symbol strip).
    pub optimize_size: bool,
    /// Strip local/debug symbols from the linked binary (`--strip`).
    pub strip_symbols: bool,
    /// Optional precomputed verified MIR passed down from the caller to eliminate duplicate
    /// verification passes during lowering and embedded GPU shader inlining.
    pub verified_mir: Option<taut_verify::VerifiedMir>,
    /// When true, emits the `taut run` stats/return-value `main()` wrapper even when OS syscalls are linked.
    pub force_run_stats_main: bool,
    /// When non-empty, emits a single-binary multi-test AOT harness calling each listed `@test fn`.
    pub test_harness_fns: Vec<String>,
    /// Run MIR -> LLVM IR SMT (`QF_BV`) translation validation before invoking clang (`--validate-lowering`).
    pub validate_lowering: bool,
    /// Optional pre-lowered SSA `taut-mir` program passed down via `apply_ssa_mir`.
    pub ssa_mir: Option<taut_mir::MirProgram>,
    /// Enable progressive single-source `taut-mir` -> LLVM AOT lowering for eligible pure functions
    /// (strictly fail-closed fallback to AST codegen for constructs outside the verified MIR subset).
    pub use_mir_llvm_lowering: bool,
    /// When building `--lib static`, omit bundling `taut_rt_*.o` so multiple Taut static libraries
    /// or a Taut host binary can share a single runtime without duplicate symbol collisions.
    pub no_runtime: bool,
    /// Optional shared-library install name (`-Wl,-install_name,<name>` on macOS,
    /// `-Wl,-soname,<name>` on Linux/ELF) for `--lib shared`.
    pub shared_soname: Option<String>,
}

impl Default for BuildOptions {
    fn default() -> Self {
        Self {
            opt_level: "O3".into(),
            output_kind: OutputKind::Executable,
            emit_ll_path: None,
            emit_header_path: None,
            debug_info: false,
            link_libs: Vec::new(),
            link_dirs: Vec::new(),
            extra_c_sources: Vec::new(),
            proved_safe_indices: ProofSet::new(),
            proved_no_overflow: ProofSet::new(),
            proved_nonzero_divs: ProofSet::new(),
            non_escaping_vars: BTreeMap::new(),
            stack_promotable_vars: BTreeMap::new(),
            last_use_move_nodes: BTreeMap::new(),
            checked_overflow: std::env::var("TAUT_UNCHECKED_OVERFLOW").as_deref() != Ok("1"),
            target_triple: None,
            resolved_target: None,
            sysroot: None,
            linker: None,
            pgo_gen: None,
            pgo_use: None,
            build_cache_dir: None,
            optimize_size: false,
            strip_symbols: false,
            verified_mir: None,
            force_run_stats_main: false,
            test_harness_fns: Vec::new(),
            validate_lowering: false,
            ssa_mir: None,
            use_mir_llvm_lowering: true,
            no_runtime: false,
            shared_soname: None,
        }
    }
}

impl BuildOptions {
    /// Applies all proof-guided optimization facts from `taut_verify::VerifiedMir`.
    pub fn apply_verified_mir(&mut self, mir: &taut_verify::VerifiedMir) {
        self.proved_safe_indices = mir.proved_safe_indices.clone();
        self.proved_no_overflow = mir.proved_no_overflow.clone();
        self.proved_nonzero_divs = mir.proved_nonzero_divs.clone();
        self.non_escaping_vars = mir.non_escaping_vars.clone();
        self.stack_promotable_vars = mir.stack_promotable_vars.clone();
        self.verified_mir = Some(mir.clone());
    }

    /// Applies SSA/CFG liveness Last-Use Move `NodeId`s and stores the SSA MIR program for
    /// progressive single-source `taut-mir` -> LLVM AOT lowering.
    pub fn apply_ssa_mir(&mut self, mir: &taut_mir::MirProgram) {
        self.last_use_move_nodes = taut_mir::collect_last_use_move_nodes(mir);
        self.ssa_mir = Some(mir.clone());
    }

    /// Drops heavy frontend proof sets, `VerifiedMir`, and SSA `MirProgram` once LLVM IR
    /// generation has finished so `clang` compilation workers don't carry frontend RAM.
    pub fn clear_frontend_state(&mut self) {
        self.proved_safe_indices = ProofSet::new();
        self.proved_no_overflow = ProofSet::new();
        self.proved_nonzero_divs = ProofSet::new();
        self.non_escaping_vars.clear();
        self.stack_promotable_vars.clear();
        self.last_use_move_nodes.clear();
        self.verified_mir = None;
        self.ssa_mir = None;
    }
}

#[derive(Debug, Clone)]
pub struct BuildArtifact {
    pub output_path: String,
    pub llvm_ir_bytes: usize,
    pub binary_bytes: u64,
    pub opt_level: String,
    pub cached_objects: usize,
    pub compiled_objects: usize,
    pub ir_emit_ms: f64,
    pub tv_ms: f64,
    pub clang_link_ms: f64,
    pub whole_build_cache_hit: bool,
}

use taut_lower::layout::{
    EnumVariantLayout as LlvmEnumVariantLayout, FieldLayout as LlvmFieldLayout,
    FnMeta as LlvmFnMeta, LayoutTable, RecordLayout as LlvmRecordLayout,
};
use taut_lower::ownership::OwnershipPlan;

fn ir_uses_os_syscalls(ir: &str) -> bool {
    ir.contains("call i64 @taut_sys_")
}

fn ir_uses_http_syscalls(ir: &str) -> bool {
    ir.contains("call i64 @taut_sys_http_")
}

fn ir_uses_sync_runtime(ir: &str) -> bool {
    ir.contains("call i64 @taut_thread_")
        || ir.contains("call i64 @taut_atomic_")
        || ir.contains("call i64 @taut_mutex_")
        || ir.contains("call i64 @taut_condvar_")
        || ir.contains("call i64 @taut_chan_")
        || ir.contains("call i64 @taut_sched_")
        || ir.contains("call void @taut_sched_")
        || ir.contains("call i64 @taut_blocking_")
        || ir.contains("call i64 @taut_net_dns_async_")
}

fn ir_uses_net_runtime(ir: &str) -> bool {
    ir.contains("call i64 @taut_net_")
        || ir.contains("call i64 @taut_reactor_")
        || ir.contains("call i64 @taut_time_")
}

/// Sound whitelist check: returns `true` only if every `@taut_*` runtime symbol called in `ir`
/// (ignoring user functions `@taut_fn_*` and top-level `declare` lines) is provided by
/// `TAUT_AOT_TINY_SCALAR_RT_C`.
fn ir_fits_tiny_scalar_rt(ir: &str) -> bool {
    const ALLOWED: &[&str] = &[
        "taut_rt_assert_fail",
        "taut_rt_overflow_trap",
        "taut_rt_panic",
        "taut_trace_push",
        "taut_trace_pop",
        "taut_rt_print_int",
        "taut_rt_print_float",
        "taut_rt_print_bool",
        "taut_rt_print_text",
        "taut_rt_print_int_part",
        "taut_rt_print_float_part",
        "taut_rt_print_bool_part",
        "taut_rt_print_text_part",
        "taut_cov_hit",
    ];
    for line in ir.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("declare ") || trimmed.starts_with(';') {
            continue;
        }
        let mut rest = trimmed;
        while let Some(pos) = rest.find("@taut_") {
            let after = &rest[pos + 1..];
            let end = after
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(after.len());
            let sym = &after[..end];
            if !sym.starts_with("taut_fn_") && !ALLOWED.contains(&sym) {
                return false;
            }
            rest = &after[end..];
        }
    }
    true
}

fn ir_calls_any_sym(ir: &str, syms: &[&str]) -> bool {
    for line in ir.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("declare ") || trimmed.starts_with(';') {
            continue;
        }
        if syms.iter().any(|s| trimmed.contains(s)) {
            return true;
        }
    }
    false
}

/// Returns `true` if `ir` calls any symbol from `taut_portable_core.c`'s `TAUT_PORTABLE_TEXT`
/// or `TAUT_PORTABLE_BUF` sections.
fn ir_uses_portable_text(ir: &str) -> bool {
    const SYMS: &[&str] = &[
        "@taut_byte_at(",
        "@taut_str_slice(",
        "@taut_byte_to_text(",
        "@taut_str_concat(",
        "@taut_text_cstr_ptr(",
        "@taut_int_to_float(",
        "@taut_float_to_int(",
        "@taut_float_is_nan(",
        "@taut_float_is_finite(",
        "@taut_float_bits(",
        "@taut_float_to_text(",
        "@taut_parse_float(",
        "@taut_int_to_text(",
        "@taut_float_fmt_fixed(",
        "@taut_int_fmt_radix(",
        "@taut_buf_new(",
        "@taut_buf_finish(",
        "@taut_buf_push_str(",
        "@taut_buf_push_slice(",
        "@taut_buf_push_bytes_range(",
        "@taut_buf_push_byte(",
        "@taut_buf_push_int(",
    ];
    ir_calls_any_sym(ir, SYMS)
}

fn ir_uses_weak_rt(ir: &str) -> bool {
    const SYMS: &[&str] = &["@taut_weak_"];
    ir_calls_any_sym(ir, SYMS)
}

fn ir_uses_ext_list_rt(ir: &str) -> bool {
    const SYMS: &[&str] = &[
        "@taut_flat_",
        "@taut_cstruct_",
        "@taut_list_pop_shrink(",
        "@taut_list_clear(",
        "@taut_list_extend(",
        "@taut_list_slice(",
    ];
    ir_calls_any_sym(ir, SYMS)
}

fn ir_uses_async_rt(ir: &str) -> bool {
    const SYMS: &[&str] = &[
        "@taut_async_",
        "@taut_cell_",
        "@taut_sched_spawn_async",
        "@taut_blocking_",
        "@taut_net_dns_async_",
    ];
    ir_calls_any_sym(ir, SYMS)
}

fn sha256_hex_parts(parts: &[&[u8]]) -> String {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
        h.update(b"\x00");
    }
    format!("{:x}", h.finalize())
}

/// Returns the default persistent `.o` / `fastbin` incremental build cache directory
/// (`TAUT_BUILD_CACHE_DIR` or `<TAUT_CACHE_DIR|OS user cache>/build`).
pub fn default_build_cache_dir() -> PathBuf {
    taut_syntax::cache::build_cache_dir()
}

/// Recursively computes `(file_count, total_bytes)` for an intermediate/cache directory.
pub fn cache_dir_stats(dir: &Path) -> (usize, u64) {
    taut_syntax::cache::cache_tree_stats(dir)
}

/// Prunes orphan `*_tmp_*` / `*.tmp` / `*.ll` intermediate files and enforces `max_bytes`
/// via two-tier per-bucket + access-LRU eviction. Returns `(removed_files, freed_bytes)`.
pub fn prune_build_cache(dir: &Path, max_bytes: u64) -> Result<(usize, u64), String> {
    let policy = taut_syntax::cache::GcPolicy::manual_budget(max_bytes, None);
    let stats = taut_syntax::cache::prune_cache_tree(dir, &policy)?;
    Ok((stats.removed_files, stats.freed_bytes))
}

fn resolve_build_cache_dir(opts: &BuildOptions) -> Option<PathBuf> {
    if taut_syntax::cache::disk_cache_disabled() {
        return None;
    }
    if let Some(d) = &opts.build_cache_dir {
        return Some(d.clone());
    }
    Some(default_build_cache_dir())
}

fn strip_llvm_param_names(params: &str) -> String {
    if params.trim().is_empty() {
        return String::new();
    }
    let mut out_parts = Vec::new();
    for raw in params.split(',') {
        let mut kept = Vec::new();
        for tok in raw.split_whitespace() {
            if !tok.starts_with('%') {
                kept.push(tok);
            }
        }
        out_parts.push(kept.join(" "));
    }
    out_parts.join(", ")
}

fn extract_sym_decls_from_ir(ir_chunk: &str) -> Vec<(String, String)> {
    let mut decls = Vec::new();
    for line in ir_chunk.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("define ") {
            let after_link = rest
                .strip_prefix("internal ")
                .or_else(|| rest.strip_prefix("hidden "))
                .or_else(|| rest.strip_prefix("private "))
                .or_else(|| rest.strip_prefix("dso_local "))
                .unwrap_or(rest);
            if let Some(at_pos) = after_link.find('@') {
                let ret_ty = after_link[..at_pos].trim();
                let from_at = &after_link[at_pos..];
                if let Some(lparen) = from_at.find('(') {
                    let sym = from_at[..lparen].trim();
                    let after_lp = &from_at[lparen + 1..];
                    if let Some(rparen) = after_lp.find(')') {
                        let params_clean = strip_llvm_param_names(&after_lp[..rparen]);
                        decls.push((
                            sym.to_string(),
                            format!("declare {} {}({})\n", ret_ty, sym, params_clean),
                        ));
                    }
                }
            }
        } else if trimmed.starts_with("@__vtable__") {
            if let Some((sym_part, rhs)) = trimmed.split_once('=') {
                let sym = sym_part.trim();
                if let Some(cpos) = rhs.find("constant ") {
                    let after_c = &rhs[cpos + "constant ".len()..];
                    if let Some(rbrack) = after_c.find(']') {
                        let arr_ty = &after_c[..=rbrack];
                        decls.push((
                            sym.to_string(),
                            format!("{} = external constant {}\n", sym, arr_ty),
                        ));
                    }
                }
            }
        }
    }
    decls
}

/// Collects every `@<ident>` symbol token (including the leading `@`, e.g. `@taut_fn_foo` or
/// `@llvm.sadd.with.overflow.i64`) appearing in `ir` in a single O(|ir|) linear scan.
/// Eliminates O(num_symbols * |ir|) repeated substring scanning during multi-package IR emission.
fn collect_referenced_at_syms<'a>(
    ir: &'a str,
    out: &mut std::collections::HashSet<&'a str>,
) {
    let bytes = ir.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            let start = i;
            i += 1;
            while i < bytes.len()
                && matches!(bytes[i], b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' | b'.')
            {
                i += 1;
            }
            if i > start + 1 {
                out.insert(&ir[start..i]);
            }
        } else {
            i += 1;
        }
    }
}

fn hash_c_source_tree(csrc: &Path, visited: &mut BTreeSet<PathBuf>, h: &mut Sha256) {
    let canon = fs::canonicalize(csrc).unwrap_or_else(|_| csrc.to_path_buf());
    if !visited.insert(canon.clone()) {
        return;
    }
    h.update(canon.to_string_lossy().as_bytes());
    h.update(b"\x00");
    if let Ok(bytes) = fs::read(&canon) {
        h.update(&bytes);
        h.update(b"\x00");
        if let Some(parent) = canon.parent() {
            let text = String::from_utf8_lossy(&bytes);
            for line in text.lines() {
                let t = line.trim();
                if let Some(rest) = t.strip_prefix("#include \"") {
                    if let Some((inc, _)) = rest.split_once('"') {
                        let cand = parent.join(inc);
                        if cand.is_file() {
                            hash_c_source_tree(&cand, visited, h);
                        }
                    }
                }
            }
        }
    }
}

fn ir_uses_systems_core(ir: &str) -> bool {
    ir.contains("call i64 @taut_bytes_")
        || ir.contains("call i64 @taut_list_data_ptr")
        || ir.contains("call i64 @taut_list_elem_stride")
        || ir.contains("call i64 @taut_slice_")
        || ir.contains("call i64 @taut_cstruct_")
        || ir.contains("call i64 @taut_raw_")
        || ir.contains("call i64 @taut_f32_")
        || ir.contains("call i64 @taut_parse_f32")
        || ir.contains("call i64 @taut_text_cstr_")
        || ir.contains("call i64 @taut_cstr_")
        || ir.contains("call i64 @taut_text_to_bytes")
        || ir.contains("call i64 @taut_clz")
        || ir.contains("call i64 @taut_ctz")
        || ir.contains("call i64 @taut_popcnt")
        || ir.contains("call i64 @taut_bswap")
        || ir.contains("call i64 @taut_rot")
        || ir.contains("call i64 @taut_gpu_")
        || ir.contains("call i64 @taut_sys_fs_")
        || ir_uses_net_runtime(ir)
}

pub fn compile_to_native_binary(
    program: &Program,
    output_path: &Path,
    emit_ll_path: Option<&Path>,
    opt_level: &str,
) -> Result<BuildArtifact, String> {
    let opts = BuildOptions {
        opt_level: opt_level.to_string(),
        output_kind: OutputKind::Executable,
        emit_ll_path: emit_ll_path.map(PathBuf::from),
        ..BuildOptions::default()
    };
    compile_with_options(program, output_path, &opts)
}

pub(super) fn resolve_sanitize_mode() -> Option<String> {
    std::env::var("TAUT_SANITIZE")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
}

pub(super) fn host_clang_version_sig() -> &'static str {
    static SIG: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    SIG.get_or_init(|| {
        Command::new("clang")
            .arg("--version")
            .output()
            .ok()
            .filter(|o| o.status.success())
            .and_then(|o| {
                String::from_utf8_lossy(&o.stdout)
                    .lines()
                    .next()
                    .map(|l| l.trim().to_string())
            })
            .unwrap_or_else(|| "clang-unknown".to_string())
    })
}

fn runtime_c_templates_digest() -> &'static str {
    static DIGEST: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    DIGEST.get_or_init(|| {
        sha256_hex_parts(&[
            env!("CARGO_PKG_VERSION").as_bytes(),
            host_clang_version_sig().as_bytes(),
            taut_aot_runtime_c().as_bytes(),
            taut_rt_src::RT_CORE_LLVM_IR_SRC.as_bytes(),
            taut_rt_src::RT_CORE_ABI_LLVM_IR_SRC.as_bytes(),
            taut_rt_src::RT_SYNC_ABI_LLVM_IR_SRC.as_bytes(),
            taut_rt_src::RT_PAL_DARWIN_LLVM_IR_SRC.as_bytes(),
            taut_rt_src::RT_PAL_LINUX_LLVM_IR_SRC.as_bytes(),
            taut_rt_src::RT_PAL_WINDOWS_LLVM_IR_SRC.as_bytes(),
            taut_aot_systems_core_c().as_bytes(),
            TAUT_AOT_SYNC_C.as_bytes(),
            TAUT_AOT_NET_C.as_bytes(),
            TAUT_AOT_OS_C.as_bytes(),
            TAUT_AOT_HTTP_C.as_bytes(),
            TAUT_AOT_MAIN_CLI_C.as_bytes(),
            TAUT_AOT_MAIN_STATS_C.as_bytes(),
            TAUT_AOT_MAIN_RUN_C.as_bytes(),
        ])
    })
}

fn compute_fast_whole_build_key(program: &Program, opts: &BuildOptions, opt_flag: &str) -> String {
    let sanitize_mode = resolve_sanitize_mode();
    compute_fast_whole_build_key_with_sanitize(program, opts, opt_flag, sanitize_mode.as_deref())
}

fn compute_fast_whole_build_key_with_sanitize(
    program: &Program,
    opts: &BuildOptions,
    opt_flag: &str,
    sanitize_mode: Option<&str>,
) -> String {
    let mut h = Sha256::new();
    h.update(b"fastbin-v2-mir100\x00");
    h.update(runtime_c_templates_digest().as_bytes());
    h.update(b"\x00");
    h.update(taut_verify::program_full_hash(program).as_bytes());
    h.update(b"\x00");
    let legacy_c_pal = std::env::var("TAUT_RT_LEGACY_C_PAL").as_deref() == Ok("1");
    let opts_sig = format!(
        "opt={}|kind={:?}|dbg={}|size={}|strip={}|chk_ov={}|mir_ll={}|triple={:?}|rt={:?}|sysroot={:?}|linker={:?}|L={:?}|l={:?}|safe={:?}|noov={:?}|nzdiv={:?}|nesc={:?}|stack={:?}|lum={:?}|run_main={}|tests={:?}|no_rt={}|soname={:?}|san={}|pal={}|pgo_gen={:?}|pgo_use={:?}",
        opt_flag,
        opts.output_kind,
        opts.debug_info,
        opts.optimize_size,
        opts.strip_symbols,
        opts.checked_overflow,
        opts.use_mir_llvm_lowering,
        opts.target_triple,
        opts.resolved_target,
        opts.sysroot,
        opts.linker,
        opts.link_dirs,
        opts.link_libs,
        opts.proved_safe_indices,
        opts.proved_no_overflow,
        opts.proved_nonzero_divs,
        opts.non_escaping_vars,
        opts.stack_promotable_vars,
        opts.last_use_move_nodes,
        opts.force_run_stats_main,
        opts.test_harness_fns,
        opts.no_runtime,
        opts.shared_soname,
        sanitize_mode.unwrap_or(""),
        if legacy_c_pal { "legacy-c" } else { "pure-taut-d36b" },
        opts.pgo_gen,
        opts.pgo_use,
    );
    h.update(opts_sig.as_bytes());
    h.update(b"\x00");

    // Hash contents of every companion C/ObjC source file (`@ffi.c_src` and `extra_c_sources`)
    let target_os_tag = if cfg!(target_os = "macos") {
        "macos"
    } else if cfg!(target_os = "windows") {
        "windows"
    } else {
        "linux"
    };
    let mut c_sources: Vec<PathBuf> = Vec::new();
    for item in &program.items {
        let (attrs_opt, span_fid) = match item {
            Item::ExternFn(e) => (Some(&e.attrs), e.span.file_id),
            Item::Fn(f) => (Some(&f.attrs), f.span.file_id),
            Item::Record(r) => (Some(&r.attrs), r.span.file_id),
            _ => (None, 0),
        };
        if let Some(attrs) = attrs_opt {
            let src_dir = program
                .source_files
                .get(span_fid as usize)
                .and_then(|sf| Path::new(sf).parent().map(|p| p.to_path_buf()));
            for rel in taut_syntax::layout::extract_c_sources_for_os(attrs, target_os_tag) {
                let candidate = if let Some(dir) = &src_dir {
                    let p = dir.join(&rel);
                    if p.exists() { p } else { PathBuf::from(&rel) }
                } else {
                    PathBuf::from(&rel)
                };
                let canon = fs::canonicalize(&candidate).unwrap_or(candidate);
                if !c_sources.contains(&canon) {
                    c_sources.push(canon);
                }
            }
        }
    }
    for csrc in &opts.extra_c_sources {
        let canon = fs::canonicalize(csrc).unwrap_or_else(|_| csrc.clone());
        if !c_sources.contains(&canon) {
            c_sources.push(canon);
        }
    }
    let mut visited = BTreeSet::new();
    for csrc in &c_sources {
        hash_c_source_tree(csrc, &mut visited, &mut h);
    }
    format!("{:x}", h.finalize())
}


#[allow(dead_code)]
mod analysis;
#[allow(dead_code)]
mod analysis_pod;
mod c_abi;
pub(crate) mod driver;
#[allow(dead_code)]
mod exprs;
#[allow(dead_code)]
mod exprs_calls;
#[allow(dead_code)]
mod exprs_fresh;
#[allow(dead_code)]
mod fn_gen;
#[allow(dead_code)]
mod fn_gen_flat;
#[allow(dead_code)]
mod fn_gen_infer;
#[allow(dead_code)]
mod fn_gen_simd;
mod ir_module;
mod mir_codegen;
#[allow(dead_code)]
mod mir_lower;
#[allow(dead_code)]
mod mir_lower_emit;
mod rt_parallel;
#[allow(dead_code)]
mod stmts;
#[allow(dead_code)]
mod stmts_assign;

pub use mir_codegen::MirLlvmLoweringStats;

pub use driver::{
    compile_and_run_for_test, compile_cached_exec_path, compile_owned_with_options,
    compile_with_options, has_clang, has_llvm_lli, run_c_driver_against_taut_lib_for_test,
};
pub use ir_module::{
    emit_llvm_ir, emit_llvm_ir_units_with_build_options, emit_llvm_ir_with_build_options,
    emit_llvm_ir_with_mir_stats, emit_llvm_ir_with_options,
};
pub(crate) use ir_module::emit_llvm_ir_and_prepared;
use analysis::*;
use analysis_pod::*;
use c_abi::*;

struct LlvmLoopCtx {
    label: Option<String>,
    hdr_lbl: String,
    exit_lbl: String,
    rc_scope_depth: usize,
    temp_scope_depth: usize,
    res_slot: Option<String>,
    res_is_rc: bool,
    res_expected: Option<TypeExpr>,
}

struct LlvmSavedLexical {
    var_ptrs: BTreeMap<String, String>,
    var_types: BTreeMap<String, TypeExpr>,
    owned_rc_vars: BTreeSet<String>,
    borrowed_rc_vars: BTreeSet<String>,
    known_flat_pod_list_vars: BTreeSet<String>,
    stack_record_allocas: BTreeMap<String, (String, usize)>,
    stack_cstruct_allocas: BTreeMap<String, (String, usize, usize)>,
    stack_array_allocas: BTreeMap<String, (String, &'static str, usize, usize, usize)>,
}

struct AsyncPreemptCtx {
    frame_slots: BTreeMap<String, i64>,
    next_state_id: i64,
    extra_switch_cases: Vec<(i64, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FlatPodFieldLayout {
    pub(super) offset: usize,
    pub(super) width: usize,
    pub(super) is_signed: bool,
    pub(super) llvm_ty: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FlatPodLayout {
    pub(super) fields: Vec<FlatPodFieldLayout>,
    pub(super) elem_bytes: usize,
    pub(super) has_padding: bool,
    pub(super) all_wide64: bool,
}

static EMPTY_STATIC_GLOBALS: BTreeMap<String, (String, TypeExpr, StaticStorage, i64)> =
    BTreeMap::new();
static EMPTY_CONST_STRS: BTreeMap<String, String> = BTreeMap::new();
static EMPTY_TEXT_CMP_NODES: BTreeSet<NodeId> = BTreeSet::new();
static EMPTY_PROOF_SET: ProofSet = ProofSet::new();
static EMPTY_RODATA_ARRAYS: BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec> =
    BTreeMap::new();

struct LlvmFnGen<'a> {
    alias_bases: &'a BTreeMap<String, TypeExpr>,
    records: &'a BTreeMap<String, LlvmRecordLayout>,
    record_names: &'a BTreeSet<String>,
    enum_names: &'a BTreeSet<String>,
    field_to_idx: &'a BTreeMap<String, usize>,
    enum_tags: &'a BTreeMap<String, i64>,
    enum_variants: &'a BTreeMap<String, LlvmEnumVariantLayout>,
    fn_metas: &'a BTreeMap<String, LlvmFnMeta>,
    syscall_map: &'a BTreeMap<String, &'static str>,
    layout_engine: &'a LayoutEngine,
    extern_fns: &'a BTreeMap<String, ExternFnDecl>,
    static_globals: &'a BTreeMap<String, (String, TypeExpr, StaticStorage, i64)>,
    const_str_lits: &'a BTreeMap<String, String>,
    text_cmp_nodes: &'a BTreeSet<NodeId>,
    rodata_arrays: &'a BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec>,
    dyn_interfaces: &'a BTreeMap<String, DynInterfaceLayout>,
    vtable_ifaces: &'a BTreeMap<String, String>,
    proved_safe_indices: &'a ProofSet,
    proved_no_overflow: &'a ProofSet,
    proved_nonzero_divs: &'a ProofSet,
    non_escaping_vars: &'a BTreeMap<String, BTreeSet<String>>,
    stack_promotable_vars: &'a BTreeMap<String, BTreeSet<String>>,
    last_use_move_nodes: &'a BTreeMap<String, BTreeSet<NodeId>>,
    non_escaping_pod_params: &'a BTreeSet<(String, usize)>,
    sret_pod_fns: &'a BTreeMap<String, LlvmRecordLayout>,
    opt_unboxed_fns: &'a BTreeSet<String>,
    opt_unboxed_methods: &'a BTreeMap<String, OptUnboxedMethodKind>,
    checked_overflow: bool,
    string_globals: &'a mut Vec<(String, String)>,
    string_intern: &'a mut BTreeMap<String, String>,
    unit_enum_tags: &'a mut BTreeSet<i64>,
    rcmask_globals: &'a mut Vec<(String, Vec<u64>)>,
    const_obj_globals: &'a mut Vec<(String, i64, i64, i64, Vec<u8>)>,
    debug_sp_id: Option<u32>,
    dbg_locs: &'a mut Vec<(u32, u32, u32, u32)>,
    next_md_id: &'a mut u32,
    tmp: usize,
    lbl: usize,
    slot_id: usize,
    entry_allocas: String,
    code: String,
    var_ptrs: BTreeMap<String, String>,
    var_types: BTreeMap<String, TypeExpr>,
    inout_vars: BTreeSet<String>,
    owned_rc_vars: BTreeSet<String>,
    borrowed_rc_vars: BTreeSet<String>,
    always_unique_vars: BTreeSet<String>,
    fresh_heap_unique_vars: BTreeSet<String>,
    known_flat_pod_list_vars: BTreeSet<String>,
    flat_pod_push_cache: BTreeMap<String, (String, String)>,
    always_unique_fields: BTreeSet<(String, String)>,
    pending_inout_unique_hoists: BTreeMap<usize, Vec<String>>,
    stack_promoted_locals: BTreeSet<String>,
    stack_record_allocas: BTreeMap<String, (String, usize)>,
    stack_cstruct_allocas: BTreeMap<String, (String, usize, usize)>,
    stack_array_allocas: BTreeMap<String, (String, &'static str, usize, usize, usize)>,
    interproc_uniqueness: &'a InterprocUniqueness,
    cur_stack_promotable: BTreeSet<String>,
    fn_calls_freeze: bool,
    cur_last_use_move_nodes: BTreeSet<NodeId>,
    active_arena_mark: Option<String>,
    no_cow_active: bool,
    no_runtime: bool,
    rc_scopes: Vec<Vec<(String, String)>>,
    stack_rc_scopes: Vec<Vec<(String, LlvmRecordLayout)>>,
    temp_rc_scopes: Vec<Vec<String>>,
    loop_stack: Vec<LlvmLoopCtx>,
    fn_returns_rc: bool,
    fn_ret_ty: Option<TypeExpr>,
    sret_out: Option<(String, LlvmRecordLayout)>,
    opt_unboxed_ret: bool,
    self_var: Option<String>,
    cur_fn_preemptible: bool,
    async_preempt_ctx: Option<AsyncPreemptCtx>,
    cur_fn_name: String,
    cur_fn_musttail: bool,
    cur_fn_param_count: usize,
    source_files: &'a [String],
    drop_tags: &'a BTreeSet<i64>,
    has_drops: bool,
    c_abi_arch: CAbiArch,
    cross_unit_linkage: bool,
    lib_export_mode: bool,
    string_prefix: String,
    enable_trace: bool,
    trace_active: bool,
    target_cpu_attr: bool,
    target_is_macho: bool,
    terminated: bool,
}

/// Normalizes `@codegen.link_section(...)` names for the active object format (`DEF-74`).
///
/// ELF and PE/COFF accept single-segment section names such as `.text.boot` or `.data.boot`,
/// whereas Darwin Mach-O (LLVM/Apple `ld64`) strictly requires comma-separated
/// `"<segment>,<section>"` pairs with `section.len() <= 16`. Explicit Mach-O pairs containing `,`
/// are preserved verbatim; ELF-style names on Mach-O are mapped cleanly to `__TEXT,__<san>` /
/// `__DATA,__<san>` (and `.rodata` -> `__TEXT,__const`).
pub(crate) fn normalize_llvm_link_section(raw_sec: &str, is_macho: bool, is_data: bool) -> String {
    let trimmed = raw_sec.trim();
    if !is_macho || trimmed.contains(',') {
        return trimmed.to_string();
    }
    if trimmed == ".rodata" {
        return "__TEXT,__const".to_string();
    }
    let seg = if trimmed.starts_with(".text") || trimmed.starts_with(".rodata") {
        "__TEXT"
    } else if trimmed.starts_with(".data") || trimmed.starts_with(".bss") || is_data {
        "__DATA"
    } else {
        "__TEXT"
    };
    let stripped = trimmed.trim_start_matches('.');
    let mut sect = String::with_capacity(16);
    if !stripped.starts_with("__") {
        sect.push_str("__");
    }
    for ch in stripped.chars() {
        if sect.len() >= 16 {
            break;
        }
        if ch.is_ascii_alphanumeric() || ch == '_' {
            sect.push(ch);
        } else {
            sect.push('_');
        }
    }
    if sect.len() <= 2 {
        sect.clear();
        sect.push_str(if is_data { "__data" } else { "__text" });
    }
    format!("{},{}", seg, sect)
}

static EMPTY_DROP_TAGS: BTreeSet<i64> = BTreeSet::new();
static EMPTY_INTERPROC_UNIQUENESS: InterprocUniqueness = InterprocUniqueness {
    fresh_unique_fns: BTreeSet::new(),
    fresh_unique_fields: BTreeMap::new(),
    non_escaping_params: BTreeSet::new(),
    non_escaping_record_fields: BTreeSet::new(),
};

#[derive(Clone, Copy)]
enum DirectCallMode<'a> {
    Sret(&'a str),
    OptUnboxed,
}

#[cfg(test)]
mod fastbin_key_tests {
    use super::*;

    #[test]
    fn fastbin_key_incorporates_sanitize_mode_and_pgo() {
        let prog = taut_syntax::parse("pub fn main() Int { 42 }\n").expect("parse");
        let opts = BuildOptions::default();
        let k_plain = compute_fast_whole_build_key_with_sanitize(&prog, &opts, "-O2", None);
        let k_empty = compute_fast_whole_build_key_with_sanitize(&prog, &opts, "-O2", Some(""));
        let k_asan = compute_fast_whole_build_key_with_sanitize(
            &prog,
            &opts,
            "-O2",
            Some("address,undefined"),
        );
        let k_tsan =
            compute_fast_whole_build_key_with_sanitize(&prog, &opts, "-O2", Some("thread"));
        assert_eq!(k_plain, k_empty);
        assert_ne!(
            k_plain, k_asan,
            "fastbin key must change when TAUT_SANITIZE=address,undefined is enabled"
        );
        assert_ne!(
            k_plain, k_tsan,
            "fastbin key must change when TAUT_SANITIZE=thread is enabled"
        );
        assert_ne!(
            k_asan, k_tsan,
            "fastbin key must distinguish sanitizer modes"
        );

        let mut opts_pgo = opts.clone();
        opts_pgo.pgo_gen = Some(PathBuf::from("/tmp/prof.profraw"));
        let k_pgo = compute_fast_whole_build_key_with_sanitize(&prog, &opts_pgo, "-O2", None);
        assert_ne!(k_plain, k_pgo, "fastbin key must distinguish PGO options");
    }

    #[test]
    fn def74_macho_and_elf_link_section_normalization_and_ir_emit() {
        // 1. Direct unit checks for ELF vs Mach-O normalization (incl. 16-char Mach-O cap).
        assert_eq!(normalize_llvm_link_section(".text.boot", false, false), ".text.boot");
        assert_eq!(normalize_llvm_link_section(".data.boot", false, true), ".data.boot");
        assert_eq!(normalize_llvm_link_section(".text.boot", true, false), "__TEXT,__text_boot");
        assert_eq!(normalize_llvm_link_section(".rodata", true, true), "__TEXT,__const");
        assert_eq!(normalize_llvm_link_section(".rodata.boot", true, true), "__TEXT,__rodata_boot");
        assert_eq!(normalize_llvm_link_section(".data.boot", true, true), "__DATA,__data_boot");
        assert_eq!(normalize_llvm_link_section(".bss.stack", true, true), "__DATA,__bss_stack");
        assert_eq!(normalize_llvm_link_section("__TEXT,__custom", true, false), "__TEXT,__custom");
        let long_norm = normalize_llvm_link_section(".text.very_long_custom_boot_section_name", true, false);
        let (seg, sect) = long_norm.split_once(',').expect("Mach-O comma-separated section");
        assert_eq!(seg, "__TEXT");
        assert!(sect.len() <= 16, "Mach-O sectname `{}` exceeded 16 chars", sect);

        // 2. End-to-end LLVM IR emit check for Darwin Mach-O vs freestanding ELF64.
        let src = r#"
@codegen.link_section(".text.boot")
pub fn boot_entry() Int { 42 }

@codegen.link_section(".data.boot")
@static_global
var g_boot_flag Int = 7

pub fn main() Int { boot_entry() + g_boot_flag }
"#;
        let prog = taut_syntax::parse(src).expect("parse def74");

        let mut opts_macho = BuildOptions::default();
        opts_macho.target_triple = Some("arm64-apple-darwin".to_string());
        let ir_macho =
            emit_llvm_ir_with_build_options(&prog, &opts_macho).expect("emit Mach-O IR");
        assert!(
            ir_macho.contains("section \"__TEXT,__text_boot\""),
            "DEF-74: Mach-O function IR must normalize `.text.boot` to `__TEXT,__text_boot`:\n{}",
            ir_macho
        );
        assert!(
            ir_macho.contains("section \"__DATA,__data_boot\""),
            "DEF-74: Mach-O global IR must normalize `.data.boot` to `__DATA,__data_boot`:\n{}",
            ir_macho
        );
        assert!(
            !ir_macho.contains("section \".text.boot\"") && !ir_macho.contains("section \".data.boot\""),
            "DEF-74: raw ELF section names must not survive in Mach-O LLVM IR"
        );

        let mut opts_elf = BuildOptions::default();
        opts_elf.target_triple = Some("riscv64-unknown-none-elf".to_string());
        let ir_elf =
            emit_llvm_ir_with_build_options(&prog, &opts_elf).expect("emit ELF64 IR");
        assert!(
            ir_elf.contains("section \".text.boot\"") && ir_elf.contains("section \".data.boot\""),
            "DEF-74: ELF64 target must keep raw `.text.boot` and `.data.boot` section names"
        );
    }

    #[test]
    fn def77_freestanding_and_no_runtime_obj_attach_no_builtins_attr() {
        let src = r#"
import std.ffi

@ffi.export("boot_zero_512")
pub fn boot_zero_512(seed UInt64) Int64 {
    var buf [UInt8; 512] = [0 as UInt8; 512]
    buf[0] = (seed & (255 as UInt64)) as UInt8
    let a = buf[0] as Int64
    let b = buf[511] as Int64
    a + b
}
"#;
        let prog = taut_syntax::parse(src).expect("parse def77");
        for target_name in ["riscv64-freestanding", "aarch64-freestanding"] {
            let rt = crate::targets::resolve_target(target_name).expect("resolve target");
            assert!(
                rt.clang_compile_args().iter().any(|a| a == "-fno-builtin"),
                "DEF-77: freestanding target `{}` must include `-fno-builtin` in clang args",
                target_name
            );
            let mut opts = BuildOptions::default();
            opts.output_kind = OutputKind::Object;
            opts.no_runtime = true;
            opts.opt_level = "O2".to_string();
            opts.target_triple = Some(rt.llvm_target.clone());
            opts.resolved_target = Some(rt);
            let ir = emit_llvm_ir_with_build_options(&prog, &opts)
                .unwrap_or_else(|e| panic!("emit IR for {} failed: {}", target_name, e));
            assert!(
                ir.contains("attributes #0 = { \"no-builtins\""),
                "DEF-77: `{}` IR must define `attributes #0 = {{ \"no-builtins\" ... }}`:\n{}",
                target_name,
                ir
            );
            assert!(
                ir.contains("define i64 @boot_zero_512(i64 %c_arg_0) #0"),
                "DEF-77: `@ffi.export` wrapper must carry `#0` (`\"no-builtins\"`) so `-O2` inlining cannot synthesize `@memset`:\n{}",
                ir
            );
            assert!(
                ir.contains("@taut_fn_boot_zero_512(i64 %arg_0) #0")
                    || ir.contains("@taut_fn_boot_zero_512(i64 %arg_0) alwaysinline #0"),
                "DEF-77: `@taut_fn_boot_zero_512` must carry `#0` (`\"no-builtins\"`):\n{}",
                ir
            );
        }
    }
}



